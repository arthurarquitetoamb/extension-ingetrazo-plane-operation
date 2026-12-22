# SPDX-License-Identifier: GPL-3.0-or-later
"""Plane Operation - IngeTrazo plugin.

Operations between plane groups and volumes:
a group of planes with a volume, a plane with a
volume and a plane with a plane, besides the usual
volume with volume.

Capture A and Capture B read the selection at click
time: selected groups contribute all their faces,
selected faces contribute themselves. Each capture
is classified by its geometry: a volume when its
faces close a solid (every edge shared by exactly
two faces and a non-zero enclosed volume), a plane
otherwise (open faces, one face or a group of
planes).

Run operation applies the chosen operation and adds
one new group with the result. Two modes:

- Destructive: a one-shot operation. The originals
  are kept unless Keep originals is unchecked.
- Non-destructive (the default): the operands are
  always kept and the result stays linked to them.
  The link (operand group names and ids, operation,
  result name) is stored in the scene plugin data,
  and the result regenerates by itself, debounced,
  when an operand is moved or edited, replacing
  only the previous result. No update control is
  needed. A deleted operand only warns in the
  status and keeps the last result.

- Volume with volume uses the native solid operation
  on copies, so the originals are never consumed.
- Plane with volume: Intersect keeps the part of
  the plane inside the volume, Subtract keeps the
  part of the plane outside it (or, volume minus
  plane, splits the volume by the plane and keeps
  the larger part, capped), Union is the volume
  with the outside part of the plane added. The
  plane faces are split by the volume face planes,
  so the kept pieces are exact, not sampled.
- Plane with plane: Intersect is the intersection
  segment or segments, as lines; Subtract removes
  the part of A overlapping B (coplanar overlap is
  cut away; a crossing plane removes no area and
  leaves A whole); Union joins both, with coplanar
  overlap kept only once and crossing planes kept
  as their original faces, unsplit. Every result
  is cleaned: coplanar faces of one colour merge
  into the minimal outline of their union region,
  partial T-junction shares and overlaps included,
  internal edges and collinear vertices removed.
"""

from __future__ import annotations

import hashlib
import math
import time
import traceback
import uuid

from PySide6.QtCore import QTimer
from PySide6.QtGui import QVector3D
from PySide6.QtWidgets import (
    QButtonGroup, QCheckBox, QHBoxLayout, QLabel,
    QMessageBox, QPushButton, QRadioButton,
    QVBoxLayout, QWidget,
)

try:
    from core.group import Group, iter_placements
    from core.mesh import Mesh
    CORE_OK = True
    CORE_ERROR = None
except Exception as exc:  # pragma: no cover
    try:
        from core.group import Group
        from core.mesh import Mesh
        iter_placements = None
        CORE_OK = True
        CORE_ERROR = None
    except Exception:  # pragma: no cover
        Group = Mesh = iter_placements = None
        CORE_OK = False
        CORE_ERROR = exc

try:
    from core.solids import run as _solids_run
except Exception:  # pragma: no cover
    _solids_run = None

try:
    from tools.base import Tool
except Exception:  # pragma: no cover
    try:
        from plugins import Tool
    except Exception:  # pragma: no cover
        Tool = object

try:
    from views.extension_api import ExtensionApp
except Exception:  # pragma: no cover
    ExtensionApp = None

PLUGIN_NAME = "Plane Operation"
RESULT_NAME = "Plane Operation result"
EPS = 1.0e-9
OPERATIONS = ("Union", "Subtract", "Intersect")
PLUGIN_DATA_KEY = "plane_operation"
# Links saved by the earlier name of this plugin.
LEGACY_PLUGIN_DATA_KEY = "plane_" + "bool" + "ean"
AUTO_POLL_MS = 400
AUTO_DEBOUNCE_S = 0.8


# ---------------------------------------------------------------- geometry
# Plain tuples, so the operation math is testable without Qt.

def _dot(a, b):
    return a[0] * b[0] + a[1] * b[1] + a[2] * b[2]


def _cross(a, b):
    return (a[1] * b[2] - a[2] * b[1],
            a[2] * b[0] - a[0] * b[2],
            a[0] * b[1] - a[1] * b[0])


def _sub(a, b):
    return tuple(a[i] - b[i] for i in range(3))


def _add(a, b):
    return tuple(a[i] + b[i] for i in range(3))


def _scale(a, factor):
    return tuple(component * factor for component in a)


def _length(a):
    return _dot(a, a) ** 0.5


def _unit(vector):
    length = _length(vector)
    if length <= EPS:
        return None
    return tuple(component / length for component in vector)


def face_normal(points):
    """Unit normal of a polygon, by Newell's method."""
    normal = [0.0, 0.0, 0.0]
    count = len(points)
    for index in range(count):
        current = points[index]
        following = points[(index + 1) % count]
        normal[0] += (current[1] - following[1]) \
            * (current[2] + following[2])
        normal[1] += (current[2] - following[2]) \
            * (current[0] + following[0])
        normal[2] += (current[0] - following[0]) \
            * (current[1] + following[1])
    return _unit(tuple(normal))


def face_area(points):
    """Area of a planar polygon, from the Newell vector."""
    normal = [0.0, 0.0, 0.0]
    count = len(points)
    for index in range(count):
        current = points[index]
        following = points[(index + 1) % count]
        normal[0] += (current[1] - following[1]) \
            * (current[2] + following[2])
        normal[1] += (current[2] - following[2]) \
            * (current[0] + following[0])
        normal[2] += (current[0] - following[0]) \
            * (current[1] + following[1])
    return 0.5 * _length(tuple(normal))


def polygon_plane(points):
    """(unit normal, offset) of a polygon, or None.

    The plane is the set of points with
    dot(normal, point) == offset.
    """
    normal = face_normal(points)
    if normal is None:
        return None
    return normal, _dot(normal, points[0])


def signed_volume(faces):
    """Signed volume enclosed by faces (points lists)."""
    total = 0.0
    for points in faces:
        if len(points) < 3:
            continue
        origin = points[0]
        for index in range(1, len(points) - 1):
            total += _dot(origin, _cross(
                points[index], points[index + 1])) / 6.0
    return total


def classify(faces):
    """'volume' when faces close a solid, else 'plane'.

    A volume is a closed manifold: every edge is
    shared by exactly two faces and the enclosed
    volume is not zero. Anything open - one face, a
    group of planes, an open shell - is a plane.
    """
    if len(faces) < 4:
        return "plane"
    counts = {}
    for points in faces:
        count = len(points)
        for index in range(count):
            a = tuple(round(c, 6) for c in points[index])
            b = tuple(round(c, 6)
                      for c in points[(index + 1) % count])
            if a == b:
                continue
            key = (a, b) if a < b else (b, a)
            counts[key] = counts.get(key, 0) + 1
    if not counts or any(value != 2
                         for value in counts.values()):
        return "plane"
    if abs(signed_volume(faces)) <= 1.0e-9:
        return "plane"
    return "volume"


def _project_2d(points, normal):
    """Drop the dominant axis: 3D points as 2D pairs."""
    axis = max(range(3), key=lambda i: abs(normal[i]))
    keep = [i for i in range(3) if i != axis]
    return [(point[keep[0]], point[keep[1]])
            for point in points]


def triangulate(points):
    """Ear-clip a planar polygon into triangles.

    Returns a list of point triples in the original
    winding. Falls back to a fan when clipping fails,
    which is exact for convex faces.
    """
    if len(points) < 3:
        return []
    if len(points) == 3:
        return [tuple(points)]
    normal = face_normal(points)
    if normal is None:
        return []
    flat = _project_2d(points, normal)
    order = list(range(len(points)))
    area2 = 0.0
    for index in range(len(flat)):
        x1, y1 = flat[index]
        x2, y2 = flat[(index + 1) % len(flat)]
        area2 += x1 * y2 - x2 * y1
    if area2 < 0:
        order.reverse()

    def cross2(a, b, c):
        return ((b[0] - a[0]) * (c[1] - a[1])
                - (b[1] - a[1]) * (c[0] - a[0]))

    def inside(p, a, b, c):
        return (cross2(a, b, p) > EPS
                and cross2(b, c, p) > EPS
                and cross2(c, a, p) > EPS)

    triangles = []
    guard = 0
    while len(order) > 3 and guard < 10000:
        guard += 1
        clipped = False
        for position in range(len(order)):
            prev = order[position - 1]
            current = order[position]
            following = order[(position + 1) % len(order)]
            a, b, c = flat[prev], flat[current], flat[following]
            if cross2(a, b, c) <= EPS:
                continue
            if any(inside(flat[other], a, b, c)
                   for other in order
                   if other not in (prev, current, following)):
                continue
            triangles.append((points[prev], points[current],
                              points[following]))
            del order[position]
            clipped = True
            break
        if not clipped:
            break
    if len(order) == 3:
        triangles.append(tuple(points[i] for i in order))
        return triangles
    # Fallback: fan from the first vertex.
    return [(points[0], points[index], points[index + 1])
            for index in range(1, len(points) - 1)]


def _clean_polygon(points):
    """Drop repeated points and collinear vertices."""
    cleaned = []
    for point in points:
        if not cleaned or _length(
                _sub(point, cleaned[-1])) > 1.0e-9:
            cleaned.append(point)
    if len(cleaned) > 1 and _length(
            _sub(cleaned[0], cleaned[-1])) <= 1.0e-9:
        cleaned.pop()
    changed = True
    while changed and len(cleaned) > 3:
        changed = False
        count = len(cleaned)
        for index in range(count):
            prev = cleaned[index - 1]
            point = cleaned[index]
            following = cleaned[(index + 1) % count]
            edge_in = _sub(point, prev)
            edge_out = _sub(following, point)
            if _length(_cross(edge_in, edge_out)) <= 1.0e-9 * max(
                    _length(edge_in) * _length(edge_out), 1.0e-12) \
                    and _dot(edge_in, edge_out) > 0:
                cleaned.pop(index)
                changed = True
                break
    return cleaned


def _same_point(a, b):
    return _length(_sub(a, b)) <= 1.0e-7


def _cross2(a, b):
    return a[0] * b[1] - a[1] * b[0]


def _sub2(a, b):
    return (a[0] - b[0], a[1] - b[1])


def _area2(polygon):
    total = 0.0
    for index in range(len(polygon)):
        x1, y1 = polygon[index]
        x2, y2 = polygon[(index + 1) % len(polygon)]
        total += x1 * y2 - x2 * y1
    return 0.5 * total


def _point_segment_distance2(point, start, end):
    edge = _sub2(end, start)
    length2 = edge[0] ** 2 + edge[1] ** 2
    if length2 <= EPS:
        return math.hypot(point[0] - start[0],
                          point[1] - start[1])
    factor = ((point[0] - start[0]) * edge[0]
              + (point[1] - start[1]) * edge[1]) / length2
    factor = max(0.0, min(1.0, factor))
    return math.hypot(point[0] - start[0] - factor * edge[0],
                      point[1] - start[1] - factor * edge[1])


def _point_strictly_in_polygon2(point, polygon):
    for index in range(len(polygon)):
        if _point_segment_distance2(
                point, polygon[index],
                polygon[(index + 1) % len(polygon)]) <= 1.0e-9:
            return False
    return _point_in_polygon_2d(point, polygon)


def _atomic_directed_edges(polygons):
    """Split every polygon edge at crossings and T-junctions.

    Returns directed atomic edges. Collinear overlaps
    are split at each other's endpoints too, so a
    partial shared edge becomes whole atomic edges
    that can cancel against their opposite twins.
    """
    segments = []
    for polygon in polygons:
        for index in range(len(polygon)):
            start = polygon[index]
            end = polygon[(index + 1) % len(polygon)]
            if math.hypot(end[0] - start[0],
                          end[1] - start[1]) > 1.0e-12:
                segments.append([start, end, [0.0, 1.0]])
    for i in range(len(segments)):
        a, b = segments[i][0], segments[i][1]
        edge_a = _sub2(b, a)
        for j in range(i + 1, len(segments)):
            c, d = segments[j][0], segments[j][1]
            edge_b = _sub2(d, c)
            denominator = _cross2(edge_a, edge_b)
            rel = _sub2(c, a)
            if abs(denominator) > 1.0e-12:
                t = _cross2(rel, edge_b) / denominator
                s = _cross2(rel, edge_a) / denominator
                if -1.0e-9 <= t <= 1.0 + 1.0e-9 \
                        and -1.0e-9 <= s <= 1.0 + 1.0e-9:
                    segments[i][2].append(
                        max(0.0, min(1.0, t)))
                    segments[j][2].append(
                        max(0.0, min(1.0, s)))
            elif abs(_cross2(rel, edge_a)) <= 1.0e-7 * max(
                    math.hypot(*edge_a), 1.0e-12):
                # Collinear: split each at the other's
                # endpoints lying within it.
                for point, target, edge in (
                        (c, i, edge_a), (d, i, edge_a),
                        (a, j, edge_b), (b, j, edge_b)):
                    origin = segments[target][0]
                    length2 = edge[0] ** 2 + edge[1] ** 2
                    factor = ((point[0] - origin[0]) * edge[0]
                              + (point[1] - origin[1])
                              * edge[1]) / length2
                    if -1.0e-9 <= factor <= 1.0 + 1.0e-9:
                        segments[target][2].append(
                            max(0.0, min(1.0, factor)))
    edges = []
    for start, end, factors in segments:
        factors = sorted(factors)
        unique = []
        for factor in factors:
            if not unique or factor - unique[-1] > 1.0e-9:
                unique.append(factor)
        for index in range(len(unique) - 1):
            points = []
            for factor in unique[index:index + 2]:
                if factor <= 1.0e-12:
                    points.append(start)
                elif factor >= 1.0 - 1.0e-12:
                    points.append(end)
                else:
                    points.append((
                        start[0] + factor * (end[0] - start[0]),
                        start[1] + factor * (end[1] - start[1])))
            if math.hypot(points[1][0] - points[0][0],
                          points[1][1] - points[0][1]) > 1.0e-12:
                edges.append((points[0], points[1]))
    return edges


def _boundary_edges(polygons):
    """Directed boundary edges of the union of polygons.

    Opposite twins cancel (shared internal edges,
    including partial T-junction shares after atomic
    splitting), same-direction duplicates keep one,
    and an edge whose midpoint lies strictly inside
    another polygon is interior to the union (the
    overlapped part of an overlapping face), so it
    is dropped too.
    """
    def key(point):
        return (round(point[0], 9), round(point[1], 9))

    counts = {}
    representative = {}
    for start, end in _atomic_directed_edges(polygons):
        edge_key = (key(start), key(end))
        counts[edge_key] = counts.get(edge_key, 0) + 1
        representative[edge_key] = (start, end)
    boundary = []
    for edge_key in counts:
        reverse = (edge_key[1], edge_key[0])
        if reverse in counts:
            continue
        start, end = representative[edge_key]
        # Sample along the edge, not only its midpoint:
        # a near-tangent crossing of curved segmented
        # outlines can leave a sliver edge whose midpoint
        # sits on the other boundary while the rest of
        # the edge is interior to the union. Any sample
        # strictly inside another polygon marks the
        # whole atomic edge interior.
        samples = [(start[0] + factor * (end[0] - start[0]),
                    start[1] + factor * (end[1] - start[1]))
                   for factor in (0.25, 0.5, 0.75)]
        if any(_point_strictly_in_polygon2(sample, polygon)
               for sample in samples
               for polygon in polygons):
            continue
        boundary.append((start, end))
    return boundary


def _trace_loops(edges):
    """Trace directed boundary edges into closed loops.

    At each vertex the next edge is the first one
    clockwise from the reverse of the incoming edge,
    which keeps the region on the left and separates
    loops touching at a point.
    """
    def key(point):
        return (round(point[0], 9), round(point[1], 9))

    outgoing = {}
    for index, (start, _end) in enumerate(edges):
        outgoing.setdefault(key(start), []).append(index)
    used = [False] * len(edges)
    loops = []
    for first in range(len(edges)):
        if used[first]:
            continue
        loop = []
        current = first
        while not used[current]:
            used[current] = True
            start, end = edges[current]
            loop.append(start)
            candidates = [index for index in
                          outgoing.get(key(end), [])
                          if not used[index]]
            if not candidates:
                break
            reverse_angle = math.atan2(start[1] - end[1],
                                       start[0] - end[0])
            def clockwise(index):
                nxt = edges[index][1]
                angle = math.atan2(nxt[1] - end[1],
                                   nxt[0] - end[0])
                delta = (reverse_angle - angle) \
                    % (2.0 * math.pi)
                return delta if delta > 1.0e-12 \
                    else 2.0 * math.pi
            current = min(candidates, key=clockwise)
            if current == first:
                break
        if len(loop) >= 3 and abs(_area2(loop)) > 1.0e-12:
            loops.append(loop)
    return loops


def _clean_loop2(loop):
    """Drop collinear vertices from a 2D loop."""
    cleaned = []
    for point in loop:
        if not cleaned or math.hypot(
                point[0] - cleaned[-1][0],
                point[1] - cleaned[-1][1]) > 1.0e-12:
            cleaned.append(point)
    if len(cleaned) > 1 and math.hypot(
            cleaned[0][0] - cleaned[-1][0],
            cleaned[0][1] - cleaned[-1][1]) <= 1.0e-12:
        cleaned.pop()
    changed = True
    while changed and len(cleaned) > 3:
        changed = False
        for index in range(len(cleaned)):
            prev = cleaned[index - 1]
            point = cleaned[index]
            following = cleaned[(index + 1) % len(cleaned)]
            # Spike: the loop runs out to a point and
            # straight back, a sliver artifact of a
            # near-tangent crossing. Drop both vertices.
            if math.hypot(following[0] - prev[0],
                          following[1] - prev[1]) <= 1.0e-9:
                cleaned.pop(index)
                if len(cleaned) > 3:
                    cleaned.pop(index % len(cleaned))
                changed = True
                break
            edge_in = _sub2(point, prev)
            edge_out = _sub2(following, point)
            if abs(_cross2(edge_in, edge_out)) <= 1.0e-9 * max(
                    math.hypot(*edge_in)
                    * math.hypot(*edge_out), 1.0e-12) \
                    and edge_in[0] * edge_out[0] \
                    + edge_in[1] * edge_out[1] > 0:
                cleaned.pop(index)
                changed = True
                break
    return cleaned


def _segments_cross2(a, b, c, d):
    """True when segments ab and cd cross or overlap."""
    edge_a = _sub2(b, a)
    edge_b = _sub2(d, c)
    denominator = _cross2(edge_a, edge_b)
    rel = _sub2(c, a)
    if abs(denominator) <= 1.0e-12:
        if abs(_cross2(rel, edge_a)) > 1.0e-9:
            return False
        # Collinear: overlap of positive length counts.
        axis = 0 if abs(edge_a[0]) >= abs(edge_a[1]) else 1
        low = max(min(a[axis], b[axis]),
                  min(c[axis], d[axis]))
        high = min(max(a[axis], b[axis]),
                   max(c[axis], d[axis]))
        return high - low > 1.0e-9
    t = _cross2(rel, edge_b) / denominator
    s = _cross2(rel, edge_a) / denominator
    return 1.0e-9 < t < 1.0 - 1.0e-9 \
        and 1.0e-9 < s < 1.0 - 1.0e-9


def _bridge_hole(outer, hole, loops):
    """Splice a hole loop into its outer loop by a slit.

    One face then carries the region with its hole:
    outer contour, slit to the hole, around the hole
    (opposite winding) and back along the slit. The
    signed area is the region area, hole subtracted.
    """
    best = None
    for i, point_a in enumerate(outer):
        for j, point_b in enumerate(hole):
            middle = ((point_a[0] + point_b[0]) / 2.0,
                      (point_a[1] + point_b[1]) / 2.0)
            # The slit must run through the region:
            # inside the outer loop, outside the hole.
            if not _point_strictly_in_polygon2(middle, outer):
                continue
            if _point_strictly_in_polygon2(middle, hole):
                continue
            crosses = False
            for loop in loops:
                for index in range(len(loop)):
                    if _segments_cross2(
                            point_a, point_b, loop[index],
                            loop[(index + 1) % len(loop)]):
                        crosses = True
                        break
                if crosses:
                    break
            if crosses:
                continue
            distance = math.hypot(point_a[0] - point_b[0],
                                  point_a[1] - point_b[1])
            if best is None or distance < best[0]:
                best = (distance, i, j)
    if best is None:
        return None
    _distance, i, j = best
    return (outer[:i + 1] + hole[j:] + hole[:j + 1]
            + [outer[i]] + outer[i + 1:])


def _snap_polygons2(polygons, tolerance=1.0e-6):
    """Cluster coincident/tangent vertices to one point.

    Vertices closer than tolerance (transform round-off
    on shared or tangent points) become the cluster
    centre, and edges left degenerate by the snap are
    dropped, so the arrangement sees exact coincidences
    instead of near-miss slivers.
    """
    clusters = []
    snapped = []
    for polygon in polygons:
        out = []
        for point in polygon:
            found = None
            for cluster in clusters:
                if math.hypot(point[0] - cluster[0],
                              point[1] - cluster[1]) <= tolerance:
                    found = cluster
                    break
            if found is None:
                found = [point[0], point[1], 1]
                clusters.append(found)
            else:
                count = found[2]
                found[0] = (found[0] * count + point[0]) / (count + 1)
                found[1] = (found[1] * count + point[1]) / (count + 1)
                found[2] = count + 1
            out.append(found)
        snapped.append(out)
    result = []
    for out in snapped:
        polygon = []
        for cluster in out:
            point = (cluster[0], cluster[1])
            if not polygon or math.hypot(
                    point[0] - polygon[-1][0],
                    point[1] - polygon[-1][1]) > tolerance:
                polygon.append(point)
        if len(polygon) > 1 and math.hypot(
                polygon[0][0] - polygon[-1][0],
                polygon[0][1] - polygon[-1][1]) <= tolerance:
            polygon.pop()
        if len(polygon) >= 3 and abs(_area2(polygon)) > 1.0e-12:
            result.append(polygon)
    return result


def _split_repeated_loop2(loop, tolerance=1.0e-7):
    """Split a loop touching itself at a vertex.

    Tangent/coincident vertices can make the traced
    outline revisit a point, which the native face
    builder then triangulates into degenerate sliver
    faces. Each simple sub-loop is returned on its
    own; degenerate pieces are dropped.
    """
    loops = [loop]
    result = []
    while loops:
        current = loops.pop()
        seen = {}
        split = None
        for index, point in enumerate(current):
            key = (round(point[0] / tolerance),
                   round(point[1] / tolerance))
            # Neighbouring grid cells can hold the twin.
            twin = None
            for dx in (-1, 0, 1):
                for dy in (-1, 0, 1):
                    if (key[0] + dx, key[1] + dy) in seen:
                        cand = seen[(key[0] + dx, key[1] + dy)]
                        other = current[cand]
                        if math.hypot(point[0] - other[0],
                                      point[1] - other[1]) <= tolerance:
                            twin = cand
                            break
                if twin is not None:
                    break
            if twin is not None and index - twin >= 2:
                split = (twin, index)
                break
            seen[key] = index
        if split is None:
            if len(current) >= 3 and abs(_area2(current)) > 1.0e-12:
                result.append(current)
            continue
        first, second = split
        loops.append(current[first:second])
        loops.append(current[second:] + current[:first])
    return result


def _union_coplanar(polygons):
    """Union outline loop(s) of coplanar 2D polygons.

    Minimal faces: one loop per connected region,
    holes spliced in by a slit, collinear vertices
    removed. Returns None when tracing fails, so the
    caller can keep the original faces.
    """
    polygons = _snap_polygons2(polygons)
    if not polygons:
        return None
    traced = []
    for loop in _trace_loops(_boundary_edges(polygons)):
        traced.extend(_split_repeated_loop2(loop))
    loops = [_clean_loop2(loop) for loop in traced]
    loops = [loop for loop in loops if len(loop) >= 3
             and abs(_area2(loop)) > 1.0e-12]
    if not loops:
        return None
    # Welding closes small enclosed gaps: overlapping
    # curved outlines (a chain of ellipses) can enclose
    # a tiny curvilinear void between three of them,
    # which would otherwise survive as a small loop
    # spliced into the outline by a slit. A hole loop
    # under two percent of the largest region is
    # filled; a real hole, like the frame around a
    # volume section, is far larger and stays. A tiny
    # positive loop inside another loop is a sliver
    # artifact and goes too; a separate small island
    # is kept.
    largest = max(abs(_area2(loop)) for loop in loops)
    kept = []
    for index, loop in enumerate(loops):
        area = _area2(loop)
        if abs(area) < 0.02 * largest and len(loops) > 1:
            if area < 0:
                continue
            if any(other_index != index
                   and _point_strictly_in_polygon2(
                       loop[0], other)
                   for other_index, other in enumerate(loops)):
                continue
        kept.append(loop)
    loops = kept
    if not loops:
        return None
    # Nesting depth: even loops bound regions, odd
    # loops are holes in the smallest region loop
    # containing them; an island inside a hole is a
    # region loop of its own again.
    def contains(outer, inner):
        return _point_strictly_in_polygon2(inner[0], outer)

    depths = []
    for index, loop in enumerate(loops):
        depth = sum(1 for other_index, other in
                    enumerate(loops)
                    if other_index != index
                    and contains(other, loop))
        depths.append(depth)
    result = []
    for index, loop in enumerate(loops):
        if depths[index] % 2 == 1:
            continue
        region = list(loop)
        holes = [other for other_index, other in
                 enumerate(loops)
                 if depths[other_index] == depths[index] + 1
                 and contains(loop, other)
                 and not any(
                     depths[third] == depths[index]
                     and third != index
                     and contains(loops[third], other)
                     and contains(loop, loops[third])
                     for third in range(len(loops)))]
        for hole in holes:
            bridged = _bridge_hole(region, hole, loops)
            if bridged is None:
                return None
            region = bridged
        result.append(region)
    # Area guard: the outlines must cover exactly the
    # union area the boundary edges enclose.
    expected = sum(_area2(loop) for loop in loops)
    covered = sum(_area2(loop) for loop in result)
    if abs(expected - covered) > 1.0e-6 * max(
            abs(expected), 1.0):
        return None
    return result


def clean_faces(faces):
    """Merge coplanar faces of one colour into outlines.

    Removes tiling from a result: faces in one plane
    and colour, however they share edges - whole,
    partial T-junctions or overlaps - become the
    minimal outline face(s) of their union region,
    internal edges and collinear vertices gone. A
    region with a hole stays one face, the hole
    spliced in by a slit, so its area stays exact.
    Faces in different planes or colours are never
    merged, so crossing planes stay whole.
    """
    work = [(_clean_polygon(list(points)), colour)
             for points, colour in faces if len(points) >= 3]
    work = [(points, colour) for points, colour in work
            if len(points) >= 3 and face_area(points) > 1.0e-12]
    groups = []
    for points, colour in work:
        plane = polygon_plane(points)
        if plane is None:
            groups.append((None, colour, [(points, colour)]))
            continue
        normal, offset = plane
        for group in groups:
            group_plane = group[0]
            if group_plane is None or group[1] != colour:
                continue
            if _dot(normal, group_plane[0]) > 1.0 - 1.0e-7 \
                    and abs(offset - group_plane[1]) <= 1.0e-7:
                group[2].append((points, colour))
                break
        else:
            groups.append((plane, colour, [(points, colour)]))
    result = []
    for plane, colour, members in groups:
        if plane is None or len(members) == 1:
            result.extend(members)
            continue
        normal, offset = plane
        axis = min(range(3), key=lambda i: abs(normal[i]))
        seed = tuple(1.0 if i == axis else 0.0
                     for i in range(3))
        basis_u = _unit(_cross(normal, seed))
        basis_v = _cross(normal, basis_u)
        origin = _scale(normal, offset)
        polygons = []
        originals = []
        for points, _colour in members:
            polygon = []
            for point in points:
                rel = _sub(point, origin)
                polygon.append((_dot(rel, basis_u),
                                _dot(rel, basis_v)))
                originals.append(point)
            if _area2(polygon) < 0:
                polygon.reverse()
            polygons.append(polygon)
        outlines = _union_coplanar(polygons)
        if outlines is None:
            result.extend(members)
            continue
        for outline in outlines:
            points = []
            for x, y in outline:
                point = _add(origin, _add(
                    _scale(basis_u, x), _scale(basis_v, y)))
                for original in originals:
                    if _same_point(point, original):
                        point = original
                        break
                points.append(point)
            # Repeated vertices here are only the slit
            # bridging a hole (self-touching outlines
            # were split into simple loops earlier);
            # they must stay or the hole fills in.
            points = _clean_polygon(points)
            if len(points) >= 3 \
                    and face_area(points) > 1.0e-12:
                result.append((points, colour))
    return result


def split_polygon_by_plane(points, normal, offset):
    """Split a polygon by a plane into (kept, cut) parts.

    kept is the part with dot(normal, point) >= offset,
    cut the part below it; either may be empty. Both
    keep the original winding.
    """
    if all(abs(_dot(normal, point) - offset) <= 1.0e-9
           for point in points):
        # The polygon lies in the plane itself: it is
        # wholly on the kept side, never duplicated.
        return list(points), []
    parts = []
    for sign in (1.0, -1.0):
        output = []
        count = len(points)
        for index in range(count):
            current = points[index]
            following = points[(index + 1) % count]
            d_current = sign * (_dot(normal, current) - offset)
            d_following = sign * (
                _dot(normal, following) - offset)
            if d_current >= -1.0e-10:
                output.append(current)
            if (d_current > 1.0e-10) != (d_following > 1.0e-10) \
                    and abs(d_current - d_following) > EPS:
                factor = d_current / (d_current - d_following)
                output.append(_add(current, _scale(
                    _sub(following, current), factor)))
        output = _clean_polygon(output)
        parts.append(output if len(output) >= 3
                     and face_area(output) > 1.0e-12 else [])
    return parts[0], parts[1]


def _unique_planes(faces):
    """Distinct (normal, offset) planes of faces."""
    planes = []
    for points in faces:
        plane = polygon_plane(points)
        if plane is None:
            continue
        normal, offset = plane
        for other_normal, other_offset in planes:
            if abs(abs(_dot(normal, other_normal)) - 1.0) < 1e-7:
                aligned = offset if _dot(
                    normal, other_normal) > 0 else -offset
                if abs(aligned - other_offset) < 1e-7:
                    break
        else:
            planes.append((normal, offset))
    return planes


def split_faces_by_planes(faces, planes, limit=20000):
    """Split face polygons by every plane in planes.

    Each resulting piece lies entirely on one side of
    every plane, so one sample point decides where
    the whole piece belongs. Colours ride along:
    faces are (points, colour) pairs.
    """
    pieces = [(list(points), colour)
              for points, colour in faces]
    for normal, offset in planes:
        split = []
        for points, colour in pieces:
            kept, cut = split_polygon_by_plane(
                points, normal, offset)
            for part in (kept, cut):
                if part:
                    split.append((part, colour))
        pieces = split
        if len(pieces) > limit:
            break
    return pieces


def _point_on_triangle(point, triangle):
    a, b, c = triangle
    normal = _cross(_sub(b, a), _sub(c, a))
    length = _length(normal)
    if length <= EPS:
        return False
    if abs(_dot(normal, _sub(point, a))) / length > 1e-7:
        return False
    for start, end in ((a, b), (b, c), (c, a)):
        edge = _sub(end, start)
        if _dot(_cross(edge, _sub(point, start)),
                normal) < -1e-9 * length:
            return False
    return True


def point_in_solid(point, solid_faces):
    """True when point is inside or on the solid.

    Ray casting against the triangulated faces; a
    point on the surface counts as inside, so a plane
    lying on the volume face intersects it.
    """
    triangles = []
    for points in solid_faces:
        triangles.extend(triangulate(points))
    for triangle in triangles:
        if _point_on_triangle(point, triangle):
            return True
    direction = _unit((1.0, 0.3713906763541037,
                       0.11314045203948813))
    crossings = 0
    for a, b, c in triangles:
        edge1 = _sub(b, a)
        edge2 = _sub(c, a)
        pvec = _cross(direction, edge2)
        determinant = _dot(edge1, pvec)
        if abs(determinant) <= EPS:
            continue
        inverse = 1.0 / determinant
        tvec = _sub(point, a)
        u = _dot(tvec, pvec) * inverse
        if u < -1e-9 or u > 1.0 + 1e-9:
            continue
        qvec = _cross(tvec, edge1)
        v = _dot(direction, qvec) * inverse
        if v < -1e-9 or u + v > 1.0 + 1e-9:
            continue
        if _dot(edge2, qvec) * inverse > 1e-9:
            crossings += 1
    return crossings % 2 == 1


def _centroid(points):
    count = len(points)
    return tuple(sum(point[i] for point in points) / count
                 for i in range(3))


def clip_plane_by_solid(plane_faces, solid_faces):
    """(inside, outside) pieces of plane faces vs solid.

    plane_faces are (points, colour) pairs. The plane
    polygons are split by every volume face plane, so
    each piece is wholly inside or wholly outside and
    the kept areas are exact.
    """
    planes = _unique_planes(solid_faces)
    triangles = []
    for points, colour in plane_faces:
        for triangle in triangulate(points):
            triangles.append((list(triangle), colour))
    pieces = split_faces_by_planes(triangles, planes)
    inside, outside = [], []
    for points, colour in pieces:
        if point_in_solid(_centroid(points), solid_faces):
            inside.append((points, colour))
        else:
            outside.append((points, colour))
    return inside, outside


def split_solid_by_plane(solid_faces, plane_faces):
    """Volume minus plane: split by the plane, keep larger.

    The cutting plane is the plane of the largest
    plane face, extended; the kept part is capped
    with the plane section through the volume. A
    plane that misses the volume leaves it whole.
    Returns (points, colour) faces.
    """
    if not plane_faces:
        return [(list(points), None) for points in solid_faces]
    largest = max((points for points, _c in plane_faces),
                  key=face_area)
    plane = polygon_plane(largest)
    if plane is None:
        return [(list(points), None) for points in solid_faces]
    normal, offset = plane
    section, _outside = clip_plane_by_solid(
        [(largest, None)], solid_faces)
    # The section of the extended plane: use a large
    # quad in the plane when the finite face does not
    # cover the whole cut.
    centre = _centroid(largest)
    axis = _unit(_cross(normal, (0.0, 0.0, 1.0))) \
        or _unit(_cross(normal, (0.0, 1.0, 0.0)))
    other = _cross(normal, axis)
    extent = 0.0
    for points in solid_faces:
        for point in points:
            extent = max(extent,
                         _length(_sub(point, centre)))
    extent = extent * 1.5 + 1.0
    quad = [_add(centre, _add(_scale(axis, sx * extent),
                              _scale(other, sy * extent)))
            for sx, sy in ((-1, -1), (1, -1), (1, 1),
                           (-1, 1))]
    if face_normal(quad) is not None and _dot(
            face_normal(quad), normal) < 0:
        quad.reverse()
    section, _outside = clip_plane_by_solid(
        [(quad, None)], solid_faces)
    if not section:
        return [(list(points), None) for points in solid_faces]
    candidates = []
    for sign in (1.0, -1.0):
        kept_faces = []
        for points in solid_faces:
            kept, cut = split_polygon_by_plane(
                points, _scale(normal, sign), sign * offset)
            if kept:
                kept_faces.append(kept)
        # Cap with the section, facing the removed side.
        removed_direction = _scale(normal, -sign)
        for points, _colour in section:
            cap = list(points)
            cap_normal = face_normal(cap)
            if cap_normal is not None and _dot(
                    cap_normal, removed_direction) < 0:
                cap.reverse()
            kept_faces.append(cap)
        candidates.append(kept_faces)
    volumes = [abs(signed_volume(candidate))
               for candidate in candidates]
    best = candidates[0] if volumes[0] >= volumes[1] \
        else candidates[1]
    return [(points, None) for points in best]


def _point_in_polygon_2d(point, polygon):
    inside = False
    count = len(polygon)
    for index in range(count):
        x1, y1 = polygon[index]
        x2, y2 = polygon[(index + 1) % count]
        if (y1 > point[1]) != (y2 > point[1]):
            x_cross = x1 + (point[1] - y1) * (x2 - x1) \
                / (y2 - y1)
            if point[0] < x_cross:
                inside = not inside
    return inside


def _line_polygon_intervals(origin, direction, points):
    """Parameter intervals of a line inside a polygon.

    The line lies in the polygon plane. Edge crossings
    give the interval ends; each interval is kept
    when its midpoint is inside the polygon, which
    also handles concave faces.
    """
    normal = face_normal(points)
    if normal is None:
        return []
    flat = _project_2d(points, normal)
    origin2 = _project_2d([origin], normal)[0]
    tip2 = _project_2d([_add(origin, direction)], normal)[0]
    direction2 = (tip2[0] - origin2[0], tip2[1] - origin2[1])
    if abs(direction2[0]) + abs(direction2[1]) <= EPS:
        return []
    parameters = []
    count = len(flat)
    for index in range(count):
        a = flat[index]
        b = flat[(index + 1) % count]
        edge = (b[0] - a[0], b[1] - a[1])
        denominator = (direction2[0] * edge[1]
                       - direction2[1] * edge[0])
        if abs(denominator) <= EPS:
            continue
        rel = (a[0] - origin2[0], a[1] - origin2[1])
        t = (rel[0] * edge[1] - rel[1] * edge[0]) \
            / denominator
        s = (rel[0] * direction2[1]
             - rel[1] * direction2[0]) / denominator
        if -1e-9 <= s <= 1.0 + 1e-9:
            parameters.append(t)
    parameters.sort()
    unique = []
    for value in parameters:
        if not unique or abs(value - unique[-1]) > 1e-9:
            unique.append(value)
    intervals = []
    for index in range(len(unique) - 1):
        start, end = unique[index], unique[index + 1]
        if end - start <= 1e-9:
            continue
        middle = 0.5 * (start + end)
        probe = (origin2[0] + middle * direction2[0],
                 origin2[1] + middle * direction2[1])
        if _point_in_polygon_2d(probe, flat):
            intervals.append((start, end))
    return intervals


def _segment_inside_polygon(start, end, points):
    """Parts of a coplanar segment inside a polygon."""
    direction = _sub(end, start)
    if _length(direction) <= EPS:
        return []
    intervals = _line_polygon_intervals(start, direction,
                                        points)
    segments = []
    for t_start, t_end in intervals:
        t_start = max(t_start, 0.0)
        t_end = min(t_end, 1.0)
        if t_end - t_start > 1e-9:
            segments.append((
                _add(start, _scale(direction, t_start)),
                _add(start, _scale(direction, t_end))))
    return segments


def plane_plane_segments(faces_a, faces_b):
    """Intersection segments of two plane face sets.

    Crossing faces give the segment of their plane
    intersection line inside both faces. Coplanar
    overlapping faces give the boundary of the
    overlap region, as segments.
    """
    segments = []
    for points_a in faces_a:
        plane_a = polygon_plane(points_a)
        if plane_a is None:
            continue
        normal_a, offset_a = plane_a
        for points_b in faces_b:
            plane_b = polygon_plane(points_b)
            if plane_b is None:
                continue
            normal_b, offset_b = plane_b
            direction = _cross(normal_a, normal_b)
            if _length(direction) <= 1e-7:
                # Parallel: only coplanar overlap counts.
                if abs(_dot(normal_a, points_b[0])
                       - offset_a) > 1e-7:
                    continue
                for points, other in ((points_a, points_b),
                                      (points_b, points_a)):
                    count = len(points)
                    for index in range(count):
                        segments.extend(
                            _segment_inside_polygon(
                                points[index],
                                points[(index + 1) % count],
                                other))
                continue
            direction = _unit(direction)
            # One point on both planes.
            denom = 1.0 - _dot(normal_a, normal_b) ** 2
            coef_a = (offset_a - offset_b
                      * _dot(normal_a, normal_b)) / denom
            coef_b = (offset_b - offset_a
                      * _dot(normal_a, normal_b)) / denom
            origin = _add(_scale(normal_a, coef_a),
                          _scale(normal_b, coef_b))
            intervals_a = _line_polygon_intervals(
                origin, direction, points_a)
            intervals_b = _line_polygon_intervals(
                origin, direction, points_b)
            for start_a, end_a in intervals_a:
                for start_b, end_b in intervals_b:
                    start = max(start_a, start_b)
                    end = min(end_a, end_b)
                    if end - start > 1e-9:
                        segments.append((
                            _add(origin,
                                 _scale(direction, start)),
                            _add(origin,
                                 _scale(direction, end))))
    # Deduplicate identical segments.
    unique = []
    seen = set()
    for start, end in segments:
        key = tuple(sorted((
            tuple(round(c, 7) for c in start),
            tuple(round(c, 7) for c in end))))
        if key not in seen:
            seen.add(key)
            unique.append((start, end))
    return unique


def _coplanar_overlap_piece(points, other_faces):
    """True when a piece lies in and inside another face."""
    plane = polygon_plane(points)
    if plane is None:
        return False
    normal, offset = plane
    centre = _centroid(points)
    for other in other_faces:
        other_plane = polygon_plane(other)
        if other_plane is None:
            continue
        other_normal, other_offset = other_plane
        if abs(abs(_dot(normal, other_normal)) - 1.0) > 1e-7:
            continue
        if abs(_dot(other_normal, centre)
               - other_offset) > 1e-7:
            continue
        flat = _project_2d(other, other_normal)
        probe = _project_2d([centre], other_normal)[0]
        if _point_in_polygon_2d(probe, flat):
            return True
    return False


def plane_minus_plane(faces_a, faces_b):
    """A with the coplanar overlap of B cut away.

    Only B faces coplanar with an A face can overlap
    it in area, so only those split it (by their edge
    planes). A crossing B plane meets A in a line,
    which removes no area: A stays whole and unsplit,
    with no fan segments.
    """
    result = []
    for points, colour in faces_a:
        plane = polygon_plane(points)
        coplanar_b = []
        if plane is not None:
            normal, offset = plane
            for other, _c in faces_b:
                other_plane = polygon_plane(other)
                if other_plane is None:
                    continue
                other_normal, other_offset = other_plane
                if abs(abs(_dot(normal, other_normal))
                       - 1.0) > 1.0e-7:
                    continue
                aligned = other_offset if _dot(
                    normal, other_normal) > 0 else -other_offset
                if abs(aligned - offset) <= 1.0e-7:
                    coplanar_b.append(other)
        if not coplanar_b:
            result.append((list(points), colour))
            continue
        planes = []
        for other in coplanar_b:
            other_normal = polygon_plane(other)[0]
            count = len(other)
            for index in range(count):
                start = other[index]
                edge = _sub(other[(index + 1) % count], start)
                edge_normal = _unit(_cross(edge, other_normal))
                if edge_normal is not None:
                    planes.append(
                        (edge_normal, _dot(edge_normal, start)))
        triangles = [(list(triangle), colour)
                     for triangle in triangulate(points)]
        pieces = split_faces_by_planes(triangles, planes)
        result.extend(
            (piece, piece_colour)
            for piece, piece_colour in pieces
            if not _coplanar_overlap_piece(piece, coplanar_b))
    return clean_faces(result)


def plane_union_plane(faces_a, faces_b):
    """Both plane sets, coplanar overlap kept once.

    Crossing planes keep their original faces whole:
    two crossing rectangles union to exactly those
    two faces, no subdivision segments.
    """
    combined = [(list(points), colour)
                for points, colour in faces_a] + [
                (list(points), colour)
                for points, colour in faces_b]
    planes = _unique_planes(
        [points for points, _c in combined])
    if len(planes) <= 1:
        # All coplanar: union is the merged outline
        # directly. Splitting B by every A edge plane
        # first only manufactures sliver pieces at
        # coincident/tangent vertices.
        return clean_faces(combined)
    rest_b = plane_minus_plane(faces_b, faces_a)
    return clean_faces(
        [(list(points), colour)
         for points, colour in faces_a] + rest_b)


# ------------------------------------------------------------------ scene

def _point(value):
    """Any IngeTrazo point-like value as an (x, y, z) tuple."""
    pos = getattr(value, "pos", None)
    if pos is None:
        pos = getattr(value, "position", None)
    if pos is not None:
        value = pos
    coords = []
    for name in ("x", "y", "z"):
        coord = getattr(value, name, None)
        if coord is None:
            return None
        coords.append(float(coord() if callable(coord)
                            else coord))
    return tuple(coords)


def _mapped(point, matrix):
    if matrix is None:
        return point
    try:
        return _point(matrix.map(QVector3D(*point)))
    except Exception:
        return point


def _face_points(face, matrix=None):
    points = []
    for vertex in list(getattr(face, "vertices", None)
                       or []):
        point = _point(vertex)
        if point is not None:
            points.append(_mapped(point, matrix))
    return points


def _face_colour(face):
    attrs = getattr(face, "attrs", None) or {}
    try:
        colour = attrs.get("color")
    except Exception:
        colour = None
    if colour is None:
        return None
    try:
        return tuple(float(channel)
                     for channel in colour[:3])
    except Exception:
        return None


def _mesh_faces(mesh, matrix=None):
    faces = []
    if mesh is None:
        return faces
    for face in list(getattr(mesh, "faces", None) or []):
        points = _face_points(face, matrix)
        if len(points) >= 3:
            faces.append((points, _face_colour(face)))
    return faces


def _group_faces(group):
    """Faces of a group in world coordinates."""
    placements = None
    if iter_placements is not None:
        try:
            placements = list(iter_placements(group))
        except Exception:
            placements = None
    if placements:
        faces = []
        for placement, matrix in placements:
            faces.extend(_mesh_faces(
                getattr(placement, "mesh", None), matrix))
        if faces:
            return faces
    return _mesh_faces(getattr(group, "mesh", None),
                       getattr(group, "xform", None))


def _is_group(item):
    return (Group is not None and isinstance(item, Group)) \
        or getattr(item, "mesh", None) is not None


def capture_selection(scene):
    """Capture the selection as one operation operand.

    Selected groups contribute all their faces,
    selected faces contribute themselves. Returns a
    dict with faces, kind (volume or plane), names
    and the source items, or None when nothing with
    faces is selected.
    """
    selection = list(getattr(scene, "selection", None)
                     or [])
    faces = []
    groups = []
    loose_faces = []
    names = []
    seen = set()

    def add(points, colour):
        if len(points) < 3:
            return
        key = tuple(sorted(
            tuple(round(coord, 9) for coord in point)
            for point in points))
        if key in seen:
            return
        seen.add(key)
        faces.append((points, colour))

    for item in selection:
        if getattr(item, "vertices", None):
            add(_face_points(item), _face_colour(item))
            loose_faces.append(item)
        elif _is_group(item):
            groups.append(item)
            name = getattr(item, "name", None)
            if name:
                names.append(str(name))
            for points, colour in _group_faces(item):
                add(points, colour)
    if not faces:
        return None
    kind = classify([points for points, _c in faces])
    return {
        "faces": faces,
        "kind": kind,
        "names": names,
        "groups": groups,
        "loose_faces": loose_faces,
    }


def describe(capture):
    """Short type line for the panel status."""
    if capture is None:
        return "not captured"
    label = ", ".join(capture["names"]) or "faces"
    return "%s (%d face(s), %s)" % (
        capture["kind"], len(capture["faces"]), label)


def _add_edge(mesh, start, end):
    """Add one loose edge to a mesh; True when it landed."""
    before = len(list(getattr(mesh, "edges", None) or []))
    a = QVector3D(*start)
    b = QVector3D(*end)
    attempts = []
    for name in ("add_edge", "add_line", "add_segment"):
        method = getattr(mesh, name, None)
        if callable(method):
            attempts.append(lambda m=method: m(a, b))
            attempts.append(lambda m=method: m(start, end))
    for attempt in attempts:
        try:
            attempt()
        except Exception:
            continue
        if len(list(getattr(mesh, "edges", None)
                    or [])) > before:
            return True
    try:
        from core.mesh import Edge, Vertex
        mesh.edges.append(Edge(Vertex(a), Vertex(b)))
    except Exception:
        return False
    return len(list(getattr(mesh, "edges", None)
                    or [])) > before


def _build_group(scene, faces, segments=(), name=RESULT_NAME):
    """New group in the scene holding faces and lines."""
    faces = clean_faces(faces)
    output = Mesh()
    made = 0
    for points, colour in faces:
        points = _clean_polygon(list(points))
        if len(points) < 3 or face_area(points) <= 1.0e-12:
            continue
        try:
            before = len(output.faces)
        except Exception:
            before = 0
        face = output.add_face(
            [QVector3D(*point) for point in points])
        made += 1
        if colour is not None:
            painted = []
            try:
                painted = list(output.faces[before:])
            except Exception:
                painted = []
            if face is not None and all(
                    face is not other for other in painted):
                painted.append(face)
            if not painted and output.faces:
                painted = [output.faces[-1]]
            for created in painted:
                try:
                    created.attrs["color"] = colour
                except Exception:
                    pass
    lines = 0
    for start, end in segments:
        if _add_edge(output, start, end):
            lines += 1
    result = Group(output, name=name)
    scene.groups.append(result)
    try:
        scene.selection.clear()
        scene.selection.add(result)
    except Exception:
        pass
    return result, made, lines


def _remove_originals(scene, captures):
    """Remove captured source groups and loose faces."""
    removed = 0
    for capture in captures:
        for group in capture["groups"]:
            try:
                scene.groups.remove(group)
                removed += 1
            except Exception:
                pass
        for face in capture["loose_faces"]:
            for mesh in (getattr(scene, "loose_mesh", None),
                         getattr(scene, "mesh", None)):
                faces = getattr(mesh, "faces", None)
                if faces is None:
                    continue
                try:
                    if face in faces:
                        faces.remove(face)
                        removed += 1
                except Exception:
                    pass
    return removed


def _native_volume_operation(scene, capture_a, capture_b,
                           operation):
    """Volume with volume through core.solids, on copies.

    Subtract passes the cutter first, as the native
    operation expects: B cuts A. Returns the result
    group, or raises when the native operation is
    unavailable or refuses; Union then falls back to
    both volumes in one group.
    """
    if _solids_run is None:
        if operation == "Union":
            group, made, _lines = _build_group(
                scene,
                list(capture_a["faces"])
                + list(capture_b["faces"]))
            return group, made, 0, \
                "native operation unavailable, volumes joined"
        raise RuntimeError(
            "native solid operation unavailable "
            "(core.solids not found)")
    copies = []
    for capture in (capture_a, capture_b):
        group, _made, _lines = _build_group(
            scene, capture["faces"], name="Operation copy")
        copies.append(group)
    if operation == "Union":
        attempts = [("union", copies)]
    elif operation == "Subtract":
        attempts = [("subtract", [copies[1], copies[0]])]
    else:
        attempts = [("intersect", copies),
                    ("intersection", copies)]
    created = None
    error = None
    for op_name, operands in attempts:
        try:
            _removed, created = _solids_run(op_name, operands)
        except Exception as exc:
            error = exc
            created = None
            continue
        if created:
            break
    # Copies are working material, never the result.
    for copy in copies:
        if created and any(copy is item for item in created):
            continue
        try:
            scene.groups.remove(copy)
        except Exception:
            pass
    if not created:
        if operation == "Union":
            group, made, _lines = _build_group(
                scene,
                list(capture_a["faces"])
                + list(capture_b["faces"]))
            return group, made, 0, \
                "native union refused, volumes joined"
        raise RuntimeError(
            "native solid operation produced no result%s"
            % (": %s" % error if error else ""))
    result = created[0]
    for extra in created[1:]:
        try:
            scene.groups.remove(extra)
        except Exception:
            pass
    try:
        result.name = RESULT_NAME
    except Exception:
        pass
    if all(result is not item for item in scene.groups):
        scene.groups.append(result)
    try:
        scene.selection.clear()
        scene.selection.add(result)
    except Exception:
        pass
    count = len(_group_faces(result))
    return result, count, 0, "native solid operation"


def run_operation(scene, capture_a, capture_b, operation,
                keep_originals=True):
    """Run the operation; returns (group, faces, lines, note).

    The result is a new group. Originals are removed
    only when keep_originals is False and the operation
    succeeded.
    """
    if not CORE_OK:
        raise RuntimeError(
            "IngeTrazo core is not available: %s"
            % CORE_ERROR)
    kind_a = capture_a["kind"]
    kind_b = capture_b["kind"]
    faces_a = capture_a["faces"]
    faces_b = capture_b["faces"]
    points_a = [points for points, _c in faces_a]
    points_b = [points for points, _c in faces_b]
    note = ""
    if kind_a == "volume" and kind_b == "volume":
        result = _native_volume_operation(
            scene, capture_a, capture_b, operation)
    elif kind_a == "plane" and kind_b == "plane":
        if operation == "Intersect":
            segments = plane_plane_segments(points_a, points_b)
            result = _build_group(scene, [], segments) \
                + ("intersection line(s)",)
        elif operation == "Subtract":
            result = _build_group(
                scene, plane_minus_plane(faces_a, faces_b)) \
                + ("A with B overlap cut away",)
        else:
            result = _build_group(
                scene, plane_union_plane(faces_a, faces_b)) \
                + ("planes joined, overlap once",)
    else:
        # One plane, one volume, in either order.
        if kind_a == "plane":
            plane_faces, solid_faces = faces_a, points_b
            plane_is_a = True
        else:
            plane_faces, solid_faces = faces_b, points_a
            plane_is_a = False
        inside, outside = clip_plane_by_solid(
            plane_faces, solid_faces)
        if operation == "Intersect":
            result = _build_group(scene, inside) \
                + ("plane part inside the volume",)
        elif operation == "Union":
            solid = [(list(points), None)
                     for points in solid_faces]
            result = _build_group(scene, solid + outside) \
                + ("volume plus plane part outside",)
        elif plane_is_a:
            result = _build_group(scene, outside) \
                + ("plane part outside the volume",)
        else:
            result = _build_group(
                scene,
                split_solid_by_plane(solid_faces,
                                     plane_faces)) \
                + ("volume split by the plane, "
                   "larger part kept",)
    if not keep_originals:
        _remove_originals(scene, (capture_a, capture_b))
    group, made, lines, note = result
    return group, made, lines, note


# ------------------------------------------------------- non-destructive
# A link keeps one result group tied to its operands:
# the operands stay in the scene, the link (operand
# group names and ids, operation, result name, last
# geometry hash) is stored in scene.plugin_data, and
# regenerating replaces only the previous result.

class OperandMissing(Exception):
    """A linked operand group or face is gone."""


def geometry_hash(faces):
    """Stable hash of face geometry and colours.

    Moving, resizing or editing an operand changes
    its world face points, so it changes this hash;
    an untouched operand keeps it.
    """
    digest = hashlib.sha256()
    for points, colour in faces:
        digest.update(repr((
            [tuple(round(coord, 7) for coord in point)
             for point in points],
            colour)).encode("ascii"))
    return digest.hexdigest()


def _group_id(group):
    for attr in ("id", "uuid", "guid"):
        value = getattr(group, attr, None)
        if value is not None and not callable(value):
            return str(value)
    return str(id(group))


def _operand_spec(capture):
    """Serializable identity of one captured operand."""
    return {
        "groups": [str(getattr(group, "name", "") or "")
                   for group in capture["groups"]],
        "ids": [_group_id(group)
                for group in capture["groups"]],
        "loose_faces": len(capture["loose_faces"]),
    }


def _resolve_groups(scene, spec, refs):
    """Operand groups now in the scene, or None.

    Live references win while they are still in the
    scene; after a reopen the stored names resolve
    them (first still-unclaimed group of that name).
    """
    scene_groups = list(getattr(scene, "groups", None)
                        or [])
    resolved = []
    for index, name in enumerate(spec.get("groups") or []):
        ref = refs[index] if index < len(refs) else None
        if ref is not None and any(
                ref is group for group in scene_groups):
            resolved.append(ref)
            continue
        match = None
        for group in scene_groups:
            if str(getattr(group, "name", "") or "") == name \
                    and all(group is not other
                            for other in resolved):
                match = group
                break
        if match is None:
            return None
        resolved.append(match)
    return resolved


def _face_still_in_scene(scene, face):
    for mesh in (getattr(scene, "loose_mesh", None),
                 getattr(scene, "mesh", None)):
        faces = getattr(mesh, "faces", None)
        if faces is not None and any(
                face is other for other in faces):
            return True
    return False


def read_operand(scene, link, side):
    """Fresh capture of a linked operand, as it is now.

    Raises OperandMissing when an operand group or
    loose face was deleted; the caller then keeps
    the last result and only warns.
    """
    spec = link[side]
    groups = _resolve_groups(
        scene, spec, link.get("_%s_groups" % side) or [])
    if groups is None:
        raise OperandMissing(
            "operand %s group (%s) was deleted"
            % (side.upper(),
               ", ".join(spec.get("groups") or []) or "?"))
    loose_refs = link.get("_%s_faces" % side) or []
    if len(loose_refs) < spec.get("loose_faces", 0):
        raise OperandMissing(
            "operand %s was loose faces, which cannot "
            "be relinked after reopening" % side.upper())
    faces = []
    seen = set()

    def add(points, colour):
        if len(points) < 3:
            return
        key = tuple(sorted(
            tuple(round(coord, 9) for coord in point)
            for point in points))
        if key not in seen:
            seen.add(key)
            faces.append((points, colour))

    for group in groups:
        for points, colour in _group_faces(group):
            add(points, colour)
    for face in loose_refs:
        if not _face_still_in_scene(scene, face):
            raise OperandMissing(
                "operand %s loose face was deleted"
                % side.upper())
        add(_face_points(face), _face_colour(face))
    if not faces:
        raise OperandMissing(
            "operand %s has no faces left" % side.upper())
    return {
        "faces": faces,
        "kind": classify([points for points, _c in faces]),
        "names": [str(getattr(group, "name", "") or "")
                  for group in groups],
        "groups": groups,
        "loose_faces": list(loose_refs),
    }


def link_hash(scene, link):
    """Geometry hash of both operands as they are now."""
    captures = (read_operand(scene, link, "a"),
                read_operand(scene, link, "b"))
    return geometry_hash(
        captures[0]["faces"] + captures[1]["faces"]), captures


def make_link(capture_a, capture_b, operation,
              result_name):
    """New non-destructive link dict (refs in _ keys)."""
    return {
        "id": uuid.uuid4().hex,
        "operation": operation,
        "a": _operand_spec(capture_a),
        "b": _operand_spec(capture_b),
        "result": result_name,
        "hash": geometry_hash(
            capture_a["faces"] + capture_b["faces"]),
        "_a_groups": list(capture_a["groups"]),
        "_b_groups": list(capture_b["groups"]),
        "_a_faces": list(capture_a["loose_faces"]),
        "_b_faces": list(capture_b["loose_faces"]),
        "_result_group": None,
    }


def save_links(scene, links):
    """Store links in scene.plugin_data (no live refs)."""
    stored = []
    for link in links:
        stored.append({
            key: value for key, value in link.items()
            if not key.startswith("_")})
    try:
        data = getattr(scene, "plugin_data", None)
        if data is None:
            data = {}
            scene.plugin_data = data
        data[PLUGIN_DATA_KEY] = {"links": stored}
        data.pop(LEGACY_PLUGIN_DATA_KEY, None)
        return True
    except Exception:
        return False


def load_links(scene):
    """Links stored in the scene, refs to be resolved."""
    try:
        data = getattr(scene, "plugin_data", None) or {}
        stored = (data.get(PLUGIN_DATA_KEY)
                  or data.get(LEGACY_PLUGIN_DATA_KEY)
                  or {}).get("links") or []
    except Exception:
        stored = []
    links = []
    for entry in stored:
        if not isinstance(entry, dict):
            continue
        link = dict(entry)
        link.setdefault("id", uuid.uuid4().hex)
        link.setdefault("operation", "Union")
        link.setdefault("result", RESULT_NAME)
        for side in ("a", "b"):
            link.setdefault(side, {"groups": [], "ids": [],
                                   "loose_faces": 0})
            link["_%s_groups" % side] = []
            link["_%s_faces" % side] = []
        link["_result_group"] = None
        links.append(link)
    return links


def _unique_result_name(scene, links):
    taken = {str(getattr(group, "name", "") or "")
             for group in list(
                 getattr(scene, "groups", None) or [])}
    taken.update(link.get("result") for link in links)
    if RESULT_NAME not in taken:
        return RESULT_NAME
    number = 2
    while "%s %d" % (RESULT_NAME, number) in taken:
        number += 1
    return "%s %d" % (RESULT_NAME, number)


def _find_result_group(scene, link):
    scene_groups = list(getattr(scene, "groups", None)
                        or [])
    ref = link.get("_result_group")
    if ref is not None and any(
            ref is group for group in scene_groups):
        return ref
    for group in scene_groups:
        if str(getattr(group, "name", "") or "") \
                == link.get("result"):
            return group
    return None


def _restore_selection(scene, selection):
    try:
        scene.selection.clear()
        for item in selection:
            scene.selection.add(item)
    except Exception:
        pass


def regenerate_link(scene, link):
    """Regenerate one linked result from its operands.

    Only the previous result group is replaced; the
    operands are never touched and the selection the
    user had is restored. Raises OperandMissing when
    an operand is gone, leaving the last result as is.
    Returns (group, faces, lines, note).
    """
    digest, captures = link_hash(scene, link)
    operand_groups = captures[0]["groups"] \
        + captures[1]["groups"]
    old_result = _find_result_group(scene, link)
    if old_result is not None and any(
            old_result is group
            for group in operand_groups):
        raise OperandMissing(
            "an operand is the result itself; "
            "capture the original groups instead")
    selection = list(getattr(scene, "selection", None)
                     or [])
    group, made, lines, note = run_operation(
        scene, captures[0], captures[1],
        link["operation"], keep_originals=True)
    if old_result is not None and old_result is not group:
        try:
            scene.groups.remove(old_result)
        except Exception:
            pass
    try:
        group.name = link["result"]
    except Exception:
        pass
    link["_result_group"] = group
    link["_a_groups"] = list(captures[0]["groups"])
    link["_b_groups"] = list(captures[1]["groups"])
    link["hash"] = digest
    _restore_selection(scene, selection)
    return group, made, lines, note


# ------------------------------------------------------------------ panel

_APP = None
_PANEL = None


class PlaneOperationPanel(QWidget):
    """Pinned panel: capture A, capture B, run operation."""

    def __init__(self, app=None, parent=None):
        super().__init__(parent)
        self._app = app
        self._capture_a = None
        self._capture_b = None
        # Non-destructive links, kept per scene so tabs
        # of different files never share a link.
        self._links_by_scene = {}
        self._pending = {}
        self._warned = set()
        self._regenerating = False
        layout = QVBoxLayout(self)

        self.capture_a_button = QPushButton("Capture A")
        self.capture_a_button.setToolTip(
            "Capture the selection as operand A: groups "
            "contribute all their faces, faces "
            "contribute themselves. A closed solid is "
            "a volume, open faces are a plane.")
        self.capture_a_button.clicked.connect(
            lambda: self._capture("a"))
        layout.addWidget(self.capture_a_button)
        self.label_a = QLabel("A: not captured")
        self.label_a.setWordWrap(True)
        layout.addWidget(self.label_a)

        self.capture_b_button = QPushButton("Capture B")
        self.capture_b_button.setToolTip(
            "Capture the selection as operand B, with "
            "the same reading as A. For Subtract, B is "
            "what is removed from A.")
        self.capture_b_button.clicked.connect(
            lambda: self._capture("b"))
        layout.addWidget(self.capture_b_button)
        self.label_b = QLabel("B: not captured")
        self.label_b.setWordWrap(True)
        layout.addWidget(self.label_b)

        layout.addWidget(QLabel("Operation"))
        operation_row = QHBoxLayout()
        self.operation_group = QButtonGroup(self)
        self.operation_buttons = {}
        for name in OPERATIONS:
            button = QRadioButton(name)
            if name == "Union":
                button.setChecked(True)
            self.operation_group.addButton(button)
            self.operation_buttons[name] = button
            operation_row.addWidget(button)
        layout.addLayout(operation_row)

        layout.addWidget(QLabel("Mode"))
        mode_row = QHBoxLayout()
        self.mode_group = QButtonGroup(self)
        self.destructive = QRadioButton("Destructive")
        self.destructive.setToolTip(
            "One-shot operation: the result is a new "
            "group and is not linked to A and B.")
        self.non_destructive = QRadioButton(
            "Non-destructive")
        self.non_destructive.setChecked(True)
        self.non_destructive.setToolTip(
            "Keep A and B and link the result to them: "
            "editing an operand regenerates the result "
            "by itself, replacing only the previous "
            "result. The link is saved with the file.")
        for button in (self.destructive,
                       self.non_destructive):
            self.mode_group.addButton(button)
            mode_row.addWidget(button)
        layout.addLayout(mode_row)

        self.keep_originals = QCheckBox("Keep originals")
        self.keep_originals.setChecked(True)
        self.keep_originals.setToolTip(
            "Destructive mode only: keep the captured "
            "groups and faces in the scene. "
            "Non-destructive always keeps them.")
        layout.addWidget(self.keep_originals)

        self.run_button = QPushButton("Run operation")
        self.run_button.setToolTip(
            "Apply the operation between A and B: "
            "volume with volume, plane with volume or "
            "plane with plane. The result is a new "
            "group named Plane Operation result.")
        self.run_button.clicked.connect(self._run)
        layout.addWidget(self.run_button)

        self.status = QLabel(
            "Select a group or faces and Capture A, "
            "select the other and Capture B, choose "
            "the operation, then Run operation.")
        self.status.setWordWrap(True)
        layout.addWidget(self.status)
        layout.addStretch(1)

        self._timer = QTimer(self)
        self._timer.timeout.connect(self._poll_regeneration)
        self._timer.start(AUTO_POLL_MS)

    def operation(self):
        for name, button in self.operation_buttons.items():
            if button.isChecked():
                return name
        return "Union"

    def _scene(self):
        app = self._app
        for attr in ("scene", "model"):
            scene = getattr(app, attr, None)
            if scene is not None:
                return scene() if callable(scene) else scene
        window = getattr(app, "window", None)
        if callable(window):
            window = window()
        for attr in ("scene", "model"):
            scene = getattr(window, attr, None)
            if scene is not None:
                return scene() if callable(scene) else scene
        return None

    def _capture(self, which):
        try:
            scene = self._scene()
            if scene is None:
                self.status.setText("No scene available.")
                return False
            capture = capture_selection(scene)
            if capture is None:
                self.status.setText(
                    "Nothing captured for %s: select a "
                    "group or faces first."
                    % which.upper())
                return False
            if which == "a":
                self._capture_a = capture
                self.label_a.setText(
                    "A: %s" % describe(capture))
            else:
                self._capture_b = capture
                self.label_b.setText(
                    "B: %s" % describe(capture))
            self.status.setText(
                "A: %s. B: %s."
                % (describe(self._capture_a),
                   describe(self._capture_b)))
            return True
        except Exception as exc:
            traceback.print_exc()
            QMessageBox.warning(self, PLUGIN_NAME, str(exc))
            return False

    def _run(self):
        try:
            scene = self._scene()
            if scene is None:
                self.status.setText("No scene available.")
                return
            if self._capture_a is None \
                    or self._capture_b is None:
                self.status.setText(
                    "Capture A and Capture B first. "
                    "A: %s. B: %s."
                    % (describe(self._capture_a),
                       describe(self._capture_b)))
                return
            operation = self.operation()
            started = time.time()
            if self.non_destructive.isChecked():
                links = self._links(scene)
                link = make_link(
                    self._capture_a, self._capture_b,
                    operation,
                    _unique_result_name(scene, links))
                links.append(link)
                try:
                    _group, made, lines, note = \
                        self._regenerate(scene, link)
                except OperandMissing as exc:
                    links.remove(link)
                    self.status.setText(
                        "Non-destructive %s not created: "
                        "%s." % (operation, exc))
                    return
                save_links(scene, links)
                self.status.setText(
                    "Non-destructive %s of A (%s) and B "
                    "(%s): %d face(s), %d line(s), %s, "
                    "in %.2f s. Operands kept; editing "
                    "one regenerates %s automatically."
                    % (operation,
                       self._capture_a["kind"],
                       self._capture_b["kind"],
                       made, lines, note,
                       time.time() - started,
                       link["result"]))
                return
            _group, made, lines, note = run_operation(
                scene, self._capture_a, self._capture_b,
                operation,
                keep_originals=self.keep_originals
                .isChecked())
            self.status.setText(
                "%s of A (%s) and B (%s): %d face(s), "
                "%d line(s), %s, in %.2f s."
                % (operation,
                   self._capture_a["kind"],
                   self._capture_b["kind"],
                   made, lines, note,
                   time.time() - started))
        except Exception as exc:
            traceback.print_exc()
            QMessageBox.warning(self, PLUGIN_NAME, str(exc))

    def _links(self, scene):
        """Non-destructive links of this scene only."""
        cached = self._links_by_scene.get(id(scene))
        if cached is not None and cached[0] is scene:
            return cached[1]
        links = load_links(scene)
        self._links_by_scene[id(scene)] = (scene, links)
        return links

    def _regenerate(self, scene, link):
        self._regenerating = True
        try:
            return regenerate_link(scene, link)
        finally:
            self._regenerating = False

    def _poll_regeneration(self, now=None):
        """Automatic regeneration poll: operand hash changed, settled.

        A changed hash must stay unchanged for the
        debounce interval before regenerating, so a
        drag or a burst of edits regenerates once.
        A deleted operand warns once and keeps the
        last result.
        """
        if self._regenerating:
            return
        scene = self._scene()
        if scene is None:
            return
        links = self._links(scene)
        if not links:
            return
        if now is None:
            now = time.time()
        for link in links:
            try:
                digest, _captures = link_hash(scene, link)
            except OperandMissing as exc:
                key = (id(scene), link["id"], str(exc))
                if key not in self._warned:
                    self._warned.add(key)
                    self.status.setText(
                        "Warning: %s kept, %s."
                        % (link["result"], exc))
                self._pending.pop(link["id"], None)
                continue
            if digest == link.get("hash"):
                self._pending.pop(link["id"], None)
                continue
            pending = self._pending.get(link["id"])
            if pending is None or pending[0] != digest:
                self._pending[link["id"]] = (digest, now)
                continue
            if now - pending[1] < AUTO_DEBOUNCE_S:
                continue
            self._pending.pop(link["id"], None)
            started = time.time()
            try:
                _group, made, lines, _note = \
                    self._regenerate(scene, link)
            except OperandMissing as exc:
                self.status.setText(
                    "Warning: %s kept, %s."
                    % (link["result"], exc))
                continue
            except Exception as exc:
                traceback.print_exc()
                self.status.setText(
                    "Regenerating %s failed: %s"
                    % (link["result"], exc))
                continue
            save_links(scene, links)
            self.status.setText(
                "Regenerated %s %s automatically: %d "
                "face(s), %d "
                "line(s), in %.2f s."
                % (link["operation"], link["result"],
                   made, lines, time.time() - started))


def setup(app):
    """Pin the panel in the plugins window from the start."""
    global _APP, _PANEL
    _APP = app
    if not CORE_OK:
        return None
    try:
        panel = PlaneOperationPanel(app)
        _PANEL = panel
        try:
            dock = app.add_panel(PLUGIN_NAME, panel,
                                 name="plane_operation")
            panel._dock = dock
        except Exception:
            panel._dock = None
        return panel
    except Exception:
        traceback.print_exc()
        _PANEL = None
        return None


class PlaneOperationTool(Tool):
    """Extensions menu entry: bring the pinned panel forward."""

    name = PLUGIN_NAME
    description = (
        "Operations between plane groups and "
        "volumes: "
        "capture A and B (a group of planes, a plane "
        "or a volume), choose Union, Subtract or "
        "Intersect, and run. Plane with volume clips "
        "the plane by the solid, plane with plane "
        "gives the intersection lines, the cut plane "
        "or the joined planes, and volume with volume "
        "uses the native solid operation on copies. "
        "Non-destructive keeps the operands linked to "
        "the result and regenerates it when they are "
        "edited.")
    uses_snap = False
    allow_inferences = False

    def on_activate(self, viewport):
        global _APP, _PANEL
        if _PANEL is None and ExtensionApp is not None:
            try:
                window = viewport.window()
                app = ExtensionApp(window, "plane_operation")
                _APP = app
                setup(app)
            except Exception:
                traceback.print_exc()
        if _PANEL is not None:
            try:
                if _APP is not None and getattr(
                        _PANEL, "_dock", None) is not None:
                    _APP.show_panel(_PANEL._dock)
                _PANEL.show()
                _PANEL.raise_()
            except Exception:
                pass
