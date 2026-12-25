# Plane Operation

An IngeTrazo plugin for operations between plane groups and volumes: a group of planes with a volume, a plane with a volume, and a plane with a plane, besides the usual volume with volume. Slicing a terrain or an organic bench with planes is the typical use: the planes cut, the volume answers.
<img width="2400" height="1800" alt="plane_operation_terrain_only" src="https://github.com/user-attachments/assets/fb61b2f2-296e-4c84-96b4-71513b5ab2b5" />
## Use

1. Select a group or faces and click **Capture A**.
2. Select the other group or faces and click **Capture B**. For Subtract, B is what is removed from A.
3. Choose **Union**, **Subtract** or **Intersect**.
4. Choose the mode, **Destructive** or **Non-destructive**.
5. Click **Run operation**. The result is a new group, **Plane Operation result**.

Each capture is classified by its geometry: a **volume** when its faces close a solid (every edge shared by exactly two faces and a non-zero enclosed volume), a **plane** otherwise (open faces, one face or a group of planes). The panel shows the type captured for A and for B.

## Modes

- **Destructive** is a one-shot operation: the result is a new group and is not linked to A and B. **Keep originals**, checked by default, keeps the captured groups and faces in the scene; uncheck it to remove them after a successful operation.
- **Non-destructive**, the default, always keeps A and B and links the result to them. The link is saved with the file, and the result regenerates by itself shortly after an operand is moved or edited, replacing only the previous result. There is no update control, because the update happens without clicking. Several links can coexist, each with its own result. If an operand is deleted, the status warns and the last result is kept.

## Cases

- **Volume with volume** uses the native solid operation on copies, so the originals are never consumed.
- **Plane with volume**: Intersect keeps the part of the plane inside the volume; Subtract keeps the part of the plane outside it, or, volume minus plane, splits the volume by the plane and keeps the larger part, capped; Union is the volume with the outside part of the plane added. The plane faces are split by the volume face planes, so the kept pieces are exact, not sampled.
- **Plane with plane**: Intersect is the intersection segment or segments, as lines; Subtract removes the part of A overlapping B (coplanar overlap is cut away, a crossing plane removes no area and leaves A whole); Union joins both, with coplanar overlap kept only once and crossing planes kept as their original faces, unsplit.

Every result is cleaned: coplanar faces of one colour merge into the minimal outline of their union region, partial T-junction shares and overlaps included, with internal edges and collinear vertices removed, so a union does not come out tiled.

The plugin was tested on IngeTrazo 0.6.6.

## Installation

Copy `plane_operation.py` into one of the IngeTrazo plugin folders:

- `C:\Program Files\IngeTrazo\_internal\plugins`
- `C:\Users\User\AppData\Roaming\ingetrazo\plugins`

The panel is pinned in the plugins window from startup.

## Licence

GPL-3.0-or-later.

