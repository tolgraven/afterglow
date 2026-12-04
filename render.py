from pathlib import Path
import json

from PIL import Image, ImageDraw, ImageFont

BASE = Path(__file__).resolve().parent
FONT_DIR = Path("/usr/share/fonts/truetype/dejavu")

def face(size, strong=False, mono=False):
    family = "DejaVuSansMono" if mono else "DejaVuSans"
    return ImageFont.truetype(str(FONT_DIR / f"{family}{'-Bold' if strong else ''}.ttf"), size)

def capture(name):
    records = [json.loads(line) for line in (BASE / (name + ".jsonl")).read_text().splitlines()]
    pair = records[0]
    rows = [row for row in records if row.get("mode") == "replace"]
    assert len(rows) == 6 and {row["binding"] for row in rows} == {"params", "varyings"}
    assert records[-1] == {"case": "result", "passed": 14}
    row = rows[0]
    assert all(r["before"] == row["before"] and r["after"] == row["after"] and r["bits"] == row["bits"] for r in rows)
    return pair["afterglow"][:10], row

revision_ref, ref = capture("baseline")
revision_fix, fix = capture("candidate")
assert ref["before"] == fix["before"]
assert ref["before"][1:] == ref["after"][1:] == fix["after"][1:]

def panel(draw, x, title, rev, row, accent, phase):
    box = (x, 109, x + 413, 344)
    draw.rounded_rectangle(box, radius=18, fill="#152331", outline="#33495a", width=2)
    draw.text((x + 23, 128), title, font=face(22, True), fill="#edf5f8")
    draw.text((x + 25, 160), rev, font=face(16, mono=True), fill="#9bb1bd")
    draw.text((x + 25, 198), "FOG BYTE", font=face(15, True), fill="#b8c8d1")
    before, after = row["before"][0], row["after"][0]
    if phase == "static":
        draw.text((x + 28, 218), str(before), font=face(45, True, True), fill="#e3edf1")
        draw.text((x + 158, 226), "→", font=face(32), fill="#9bb1bd")
        draw.text((x + 233, 218), str(after), font=face(45, True, True), fill=accent)
        draw.text((x + 28, 282), "before", font=face(15, mono=True), fill="#a9bfca")
        draw.text((x + 233, 282), "after", font=face(15, mono=True), fill="#a9bfca")
    else:
        byte = before if phase == "before" else after
        draw.text((x + 25, 215), str(byte), font=face(53, True, True),
                  fill="#edf5f8" if phase == "before" else accent)
        label = "Before the detent" if phase == "before" else "After one detent"
        draw.text((x + 28, 282), label, font=face(15, mono=True), fill="#a9bfca")
    draw.text((x + 28, 313), f"Reported resolution  {row['bits']} bit", font=face(15, True), fill=accent)

def composite(phase):
    image = Image.new("RGB", (908, 406), "#0c1520")
    draw = ImageDraw.Draw(image)
    draw.text((30, 19), "One Shift detent on 8-bit fog", font=face(34, True), fill="#edf5f8")
    draw.text((32, 67), "Fully replaced nested binding on a mixed 8-bit fog and 16-bit pan patch",
              font=face(17), fill="#b8c8d1")
    panel(draw, 30, "Before the fix", revision_ref, ref, "#ffbd80", phase)
    panel(draw, 465, "With the fix", revision_fix, fix, "#79e3bd", phase)
    pan = ", ".join(str(x) for x in ref["before"][1:])
    draw.text((34, 363), f"Pan bytes [{pan}] stay fixed  ·  Parameter and varying replays agree",
              font=face(17), fill="#b8c8d1")
    return image

composite("static").save(BASE / "nested-fog-detent.png", optimize=True)
first, second = (composite(s) for s in ("before", "after"))
first.save(BASE / "nested-fog-detent.gif", save_all=True, append_images=[second],
           duration=[1150, 1650], loop=0, optimize=True)
