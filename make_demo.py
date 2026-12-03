"""Build the evidence GIF from verified owner receipts and Chromium stills."""
from pathlib import Path
import re
from PIL import Image, ImageDraw, ImageFont

EVIDENCE = Path(__file__).resolve().parent
FONT_DIR = Path('/usr/share/fonts/truetype/dejavu')
WIDTH, HEIGHT = 960, 648


def font(size, style='Sans'):
    return ImageFont.truetype(FONT_DIR / f'DejaVu{style}.ttf', size)


def lookup_values():
    trace = (EVIDENCE / 'replay.log').read_text()
    committed = {}
    for tick, values in re.findall(r':time-ms (\d+).*?:x-y-z \[([^\]]+)\]', trace):
        committed[int(tick)] = values.split()
    disconnect = (EVIDENCE / 'disconnect.log').read_text()
    match = re.search(r':after-disconnect \[([^\]]+)\]', disconnect)
    assert match and ':receipts [:accepted :accepted]' in disconnect
    committed['disconnect'] = match.group(1).split()
    assert ':pass 12, :fail 0, :error 0' in trace
    return committed


def make_frame(tick, values, headline, statuses, notes=(), capture=None):
    frame = Image.new('RGB', (WIDTH, HEIGHT), '#101512')
    draw = ImageDraw.Draw(frame)
    draw.text((32, 22), 'PUSH 3  /  VIRTUAL MIDI REPLAY', font=font(16, 'Sans-Bold'), fill='#c4d9b5')
    clock = f'OWNER TICK  {tick} MS' if isinstance(tick, int) else 'SECOND REPLAY'
    draw.text((WIDTH - 32, 23), clock, anchor='ra', font=font(15, 'SansMono'), fill='#a4b29d')
    draw.text((32, 57), headline, font=font(35, 'Sans-Bold'), fill='#f0f4ed')
    draw.text((32, 119), 'COMMITTED OFFSET', font=font(15, 'Sans-Bold'), fill='#a4b29d')
    for index, (axis, value, state) in enumerate(zip('XYZ', values, statuses)):
        x = 32 + 301 * index
        foreground = ('#e7bb90' if index == 0 else '#c4d9b5') if index < 2 else '#c4ccc0'
        draw.rounded_rectangle((x, 148, x + 293, 247), radius=12, fill='#1a241d', outline='#334237')
        draw.text((x + 17, 163), axis, font=font(23, 'Sans-Bold'), fill=foreground)
        draw.text((x + 49, 159), value, font=font(29, 'SansMono'), fill='#f0f4ed')
        draw.text((x + 17, 210), state, font=font(16), fill='#bdcabc')

    if capture:
        screenshot = Image.open(EVIDENCE / capture).convert('RGB')
        screenshot.thumbnail((820, 348), Image.Resampling.LANCZOS)
        frame.paste(screenshot, ((WIDTH - screenshot.width) // 2, 266))
        footer = 'STUDIO  /  CHROMIUM CAPTURE OF THE COMMITTED OWNER STATE'
    else:
        draw.rounded_rectangle((32, 276, 928, 574), radius=14, fill='#172019', outline='#334237')
        draw.text((56, 301), 'OWNER RECEIPTS', font=font(18, 'Sans-Bold'), fill='#c4d9b5')
        for index, line in enumerate(notes):
            draw.text((56, 345 + index * 52), line, font=font(21), fill='#e3eae0')
        footer = 'RECONSTRUCTED FROM THE TIMESTAMPED OWNER RECEIPTS'
    draw.text((32, HEIGHT - 29), footer, font=font(13, 'SansMono'), fill='#a4b29d')
    return frame


values = lookup_values()
scenes = [
    (120, 'Two encoders hold different axes', ('Accent touch', 'Ordinary touch', 'Untouched'),
     ('Y opens an ordinary gesture.', 'X opens a temporary gesture while Accent is pressed.', 'Each encoder owns only its assigned axis.'), None),
    (150, 'Both detents apply live', ('Temporary preview', 'Ordinary preview', 'Untouched'),
     ('Accent is up. Both encoders are still held.', 'The owner accepts a sample for X and a sample for Y.', 'The history cursor is still at the start.'), None),
    (160, 'X restores. Y commits one edit.', ('Restored on lift', 'One undo step', 'Untouched'),
     (), 'studio-committed-y.png'),
    (170, 'Undo returns Y to its starting value', ('Restored', 'Ordinary edit undone', 'Untouched'),
     (), 'studio-after-undo.png'),
    ('disconnect', 'Disconnect keeps the ordinary edit', ('Restored on disconnect', 'One undo step', 'Untouched'),
     ('The device disconnects with both touches still held.', 'The owner accepts the X cancel and the Y end.', 'No gesture remains open.'), None),
]
frames = [make_frame(tick, values[tick], headline, statuses, notes, image)
          for tick, headline, statuses, notes, image in scenes]
frames[0].save(EVIDENCE / 'compound-encoder-replay.gif', save_all=True, append_images=frames[1:],
               duration=[1700, 1800, 2400, 2350, 1750], loop=0, optimize=True, disposal=2)
