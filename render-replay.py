#!/usr/bin/env python3
"""Project two verified ArtDMX captures of the same weighted venue."""
import argparse
import io
import json
import math
import struct
import subprocess
from pathlib import Path

from PIL import Image, ImageDraw, ImageFont


COLORS = {
    'canvas': '#0b1117',
    'well': '#0e1921',
    'edge': '#223949',
    'heading': '#edf3f7',
    'body': '#91adbf',
    'match': '#81e5c5',
}
FONT_ROOT = Path('/usr/share/fonts/truetype/dejavu')
FONTS = {
    name: ImageFont.truetype(FONT_ROOT / filename, size)
    for name, filename, size in [
        ('title', 'DejaVuSans-Bold.ttf', 39),
        ('subtitle', 'DejaVuSans.ttf', 18),
        ('panel', 'DejaVuSans-Bold.ttf', 20),
        ('meta', 'DejaVuSansMono.ttf', 16),
        ('detail', 'DejaVuSans.ttf', 16),
    ]
}
PHASES = {
    0: 'Opaque overlaps active',
    2: 'Invalid hidden revision rejected',
    3: 'Corrected revision accepted',
    5: 'Fixture patch edited',
    6: 'Upper layers released',
    8: 'Saved show restored',
}
STAGE_PHASES = {
    0: 'Opaque overlaps active',
    2: 'Covered invalid row reported',
    3: 'Valid input resumed',
    5: 'Fixture patch edited',
    6: 'Upper layers removed',
}


def int32(source):
    data = source.read(4)
    return None if not data else struct.unpack('>I', data)[0]


def read_capture(path):
    source = io.BytesIO(path.read_bytes())
    while (count := int32(source)) is not None:
        packets = [source.read(int32(source)) for _ in range(count)]
        universe_ids = [int.from_bytes(packet[14:16], 'little') for packet in packets]
        assert universe_ids == list(range(count))
        assert all(len(packet) == 530 and packet[:10] == b'Art-Net\0\0P' for packet in packets)
        yield packets, b''.join(packet[18:] for packet in packets)


def panel_point(position, left):
    x, y, z = position
    # Isometric-style projection, in metres from the recorded venue.
    return (left + 295 + 22 * (0.91 * x - 0.4 * z), 379 + 16 * (0.42 * x + 0.87 * z - 0.91 * (y - 4)))


def emitter_color(payload, index, dimmer=1.0):
    rgbw = payload[index:index + 4]
    return tuple(int(round(min(1, dimmer * (channel + rgbw[3]) / 255) ** (1 / 2.2) * 255))
                 for channel in rgbw[:3])


def draw_panel(image, left, name, payload, positions, movers, pixels):
    draw = ImageDraw.Draw(image)
    draw.rounded_rectangle((left, 137, left + 588, 603), 17, fill=COLORS['well'], outline=COLORS['edge'])
    draw.text((left + 19, 153), name, fill=COLORS['heading'], font=FONTS['panel'])
    for radius in (3, 6, 9):
        points = [panel_point((radius * math.cos(i * math.tau / 120), 0, radius * math.sin(i * math.tau / 120)), left)
                  for i in range(121)]
        draw.line(points, fill='#182c3a', width=1)
    for i, mover in enumerate(movers):
        point = panel_point(positions[pixels + i], left)
        aim = mover.get('aim')
        if aim:
            target = panel_point(aim, left)
            draw.line([point, target], fill='#244052', width=1)
    ordering = sorted(range(0, pixels, 3), key=lambda i: positions[i][2])
    for i in ordering:
        x, y = panel_point(positions[i], left)
        color = emitter_color(payload, 4 * i)
        draw.ellipse((x - 1.15, y - 1.15, x + 1.15, y + 1.15), fill=color)
    for i, _ in enumerate(movers):
        x, y = panel_point(positions[pixels + i], left)
        address = 4 * pixels + 12 * i
        color = emitter_color(payload, address, payload[address + 4] / 255)
        draw.ellipse((x - 2.4, y - 2.4, x + 2.4, y + 2.4), fill=color, outline='#d3e4f1')


def render(left, right, a, b, positions, pixels, stage):
    a_packets, a_bytes = left
    b_packets, b_bytes = right
    assert a_packets == b_packets
    i = b['frame']
    phases = STAGE_PHASES if stage else PHASES
    phase = phases[max(k for k in phases if k <= i)]
    marked = max(sum(record.values()) for record in b['marked']) if b['marked'] else 0
    image = Image.new('RGB', (1280, 720), COLORS['canvas'])
    draw = ImageDraw.Draw(image)
    draw.text((39, 28), 'Opaque fixture coverage replay', fill=COLORS['heading'], font=FONTS['title'])
    draw.text((40, 84), f'{pixels:,} RGBW pixels  /  64 moving heads  /  {len(b_packets)} ArtDMX universes',
              fill=COLORS['body'], font=FONTS['subtitle'])
    draw_panel(image, 40, 'Current Afterglow', a_bytes, positions, a['movers'], pixels)
    draw_panel(image, 652, 'Indexed coverage prototype', b_bytes, positions, b['movers'], pixels)
    draw.text((40, 621), f'FRAME {i + 1:02d}  /  {phase}', font=FONTS['meta'], fill=COLORS['heading'])
    draw.text((40, 661), 'Byte-for-byte match', fill=COLORS['match'], font=FONTS['detail'])
    detail = 'Full packed render and compact movement' if stage else f'{marked:,} packed components marked for validation only'
    draw.text((320, 661), detail,
              fill=COLORS['body'], font=FONTS['detail'])
    draw.text((931, 661), 'In-memory packets  /  replay clock', fill=COLORS['body'], font=FONTS['detail'])
    return image


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--stage', action='store_true')
    parser.add_argument('reference', type=Path)
    parser.add_argument('candidate', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    a = json.loads(args.reference.with_suffix('.json').read_text())
    b = json.loads(args.candidate.with_suffix('.json').read_text())
    positions = b['positions']
    assert a['positions'] == positions and len(a['frames']) == len(b['frames'])
    args.output.mkdir(parents=True, exist_ok=True)
    stem = 'indexed-coverage-frame-replay' if args.stage else 'indexed-coverage-host-replay'
    movie = args.output / f'{stem}.mp4'
    frame_stream = zip(read_capture(args.reference.with_suffix('.artdmx')),
                       read_capture(args.candidate.with_suffix('.artdmx')), a['frames'], b['frames'], strict=True)
    with subprocess.Popen([
        'ffmpeg', '-hide_banner', '-loglevel', 'error', '-y', '-f', 'rawvideo', '-pixel_format', 'rgb24',
        '-video_size', '1280x720', '-framerate', '3', '-i', 'pipe:0', '-vf', 'fps=24',
        '-c:v', 'libx264', '-threads', '1', '-pix_fmt', 'yuv420p', '-movflags', 'faststart', str(movie)
    ], stdin=subprocess.PIPE) as encoder:
        for i, (left, right, a_frame, b_frame) in enumerate(frame_stream):
            image = render(left, right, a_frame, b_frame, positions, b['pixels'], args.stage)
            if i == 2:
                image.save(args.output / f'{stem}.png')
            encoder.stdin.write(image.tobytes())
        encoder.stdin.close()
        if encoder.wait() != 0:
            raise SystemExit('ffmpeg could not encode the verified capture')


if __name__ == '__main__':
    main()
