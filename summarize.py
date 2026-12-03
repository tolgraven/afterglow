#!/usr/bin/env python3
import argparse
import json
import math
import re
from pathlib import Path

MODES = ['overlap', 'disjoint', 'canonical']
TRIALS = ['A1', 'B1', 'B2', 'A2']
METRICS = ['cpu-ms', 'wall-ms', 'bytes', 'tick-ms', 'publish-ms']


def load(path):
    return json.loads(path.read_text())


def stable_fault(value):
    if isinstance(value, list):
        return [stable_fault(item) for item in value]
    if not isinstance(value, dict):
        return value
    frame = {key: stable_fault(item) for key, item in value.items()}
    if (isinstance(frame.get('class'), str) and isinstance(frame.get('method'), str)
            and str(frame.get('file')).endswith('.clj') and isinstance(frame.get('line'), int)):
        frame['class'] = re.sub(r'(?<=\$fn__)\d+', 'N', frame['class'])
    return frame


def verify_pair(root, mode):
    reference = root / f'replay-reference-{mode}'
    candidate = root / f'replay-candidate-{mode}'
    a, b = [load(p.with_suffix('.json')) for p in (reference, candidate)]
    assert a['positions'] == b['positions']
    assert a['pixels'] == b['pixels'] and a['movers'] == b['movers']
    assert reference.with_suffix('.artdmx').read_bytes() == candidate.with_suffix('.artdmx').read_bytes()
    counts = []
    packets = 0
    compact_bytes = 0
    for baseline, actual in zip(a['frames'], b['frames'], strict=True):
        assert baseline.keys() == actual.keys()
        assert stable_fault(baseline['fault']) == stable_fault(actual['fault'])
        for key in set(actual) - {'marked', 'fault', 'raw-digests'}:
            assert baseline[key] == actual[key], (mode, actual['frame'], key)
        per_attempt = [sum(attempt.values()) for attempt in actual['marked']]
        counts.append(max(per_attempt, default=0))
        packets += actual['packets']
        compact_bytes += actual['compact']['size']
    assert len(counts) == 12, mode
    if mode == 'overlap':
        assert counts[0] > 0
        assert counts[6] == 0
        assert b['frames'][2]['fault']['reload-fault']['stage'] == 'evaluate'
        assert b['frames'][3]['fault']['effect-version'] == 3
    else:
        assert all(count == 0 for count in counts), (mode, counts)
    return {
        'frames': len(counts),
        'restore': b['frames'][8]['restore'],
        'raw_digest_differences': [x['frame'] for x, y in zip(a['frames'], b['frames'], strict=True)
                                   if x['raw-digests'] != y['raw-digests']],
        'fully_equal_packets': packets,
        'fully_equal_compact_bytes': compact_bytes,
        'indexed_component_marks': counts,
        'fault_events': [{
            'frame': frame['frame'],
            'fault': frame['fault'],
            'attempt_marks': frame['marked'],
        } for frame in b['frames'] if (frame['fault'] or {}).get('reload-fault')],
    }


def distribution(xs):
    xs = sorted(xs)
    return {f'p{p}': xs[math.ceil(p / 100 * len(xs)) - 1] for p in [50, 95, 99]}


def summarize_timing(root, mode):
    lanes = {trial: load(root / f'timing-{trial}-{mode}.json') for trial in TRIALS}
    expected = [(row['frame'], row['artdmx']) for row in lanes['A1']['samples']]
    for trial in TRIALS:
        assert [(row['frame'], row['artdmx']) for row in lanes[trial]['samples']] == expected, (mode, trial)
    by_variant = {
        variant: {
            metric: distribution([
                row[metric]
                for trial in TRIALS if trial.startswith(variant)
                for row in lanes[trial]['samples']
            ]) for metric in METRICS
        } for variant in ['A', 'B']
    }
    return {
        'ab_serial_order': TRIALS,
        'matched_timed_frame_pairs': len(expected) * 2,
        'warmup_per_lane': lanes['A1']['warmup'],
        'samples_per_lane': len(expected),
        'thread_count': {trial: lanes[trial]['threads'] for trial in TRIALS},
        'timing': by_variant,
        'distributions_per_trial': {trial: lanes[trial]['distributions'] for trial in TRIALS},
    }


def summarize_frames(root, modes):
    output = {}
    for case in load(root / 'frame-pair.json'):
        mode = case['mode']
        if mode not in modes:
            continue
        output[mode] = {
            'matching_render_pairs_including_warmup': case['warmup'] + len(case['samples']),
            'universes_per_frame': case['samples'][0]['universes'],
            'timing': {
                lane: {
                    metric: distribution([sample[lane][metric] for sample in case['samples']])
                    for metric in ['cpu-ms', 'wall-ms', 'bytes']
                } for lane in ['a', 'b']
            },
            'candidate_minus_reference': {
                metric: distribution([sample['b'][metric] - sample['a'][metric] for sample in case['samples']])
                for metric in ['cpu-ms', 'wall-ms', 'bytes']
            },
        }
    return output


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('scope', choices=['replay', 'timing', 'frame'])
    parser.add_argument('modes', nargs='*', choices=MODES)
    parser.add_argument('--results', type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    modes = args.modes or MODES
    root = args.results
    if args.scope == 'replay':
        data = {mode: verify_pair(root, mode) for mode in modes}
    elif args.scope == 'timing':
        data = {mode: summarize_timing(root, mode) for mode in modes}
    else:
        data = summarize_frames(root, modes)
    text = json.dumps(data, indent=2, sort_keys=True) + '\n'
    (root / f'{args.scope}-summary.json').write_text(text)
    print(text)


if __name__ == '__main__':
    main()
