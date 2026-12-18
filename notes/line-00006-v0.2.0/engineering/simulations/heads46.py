"""Regenerate immutable edge calendars with the scan-checked Python oracle."""
import csv
from hashlib import sha256
from pathlib import Path
import sys

from .certified44 import dense, ordinary, replay
from .virtual38 import stress


POLICIES = ('Greedy', 'GuardP', 'C8')


def cases(panel):
    if panel == 'small':
        yield 'boundary', ([(0, 0, 2, 1)]*12 + [(0, 0, 1, 24)]*8 +
                           [(192, 0, 2, 8), (384, 0, 2, 8), (800, 1, 2, 1)], [-6, 6, 0], 1)
        yield 'ties', ([(0, 0, 1, 24), (24, 0, 2, 1)]*16 + [(0, 1, 2, 8)]*6, [0]*3, 0)
        for i, args in enumerate(dense()):
            yield f'dense{i}', args
    elif panel == 'panel':
        for seed in (440401, 460007, 460021):
            for p in (64, 56):
                for skew in (0, 1):
                    yield f'o{p}_{skew}_{seed}', ordinary(p, skew, seed)
        for m in (9, 11):
            for mixed in (0, 1):
                yield f'wave{m}_{mixed}', stress(m, mixed, False)
                if m == 9:
                    yield f'stream{m}_{mixed}', stress(m, mixed, True)
    else:
        raise ValueError(panel)


def check_order(keys):
    if any(left >= right for left, right in zip(keys, keys[1:])):
        raise ValueError('nonmonotone flow')


def emit(args):
    jobs, offsets, _ = args
    k = len(offsets)-1
    headers, parts = [], []
    for policy in POLICIES:
        metrics, traces = replay(policy, args)
        lines, ids = [], []
        for j, steps in enumerate(traces):
            prev = {}
            for batch, tick, winner in steps:
                lines.append(f'{j} {tick} {winner} {len(batch)}\n')
                ids.append(winner)
                for release, i, d in batch:
                    s = jobs[i][1]
                    key = (release-24*d, i)
                    if (s, d) in prev:
                        check_order([prev[s, d], key])
                    prev[s, d] = key
                    lines.append(f'{release} {i} {s} {d}\n')
        assert len(ids) == metrics['hops']
        parts.append(''.join(lines).encode('ascii'))
        headers.append(dict(policy=policy, packets=len(jobs), **metrics,
                            ids=sha256(repr(ids).encode()).hexdigest()))
    assert len({h['hops'] for h in headers}) == 1
    return f'{k} {len(jobs)} {headers[0]["hops"]}\n'.encode()+b''.join(parts), headers


def main(folder):
    writer = None
    for panel in ('small', 'panel'):
        for name, args in cases(panel):
            data, headers = emit(args)
            (folder / f'{name}.trace').write_bytes(data)
            for header in headers:
                row = dict(case=name, trace=sha256(data).hexdigest(), **header)
                if writer is None:
                    writer = csv.DictWriter(sys.stdout, fieldnames=list(row), lineterminator='\n')
                    writer.writeheader()
                writer.writerow(row)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    main(Path(sys.argv[1]))
