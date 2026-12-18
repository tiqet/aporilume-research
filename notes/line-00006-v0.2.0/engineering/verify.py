"""Recalculate recorded outcomes. Never invoke timing or transport drivers."""
import csv
from contextlib import redirect_stdout
from hashlib import sha256
from io import StringIO
from pathlib import Path
from statistics import median
import subprocess

from .simulations import certified44 as guard, guard40, heads46, relay48, relay50, report46, report48
from .simulations.veto import VetoScheduler

DATA = Path(__file__).with_name('data')


def rows(name):
    with (DATA / name).open() as f:
        return list(csv.DictReader(f))


def digest(data):
    return sha256(data).hexdigest()


def panels():
    for panel in ('dev', 'fresh', 'stress'):
        inputs = {(str(p), str(int(skew)), str(seed)): digest(repr(args).encode())
                  for p, skew, seed, args in guard40.inputs(panel)}
        table = rows(f'guard40-{panel}.csv')
        for r in table:
            assert r['digest'] == inputs[r['param'], r['offset'], r['sample']]
            assert int(r['loss']) == 0
            if r['passes']:
                assert median(map(int, r['passes'].split(':'))) == int(r['ns'])
        print('Guard', panel, len(table), 'rows')
    ordinary = rows('certified44-ordinary.csv')
    stress = rows('certified44-stress.csv')
    assert (len(ordinary), len(stress)) == (96, 24)
    for name in guard.NAMES:
        group = [r for r in ordinary if r['name'] == name]
        for r in group:
            for k in ('cpu', 'wall'):
                assert median(map(int, r[k+'_passes'].split(':'))) == int(r[k])
        def total(k):
            return sum(int(r[k]) for r in group)
        assert len(group) == 16 and total('hops') == 495300 and total('loss') == 0
        print(name, 'CPU/wall ns per hop', *(round(total(k)/total('hops'), 2)
              for k in ('cpu', 'wall')), 'changed', total('changed'), 'visited', total('visited'))
    return ordinary, stress


def replay_guard(ordinary, stress):
    groups = [(p, s) for p in (64, 56) for s in (0, 1)]
    for expected in rows('veto.csv'):
        name = expected['policy']
        results = {}
        for r in ordinary + stress:
            if r['name'] != 'Greedy':
                continue
            p, s, seed = int(r['param']), int(r['skew']), r['sample']
            args = (guard.stress(p, s, seed == 'stream') if p == 9 else
                    guard.ordinary(p, s, int(seed)))
            assert digest(repr(args).encode()) == r['digest']
            if name == 'Veto':
                for ref in ordinary + stress:
                    if ref['digest'] == r['digest']:
                        got, _ = guard.replay(ref['name'], args)
                        assert all(str(v) == ref[k] for k, v in got.items()), ref
            results[p, s, seed] = guard.replay(name, args, scheduler=VetoScheduler)[0], r
        ratios = [round(median(m[k]/int(base[k]) for key, (m, base) in results.items()
                               if key[:2] == g), 5) for k in ('max', 'p99') for g in groups]
        counts = [sum(m[k] for (p, s, _), (m, _) in results.items() if p != 9)
                  for k in ('visited', 'vetoes')]
        maxima = [max(results[9, s, seed][0]['max'] for seed in ('wave', 'stream'))
                  for s in (0, 1)]
        values = ratios + counts + maxima
        print(name, values)
        assert values == list(map(float, list(expected.values())[1:])), expected


def queues(exe):
    folder = DATA / 'heads46'
    result = StringIO()
    with redirect_stdout(result):
        report46.report(folder)
    assert result.getvalue() == (folder / 'paired.csv').read_text()
    for r in rows('second.csv'):
        ratios = list(map(float, list(r.values())[1:]))
        passed = max(ratios[:4]) <= 1.05 and max(ratios[4:]) <= .90
        assert passed == (r['policy'] != 'GuardP')
        print('Second environment, run:', r['policy'], 'PASS' if passed else 'FAIL')
    if not exe:
        return
    manifest = iter(rows('heads46/oracle.csv'))
    checks = []
    for panel in ('small', 'panel'):
        for name, args in heads46.cases(panel):
            data, headers = heads46.emit(args)
            for h in headers:
                assert next(manifest) == dict(case=name, trace=digest(data),
                                              **{k: str(v) for k, v in h.items()})
            output = subprocess.check_output([exe, 'check'], input=data)
            checks.extend(name+','+line for line in output.decode().splitlines())
    assert next(manifest, None) is None
    assert sorted(checks) == sorted((folder / 'fast.csv').read_text().splitlines())
    print(len(checks), 'C checks match the Python oracle and recorded rows')


def relay():
    offers: dict = dict(relay48.cases(False))
    offers.update(relay48.cases(True))
    hashes = {k: digest(relay48.encode(args)) for k, args in offers.items()}
    assert relay50.HASHES.items() <= hashes.items()
    first = DATA / 'relay48'
    for build in ('fast', 'debug', 'san', 'fast_check'):
        table = rows(f'relay48/{build}.csv')
        assert len(table) == (19 if build == 'fast' else 4)
        for r in table:
            assert r['offers'] == hashes[r['case']] and int(r['drops']) == 0
    result = StringIO()
    decision = report48.summary(report48.load(first / 'fast.csv'), result)
    assert not decision['ordinary_complete'] and not decision['pair_complete']
    assert result.getvalue() == (first / 'single.csv').read_text()
    attempts = rows('relay50/attempts.csv')
    trials = {r['trial']: r for r in rows('relay50/trials.csv')}
    failures = {'bad-id', 'bad-pos', 'bad-dest', 'bad-free', 'duplicate', 'route', 'pause-fixed'}
    assert len(attempts) == 14 and len(trials) == 7
    assert {r['trial'] for r in attempts} == failures | set(trials)
    for r in attempts:
        name = r['trial']
        assert int(r['exit']) == (2 if name in failures else 0)
        if name.startswith('pause') or name in relay50.HASHES:
            assert r['input'] == hashes['ordinary' if name.startswith('pause') else name]
    edges = rows('relay50/edges.csv')
    assert len(edges) == 89
    for name in ('pause-visits', *relay50.HASHES):
        jobs, offsets, prop = args = offers['ordinary' if name == 'pause-visits' else name]
        trial = trials[name]
        assert int(trial['delivered']) == len(jobs) and trial['drops'] == trial['retries'] == '0'
        assert int(trial['transferred']) == sum((d-s)*n*64 for _, s, d, n in jobs)
        local = [r for r in edges if r['trial'] == name]
        assert len(local) == len(offsets)-1
        assert sum(int(r['hops']) for r in local) == int(trial['hops'])
        assert max(int(r['peak']) for r in local) == int(trial['peak'])
        margins = []
        for j, (r, cap) in enumerate(zip(local, relay50.capacities(args))):
            work = [n+prop for _, s, d, n in jobs if s <= j < d]
            assert int(r['edge']) == j and int(r['cap']) == cap >= int(r['peak'])
            assert len(work) == int(r['hops'])
            assert sum(work)*relay48.SCALE == int(r['work_ns'])
            horizon = 76800 if name in ('ordinary', 'pause-visits') else max(x[0] for x in jobs)+1
            assert horizon == int(r['horizon'])
            margin = horizon*relay48.SCALE-sum(int(r[k]) for k in ('work_ns', 'late_ns', 'socket_ns'))
            assert margin == int(r['margin_ns'])
            margins.append(margin)
        if name == 'ordinary':
            assert [j for j, m in enumerate(margins) if m < 0] == list(range(2, 10))
            assert margins[9] == -350592668
        print(name, 'delivered', trial['delivered'], 'peak', trial['peak'], 'min margin ns', min(margins))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--replay', action='store_true', help='recompute certificate and veto decisions')
    parser.add_argument('--check-c', metavar='EXE', help='check generated traces with a local heads46 build')
    options = parser.parse_args()
    ordinary, stress = panels()
    relay()
    queues(options.check_c)
    if options.replay:
        replay_guard(ordinary, stress)
    print('Recorded outcomes verified; FAIL denotes a missed experimental gate.')
