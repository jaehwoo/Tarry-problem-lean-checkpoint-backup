"""Run inside nine/next with python3 -B preflight.py, or --check to compare an existing run."""
import json, math, os, resource, shutil, subprocess, sys
from fractions import Fraction
from pathlib import Path

os.chdir(Path(__file__).resolve().parent)
src = Path('../src')
degrees = range(10, 14)
verifier = Path('verify_regular_certificates.py')
resource.setrlimit(resource.RLIMIT_AS, (680000*1024,)*2)
os.environ.update(OMP_NUM_THREADS='1', OPENBLAS_NUM_THREADS='1', FLINT_NUM_THREADS='1')

def cases(k):
    tag = f"regular_degree_{k}" + ("_lifted" if k == 9 else "")
    return json.loads((src / f'{tag}_certificates.json').read_text())['cases']

if '--check' not in sys.argv:
    shutil.copyfile(src / verifier, verifier)
    for k in degrees:
        p = Path(f'regular_degree_{k}_certificates.json')
        if not p.exists():
            p.symlink_to(src / p)
        assert p.read_bytes() == (src / p).read_bytes()
    with open('run.log', 'w') as log:
        subprocess.run([sys.executable, '-B', str(verifier), *map(str, degrees)],
                       check=True, timeout=275, stdout=log)
assert verifier.read_bytes() == (src / verifier).read_bytes()

def dot(x, y):
    assert len(x) == len(y)
    return sum(a*b for a,b in zip(x,y))

def rows(c):
    return {(t, *mu) for t,mu in c['certificates'][0]['rows']}

for k, goal in zip(degrees, [819, 1139, 1544, 2046]):
    file = Path(f'regular_degree_{k}_exact_verification.json')
    data = json.loads(file.read_text())
    assert data == json.loads((src / file).read_text())
    assert file.read_bytes() == (src / file).read_bytes()
    old, new, exact = cases(k-1), cases(k), data['cases']
    assert len(old) == len(new) == len(exact) == 22
    assert min(Fraction(e['minimum_tail']) for e in exact) == data['uniform_tail'] == goal
    smallest = [i for i,e in enumerate(exact,1) if Fraction(e['minimum_tail']) == goal]
    assert smallest == [19]
    e = exact[18]
    assert [v for v,t in zip(e['vertices'],e['tail_values']) if Fraction(t)==goal] == [['0','1']]
    n = math.comb(k+2,2)
    inherited, lifts, obstructions = [], [], {}
    for i,(a,b,d) in enumerate(zip(old,new,exact),1):
        assert all(a[key]==b[key] for key in ('model','m','scale','net','bounds','ineq'))
        if rows(a) <= rows(b):
            inherited.append(i)
            if all(sum(mu)==k for _,*mu in rows(b)-rows(a)):
                lifts.append(i)
        # Even without independence/grade constraints, n distinct new homogeneous
        # rows must cost at least the n smallest weights at the existing times.
        r = a['certificates'][0]['R']
        for vertex in d['vertices']:
            v = [1, *map(Fraction,vertex)]
            s = [dot(line,v) for line in b['scale']]
            weights = [dot((x,y,k-x-y),s) for x in range(k+1) for y in range(k-x+1)]
            least = sum(sorted(weights*b['m'])[:n])
            upper = dot([data['chi']-x for x in r],s) - (b['m']-1)*dot(b['net'],v) - least
            if upper < goal:
                obstructions[i] = min(obstructions.get(i,goal),upper)
    assert lifts == [1,6]
    assert inherited == ([1,6] if k==10 else list(range(1,23)))
    print(k, 'byte-identical', 'N', data['N'], 'chi', data['chi'], 'minimum', goal,
          'case', 19, e['name'], '(0,1)', 'residue', e['det_mod_prime'])
    print('  old row sets retained', len(inherited), 'homogeneous lifts up to reordering', lifts)
    print('  obstructed cases and capacity upper bounds', ', '.join(f'{i} <= {q}' for i,q in obstructions.items()))

