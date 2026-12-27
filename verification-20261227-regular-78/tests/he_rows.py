"""S1371–1387. Decode Lean's hexadecimal arrays and compare with the fixed JSONs."""
import hashlib
import json
import math
from pathlib import Path
import re

root = Path(__file__).resolve().parent
def source(name):
    return next((d/name).read_bytes() for d in
                (root, root.parent/'src', root.parent/'proof', root.parent/'parent')
                if (d/name).is_file())

expected = {
    7: '6f6794e3d1a858c62ff1d4c3c9e5d457b5a29da43eb37812acfad7ea64138384',
    8: '2ac028a3e99f63e307399360925442f21b45724a655f73738b35bb9239b13c1a',
}
inputs = {int(k): h for k,h in re.findall(r'\| (\d+) => 0x([0-9a-fA-F]+)',source('HEInputs.lean').decode())}
def table(name):
    data = re.findall(r'\| (\d+), (\d+) => 0x([0-9a-fA-F]+)',source(name).decode())
    assert len(data) == 44
    return {(int(k),int(i)): int(v,16) for k,i,v in data}

rows = table('HERows.lean')
inverse = table('HECheckRows.lean')
grades = {'L': sum,'Mf': lambda v: v[0]+v[1],'Pf': lambda v: v[1],
          'Pa': lambda v: v[2],'Me': lambda v: v[0]+v[2]}
models = 'L Q P Q M L R Q Q Mf Mf Pf Pf Q Pa Q Me Me Le Q R Q'.split()
nrows = 0
for k in (7,8):
    raw = source(f'regular_degree_{k}_certificates.json')
    assert hashlib.sha256(raw).hexdigest() == expected[k]
    data = json.loads(raw)
    assert data['k'] == k and len(data['cases']) == 22
    mons = [[x,y,n-x-y] for n in range(1,k+1) for x in range(n+1) for y in range(n-x+1)]
    n = math.comb(k+3,3)-1
    assert len(mons) == n and len(inputs[k]) == 3*n
    assert list(reversed([[int(a,16) for a in t] for t in re.findall('...',inputs[k])])) == mons
    assert [sum(v[d] for v in mons) for d in range(3)] == [math.comb(k+3,4)]*3
    graded = 0
    for i,c in enumerate(data['cases'],1):
        model = c['model']
        assert model == models[i-1]
        [cert] = c['certificates']
        packed = rows[k,i]
        assert packed >> (12*n) == 0
        decoded = []
        for j in range(n):
            z = (packed >> (12*j)) & 4095
            t,u = divmod(z,256)
            assert t < c['m'] and u < n and (inverse[k,i] >> (8*z)) & 255 == j
            decoded.append([t,mons[u]])
        assert decoded == cert['rows']
        assert len(set((t,*v) for t,v in decoded)) == n
        assert set(t for t,_ in decoded) == set(range(c['m']))
        assert [sum(v[d] for _,v in decoded) for d in range(3)] == cert['R']
        if model in grades:
            grade = grades[model]
            assert sorted(map(grade,mons)) == sorted(grade(v) for _,v in decoded)
            graded += 1
        nrows += n
    assert graded == 9
    print(f'PASS k={k}: exact {n}-column input order, 22 ordered row lists and inverses, all sample ranges, output sums and nine grade histograms.')
assert nrows == 6226
print('PASS all 6226 ordered pairs against the two JSON files with SHA-256 values from the supplied manifest.')
