"""Paper II, degree 11. Compare the original row order with the Lean bit fields."""
from collections import Counter
from fractions import Fraction
from hashlib import sha256
from itertools import product
from math import comb
from pathlib import Path
import json
import re

HERE = Path(__file__).resolve().parent
BASE = HERE.parent
K = 11
N = comb(K+3,3)-1
CHI = comb(K+3,4)
PRIME = 1000033
SOURCE = 'regular_degree_11_certificates.json'
REFERENCE = 'regular_degree_11_exact_verification.json'
MANIFEST = 'proof_certificate_manifest.json'
DIGEST = {
    MANIFEST: 'becc573a7346d3e75fff0ce7cb74a0f71d6d4274d372acdf0d6a5ddfc0dee65e',
    SOURCE: 'c59abed78a3d9e1cc37e9c78680e48c36182e678a1f6c990146ada503fa768b2',
    REFERENCE: '80868b851a22e7c0aa45c6834b0089229e6170210124b0c1ffec53a27f0c7445',
}
MODELS = 'L Q P Q M L R Q Q Mf Mf Pf Pf Q Pa Q Me Me Le Q R Q'.split()
SAMPLES = [4,3,4,3,5,5,4,4,4,4,4,4,4,4,4,3,4,4,4,3,4,4]
BASIS = [(x,y,d-x-y) for d in range(1,K+1) for x in range(d+1) for y in range(d-x+1)]
INDEX = {e:j for j,e in enumerate(BASIS)}

def read(name):
    roots = [HERE, BASE/'src', BASE/'proof', BASE/'parent']
    if HERE.name == 'gen':
        roots += [BASE/'finite',BASE/'scale',BASE.parent/'out68'/'src',BASE.parent/'out68'/'parent']
    existing = [p/name for p in roots if (p/name).is_file()]
    if not existing:
        raise FileNotFoundError(name)
    data = existing[0].read_bytes()
    if name in DIGEST:
        assert all(sha256(p.read_bytes()).hexdigest() == DIGEST[name] for p in existing), name
    return data.decode()

def slot(e):
    x,y,z = e
    return x+12*y+144*z

def grade(model,e):
    x,y,z = e
    return {'L':x+y+z, 'Mf':x+y, 'Pf':y, 'Pa':z, 'Me':x+z}.get(model,0)

def sums(indices):
    return [sum(e[j] for e in indices) for j in range(3)]

def parse_words(s):
    pairs = re.findall(r'^  \| (\d+) => (0x[0-9a-f]+)$',s,re.M)
    assert [int(i) for i,w in pairs] == list(range(1,23))
    return [int(w,16) for i,w in pairs]

def check_basis(data, basis):
    assert len(INDEX) == len(BASIS) == N == 363
    assert sums(BASIS) == [CHI]*3 == [1001]*3
    assert sum(map(sum,BASIS)) == 3003
    w = int(re.search(r'def inputDigits : ℕ := (0x[0-9a-f]+)', data)[1],16)
    assert w >> (12*N) == 0
    assert [((w >> (12*j+8)) % 16,(w >> (12*j+4)) % 16,(w >> (12*j)) % 16)
            for j in range(N)] == BASIS
    inv = int(re.search(r'def inputInverse .*?\(0x([0-9a-f]+)', basis,re.S)[1],16)
    assert inv == sum(j << (10*slot(e)) for j,e in enumerate(BASIS))
    assert {slot(v) for v in product(range(12),repeat=3)} == set(range(1728))
    assert max(map(slot,BASIS)) == 1584
    # The preceding radix would identify x^11 and y.
    assert len({x+11*y+121*z for x,y,z in BASIS}) < N
    assert slot((11,0,0)) != slot((0,1,0))
    assert 'v.1+12*v.2.1+144*v.2.2' in read('HLPacking.lean').replace(' ','')
    assert 'e.1+12*e.2.1+144*e.2.2' in read('HLPackBase.lean').replace(' ','')
    assert '306^11 < B' in read('HLPackDigits.lean') and 306**11 < 2**96
    assert '((e >>> 8) % 16, (e >>> 4) % 16, e % 16)' in data
    assert '((r >>> 9) % 8, r % 512)' in data
    assert '(inverseDigits i >>> (10*(363*a.1 + a.2))) % 1024' in basis
    assert '(10*(v.1+12*v.2.1+144*v.2.2))) % 1024' in basis

def check_rows(rows,m,w,inv):
    assert len(rows) == len(set(rows)) == N and w >> (12*N) == 0
    assert {t for t,e in rows} == set(range(m))
    assert all(e in INDEX and 0 <= t < m <= 5 for t,e in rows)
    assert inv >> (10*N*m) == 0
    for j,(t,e) in enumerate(rows):
        code = (w >> (12*j)) % 4096
        time,col = code >> 9,code % 512
        assert col < N and (time,col) == (t,INDEX[e])
        assert (inv >> (10*(N*time+col))) % 1024 == j+1
    assert inv == sum((j+1) << (10*(N*t+INDEX[e])) for j,(t,e) in enumerate(rows))

def printed_costs():
    lines = re.findall(r'^  \| (\d+) => ([+*xyz0-9 -]+)$',read('HLScaleProof.lean'),re.M)
    assert [int(i) for i,eq in lines] == list(range(1,23))
    def coefficients(line):
        result = [0]*4
        for term in line.replace(' ','').replace('-','+-').split('+'):
            k,star,var = term.partition('*')
            j = 'xyz'.index(var)+1 if star else 0
            result[j] += int(k)
        return result
    return [coefficients(eq) for _,eq in lines]

def check_case(i,c,ref,w,inv,record,price):
    model,m = c['model'],c['m']
    assert (model,m) == (MODELS[i-1],SAMPLES[i-1])
    assert ref['name'] == c['name']
    cert, = c['certificates']
    rows = [(t,tuple(e)) for t,e in cert['rows']]
    check_rows(rows,m,w,inv)
    outputs = [e for t,e in rows]
    assert Counter(grade(model,e) for e in outputs) == Counter(grade(model,e) for e in BASIS)
    R = sums(outputs)
    assert R == cert['R'] == ref['R']
    assert record == (i,*R,ref['det_mod_prime'],int(ref['minimum_tail']))
    assert 0 < record[4] < PRIME
    # Multiply the coordinate weights once per occurrence in each column and output.
    # The constant term is entry zero of each affine cost vector.
    dim = len(c['bounds'])+1
    x,y,z = c['scale']
    assert all(len(v)==dim for v in (x,y,z,c['net']))
    def total(indices,l):
        return sum(a*x[l]+b*y[l]+d*z[l] for a,b,d in indices)
    gain = [total(BASIS,l)-total(outputs,l) for l in range(dim)]
    assert gain == cert['delta']
    tail = [a-(m-1)*b for a,b in zip(gain,c['net'])]
    assert tail == cert['tail'] == ref['tail']
    assert price == tail + [0]*(4-dim)
    values = [tail[0]+sum(cj*Fraction(t) for cj,t in zip(tail[1:],v)) for v in ref['vertices']]
    assert values == list(map(Fraction,ref['tail_values']))
    assert min(values) == record[-1] > CHI+2
    # Corruption checks preserve the original objects and include a row-order transposition.
    mutations = [
        (rows[:1]+rows[:1]+rows[2:], w, inv),
        ([(m,rows[0][1])]+rows[1:], w, inv),
        ([(rows[0][0],(0,0,12))]+rows[1:], w, inv),
        (rows[1::-1]+rows[2:], w, inv),
        (rows, w ^ 1, inv),
        (rows, w, inv ^ 1),
    ]
    for r,u,v in mutations:
        try:
            check_rows(r,m,u,v)
        except AssertionError:
            continue
        raise AssertionError((i,'undetected corruption'))
    return rows

def main():
    assert json.loads(read(MANIFEST))['sha256'][SOURCE] == DIGEST[SOURCE]
    original = json.loads(read(SOURCE))
    ref = json.loads(read(REFERENCE))
    assert original['k'] == ref['k'] == K and ref['N'] == N and ref['chi'] == CHI
    assert ref['prime'] == PRIME and ref['uniform_tail'] == 1139
    data,basis = read('HLRowData.lean'), read('HLRowBasis.lean')
    check_basis(data,basis)
    ledger = [tuple([int(i)]+list(map(int,q.split(','))))
              for i,q in re.findall(r'^  \| (\d+) => ⟨([0-9, ]+)⟩$',read('HLScaleData.lean'),re.M)]
    # Paper II, II1617–1627, column k = 11, revision 6bf5a8b1704dea0bd63164dfa562b0e570dec384.
    assert [r[-1] for r in ledger] == [1725, 1809, 1708, 1932, 1373, 1266, 1154, 1319, 1186, 1290, 1278, 1711, 1705, 1807, 1708, 1484, 1290, 1290, 1139, 1154, 1154, 1256]
    inputs = [original['cases'], ref['cases'], parse_words(data),parse_words(basis),ledger,printed_costs()]
    assert all(len(t)==22 for t in inputs)
    rows = [check_case(i,*v) for i,v in enumerate(zip(*inputs),1)]
    assert [(i+1,j+1) for j in range(22) for i in range(j) if rows[i]==rows[j]] == [(10,11),(17,18),(7,21)]
    assert rows[11] != rows[12] and set(rows[11])==set(rows[12])
    assert [i for i,*r in ledger if r[-1]==1139] == [19]
    print('PASS original degree-eleven input and verification hashes, 363 inputs, 7986 ordered rows and inverse addresses')
    print('PASS 1728 unique slots, 96-bit digit bound, 22 sample sets, grades, coordinate multiplicities, net costs and minima')
    print('PASS 132 corruption checks including transpositions, duplicate rows, invalid exponents, times and damaged bit fields')

if __name__ == '__main__':
    main()
