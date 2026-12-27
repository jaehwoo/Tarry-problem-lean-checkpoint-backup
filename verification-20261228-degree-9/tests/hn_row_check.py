"""Compare the lifted output words to the certificate data. Columns use total-degree order."""
from pathlib import Path
import json,hashlib,re
from collections import Counter
base=Path(__file__).resolve().parent

def path(name):
    for p in (base,base.parent/'src',base.parent/'parent',base.parent/'proof',base.parent.parent/'out66'/'parent'):
        if (p/name).is_file():
            return p/name
    raise FileNotFoundError(name)

manifest=json.loads(path("proof_certificate_manifest.json").read_text())
def data(name):
    p=path(name)
    assert hashlib.sha256(p.read_bytes()).hexdigest()==manifest['sha256'][name]
    return json.loads(p.read_text())['cases']

bn=manifest['degree_nine_proof_input']
assert bn=='regular_degree_9_lifted_certificates.json'
b=data(bn)
a=data('regular_degree_8_certificates.json')
assert len(a)==len(b)==22
exps=[(x,y,d-x-y) for d in range(1,10) for x in range(d+1) for y in range(d-x+1)]
old=exps[:164]
new=exps[164:]
assert len(new)==55 and new==[(x,y,9-x-y) for x in range(10) for y in range(10-x)]
assert [sum(t[j] for t in exps) for j in range(3)]==[495]*3

def grade(s,t):
    x,y,z=t
    return {'L':x+y+z,'Mf':x+y,'Pf':y,'Pa':z,'Me':x+z}.get(s,0)

def check(i,C,c):
    assert C['m']==c['m'] and c['model']==C['model']
    rows=c['certificates'][0]['rows']
    assert rows[:164]==C['certificates'][0]['rows'] and len(rows)==219
    assert set(t for t,q in rows)==set(range(c['m']))
    assert len({(t,tuple(q)) for t,q in rows})==219
    assert all(tuple(q) in new for t,q in rows[164:])
    assert [sum(q[j] for t,q in rows) for j in range(3)]==c['certificates'][0]['R']
    s=c['model']
    for rr,basis in [(rows,exps),(rows[164:],new)]:
        assert Counter(grade(s,exp) for exp in basis)==Counter(grade(s,q) for _,q in rr)
    return [(t,new.index(tuple(q))) for t,q in rows[164:]]

words=[check(i,C,c) for i,(C,c) in enumerate(zip(a,b),1)]
assert words[15]!=words[19] and b[15]['m']==b[19]['m']==3
assert words[1]!=words[3] and words[7]!=words[8]
def preflight():
    for i in (1,7,20,22):
        from copy import deepcopy
        for mode in ('duplicate','lower','time','switch'):
            c=deepcopy(b[i-1])
            rows=c['certificates'][0]['rows']
            if mode=='duplicate': rows[-1]=rows[-2]
            if mode=='lower': rows[-1][1]=[0,0,8]
            if mode=='time': rows[-1][0]=c['m']
            if mode=='switch': rows[163],rows[164]=rows[164],rows[163]
            try:
                check(i,a[i-1],c)
            except AssertionError:
                continue
            raise AssertionError((i,mode))
    print("PASS all 22 degree-eight prefixes, homogeneous extensions, grades, times, sums and 16 corruption controls")

def decode(word,n):
    return [(word>>(12*j))%4096 for j in range(n)]

def verify_words():
    t=path('HNRowData.lean').read_text()
    raw=re.findall(r'0x([0-9a-f]+)',t)
    assert len(raw)==23
    assert decode(int(raw[0],16),55)==[256*x+16*y+z for x,y,z in new]
    for case,word in zip(words,raw[1:]):
        assert decode(int(word,16),55)==[256*t+j for t,j in case]
    t=path('HNRowBasis.lean').read_text()
    for i,case in enumerate(words,1):
        r=re.search(r'  \| '+str(i)+r' => 0x([0-9a-f]+)',t)
        assert r
        assert int(r.group(1),16)==sum((l+1)<<(8*(55*t+z)) for l,(t,z) in enumerate(case))
    t=path('HEInputs.lean').read_text()
    r=re.search(r'  \| 8 => 0x([0-9a-f]+)',t)
    assert r
    assert decode(int(r.group(1),16),164)==[256*x+16*y+z for x,y,z in old]
    t=path('HERows.lean').read_text()
    for i,c in enumerate(a,1):
        r=re.search(r'  \| 8, '+str(i)+r' => 0x([0-9a-f]+)',t)
        assert r
        assert decode(int(r.group(1),16),164)==[256*t+old.index(tuple(q)) for t,q in c['certificates'][0]['rows']]
    print("PASS all 219 input words, 22 × (164 + 55) row words in original order and 22 homogeneous inverses")

if __name__=="__main__":
    preflight()
    verify_words()
