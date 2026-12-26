"""Crosscheck the coefficient/index transcription against the frozen Supplement."""
from exact import *
s4=Path(__file__).resolve().with_name('D4Core.lean').read_text()
a=s4.split('def inputIndex ')[1].split('theorem inputIndex_bijective')[0]
inputs=[tuple(map(int,row.split(','))) for row in re.findall(r'⟨!\[([0-9,]+)\]',a)]
assert inputs==cols(4)
a=s4.split('def literalRows ')[1].split('theorem literalRows_injective')[0]
r=s4.split('def exponents ')[1].split('theorem rowExponentSums')[0]
b=s4.split('def expectedQ ')[1].split('noncomputable def expected ')[0]
for m in models:
 item=lambda txt:txt.split('| .'+m.lower()+' => ')[1].split('| .')[0].strip()
 rows,want=table(m)
 lean=[(int(i),*inputs[int(j)]) for i,j in re.findall(r'\((\d+), inputIndex (\d+)\)',item(a))]
 assert lean==rows,m
 assert tuple(map(int,re.findall(r'\d+',item(r))))==tuple(sum(row[i] for row in rows) for i in [1,2,3])
 assert Rational(*map(int,re.findall(r'\d+',item(b))))==want,m
 print('S835, S878–963',m,'all 34 rows in order, three weights and exact determinant magnitude match')
print('Input and row orders agree. The affine substitution formulas are checked separately.')
