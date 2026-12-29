"""Paper II, II1592–1632. Check the D-omitted cases 1–9 exactly."""

import json
import re
from fractions import Fraction as Q
from itertools import product
from math import comb, prod
from pathlib import Path

root = Path(__file__).resolve().parent
cs = 'L4 Q3 P4 Q3T M5 L5 R4 Q4 Q4S'.split()
rows = 'shear shearQ terminal terminalQ mixed mixedL mixedR mixedQ mixedSmall'.split()
minima = (1725, 1809, 1708, 1932, 1373, 1266, 1154, 1319, 1186)
target = 1139


def locate(name):
    dirs = (root, root.parent / 'src', root.parent / 'proof', root.parent / 'parent', root.parents[1] / 'out68' / 'src')
    return next(p / name for p in dirs if (p / name).is_file())


def slopes(i, h, v, w):
    # TerminalQ uses W = H in the exponent table. MixedSmall uses V = uw.
    return [[h], [h, w], [h], [h+w, v], [h], [h, v], [h, w], [h, v, w], [h, v, v+w]][i]


def values(k):
    c = comb(k+3, 4)
    dimension = comb(k+3, 3)-1
    assert (k, c, dimension) == (11, 1001, 363)
    old = json.loads(locate('regular_degree_10_certificates.json').read_text())['cases']
    new = json.loads(locate('regular_degree_11_certificates.json').read_text())['cases']
    assert len(old) == len(new) == 22
    gain, cost, rr, ms = [], [], [], []
    for i, case in enumerate(new[:9]):
        a, = case['certificates']
        m = case['m']
        r = [sum(mu[j] for _, mu in a['rows']) for j in range(3)]
        assert not a.get('lift_from_degree',False)
        assert old[i]['m'] == m and old[i]['model'] == case['model']
        older = {(t, *mu) for t, mu in old[i]['certificates'][0]['rows']}
        newer = {(t, *mu) for t, mu in a['rows']}
        assert older < newer and len(newer - older) == comb(k+2, 2)
        assert all(sum(row[1:]) == k for row in (newer - older)) == (i in (0,5))
        assert len(a['rows']) == len({(t, *mu) for t, mu in a['rows']}) == dimension
        assert {t for t, mu in a['rows']} == set(range(m))
        assert all(len(mu) == 3 and min(mu) >= 0 and 1 <= sum(mu) <= k for t, mu in a['rows'])
        assert case['model'] == cs[i][0] and m == int(cs[i][1]) and a['R'] == r
        x, y, z = [c-u for u in r]
        f = 3*(m-1)
        h, v, w = [
            (2*x+y, 0, 0), (2*x+y, 0, x+y+z), (2*y+z, 0, 0), (x+y, x, x+y+z),
            (x+y, 0, 0), (x+y, x, 0), (x+y, 0, y+z), (x+y, x, x+y+z), (x+y, x, y+z)
        ][i]
        n, j, e = [
            (2, 0, 0), (2, 0, 1), (2, 0, 0), (1, 1, 1), (1, 0, 0),
            (1, 1, 0), (1, 0, 1), (1, 1, 1), (1, 0, 1)
        ][i]
        h0, v0, w0 = h-f*n, v-f*j, w-f*e
        delta = [x*p+y*q+z*t for p, q, t in zip(*case['scale'])]
        tail = [d-(m-1)*q for d, q in zip(delta, case['net'])]
        assert delta == a['delta'] == slopes(i, h, v, w)
        assert tail == a['tail'] == slopes(i, h0, v0, w0)
        bounds = [[0, 1]]*(len(tail)-1)
        if i == 8:
            bounds[0] = [-1, 0]
        assert case['bounds'] == bounds
        assert case['ineq'] == ([[[-1, -1], 0]] if i == 8 else [])
        corners = [t for t in product(*bounds) if i != 8 or t[0]+t[1] >= 0]
        assert len(corners) == (3 if i == 8 else 2**len(bounds))
        assert min(tail[0]+sum(d*s for d, s in zip(tail[1:], t)) for t in corners) == minima[i] == case["minimum_tail"]
        assert (h0+w0 if i == 3 else h0) == minima[i] >= target
        assert sum(abs(a) for a in (x, y, z)) <= 3*c
        assert min(h0, v0, w0) >= 0
        assert sum(r)+3*c <= 6*c
        if i in (0, 5):
            assert x+y+z == 0
        if i == 2:
            assert x == 0  # P4 permits contraction in the first coordinate.
        if i == 3:
            assert 0 < target-h0 < w0
        if i == 8:
            assert min(v0, w0) > 0
            for H, W in product((1, 2, 4), (1, 2, 4, 8)):
                for V in (1, W, (1+W)*Q(1, 2)):
                    u = Q(V, W)
                    assert u <= 1 <= u*W == V
                    factor = prod(Q(s)**a for s, a in zip((H*V, H*W, W), (x, y, z)))
                    assert H**h * V**v * W**w == factor
                    assert factor == (H*W)**f * H**h0 * V**v0 * W**w0
                    assert (factor == H**h * max(1, u)**v * W**w) == (V == 1)
        gain.append((h, v, w))
        cost.append((h0, v0, w0))
        rr.append(r)
        ms.append(m)
    assert rr[1] != rr[3] and rr[7] != rr[8]
    return rr, ms, gain, cost


def check_lean(k, rr, ms, gain, cost):
    text = locate('HLVChartData.lean').read_text()

    def entries(name):
        block = text.split('def '+name+' : ', 1)[1].split('\n\n', 1)[0]
        return dict(re.findall(r'\| (\w+) => \.?(\w+)', block))

    assert entries('cert') == dict(zip(rows, cs))
    for name, keys, ns in [('rowId', cs, range(1, 10)), ('m', cs, ms),
                           *zip(('rx', 'ry', 'rz'), [cs]*3, zip(*rr)), *zip('nab', [rows]*3, zip(*cost))]:
        assert entries(name) == dict(zip(keys, map(str, ns)))
    assert 'x^1001*y^1001*z^1001' in text
    assert f'{target} ≤ r.n' in text
    scales = locate('HLVChartCost.lean').read_text()
    for name, triple in zip(rows, gain):
        expr = '*'.join(x+'^'+str(v) for x, v in zip('HVW', triple) if v)
        assert '  | '+name+' => '+expr+'\n' in scales
    sig = locate('HLVSignificant.lean').read_text()
    # The directional derivative of y^11 attains degree ten.
    assert f"Q.totalDegree ≤ {k-1}" in sig and f"{k} ≤ l 2 + n" in sig
    c = 20
    assert c*c >= comb(k+3, 3)-1+12
    assert sig.count(f'{c}*(1+|e|)^{k}') == 3
    assert f'{c*2**k} * dim {k} * sensors' in sig
    assert f'loss * V^{k+2} < B' in sig
    nt, at, bt = cost[3]
    shift = target-nt
    assert (shift, bt-shift) == (150, 793)
    # H ≤ AW is essential to spend 150 powers and retain positive W decay.
    for H, A, W, V in product((1, 2, 4), (1, 2, 4), (1, 2, 4, 8), (1, 2)):
        left = H**target * V**at * W**(bt-shift)
        right = A**shift * H**nt * V**at * W**bt
        assert (H <= A*W) == (left <= right)
    h, v, w = gain[8]
    assert f'(u*w) w = H^{h} * u^{v} * w^{v+w}' in scales
    sheet = locate('HLVLeftSheet.lean').read_text()
    assert f'A^{shift} * (H^{target})⁻¹ * (W^{bt-shift})⁻¹' in sheet
    assert f'108*C^{31+shift} * H^(-({target}:ℝ))' in sheet
    assert '((2:ℝ)^e)^(-(1139:ℝ))' in locate('HLVAllocatedTail.lean').read_text()


if __name__ == '__main__':
    data = values(11)
    check_lean(11, *data)
    rr, ms, gain, cost = data
    for i, name in enumerate(cs):
        print(i+1, name, 'm', ms[i], 'R', rr[i], 'gain', gain[i], 'net-adjusted', cost[i], 'minimum', minima[i])
    print('PASS 9 D-omitted cases. TerminalQ shortfall 150 and residual W power 793.')
    print('PASS distinct Q3 and Q4 rows, H = 1, u = 1, uw = 1, and u < 1.')

