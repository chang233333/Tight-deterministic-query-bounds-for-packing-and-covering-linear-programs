"""Exact tests for the deterministic lower bound, with repeated coordinates stored once."""
from collections import Counter
from fractions import Fraction as F
from math import prod
from typing import NamedTuple


def profile(b):
    d = 2**b
    p = F(d, d + 1)
    l = d*d*b*b
    heights = [min(p**(-k), F(d*d)) for k in range(l)] + [F(1)]
    w = [(1-p)/h for h in heights[:-1]] + [F(1)]
    assert 1 <= sum(w) <= 4
    a = [[h*p**(k-t) if k >= t else F(0)
          for t in range(l+1)] for k, h in enumerate(heights)]
    assert all(sum(w[k]*a[k][t] for k in range(l+1)) == 1 for t in range(l+1))
    assert max(max(z[0], z[-1]) for z in a) == 1
    assert all(d*z[t+1] <= (d+1)*z[t] for z in a for t in range(l))
    capacity = 2**(20*d*b*b)
    assert 2*(1+F(1,d))**l <= capacity
    assert all(prod(1+d*h for h in z) <= capacity for z in a)
    return d, l, w, a, capacity


class Atom(NamedTuple):
    block: int
    group: int
    side: int
    size: int
    vec: tuple
    winner: bool


def split(block, group, size, bands, offset, width):
    """Two classes with distinct first query values. At most one fractional
    variable in each class, so the free columns are linearly independent."""
    for side, count in enumerate([size//2, size-size//2]):
        vals = [F(0)]*width
        for i, (lo, hi) in enumerate(bands, offset):
            assert lo < 0 < hi
            keep = int((-lo)*count/(hi-lo))
            rest = count - keep
            assert 0 < keep < count
            mid = -(keep*hi + (rest-1)*lo)
            assert lo <= mid < hi
            if rest > 1:
                vals[i] = lo
                yield Atom(block, group, side, rest-1, tuple(vals), False)
            vals[i] = mid
            yield Atom(block, group, side, 1, tuple(vals), False)
            vals[i] = hi
            count = keep
        yield Atom(block, group, side, count, tuple(vals), True)


def dot(a, b):
    return sum((x*y for x, y in zip(a, b) if x and y), F(0))


def qvec(atoms, previous, t, final):
    """Per-coordinate query uses only its public index class and previous response.
    The result is stored as the total mass of each group of identical coordinates."""
    values = []
    for atom, prev in zip(atoms, previous):
        if t == 0:
            v = 1+atom.side+atom.group
        else:
            v = (int(prev*17)+atom.side*7+atom.block*5+atom.group*13+t) % 19 - 9
        values.append(atom.size*(1+abs(v) if final else v))
    if final:
        return [F(x, sum(values)) for x in values]
    return [F(x) for x in values]


def test(K):
    d, l, w, a, cap = profile(1)
    T = K*(l+1)
    M = (T+2)*(l+2)*cap
    rows, cols = [], []
    for k in range(K):
        off = k*(l+1)
        row_bands = [(F(-d), F(1))]*l+[(F(-1), F(1))]
        rows.extend(split(k, -1, (l+1)*M, row_bands, off, T))
        for g in range(l+1):
            bands = [(-F(1,d), x) for x in a[g][:g+1]]
            cols.extend(split(k, g, M, bands, off, T))
    assert sum(r.size for r in rows) == sum(c.size for c in cols) == T*M
    V = list(zip(*(r.vec for r in rows)))
    H = list(zip(*(c.vec for c in cols)))
    assert all(dot([r.size for r in rows], v) == 0 for v in V)
    assert all(dot([c.size for c in cols], h) == 0 for h in H)
    dz = [[y-x for x,y in zip(h,g)] for h,g in zip(H,H[1:])]

    def base(i,j):
        k, g = rows[i].block, cols[j].block
        return (1+H[0][j])/K + 4*((k==g)+((k+1)%K==g))

    def entry(i,j):
        return base(i,j)+sum(u*z[j] for u,z in zip(rows[i].vec,dz) if u)
    # Direct entry calculation on the final fixed matrix.
    A = [[entry(i,j) for j in range(len(cols))] for i in range(len(rows))]
    AT = list(zip(*A))
    assert min(map(min,A)) >= F(1,2*K)
    assert max(map(max,A)) <= 10+3*d**3
    xbar = [F(int(r.winner and r.side == 0),K) for r in rows]
    ybar = [w[c.group]*int(c.winner and c.side == 0)/(K*sum(w)) for c in cols]
    assert sum(xbar) == sum(ybar) == 1
    assert all(dot(v,xbar) == F(1,K) for v in V)
    assert all(dot(h,ybar) == 1/(K*sum(w)) for h in H)
    assert all(dot(xbar,g) == (9+hn)/K for g,hn in zip(AT,H[-1]))
    assert all(dot(ybar,g) == (9+1/(K*sum(w)))/K for g in A)

    def totals(atoms, v):
        z = [F(0)]*K
        for atom, val in zip(atoms,v):
            z[atom.block] += val
        return z

    left = [F(0)]*len(cols)
    right = [F(0)]*len(rows)
    for t in range(T):
        x = qvec(rows,right,t,t==T-1)
        y = qvec(cols,left,t,t==T-1)
        xv = [dot(x,v) for v in V]
        yh = [dot(y,h) for h in H]
        assert all(g==0 for g in xv[t:]+yh[t:])
        if t == T-1:
            break
        # Independently compute prefix answers before adding any future edges.
        xb,yb = totals(rows,x),totals(cols,y)
        left = [sum(x)*(1+c.vec[0])/K+4*(xb[c.block]+xb[c.block-1])
                +sum(xv[s]*dz[s][j] for s in range(t)) for j,c in enumerate(cols)]
        right = [(sum(y)+yh[0])/K+4*(yb[r.block]+yb[(r.block+1)%K])
                 +sum(r.vec[s]*(yh[s+1]-yh[s]) for s in range(t)) for r in rows]
        assert left == [dot(g,x) for g in AT]
        assert right == [dot(g,y) for g in A]
    lo = min(dot(g,y) for g in A)
    hi = max(dot(g,x) for g in AT)
    assert sum(x)==sum(y)==1 and 0 < lo <= F(9,K)
    assert hi >= (9+1/(K*sum(w)))/K
    assert hi/lo >= 1+F(1,36*K)
    frac = sum(a.size for a in rows+cols if any(
        q<0 and q not in (-d,-1,-F(1,d)) for q in a.vec))
    return Counter(cells=len(rows)*len(cols), pairs=T-1,
                   dot_tests=T*(T+1), intermediate_negative=frac)


if __name__ == "__main__":
    prof = [profile(b) for b in [1,2]]
    print("pulselengths", [l for _,l,*_ in prof], "profiles",
          sum((l+1)**2 for _,l,*_ in prof), "flat times", sum(l+1 for _,l,*_ in prof))
    stats = Counter()
    for blocks in (1,2,3,5):
        stats.update(test(blocks))
    print("blocks 1,2,3,5", dict(stats))
