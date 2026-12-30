"""Two oracle calls per correction, three per regular round.

The generator uses floating point arithmetic. The proof uses the rational
formulas over the reals. The two step functions also accept Fraction lists.
"""
from math import ceil, log

def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def advance(x, signal):
    return [a * 4 / ((2-s)*(2-s)) for a, s in zip(x, signal)]


def normal_step(x, y, ay, eta):
    """Yield A^T p, then A w. The caller retains A w for the next round."""
    p = advance(x, [eta*(1-s) for s in ay])
    g = yield "left", p
    w = advance(y, [eta*(z-1) for z in g])
    aw = yield "right", w
    u = advance(x, [eta*(1-s) for s in aw])
    return p, g, w, aw, u


def price_length(x, s):
    """Solve sum x_i min(s_i,1/alpha) = 2 by sorting the breakpoints."""
    rows = sorted(((b, a) for a, b in zip(x, s) if b > 0))
    total = sum(a for _, a in rows)
    need = 2
    for b, a in rows:
        if b*total >= need:
            return total / need
        total -= a
        need -= a*b
    raise ArithmeticError("direction has average load below two")


def repair_step(x, load, degree):
    peak = max(load)
    d = [(g/peak)**degree for g in load]
    total = sum(d)
    d = [v/total for v in d]
    s = yield "right", d
    alpha = price_length(x, s)
    u = [a/(1+alpha*b) for a, b in zip(x, s)]
    new_load = yield "left", u
    return u, new_load, [alpha*v for v in d], [alpha*b for b in s]


def parameters(m, n, eps):
    bits = (n-1).bit_length()
    k = max(2, (bits.bit_length()-1)//4)
    cap = 4**k
    degree = 1+(bits+k-1)//k
    eta = 1/(32*cap)
    a = (m*n*cap-1).bit_length()
    b = 2*bits+4
    horizon = ceil(2*(a+b)/(eps*eta))
    return cap, degree, eta, horizon


def solve(m, n, eps, check_every=128):
    """Yield ('right', v) or ('left', u), receiving the product via send."""
    cap, degree, eta, horizon = parameters(m, n, eps)
    rows = yield "right", [1.0]*n
    scale = 1/min(rows)
    x = [1/(m*r) for r in rows]
    y = [scale/n]*n
    ay = [r*scale/n for r in rows]
    ps, cs = [0.0]*m, [0.0]*n
    ac, atp = [0.0]*m, [0.0]*n
    repairs = nonempty = longest = 0
    for t in range(1, horizon+1):
        p, g, y, ay, x = yield from normal_step(x, y, ay, eta)
        load = yield "left", x
        for i in range(m):
            ps[i] += eta*p[i]
            ac[i] += eta*ay[i]
        for j in range(n):
            cs[j] += eta*y[j]
            atp[j] += eta*g[j]
        count = 0
        while max(load) > cap:
            x, load, payment, gain = yield from repair_step(x, load, degree)
            for j in range(n):
                cs[j] += payment[j]
            for i in range(m):
                ac[i] += gain[i]
            count += 1
        nonempty += count > 0
        repairs += count
        longest = max(longest, count)
        if t % check_every == 0 or t == horizon:
            P, C = sum(ps), sum(cs)
            ratio = max(atp)*C/(min(ac)*P)
            if ratio <= 1+eps or t == horizon:
                return dict(u=[a/P for a in ps], v=[b/C for b in cs], ratio=ratio,
                            rounds=t, repairs=repairs, nonempty=nonempty,
                            longest=longest, calls=1+3*t+2*repairs, limit=horizon,
                            potential=(sum(x)+sum(y)+C-P)/scale,
                            log_moment_bound=2*degree*eta*t+log(n))
