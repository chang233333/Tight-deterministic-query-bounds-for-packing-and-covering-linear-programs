"""Exercise both oracle calls of a repair from an overloaded state."""
from fractions import Fraction as F
from power_repair import repair_step, dot

def check():
    a = [[F(23), F(0), F(1)], [F(0), F(2), F(0)], [F(0), F(0), F(1,3)]]
    x = [F(1), F(1,2), F(1)]
    r, degree = 4, 2
    load = [dot(col, x) for col in zip(*a)]
    assert max(load) > r*r and len(load) <= r**(degree-1)
    solve = repair_step(x, load, degree)
    first, v = next(solve)
    assert first == 'right' and sum(v) == 1
    z = [dot(row, v) for row in a]
    second, xp = solve.send(z)
    assert second == 'left'
    new_load = [dot(col, xp) for col in zip(*a)]
    try:
        solve.send(new_load)
    except StopIteration as stop:
        y, g, payment, gain = stop.value
    else:
        raise AssertionError("Unexpected third product")
    alpha = sum(payment)
    assert xp == y and g == new_load
    assert all(isinstance(t,F) for t in y+g+payment+gain)
    assert gain == [alpha*t for t in z]
    assert sum(w*min(t,1/alpha) for w,t in zip(x,z)) == 2
    assert 1 <= dot(v,g) <= 2 and sum(x)-sum(y) >= alpha
    moment = lambda t: sum(b**degree for b in t)
    assert 1 <= max(g) and r*moment(g) <= 3*moment(load)
    print("Exact repair passed. Two products, mass inequality and moment contraction.")

if __name__ == "__main__":
    check()
