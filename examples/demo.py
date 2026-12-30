"""Drive the query tree on small explicit matrices and check both final payoffs."""
from math import isclose
from power_repair import dot, solve

def run(A, eps):
    m, n = len(A), len(A[0])
    solver = solve(m, n, eps)
    calls = 0
    try:
        side, vec = next(solver)
        while True:
            if side == "right":
                reply = [dot(row, vec) for row in A]
            else:
                assert side == "left"
                reply = [dot(col, vec) for col in zip(*A)]
            calls += 1
            side, vec = solver.send(reply)
    except StopIteration as end:
        cert = end.value
    u, v = cert["u"], cert["v"]
    for z in (u, v):
        assert min(z) >= 0 and isclose(sum(z), 1.0)
    maximum = max(dot(u, col) for col in zip(*A))
    minimum = min(dot(row, v) for row in A)
    assert 0 < minimum and maximum <= (1+eps)*minimum
    assert isclose(maximum/minimum, cert["ratio"])
    assert calls == cert["calls"] == 1 + 3*cert["rounds"] + 2*cert["repairs"]
    print(f"{m} by {n}, ratio {maximum/minimum:.8f}, {calls} calls, {cert['repairs']} repairs")

if __name__ == "__main__":
    run([[3, 1, 0], [0, 2, 3]], 0.1)
    run([[1, 7], [5, 0], [0, 6]], 0.1)
    run([[1, 0, 1, 3], [7, 0, 2, 1], [0, 1, 3, 1]], 0.2)
