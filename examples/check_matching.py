"""Check the finite subset formula against the sorted routine and the
two-sided dyadic budget arithmetic. No floating point comparison."""
from fractions import Fraction as F
from itertools import product
from random import Random
from power_repair import price_length


def exact_level(x, z):
    return max((2-sum(a*b for a, b, use in zip(x, z, flags) if not use)) /
               sum(a for a, use in zip(x, flags) if use)
               for flags in product((0, 1), repeat=len(x)) if any(flags))


def levels():
    rng = Random(427)
    ties = zero = total = 0
    for m in range(1, 9):
        for t in range(25):
            x = [F(rng.randint(1, 20), rng.randint(1, 9)) for _ in range(m)]
            z = [F(rng.randint(0, 24), rng.randint(1, 7)) for _ in range(m)]
            if m > 1 and t % 5 == 0:
                z[0] = 0
            z[-1] += 4/x[-1]
            if m > 1 and t % 5 == 1:
                x = [F(1)]*m
                z = [F(2,m)]*(m-1)+[F(3)]
            b = exact_level(x, z)
            alpha = price_length(x, z)
            assert alpha*b == 1
            assert sum(a*min(v, b) for a, v in zip(x, z)) == 2
            paid = sum(a*v/(1+alpha*v) for a,v in zip(x,z))
            assert 1 <= paid <= 2
            ties += b in z
            zero += 0 in z
            total += 1
    return total, ties, zero


def budgets():
    # K denotes the block count M of the paper. Divide T,H,U through by K.
    count = 0
    for b in range(4, 102, 2):
        k = b//2
        d = 2**b
        W = d*b*b
        length = d*W
        assert W**2 == length*b*b
        assert (2**(b+2))*(b+2)**2 <= 10*W
        assert d == (2**k)**2
        B, a, q = 500*W, 1001*W, 1000*d*b
        assert k*q >= B and 2*B+b <= a
        t, u = 2**25*length, 2**36*length
        H = F(t, 32*d)
        assert H == 2**20 * W
        assert 2*(a+2*B+4) <= H/144
        assert 10*(B+2*(q+1)*H) <= u*k
        assert 1+3*t+2*u <= 2**38*length
        count += 1
    return count


if __name__ == "__main__":
    print("subset vs sorted (total, ties, zero coordinates):", levels())
    print("dyadic budget cases:", budgets())
