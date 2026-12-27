"""Independent finite checks for the final part of Theorem 3. Python 3, stdlib."""
from fractions import Fraction as Q
from itertools import product
from math import comb, factorial, prod


def check(condition):
    if not condition:
        raise ArithmeticError("check failed")


def capped_draws():
    # Compare independent Bernoulli subset probabilities with a separate
    # enumeration of ordered iid draws. Repeated draws must be removed.
    primes = (3, 5, 7, 11, 13)
    bands = (0, 0, 1, 1, 2)
    z = prod(1 - Q(1, p) for p in primes)
    mass = sum(Q(1, p-1) for p in primes)
    law = [Q(1, p-1) / mass for p in primes]
    tests = 0
    for caps in ((1, 1, 1), (2, 1, 1), (0, 2, 1), (2, 2, 1)):
        def good(ids):
            return all(sum(bands[i] == j for i in ids) <= cap
                       for j, cap in enumerate(caps))

        probs = [Q(0)] * 6
        for hits in product((False, True), repeat=5):
            if good([i for i in range(5) if hits[i]]):
                probs[sum(hits)] += prod(Q(1 if hit else p-1, p)
                                         for p, hit in zip(primes, hits))
        for h in range(6):
            draws = sum(prod(law[i] for i in draw)
                        for draw in product(range(5), repeat=h)
                        if len(set(draw)) == h and good(draw))
            check(z * mass**h * draws / factorial(h) == probs[h])
            if h == 2 and caps == (2, 2, 1):
                check(z * mass**2 / 2 != probs[h])
            tests += 1
    return tests


def polynomials(mask, r):
    # Bands of four and two primes with even caps 2. A truth table suffices
    # to recover all coefficients without using the manuscript's code.
    upper = correction = 0
    counts = tuple((mask & part).bit_count() for part in (15, 48))
    for i, j in product(range(3), repeat=2):
        if i+j != r or i > counts[0] or j > counts[1]:
            continue
        x, y = counts[0]-i, counts[1]-j
        choices = comb(counts[0], i)*comb(counts[1], j)
        ux, uy = 1-x+comb(x, 2), 1-y+comb(y, 2)
        upper += choices * ux * uy
        correction += choices * (comb(x, 2)*uy + ux*comb(y, 2))
    return int(sum(counts) == r and max(counts) <= 2), upper, correction


def shift_averages():
    primes = (2, 3, 5, 7, 11, 13)
    tables = [[polynomials(i, r) for i in range(64)] for r in range(5)]
    for table in tables:
        for f, u, d in table:
            check(0 <= f <= u and u-d <= f and 0 <= d)
    # Negative control. Two majorants can be nonzero at one shift.
    check(any(sum(t[i][1] > 0 for t in tables) > 1 for i in range(64)))
    masks = [sum((1 << i) for i, p in enumerate(primes) if z % p == 0)
             for z in range(-1024, 1025)]
    moduli = [prod(p for j, p in enumerate(primes) if i & (1 << j))
              for i in range(64)]
    tests = 0
    for table in tables:
        for kind in (1, 2):
            c = [row[kind] for row in table]
            for bit in range(6):
                for i in range(64):
                    if i & (1 << bit):
                        c[i] -= c[i ^ (1 << bit)]
            norm = sum(map(abs, c))
            independent = sum(Q(a, d) for a, d in zip(c, moduli))
            direct = sum(Q(table[i][kind] * prod(
                1 if i & (1 << j) else p-1 for j, p in enumerate(primes)),
                prod(primes)) for i in range(64))
            check(independent == direct)
            for sign, k, n in product((-1, 1), (4, 16, 64, 256), range(31)):
                observed = sum(table[masks[1024+n+sign*t]][kind]
                               for t in range(k, 2*k))
                check(abs(observed - k*independent) <= norm)
                tests += 1
    return tests


def moments():
    # Every small pattern may depend on the very same random input.
    # Given that input, large events are independent across shifts
    # and shared within a shift. Only one exact small level can occur.
    tables = [[polynomials(i, r) for r in range(5)] for i in range(64)]
    q = [Q(i, 11) for i in (1, 3, 4, 6, 8)]
    tests = 0
    for first, second in product(range(64), repeat=2):
        rows = (tables[first], tables[second])
        levels = [sum(q[r] * row[r][0] for r in range(5)) for row in rows]
        # A shared uniform draw per shift has eleven equally likely states.
        successes = [[sum(hit*(z < int(11*q[r])) for r, (hit, _, _)
                          in enumerate(row)) for z in range(11)] for row in rows]
        counts = [i+j for i in successes[0] for j in successes[1]]
        expected = Q(sum(counts), len(counts))
        factorial_second = Q(sum(n*(n-1) for n in counts), len(counts))
        upper = sum(q[r]*row[r][1] for row in rows for r in range(5))
        correction = sum(q[r]*row[r][2] for row in rows for r in range(5))
        check(expected == sum(levels))
        check(upper-correction <= expected <= upper)
        check(factorial_second == 2*prod(levels) <= upper**2)
        tests += 1
    return tests


def charges():
    # Work in prime-size coordinates, so comparisons are exact. A retained
    # shift can still meet a forbidden residue at a smaller, untested prime.
    primes = (29, 31, 37, 41, 43)
    tests = 0
    for sign, k, mask in product((-1, 1), range(1, 12), range(32)):
        bad = {p: {(sign*k if (mask >> j) & 1 else sign*k+1) % p}
               for j, p in enumerate(primes)}
        charge = max([0] + [p for p in primes if sign*k % p in bad[p]])
        for threshold in (23, 29, 32, 37, 40, 43, 47):
            if charge < threshold:
                check(all(sign*k % p not in bad[p] for p in primes
                          if p > threshold))
            tests += 1
    for mask, charge in product(range(64), range(10)):
        # Rescaled levels d_r=W*u_r, here W=2 and u_r=r+1.
        cost = sum(2*(r+1)*polynomials(mask, r)[0] for r in range(5)
                   if r+1 <= charge)
        check(cost <= 2*charge)
        tests += 1
    return tests


def algebra():
    # The cancellation identities are rational in the formal values e,a.
    tests = 0
    for e, a in product((Q(2), Q(7, 3), Q(3)), (Q(1), Q(5, 4), Q(3, 2))):
        mu = (a, 1, -1/e, 1)
        h = (e*a-Q(1, 2), e, -1, 0)
        coeff = tuple((e-1)*x-y-(Q(1, 2) if i == 0 else 0)
                      for i, (x, y) in enumerate(zip(mu, h)))
        check(coeff == (-a, -1, 1/e, e-1))
        tests += 1
    for z in range(1, 50):
        eps = Q(z, 1000)
        check((1-eps)*(1-4*eps)-(1+eps)*2*eps == 1-7*eps+2*eps**2)
        check(0 < (1-7*eps)**2 / ((1+eps)*(1+2*eps))**2 <= 1)
        tests += 1
    return tests


if __name__ == "__main__":
    for test in (capped_draws, shift_averages, charges, moments, algebra):
        print(test.__name__, test(), "PASS")
