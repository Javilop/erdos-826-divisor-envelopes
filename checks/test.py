#!/usr/bin/env python3
"""Finite checks for the divisor-envelope manuscript. Standard Python 3."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, gcd, isqrt, prod

def require(test, label):
    if not test:
        raise AssertionError(label)

def fail_on_mutant(fn, expected):
    try:
        fn()
    except AssertionError as e:
        if str(e) == expected:
            return
        raise
    raise AssertionError("alteration was accepted: " + expected)

def subsets(xs):
    return (s for r in range(len(xs)+1) for s in combinations(xs, r))

def expansions(bands, hits, r, depth, broken=False):
    """Prescribe r hits, then sieve all the other variables."""
    A = B = 0
    for fixed in combinations(hits, r):
        if any(len(set(fixed) & part) > d for part, d in zip(bands, depth)):
            continue
        t = [len((set(hits) - set(fixed)) & b) for b in bands]
        upper = [sum((-1)**i * comb(z, i) for i in range(d+1))
                 for z, d in zip(t, depth)]
        A += prod(upper)
        if not broken:
            B += sum(comb(z, d)*prod(upper[:j]+upper[j+1:])
                     for j, (z, d) in enumerate(zip(t, depth)))
    return A, B

def exact_counts(broken=False):
    primes = (2, 3, 5, 7, 11, 13, 17, 19, 23)
    bands = [set(primes[:4]), set(primes[4:])]
    cases = 0
    for depth in [(2, 2), (4, 2), (4, 6)]:
        total = [0]*10
        for hits in subsets(primes):
            caps = all(len(b & set(hits)) <= d for b,d in zip(bands, depth))
            mass = prod(p-1 for p in primes if p not in hits)
            for r in range(10):
                truth = int(caps and len(hits) == r)
                upper, delta = expansions(bands, hits, r, depth, broken)
                require(upper-delta <= truth <= upper, "Brun sandwich")
                require(0 <= delta and upper+delta <= 6**len(hits), "size")
                total[r] += truth * mass
                cases += 1
        # Another calculation uses a capped generating function per band.
        poly = [1]
        for band, d in zip(bands, depth):
            block = [1]
            for p in band:
                block = [(p-1)*x+y for x,y in zip(block+[0],[0]+block)]
            out = [0]*(len(poly)+len(band))
            for i, a in enumerate(poly):
                for j, b in enumerate(block[:d+1]):
                    out[i+j] += a*b
            poly = out
        require(total == poly, "reference masses")
    return cases

def factors(n):
    p = 2
    while p*p <= n:
        while n % p == 0:
            n //= p
            yield p
        p += 1
    if n > 1:
        yield n

def tau(n):
    return 2*sum(n%d == 0 for d in range(1, isqrt(n)+1)) - (isqrt(n)**2 == n)

def divisor_transfer(mutant=""):
    X, Q = 4096, 36  # p^ceil(log(4)/log(p)) for p=2,3
    count = 0
    for m in range((X+Q-1)//Q, 2*X//Q+1):
        for h in list(range(1,90))+list(range(-1,-90,-1))+[-Q*m, 1-Q*m, -2*X]:
            n = Q*m
            N = n+h
            if N <= 0:
                continue
            V = N // gcd(N, Q)
            if mutant == "strip":
                V = prod(p for p in factors(N) if p > 4)
            require(tau(N) <= tau(abs(h))*tau(V), "prime powers")
            primes = list(factors(V))
            b = 1
            j = 1
            for p in primes:
                if (b*p)**4 > X:
                    while p**(j+1) <= X:
                        j += 1
                    break
                b *= p
            require(V%b == 0 and b**4 <= X, "prefix")
            require(all(p**j <= X for p in factors(b)), "prefix support")
            require(tau(V//b) <= 2**(2*(j+1)), "suffix")
            require(j < 8 or b**8 > X, "long prefix")
            for p in factors(V//b):
                require(p**(j+1) > X, "no earlier prime")
            for d in range(1,9):
                residues = set()
                for p in set(factors(d)):
                    q0 = prod(f for f in factors(Q) if f == p)
                    m0 = prod(f for f in factors(d) if f == p)
                    if h%q0 == 0:
                        v = -(h//q0)*pow(Q//q0, -1, m0) % m0
                        if mutant == "residue":
                            v = (v+1)%m0
                        if m % m0 == v:
                            residues.add(p)
                require((V%d == 0) == (residues == set(factors(d))), "lifted class")
                count += 1
    return count

def resampling(mutant=False):
    # Signed coefficients defining a nonnegative function.
    terms = [(4, 1, 0), (3, 5, 1), (-2, 35, 9), (1, 7, 0), (-1, 11, 0)]
    P = [5, 7, 11]
    B = {p: {r%p for _,d,r in terms if d%p == 0} for p in P}
    if mutant:
        B[5].remove(1)
    count = 0
    for X in (101, 443, 1050):
        weights = [sum(c for c,d,v in terms if (n-v)%d == 0) for n in range(X,2*X+1)]
        require(min(weights) >= 0, "positivity")
        for subset in subsets(P):
            free = {p:set(range(p))-B[p] for p in subset}
            size = prod(map(len,free.values()))
            for small in (0,1):
                hist = {}
                for n, weight in enumerate(weights,X):
                    if n%2 != small or any(n%p not in free[p] for p in subset):
                        continue
                    u = tuple(n%p for p in subset)
                    hist[u] = hist.get(u,0)+weight
                avg = Fraction(sum(hist.values()),size)
                for u in product(*free.values()):
                    require(abs(hist.get(u,0)-avg) <= sum(abs(c) for c,_,_ in terms),
                            "resampling")
                    count += 1
    return count

def refutations():
    fail_on_mutant(lambda: exact_counts(True), "Brun sandwich")
    fail_on_mutant(lambda: divisor_transfer("strip"), "prime powers")
    fail_on_mutant(lambda: divisor_transfer("residue"), "lifted class")
    fail_on_mutant(lambda: resampling(True), "resampling")
    print("PASS 4 negative controls")

if __name__ == "__main__":
    print("PASS exact-count comparisons",exact_counts())
    print("PASS prime power and congruence comparisons",divisor_transfer())
    print("PASS conditional resampling comparisons",resampling())
    refutations()
