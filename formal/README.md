# Finite Brun inequalities for the divisor bounds in Erdős 826

[Brun.lean](Brun.lean) checks the finite combinatorial steps of the sieve
in bands using only `Init` from Lean 4.36.0. All theorems are in
the namespace `Brun`. The main entry points are `sieve`, `brunBand`
and `brunModel`.

## What Lean proves

At a given integer, count the primes in a band for which a forbidden
residue occurs. If that count is `n`, then `clear n` is one for zero hits
and zero otherwise. The function `cut n r` is the alternating sum of
binomial coefficients through order `r`. Depth `d` means an upper order
`R = 2*d + 2` and a lower order `R - 1`. Every positive even upper
order is available. The list of bands may be empty.

| Theorems | Checked conclusion |
| --- | --- |
| `cutZero`, `cutSucc`, `cutGap`, `bonferroni` | With positive hit count the alternating sum is the last sign times the binomial coefficient with top index reduced by one. The two cuts bracket the indicator and their difference is exactly the order R binomial coefficient. |
| `indicator`, `sieve`, `productBounds` | The product of the clear indicators records survival in all bands. The product of the upper sums is an upper bound. Subtracting the sum of each band's gap times the other upper factors gives a lower bound. This pointwise statement applies to arbitrary hit counts. |
| `massClear`, `massBinom`, `massGap`, `massBounds`, `independentSieve` | In a finite model of independent residue choices the number of surviving outcomes is the product of the good counts. The total gap is the coefficient of order R in the product of the linear factors described below. The corrected product bounds hold for the resulting masses. |
| `firstTwo`, `factorialBound`, `brunBand` | For a single band the upper and lower masses enclose the true count. The normalized gap is at most the Rth power of the sum of rate bounds divided by R factorial. |
| `scaleCorrection`, `brunModel` | Per-band bounds on the gap relative to the true count control the entire correction as a fraction of the full upper product. |

In `Trial`, `good` and `bad` count the two types of choices, and
`total = good + bad`. For a prime p with r forbidden residues use
`good = p - r` and `bad = r`. The integer-valued function `mass` sums
over all independent choices with those multiplicities. The recursive
function `coeff` gives the coefficient of a specified degree in the
product of the factors `total + bad * z`. For a positive common
denominator D, choose a natural number `rate` for each trial with
`D * bad ≤ total * rate`. The rate bound for that trial is `rate / D`.
The Lean inequalities use cleared denominators and allow zero counts.

In `brunModel`, use a separate positive denominator D for the band
budgets. If the gap in band i is at most `w i / D` times its true mass,
let A be the full upper product and B the corrected lower bound.
Then B is at least `(1 - sum w / D) * A`. The theorem also proves
that the true product lies between B and A.

The proof of the arithmetic application is written in the paper. These
files do not formalize the transfer from independent residues to integers,
the estimates on primes or divisor sums, the choice of asymptotic
parameters, or the final bound for all shifts. They do not settle the
linear bound asked for in Erdős 826.

## Running the checks

Use Python 3 and the pinned Lean toolchain with `leanchecker`.
Run this command in the directory containing [verify.py](verify.py).

```sh
python3 verify.py
```

The verifier uses one Lean thread and treats compiler warnings as
errors. It compiles the source, checks 17 independently written
signatures and requires a type mismatch at each of 17 altered claims.
Pass `--show-controls` to see the diagnostics. Rejecting a proof term
for a changed claim does not establish that the claim is false.

Four finite witnesses show why negative lower factors cannot simply be
multiplied, why a band cannot be dropped from the correction, how
dependence can change the survival fraction, and how an understated hit
rate can invalidate the factorial estimate. The verifier checks 21 axiom
reports against the allowed set `propext`, `Classical.choice` and
`Quot.sound`. It runs `leanchecker -v --fresh` on both the proof module
and the positive audit module. All temporary files are created in this
directory and removed on exit.
