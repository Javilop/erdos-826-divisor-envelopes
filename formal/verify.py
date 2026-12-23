#!/usr/bin/env python3
"""Check the finite Brun inequalities, independent signatures and controls."""
import os
from pathlib import Path
import re
import shutil
import subprocess as sp
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
ENV = dict(os.environ, LEAN_NUM_THREADS="1")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

# Vary one proposition per test. Keep its proof term unchanged.
HEADER = """import Brun
open Brun
variable {α : Type}

"""
TESTS = [
    ("cutZero", """example (r : Nat) : cut 0 r = 1 := cutZero r""",
     "cut 0 r = 1", "cut 0 r = 0"),
    ("cutSucc", """example (n r : Nat) :
    cut (n + 1) r = sign r * (binom n r : Int) := cutSucc n r""",
     "binom n r", "binom (n+1) r"),
    ("cutGap", """example (d n : Nat) :
    upper d n - lower d n = (binom n (2*d+2) : Int) := cutGap d n""",
     "2*d+2", "2*d+1"),
    ("bonferroni", """example (d n : Nat) :
    0 ≤ clear n ∧ lower d n ≤ clear n ∧ clear n ≤ upper d n := bonferroni d n""",
     "lower d n ≤ clear n", "clear n ≤ lower d n"),
    ("productBounds", """example (I U L : α → Int) (xs : List α)
    (h : ∀ i ∈ xs, 0 ≤ I i ∧ L i ≤ I i ∧ I i ≤ U i) :
    0 ≤ (xs.map I).prod ∧
    (xs.map U).prod - correction U L xs ≤ (xs.map I).prod ∧
    (xs.map I).prod ≤ (xs.map U).prod := productBounds I U L xs h""",
     "- correction U L xs", "+ correction U L xs"),
    ("indicator", """example (n : α → Nat) (xs : List α) :
    (xs.map (fun x => clear (n x))).prod =
      if xs.all (fun x => n x == 0) then 1 else 0 := indicator n xs""",
     "n x == 0", "n x == 1"),
    ("sieve", """example (n d : α → Nat) (xs : List α) :
    let U := fun i => upper (d i) (n i)
    let L := fun i => lower (d i) (n i)
    let I := fun i => clear (n i)
    (xs.map U).prod - correction U L xs ≤ (xs.map I).prod ∧
      (xs.map I).prod ≤ (xs.map U).prod := sieve n d xs""",
     "correction U L xs", "correction L U xs"),
    ("massClear", """example (ts : List Trial) :
    mass ts clear = ((ts.map Trial.good).prod : Int) := massClear ts""",
     "Trial.good", "Trial.total"),
    ("massBinom", """example (ts : List Trial) (r : Nat) :
    mass ts (fun n => (binom n r : Int)) = (coeff ts r : Int) := massBinom ts r""",
     "coeff ts r", "coeff ts (r+1)"),
    ("massGap", """example (ts : List Trial) (d : Nat) :
    mass ts (upper d) - mass ts (lower d) =
      (coeff ts (2*d+2) : Int) := massGap ts d""",
     "2*d+2", "2*d+3"),
    ("massBounds", """example (ts : List Trial) (d : Nat) :
    mass ts (lower d) ≤ ((ts.map Trial.good).prod : Int) ∧
    ((ts.map Trial.good).prod : Int) ≤ mass ts (upper d) := massBounds ts d""",
     "≤ mass ts (upper d)", "< mass ts (upper d)"),
    ("independentSieve", """example (ts : α → List Trial) (d : α → Nat) (xs : List α) :
    let U := fun i => mass (ts i) (upper (d i))
    let L := fun i => mass (ts i) (lower (d i))
    let P := fun i => (((ts i).map Trial.good).prod : Int)
    (xs.map U).prod - correction U L xs ≤ (xs.map P).prod ∧
      (xs.map P).prod ≤ (xs.map U).prod := independentSieve ts d xs""",
     "Trial.good", "Trial.bad"),
    ("firstTwo", """example (a b r : Nat) :
    a^(r+1) + (r+1)*b*a^r ≤ (a+b)^(r+1) := firstTwo a b r""",
     "(r+1)*b", "(r+2)*b"),
    ("factorialBound", """example (ts : List Trial) (D r : Nat)
    (rates : ∀ t ∈ ts, D*t.bad ≤ t.total*t.rate) :
    factorial r * D^r * coeff ts r ≤
      (ts.map Trial.total).prod * (ts.map Trial.rate).sum^r :=
    factorialBound ts D r rates""",
     "D*t.bad", "D*t.good"),
    ("brunBand", """example (ts : List Trial) (D d : Nat)
    (rates : ∀ t ∈ ts, D*t.bad ≤ t.total*t.rate) :
    let R := 2*d + 2
    let U := mass ts (upper d)
    let L := mass ts (lower d)
    let P := ((ts.map Trial.good).prod : Int)
    L ≤ P ∧ P ≤ U ∧ U - L = (coeff ts R : Int) ∧
      factorial R * D^R * (U - L).toNat ≤
        (ts.map Trial.total).prod * (ts.map Trial.rate).sum^R :=
    brunBand ts D d rates""",
     "factorial R * D^R", "factorial (R+1) * D^R"),
    ("scaleCorrection", """example (U L w : α → Int) (xs : List α) (D : Int)
    (h : ∀ x ∈ xs, 0 ≤ U x ∧ D * (U x - L x) ≤ w x * U x) :
    0 ≤ (xs.map U).prod ∧
    D * correction U L xs ≤ (xs.map w).sum * (xs.map U).prod :=
    scaleCorrection U L w xs D h""",
     "(xs.map w).sum", "(xs.map w).prod"),
    ("brunModel", """example (ts : α → List Trial) (d : α → Nat) (xs : List α)
    (w : α → Int) (D : Int) (hd : 0 ≤ D)
    (h : ∀ i ∈ xs, 0 ≤ w i ∧ D * (coeff (ts i) (2*d i + 2) : Int) ≤
      w i * (((ts i).map Trial.good).prod : Int)) :
    let U := fun i => mass (ts i) (upper (d i))
    let L := fun i => mass (ts i) (lower (d i))
    let P := fun i => (((ts i).map Trial.good).prod : Int)
    let A := (xs.map U).prod
    let B := A - correction U L xs
    (D - (xs.map w).sum) * A ≤ D * B ∧
      D * B ≤ D * (xs.map P).prod ∧ D * (xs.map P).prod ≤ D * A :=
    brunModel ts d xs w D hd h""",
     "D - (xs.map w).sum", "D + (xs.map w).sum"),
]

# These are kernel-checked finite examples separate from signature mutations.
WITNESSES = """
namespace Controls

-- Two negative lower sums have a positive product on a rejected outcome.
theorem signedProduct :
    lower 0 3 = -2 ∧ upper 0 3 = 1 ∧
    lower 0 3 * lower 0 3 > clear 3 * clear 3 ∧
    upper 0 3 * upper 0 3 - correction (upper 0) (lower 0) [3, 3] = -5 := by
  decide

-- Leaving the second band out of the correction can invalidate the lower bound.
theorem omittedBand :
    upper 0 0 * upper 0 3 - (upper 0 0 - lower 0 0) * upper 0 3 >
      clear 0 * clear 3 ∧
    upper 0 0 * upper 0 3 - correction (upper 0) (lower 0) [0, 3] ≤
      clear 0 * clear 3 := by
  decide

def fair : Trial := ⟨1, 1, 1⟩

-- The two marginal counts agree in these models. The joint counts differ.
theorem dependentPair :
    mass [fair, fair] clear = 1 ∧
    (clear 0 + clear 2) * 4 > mass [fair, fair] clear * 2 := by
  decide

def lowRate : Trial := ⟨1, 1, 0⟩

-- Replacing the true rate 1/2 by zero breaks the factorial estimate.
theorem rateTooSmall :
    let ts := [lowRate, lowRate]
    2 * lowRate.bad > lowRate.total * lowRate.rate ∧
    factorial 2 * 2^2 * coeff ts 2 >
      (ts.map Trial.total).prod * (ts.map Trial.rate).sum^2 := by
  decide

end Controls
"""
WITNESS_NAMES = ["signedProduct", "omittedBand", "dependentPair", "rateTooSmall"]


def run(tmp, args):
    return sp.run(args, cwd=tmp, env=ENV, text=True, timeout=360,
                  stdout=sp.PIPE, stderr=sp.STDOUT)


def lean(tmp, name, build=False):
    args = ["lean", "-j1", "-s65536", "-DwarningAsError=true"]
    if build:
        args += ["-o", name + ".olean"]
    return run(tmp, args + [name + ".lean"])


def check(tmp):
    shutil.copyfile(ROOT / "Brun.lean", tmp / "Brun.lean")
    result = lean(tmp, "Brun", True)
    if result.returncode:
        raise SystemExit(result.stdout)
    print("PASS Brun.lean compiled")
    names = ["Brun." + name for name, *_ in TESTS]
    names += ["Controls." + name for name in WITNESS_NAMES]
    reports = "".join("#print axioms " + n + "\n" for n in names)
    claims = HEADER + "\n\n".join(test[1] for test in TESTS)
    (tmp / "Audit.lean").write_text(claims + "\n" + WITNESSES + reports, encoding="utf-8")
    result = lean(tmp, "Audit", True)
    print(result.stdout, end="")
    if result.returncode:
        raise SystemExit("Positive controls or witnesses failed")
    rows = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", result.stdout)
    rows += [(n, "") for n in re.findall(
        r"'([^']+)' does not depend on any axioms", result.stdout)]
    if sorted(n for n, _ in rows) != sorted(names):
        raise SystemExit("Unexpected or missing axiom reports")
    for n, deps in rows:
        if deps and not {x.strip() for x in deps.split(",")} <= ALLOWED:
            raise SystemExit("Unexpected axioms in " + n)
    print(f"PASS {len(TESTS)} signatures, {len(WITNESS_NAMES)} finite witnesses, "
          f"{len(rows)} axiom reports")
    altered = HEADER
    bounds = []
    for name, block, old, new in TESTS:
        if block.count(old) != 1:
            raise SystemExit("Missing or repeated control anchor in " + name)
        first = 1 + altered.count("\n")
        changed = block.replace(old, new)
        bounds.append((first, first + changed.count("\n")))
        altered += changed + "\n\n"
    (tmp / "Altered.lean").write_text(altered, encoding="utf-8")
    result = lean(tmp, "Altered")
    errors = re.findall(r"^Altered\.lean:(\d+):\d+: error: (?:Application )?[Tt]ype mismatch\b",
                        result.stdout, re.M)
    if "--show-controls" in sys.argv:
        print(result.stdout)
    if (not result.returncode or len(errors) != len(bounds)
            or result.stdout.count(": error:") != len(bounds)
            or any(not any(lo <= int(n) <= hi for n in errors) for lo, hi in bounds)):
        print(result.stdout)
        raise SystemExit("Expected one type mismatch in each altered claim")
    print(f"PASS {len(errors)} altered statements rejected")
    for module in ["Brun", "Audit"]:
        replay = run(tmp, ["leanchecker", "-v", "--fresh", module])
        print(replay.stdout, end="")
        if replay.returncode or f"replaying {module} with --fresh" not in replay.stdout:
            raise SystemExit("Fresh replay failed for " + module)
        print(f"PASS fresh replay for {module}")


def main():
    if not shutil.which("lean", path=ENV.get("PATH")):
        local = Path.home() / ".cache/utzt-lean/lean-4.36.0-darwin_aarch64/bin"
        if local.is_dir():
            ENV["PATH"] = str(local) + os.pathsep + ENV.get("PATH", "")
    version = sp.check_output(["lean", "--version"], env=ENV, text=True, cwd=ROOT).strip()
    if "version 4.36.0," not in version:
        raise SystemExit("Need Lean 4.36.0")
    print(version)
    with tempfile.TemporaryDirectory(prefix=".brun-", dir=ROOT) as folder:
        tmp = Path(folder)
        ENV["LEAN_PATH"] = str(tmp)
        # Keep the pin available when both binaries are elan shims.
        shutil.copyfile(ROOT / "lean-toolchain", tmp / "lean-toolchain")
        check(tmp)


if __name__ == "__main__":
    main()
