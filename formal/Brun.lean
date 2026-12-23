import Init

/-!
Finite inequalities for Brun's sieve in bands.

A band at depth d uses orders 2*d+2 and 2*d+1. The variables in
the product argument are integers so that the lower sums can be
negative. All masses in the independent model are counts of outcomes.
-/

namespace Brun

/-- Pascal's recurrence, including order zero and orders above n. -/
def binom : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, r + 1 => binom n (r + 1) + binom n r

def sign : Nat → Int
  | 0 => 1
  | r + 1 => -sign r

/-- Alternating inclusion-exclusion sum through order r for n hits. -/
def cut (n : Nat) : Nat → Int
  | 0 => 1
  | r + 1 => cut n r + sign (r + 1) * (binom n (r + 1) : Int)

def clear (n : Nat) : Int := if n = 0 then 1 else 0
def upper (d n : Nat) := cut n (2*d + 2)
def lower (d n : Nat) := cut n (2*d + 1)

theorem cutZero (r : Nat) : cut 0 r = 1 := by
  induction r with
  | zero => rfl
  | succ r ih => simp [cut, binom, ih]

/-- Pascal cancellation at a positive number of hits. -/
theorem cutSucc (n r : Nat) : cut (n+1) r = sign r * (binom n r : Int) := by
  induction r with
  | zero => simp [cut, binom, sign]
  | succ r ih =>
    rw [cut, ih, binom, Int.natCast_add, sign]
    simp only [Int.neg_mul, Int.mul_add]
    omega

theorem signEven (d : Nat) : sign (2*d) = 1 := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [Nat.mul_succ, sign, sign, ih]
    rfl

theorem cutGap (d n : Nat) :
    upper d n - lower d n = (binom n (2*d + 2) : Int) := by
  unfold upper lower
  change cut n ((2*d+1)+1) - cut n (2*d+1) = (binom n ((2*d+1)+1) : Int)
  rw [cut, sign, sign, signEven, Int.neg_neg, Int.one_mul]
  omega

theorem bonferroni (d n : Nat) :
    0 ≤ clear n ∧ lower d n ≤ clear n ∧ clear n ≤ upper d n := by
  cases n with
  | zero => simp [clear, lower, upper, cutZero]
  | succ n =>
    simp only [clear, Nat.succ_ne_zero, ↓reduceIte, upper, lower, cutSucc,
      sign, signEven, Int.neg_neg, Int.neg_mul, Int.one_mul]
    omega

variable {α : Type}

/-- Sum over one distinguished band of (U-L) times all other upper factors.
The recursive form distinguishes positions even if two list entries agree. -/
def correction (U L : α → Int) : List α → Int
  | [] => 0
  | x :: xs => (U x - L x) * (xs.map U).prod + U x * correction U L xs

/-- A signed lower bound is only used once in each summand. -/
theorem productBounds (I U L : α → Int) (xs : List α)
    (bounds : ∀ x ∈ xs, 0 ≤ I x ∧ L x ≤ I x ∧ I x ≤ U x) :
    0 ≤ (xs.map I).prod ∧
    (xs.map U).prod - correction U L xs ≤ (xs.map I).prod ∧
    (xs.map I).prod ≤ (xs.map U).prod := by
  induction xs with
  | nil => simp [correction]
  | cons x xs ih =>
    obtain ⟨⟨hi, hl, hu⟩, rest⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨hn, ha, hb⟩ := ih rest
    have hu0 := Int.le_trans hi hu
    have hprod := Int.le_trans hn hb
    have e₁ := Int.mul_le_mul_of_nonneg_right hl hprod
    have e₂ := Int.mul_le_mul_of_nonneg_left ha hu0
    have e₃ := Int.mul_nonneg (Int.sub_nonneg.mpr hu) (Int.sub_nonneg.mpr hb)
    rw [Int.mul_sub] at e₂
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub] at e₃
    simp only [List.map_cons, List.prod_cons, correction]
    refine ⟨Int.mul_nonneg hi hn, ?_, Int.mul_le_mul hu hb hn hu0⟩
    rw [Int.sub_mul]
    omega

/-- All bands are clear exactly when the pointwise product is one. -/
theorem indicator (hits : α → Nat) (xs : List α) :
    (xs.map (fun x => clear (hits x))).prod =
      if xs.all (fun x => hits x == 0) then 1 else 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, List.prod_cons, ih, List.all_cons]
    by_cases h : hits x = 0
    · simp [clear, h]
    · simp [clear, h]

/-- Pointwise sieve for an arbitrary list of bands and arbitrary hit counts.
No independence assumption enters this inequality. -/
theorem sieve (hits depth : α → Nat) (xs : List α) :
    (xs.map (fun x => upper (depth x) (hits x))).prod -
        correction (fun x => upper (depth x) (hits x))
          (fun x => lower (depth x) (hits x)) xs ≤
      (xs.map (fun x => clear (hits x))).prod ∧
    (xs.map (fun x => clear (hits x))).prod ≤
      (xs.map (fun x => upper (depth x) (hits x))).prod :=
  (productBounds (fun x => clear (hits x))
    (fun x => upper (depth x) (hits x)) (fun x => lower (depth x) (hits x))
    xs (fun x _ => bonferroni (depth x) (hits x))).2

/-- For a prime, good and bad count allowed and forbidden residues.
The rate field is a numerator for a common denominator in factorialBound. -/
structure Trial where
  good : Nat
  bad : Nat
  rate : Nat

def Trial.total (t : Trial) := t.good + t.bad

/-- Sum of a function of the hit count over independent residue choices. -/
def mass : List Trial → (Nat → Int) → Int
  | [], f => f 0
  | t :: ts, f => (t.good : Int) * mass ts f +
      (t.bad : Int) * mass ts (fun n => f (n+1))

theorem massMono (ts : List Trial) (f g : Nat → Int) (h : ∀ n, f n ≤ g n) :
    mass ts f ≤ mass ts g := by
  induction ts generalizing f g with
  | nil => exact h 0
  | cons t ts ih =>
    rw [mass, mass]
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left (ih f g h) (Int.natCast_nonneg _))
      (Int.mul_le_mul_of_nonneg_left (ih _ _ (fun n => h (n+1))) (Int.natCast_nonneg _))

theorem massSub (ts : List Trial) (f g : Nat → Int) :
    mass ts (fun n => f n - g n) = mass ts f - mass ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    simp only [mass, ih, Int.mul_sub]
    omega

theorem massAdd (ts : List Trial) (f g : Nat → Int) :
    mass ts (fun n => f n + g n) = mass ts f + mass ts g := by
  induction ts generalizing f g with
  | nil => rfl
  | cons t ts ih =>
    simp only [mass, ih, Int.mul_add]
    omega

theorem massZero (ts : List Trial) : mass ts (fun _ => 0) = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simp [mass, ih]

theorem massClear (ts : List Trial) :
    mass ts clear = ((ts.map Trial.good).prod : Int) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have hz : (fun n => clear (n+1)) = (fun _ => (0 : Int)) := by
      funext n
      simp [clear]
    rw [mass, hz, massZero, ih]
    simp

/-- Coefficient of z^r in the product of total + bad*z over trials. -/
def coeff : List Trial → Nat → Nat
  | [], r => binom 0 r
  | t :: ts, 0 => t.total * coeff ts 0
  | t :: ts, r+1 => t.total * coeff ts (r+1) + t.bad * coeff ts r

theorem massBinom (ts : List Trial) (r : Nat) :
    mass ts (fun n => (binom n r : Int)) = (coeff ts r : Int) := by
  induction ts generalizing r with
  | nil => rfl
  | cons t ts ih =>
    cases r with
    | zero =>
      have hz : (fun n => (binom (n+1) 0 : Int)) = (fun n => (binom n 0 : Int)) := by
        funext n
        simp [binom]
      rw [mass, hz, ih, coeff, Trial.total, Int.natCast_mul, Int.natCast_add, Int.add_mul]
    | succ r =>
      have hp : (fun n => (binom (n+1) (r+1) : Int)) =
          (fun n => (binom n (r+1) : Int) + (binom n r : Int)) := by
        funext n
        rw [binom, Int.natCast_add]
      rw [mass, hp, massAdd, ih, ih, coeff, Trial.total]
      simp only [Int.natCast_mul, Int.natCast_add, Int.add_mul, Int.mul_add]
      omega

/-- The gap of the upper and lower masses is an exact factorial moment. -/
theorem massGap (ts : List Trial) (d : Nat) :
    mass ts (upper d) - mass ts (lower d) = (coeff ts (2*d+2) : Int) := by
  rw [← massSub, funext (cutGap d), massBinom]

theorem massBounds (ts : List Trial) (d : Nat) :
    mass ts (lower d) ≤ ((ts.map Trial.good).prod : Int) ∧
    ((ts.map Trial.good).prod : Int) ≤ mass ts (upper d) := by
  rw [← massClear]
  exact ⟨massMono ts _ _ (fun n => (bonferroni d n).2.1),
    massMono ts _ _ (fun n => (bonferroni d n).2.2)⟩

/-- The independent model for any finite list of bands, allowing
different depths and different sets of available primes. -/
theorem independentSieve (trials : α → List Trial) (depth : α → Nat) (xs : List α) :
    let U := fun x => mass (trials x) (upper (depth x))
    let L := fun x => mass (trials x) (lower (depth x))
    let P := fun x => (((trials x).map Trial.good).prod : Int)
    (xs.map U).prod - correction U L xs ≤ (xs.map P).prod ∧
      (xs.map P).prod ≤ (xs.map U).prod := by
  intro U L P
  exact (productBounds P U L xs
    (fun x _ => ⟨Int.natCast_nonneg _, massBounds (trials x) (depth x)⟩)).2

def factorial : Nat → Nat
  | 0 => 1
  | r+1 => (r+1) * factorial r

/-- Keeping the constant and linear terms in the binomial expansion. -/
theorem firstTwo (a b r : Nat) :
    a^(r+1) + (r+1)*b*a^r ≤ (a+b)^(r+1) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have step := Nat.mul_le_mul_right (a+b) ih
    rw [← Nat.pow_succ] at step
    apply Nat.le_trans _ step
    rw [Nat.mul_add _ a b, Nat.add_mul (a^(r+1)) _ a, Nat.add_mul (a^(r+1)) _ b]
    rw [Nat.succ_mul (r+1) b, Nat.add_mul ((r+1)*b) b]
    rw [Nat.pow_succ a (r+1), Nat.mul_comm b (a^(r+1))]
    have eq : (r+1)*b*a^(r+1) = (r+1)*b*a^r*a := by
      rw [Nat.pow_succ, Nat.mul_assoc ((r+1)*b)]
    rw [eq]
    omega

/-- In a common denominator D, the probability of a hit at t is at
most t.rate / D. Multiplication by the number of outcomes and D^r
clears all denominators, including for the empty list and order zero. -/
theorem factorialBound (ts : List Trial) (D r : Nat)
    (rates : ∀ t ∈ ts, D * t.bad ≤ t.total * t.rate) :
    factorial r * D^r * coeff ts r ≤
      (ts.map Trial.total).prod * (ts.map Trial.rate).sum^r := by
  induction ts generalizing r with
  | nil =>
    cases r with
    | zero => simp [factorial, coeff, binom]
    | succ r => simp [coeff, binom]
  | cons t ts ih =>
    obtain ⟨ht, rest⟩ := List.forall_mem_cons.mp rates
    simp only [List.map_cons, List.prod_cons, List.sum_cons]
    cases r with
    | zero =>
      have h := ih 0 rest
      simp only [factorial, Nat.pow_zero, Nat.one_mul, Nat.mul_one] at h
      simpa only [coeff, factorial, Nat.pow_zero, Nat.one_mul, Nat.mul_one]
        using Nat.mul_le_mul_left t.total h
    | succ r =>
      let N := (ts.map Trial.total).prod
      let S := (ts.map Trial.rate).sum
      have h₁ := Nat.mul_le_mul_left t.total (ih (r+1) rest)
      have h₂ := Nat.mul_le_mul_left (r+1) (Nat.mul_le_mul ht (ih r rest))
      rw [coeff, Nat.mul_add]
      calc
        _ = t.total * (factorial (r+1) * D^(r+1) * coeff ts (r+1)) +
            (r+1) * (D * t.bad * (factorial r * D^r * coeff ts r)) := by
              congr 1
              · ac_rfl
              · rw [factorial, Nat.pow_succ]
                ac_rfl
        _ ≤ t.total * (N * S^(r+1)) +
            (r+1) * (t.total * t.rate * (N * S^r)) := Nat.add_le_add h₁ h₂
        _ = (t.total*N) * (S^(r+1) + (r+1)*t.rate*S^r) := by
              rw [Nat.mul_add]
              ac_rfl
        _ ≤ t.total*N * (S + t.rate)^(r+1) :=
              Nat.mul_le_mul_left _ (firstTwo S t.rate r)
        _ = _ := by rw [Nat.add_comm S t.rate]

/-- For order R the model gap divided by the number of outcomes is
at most (sum of rates divided by D)^R / R! when D is positive. -/
theorem brunBand (ts : List Trial) (D d : Nat)
    (rates : ∀ t ∈ ts, D * t.bad ≤ t.total * t.rate) :
    let R := 2*d + 2
    let U := mass ts (upper d)
    let L := mass ts (lower d)
    let P := ((ts.map Trial.good).prod : Int)
    L ≤ P ∧ P ≤ U ∧ U - L = (coeff ts R : Int) ∧
      factorial R * D^R * (U - L).toNat ≤
        (ts.map Trial.total).prod * (ts.map Trial.rate).sum^R := by
  intro R U L P
  refine ⟨(massBounds ts d).1, (massBounds ts d).2, massGap ts d, ?_⟩
  unfold U L
  rw [massGap, Int.toNat_natCast]
  exact factorialBound ts D R rates

/-- Global correction as a fraction of the full upper product.
The form with cleared denominators also handles zero upper factors. -/
theorem scaleCorrection (U L w : α → Int) (xs : List α) (D : Int)
    (localBound : ∀ x ∈ xs, 0 ≤ U x ∧ D * (U x - L x) ≤ w x * U x) :
    0 ≤ (xs.map U).prod ∧
    D * correction U L xs ≤ (xs.map w).sum * (xs.map U).prod := by
  induction xs with
  | nil => simp [correction]
  | cons x xs ih =>
    obtain ⟨⟨hu, hw⟩, rest⟩ := List.forall_mem_cons.mp localBound
    obtain ⟨hn, hc⟩ := ih rest
    simp only [List.map_cons, List.prod_cons, List.sum_cons, correction]
    refine ⟨Int.mul_nonneg hu hn, ?_⟩
    rw [Int.mul_add, Int.add_mul, ← Int.mul_assoc D (U x - L x),
      ← Int.mul_assoc (w x) (U x)]
    refine Int.add_le_add (Int.mul_le_mul_of_nonneg_right hw hn) ?_
    calc
      _ = U x * (D * correction U L xs) := by ac_rfl
      _ ≤ U x * ((xs.map w).sum * (xs.map U).prod) :=
        Int.mul_le_mul_of_nonneg_left hc hu
      _ = _ := by ac_rfl

/-- The lower estimate is positive when the upper product is positive
and the sum of the relative error numerators is less than D. -/
theorem brunModel (trials : α → List Trial) (depth : α → Nat) (xs : List α)
    (w : α → Int) (D : Int) (hd : 0 ≤ D)
    (budget : ∀ x ∈ xs, 0 ≤ w x ∧
      D * (coeff (trials x) (2 * depth x + 2) : Int) ≤
        w x * (((trials x).map Trial.good).prod : Int)) :
    let U := fun x => mass (trials x) (upper (depth x))
    let L := fun x => mass (trials x) (lower (depth x))
    let P := fun x => (((trials x).map Trial.good).prod : Int)
    let A := (xs.map U).prod
    let B := A - correction U L xs
    (D - (xs.map w).sum) * A ≤ D * B ∧
      D * B ≤ D * (xs.map P).prod ∧ D * (xs.map P).prod ≤ D * A := by
  intro U L P A B
  have h : ∀ x ∈ xs, 0 ≤ U x ∧ D * (U x - L x) ≤ w x * U x := by
    intro x hx
    obtain ⟨hw, he⟩ := budget x hx
    have hu := (massBounds (trials x) (depth x)).2
    refine ⟨Int.le_trans (Int.natCast_nonneg _) hu, ?_⟩
    unfold U L
    rw [massGap]
    exact Int.le_trans he (Int.mul_le_mul_of_nonneg_left hu hw)
  have hc := (scaleCorrection U L w xs D h).2
  obtain ⟨hl, hu⟩ := independentSieve trials depth xs
  refine ⟨?_, Int.mul_le_mul_of_nonneg_left hl hd, Int.mul_le_mul_of_nonneg_left hu hd⟩
  unfold B A
  rw [Int.sub_mul, Int.mul_sub]
  omega

end Brun
