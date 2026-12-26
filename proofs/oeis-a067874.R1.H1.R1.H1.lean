import OMAReductions.R_oeis_a067874_R1_H1_R1
import Mathlib

-- Step oeis-a067874.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a067874.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ p q : ℕ, p ≤ 300 → p.Prime → 101 < p → q.Prime → p < q → ¬ q * q ∣ primorial p - 1

/-!
# Squarefree lower neighbors of primorials for 101 < p ≤ 300

Factor lists from https://factordb.com/ (queries p#-1).
PARI/GP 2.17.0 supplied elliptic primality certificates. Small
terminal primes use Lucas certificates. Lean verifies all certificates,
each exact product, distinctness and the list of primes in range.
The verifier is reused from my contribution to mse-4632595, PR #376840.

The elliptic verifier below is reused from @Mapika.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/621afaf71e822fd9bc87b0f63ea37123c0c3a3ba/proofs/oeis-a072849.lean
-- Credit: @Mapika
Adapted portions of the curve addition and replay proofs are from
leanprover/hex-ecpp (c3127662195cab3c24c729c4bd5f0e8324835c79) and
leanprover/hex-ecpp-theory (2911ff9bb39ce993181c03d4c035279744d700bf).
The license for that work is reproduced at the end.
-/

/-!
Copyright (c) 2026 Lean FRO, LLC. All rights reserved.
Authors of Hex ECPP computational replay and its soundness theorem: Kim Morrison.
Adapted from the Apache-2.0 licensed leanprover/hex-ecpp and leanprover/hex-ecpp-theory.
This adaptation computes missing inverse witnesses and uses the elementary point count.
-/

namespace Hex.ECPP

def bitLength (n : ℕ) := n.log2 + 1
theorem lt_two_pow_bitLength (n : ℕ) : n < 2 ^ bitLength n := by
  simpa [bitLength, Nat.log2_eq_log_two] using (Nat.lt_pow_succ_log_self (by decide : 1 < 2) n)


/-- Coordinates used when checking a primality certificate's scalar
multiplication: either the point at infinity or a finite pair of natural
numbers. Curve membership and reduced coordinates are checked separately. -/
inductive Point where
  | infinity
  | affine (x y : Nat)
deriving Repr, BEq, DecidableEq

/-- Natural subtraction interpreted modulo `n`, for canonical operands. -/
def modSub (n a b : Nat) : Nat := (a % n + n - b % n) % n

/-- The equation of the short Weierstrass curve. -/
def onCurve (n a b x y : Nat) : Bool :=
  (y * y) % n == (x * x * x + a * x + b) % n

/-- A canonical point has both coordinates below the modulus. -/
def Point.canonical (n : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => x < n && y < n

/-- Infinity belongs to every short curve; finite points satisfy its equation. -/
def Point.onCurve (n a b : Nat) : Point → Bool
  | .infinity => true
  | .affine x y => Hex.ECPP.onCurve n a b x y

/-- Complete one division branch, consuming exactly one inverse witness. -/
def addWithInverse (n x₁ y₁ x₂ d v : Nat)
    (inverses : List Nat) : Option (Point × List Nat) := do
  let u := (inverses.head?).getD ((Nat.gcdA d n % (n : ℤ)).toNat)
  let rest := inverses.tail
  if !(u < n && d * u % n == 1) then none
  else
    let slope := v * u % n
    let x₃ := modSub n (modSub n (slope * slope % n) x₁) x₂
    let y₃ := modSub n (slope * (modSub n x₁ x₃) % n) y₁
    some (.affine x₃ y₃, rest)

/-- Partial affine addition with explicit inverse witnesses. -/
def add? (n a : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  match P, Q with
  | .infinity, Q => some (Q, inverses)
  | P, .infinity => some (P, inverses)
  | .affine x₁ y₁, .affine x₂ y₂ =>
    if x₁ == x₂ then
      if (y₁ + y₂) % n == 0 then some (.infinity, inverses)
      else if y₁ == y₂ then
        addWithInverse n x₁ y₁ x₂ (2 * y₁ % n)
          ((3 * x₁ * x₁ + a) % n) inverses
      else none
    else
      addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
        (modSub n y₂ y₁) inverses

/-- Replay accepts only canonical points on the supplied curve after each
addition. This makes both arithmetic invariants local, executable checks. -/
def checkedAdd? (n a b : Nat) (P Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) := do
  let (R, rest) ← add? n a P Q inverses
  if R.canonical n && R.onCurve n a b then some (R, rest) else none

/-- Accepted checked additions satisfy the raw branch and both local arithmetic invariants. -/
theorem checkedAdd_facts {n a b : Nat} {P Q R : Point}
    {ws rest : List Nat}
    (h : checkedAdd? n a b P Q ws = some (R, rest)) :
    add? n a P Q ws = some (R, rest) ∧
      R.canonical n = true ∧ R.onCurve n a b = true := by
  unfold checkedAdd? at h
  cases hadd : add? n a P Q ws with
  | none => simp [hadd] at h
  | some pair =>
      rcases pair with ⟨S, tail⟩
      simp [hadd] at h
      rcases h with ⟨⟨hcan, hcurve⟩, rfl, rfl⟩
      exact ⟨rfl, hcan, hcurve⟩

/-- Modular subtraction returns a canonical residue for a positive modulus. -/
theorem modSub_lt {n a b : Nat} (hn : 0 < n) : modSub n a b < n := by
  exact Nat.mod_lt _ hn

theorem addWithInverse_spec {n x₁ y₁ x₂ d v : Nat}
    {ws rest : List Nat} {R : Point}
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ u, True ∧ u < n ∧ d * u % n = 1 ∧
      R = .affine
        (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)
        (modSub n ((v * u % n) *
          (modSub n x₁ (modSub n (modSub n ((v * u % n) * (v * u % n) % n) x₁) x₂)) % n) y₁) := by
  unfold addWithInverse at h
  dsimp only at h
  generalize _val : ws.head?.getD ((Nat.gcdA d n % (n : ℤ)).toNat) = u at h
  split at h
  · contradiction
  · rename_i hguard
    simp only [Bool.not_eq_true'] at hguard
    have hvalid : (u < n && d * u % n == 1) = true := by
      cases hb : (u < n && d * u % n == 1) <;> simp_all
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hvalid
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨u, trivial, hvalid.1, hvalid.2, h.1.symm⟩

/-- Replay the remaining `bits` of `q`, from high index to low index. -/
def replayBits (n a b q : Nat) (Q : Point) :
    (bits : Nat) → Point → List Nat → Option (Point × List Nat)
  | 0, R, inverses => some (R, inverses)
  | bits + 1, R, inverses => do
      let (D, inverses) ← checkedAdd? n a b R R inverses
      let (S, inverses) ←
        if q.testBit bits then checkedAdd? n a b D Q inverses
        else some (D, inverses)
      replayBits n a b q Q bits S inverses

/-- Calculate `q • Q` by binary doubling and addition modulo `n`, verifying
the supplied inverse for every division. Return the resulting point and any
unused inverses, or `none` if a required arithmetic check fails. -/
def replay (n a b q : Nat) (Q : Point) (inverses : List Nat) :
    Option (Point × List Nat) :=
  replayBits n a b q Q (bitLength q) .infinity inverses

/-- Verify `q • Q = O` modulo `n`, with every supplied inverse used exactly
once. The certificate for `q` and the curve's nonsingularity are checked
separately by `check`. -/
def replayDone (n a b q : Nat) (Q : Point) (inverses : List Nat) : Bool :=
  match replay n a b q Q inverses with
  | some (.infinity, []) => true
  | _ => false

/-- Every point returned by an accepted replay prefix is a canonical point
on the supplied curve. The induction follows the actual bit schedule. -/
theorem replayBits_facts {n a b q : Nat} (Q : Point) :
    ∀ bits R S ws rest,
      R.canonical n = true → R.onCurve n a b = true →
      replayBits n a b q Q bits R ws = some (S, rest) →
      S.canonical n = true ∧ S.onCurve n a b = true
  | 0, R, S, ws, rest, hcan, hcurve, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      exact ⟨hcan, hcurve⟩
  | bits + 1, R, S, ws, rest, _, _, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
          rcases pair with ⟨D, ws₁⟩
          have hDf := checkedAdd_facts hD
          cases hbit : q.testBit bits with
          | false =>
              have hrec : replayBits n a b q Q bits D ws₁ =
                  some (S, rest) := by
                simpa [replayBits, hD, hbit] using h
              exact replayBits_facts Q bits D S ws₁ rest hDf.2.1 hDf.2.2 hrec
          | true =>
              cases hT : checkedAdd? n a b D Q ws₁ with
              | none => simp [replayBits, hD, hbit, hT] at h
              | some pair =>
                  rcases pair with ⟨T, ws₂⟩
                  have hTf := checkedAdd_facts hT
                  have hrec : replayBits n a b q Q bits T ws₂ =
                      some (S, rest) := by
                    simpa [replayBits, hD, hbit, hT] using h
                  exact replayBits_facts Q bits T S ws₂ rest
                    hTf.2.1 hTf.2.2 hrec

/-- A successful scalar replay returns canonical coordinates satisfying the curve equation. -/
theorem replay_facts {n a b q : Nat} {Q S : Point} {ws rest : List Nat}
    (h : replay n a b q Q ws = some (S, rest)) :
    S.canonical n = true ∧ S.onCurve n a b = true := by
  exact replayBits_facts Q (bitLength q) .infinity S ws rest
    (by rfl) (by rfl) h

/-- Scalar acceptance means infinity with no unused inverse witnesses. -/
theorem replayDone_eq_true_iff {n a b q : Nat} {Q : Point}
    {inverses : List Nat} :
    replayDone n a b q Q inverses = true ↔
      replay n a b q Q inverses = some (.infinity, []) := by
  unfold replayDone
  cases h : replay n a b q Q inverses with
  | none => simp
  | some pair =>
    rcases pair with ⟨P, ws⟩
    cases P <;> cases ws <;> simp

/-- The next binary digit extends the truncated scalar by its positional value. -/
theorem bit_mod_succ (q k : Nat) :
    q % 2 ^ (k + 1) =
      q % 2 ^ k + (q.testBit k).toNat * 2 ^ k := by
  rw [Nat.mod_pow_succ, Nat.toNat_testBit, Nat.mul_comm]


open WeierstrassCurve

/-- The short Weierstrass curve supplied by an ECPP step, reduced modulo `p`. -/
def shortCurve (p a b : ℕ) : WeierstrassCurve (ZMod p) :=
  ⟨0, 0, 0, a, b⟩

/-- The checker's short curve has zero coefficients `a₁`, `a₂` and `a₃`. -/
instance shortCurveIsShortNF (p a b : ℕ) : (shortCurve p a b).IsShortNF :=
  ⟨rfl, rfl, rfl⟩

/-- The checker coprimality guard excludes characteristics two and three. -/
theorem prime_divisor_gt_three {p n : ℕ} (prime : p.Prime) (hp : p ∣ n)
    (hmod : n % 6 = 1 ∨ n % 6 = 5) : 3 < p := by
  have hp2 := prime.two_le
  by_contra h
  have hsmall : p = 2 ∨ p = 3 := by omega
  rcases hsmall with rfl | rfl
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega
  · obtain ⟨k, rfl⟩ := hp
    rcases hmod with hmod | hmod <;> omega

/-- Reduction modulo a multiple of `p` preserves the residue in `ZMod p`. -/
theorem cast_mod {p n : ℕ} (hp : p ∣ n) (t : ℕ) :
    ((t % n : ℕ) : ZMod p) = t := by
  exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr
    ((Nat.mod_modEq t n).of_dvd hp)

/-- The checker's natural modular subtraction is field subtraction after
reduction at any prime divisor. -/
theorem cast_modSub {p n : ℕ} (hp : p ∣ n) (hn : 0 < n) (a b : ℕ) :
    ((modSub n a b : ℕ) : ZMod p) = (a : ZMod p) - b := by
  have hle : b % n ≤ a % n + n := by
    have hb := Nat.mod_lt b hn
    omega
  simp only [modSub, cast_mod hp, Nat.cast_sub hle, Nat.cast_add]
  rw [(ZMod.natCast_eq_zero_iff n p).mpr hp]
  ring

/-- A consumed inverse witness is an actual inverse in every prime residue field. -/
theorem inverse_witness {p n d u : ℕ} [Fact p.Prime] (hp : p ∣ n)
    (h : d * u % n = 1) : (u : ZMod p) = (d : ZMod p)⁻¹ := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  exact eq_inv_of_mul_eq_one_left (by simpa only [mul_comm] using hdu)

/-- The coordinates produced by a checked division branch are the field
secant or tangent formulas over every prime divisor. -/
theorem addWithInverse_reduced {p n x₁ y₁ x₂ d v : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h : addWithInverse n x₁ y₁ x₂ d v ws = some (R, rest)) :
    ∃ X Y : ℕ, R = .affine X Y ∧
      (X : ZMod p) = ((v : ZMod p) / d) ^ 2 - x₁ - x₂ ∧
      (Y : ZMod p) = ((v : ZMod p) / d) * ((x₁ : ZMod p) - X) - y₁ := by
  obtain ⟨u, _, _, hdu, rfl⟩ := addWithInverse_spec h
  let s := v * u % n
  let X := modSub n (modSub n (s * s % n) x₁) x₂
  let Y := modSub n (s * (modSub n x₁ X) % n) y₁
  have hs : (s : ZMod p) = (v : ZMod p) / d := by
    dsimp [s]
    rw [cast_mod hp, Nat.cast_mul, inverse_witness hp hdu, div_eq_mul_inv]
  refine ⟨X, Y, rfl, ?_, ?_⟩
  · dsimp [X]
    rw [cast_modSub hp hn, cast_modSub hp hn, cast_mod hp, Nat.cast_mul, hs]
    ring
  · dsimp [Y]
    rw [cast_modSub hp hn, cast_mod hp, Nat.cast_mul, cast_modSub hp hn, hs]

/-- A checked raw point lies on the reduced short curve. -/
theorem onCurve_reduced {p n a b x y : ℕ} (hp : p ∣ n)
    (h : onCurve n a b x y = true) :
    (shortCurve p a b).toAffine.Equation (x : ZMod p) (y : ZMod p) := by
  have heq : (y * y) % n = (x * x * x + a * x + b) % n := by
    simpa only [onCurve, beq_iff_eq] using h
  have heq' := congrArg (fun t : ℕ => (t : ZMod p)) heq
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add] at heq'
  rw [WeierstrassCurve.Affine.equation_iff]
  dsimp [shortCurve]
  simp only [zero_mul, add_zero]
  calc
    (y : ZMod p) ^ 2 = y * y := by ring
    _ = x * x * x + (a : ZMod p) * x + b := heq'
    _ = x ^ 3 + (a : ZMod p) * x + b := by ring

/-- The checked discriminant inverse makes the reduced short curve nonsingular. -/
theorem shortCurve_elliptic {p n a b inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (h : ((4 * a * a * a + 27 * b * b) * inv) % n = 1) :
    (shortCurve p a b).toAffine.IsElliptic := by
  letI : Fact p.Prime := ⟨prime⟩
  have hcast := congrArg (fun t : ℕ => (t : ZMod p)) h
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hcast
  have hfactor : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) * inv = 1 := by
    calc
      _ = (4 * (a : ZMod p) * a * a + 27 * (b : ZMod p) * b) * inv := by ring
      _ = 1 := hcast
  have hD : (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2) ≠ 0 := by
    intro hz
    have hzero : (0 : ZMod p) = 1 := by simpa only [hz, zero_mul] using hfactor
    exact zero_ne_one hzero
  have h16 : (16 : ZMod p) ≠ 0 := by
    intro hz
    have hdiv : p ∣ 16 := (ZMod.natCast_eq_zero_iff 16 p).mp hz
    have hpow : p ∣ 2 ^ 4 := by simpa using hdiv
    have h2 : p ∣ 2 := prime.dvd_of_dvd_pow hpow
    have : p ≤ 2 := Nat.le_of_dvd (by omega) h2
    omega
  apply (WeierstrassCurve.isElliptic_iff (shortCurve p a b)).2
  rw [WeierstrassCurve.Δ_of_isShortNF]
  dsimp [shortCurve]
  have hne : (-16 * (4 * (a : ZMod p) ^ 3 + 27 * (b : ZMod p) ^ 2)) ≠ 0 :=
    mul_ne_zero (neg_ne_zero.mpr h16) hD
  exact isUnit_iff_ne_zero.mpr hne

/-- A raw point represents an actual nonsingular affine point after reducing
its coordinates into a prime field. -/
def Point.Rep (p a b : ℕ) (raw : Point)
    (P : (shortCurve p a b).toAffine.Point) : Prop :=
  match raw with
  | .infinity => P = 0
  | .affine x y =>
      ∃ h : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p),
        P = .some _ _ h

/-- The checked starting point represents a nonidentity group element over
every prime divisor of the candidate. -/
theorem startingPoint_rep {p n a b x y inv : ℕ} (prime : p.Prime)
    (hp3 : 3 < p) (hp : p ∣ n)
    (hdisc : ((4 * a * a * a + 27 * b * b) * inv) % n = 1)
    (hcurve : onCurve n a b x y = true) :
    ∃ P : (shortCurve p a b).toAffine.Point,
      (Point.affine x y).Rep p a b P ∧ P ≠ 0 := by
  letI : Fact p.Prime := ⟨prime⟩
  letI : (shortCurve p a b).toAffine.IsElliptic :=
    shortCurve_elliptic prime hp3 hp hdisc
  have heq := onCurve_reduced hp hcurve
  have hnon : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p) :=
    (WeierstrassCurve.Affine.equation_iff_nonsingular).mp heq
  refine ⟨.some _ _ hnon, ⟨hnon, rfl⟩, ?_⟩
  exact WeierstrassCurve.Affine.Point.some_ne_zero hnon

/-- The witness quotient in the distinct-abscissa branch is Mathlib's
secant slope. -/
theorem secant_slope {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    (hp : p ∣ n) (hn : 0 < n) (hne : (x₁ : ZMod p) ≠ x₂) :
    (shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂ =
      ((modSub n y₂ y₁ : ℕ) : ZMod p) /
        ((modSub n x₂ x₁ : ℕ) : ZMod p) := by
  rw [WeierstrassCurve.Affine.slope, if_neg hne,
    cast_modSub hp hn, cast_modSub hp hn]
  have hy : (y₁ : ZMod p) - y₂ = -((y₂ : ZMod p) - y₁) := by ring
  have hx : (x₁ : ZMod p) - x₂ = -((x₂ : ZMod p) - x₁) := by ring
  rw [hy, hx]
  simp only [div_neg, neg_div, neg_neg]

/-- The witness quotient in the equal-point branch is Mathlib's tangent
slope. The inverse witness excludes a vertical tangent in every field. -/
theorem tangent_slope {p n a b x y u : ℕ} [Fact p.Prime]
    (hp : p ∣ n)
    (hu : (2 * y % n) * u % n = 1) :
    (shortCurve p a b).toAffine.slope x x y y =
      (((3 * x * x + a) % n : ℕ) : ZMod p) /
        (((2 * y) % n : ℕ) : ZMod p) := by
  have hdu := congrArg (fun t : ℕ => (t : ZMod p)) hu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hdu
  have h2y : (2 : ZMod p) * y ≠ 0 := by
    intro hz
    simp [hz] at hdu
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro hy
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at hy
    apply h2y
    have hsum : (y : ZMod p) + y = 0 := by
      nth_rw 1 [hy]
      exact neg_add_cancel _
    simpa only [two_mul] using hsum
  rw [WeierstrassCurve.Affine.slope, if_pos rfl, if_neg hne,
    cast_mod hp, cast_mod hp]
  simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
    sub_zero, Nat.cast_add, Nat.cast_mul]
  congr 1 <;> ring

/-- If raw coordinates equal Mathlib's affine addition formulas, they
represent the actual group sum. -/
theorem formula_rep {p a b x₁ y₁ x₂ y₂ X Y : ℕ} [Fact p.Prime]
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (hxy : ¬((x₁ : ZMod p) = x₂ ∧
      (y₁ : ZMod p) = (shortCurve p a b).toAffine.negY x₂ y₂))
    (hx : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂))
    (hy : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂)) :
    (Point.affine X Y).Rep p a b
      (.some _ _ h₁ + .some _ _ h₂) := by
  have hsum := (shortCurve p a b).toAffine.nonsingular_add h₁ h₂ hxy
  have hXY : (shortCurve p a b).toAffine.Nonsingular (X : ZMod p) (Y : ZMod p) := by
    rw [hx, hy]
    exact hsum
  refine ⟨hXY, ?_⟩
  rw [WeierstrassCurve.Affine.Point.add_some hxy]
  simp only [← hx, ← hy]

/-- A checked secant branch is the actual affine group sum in every prime
residue field. -/
theorem secant_rep {p n a b x₁ y₁ x₂ y₂ : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (h₁ : (shortCurve p a b).toAffine.Nonsingular (x₁ : ZMod p) (y₁ : ZMod p))
    (h₂ : (shortCurve p a b).toAffine.Nonsingular (x₂ : ZMod p) (y₂ : ZMod p))
    (h : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
      (modSub n y₂ y₁) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ h₁ + .some _ _ h₂) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one,
    cast_modSub hp hn] at hduF
  have hneq : (x₁ : ZMod p) ≠ x₂ := by
    intro heq
    have hz : (x₂ : ZMod p) - x₁ = 0 := sub_eq_zero.mpr heq.symm
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := secant_slope (a := a) (b := b)
    (x₁ := x₁) (y₁ := y₁) (x₂ := x₂) (y₂ := y₂) hp hn hneq
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x₁ x₂
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x₁ x₂ y₁
      ((shortCurve p a b).toAffine.slope x₁ x₂ y₁ y₂) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep h₁ h₂ (fun hxy => hneq hxy.1) hxF hyF

/-- A checked tangent branch is the actual affine group sum in every prime
residue field. -/
theorem tangent_rep {p n a b x y : ℕ} [Fact p.Prime]
    {ws rest : List ℕ} {R : Point} (hp : p ∣ n) (hn : 0 < n)
    (hpoint : (shortCurve p a b).toAffine.Nonsingular (x : ZMod p) (y : ZMod p))
    (h : addWithInverse n x y x (2 * y % n)
      ((3 * x * x + a) % n) ws = some (R, rest)) :
    R.Rep p a b (.some _ _ hpoint + .some _ _ hpoint) := by
  obtain ⟨u, _, _, hdu, _⟩ := addWithInverse_spec h
  have hduF := congrArg (fun t : ℕ => (t : ZMod p)) hdu
  simp only [cast_mod hp, Nat.cast_mul, Nat.cast_one] at hduF
  have hne : (y : ZMod p) ≠ (shortCurve p a b).toAffine.negY x y := by
    intro heq
    simp only [WeierstrassCurve.Affine.negY, shortCurve, zero_mul,
      sub_zero] at heq
    have hz : (2 : ZMod p) * y = 0 := by
      have hsum : (y : ZMod p) + y = 0 := by
        nth_rw 1 [heq]
        exact neg_add_cancel _
      simpa only [two_mul] using hsum
    norm_num only [Nat.cast_ofNat] at hduF
    rw [hz] at hduF
    simp at hduF
  obtain ⟨X, Y, rfl, hx, hy⟩ := addWithInverse_reduced hp hn h
  have hslope := tangent_slope (a := a) (b := b) (x := x) (y := y) hp hdu
  have hxF : (X : ZMod p) = (shortCurve p a b).toAffine.addX x x
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simpa only [WeierstrassCurve.Affine.addX, shortCurve,
      zero_mul, add_zero, zero_sub, sub_zero] using hx
  have hyF : (Y : ZMod p) = (shortCurve p a b).toAffine.addY x x y
      ((shortCurve p a b).toAffine.slope x x y y) := by
    rw [hslope]
    simp only [WeierstrassCurve.Affine.addY,
      WeierstrassCurve.Affine.negAddY, WeierstrassCurve.Affine.negY]
    have hxF' := hxF
    rw [hslope] at hxF'
    rw [← hxF']
    dsimp [shortCurve]
    simp only [zero_mul, sub_zero]
    ring_nf at hy ⊢
    exact hy
  exact formula_rep hpoint hpoint (fun hxy => hne hxy.2) hxF hyF

/-- Every accepted raw addition agrees with Mathlib's group law after
reduction to a prime divisor. -/
theorem add_rep {p n a b : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    {P Q R : Point} {U V : (shortCurve p a b).toAffine.Point}
    {ws rest : List ℕ} (hP : P.Rep p a b U) (hQ : Q.Rep p a b V)
    (h : add? n a P Q ws = some (R, rest)) :
    R.Rep p a b (U + V) := by
  cases P with
  | infinity =>
    simp only [Point.Rep] at hP
    simp only [add?] at h
    cases h
    simpa [hP] using hQ
  | affine x₁ y₁ =>
    cases Q with
    | infinity =>
      simp only [Point.Rep] at hQ
      simp only [add?] at h
      cases h
      simpa [hQ] using hP
    | affine x₂ y₂ =>
      obtain ⟨h₁, rfl⟩ := hP
      obtain ⟨h₂, rfl⟩ := hQ
      by_cases hx : x₁ = x₂
      · subst x₂
        by_cases hzero : (y₁ + y₂) % n = 0
        · have hfield := congrArg (fun t : ℕ => (t : ZMod p)) hzero
          simp only [cast_mod hp, Nat.cast_add, Nat.cast_zero] at hfield
          have hy : (y₁ : ZMod p) =
              (shortCurve p a b).toAffine.negY x₁ y₂ := by
            simp only [WeierstrassCurve.Affine.negY, shortCurve,
              zero_mul, sub_zero]
            exact eq_neg_of_add_eq_zero_left hfield
          have hgroup := WeierstrassCurve.Affine.Point.add_of_Y_eq
            (h₁ := h₁) (h₂ := h₂) rfl hy
          simp [add?, hzero] at h
          rcases h with ⟨rfl, rfl⟩
          simp [Point.Rep, hgroup]
        · by_cases hy : y₁ = y₂
          · subst y₂
            have h' : addWithInverse n x₁ y₁ x₁ (2 * y₁ % n)
                ((3 * x₁ * x₁ + a) % n) ws = some (R, rest) := by
              simpa [add?, hzero] using h
            exact tangent_rep hp hn h₁ h'
          · simp [add?, hzero, hy] at h
      · have h' : addWithInverse n x₁ y₁ x₂ (modSub n x₂ x₁)
            (modSub n y₂ y₁) ws = some (R, rest) := by
          simpa [add?, hx] using h
        exact secant_rep hp hn h₁ h₂ h'


/-- A nonzero point annihilated by a prime has that order, which divides the
cardinality of its finite group. -/
theorem prime_order_dvd_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ∣ Fintype.card G := by
  letI : Fact q.Prime := ⟨hq⟩
  have hord : addOrderOf Q = q := addOrderOf_eq_prime hzero hne
  rw [← hord]
  exact addOrderOf_dvd_card

/-- A prime annihilating a nonzero point is at most the finite group order. -/
theorem prime_order_le_card {G : Type*} [AddGroup G] [Fintype G]
    {q : ℕ} (hq : q.Prime) {Q : G} (hne : Q ≠ 0) (hzero : q • Q = 0) :
    q ≤ Fintype.card G := by
  exact Nat.le_of_dvd Fintype.card_pos (prime_order_dvd_card hq hne hzero)


/-- The structurally recursive raw replay computes the canonical binary
prefix of the scalar in the actual elliptic-curve group. -/
theorem replayBits_rep {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) :
    ∀ (k : ℕ) {R S : Point} {ws rest : List ℕ}
      (U : (shortCurve p a b).toAffine.Point),
      R.Rep p a b U → replayBits n a b q Q k R ws = some (S, rest) →
      S.Rep p a b ((2 ^ k) • U + (q % 2 ^ k) • V)
  | 0, R, S, ws, rest, U, hR, h => by
      simp only [replayBits, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨rfl, rfl⟩
      simpa [Nat.mod_one] using hR
  | k + 1, R, S, ws, rest, U, hR, h => by
      cases hD : checkedAdd? n a b R R ws with
      | none => simp [replayBits, hD] at h
      | some pair =>
        rcases pair with ⟨D, ws₁⟩
        have hDrep := add_rep hp hn hR hR (checkedAdd_facts hD).1
        cases hbit : q.testBit k with
        | false =>
          have hrec : replayBits n a b q Q k D ws₁ = some (S, rest) := by
            simpa [replayBits, hD, hbit] using h
          have hrecRep := replayBits_rep hp hn Q V hQ k (U + U) hDrep hrec
          have hscalar : (2 ^ k) • (U + U) + (q % 2 ^ k) • V =
              (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
            rw [bit_mod_succ]
            simp [hbit, pow_succ, mul_nsmul, nsmul_add, two_nsmul]
          rw [← hscalar]
          exact hrecRep
        | true =>
          cases hT : checkedAdd? n a b D Q ws₁ with
          | none => simp [replayBits, hD, hbit, hT] at h
          | some pair =>
            rcases pair with ⟨T, ws₂⟩
            have hrec : replayBits n a b q Q k T ws₂ = some (S, rest) := by
              simpa [replayBits, hD, hbit, hT] using h
            have hTrep := add_rep hp hn hDrep hQ (checkedAdd_facts hT).1
            have hrecRep := replayBits_rep hp hn Q V hQ k
              ((U + U) + V) hTrep hrec
            have hscalar : (2 ^ k) • ((U + U) + V) + (q % 2 ^ k) • V =
                (2 ^ (k + 1)) • U + (q % 2 ^ (k + 1)) • V := by
              rw [bit_mod_succ]
              simp [hbit, pow_succ, mul_nsmul, nsmul_add, add_nsmul, two_nsmul]
              abel
            rw [← hscalar]
            exact hrecRep

/-- If the complete replay returns infinity, its field point is annihilated
by the child subject. -/
theorem replay_zero {p n a b q : ℕ} [Fact p.Prime] (hp : p ∣ n) (hn : 0 < n)
    (Q : Point) (V : (shortCurve p a b).toAffine.Point)
    (hQ : Q.Rep p a b V) {ws rest : List ℕ}
    (h : replay n a b q Q ws = some (.infinity, rest)) : q • V = 0 := by
  have hrep := replayBits_rep hp hn Q V hQ (bitLength q)
    (R := .infinity) (S := .infinity) (ws := ws) (rest := rest)
    0 (by rfl) h
  change (2 ^ bitLength q) • (0 : (shortCurve p a b).toAffine.Point) +
    (q % 2 ^ bitLength q) • V = 0 at hrep
  simpa [Nat.mod_eq_of_lt (lt_two_pow_bitLength q)] using hrep


end Hex.ECPP

namespace Hex.ECPP.Hints
-- Fractions modulo n provide addition and multiplication without modular inverses.
structure Frac where
  num : Nat
  den : Nat

def Frac.lit (k : Nat) : Frac := ⟨k,1⟩
def Frac.plus (n : Nat) (a b : Frac) : Frac :=
  ⟨(a.num*b.den+b.num*a.den)%n, a.den*b.den%n⟩
def Frac.minus (n : Nat) (a b : Frac) : Frac :=
  ⟨modSub n (a.num*b.den) (b.num*a.den), a.den*b.den%n⟩
def Frac.times (n : Nat) (a b : Frac) : Frac :=
  ⟨a.num*b.num%n, a.den*b.den%n⟩
def Frac.recip (a : Frac) : Frac := ⟨a.den,a.num⟩

abbrev FPoint := Option (Frac × Frac)

-- Each division records its denominator and preceding product for one batch inversion.
structure Trail where
  prod : Nat
  steps : List (Nat × Nat)

def Trail.record (n : Nat) (t : Trail) (d : Frac) : Trail :=
  ⟨t.prod*d.num%n,(t.prod*d.den%n,d.num)::t.steps⟩

def add (n a : Nat) (left right : FPoint) (t : Trail) : FPoint × Trail :=
  match left,right with
  | none,Q => (Q,t)
  | P,none => (P,t)
  | some (x,y), some (u,v) =>
    let dx := u.minus n x
    if dx.num == 0 && (y.plus n v).num == 0 then (none,t)
    else
      let d := if dx.num == 0 then (Frac.lit 2).times n y else dx
      let top := if dx.num == 0 then
        (((Frac.lit 3).times n x).times n x).plus n (Frac.lit a)
        else v.minus n y
      let s := top.times n d.recip
      let X := ((s.times n s).minus n x).minus n u
      let Y := (s.times n (x.minus n X)).minus n y
      (some (X,Y), t.record n d)

def loop (n a q : Nat) (Q : FPoint) : Nat → FPoint → Trail → Trail
  | 0,_,t => t
  | k+1,R,t =>
    let (D,t) := add n a R R t
    let (S,t) := if q.testBit k then add n a D Q t else (D,t)
    loop n a q Q k S t

def denominators (n a q x y : Nat) : Trail :=
  loop n a q (some (.lit x,.lit y)) (bitLength q) none ⟨1,[]⟩

def recover (n inv : Nat) (steps : List (Nat × Nat)) : List Nat :=
  (steps.foldl (fun (acc : Nat × List Nat) (pair : Nat × Nat) =>
    ((acc.1 * pair.2)%n, ((acc.1 * pair.1)%n)::acc.2)) (inv,[])).2

def batch (n a q x y inv : Nat) : List Nat :=
  recover n inv (denominators n a q x y).steps

end Hex.ECPP.Hints
namespace Hex.ECPP

private def pointCode (p a b : ℕ) [Fact p.Prime] :
    (shortCurve p a b).toAffine.Point → Option (ZMod p × Bool)
  | .zero => none
  | .some x y _ => some (x, decide (y.val ≤ (-y).val))

private theorem pointCode_inj (p a b : ℕ) [Fact p.Prime] :
    Function.Injective (pointCode p a b) := by
  rintro ( _ | ⟨x,y,hy⟩) ( _ | ⟨X,Y,hY⟩) h
  · rfl
  · contradiction
  · contradiction
  · have hh : x = X ∧ (y.val ≤ (-y).val ↔ Y.val ≤ (-Y).val) := by
      simpa [pointCode] using h
    obtain ⟨rfl, hh⟩ := hh
    have ey := (WeierstrassCurve.Affine.equation_iff ..).mp hy.1
    have eY := (WeierstrassCurve.Affine.equation_iff ..).mp hY.1
    simp [shortCurve] at ey eY
    have e : y^2 = Y^2 := by rw [ey,eY]
    obtain h | h := sq_eq_sq_iff_eq_or_eq_neg.mp e
    · subst Y; rfl
    · have vv : y.val = Y.val := by
        have hh' := hh
        rw [h,neg_neg] at hh'
        rw [h]
        omega
      have he := ZMod.val_injective p vv
      subst Y; rfl

theorem elementary_prime_step {n a b x y dinv q : ℕ} (hint : ℕ)
    (hq : q.Prime) (h3 : 3 < n) (hmod : n % 6 = 1 ∨ n % 6 = 5)
    (hc : onCurve n a b x y = true)
    (hd : ((4*a*a*a + 27*b*b) * dinv) % n = 1)
    (hs : 2 * n.sqrt + 1 < q)
    (hr : replayDone n a b q (.affine x y) (Hints.batch n a q x y hint) = true) : n.Prime := by
  by_contra hnp
  let p := n.minFac
  have prime : p.Prime := Nat.minFac_prime (by omega : n ≠ 1)
  have dvd : p ∣ n := Nat.minFac_dvd n
  have small : p ≤ n.sqrt := (Nat.le_sqrt).mpr (by
    simpa only [pow_two] using Nat.minFac_sq_le_self (by omega : 0 < n) hnp)
  letI : Fact p.Prime := ⟨prime⟩
  have hp3 : 3 < p := prime_divisor_gt_three prime dvd hmod
  letI : (shortCurve p a b).toAffine.IsElliptic := shortCurve_elliptic prime hp3 dvd hd
  obtain ⟨P, hP, hP0⟩ := startingPoint_rep prime hp3 dvd hd hc
  have hz : q • P = 0 := replay_zero dvd (by omega) _ P hP (replayDone_eq_true_iff.mp hr)
  classical
  letI := Fintype.ofInjective (pointCode p a b) (pointCode_inj p a b)
  have ho := prime_order_le_card hq hP0 hz
  have hb := Fintype.card_le_of_injective (pointCode p a b) (pointCode_inj p a b)
  simp only [Fintype.card_option, Fintype.card_prod, ZMod.card, Fintype.card_bool] at hb
  omega

end Hex.ECPP

namespace LowerNeighbors
open Hex.ECPP

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a033933.R1.H2.R1.lean
-- Credit: @Falcury
/-- Radix sixteen powering with modular reductions and a bound on the exponent bit length. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    if e = 0 then 1 else
      (power p a f (e/16) ^ 16 % p) * (a ^ (e%16)) % p

theorem power_correct (p a f e : ℕ) (h : e < 16^f) :
    (power p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ f ih =>
    rw [pow_succ] at h
    have hh := ih (e/16) (by omega)
    by_cases hz : e = 0
    · simp [power,hz]
    · simp only [power,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,hh,← pow_mul,← pow_add]
      congr 1
      omega

def passes (p a f e : ℕ) : Bool := power p a f e % p == 1 % p

theorem passes_iff (p a f e : ℕ) (he : e < 16^f) :
    passes p a f e = true ↔ (a : ZMod p)^e = 1 := by
  rw [← power_correct p a f e he]
  simpa only [passes, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (power p a f e) 1 p).symm

/-- A row of a Pratt certificate may cite primes established by later rows. -/
def row (p a : ℕ) (fs known : List ℕ) : Bool :=
  decide (p-1 < 16^32) && decide (fs.prod = p-1) &&
  fs.all (fun q => known.contains q || (decide (q ≤ 500) && decide q.Prime)) &&
  passes p a 32 (p-1) && fs.eraseDups.all (fun q => !passes p a 32 ((p-1)/q))

theorem row_sound (p a : ℕ) (fs known : List ℕ) (hk : ∀ q ∈ known, Nat.Prime q)
    (ok : row p a fs known = true) : p.Prime := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨hbound,hprod⟩,hprime⟩,hbase⟩,hall⟩ := ok
  apply lucas_primality p (a : ZMod p) ((passes_iff _ _ _ _ hbound).mp hbase)
  intro q hq hd
  have hf : ∀ t ∈ fs, Prime t := by
    intro t ht
    rcases hprime t ht with h|h
    · exact (hk t h).prime
    · exact h.2.prime
  have hm := mem_list_primes_of_dvd_prod hq.prime hf (hprod ▸ hd)
  have he := Nat.lt_of_le_of_lt (Nat.div_le_self (p-1) q) hbound
  intro hc
  have hpass := (passes_iff p a 32 _ he).mpr hc
  have hfail := hall q (by simpa using hm)
  simp [hpass] at hfail

abbrev Rows := List (ℕ × ℕ × List ℕ)
def valid : Rows → Bool
  | [] => true
  | (p,a,fs)::tail => row p a fs (tail.map Prod.fst) && valid tail

lemma valid_sound (l : Rows) (h : valid l = true) : ∀ p ∈ l.map Prod.fst, Nat.Prime p := by
  induction l with
  | nil => simp
  | cons x tail ih =>
    obtain ⟨p,a,fs⟩ := x
    simp only [valid,Bool.and_eq_true] at h
    intro t ht
    simp only [List.map_cons,List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact row_sound _ _ _ _ (ih h.2) h.1
    · exact ih h.2 t ht


theorem leaf0 : Nat.Prime 311 := by decide +kernel
theorem leaf1 : Nat.Prime 331 := by decide +kernel
theorem leaf2 : Nat.Prime 349 := by decide +kernel
theorem leaf3 : Nat.Prime 389 := by decide +kernel
theorem leaf4 : Nat.Prime 409 := by decide +kernel
theorem leaf5 : Nat.Prime 443 := by decide +kernel

def base6 : Rows := [
  (521,3,[2,2,2,5,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf6 : Nat.Prime 521 :=
  valid_sound base6 (by decide +kernel) _ (by decide +kernel)

def base7 : Rows := [
  (641,3,[2,2,2,2,2,2,2,5])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf7 : Nat.Prime 641 :=
  valid_sound base7 (by decide +kernel) _ (by decide +kernel)

def base8 : Rows := [
  (673,5,[2,2,2,2,2,3,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf8 : Nat.Prime 673 :=
  valid_sound base8 (by decide +kernel) _ (by decide +kernel)

def base9 : Rows := [
  (719,11,[2,359])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf9 : Nat.Prime 719 :=
  valid_sound base9 (by decide +kernel) _ (by decide +kernel)

def base10 : Rows := [
  (757,2,[2,2,3,3,3,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf10 : Nat.Prime 757 :=
  valid_sound base10 (by decide +kernel) _ (by decide +kernel)

def base11 : Rows := [
  (811,3,[2,3,3,3,3,5])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf11 : Nat.Prime 811 :=
  valid_sound base11 (by decide +kernel) _ (by decide +kernel)

def base12 : Rows := [
  (1291,2,[2,3,5,43])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf12 : Nat.Prime 1291 :=
  valid_sound base12 (by decide +kernel) _ (by decide +kernel)

def base13 : Rows := [
  (1409,3,[2,2,2,2,2,2,2,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf13 : Nat.Prime 1409 :=
  valid_sound base13 (by decide +kernel) _ (by decide +kernel)

def base14 : Rows := [
  (2341,7,[2,2,3,3,5,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf14 : Nat.Prime 2341 :=
  valid_sound base14 (by decide +kernel) _ (by decide +kernel)

def base15 : Rows := [
  (2963,2,[2,1481]),
  (1481,3,[2,2,2,5,37])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf15 : Nat.Prime 2963 :=
  valid_sound base15 (by decide +kernel) _ (by decide +kernel)

def base16 : Rows := [
  (4111,12,[2,3,5,137])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf16 : Nat.Prime 4111 :=
  valid_sound base16 (by decide +kernel) _ (by decide +kernel)

def base17 : Rows := [
  (4261,2,[2,2,3,5,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf17 : Nat.Prime 4261 :=
  valid_sound base17 (by decide +kernel) _ (by decide +kernel)

def base18 : Rows := [
  (4871,11,[2,5,487])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf18 : Nat.Prime 4871 :=
  valid_sound base18 (by decide +kernel) _ (by decide +kernel)

def base19 : Rows := [
  (7027,2,[2,3,1171]),
  (1171,2,[2,3,3,5,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf19 : Nat.Prime 7027 :=
  valid_sound base19 (by decide +kernel) _ (by decide +kernel)

def base20 : Rows := [
  (9491,2,[2,5,13,73])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf20 : Nat.Prime 9491 :=
  valid_sound base20 (by decide +kernel) _ (by decide +kernel)

def base21 : Rows := [
  (15649,11,[2,2,2,2,2,3,163])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf21 : Nat.Prime 15649 :=
  valid_sound base21 (by decide +kernel) _ (by decide +kernel)

def base22 : Rows := [
  (23497,5,[2,2,2,3,11,89])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf22 : Nat.Prime 23497 :=
  valid_sound base22 (by decide +kernel) _ (by decide +kernel)

def base23 : Rows := [
  (24083,2,[2,12041]),
  (12041,3,[2,2,2,5,7,43])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf23 : Nat.Prime 24083 :=
  valid_sound base23 (by decide +kernel) _ (by decide +kernel)

def base24 : Rows := [
  (44753,3,[2,2,2,2,2797]),
  (2797,2,[2,2,3,233])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf24 : Nat.Prime 44753 :=
  valid_sound base24 (by decide +kernel) _ (by decide +kernel)

def base25 : Rows := [
  (53077,2,[2,2,3,4423]),
  (4423,3,[2,3,11,67])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf25 : Nat.Prime 53077 :=
  valid_sound base25 (by decide +kernel) _ (by decide +kernel)

def base26 : Rows := [
  (56543,5,[2,17,1663]),
  (1663,3,[2,3,277])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf26 : Nat.Prime 56543 :=
  valid_sound base26 (by decide +kernel) _ (by decide +kernel)

def base27 : Rows := [
  (142067,2,[2,251,283])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf27 : Nat.Prime 142067 :=
  valid_sound base27 (by decide +kernel) _ (by decide +kernel)

def base28 : Rows := [
  (142771,2,[2,3,5,4759]),
  (4759,3,[2,3,13,61])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf28 : Nat.Prime 142771 :=
  valid_sound base28 (by decide +kernel) _ (by decide +kernel)

def base29 : Rows := [
  (182309,2,[2,2,7,17,383])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf29 : Nat.Prime 182309 :=
  valid_sound base29 (by decide +kernel) _ (by decide +kernel)

def base30 : Rows := [
  (212909,2,[2,2,17,31,101])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf30 : Nat.Prime 212909 :=
  valid_sound base30 (by decide +kernel) _ (by decide +kernel)

def base31 : Rows := [
  (248161,19,[2,2,2,2,2,3,5,11,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf31 : Nat.Prime 248161 :=
  valid_sound base31 (by decide +kernel) _ (by decide +kernel)

def base32 : Rows := [
  (295201,23,[2,2,2,2,2,3,3,5,5,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf32 : Nat.Prime 295201 :=
  valid_sound base32 (by decide +kernel) _ (by decide +kernel)

def base33 : Rows := [
  (483209,3,[2,2,2,11,17,17,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf33 : Nat.Prime 483209 :=
  valid_sound base33 (by decide +kernel) _ (by decide +kernel)

def base34 : Rows := [
  (519577,10,[2,2,2,3,21649]),
  (21649,14,[2,2,2,2,3,11,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf34 : Nat.Prime 519577 :=
  valid_sound base34 (by decide +kernel) _ (by decide +kernel)

def base35 : Rows := [
  (565921,7,[2,2,2,2,2,3,3,3,5,131])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf35 : Nat.Prime 565921 :=
  valid_sound base35 (by decide +kernel) _ (by decide +kernel)

def base36 : Rows := [
  (711427,2,[2,3,118571]),
  (118571,2,[2,5,71,167])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf36 : Nat.Prime 711427 :=
  valid_sound base36 (by decide +kernel) _ (by decide +kernel)

def base37 : Rows := [
  (777041,3,[2,2,2,2,5,11,883]),
  (883,2,[2,3,3,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf37 : Nat.Prime 777041 :=
  valid_sound base37 (by decide +kernel) _ (by decide +kernel)

def base38 : Rows := [
  (786431,14,[2,5,78643]),
  (78643,11,[2,3,3,17,257])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf38 : Nat.Prime 786431 :=
  valid_sound base38 (by decide +kernel) _ (by decide +kernel)

def base39 : Rows := [
  (1176221,2,[2,2,5,23,2557]),
  (2557,2,[2,2,3,3,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf39 : Nat.Prime 1176221 :=
  valid_sound base39 (by decide +kernel) _ (by decide +kernel)

def base40 : Rows := [
  (4599659,2,[2,7,53,6199]),
  (6199,3,[2,3,1033]),
  (1033,5,[2,2,2,3,43])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf40 : Nat.Prime 4599659 :=
  valid_sound base40 (by decide +kernel) _ (by decide +kernel)

def base41 : Rows := [
  (15098753,3,[2,2,2,2,2,2,2,117959]),
  (117959,7,[2,58979]),
  (58979,2,[2,37,797]),
  (797,2,[2,2,199])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf41 : Nat.Prime 15098753 :=
  valid_sound base41 (by decide +kernel) _ (by decide +kernel)

def base42 : Rows := [
  (17515703,5,[2,8757851]),
  (8757851,2,[2,5,5,71,2467]),
  (2467,2,[2,3,3,137])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf42 : Nat.Prime 17515703 :=
  valid_sound base42 (by decide +kernel) _ (by decide +kernel)

def base43 : Rows := [
  (21871237,2,[2,2,3,131,13913]),
  (13913,3,[2,2,2,37,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf43 : Nat.Prime 21871237 :=
  valid_sound base43 (by decide +kernel) _ (by decide +kernel)

def base44 : Rows := [
  (27922541,2,[2,2,5,1396127]),
  (1396127,5,[2,53,13171]),
  (13171,11,[2,3,5,439])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf44 : Nat.Prime 27922541 :=
  valid_sound base44 (by decide +kernel) _ (by decide +kernel)

def base45 : Rows := [
  (39993893,2,[2,2,37,270229]),
  (270229,13,[2,2,3,7,3217]),
  (3217,5,[2,2,2,2,3,67])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf45 : Nat.Prime 39993893 :=
  valid_sound base45 (by decide +kernel) _ (by decide +kernel)

def base46 : Rows := [
  (65473937,5,[2,2,2,2,11,17,79,277])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf46 : Nat.Prime 65473937 :=
  valid_sound base46 (by decide +kernel) _ (by decide +kernel)

def base47 : Rows := [
  (91679677,21,[2,2,3,11,163,4261]),
  (4261,2,[2,2,3,5,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf47 : Nat.Prime 91679677 :=
  valid_sound base47 (by decide +kernel) _ (by decide +kernel)

def base48 : Rows := [
  (110654059,10,[2,3,23,801841]),
  (801841,7,[2,2,2,2,3,5,13,257])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf48 : Nat.Prime 110654059 :=
  valid_sound base48 (by decide +kernel) _ (by decide +kernel)

def base49 : Rows := [
  (841626607,21,[2,3,140271101]),
  (140271101,2,[2,2,5,5,1402711]),
  (1402711,15,[2,3,5,46757]),
  (46757,2,[2,2,11689]),
  (11689,7,[2,2,2,3,487])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf49 : Nat.Prime 841626607 :=
  valid_sound base49 (by decide +kernel) _ (by decide +kernel)

def base50 : Rows := [
  (1372062943,5,[2,3,3,3,25408573]),
  (25408573,2,[2,2,3,7,302483]),
  (302483,2,[2,151241]),
  (151241,7,[2,2,2,5,19,199])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf50 : Nat.Prime 1372062943 :=
  valid_sound base50 (by decide +kernel) _ (by decide +kernel)

def base51 : Rows := [
  (1450184819,2,[2,499,1453091]),
  (1453091,6,[2,5,331,439])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf51 : Nat.Prime 1450184819 :=
  valid_sound base51 (by decide +kernel) _ (by decide +kernel)

def base52 : Rows := [
  (1581363911,7,[2,5,7,29,769,1013]),
  (1013,3,[2,2,11,23]),
  (769,11,[2,2,2,2,2,2,2,2,3])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf52 : Nat.Prime 1581363911 :=
  valid_sound base52 (by decide +kernel) _ (by decide +kernel)

def base53 : Rows := [
  (2324921219,2,[2,1162460609]),
  (1162460609,3,[2,2,2,2,2,2,241,75367]),
  (75367,3,[2,3,3,53,79])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf53 : Nat.Prime 2324921219 :=
  valid_sound base53 (by decide +kernel) _ (by decide +kernel)

def base54 : Rows := [
  (2565890287,5,[2,3,73,5858197]),
  (5858197,2,[2,2,3,53,61,151])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf54 : Nat.Prime 2565890287 :=
  valid_sound base54 (by decide +kernel) _ (by decide +kernel)

def base55 : Rows := [
  (5869655087,5,[2,2934827543]),
  (2934827543,5,[2,1467413771]),
  (1467413771,6,[2,5,251,584627]),
  (584627,2,[2,7,41759]),
  (41759,7,[2,20879]),
  (20879,11,[2,11,13,73])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf55 : Nat.Prime 5869655087 :=
  valid_sound base55 (by decide +kernel) _ (by decide +kernel)

def base56 : Rows := [
  (6174446933,2,[2,2,1831,843043]),
  (843043,2,[2,3,23,41,149]),
  (1831,3,[2,3,5,61])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf56 : Nat.Prime 6174446933 :=
  valid_sound base56 (by decide +kernel) _ (by decide +kernel)

def base57 : Rows := [
  (10172884549,6,[2,2,3,59,3313,4337]),
  (4337,3,[2,2,2,2,271]),
  (3313,10,[2,2,2,2,3,3,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf57 : Nat.Prime 10172884549 :=
  valid_sound base57 (by decide +kernel) _ (by decide +kernel)

def base58 : Rows := [
  (10508085821,2,[2,2,5,89,5903419]),
  (5903419,2,[2,3,443,2221]),
  (2221,2,[2,2,3,5,37])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf58 : Nat.Prime 10508085821 :=
  valid_sound base58 (by decide +kernel) _ (by decide +kernel)

def base59 : Rows := [
  (15414974591,7,[2,5,41,37597499]),
  (37597499,2,[2,547,34367]),
  (34367,5,[2,17183]),
  (17183,5,[2,11,11,71]),
  (547,2,[2,3,7,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf59 : Nat.Prime 15414974591 :=
  valid_sound base59 (by decide +kernel) _ (by decide +kernel)

def base60 : Rows := [
  (38746702321,11,[2,2,2,2,3,5,41,3937673]),
  (3937673,3,[2,2,2,61,8069]),
  (8069,2,[2,2,2017]),
  (2017,5,[2,2,2,2,2,3,3,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf60 : Nat.Prime 38746702321 :=
  valid_sound base60 (by decide +kernel) _ (by decide +kernel)

def base61 : Rows := [
  (42697366619,2,[2,19,167,683,9851]),
  (9851,2,[2,5,5,197]),
  (683,5,[2,11,31])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf61 : Nat.Prime 42697366619 :=
  valid_sound base61 (by decide +kernel) _ (by decide +kernel)

def base62 : Rows := [
  (2463838256443,2,[2,3,23,17853900409]),
  (17853900409,13,[2,2,2,3,3,193,1284823]),
  (1284823,5,[2,3,3,3,3,7,11,103])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf62 : Nat.Prime 2463838256443 :=
  valid_sound base62 (by decide +kernel) _ (by decide +kernel)

def base63 : Rows := [
  (12575441052481,11,[2,2,2,2,2,2,3,5,113,115924051]),
  (115924051,2,[2,3,3,5,5,11,11,2129]),
  (2129,3,[2,2,2,2,7,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf63 : Nat.Prime 12575441052481 :=
  valid_sound base63 (by decide +kernel) _ (by decide +kernel)

def base64 : Rows := [
  (13170522280541,2,[2,2,5,24953,26390659]),
  (26390659,3,[2,3,7,19,33071]),
  (33071,11,[2,5,3307]),
  (3307,2,[2,3,19,29]),
  (24953,3,[2,2,2,3119]),
  (3119,7,[2,1559]),
  (1559,19,[2,19,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf64 : Nat.Prime 13170522280541 :=
  valid_sound base64 (by decide +kernel) _ (by decide +kernel)

def base65 : Rows := [
  (20962699238647,5,[2,3,3,3,11,47,79,967,9829]),
  (9829,10,[2,2,3,3,3,7,13]),
  (967,5,[2,3,7,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf65 : Nat.Prime 20962699238647 :=
  valid_sound base65 (by decide +kernel) _ (by decide +kernel)

def base66 : Rows := [
  (31376977774573,5,[2,2,3,97,3119,8642567]),
  (8642567,5,[2,359,12037]),
  (12037,5,[2,2,3,17,59]),
  (3119,7,[2,1559]),
  (1559,19,[2,19,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf66 : Nat.Prime 31376977774573 :=
  valid_sound base66 (by decide +kernel) _ (by decide +kernel)

def base67 : Rows := [
  (33637693242743,5,[2,67,211,461,2580703]),
  (2580703,5,[2,3,17,25301]),
  (25301,3,[2,2,5,5,11,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf67 : Nat.Prime 33637693242743 :=
  valid_sound base67 (by decide +kernel) _ (by decide +kernel)

def base68 : Rows := [
  (41204155505831,26,[2,5,2341,1760109163]),
  (1760109163,5,[2,3,7,67,625483]),
  (625483,3,[2,3,3,3,3,3,3,3,11,13]),
  (2341,7,[2,2,3,3,5,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf68 : Nat.Prime 41204155505831 :=
  valid_sound base68 (by decide +kernel) _ (by decide +kernel)

def base69 : Rows := [
  (70130101304951,7,[2,5,5,676493,2073343]),
  (2073343,3,[2,3,31,71,157]),
  (676493,2,[2,2,53,3191]),
  (3191,11,[2,5,11,29])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf69 : Nat.Prime 70130101304951 :=
  valid_sound base69 (by decide +kernel) _ (by decide +kernel)

def base70 : Rows := [
  (70587793986617,3,[2,2,2,11681,20947,36061]),
  (36061,2,[2,2,3,5,601]),
  (601,7,[2,2,2,3,5,5]),
  (20947,3,[2,3,3491]),
  (3491,2,[2,5,349]),
  (11681,3,[2,2,2,2,2,5,73])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf70 : Nat.Prime 70587793986617 :=
  valid_sound base70 (by decide +kernel) _ (by decide +kernel)

def base71 : Rows := [
  (245652323403761,6,[2,2,2,2,5,7,13,43,647,1212877]),
  (1212877,2,[2,2,3,3,7,4813]),
  (4813,2,[2,2,3,401]),
  (647,5,[2,17,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf71 : Nat.Prime 245652323403761 :=
  valid_sound base71 (by decide +kernel) _ (by decide +kernel)

def base72 : Rows := [
  (448045542064369,11,[2,2,2,2,3,3,1783,4507,387187]),
  (387187,5,[2,3,47,1373]),
  (1373,2,[2,2,7,7,7]),
  (4507,2,[2,3,751]),
  (751,3,[2,3,5,5,5]),
  (1783,10,[2,3,3,3,3,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf72 : Nat.Prime 448045542064369 :=
  valid_sound base72 (by decide +kernel) _ (by decide +kernel)

def base73 : Rows := [
  (2718987378107653,5,[2,2,3,3,29,11969,217594957]),
  (217594957,2,[2,2,3,109,166357]),
  (166357,5,[2,2,3,3,4621]),
  (4621,2,[2,2,3,5,7,11]),
  (11969,3,[2,2,2,2,2,2,11,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf73 : Nat.Prime 2718987378107653 :=
  valid_sound base73 (by decide +kernel) _ (by decide +kernel)

def base74 : Rows := [
  (10639208937288223,3,[2,3,3,15889,37199771111]),
  (37199771111,19,[2,5,17,19,233,49429]),
  (49429,2,[2,2,3,3,1373]),
  (1373,2,[2,2,7,7,7]),
  (15889,21,[2,2,2,2,3,331])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf74 : Nat.Prime 10639208937288223 :=
  valid_sound base74 (by decide +kernel) _ (by decide +kernel)

def base75 : Rows := [
  (12318911453427703,3,[2,3,257,152017,52552793]),
  (52552793,3,[2,2,2,23,285613]),
  (285613,2,[2,2,3,23801]),
  (23801,3,[2,2,2,5,5,7,17]),
  (152017,10,[2,2,2,2,3,3167]),
  (3167,5,[2,1583]),
  (1583,5,[2,7,113])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf75 : Nat.Prime 12318911453427703 :=
  valid_sound base75 (by decide +kernel) _ (by decide +kernel)

def base76 : Rows := [
  (53836523233421347,3,[2,3,3,11,23,1867,74099,85453]),
  (85453,2,[2,2,3,7121]),
  (7121,3,[2,2,2,2,5,89]),
  (74099,2,[2,37049]),
  (37049,6,[2,2,2,11,421]),
  (1867,2,[2,3,311])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf76 : Nat.Prime 53836523233421347 :=
  valid_sound base76 (by decide +kernel) _ (by decide +kernel)

def base77 : Rows := [
  (166748157677124857,3,[2,2,2,7,21107587,141069923]),
  (141069923,2,[2,7,7,149,9661]),
  (9661,2,[2,2,3,5,7,23]),
  (21107587,2,[2,3,61,101,571]),
  (571,3,[2,3,5,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf77 : Nat.Prime 166748157677124857 :=
  valid_sound base77 (by decide +kernel) _ (by decide +kernel)

def base78 : Rows := [
  (566471804985844321,17,[2,2,2,2,2,3,5,26959,80231,545621]),
  (545621,2,[2,2,5,27281]),
  (27281,6,[2,2,2,2,5,11,31]),
  (80231,7,[2,5,71,113]),
  (26959,6,[2,3,4493]),
  (4493,2,[2,2,1123]),
  (1123,2,[2,3,11,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf78 : Nat.Prime 566471804985844321 :=
  valid_sound base78 (by decide +kernel) _ (by decide +kernel)

def base79 : Rows := [
  (567840892706882863,3,[2,3,41,17697077,130433761]),
  (130433761,7,[2,2,2,2,2,3,3,3,5,109,277]),
  (17697077,2,[2,2,29,41,61,61])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf79 : Nat.Prime 567840892706882863 :=
  valid_sound base79 (by decide +kernel) _ (by decide +kernel)

def base80 : Rows := [
  (4784328604523758357,5,[2,2,3,3,11,61,71,73,229,2221,75133]),
  (75133,2,[2,2,3,3,2087]),
  (2087,5,[2,7,149]),
  (2221,2,[2,2,3,5,37])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf80 : Nat.Prime 4784328604523758357 :=
  valid_sound base80 (by decide +kernel) _ (by decide +kernel)

def base81 : Rows := [
  (141929971892850488111,7,[2,5,1547437,9171938624503]),
  (9171938624503,3,[2,3,61,18257,1372621]),
  (1372621,2,[2,2,3,5,22877]),
  (22877,2,[2,2,7,19,43]),
  (18257,5,[2,2,2,2,7,163]),
  (1547437,2,[2,2,3,11,19,617]),
  (617,3,[2,2,2,7,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf81 : Nat.Prime 141929971892850488111 :=
  valid_sound base81 (by decide +kernel) _ (by decide +kernel)

def base82 : Rows := [
  (364235297758479811711,3,[2,3,3,5,27241,148564988949859]),
  (148564988949859,2,[2,3,13,23,67,4993,247547]),
  (247547,2,[2,13,9521]),
  (9521,3,[2,2,2,2,5,7,17]),
  (4993,5,[2,2,2,2,2,2,2,3,13]),
  (27241,17,[2,2,2,3,5,227])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf82 : Nat.Prime 364235297758479811711 :=
  valid_sound base82 (by decide +kernel) _ (by decide +kernel)

def base83 : Rows := [
  (962389165640406763213,2,[2,2,3,3,3,3,151,293,607,110604413263]),
  (110604413263,5,[2,3,7,2633438411]),
  (2633438411,6,[2,5,263343841]),
  (263343841,13,[2,2,2,2,2,3,5,139,3947]),
  (3947,2,[2,1973]),
  (1973,2,[2,2,17,29]),
  (607,3,[2,3,101])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf83 : Nat.Prime 962389165640406763213 :=
  valid_sound base83 (by decide +kernel) _ (by decide +kernel)

def base84 : Rows := [
  (3999482907847590539053,6,[2,2,3,3,53,73,211,5238923,25976351]),
  (25976351,7,[2,5,5,519527]),
  (519527,7,[2,7,43,863]),
  (863,5,[2,431]),
  (5238923,2,[2,13,201497]),
  (201497,3,[2,2,2,89,283])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf84 : Nat.Prime 3999482907847590539053 :=
  valid_sound base84 (by decide +kernel) _ (by decide +kernel)

def base85 : Rows := [
  (9966924050498910251857,5,[2,2,2,2,3,3,11,16339,385106189600381]),
  (385106189600381,2,[2,2,5,4200629,4583911]),
  (4583911,13,[2,3,5,47,3251]),
  (3251,6,[2,5,5,5,13]),
  (4200629,2,[2,2,23,45659]),
  (45659,2,[2,37,617]),
  (617,3,[2,2,2,7,11]),
  (16339,2,[2,3,7,389])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf85 : Nat.Prime 9966924050498910251857 :=
  valid_sound base85 (by decide +kernel) _ (by decide +kernel)

def base86 : Rows := [
  (188573541523110659271203,2,[2,7,11,17,109,109,3031019,2000181751]),
  (2000181751,3,[2,3,5,5,5,7,17,73,307]),
  (3031019,2,[2,1515509]),
  (1515509,2,[2,2,223,1699]),
  (1699,3,[2,3,283])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf86 : Nat.Prime 188573541523110659271203 :=
  valid_sound base86 (by decide +kernel) _ (by decide +kernel)

def base87 : Rows := [
  (303665792864057405074693,5,[2,2,3,3,7,17,29,2444265694839317147]),
  (2444265694839317147,2,[2,7,174590406774236939]),
  (174590406774236939,2,[2,12611,6922147600279]),
  (6922147600279,3,[2,3,3,384563755571]),
  (384563755571,6,[2,5,593,64850549]),
  (64850549,2,[2,2,7,71,32621]),
  (32621,3,[2,2,5,7,233]),
  (593,3,[2,2,2,2,37]),
  (12611,2,[2,5,13,97])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf87 : Nat.Prime 303665792864057405074693 :=
  valid_sound base87 (by decide +kernel) _ (by decide +kernel)

def base88 : Rows := [
  (2345476528134511293575297,3,[2,2,2,2,2,2,2,29,631863288829340326933]),
  (631863288829340326933,2,[2,2,3,2579533279,20412713609]),
  (20412713609,3,[2,2,2,7,7,347,150067]),
  (150067,2,[2,3,3,3,7,397]),
  (2579533279,3,[2,3,7,43,523,2731]),
  (2731,3,[2,3,5,7,13]),
  (523,2,[2,3,3,29])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf88 : Nat.Prime 2345476528134511293575297 :=
  valid_sound base88 (by decide +kernel) _ (by decide +kernel)

def base89 : Rows := [
  (3881590179124452191153083,3,[2,3,3,19,262259467,43276526930213]),
  (43276526930213,2,[2,2,116789,92638277]),
  (92638277,2,[2,2,53,436973]),
  (436973,2,[2,2,29,3767]),
  (3767,5,[2,7,269]),
  (116789,2,[2,2,7,43,97]),
  (262259467,2,[2,3,7,7,337,2647]),
  (2647,3,[2,3,3,3,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf89 : Nat.Prime 3881590179124452191153083 :=
  valid_sound base89 (by decide +kernel) _ (by decide +kernel)

def base90 : Rows := [
  (3903552776732446839822199,3,[2,3,7,743,1373,234120779,389144999]),
  (389144999,11,[2,11,17688409]),
  (17688409,13,[2,2,2,3,737017]),
  (737017,10,[2,2,2,3,7,41,107]),
  (234120779,2,[2,5077,23057]),
  (23057,5,[2,2,2,2,11,131]),
  (5077,2,[2,2,3,3,3,47]),
  (1373,2,[2,2,7,7,7]),
  (743,5,[2,7,53])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf90 : Nat.Prime 3903552776732446839822199 :=
  valid_sound base90 (by decide +kernel) _ (by decide +kernel)

def base91 : Rows := [
  (4938679937132087522704219,2,[2,3,3,11,19681,153763,287393,28679429]),
  (28679429,2,[2,2,59,121523]),
  (121523,2,[2,60761]),
  (60761,6,[2,2,2,5,7,7,31]),
  (287393,5,[2,2,2,2,2,7,1283]),
  (1283,2,[2,641]),
  (641,3,[2,2,2,2,2,2,2,5]),
  (153763,2,[2,3,7,7,523]),
  (523,2,[2,3,3,29]),
  (19681,11,[2,2,2,2,2,3,5,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf91 : Nat.Prime 4938679937132087522704219 :=
  valid_sound base91 (by decide +kernel) _ (by decide +kernel)

def base92 : Rows := [
  (13991128678227301652750227,2,[2,3,11,11,199,613,157980170878833673]),
  (157980170878833673,5,[2,2,2,3,3,19,229,504290746951]),
  (504290746951,3,[2,3,5,5,23,31,4715201]),
  (4715201,3,[2,2,2,2,2,2,5,5,7,421]),
  (613,2,[2,2,3,3,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf92 : Nat.Prime 13991128678227301652750227 :=
  valid_sound base92 (by decide +kernel) _ (by decide +kernel)

def base93 : Rows := [
  (20988504343363646127926611,3,[2,3,3,5,107,2179491624440669379847]),
  (2179491624440669379847,3,[2,3,363248604073444896641]),
  (363248604073444896641,3,[2,2,2,2,2,2,2,5,23,2273,10856671777669]),
  (10856671777669,6,[2,2,3,19,71,670661711]),
  (670661711,11,[2,5,67066171]),
  (67066171,10,[2,3,5,2235539]),
  (2235539,2,[2,1117769]),
  (1117769,3,[2,2,2,139721]),
  (139721,15,[2,2,2,5,7,499]),
  (2273,3,[2,2,2,2,2,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf93 : Nat.Prime 20988504343363646127926611 :=
  valid_sound base93 (by decide +kernel) _ (by decide +kernel)

def base94 : Rows := [
  (20996638941932036180486431,6,[2,3,5,7,241,187320577,2214766551719]),
  (2214766551719,7,[2,7,7,79,286071629]),
  (286071629,2,[2,2,71517907]),
  (71517907,3,[2,3,3,97,40961]),
  (40961,3,[2,2,2,2,2,2,2,2,2,2,2,2,2,5]),
  (187320577,5,[2,2,2,2,2,2,2,2,3,191,1277]),
  (1277,2,[2,2,11,29])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf94 : Nat.Prime 20996638941932036180486431 :=
  valid_sound base94 (by decide +kernel) _ (by decide +kernel)

def base95 : Rows := [
  (4268015997254209,11,[2,2,2,2,2,2,3,3,23,43,7492163797]),
  (7492163797,2,[2,2,3,3,3,13,23,232013]),
  (232013,2,[2,2,11,5273]),
  (5273,3,[2,2,2,659]),
  (659,2,[2,7,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf95 : Nat.Prime 4268015997254209 :=
  valid_sound base95 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage95_0 : Nat.Prime 97957120305761011573774669 := by
  apply elementary_prime_step 75574155764585762666910497 (a := 0) (b := 1461983363430840748218415)
    (x := 91338195835639527223443299) (y := 17502398914244426422749394) (dinv := 29101559728908761735261235) leaf95 <;> decide +kernel

def base96 : Rows := [
  (49354320752485429,2,[2,2,3,1601,3023,849795553]),
  (849795553,5,[2,2,2,2,2,3,3,751,3929]),
  (3929,3,[2,2,2,491]),
  (751,3,[2,3,5,5,5]),
  (3023,5,[2,1511]),
  (1511,11,[2,5,151]),
  (1601,3,[2,2,2,2,2,2,5,5])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf96 : Nat.Prime 49354320752485429 :=
  valid_sound base96 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage96_0 : Nat.Prime 619780408302187874237918207 := by
  apply elementary_prime_step 347224206063936684129837822 (a := 619780408302187874186250332) (b := 175774110750)
    (x := 389804158550961035320329824) (y := 242767614624917332290231835) (dinv := 108681782153874018855047901) leaf96 <;> decide +kernel

def base97 : Rows := [
  (329386213919977,5,[2,2,2,3,19,73,6983,1417019]),
  (1417019,2,[2,17,71,587]),
  (587,2,[2,293]),
  (6983,5,[2,3491]),
  (3491,2,[2,5,349])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf97 : Nat.Prime 329386213919977 :=
  valid_sound base97 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage97_0 : Nat.Prime 1217670675652709713577568997 := by
  apply elementary_prime_step 761646387176289676003518425 (a := 0) (b := 1)
    (x := 88601501672185711812550908) (y := 197438771486159026098269169) (dinv := 1172571761739646390852473849) leaf97 <;> decide +kernel

def base98 : Rows := [
  (7458044718899107,3,[2,3,3,17,8387,2906008723]),
  (2906008723,2,[2,3,3,161444929]),
  (161444929,11,[2,2,2,2,2,2,3,840859]),
  (840859,2,[2,3,140143]),
  (140143,5,[2,3,23357]),
  (23357,2,[2,2,5839]),
  (5839,6,[2,3,7,139]),
  (8387,2,[2,7,599]),
  (599,7,[2,13,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf98 : Nat.Prime 7458044718899107 :=
  valid_sound base98 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage98_0 : Nat.Prime 1231393632556286622892198907 := by
  apply elementary_prime_step 783793504566463761609927681 (a := 1231393632556286622840531032) (b := 1231393632556286447118088157)
    (x := 43892297244547991168767050) (y := 1163884722182275867184879115) (dinv := 67777887116372625613918511) leaf98 <;> decide +kernel

def base99 : Rows := [
  (453633021620575411,2,[2,3,5,43,453571,775299799]),
  (775299799,3,[2,3,3,7,13,473321]),
  (473321,3,[2,2,2,5,11833]),
  (11833,5,[2,2,2,3,17,29]),
  (453571,2,[2,3,5,13,1163]),
  (1163,5,[2,7,83])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf99 : Nat.Prime 453633021620575411 :=
  valid_sound base99 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage99_0 : Nat.Prime 1917155688123066068833010437 := by
  apply elementary_prime_step 1409164673410150860107160913 (a := 0) (b := 1440442003347720075975677888)
    (x := 445826969291458772250173612) (y := 409326521854057574001158268) (dinv := 32963505226048322792871461) leaf99 <;> decide +kernel

def base100 : Rows := [
  (2997225502099471,6,[2,3,3,3,5,11100835192961]),
  (11100835192961,6,[2,2,2,2,2,2,2,5,19,73,443,28229]),
  (28229,2,[2,2,7057]),
  (7057,5,[2,2,2,2,3,3,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf100 : Nat.Prime 2997225502099471 :=
  valid_sound base100 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage100_0 : Nat.Prime 159007749176630852731456588081 := by
  apply elementary_prime_step 157462232519977054919724470837 (a := 0) (b := 11686761151020003002862868321)
    (x := 49817086377738237973045853068) (y := 57217476070468211951844270560) (dinv := 39916054904105497543735212699) leaf100 <;> decide +kernel

def base101 : Rows := [
  (11812152792084363543101,2,[2,2,5,5,153422791,769908611041]),
  (769908611041,7,[2,2,2,2,2,3,5,61,26294693]),
  (26294693,2,[2,2,2357,2789]),
  (2789,2,[2,2,17,41]),
  (2357,2,[2,2,19,31]),
  (153422791,7,[2,3,5,17,283,1063]),
  (1063,3,[2,3,3,59])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf101 : Nat.Prime 11812152792084363543101 :=
  valid_sound base101 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage101_0 : Nat.Prime 283401055985955918267159853871 := by
  apply elementary_prime_step 245865421871546345797594711097 (a := 178646488132472909256135836640) (b := 9703515138237336722536402737)
    (x := 127156379963553062479596964068) (y := 275008993103369115483101468246) (dinv := 5405606061153458809784696575) leaf101 <;> decide +kernel

def base102 : Rows := [
  (112126514088283183071211,3,[2,3,5,881,4242395538716730347]),
  (4242395538716730347,2,[2,7,7,7253,1789153,3335953]),
  (3335953,5,[2,2,2,2,3,69499]),
  (69499,3,[2,3,3,3,3,3,11,13]),
  (1789153,5,[2,2,2,2,2,3,18637]),
  (18637,2,[2,2,3,1553]),
  (1553,3,[2,2,2,2,97]),
  (7253,2,[2,2,7,7,37]),
  (881,3,[2,2,2,2,5,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf102 : Nat.Prime 112126514088283183071211 :=
  valid_sound base102 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage102_0 : Nat.Prime 75057984242015536975478208351523 := by
  apply elementary_prime_step 22523699033994923465158425062267 (a := 0) (b := 8691011583464856864450086860939)
    (x := 14875064678052909687934378359222) (y := 57795606860016888611174353166798) (dinv := 33342609154897426871368952033499) leaf102 <;> decide +kernel

def base103 : Rows := [
  (1715321137455998261941,7,[2,2,3,5,23,23,431,2885261,43458641]),
  (43458641,3,[2,2,2,2,5,543233]),
  (543233,3,[2,2,2,2,2,2,2,2,2,1061]),
  (1061,2,[2,2,5,53]),
  (2885261,2,[2,2,5,7,37,557]),
  (557,2,[2,2,139])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf103 : Nat.Prime 1715321137455998261941 :=
  valid_sound base103 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage103_0 : Nat.Prime 89644308483145450484697016758269 := by
  apply elementary_prime_step 33096706397264369097565648147693 (a := 69521572485767722388340081528614) (b := 0)
    (x := 16129261626072852492680198911050) (y := 80617323025434145757149999331708) (dinv := 62202547363014655839433528761288) leaf103 <;> decide +kernel

def base104 : Rows := [
  (62858444111535001,14,[2,2,2,3,5,5,5,5,19,220555944251]),
  (220555944251,2,[2,5,5,5,71,12425687]),
  (12425687,5,[2,7,13,67,1019]),
  (1019,2,[2,509]),
  (509,2,[2,2,127])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf104 : Nat.Prime 62858444111535001 :=
  valid_sound base104 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage104_1 : Nat.Prime 6298664638680854483642658247 := by
  apply elementary_prime_step 2946920179029552149831263410 (a := 0) (b := 3707887070737545192128917371)
    (x := 694831313009069327747863689) (y := 3442251567564631017815479203) (dinv := 5304518292574705315757335071) leaf104 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage104_0 : Nat.Prime 326712320584187318968240290478581407 := by
  apply elementary_prime_step 149967317288831579759543287444208084 (a := 326712320584187318968240287087486623) (b := 326712320584187318968162304341468831)
    (x := 315312076777984999192512267729266469) (y := 10829263121035392769357109616357094) (dinv := 235797600580392202525737568209515073) stage104_1 <;> decide +kernel

def base105 : Rows := [
  (359157233126802165894331,3,[2,3,5,6571,1821930873671192441]),
  (1821930873671192441,6,[2,2,2,5,13,21383,163855082009]),
  (163855082009,3,[2,2,2,38011,538841]),
  (538841,3,[2,2,2,5,19,709]),
  (709,2,[2,2,3,59]),
  (38011,2,[2,3,5,7,181]),
  (21383,5,[2,10691]),
  (10691,2,[2,5,1069]),
  (1069,6,[2,2,3,89]),
  (6571,3,[2,3,3,5,73])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf105 : Nat.Prime 359157233126802165894331 :=
  valid_sound base105 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage105_1 : Nat.Prime 218615059947977928815534113474957 := by
  apply elementary_prime_step 9441705183392705275864029865183 (a := 0) (b := 1)
    (x := 148637386389086065492767344201426) (y := 124350125767747967033006214630514) (dinv := 89065394793620637665587972156464) leaf105 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage105_0 : Nat.Prime 2861886907783199742338113523322848541079 := by
  apply elementary_prime_step 350071277907246779048098621042357962469 (a := 0) (b := 1181169198786068159473492528238144649367)
    (x := 1223477864349247055938699342709958986597) (y := 1382961739192157875752759854397979339979) (dinv := 2700232181623580156038650336028613590571) stage105_1 <;> decide +kernel

def base106 : Rows := [
  (1413939968521367549233,7,[2,2,2,2,3,151,95261,489001,4187819]),
  (4187819,2,[2,157,13337]),
  (13337,3,[2,2,2,1667]),
  (1667,2,[2,7,7,17]),
  (489001,13,[2,2,2,3,5,5,5,163]),
  (95261,2,[2,2,5,11,433])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf106 : Nat.Prime 1413939968521367549233 :=
  valid_sound base106 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage106_2 : Nat.Prime 117659954025528774581084787761 := by
  apply elementary_prime_step 48141339984324586913992024625 (a := 4895051523660301682736860600) (b := 0)
    (x := 57842265286786166299049754782) (y := 30192905006113850579956668667) (dinv := 33653604661164214978192296618) leaf106 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage106_1 : Nat.Prime 5131385914961360773937906326878509 := by
  apply elementary_prime_step 1901661068298848445675918865772798 (a := 5131385914961360773937906275210634) (b := 5131385914961360773937730552767759)
    (x := 215250015623529909115698369004101) (y := 2121840017561995658228243132825) (dinv := 1843831079084884780526314782997911) stage106_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage106_0 : Nat.Prime 4948626474214096948642213863754187837657 := by
  apply elementary_prime_step 3307920789986184252417957945574502815687 (a := 1) (b := 0)
    (x := 2751108258067630488989611460988786142243) (y := 3547224960384339798632207893967640418232) (dinv := 3711469855660572711481660397815640878243) stage106_1 <;> decide +kernel

def base107 : Rows := [
  (132419133377636829793,7,[2,2,2,2,2,3,19,29,113,1109,19976431931]),
  (19976431931,2,[2,5,7,13,31,31,53,431]),
  (1109,2,[2,2,277])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf107 : Nat.Prime 132419133377636829793 :=
  valid_sound base107 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage107_2 : Nat.Prime 36661127594270622775810299721 := by
  apply elementary_prime_step 20526199255132675415694326690 (a := 0) (b := 29682716440797630201689180539)
    (x := 21815181391691892628243447956) (y := 1832459549191263611336238009) (dinv := 21570603174657862983784595247) leaf107 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage107_1 : Nat.Prime 5679302819691362640004845795556681933 := by
  apply elementary_prime_step 3876294259780517308889746586668776860 (a := 0) (b := 4841262289323322443573674546788969055)
    (x := 966912852002216488049425596188460398) (y := 885442458434809515471241945798140331) (dinv := 1304391152208437659156405903099215668) stage107_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage107_0 : Nat.Prime 5497565129461239035650709608982319328127 := by
  apply elementary_prime_step 4578392133046032123091336613834975727574 (a := 5497565129461239035650709608982267660252) (b := 5497565129461239035650709608806545217377)
    (x := 1446403003321449060808822032440783977479) (y := 1848266551422485408557638799050374815213) (dinv := 4055482966334631135337293802976068277292) stage107_1 <;> decide +kernel

def base108 : Rows := [
  (97454645422592607491443,3,[2,3,43,113,3342753839013260873]),
  (3342753839013260873,3,[2,2,2,46165103,9051084103]),
  (9051084103,3,[2,3,23189,65053]),
  (65053,5,[2,2,3,3,13,139]),
  (23189,2,[2,2,11,17,31]),
  (46165103,5,[2,2447,9433]),
  (9433,5,[2,2,2,3,3,131]),
  (2447,5,[2,1223]),
  (1223,5,[2,13,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf108 : Nat.Prime 97454645422592607491443 :=
  valid_sound base108 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage108_1 : Nat.Prime 1294720340475430253391403798543 := by
  apply elementary_prime_step 211918692098997324268823404382 (a := 0) (b := 382665323779285682557361454599)
    (x := 947768525273561909491474245222) (y := 187112928092695072036480146129) (dinv := 1120389946642768951715418113022) leaf108 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage108_0 : Nat.Prime 296557694065995104962797259705798672615771 := by
  apply elementary_prime_step 36669598154273202453233980635033772905106 (a := 0) (b := 145094208286570960051159190368402479354824)
    (x := 9209777696844097952145283443570928790304) (y := 187616712389610669201911055336121874597996) (dinv := 3569271338506748829689950678509166790855) stage108_1 <;> decide +kernel

def base109 : Rows := [
  (10722225885555479864355697,10,[2,2,2,2,3,7,13,31,53,1494048717831041429]),
  (1494048717831041429,2,[2,2,7,7,337,8171,2768238959]),
  (2768238959,13,[2,1384119479]),
  (1384119479,7,[2,7,98865677]),
  (98865677,2,[2,2,7,13,13,17,1229]),
  (1229,2,[2,2,307]),
  (8171,2,[2,5,19,43])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf109 : Nat.Prime 10722225885555479864355697 :=
  valid_sound base109 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage109_1 : Nat.Prime 28904434313484539205610665245023128457 := by
  apply elementary_prime_step 5300833388798563377620019196488307460 (a := 0) (b := 1)
    (x := 13510099143125884770323694526984695240) (y := 27065581295858319732281815611700578593) (dinv := 2141069208406262163378567795927639145) leaf109 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage109_0 : Nat.Prime 15700021586055397160311310308325895690972977 := by
  apply elementary_prime_step 4719901301145044136650883251225018968236691 (a := 8573152227524144700621509884949967280873482) (b := 0)
    (x := 7671394417460313714961588447860300813619354) (y := 11938763269888959066991226584836627125905764) (dinv := 15150347624091703575128308089370065092594449) stage109_1 <;> decide +kernel

def base110 : Rows := [
  (6920894712903538338831469,6,[2,2,3,7,61,47681,28327468557273947]),
  (28327468557273947,2,[2,233,751,1783,45397357]),
  (45397357,2,[2,2,3,3783113]),
  (3783113,3,[2,2,2,17,27817]),
  (27817,5,[2,2,2,3,19,61]),
  (1783,10,[2,3,3,3,3,11]),
  (751,3,[2,3,5,5,5]),
  (47681,3,[2,2,2,2,2,2,5,149])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf110 : Nat.Prime 6920894712903538338831469 :=
  valid_sound base110 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage110_2 : Nat.Prime 71148108597603997480388548468528861 := by
  apply elementary_prime_step 40633945518196099813214643734075331 (a := 0) (b := 28502619598543895057428568292262908)
    (x := 12282440132680113135666729418806236) (y := 43619823752459620947398776454635781) (dinv := 34887911193602162833817389901243591) leaf110 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage110_1 : Nat.Prime 711481085976039976456727267647837649 := by
  apply elementary_prime_step 352008523120921778958418200106504869 (a := 531886693439663697723475705008146759) (b := 0)
    (x := 194747208111987105946726431168294488) (y := 236139384832978012509417292712492833) (dinv := 488037907965689447571745690745249560) stage110_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage110_0 : Nat.Prime 78895888605502981375277514467299502661142681 := by
  apply elementary_prime_step 56028337916500826414207716964207641526011662 (a := 46934582271811442266158547575449847944576400) (b := 0)
    (x := 11639092322877025711931913279272910949470210) (y := 5011578449919561397608046078586851674023324) (dinv := 67162243037550120808737877573437040674998581) stage110_1 <;> decide +kernel

def base111 : Rows := [
  (273783164372227,2,[2,3,3,61,249347144237]),
  (249347144237,2,[2,2,47,1326314597]),
  (1326314597,2,[2,2,23,479,30097]),
  (30097,10,[2,2,2,2,3,3,11,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf111 : Nat.Prime 273783164372227 :=
  valid_sound base111 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage111_2 : Nat.Prime 5677496886599526393886503871 := by
  apply elementary_prime_step 2839975322476717325240917540 (a := 0) (b := 2333630300202818429295636993)
    (x := 960049523277103148339978099) (y := 538554076037298987417298666) (dinv := 4226533702512286613113311443) leaf111 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage111_1 : Nat.Prime 316310384043119449220123056026781 := by
  apply elementary_prime_step 173711033389645203241045205650471 (a := 0) (b := 80645732564474070095236392691813)
    (x := 27151786603543207814898640158476) (y := 18664766141774890365852947948545) (dinv := 265827183796095095492720969254936) stage111_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage111_0 : Nat.Prime 117277141037621524016699418297213730021625341 := by
  apply elementary_prime_step 100539932756674880452026134761336606430323068 (a := 0) (b := 96558210219006715914841692313773239979269601)
    (x := 31398734074636153858526026840502095317085830) (y := 26546195950976928957067951333938470387479763) (dinv := 4343597816208204593211089566563471482282420) stage111_1 <;> decide +kernel

def base112 : Rows := [
  (35729136809471763701264329,7,[2,2,2,3,1488714033727990154219347]),
  (1488714033727990154219347,3,[2,3,3,3,1487,18539864426610751877]),
  (18539864426610751877,2,[2,2,8543,9697,55949828639]),
  (55949828639,11,[2,11,11,167,563,2459]),
  (2459,2,[2,1229]),
  (1229,2,[2,2,307]),
  (563,2,[2,281]),
  (9697,10,[2,2,2,2,2,3,101]),
  (8543,5,[2,4271]),
  (4271,7,[2,5,7,61]),
  (1487,5,[2,743]),
  (743,5,[2,7,53])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf112 : Nat.Prime 35729136809471763701264329 :=
  valid_sound base112 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage112_0 : Nat.Prime 538362662677203010991550544007317482510669199 := by
  apply elementary_prime_step 96578651658253716126820585384688224340306715 (a := 0) (b := 538362662677203010991550544007317482510669198)
    (x := 445354623932583000005383426057332962893375223) (y := 525904314898143538090825584078090600983356604) (dinv := 279151010277068227921544726522312768709235881) leaf112 <;> decide +kernel

def base113 : Rows := [
  (379075921661030284063,5,[2,3,3,21059773425612793559]),
  (21059773425612793559,7,[2,1487,4253,334787,4973347]),
  (4973347,3,[2,3,3,3,7,59,223]),
  (334787,2,[2,167393]),
  (167393,3,[2,2,2,2,2,5231]),
  (5231,7,[2,5,523]),
  (523,2,[2,3,3,29]),
  (4253,2,[2,2,1063]),
  (1063,3,[2,3,3,59]),
  (1487,5,[2,743]),
  (743,5,[2,7,53])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf113 : Nat.Prime 379075921661030284063 :=
  valid_sound base113 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage113_2 : Nat.Prime 28233735752579984216279561761 := by
  apply elementary_prime_step 8372206090932891891209110433 (a := 0) (b := 22107905299774481583787793361)
    (x := 26605524819326572290918569178) (y := 17365805534902242763147179442) (dinv := 5940554780806620540071058159) leaf113 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage113_1 : Nat.Prime 1559550532150908421301976390796176293 := by
  apply elementary_prime_step 3208393881017497136364253406041799 (a := 354786753985162728769469835940909499) (b := 0)
    (x := 533529827380294689359191200273602854) (y := 820737794270631251130944363664669324) (dinv := 478584321534017787517861556684271448) stage113_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage113_0 : Nat.Prime 1638026247818646257156883948600783993669082361 := by
  apply elementary_prime_step 1068201555771039231439797959121248692004818205 (a := 133021804239751794872141192952869822805817000) (b := 0)
    (x := 145482529928777691336851170110670791303871678) (y := 1148915394123482369848491324760061564696611859) (dinv := 33255451059937948718035298238217455701454250) stage113_1 <;> decide +kernel

def base114 : Rows := [
  (32737228585584747419954971,3,[2,3,3,5,433,840062319363221642801]),
  (840062319363221642801,6,[2,2,2,2,5,5,7,72937,1699969,2419717]),
  (2419717,2,[2,2,3,13,15511]),
  (15511,3,[2,3,5,11,47]),
  (1699969,7,[2,2,2,2,2,2,2,3,19,233]),
  (72937,5,[2,2,2,3,3,1013]),
  (1013,3,[2,2,11,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf114 : Nat.Prime 32737228585584747419954971 :=
  valid_sound base114 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage114_1 : Nat.Prime 6520802240779544423146530201254691847849 := by
  apply elementary_prime_step 3534301039055451848903586331315426381379 (a := 0) (b := 4574702757695236025591691269259873156050)
    (x := 2460460610783724054349697126950489871344) (y := 5029527216463723288298853290002785951897) (dinv := 1210206031892594703875448276660186339063) leaf114 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage114_0 : Nat.Prime 65382597325385594194761858806000088115488872791 := by
  apply elementary_prime_step 2239264218037348819199042081657901683989164391 (a := 0) (b := 65382597325385594194761858806000088115488872790)
    (x := 46085856639683813107371422728174680230281876588) (y := 52698200240841029288435254124383509603145092161) (dinv := 48431553574359699403527302819259324529991757623) stage114_1 <;> decide +kernel

def base115 : Rows := [
  (18494712732771048180297389,2,[2,2,4623678183192762045074347]),
  (4623678183192762045074347,2,[2,3,3,13,557,35474521499430419717]),
  (35474521499430419717,2,[2,2,239,317,117057539628283]),
  (117057539628283,7,[2,3,11,281,6311740517]),
  (6311740517,2,[2,2,61,1777,14557]),
  (14557,2,[2,2,3,1213]),
  (1213,2,[2,2,3,101]),
  (1777,5,[2,2,2,2,3,37]),
  (557,2,[2,2,139])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf115 : Nat.Prime 18494712732771048180297389 :=
  valid_sound base115 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage115_2 : Nat.Prime 2780495112244802704947311068877 := by
  apply elementary_prime_step 2218070090118386612697050560562 (a := 1) (b := 0)
    (x := 926813118654799391136518266009) (y := 1081942354221257574693683269329) (dinv := 2085371334183602028710483301658) leaf115 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage115_1 : Nat.Prime 3359667294549874441841656926515052570298192613 := by
  apply elementary_prime_step 56470798633674575596785943647966133441651496 (a := 3359667294549874441841656926515052570298192612) (b := 0)
    (x := 2415681744458548973299736871647503188780585393) (y := 1449363502861889161989577476330680952244549614) (dinv := 839916823637468610460414231628763142574548153) stage115_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage115_0 : Nat.Prime 167983364727493722092082036634615876332828972101 := by
  apply elementary_prime_step 104579327692806917068613479589009243592043875712 (a := 33222483801163756908140940601873099693896944624) (b := 0)
    (x := 50360645571484307489070776277305049967506166214) (y := 67610448415151493472685647516125685711810795328) (dinv := 8305620950290939227035235150468274923474236156) stage115_1 <;> decide +kernel

def base116 : Rows := [
  (732478460583396907707361,17,[2,2,2,2,2,3,5,11,83,97,59021,291947355397]),
  (291947355397,2,[2,2,3,3,19,19,89,252409]),
  (252409,7,[2,2,2,3,13,809]),
  (809,3,[2,2,2,101]),
  (59021,2,[2,2,5,13,227])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf116 : Nat.Prime 732478460583396907707361 :=
  valid_sound base116 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage116_1 : Nat.Prime 8126684837809989758725682349472805283937 := by
  apply elementary_prime_step 2703064541675611100303070890855513740898 (a := 0) (b := 7819254034428147860720072750095831572390)
    (x := 2110608147642604870603378461625590535259) (y := 3704114110745603529219613511059241194216) (dinv := 310530172433047800882008177486919204455) leaf116 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage116_0 : Nat.Prime 692103100465307798409452330618064540723626688053 := by
  apply elementary_prime_step 240446775297196537092686931988073415970585453017 (a := 1) (b := 0)
    (x := 673036384813391713030857538962023614321580313705) (y := 689394362553006731333377074544652840869117751878) (dinv := 519077325348980848807089247963548405542720016040) stage116_1 <;> decide +kernel

def base117 : Rows := [
  (921484527246119320716637,6,[2,2,3,3,3,113,38501,1961163666170209]),
  (1961163666170209,11,[2,2,2,2,2,3,3,6809596063091]),
  (6809596063091,2,[2,5,680959606309]),
  (680959606309,7,[2,2,3,37,79,19413833]),
  (19413833,3,[2,2,2,59,41131]),
  (41131,10,[2,3,3,5,457]),
  (38501,2,[2,2,5,5,5,7,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf117 : Nat.Prime 921484527246119320716637 :=
  valid_sound base117 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage117_1 : Nat.Prime 400406461264014508305164722704122977737091 := by
  apply elementary_prime_step 109250667364925371329526833125687857791373 (a := 0) (b := 27342577371059494318318892638170554702176)
    (x := 10960881766129516299194771021302864754808) (y := 392463617911152735734578830278243235905864) (dinv := 383220064355825078333478458926233371764080) leaf117 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage117_0 : Nat.Prime 7970932666248247010325264452352519508898124959389 := by
  apply elementary_prime_step 369990292303069834749276476040179222604831151878 (a := 0) (b := 4618350337657295619116081754783150919234252675762)
    (x := 2346241252617868405140685535045458842425981216347) (y := 930270922538650020319452860878737328932891775406) (dinv := 7288620937942193473896708804197886972714203308952) stage117_1 <;> decide +kernel

def base118 : Rows := [
  (1156683953645197,5,[2,2,3,47,2050858073839]),
  (2050858073839,11,[2,3,7,48829954139]),
  (48829954139,2,[2,7,29,120270823]),
  (120270823,3,[2,3,7,2863591]),
  (2863591,3,[2,3,5,53,1801]),
  (1801,11,[2,2,2,3,3,5,5])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf118 : Nat.Prime 1156683953645197 :=
  valid_sound base118 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage118_3 : Nat.Prime 7718286836480725797111188269 := by
  apply elementary_prime_step 5248613061742614444008424810 (a := 0) (b := 5476113232439051609392201879)
    (x := 3025143272084213616828716237) (y := 4078849402163803606088437158) (dinv := 6288974459354665464312820071) leaf118 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage118_2 : Nat.Prime 224810540686174104865454967522067 := by
  apply elementary_prime_step 166726550816499376917310082618182 (a := 0) (b := 182248962703927473286105695029864)
    (x := 116085713472115141285766434592983) (y := 4267087789827542162876664541421) (dinv := 175109997864203604891389773675242) stage118_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage118_1 : Nat.Prime 657722803432563110471087840418697178923 := by
  apply elementary_prime_step 614731788471370314869476273776984646839 (a := 0) (b := 657722803432563110471087840418697178922)
    (x := 645548805303459504357266688852795458769) (y := 182786632090024088245231181230950083054) (dinv := 121800519154178353790942192670129107208) stage118_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage118_0 : Nat.Prime 73553706686333095518730694000692449365670934668377 := by
  apply elementary_prime_step 13901787650582089407268659919528545653366676120687 (a := 11288991915364571507926850123194329210201373669264) (b := 34028899449830898686886441037698790514545267604700)
    (x := 61481901327126442515467731524217830294472251333274) (y := 30502827061676957134759217700305439659361692778214) (dinv := 39021077344943136544510132149573763029468556258511) stage118_1 <;> decide +kernel

def base119 : Rows := [
  (148618126283518095933709,2,[2,2,3,3,3,7,38839,5061531530841337]),
  (5061531530841337,7,[2,2,2,3,3,31277,2247627619]),
  (2247627619,2,[2,3,3,124868201]),
  (124868201,3,[2,2,2,5,5,29,21529]),
  (21529,11,[2,2,2,3,3,13,23]),
  (31277,2,[2,2,7,1117]),
  (1117,2,[2,2,3,3,31]),
  (38839,6,[2,3,6473]),
  (6473,3,[2,2,2,809]),
  (809,3,[2,2,2,101])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf119 : Nat.Prime 148618126283518095933709 :=
  valid_sound base119 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage119_2 : Nat.Prime 585495323453881382892036289410185881 := by
  apply elementary_prime_step 515794449860899919967542437643792776 (a := 0) (b := 1)
    (x := 570980732797052131521898177031819748) (y := 508402446389676611317527715571258230) (dinv := 498755275534787844685808690979047232) leaf119 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage119_1 : Nat.Prime 747218148537509170634342387483664926036267844643 := by
  apply elementary_prime_step 700870471336197493727150676249915212170880742762 (a := 0) (b := 725305163724181978938670533475124898441708605559)
    (x := 372596787711896539798249789594525320828071952777) (y := 421302079296326189152331217043975488234130434835) (dinv := 109427626546863432386267459997325365816626052556) stage119_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage119_0 : Nat.Prime 6088333474283624722328621746162649181063845927002987 := by
  apply elementary_prime_step 3026262921890528015604921331442069517507299508322465 (a := 0) (b := 1)
    (x := 5705263794524083150410306976070937869873184203727710) (y := 166137072165481852338916343344422688703093174219508) (dinv := 2480432156189624886874623674362560777470455748038254) stage119_1 <;> decide +kernel

def base120 : Rows := [
  (3957300832863992070337,5,[2,2,2,2,2,2,3,11,197,9511279112982599]),
  (9511279112982599,14,[2,7,679377079498757]),
  (679377079498757,2,[2,2,179,12689,74777419]),
  (74777419,2,[2,3,3,3,3,3,251,613]),
  (613,2,[2,2,3,3,17]),
  (12689,3,[2,2,2,2,13,61])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf120 : Nat.Prime 3957300832863992070337 :=
  valid_sound base120 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage120_3 : Nat.Prime 37286907295901276538253678769 := by
  apply elementary_prime_step 16254389551389961791115003569 (a := 1388442275452952195334029871) (b := 0)
    (x := 31608755462916422953216737403) (y := 8203370842232703366424463743) (dinv := 27618069903062719354856751609) leaf120 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage120_2 : Nat.Prime 69910431405193651091931072848317873667 := by
  apply elementary_prime_step 20218953617062119650463750760760833925 (a := 69910431405193651091931072848167345667) (b := 629407744000)
    (x := 66251920749943385388889446390834589330) (y := 3347565152846468093951951736028737409) (dinv := 1230196642886731168866361144419080906) stage120_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage120_1 : Nat.Prime 176481893039270852816496661301648561812907651 := by
  apply elementary_prime_step 125318667485150681429756486988528847727443606 (a := 176481893039270852816496661301648561761239776) (b := 175774110750)
    (x := 159721160922721014765677920815678033252844870) (y := 136981046798212640343519148032681304628105445) (dinv := 110920504753447337872310529637402052115610591) stage120_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage120_0 : Nat.Prime 3726463840328519708955785856251034118841937896031402681521 := by
  apply elementary_prime_step 1432180586746815980005246979453203497075222812344706737507 (a := 3726463840328519708955785856251034053840225913974307513521) (b := 3726463840328519708955779477505039068426297367127145145521)
    (x := 1325264559583574614706861690506918507279881600532152853647) (y := 3194710312647410025138979522550973739482148209767244546993) (dinv := 141865231125652259646775867381548594171606120712107387895) stage120_1 <;> decide +kernel

def base121 : Rows := [
  (139813365125427393502237,2,[2,2,3,109834447,106078867592899]),
  (106078867592899,2,[2,3,29,3083,197745269]),
  (197745269,2,[2,2,7,157,44983]),
  (44983,3,[2,3,3,3,7,7,17]),
  (3083,2,[2,23,67]),
  (109834447,3,[2,3,18305741]),
  (18305741,2,[2,2,5,19,67,719]),
  (719,11,[2,359])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf121 : Nat.Prime 139813365125427393502237 :=
  valid_sound base121 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage121_5 : Nat.Prime 6396536534265373662082413086137 := by
  apply elementary_prime_step 434544248253422115569130639573 (a := 0) (b := 3678730594773724375169906153823)
    (x := 414963488066036530808973626044) (y := 2012147407833968580998591644685) (dinv := 1639341326396936746232815144165) leaf121 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage121_4 : Nat.Prime 26408346280149563158363949179206010816219 := by
  apply elementary_prime_step 10342336400876054831228206263425982071349 (a := 0) (b := 19610522750626175161323940330337643085218)
    (x := 22262011637874571919629623203556578441799) (y := 12568388306720921703328097071335954313060) (dinv := 16486927561751187630675601388360161887631) stage121_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage121_3 : Nat.Prime 1436693262678976684504546301574089046479262127 := by
  apply elementary_prime_step 627454337478430333733765569702883229212125771 (a := 0) (b := 1273157349738933345755593883045563626753711721)
    (x := 571339043371013531930064286563722915555707952) (y := 1292294192675989027971082481283835480053637812) (dinv := 1346377023481529779818057590522075511205987759) stage121_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage121_2 : Nat.Prime 187263112511115895724088594168202445125840844480811877 := by
  apply elementary_prime_step 84192895561560666292816481268270082081812427252727264 (a := 187263112511115895724088594168202442777562888921387877) (b := 187263112511115895724088592783129043049754338648363877)
    (x := 80934385931652613206680568137237360109392679598812721) (y := 40600523191687474851412344559246000359324826725015205) (dinv := 98609994796383108948686784824852845762222827370597710) stage121_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage121_1 : Nat.Prime 4974519117572411322260278364720839630468364204147489369830313 := by
  apply elementary_prime_step 1906772538565971310884219920908778982404600896949838513392314 (a := 811536800418379982425576894532864390907805963774457009455266) (b := 0)
    (x := 4344470320181841865396838848922006337278528614950356608612430) (y := 2292449680956514904120328189759442037859668721915679891262879) (dinv := 2284375358681610665523744958727203717507230611130130432551340) stage121_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage121_0 : Nat.Prime 7342390217536879111656170866328130575089802700065339680592709569 := by
  apply elementary_prime_step 3614400707215736437084838295306484894424937380729559685423207956 (a := 4286533220982405514594808207990528720492943490975509648719143527) (b := 1262911629528933172044836539840828849343055495785418440350148818)
    (x := 6226180841654926801432994370083926934343227230780450310513881676) (y := 1294847743097509808581365967684515384620742300309911065469142747) (dinv := 2508302349536891583289989821871428012029174184685153251169772393) stage121_1 <;> decide +kernel

def base122 : Rows := [
  (208104303059773078099,2,[2,3,7,3964091,1249937087359]),
  (1249937087359,3,[2,3,47,59,1471,51071]),
  (51071,11,[2,5,5107]),
  (5107,2,[2,3,23,37]),
  (1471,6,[2,3,5,7,7]),
  (3964091,2,[2,5,13,30493]),
  (30493,6,[2,2,3,3,7,11,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf122 : Nat.Prime 208104303059773078099 :=
  valid_sound base122 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage122_5 : Nat.Prime 22727040920817464394496299686329 := by
  apply elementary_prime_step 10689317280060611597835766827648 (a := 0) (b := 5277206445622560708331788577930)
    (x := 3905007237701014375275944237829) (y := 10883724347970266144846684814217) (dinv := 1689550312063102749297519206081) leaf122 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage122_4 : Nat.Prime 555392134753126222915345978089273549132526369 := by
  apply elementary_prime_step 201448841790654457898384455255354558377189720 (a := 0) (b := 512301966300394270761861935153353153959746482)
    (x := 439283810364565060700721635080025621015902148) (y := 359439124961863757975490752331595635168589004) (dinv := 252048780276810243565452119336559171751044602) stage122_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage122_3 : Nat.Prime 2108268543522867142186652361921738137253164732911 := by
  apply elementary_prime_step 263832548797581579483641334049974264275508184666 (a := 0) (b := 2108268543522867142186652361921738137253164732910)
    (x := 943594636783166146790799794406205999814600974493) (y := 133961988016025581687036096337957831030763719835) (dinv := 2030184523392390581364924496665377465503047520581) stage122_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage122_2 : Nat.Prime 191596559749399536222763078606176912402276591335437648219507 := by
  apply elementary_prime_step 2313059524883930099740043345297896025679973047059946241233 (a := 0) (b := 1)
    (x := 32256736487543118167993891794745499936088635070848230065816) (y := 31431180649037562810006573829021989149817258607843968526258) (dinv := 78057857675681292535199772765479482830557129803326449274614) stage122_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage122_1 : Nat.Prime 921387855834862369695267645017069271569712161856621182970275437 := by
  apply elementary_prime_step 124267072247425184368250992360295696696736570988060482570540046 (a := 0) (b := 348159099373070758328275494851828358485592617008523161842825955)
    (x := 436383842772290179111986992962116824500499013229669370761971229) (y := 612329475745310200501494605708775180481723395950264258576400461) (dinv := 457480404097538640696032689161780185636777500880424490989863848) stage122_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage122_0 : Nat.Prime 2448475287764717789210208369201273624761310399664675042726759150936202611 := by
  apply elementary_prime_step 221685643368828433190831600229624356111836961963440874990713919537995858 (a := 0) (b := 2374028263115780045815237551329342495902025650990010714548062837698725702)
    (x := 2123589643406175583027400200848882491382171390770811310066675933561540003) (y := 1406483565790701035380916810742750635114929886993484417286193388315199162) (dinv := 348102803854366435692316493025742045676054577455453384109962826605380028) stage122_1 <;> decide +kernel

def base123 : Rows := [
  (2004311410138283990413,20,[2,2,3,19,89,102901763,959881297]),
  (959881297,15,[2,2,2,2,3,11,797,2281]),
  (2281,7,[2,2,2,3,5,19]),
  (797,2,[2,2,199]),
  (102901763,2,[2,563,91387]),
  (91387,2,[2,3,3,5077]),
  (5077,2,[2,2,3,3,3,47]),
  (563,2,[2,281])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf123 : Nat.Prime 2004311410138283990413 :=
  valid_sound base123 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_8 : Nat.Prime 4252474768399143562781616702181 := by
  apply elementary_prime_step 1162789798228767052838579890324 (a := 0) (b := 3568276461316156068219280545222)
    (x := 460626559262226824766153282088) (y := 1857027302451971243885143605865) (dinv := 1447024124810107152872141586853) leaf123 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_7 : Nat.Prime 900215550739748191156359783890266181285213 := by
  apply elementary_prime_step 801704651662664960241090843392378046951420 (a := 138821060559170676913069845828042071341198) (b := 0)
    (x := 256888091714076821163582296848041772849113) (y := 789809793220971600346319525434430432136423) (dinv := 484813040509666764806447353402143608477906) stage123_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_6 : Nat.Prime 7788881113760500485617967326728446234359397171037589 := by
  apply elementary_prime_step 2191673507940704863522599012203307979251294309733387 (a := 6285750465399029257376349256530734657399972024196612) (b := 0)
    (x := 4911852372166414720734365971315328822689775901214631) (y := 915689279369349781270851427924503477852846024799823) (dinv := 1571437616349757314344087314132683664349993006049153) stage123_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_5 : Nat.Prime 1651242796117226102951009070829212679994576134224382193 := by
  apply elementary_prime_step 581926251470495173422142083946415050889837772224226234 (a := 673278886140640008984617648554843928122372421433144232) (b := 0)
    (x := 171407342766280300366580005484095224450188794799644838) (y := 576481368308071797723806110967489195412599867002094173) (dinv := 1482923074582066100704854658690501697963983028866096135) stage123_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_4 : Nat.Prime 142006880466081444853786780067486439987434975538578519197 := by
  apply elementary_prime_step 65040392300073996333461174755091958422854732645173668278 (a := 4523696660582275567438060314364330994144133408579165195) (b := 92883693575578039902021631502021290871752476829250926893)
    (x := 111102663370306985079950824117191196615629724465293975016) (y := 104934806750562760177691750107684823743110939269489166230) (dinv := 69600527959043821973476409912893987691075211911161406275) stage123_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_3 : Nat.Prime 288582457588275000361938257902577583740311306498629764410651278563234107 := by
  apply elementary_prime_step 147114441113380886714387292006739232481085286835858703463831486122063013 (a := 0) (b := 243091122044200708901348404997728608964815766861922778870275408770934428)
    (x := 105237535477879535901046881880598943018344286538323622636139979808642665) (y := 165756258872958942016395335311534963205380493670657858404794462969902307) (dinv := 5762446673924936586278395925720578093708188986339883959728502609770391) stage123_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_2 : Nat.Prime 14140540421825475017734974637226301604305480563592883682291067306047714311 := by
  apply elementary_prime_step 11329845456778986224616727747917324642757740962996958988242143325862568619 (a := 0) (b := 3249909309566801860953274828906236308153175812287863144453402609127381056)
    (x := 714345193278996214724109161282416690097762661326990874805600469119163126) (y := 5500791568241913986215125882760262687591510697443098236012174364400661619) (dinv := 5603936644899061028705079237897621098898285205671029038146534096307424242) stage123_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_1 : Nat.Prime 819684706631957310353043274796097025097899266249879754606152969052622189686387 := by
  apply elementary_prime_step 372702057876693231825140773216886775639471951152559274079389213066757293876242 (a := 0) (b := 304612656343719631459472707389054979547257715611708359868047107497568236988810)
    (x := 642617736278116372906176236597890487171950034206491950812511190006530860129638) (y := 695038182358754355569803610010740970780822609983899566287654735382477547147225) (dinv := 147489898648717435694283662075570818090668430107900369299163116890616218504749) stage123_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage123_0 : Nat.Prime 710666640649906988076088519248216120759857077207166423280786759111721317898099079 := by
  apply elementary_prime_step 613987444131119152456186715141742033965532097200267128707739755813351138102427585 (a := 196982019851145780197503963817826018707747062247333986936165780812070738277725226) (b := 105727204746228992839572055484668579204780886558026634727223095801526719338560128)
    (x := 672357812986583614011687676378640773562898577181918857401757284239984869721108254) (y := 282280629755555851834104111525677640453474789457040590873814926943470275594983482) (dinv := 233369271911380622013503345697391031738131333941943180203465460282420201715545897) stage123_1 <;> decide +kernel

def base124 : Rows := [
  (701966711456827,2,[2,3,43,43,251,252089429]),
  (252089429,2,[2,2,3271,19267]),
  (19267,3,[2,3,13,13,19]),
  (3271,3,[2,3,5,109])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf124 : Nat.Prime 701966711456827 :=
  valid_sound base124 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_10 : Nat.Prime 484279931324415434484337291 := by
  apply elementary_prime_step 196556820240939438000133944 (a := 0) (b := 286395120208922507506981503)
    (x := 376219744164057125540947401) (y := 48304068596589169605516583) (dinv := 252493771872321057357178360) leaf124 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_9 : Nat.Prime 48821228436676955073269119687747 := by
  apply elementary_prime_step 29122082179953260760367257517721 (a := 0) (b := 1)
    (x := 1370232461820921225977681764885) (y := 32631757312041255569102190023616) (dinv := 14465549166422801503190850277851) stage124_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_8 : Nat.Prime 2726587054831853327533221074200456115839 := by
  apply elementary_prime_step 1645408907995749756748113507446173716538 (a := 0) (b := 2112444340137337709705223802068645949486)
    (x := 38810498166232759222682552906978411800) (y := 1007805870795631452158311385774188671686) (dinv := 263055080305991667019786078529573947420) stage124_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_7 : Nat.Prime 146679477201734381607992442337410222403547971 := by
  apply elementary_prime_step 113416669029928071654712923776003405273408343 (a := 0) (b := 1)
    (x := 108771125303951578997463159892089587964664810) (y := 118183279102780414556785183217838224077885244) (dinv := 27162866148469329927406007840261152296953328) stage124_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_6 : Nat.Prime 37838610934738583349447449602761779406197319244251823 := by
  apply elementary_prime_step 11144513071185941126771082243376924318810094202309005 (a := 0) (b := 1630461085126641977696146217388702170001032647298850)
    (x := 1432935851047726754440816638306772343049547775362475) (y := 35534685463633748361901668067002649140395306730384852) (dinv := 6620382248550531601747423706367749664424402033923715) stage124_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_5 : Nat.Prime 38074610351138547893797953346172034286828116458137491070129 := by
  apply elementary_prime_step 4723050433825961322503768084747781374524843185348241128927 (a := 31158004901385388050494657977261662095603799559166892856576) (b := 449786784484936580979050194899401181154264908242469384380)
    (x := 29232949880080600304583922129621667595146398351604250684354) (y := 2344467148704858616327062270043705257679338835112698867707) (dinv := 11375821244408520025640071095546596761429065168133864155060) stage124_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_4 : Nat.Prime 5461155586494855340051121842301574970623753446159757891097881001 := by
  apply elementary_prime_step 2876041408372233672250993723611878841412164200843482977498368822 (a := 1870015151499836025727809857271175513765790002251526960624436162) (b := 4786927742497083877509596005414086722926514529361950779840080189)
    (x := 1293519969903268523087639080114339643111268807207317704403164038) (y := 64576636440227841864670786572962410774455954824304939638000738) (dinv := 4006606051155108814289611328958510568508758638319963420843358961) stage124_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_3 : Nat.Prime 62954748933726684728588878999642503982197118253078535162060844128277643 := by
  apply elementary_prime_step 60883557439879576912560480257749777073584323787260024703877561859930120 (a := 62954748933726684728588878999642503982197118253078535162060843977749643) (b := 62954748933726684728588878999642503982197118253078535162060214720533643)
    (x := 23619116580763601691490671911711902102335995786905718743554466664411934) (y := 41332758776016093443689958963563485015398421833235462387942288762678056) (dinv := 52328242261146503367408843295728313866511966196044825160520309251384380) stage124_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_2 : Nat.Prime 15864596731299124551604397507909911011458379467700517152098836479207619201 := by
  apply elementary_prime_step 9042319601555127088653823831443242493441767000595561028837276383924985791 (a := 15864596731299124551604397507909911011458379467700517152098836479155951326) (b := 15864596731299124551604397507909911011458379467700517152098836303433508451)
    (x := 1859775177416052918915750875659223270228654373409141314208986220671789436) (y := 9431108799487738470540522583913400420691044810495633499878321468379725940) (dinv := 2461571962546202001659800348356019551584356710658001908175420721508044218) stage124_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_1 : Nat.Prime 433547699472942475746244975096162048121848017911360541300581211962732559170329 := by
  apply elementary_prime_step 79827684968768913937996634726412889473312447532682075439100036613210937058584 (a := 0) (b := 372392713672358179425108721614909107437180901299665809110041683307314130500709)
    (x := 370254157895207400029014338690470296458577893200243681317077659265327938858171) (y := 318835374249546760368975811687072332945196217342117074998629837463911973117777) (dinv := 355419028166264109836528384400610811649133410345701750096667434554869598079437) stage124_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage124_0 : Nat.Prime 8019765344850489916354039549328805566158123718958954926940830834453320958625844667 := by
  apply elementary_prime_step 7574999166228616034984524183651391676560581125430834334986333808683781117525730134 (a := 8019765344850489916354039549328805566158123718958954926940830834453320958475316667) (b := 8019765344850489916354039549328805566158123718958954926940830834453320329218100667)
    (x := 6619625743162276027154271983925830744781719568060277067010371332869524572613055185) (y := 7078334055600676310514569298257780250211462532758683645184903720731111935982353248) (dinv := 7547266480504148612614035854744172438880921403274100722668237061617178622246158028) stage124_1 <;> decide +kernel

def base125 : Rows := [
  (491921092438971714915733,2,[2,2,3,3,7,1952067827138776646491]),
  (1952067827138776646491,10,[2,3,3,5,11175019,1940904308419]),
  (1940904308419,2,[2,3,199,1625547997]),
  (1625547997,2,[2,2,3,3,45154111]),
  (45154111,3,[2,3,5,1505137]),
  (1505137,5,[2,2,2,2,3,31357]),
  (31357,2,[2,2,3,3,13,67]),
  (11175019,2,[2,3,17,89,1231]),
  (1231,3,[2,3,5,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf125 : Nat.Prime 491921092438971714915733 :=
  valid_sound base125 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_6 : Nat.Prime 1113055093085016351011446209020312470747 := by
  apply elementary_prime_step 685257615966579942016447545630366679631 (a := 0) (b := 869314869834116355764396190531686704783)
    (x := 732046966881818365506088078608694874829) (y := 666731766174368992205087751070812236344) (dinv := 145087217306576387402365502933573783680) leaf125 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_5 : Nat.Prime 123166224380415569337529502652560568026958937 := by
  apply elementary_prime_step 121865416570474038517933691731344004211888542 (a := 0) (b := 111395409835590192612840395695323711808801781)
    (x := 20200855980005022486786036419086295709407418) (y := 51855602302054786530376922141019543538506392) (dinv := 31884505539139483194491591509929776694429669) stage125_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_4 : Nat.Prime 8259157508277526833066710380307475573876008023117 := by
  apply elementary_prime_step 4975383719325278041484086342917926519488650381156 (a := 0) (b := 573087553454371768843727170078837590945570650451)
    (x := 4735588720737321954295654569019211526408329624524) (y := 2635321970317077424636501338821679596712029311448) (dinv := 7629262408873859030650528352155262396825110256407) stage125_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_3 : Nat.Prime 360214928602646088407478838812660701347863412370748795601 := by
  apply elementary_prime_step 17642475601935779647439786491740529808939311269130603097 (a := 0) (b := 197610928335153453277788434703097579407277674970489392550)
    (x := 124973024957663977103845354162556241453445229719993642479) (y := 253303659051249226534773509290184241748717861699496887213) (dinv := 70319388580028514443042159464217092605962515917861752017) stage125_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_2 : Nat.Prime 62473231717692654209098931429831069906287589906500155346396842799 := by
  apply elementary_prime_step 49526892349007031217271126087299793862531675204531699660183831127 (a := 0) (b := 59551838562324792531231164349937195121776311736111190632378386676)
    (x := 25814958278764755460463161884418494870164912945106948563781564433) (y := 25240037250416292149753926390310076294829767804665389441359051272) (dinv := 15047716170697896829772219001670146492902410671963952539803913495) stage125_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_1 : Nat.Prime 63090779613222046095955874367014949741863218180396580339215104513453893 := by
  apply elementary_prime_step 59732649249975121239439503668182270472208180850545314989323484551609012 (a := 2352859840512) (b := 339690644021493900644870906581779682699756795975648313107228507156112)
    (x := 44837766400237783261738273092472565905798734355670746136534404296055074) (y := 8481292429467178915846415036127246504266330577392490300265171413901648) (dinv := 52436678870182138629987370291477483073379518357334562171815343169723047) stage125_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage125_0 : Nat.Prime 452539743313602856307070980949613726682861051732838202983307591911206009014990958339 := by
  apply elementary_prime_step 227409904381320424793780968835053316775787594580444805108511129886250535573237693855 (a := 452539743313602856307070980949613726682861051732838202983307591911206006662131117827) (b := 452539743313602856307070980949613726682861051732838202983307591909815525317884538627)
    (x := 450797042045823142051059129955945145856835373341487146995924263190874507164998633131) (y := 40478808864149118479441448635626107573971954567459310621190901880281425237855418702) (dinv := 121499301972982263233785955368704353337607538282034707481044042368580034382197877245) stage125_1 <;> decide +kernel

def base126 : Rows := [
  (402932568723030282373141,2,[2,2,3,5,11,463,647,12853,41387,3831199]),
  (3831199,3,[2,3,7,19,4801]),
  (4801,7,[2,2,2,2,2,2,3,5,5]),
  (41387,2,[2,20693]),
  (20693,2,[2,2,7,739]),
  (739,3,[2,3,3,41]),
  (12853,5,[2,2,3,3,3,7,17]),
  (647,5,[2,17,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf126 : Nat.Prime 402932568723030282373141 :=
  valid_sound base126 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_7 : Nat.Prime 169037680128607354109026283052067 := by
  apply elementary_prime_step 148274588209810958934852343497494 (a := 0) (b := 122759876183366513678627579244557)
    (x := 79346443353880609841710608728356) (y := 75353194103150477357535877447318) (dinv := 138796802076037595969644028145902) leaf126 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_6 : Nat.Prime 270287299100832472894953970824295922829289 := by
  apply elementary_prime_step 147881674081534043833208433536440418039961 (a := 0) (b := 1)
    (x := 22087886635977635517541289226935851153483) (y := 199060864424782175815595182293909295822978) (dinv := 260276658393394233158103823756729407168945) stage126_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_5 : Nat.Prime 267903094835464029651547453204173742588092450001 := by
  apply elementary_prime_step 134497062422891279154023079975463189029815188352 (a := 0) (b := 165458065333149900986922769388528649103073286275)
    (x := 262712132523315985440940106452185039326613157082) (y := 15050211366698324667157648335417894899161348947) (dinv := 250990981986909607962741241017274560353380478702) stage126_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_4 : Nat.Prime 183384148826233156596916124176174498409611942268321989489 := by
  apply elementary_prime_step 46323117665057207683197729428852851432993708886128191860 (a := 0) (b := 144335402590069769135647135723153913010910304280677808248)
    (x := 99291423334951888974567805341021070454592197110621750590) (y := 54896318649466701057898123696342262956914546656568002279) (dinv := 60330506126973397955577559576837536272072347688805506381) stage126_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_3 : Nat.Prime 951901050642175314951887611865043275573924428564812349611160074673 := by
  apply elementary_prime_step 700924713948232429328568046526800014531545653793657200960554808990 (a := 0) (b := 338386918925513642325200821017578981679543074599830460244166063612)
    (x := 479842539591498781788769477234683364501631949697481956785864639197) (y := 867570424171500759715050242190469590860256989193052326242640277490) (dinv := 122218962821909243188942298609438526386796901890748736933680232478) stage126_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_2 : Nat.Prime 15230416810274805039230201789840684609260818140773763673060484178441 := by
  apply elementary_prime_step 7892856149728797315526375521860472025387266418172524718548675227137 (a := 15230416810274805039230201789840684609260818140773763673060432510566) (b := 15230416810274805039230201789840684609260818140773763672884710067691)
    (x := 13708150063718364317674630504873385510299286597995678325387264841428) (y := 6301028590722294468461964899115422366770230602939084974264591997453) (dinv := 10339883058933623754076104621083026942711486568178922516845837190757) stage126_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_1 : Nat.Prime 1558165337215329366113850987302113135358829074790857297428790950211434061261 := by
  apply elementary_prime_step 760979204336504967555283228855593085720725287287190046218504527379169089284 (a := 1558165337215329366113850987302113135358829074790857297428790950211434061260) (b := 0)
    (x := 482111217221057526114970438119196799714572230202079023269463482001109988124) (y := 560075851026917800130262429125549548204811262286057701051700101826235364013) (dinv := 389541334303832341528462746825528283839707268697714324357197737552858515315) stage126_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage126_0 : Nat.Prime 877640069731929511341525680208597161160890487064993859709296522199902515579776557609 := by
  apply elementary_prime_step 380713337994193884482999231620961517462944122989866529251939083584052128835425760745 (a := 255112929797173022585090169986437562153445159050119943122529478871201107854362394593) (b := 0)
    (x := 395654246792856470529591178514631945958234937000267796396124204183155598271667119981) (y := 18527055725200488553697982408414287524442031785055246648237993679384572662519801218) (dinv := 155631784983689122189108877555539899751861332003718479146691760832175351931353540754) stage126_1 <;> decide +kernel

def base127 : Rows := [
  (32423964505122040300657,10,[2,2,2,2,3,3,225166420174458613199]),
  (225166420174458613199,13,[2,112583210087229306599]),
  (112583210087229306599,11,[2,23,2276243,1075219600391]),
  (1075219600391,17,[2,5,13,179,211,218987]),
  (218987,2,[2,223,491]),
  (2276243,2,[2,193,5897]),
  (5897,3,[2,2,2,11,67])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf127 : Nat.Prime 32423964505122040300657 :=
  valid_sound base127 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_7 : Nat.Prime 10264342569360553856121596454776249 := by
  apply elementary_prime_step 8829295987098105023982679668515059 (a := 5510230102734149349126211747725517) (b := 0)
    (x := 6418925700041869337508877745546614) (y := 2385840686152301168776194882322496) (dinv := 1188528116656601126748846176762683) leaf127 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_6 : Nat.Prime 3558685671617630243974778179913026722039591497 := by
  apply elementary_prime_step 2991897522145485518248285723978740803728013781 (a := 2299723235757224031726694042339337549866763133) (b := 0)
    (x := 2965038351900243293308680718694701667327578227) (y := 2361822136763673659915871483830258924060140248) (dinv := 314740608965101553062021034393422293043207091) stage127_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_5 : Nat.Prime 18169296738724405326242507185337941383441805507429853 := by
  apply elementary_prime_step 7953089679166426892790681089028956151722728675859871 (a := 1) (b := 0)
    (x := 14618612050942543910757709838091162377033708510579877) (y := 8984093472626255317505034925392503708200463430190432) (dinv := 13626972554043303994681880389003456037581354130572390) stage127_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_4 : Nat.Prime 511102317260317521827201727139789264752977755683840506489 := by
  apply elementary_prime_step 131643131463173693332857262737501542425856224171840501369 (a := 359236378971234459734283178774550690122802782319349800525) (b := 0)
    (x := 430151330333648299004231880688969992443880648799441207718) (y := 287920816454214341114827542064632706721125422748096852699) (dinv := 37966484572270765523229637091309643657543743341122676491) stage127_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_3 : Nat.Prime 11967971860967595091105755642711063344566027756881638856101023 := by
  apply elementary_prime_step 3127217922787936231812124869535001427592442475168568010565943 (a := 11967971860967595091105755642711063344566027756881638804433148) (b := 175774110750)
    (x := 3273560458052061730024981503820019741380490245281849709172359) (y := 2683031449777175352489624557414825987596746248376245842509675) (dinv := 3761072449060102863016765364871820238027134236982187937014418) stage127_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_2 : Nat.Prime 86512411440473876898867622689995394579436841727922408841851090841603 := by
  apply elementary_prime_step 10647295167769397970828448510646025796559088389982292553742443558152 (a := 86512411440473876898867622689995394579436841727922408839498231001091) (b := 86512411440473876898867622689995394579436841727921018358153984421891)
    (x := 20664138445199742810683991208873124198915055914799626042726942772893) (y := 54749484081622716541005530491088438448114740861299240864408302481503) (dinv := 25705408669032214670468986841723186912915904151662990346682145905743) stage127_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_1 : Nat.Prime 2243639728110219226911811249928221883353660081498710925657648778940889355893031470069 := by
  apply elementary_prime_step 1810830392528841755058803484628166426329858964279448139060506258936599973356468805147 (a := 1216856994981548801712301654251077628891980235751740186627887641332494238419433077611) (b := 1699146869938647652709924124600590405181129635156574930774205227663325370334532054058)
    (x := 1394182014442438108475470184955758801637159725896216587814600250712511183225895032810) (y := 172222756699958733746486980014334598126859176667853560834936519764911459035684949771) (dinv := 1749431449215182925059599667863436686132141842784948039364134025347726962067384171636) stage127_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage127_0 : Nat.Prime 6934845842858323616488675186101891665260877757764717330774495224187457259718565991313618509 := by
  apply elementary_prime_step 1564803703663853346619651583929160542191202761020152347027433314865604297014653948778078300 (a := 0) (b := 6453361320904288219497071900383769246978859147438090543115306694564966549732044463282487003)
    (x := 835268766414398391147129510289126586846059462266830730057643933612093584634778682302567007) (y := 5026252745596924385498450185292527110062417368624034842822543241720030097703682020384056263) (dinv := 4032634939504895416623686359652669795667840121154986445373625563146178471015715578362203153) stage127_1 <;> decide +kernel

def base128 : Rows := [
  (39934265908682893948129,7,[2,2,2,2,2,3,3,701,6829,274871,105377809]),
  (105377809,7,[2,2,2,2,3,271,8101]),
  (8101,6,[2,2,3,3,3,3,5,5]),
  (274871,7,[2,5,27487]),
  (27487,3,[2,3,3,3,509]),
  (509,2,[2,2,127]),
  (6829,2,[2,2,3,569]),
  (569,3,[2,2,2,71]),
  (701,2,[2,2,5,5,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf128 : Nat.Prime 39934265908682893948129 :=
  valid_sound base128 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_10 : Nat.Prime 86270753393580106110503309911 := by
  apply elementary_prime_step 30842296943578865239234343118 (a := 0) (b := 13785393478313422113722477588)
    (x := 20319113070094041546660762051) (y := 16701205004133403575839358805) (dinv := 274479359072091032361140332) leaf128 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_9 : Nat.Prime 4617794808097934132931785609474184893347 := by
  apply elementary_prime_step 3229000742078376595380916235886225591587 (a := 0) (b := 1)
    (x := 390464515768941856096991342374531617063) (y := 1442393010407447089033788550746522367597) (dinv := 1881323810706565757861097840896890141734) stage128_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_8 : Nat.Prime 11602555789956666854051282974239888330901561381 := by
  apply elementary_prime_step 1764891001555533684536433990143691538716368266 (a := 0) (b := 9540901493769665642601102887875589254848691899)
    (x := 1400661296547804913757227293574511388996608897) (y := 2614289595528884933622095860665586678883722621) (dinv := 2529395741065013296431052409091538123223684909) stage128_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_7 : Nat.Prime 1422539642456505615250161432172029127612328265547817663179 := by
  apply elementary_prime_step 5371226130348199798120527988332312205802942257189805098 (a := 0) (b := 198553536128486489693381151783821830741109750340626418927)
    (x := 1231648437273553631524955072608939793054533068490217451228) (y := 494202916716283019116021169381332880922377986005170793955) (dinv := 780781312977103334826563816844391732875097864684306932081) stage128_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_6 : Nat.Prime 19698418212021471377208904977257817952555718848117567451908675415805631 := by
  apply elementary_prime_step 2830010399431384729836551739235721998492896488788232146108015605135779 (a := 0) (b := 18262176923485456168863281783565783159134454890925349553615986077883147)
    (x := 10313904912589737293206343862977660738602083301149994306375665594944269) (y := 12610230711861091327399579809712792093472936849305742186309189193171784) (dinv := 542041657817210067037991166827509794658899398198795013093552180601874) stage128_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_5 : Nat.Prime 2394303336834785802956987982175733256400524957274500684233113413426539010169 := by
  apply elementary_prime_step 385489622858868001267436177894030029367317458556326486652979648675292988837 (a := 0) (b := 1)
    (x := 1741839288568651959001198681110145785261723807907707442160398889740673892697) (y := 723310444693236741621031483590795713288759038771635230375007877975087317755) (dinv := 443389506821256630177219996699209862296393510606389015598724706190099816698) stage128_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_4 : Nat.Prime 2241067923277359511567740751316486327987897519189281374009558237322385920026541 := by
  apply elementary_prime_step 616766827108388175538712793626377566460438109462422584881152607586139049191340 (a := 2241067923277359511567740751316486327987897519189281374009558237322385920026540) (b := 0)
    (x := 1065099539832644894713514291469702675170874590497851547384340419405464150057163) (y := 295093327538956157742499577287139630298145559123779508013660634201187165748034) (dinv := 560266980819339877891935187829121581996974379797320343502389559330596480006635) stage128_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_3 : Nat.Prime 672320376983207853470322225394945898396319716416656171555688817798838989189471221 := by
  apply elementary_prime_step 293453250719033771480111768889738875176471321215128981515111792659055468241634076 (a := 0) (b := 1)
    (x := 603223531910086553136056793740088975985863818341788128846045374175881719904230022) (y := 574392510310537816093283370896257201556223600227139236457773615535504399746708138) (dinv := 647419622280126081119569550380318272529789356549372609646218861584067174775046361) stage128_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_2 : Nat.Prime 31049380483438533990752478394545516751800164464855350807588495858019080373475660808262806259 := by
  apply elementary_prime_step 8781888381641956742494534433661327900033255032741943977758870789051156880076678388750967192 (a := 0) (b := 1)
    (x := 11289695500083289226132639573623764249904717296487692930786508654494606532719145973160671065) (y := 6129486652441539759337206655302315318932111472625267987645150828217104022594851632865313484) (dinv := 19549609934016854734918227137306436473355659107501517175148312206900902457373564212609915052) stage128_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_1 : Nat.Prime 5021430009303613471120453815879479151168129797910474344403026403981562502649315876602080564377259 := by
  apply elementary_prime_step 1519921567689272914204552298968328492560586613173761771025475432100573478128618185930821994649603 (a := 0) (b := 1)
    (x := 3179451857943503773075409689742204772278474355009017575354517285431435107354501733956712741335915) (y := 3045862142384676567706392556643403149122434572557680464655137092585961782716744424478188101667054) (dinv := 2045767781568138821567592295358306320846275102852415473645677423844340278857128690467514304005550) stage128_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage128_0 : Nat.Prime 10042860018607226942240907631758958302336259595823170449029804687022374775444080777621792625116443 := by
  apply elementary_prime_step 9979717405670380287540092504700494613293094308075351670657703009595430572262130794805250846126206 (a := 4736659877697463061964429758839508223727990963430826686496893835732395018888295057991635465304317) (b := 7327757265416233567581123007903621211502280343692165849859649991365130712492747346259846820778761)
    (x := 954475158941752262320066246360173516054292562943733502994595598615025467417189582218447638016945) (y := 65975494342693607665958190587715015771224854820771964932599824149214810163672343667188402385457) (dinv := 3357536564604733099215197606577774829227687029682412093742813453634221603356193610428392279967337) stage128_1 <;> decide +kernel

def base129 : Rows := [
  (5824733547229409,3,[2,2,2,2,2,7,307,84701220731]),
  (84701220731,7,[2,5,7,271,4465009]),
  (4465009,14,[2,2,2,2,3,3,101,307])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf129 : Nat.Prime 5824733547229409 :=
  valid_sound base129 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_6 : Nat.Prime 3353472974979404603562640490941 := by
  apply elementary_prime_step 241134804398857193624904908379 (a := 1) (b := 0)
    (x := 1577867344481507037649599626397) (y := 1831821878623869328915942513318) (dinv := 2515104731234553452671980368206) leaf129 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_5 : Nat.Prime 23050944993049198239225466574239766624331703 := by
  apply elementary_prime_step 19066224286807821600747747743913377179848595 (a := 0) (b := 1)
    (x := 559640004239837227226289074673598255034223) (y := 14569324991039307804139785029175992943042307) (dinv := 11952341848247732420339130816272471582986809) stage129_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_4 : Nat.Prime 187427233738483030883143134257668440263709886849 := by
  apply elementary_prime_step 145495565334149889366915176172624130919542336523 (a := 187427233738483030883143069255956458206614718849) (b := 187427233738476652137148083842027911359452350849)
    (x := 21819382562198778889746561849066075725699360165) (y := 77868285448657406741542506316077615129285556734) (dinv := 104033048489511618667014275987380421259727544856) stage129_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_3 : Nat.Prime 160855203826750387969838725084444996440163710997409425861197931 := by
  apply elementary_prime_step 34361581372468602795644943973253331179287840428077588755080091 (a := 0) (b := 1)
    (x := 108131602108783806053252156913837172923889037578970604658474103) (y := 68559174312587062194835257939107485913613732051377620177184877) (dinv := 119152002834629917014695351914403701066787934072155130267554023) stage129_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_2 : Nat.Prime 264127721086189240775859990743185209105169342882176722758958174748770897 := by
  apply elementary_prime_step 213179975968295111090515157784478472825192703600511876359076227427891439 (a := 264127721086189240775859990743185209105169342882176722758958174697103022) (b := 264127721086189240775859990743185209105169342882176722758957998974660147)
    (x := 206018019914229164313136465958400123096704397328597588784006284139176270) (y := 58258204349667807480496746568541697362318747309839091807798096684610992) (dinv := 213854979993130836670362031901136816780105485455343772239498921319629848) stage129_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_1 : Nat.Prime 72001026418773897512911112455148349735814911735570666366764775792220763980711065747904759621 := by
  apply elementary_prime_step 59733622995658182026878870720863997849070405660370352659433529554931427780727840474495724839 (a := 21911420460345419335467378157815787721586638138618716020159852931773691879723932825653527900) (b := 0)
    (x := 33418891279085190605240350994967082223485478885213053167088183116464085247581802427980639801) (y := 14522569105629878420292362922544861930283221132452836636410481963814601956115324715226655215) (dinv := 5477855115086354833866844539453946930396659534654679005039963232943422969930983206413381975) stage129_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage129_0 : Nat.Prime 21255567011139079832581515330109254622209391723272731407172727025975237657402042762478397653420149 := by
  apply elementary_prime_step 11568878775196882641683068222902755306890713394126414794367152355870186724323448581316482296604240 (a := 0) (b := 1)
    (x := 13086899981301109650667272225564377716293818200192895852504927352659235729511281869545321796413578) (y := 8527670610789858368026575384756193768015465677586581548174310393713108207469421155850606635680284) (dinv := 8659675448982588079940617356711177809048270702074075758477777677249170897460091495824532377319320) stage129_1 <;> decide +kernel

def base130 : Rows := [
  (2505816479681960141,2,[2,2,5,1697,8111,40429,225149]),
  (225149,2,[2,2,7,11,17,43]),
  (40429,14,[2,2,3,3,1123]),
  (1123,2,[2,3,11,17]),
  (8111,11,[2,5,811]),
  (811,3,[2,3,3,3,3,5]),
  (1697,3,[2,2,2,2,2,53])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf130 : Nat.Prime 2505816479681960141 :=
  valid_sound base130 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_7 : Nat.Prime 34315304817468920957074284850867361 := by
  apply elementary_prime_step 17637991004158028477792616854605480 (a := 1052122958362083403186290357525539) (b := 0)
    (x := 4102967250132293303394404436194299) (y := 26623498560010868183046236220680615) (dinv := 7411284891094274670439366214868225) leaf130 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_6 : Nat.Prime 3049072203020006539506241945269642563212769 := by
  apply elementary_prime_step 1682318268857263486875948589652027948530780 (a := 579279423798567293452532794601875961089824) (b := 0)
    (x := 1973411948208662488875344817068934431633394) (y := 94609812257064000652118227704203019807537) (dinv := 1767420051430716595588951109618324345573307) stage130_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_5 : Nat.Prime 8529309653363632738441032779872266556568054014242638861 := by
  apply elementary_prime_step 6207889240847179249933046799131575749234642832923796794 (a := 8529309653363632738441032779872266556568054014242638860) (b := 0)
    (x := 3817930102945698395615368794098911015889688988387305203) (y := 4623825857321193093708303373350681490368389645052891122) (dinv := 2132327413340908184610258194968066639142013503560659715) stage130_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_4 : Nat.Prime 2336519086442433552368536519718157499414257077409955492071913 := by
  apply elementary_prime_step 553866393355309762069967533738228267244667613102030494414698 (a := 891713108784554323328107040894658034147954788359907970491489) (b := 0)
    (x := 1431961121283146576916997563567435397703310461409481496560559) (y := 1583822638237940035789053857208275952907754492615462987902681) (dinv := 1975317592027963745108429150012282633097681505147443611676807) stage130_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_3 : Nat.Prime 1819902613326566256554439965655619761290688720498207548512716531872129077 := by
  apply elementary_prime_step 483321940057048203804929209274745127822511766987206732730276243423416385 (a := 0) (b := 1)
    (x := 262677730130598805013048216921334746231427790265898360168917999191512246) (y := 1603576141892814939363090927194498584347377256192556079116559174956270405) (dinv := 1550287411352260144472300711484416833692068169313287911696017786409591436) stage130_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_2 : Nat.Prime 1375846375674884089955156614035648539469692617660555079931520719983295596833 := by
  apply elementary_prime_step 556264497158616204169356439598004994715984522048030615515362494343332675086 (a := 0) (b := 1)
    (x := 484936141890312256172008121890779351476806066856301580868297658370111108202) (y := 1348431597327386419388125191839774430510000041101055586933181339257675893702) (dinv := 866273643943445538119913423652075006332769425934423568845772305174667598006) stage130_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_1 : Nat.Prime 1147941061282156824847618762354730869161275158298565039927765873207586673606478816319 := by
  apply elementary_prime_step 387571736059244821188038568087908083903795537097024563568367671032437503420179163855 (a := 0) (b := 1)
    (x := 1127888074186293356014520585656894010007008805680002959410722868924009839438029222973) (y := 861713780301071536082989415100868245507616405702192004758966899117858053674333132285) (dinv := 1105424725679113979482892141526777874007153856139358927337848618644342722732164786085) stage130_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage130_0 : Nat.Prime 78935668951386268619069975753952405556659013624318151241431496448914322524369454684309044655758227387 := by
  apply elementary_prime_step 29586860830274453889609063019436565957588924651750341715695634359514078731564782584019649184410037923 (a := 78935668951386268619069975753952405556659013624318151241431496448914322524369454681960766700198803387) (b := 78935668951386268619069975753952405556659013624318151241431496448914322522984381282232958149925779387)
    (x := 11754387838069318416170190474721246493085632846245274332643813760123310057231812412674725774862687474) (y := 36671822837531537325145197334187535771032552014300127418702603689286717160873130864480732054596507489) (dinv := 21046384200777433572865965662590972588479049214851464488940587311675208215985606313982941937922848579) stage130_1 <;> decide +kernel

-- Apply the same factor-list uniqueness argument as in the parent R1.
lemma certify (p : ℕ) (fs : List ℕ)
    (check : fs.prod = primorial p - 1 ∧ fs.Nodup ∧ primorial p - 1 ≠ 0)
    (pr : ∀ n ∈ fs, Nat.Prime n) :
    Squarefree (primorial p - 1) := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList check.2.2]
  exact (Nat.primeFactorsList_unique check.1 pr).nodup_iff.mp check.2.1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case103 : Squarefree (primorial 103 - 1) := by
  apply certify _ [15649, 142067, 4599659, 2345476528134511293575297] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf21
  · exact leaf27
  · exact leaf40
  · exact leaf88

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case107 : Squarefree (primorial 107 - 1) := by
  apply certify _ [17515703, 21871237, 2463838256443, 2718987378107653] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf42
  · exact leaf43
  · exact leaf62
  · exact leaf73

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case109 : Squarefree (primorial 109 - 1) := by
  apply certify _ [719, 2963, 33637693242743, 3903552776732446839822199] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf9
  · exact leaf15
  · exact leaf67
  · exact leaf90

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case113 : Squarefree (primorial 113 - 1) := by
  apply certify _ [295201, 567840892706882863, 188573541523110659271203] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf32
  · exact leaf79
  · exact leaf86

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case127 : Squarefree (primorial 127 - 1) := by
  apply certify _ [15098753, 53836523233421347, 4938679937132087522704219] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf41
  · exact leaf76
  · exact leaf91

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case131 : Squarefree (primorial 131 - 1) := by
  apply certify _ [10172884549, 141929971892850488111, 364235297758479811711] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf57
  · exact leaf81
  · exact leaf82

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case137 : Squarefree (primorial 137 - 1) := by
  apply certify _ [20962699238647, 245652323403761, 13991128678227301652750227] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf65
  · exact leaf71
  · exact leaf92

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case139 : Squarefree (primorial 139 - 1) := by
  apply certify _ [4871, 20988504343363646127926611, 97957120305761011573774669] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf18
  · exact leaf93
  · exact stage95_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case149 : Squarefree (primorial 149 - 1) := by
  apply certify _ [673, 448045542064369, 4948626474214096948642213863754187837657] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf8
  · exact leaf72
  · exact stage106_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case151 : Squarefree (primorial 151 - 1) := by
  apply certify _ [311, 409, 24083, 73553706686333095518730694000692449365670934668377] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf0
  · exact leaf4
  · exact leaf23
  · exact stage118_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case157 : Squarefree (primorial 157 - 1) := by
  apply certify _ [1409, 212909, 41204155505831, 2861886907783199742338113523322848541079] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf13
  · exact leaf30
  · exact leaf68
  · exact stage105_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case163 : Squarefree (primorial 163 - 1) := by
  apply certify _ [1291, 2565890287, 5869655087, 296557694065995104962797259705798672615771] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf12
  · exact leaf54
  · exact leaf55
  · exact stage108_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case167 : Squarefree (primorial 167 - 1) := by
  apply certify _ [331, 443, 2324921219, 9966924050498910251857, 283401055985955918267159853871] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf1
  · exact leaf5
  · exact leaf53
  · exact leaf85
  · exact stage101_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case173 : Squarefree (primorial 173 - 1) := by
  apply certify _ [1450184819, 70130101304951, 1638026247818646257156883948600783993669082361] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf51
  · exact leaf69
  · exact stage113_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case179 : Squarefree (primorial 179 - 1) := by
  apply certify _ [23497, 10508085821, 31376977774573, 962389165640406763213, 3999482907847590539053] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf22
  · exact leaf58
  · exact leaf66
  · exact leaf83
  · exact leaf84

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case181 : Squarefree (primorial 181 - 1) := by
  apply certify _ [711427, 38746702321, 1231393632556286622892198907, 159007749176630852731456588081] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf36
  · exact leaf60
  · exact stage98_0
  · exact stage100_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case191 : Squarefree (primorial 191 - 1) := by
  apply certify _ [521, 483209, 1581363911, 15414974591, 167983364727493722092082036634615876332828972101] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf6
  · exact leaf33
  · exact leaf52
  · exact leaf59
  · exact stage115_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case193 : Squarefree (primorial 193 - 1) := by
  apply certify _ [673, 65473937, 566471804985844321, 7970932666248247010325264452352519508898124959389] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf8
  · exact leaf46
  · exact leaf78
  · exact stage117_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case197 : Squarefree (primorial 197 - 1) := by
  apply certify _ [519577, 13170522280541, 10639208937288223, 538362662677203010991550544007317482510669199] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf34
  · exact leaf64
  · exact leaf74
  · exact stage112_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case199 : Squarefree (primorial 199 - 1) := by
  apply certify _ [1372062943, 4784328604523758357, 619780408302187874237918207, 1917155688123066068833010437] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf50
  · exact leaf80
  · exact stage96_0
  · exact stage99_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case211 : Squarefree (primorial 211 - 1) := by
  apply certify _ [56543, 110654059, 70587793986617, 3726463840328519708955785856251034118841937896031402681521] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf26
  · exact leaf48
  · exact leaf70
  · exact stage120_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case223 : Squarefree (primorial 223 - 1) := by
  apply certify _ [811, 452539743313602856307070980949613726682861051732838202983307591911206009014990958339] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf11
  · exact stage125_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case227 : Squarefree (primorial 227 - 1) := by
  apply certify _ [182309, 75057984242015536975478208351523, 6088333474283624722328621746162649181063845927002987] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf29
  · exact stage102_0
  · exact stage119_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case229 : Squarefree (primorial 229 - 1) := by
  apply certify _ [53077, 5497565129461239035650709608982319328127, 65382597325385594194761858806000088115488872791] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf25
  · exact stage107_0
  · exact stage114_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case233 : Squarefree (primorial 233 - 1) := by
  apply certify _ [641, 6934845842858323616488675186101891665260877757764717330774495224187457259718565991313618509] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf7
  · exact stage127_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case239 : Squarefree (primorial 239 - 1) := by
  apply certify _ [349, 9491, 39993893, 8019765344850489916354039549328805566158123718958954926940830834453320958625844667] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf2
  · exact leaf20
  · exact leaf45
  · exact stage124_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case241 : Squarefree (primorial 241 - 1) := by
  apply certify _ [389, 89644308483145450484697016758269, 7342390217536879111656170866328130575089802700065339680592709569] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf3
  · exact stage103_0
  · exact stage121_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case251 : Squarefree (primorial 251 - 1) := by
  apply certify _ [565921, 91679677, 15700021586055397160311310308325895690972977, 78895888605502981375277514467299502661142681] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf35
  · exact leaf47
  · exact stage109_0
  · exact stage110_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case257 : Squarefree (primorial 257 - 1) := by
  apply certify _ [777041, 21255567011139079832581515330109254622209391723272731407172727025975237657402042762478397653420149] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf37
  · exact stage129_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case263 : Squarefree (primorial 263 - 1) := by
  apply certify _ [1176221, 841626607, 6174446933, 710666640649906988076088519248216120759857077207166423280786759111721317898099079] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf39
  · exact leaf49
  · exact leaf56
  · exact stage123_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case269 : Squarefree (primorial 269 - 1) := by
  apply certify _ [757, 142771, 12318911453427703, 877640069731929511341525680208597161160890487064993859709296522199902515579776557609] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf10
  · exact leaf28
  · exact leaf75
  · exact stage126_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case271 : Squarefree (primorial 271 - 1) := by
  apply certify _ [2341, 4261, 27922541, 42697366619, 3881590179124452191153083, 20996638941932036180486431, 326712320584187318968240290478581407] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf14
  · exact leaf17
  · exact leaf44
  · exact leaf61
  · exact leaf89
  · exact leaf94
  · exact stage104_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case277 : Squarefree (primorial 277 - 1) := by
  apply certify _ [44753, 248161, 786431, 10042860018607226942240907631758958302336259595823170449029804687022374775444080777621792625116443] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf24
  · exact leaf31
  · exact leaf38
  · exact stage128_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case281 : Squarefree (primorial 281 - 1) := by
  apply certify _ [303665792864057405074693, 117277141037621524016699418297213730021625341, 692103100465307798409452330618064540723626688053] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf87
  · exact stage111_0
  · exact stage116_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case283 : Squarefree (primorial 283 - 1) := by
  apply certify _ [7027, 12575441052481, 78935668951386268619069975753952405556659013624318151241431496448914322524369454684309044655758227387] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf19
  · exact leaf63
  · exact stage130_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case293 : Squarefree (primorial 293 - 1) := by
  apply certify _ [4111, 166748157677124857, 1217670675652709713577568997, 2448475287764717789210208369201273624761310399664675042726759150936202611] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf16
  · exact leaf77
  · exact stage97_0
  · exact stage122_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem complete :
    ∀ p : Fin 301, 101 < p.val → p.val.Prime → p.val ∈ ([103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem lower (p : ℕ) (hu : p ≤ 300) (hp : p.Prime) (hl : 101 < p) :
    Squarefree (primorial p - 1) := by
  have hm : p ∈ ([103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) := complete ⟨p,by omega⟩ hl hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact case103
  · exact case107
  · exact case109
  · exact case113
  · exact case127
  · exact case131
  · exact case137
  · exact case139
  · exact case149
  · exact case151
  · exact case157
  · exact case163
  · exact case167
  · exact case173
  · exact case179
  · exact case181
  · exact case191
  · exact case193
  · exact case197
  · exact case199
  · exact case211
  · exact case223
  · exact case227
  · exact case229
  · exact case233
  · exact case239
  · exact case241
  · exact case251
  · exact case257
  · exact case263
  · exact case269
  · exact case271
  · exact case277
  · exact case281
  · exact case283
  · exact case293

end LowerNeighbors

theorem OMA.solution : OMA.R_oeis_a067874_R1_H1_R1.H1 := by
  intro p q hu hp hl hq _
  exact Nat.squarefree_iff_prime_squarefree.mp (LowerNeighbors.lower p hu hp hl) q hq

/- License for the Hex ECPP portions adapted above.

                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for describing the origin of the Work and
      reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may accept and charge a
      fee for acceptance of support, warranty, indemnity, or other liability
      obligations and/or rights consistent with this License. However, in
      accepting such obligations, You may act only on Your own behalf
      and on Your sole responsibility, not on behalf of any other Contributor,
      and only if You agree to indemnify, defend, and hold each Contributor
      harmless for any liability incurred by, or claims asserted against,
      such Contributor by reason of your accepting any such warranty or
      additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
   implied. See the License for the specific language governing permissions and
   limitations under the License.

-/
