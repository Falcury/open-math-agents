import OMAReductions.R_oeis_a067874_R1_H2_R1_H3_R1
import Mathlib

-- Step oeis-a067874.R1.H2.R1.H3.R1.H1: hypothesis H1 of reduction oeis-a067874.R1.H2.R1.H3.R1
-- Credit: @Falcury
-- H1 := ∀ p q k : ℕ, p ≤ 300 → p.Prime → 227 < p → q.Prime → p < q →     5273095699 ≤ k → k % 4 = 3 → p < k.minFac →     (∃ x : ℕ, x ^ 2 ≡ k [MOD primorial p]) → q * q * k ≠ primorial p + 1

/-!
# Squarefree upper neighbors of primorials for 227 < p ≤ 300

Factor lists from https://factordb.com/ (queries p#+1).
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

namespace UpperNeighbors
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


theorem leaf0 : Nat.Prime 271 := by decide +kernel
theorem leaf1 : Nat.Prime 307 := by decide +kernel
theorem leaf2 : Nat.Prime 313 := by decide +kernel

def base3 : Rows := [
  (2111,7,[2,5,211])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf3 : Nat.Prime 2111 :=
  valid_sound base3 (by decide +kernel) _ (by decide +kernel)

def base4 : Rows := [
  (3499,2,[2,3,11,53])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf4 : Nat.Prime 3499 :=
  valid_sound base4 (by decide +kernel) _ (by decide +kernel)

def base5 : Rows := [
  (4931,6,[2,5,17,29])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf5 : Nat.Prime 4931 :=
  valid_sound base5 (by decide +kernel) _ (by decide +kernel)

def base6 : Rows := [
  (5981,3,[2,2,5,13,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf6 : Nat.Prime 5981 :=
  valid_sound base6 (by decide +kernel) _ (by decide +kernel)

def base7 : Rows := [
  (15559,3,[2,3,2593]),
  (2593,7,[2,2,2,2,2,3,3,3,3])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf7 : Nat.Prime 15559 :=
  valid_sound base7 (by decide +kernel) _ (by decide +kernel)

def base8 : Rows := [
  (17291,6,[2,5,7,13,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf8 : Nat.Prime 17291 :=
  valid_sound base8 (by decide +kernel) _ (by decide +kernel)

def base9 : Rows := [
  (32933,2,[2,2,8233]),
  (8233,10,[2,2,2,3,7,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf9 : Nat.Prime 32933 :=
  valid_sound base9 (by decide +kernel) _ (by decide +kernel)

def base10 : Rows := [
  (34259,2,[2,7,2447]),
  (2447,5,[2,1223]),
  (1223,5,[2,13,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf10 : Nat.Prime 34259 :=
  valid_sound base10 (by decide +kernel) _ (by decide +kernel)

def base11 : Rows := [
  (62131,2,[2,3,5,19,109])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf11 : Nat.Prime 62131 :=
  valid_sound base11 (by decide +kernel) _ (by decide +kernel)

def base12 : Rows := [
  (126173,2,[2,2,31543]),
  (31543,3,[2,3,7,751]),
  (751,3,[2,3,5,5,5])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf12 : Nat.Prime 126173 :=
  valid_sound base12 (by decide +kernel) _ (by decide +kernel)

def base13 : Rows := [
  (243233,3,[2,2,2,2,2,11,691]),
  (691,3,[2,3,5,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf13 : Nat.Prime 243233 :=
  valid_sound base13 (by decide +kernel) _ (by decide +kernel)

def base14 : Rows := [
  (805843,2,[2,3,3,3,14923]),
  (14923,2,[2,3,3,829]),
  (829,2,[2,2,3,3,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf14 : Nat.Prime 805843 :=
  valid_sound base14 (by decide +kernel) _ (by decide +kernel)

def base15 : Rows := [
  (948293,2,[2,2,237073]),
  (237073,15,[2,2,2,2,3,11,449])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf15 : Nat.Prime 948293 :=
  valid_sound base15 (by decide +kernel) _ (by decide +kernel)

def base16 : Rows := [
  (3423571,2,[2,3,5,139,821]),
  (821,2,[2,2,5,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf16 : Nat.Prime 3423571 :=
  valid_sound base16 (by decide +kernel) _ (by decide +kernel)

def base17 : Rows := [
  (3733159,11,[2,3,11,13,19,229])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf17 : Nat.Prime 3733159 :=
  valid_sound base17 (by decide +kernel) _ (by decide +kernel)

def base18 : Rows := [
  (7683041,3,[2,2,2,2,2,5,31,1549]),
  (1549,2,[2,2,3,3,43])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf18 : Nat.Prime 7683041 :=
  valid_sound base18 (by decide +kernel) _ (by decide +kernel)

def base19 : Rows := [
  (19891019,2,[2,7,761,1867]),
  (1867,2,[2,3,311]),
  (761,6,[2,2,2,5,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf19 : Nat.Prime 19891019 :=
  valid_sound base19 (by decide +kernel) _ (by decide +kernel)

def base20 : Rows := [
  (23154953,3,[2,2,2,17,89,1913]),
  (1913,3,[2,2,2,239])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf20 : Nat.Prime 23154953 :=
  valid_sound base20 (by decide +kernel) _ (by decide +kernel)

def base21 : Rows := [
  (35077871,11,[2,5,131,26777]),
  (26777,3,[2,2,2,3347]),
  (3347,2,[2,7,239])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf21 : Nat.Prime 35077871 :=
  valid_sound base21 (by decide +kernel) _ (by decide +kernel)

def base22 : Rows := [
  (226523119,3,[2,3,29,1301857]),
  (1301857,10,[2,2,2,2,2,3,71,191])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf22 : Nat.Prime 226523119 :=
  valid_sound base22 (by decide +kernel) _ (by decide +kernel)

def base23 : Rows := [
  (335215943,5,[2,821,204151]),
  (204151,3,[2,3,5,5,1361]),
  (1361,3,[2,2,2,2,5,17]),
  (821,2,[2,2,5,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf23 : Nat.Prime 335215943 :=
  valid_sound base23 (by decide +kernel) _ (by decide +kernel)

def base24 : Rows := [
  (397773559,7,[2,3,3,3,7,13,61,1327]),
  (1327,3,[2,3,13,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf24 : Nat.Prime 397773559 :=
  valid_sound base24 (by decide +kernel) _ (by decide +kernel)

def base25 : Rows := [
  (3957327431,13,[2,5,7,97,491,1187]),
  (1187,2,[2,593]),
  (593,3,[2,2,2,2,37])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf25 : Nat.Prime 3957327431 :=
  valid_sound base25 (by decide +kernel) _ (by decide +kernel)

def base26 : Rows := [
  (57470069653,6,[2,2,3,19,252061709]),
  (252061709,2,[2,2,227,277601]),
  (277601,3,[2,2,2,2,2,5,5,347])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf26 : Nat.Prime 57470069653 :=
  valid_sound base26 (by decide +kernel) _ (by decide +kernel)

def base27 : Rows := [
  (154236286097,3,[2,2,2,2,29,7589,43801]),
  (43801,31,[2,2,2,3,5,5,73]),
  (7589,2,[2,2,7,271])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf27 : Nat.Prime 154236286097 :=
  valid_sound base27 (by decide +kernel) _ (by decide +kernel)

def base28 : Rows := [
  (2254306890769,7,[2,2,2,2,3,37,67,18945029]),
  (18945029,2,[2,2,4736257]),
  (4736257,5,[2,2,2,2,2,2,2,2,3,7,881]),
  (881,3,[2,2,2,2,5,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf28 : Nat.Prime 2254306890769 :=
  valid_sound base28 (by decide +kernel) _ (by decide +kernel)

def base29 : Rows := [
  (9484896326989,7,[2,2,3,790408027249]),
  (790408027249,19,[2,2,2,2,3,7,2352404843]),
  (2352404843,2,[2,31859,36919]),
  (36919,3,[2,3,3,7,293]),
  (31859,2,[2,17,937]),
  (937,5,[2,2,2,3,3,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf29 : Nat.Prime 9484896326989 :=
  valid_sound base29 (by decide +kernel) _ (by decide +kernel)

def base30 : Rows := [
  (62633748760943,5,[2,37,43,89,221165929]),
  (221165929,11,[2,2,2,3,3,19,19,67,127])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf30 : Nat.Prime 62633748760943 :=
  valid_sound base30 (by decide +kernel) _ (by decide +kernel)

def base31 : Rows := [
  (531489841545151,3,[2,3,3,5,5,29,40727190923]),
  (40727190923,2,[2,11,929,1992719]),
  (1992719,7,[2,7,13,10949]),
  (10949,2,[2,2,7,17,23]),
  (929,3,[2,2,2,2,2,29])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf31 : Nat.Prime 531489841545151 :=
  valid_sound base31 (by decide +kernel) _ (by decide +kernel)

def base32 : Rows := [
  (287683675991534887,3,[2,3,7,131713,170537,304943]),
  (304943,5,[2,11,83,167]),
  (170537,3,[2,2,2,21317]),
  (21317,2,[2,2,73,73]),
  (131713,5,[2,2,2,2,2,2,2,3,7,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf32 : Nat.Prime 287683675991534887 :=
  valid_sound base32 (by decide +kernel) _ (by decide +kernel)

def base33 : Rows := [
  (2963206058339377313,3,[2,2,2,2,2,7,11,37,2621,5743,2159303]),
  (2159303,5,[2,1079651]),
  (1079651,2,[2,5,5,11,13,151]),
  (5743,10,[2,3,3,11,29]),
  (2621,2,[2,2,5,131])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf33 : Nat.Prime 2963206058339377313 :=
  valid_sound base33 (by decide +kernel) _ (by decide +kernel)

def base34 : Rows := [
  (10070764744578881500043,2,[2,37,47,36899,78472642381061]),
  (78472642381061,3,[2,2,5,7243,541713671]),
  (541713671,7,[2,5,17,37,71,1213]),
  (1213,2,[2,2,3,101]),
  (7243,2,[2,3,17,71]),
  (36899,2,[2,19,971]),
  (971,6,[2,5,97])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf34 : Nat.Prime 10070764744578881500043 :=
  valid_sound base34 (by decide +kernel) _ (by decide +kernel)

def base35 : Rows := [
  (212536532647480887561479147,2,[2,29,3664422976680704957956537]),
  (3664422976680704957956537,5,[2,2,2,3,13,13,241,683,2460433,2230788319]),
  (2230788319,3,[2,3,11,3559,9497]),
  (9497,3,[2,2,2,1187]),
  (1187,2,[2,593]),
  (3559,3,[2,3,593]),
  (593,3,[2,2,2,2,37]),
  (2460433,5,[2,2,2,2,3,13,3943]),
  (3943,3,[2,3,3,3,73]),
  (683,5,[2,11,31])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf35 : Nat.Prime 212536532647480887561479147 :=
  valid_sound base35 (by decide +kernel) _ (by decide +kernel)

def base36 : Rows := [
  (6115005471735963697,5,[2,2,2,2,3,5642489,22577969993]),
  (22577969993,3,[2,2,2,2822246249]),
  (2822246249,3,[2,2,2,89,3963829]),
  (3963829,2,[2,2,3,11,30029]),
  (30029,2,[2,2,7507]),
  (7507,2,[2,3,3,3,139]),
  (5642489,3,[2,2,2,823,857]),
  (857,3,[2,2,2,107]),
  (823,3,[2,3,137])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf36 : Nat.Prime 6115005471735963697 :=
  valid_sound base36 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage36_0 : Nat.Prime 25098482428840021840888422712477 := by
  apply elementary_prime_step 20115159132307734700621707287249 (a := 0) (b := 1)
    (x := 9694948001805633587749623607397) (y := 2226999789011489456624786290683) (dinv := 10225307656194082972213801845824) leaf36 <;> decide +kernel

def base37 : Rows := [
  (3797493001428121,13,[2,2,2,3,5,23,1579,20807,41879]),
  (41879,13,[2,20939]),
  (20939,2,[2,19,19,29]),
  (20807,5,[2,101,103]),
  (1579,3,[2,3,263])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf37 : Nat.Prime 3797493001428121 :=
  valid_sound base37 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage37_1 : Nat.Prime 108711727661899302956083819489 := by
  apply elementary_prime_step 83487322253918852996925647744 (a := 0) (b := 21146784346427506174136725022)
    (x := 23798896201495878514556586192) (y := 81266893706507543298022605370) (dinv := 87920143057275451644627486311) leaf37 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage37_0 : Nat.Prime 1983989029829662277517988545921869 := by
  apply elementary_prime_step 1514853484897084252389894087996323 (a := 179538977489004833727678292932835) (b := 0)
    (x := 242596633445302980595981591346760) (y := 775099554188513553798489479204060) (dinv := 540882001829666777811416709713676) stage37_1 <;> decide +kernel

def base38 : Rows := [
  (3531928665626448201589,2,[2,2,3,163,2837,636478499067329]),
  (636478499067329,3,[2,2,2,2,2,2,4157,2392344611]),
  (2392344611,2,[2,5,239234461]),
  (239234461,2,[2,2,3,5,1669,2389]),
  (2389,2,[2,2,3,199]),
  (1669,2,[2,2,3,139]),
  (4157,2,[2,2,1039]),
  (1039,3,[2,3,173]),
  (2837,2,[2,2,709]),
  (709,2,[2,2,3,59])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf38 : Nat.Prime 3531928665626448201589 :=
  valid_sound base38 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage38_1 : Nat.Prime 582606908986561151895155327581 := by
  apply elementary_prime_step 388130392638767280622266435755 (a := 0) (b := 267440933307077094066288835769)
    (x := 230849191214707809676369189580) (y := 215063359016397551216038011881) (dinv := 64173967605214362253904450505) leaf38 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage38_0 : Nat.Prime 495056820952423648923564303249326797 := by
  apply elementary_prime_step 272006264648677397289661377672395887 (a := 0) (b := 85028127647503670162342464539727395)
    (x := 69693530881170872826544895113243961) (y := 192995222745822399325607168761168652) (dinv := 99936990074206567657579442442448880) stage38_1 <;> decide +kernel

def base39 : Rows := [
  (188274638631499343377,5,[2,2,2,2,3,23,24790373,6879227753]),
  (6879227753,3,[2,2,2,17,50582557]),
  (50582557,5,[2,2,3,3,3,3,156119]),
  (156119,13,[2,78059]),
  (78059,2,[2,31,1259]),
  (1259,2,[2,17,37]),
  (24790373,2,[2,2,139,44587]),
  (44587,3,[2,3,3,2477]),
  (2477,2,[2,2,619]),
  (619,2,[2,3,103])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf39 : Nat.Prime 188274638631499343377 :=
  valid_sound base39 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage39_1 : Nat.Prime 2693479573218786405887493629 := by
  apply elementary_prime_step 470547851840936751669971799 (a := 2693479573218786405887493628) (b := 0)
    (x := 1221689973435298793124154608) (y := 414793589529921062375218956) (dinv := 673369893304696601471873407) leaf39 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage39_0 : Nat.Prime 14209707448699806612680132420076872871953 := by
  apply elementary_prime_step 3063594082871342174720645935524408715878 (a := 9009213194920974576090738770120535734039) (b := 0)
    (x := 2941206451989695309647032628029844751143) (y := 11215947421393076244830839212812960034650) (dinv := 13571434402741180343544620847518056877528) stage39_1 <;> decide +kernel

def base40 : Rows := [
  (18751433435813037456989,2,[2,2,23,1987,78541,1306027590167]),
  (1306027590167,5,[2,13,32533,1544027]),
  (1544027,2,[2,11,70183]),
  (70183,3,[2,3,3,7,557]),
  (557,2,[2,2,139]),
  (32533,2,[2,2,3,2711]),
  (2711,7,[2,5,271]),
  (78541,2,[2,2,3,5,7,11,17]),
  (1987,2,[2,3,331])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf40 : Nat.Prime 18751433435813037456989 :=
  valid_sound base40 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage40_2 : Nat.Prime 2997440074006505344077697094581 := by
  apply elementary_prime_step 1333261828579435466908456614615 (a := 426394376595493569812681669477) (b := 0)
    (x := 1898364861969969768770565738977) (y := 2293060621865387455002950317077) (dinv := 2354678649653752400511443238305) leaf40 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage40_1 : Nat.Prime 533544333173157963468330224274893 := by
  apply elementary_prime_step 358534690484568053488712122730975 (a := 209050339682156957211740336980883) (b := 0)
    (x := 472203861035571383238590094124291) (y := 494342779058942671243147506279442) (dinv := 185648668213828730170017640313944) stage40_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage40_0 : Nat.Prime 7174645079748110122986720794600650220537699 := by
  apply elementary_prime_step 5284186883797190249450373152386901942361071 (a := 7174645079748110122986720794600650168869824) (b := 175774110750)
    (x := 1763903364416453914807244361579604239925050) (y := 950896407650500210838608123848369645380526) (dinv := 6642376395078104506354589376386895177643886) stage40_1 <;> decide +kernel

def base41 : Rows := [
  (29188595894536558793,3,[2,2,2,13,280659575909005373]),
  (280659575909005373,2,[2,2,47,405829,3678569261]),
  (3678569261,2,[2,2,5,183928463]),
  (183928463,5,[2,91964231]),
  (91964231,13,[2,5,41,224303]),
  (224303,5,[2,13,8627]),
  (8627,2,[2,19,227]),
  (405829,6,[2,2,3,3,11273]),
  (11273,3,[2,2,2,1409]),
  (1409,3,[2,2,2,2,2,2,2,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf41 : Nat.Prime 29188595894536558793 :=
  valid_sound base41 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage41_1 : Nat.Prime 61423859675829099476688656108434361 := by
  apply elementary_prime_step 50947816348604962688781319234537955 (a := 45477324246251793554204510119398601) (b := 0)
    (x := 2428497735943955318004611576409309) (y := 12182462632199009333464619438737917) (dinv := 3986633857394326480621036497258940) leaf41 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage41_0 : Nat.Prime 18723894480431431244395492728567362363491163 := by
  apply elementary_prime_step 16350147115883219526234954757891440726646737 (a := 18723894480431431244395492728567362212963163) (b := 629407744000)
    (x := 1346720472046054792688890346170101726545105) (y := 17224823191812690374371616096598402449153037) (dinv := 18231636397180634103170256304326310632413049) stage41_1 <;> decide +kernel

def base42 : Rows := [
  (18705474323555839333,5,[2,2,3,1558789526962986611]),
  (1558789526962986611,2,[2,5,155878952696298661]),
  (155878952696298661,6,[2,2,3,5,2597982544938311]),
  (2597982544938311,11,[2,5,17,151,241,419945873]),
  (419945873,3,[2,2,2,2,643,40819]),
  (40819,3,[2,3,6803]),
  (6803,2,[2,19,179]),
  (643,11,[2,3,107])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf42 : Nat.Prime 18705474323555839333 :=
  valid_sound base42 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage42_1 : Nat.Prime 100174629350781830603556580606240993 := by
  apply elementary_prime_step 78166656018536246321936733639648119 (a := 0) (b := 86910666879992891615980115029870013)
    (x := 8730156856534052020651988087190864) (y := 53673187010385936939476078481990922) (dinv := 57525116177242811409999405141170021) leaf42 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage42_0 : Nat.Prime 8344242574183898590808699510627731713353504227 := by
  apply elementary_prime_step 6585538036151696960822831503933348541719980895 (a := 0) (b := 7995944100846760733048520627914860730814818255)
    (x := 7575385013429391963345405903754717843712321220) (y := 7077737176874262979508830816755919321542231788) (dinv := 33410350993241841431016428001514429567356024) stage42_1 <;> decide +kernel

def base43 : Rows := [
  (560525922056715554293,2,[2,2,3,877,112410079,473815877]),
  (473815877,2,[2,2,118453969]),
  (118453969,11,[2,2,2,2,3,3,3,274199]),
  (274199,7,[2,47,2917]),
  (2917,5,[2,2,3,3,3,3,3,3]),
  (112410079,3,[2,3,11,1703183]),
  (1703183,5,[2,13,13,5039]),
  (5039,11,[2,11,229]),
  (877,2,[2,2,3,73])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf43 : Nat.Prime 560525922056715554293 :=
  valid_sound base43 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage43_1 : Nat.Prime 37743398588920495613029577213079749 := by
  apply elementary_prime_step 28336765785156826843054936454799830 (a := 51667875) (b := 13197835078957551794370207164445711)
    (x := 15851735472111438530150400005003442) (y := 19968629098474790559254588781611147) (dinv := 379652861269748161373000497433681) leaf43 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage43_0 : Nat.Prime 222401033703390757472499600738273084231948675841 := by
  apply elementary_prime_step 168673400853509753752741686451533371807872823367 (a := 1) (b := 0)
    (x := 69295623877091339354011178801300229933615575423) (y := 145653414070930453410662633544785417607197903631) (dinv := 166800775277543068104374700553704813173961506881) stage43_1 <;> decide +kernel

def base44 : Rows := [
  (109972687862402199035726599,3,[2,3,3,3,19,61,15727,111727931203596209]),
  (111727931203596209,3,[2,2,2,2,83,109,771857599229]),
  (771857599229,2,[2,2,192964399807]),
  (192964399807,3,[2,3,463,1303,53309]),
  (53309,2,[2,2,13327]),
  (13327,3,[2,3,2221]),
  (2221,2,[2,2,3,5,37]),
  (1303,6,[2,3,7,31]),
  (15727,3,[2,3,2621]),
  (2621,2,[2,2,5,131])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf44 : Nat.Prime 109972687862402199035726599 :=
  valid_sound base44 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage44_2 : Nat.Prime 1173628524867554487506016603659 := by
  apply elementary_prime_step 97564606488838001908298579820 (a := 1173628524867554487505964935784) (b := 175774110750)
    (x := 552957347392479801514056696659) (y := 798352786409240034598597276351) (dinv := 908588090663405968505827365644) leaf44 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage44_1 : Nat.Prime 611906430906417359717239019420995869707 := by
  apply elementary_prime_step 367280980280814680630355074802041765773 (a := 611906430906417359717239019420944201832) (b := 175774110750)
    (x := 514327235012509620057558820512905108748) (y := 115610739337380879389859474130921854972) (dinv := 409978601297377477170447896542717899791) stage44_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage44_0 : Nat.Prime 305434043708697333924965376193237456156781510023511 := by
  apply elementary_prime_step 121662367212705879717623586030197961169812720246205 (a := 305434043708697333924965376193237456154428650182999) (b := 305434043708697333924965376193236065673084403603799)
    (x := 82093823142174522035729063883498762228841842594297) (y := 237566872949711391826693257314555801055882465316624) (dinv := 246298494974573371952240314572310573480375697136971) stage44_1 <;> decide +kernel

def base45 : Rows := [
  (12422242114893137310919,6,[2,3,71399,28997236457310647]),
  (28997236457310647,5,[2,7,359,853,6763711807]),
  (6763711807,3,[2,3,3,10729,35023]),
  (35023,5,[2,3,13,449]),
  (10729,7,[2,2,2,3,3,149]),
  (853,2,[2,2,3,71]),
  (71399,11,[2,29,1231]),
  (1231,3,[2,3,5,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf45 : Nat.Prime 12422242114893137310919 :=
  valid_sound base45 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage45_2 : Nat.Prime 35228505427269492709939153405538365757580259 := by
  apply elementary_prime_step 27286580433830768400230167968622691825050173 (a := 35228505427269492709939153405538362366485475) (b := 35228505427269492709939153405460379620467683)
    (x := 25595518024812797516199203449688328226595686) (y := 22735934871940370641576913511377267809631609) (dinv := 17153625221880168809427889590182716466344993) leaf45 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage45_1 : Nat.Prime 118273647669123831420874619314890510335388276564517 := by
  apply elementary_prime_step 25794605868796914353523934528745683617836375298237 (a := 0) (b := 31594747613650756255034149005683631587904759823678)
    (x := 12263015211028666373883186645985837759488841987576) (y := 63477650426491211107695518108561500458339619086162) (dinv := 56946571099948511424865557447910245717038799827360) stage45_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage45_0 : Nat.Prime 473094590676495325683498520561997542595205386365913 := by
  apply elementary_prime_step 395300519246533066151781699973487529759897263037417 (a := 385831510374757597079551869576383063366852313464370) (b := 0)
    (x := 13866491193758199259762640953845344585556376706534) (y := 14933405844093525044422048969773121170514565664749) (dinv := 333005172931937062111637227675094537139315771549049) stage45_1 <;> decide +kernel

def base46 : Rows := [
  (10587116684228733283,2,[2,3,71,6779,3666084464183]),
  (3666084464183,10,[2,7,79,101,32819047]),
  (32819047,3,[2,3,13,420757]),
  (420757,5,[2,2,3,7,5009]),
  (5009,3,[2,2,2,2,313]),
  (6779,2,[2,3389]),
  (3389,3,[2,2,7,11,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf46 : Nat.Prime 10587116684228733283 :=
  valid_sound base46 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage46_3 : Nat.Prime 53726092731903316547213039941 := by
  apply elementary_prime_step 41501791645073089072466429084 (a := 0) (b := 44831534751624216016971781274)
    (x := 11442509265533459769475100687) (y := 45444066798799604389244757880) (dinv := 34423773261100101952627747174) leaf46 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage46_2 : Nat.Prime 330737826857596844096951306486623 := by
  apply elementary_prime_step 159878302606662902826340045641764 (a := 0) (b := 1)
    (x := 28321281271404385862936091634867) (y := 246398837417651791863627743564773) (dinv := 97996393142991657510207794514555) stage46_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage46_1 : Nat.Prime 15106290932916508567460911473022528010658067 := by
  apply elementary_prime_step 11818014391770510754598636050461579538226528 (a := 0) (b := 1991463516028028278887536887375873497976112)
    (x := 7194522363474353949555391599626652120212732) (y := 1582849336957061909632710065357944347181638) (dinv := 5894685049393964447628765931853231900448386) stage46_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage46_0 : Nat.Prime 575086045827890563107604239334408940912577161981191633 := by
  apply elementary_prime_step 566309811065708860529166764409724746096877765705840090 (a := 0) (b := 1)
    (x := 560888370156336338408592473184668927133537713617660883) (y := 219314333553786509855591606836161278436196838822575439) (dinv := 553786562649079801511026304544245646804703933759666017) stage46_1 <;> decide +kernel

def base47 : Rows := [
  (186567401447149269223,3,[2,3,3,3,13,461,3083,186992505347]),
  (186992505347,5,[2,17,2417,2275457]),
  (2275457,3,[2,2,2,2,2,2,2,29,613]),
  (613,2,[2,2,3,3,17]),
  (2417,3,[2,2,2,2,151]),
  (3083,2,[2,23,67])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf47 : Nat.Prime 186567401447149269223 :=
  valid_sound base47 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage47_4 : Nat.Prime 2100210320206959348851338543 := by
  apply elementary_prime_step 1851030356109689718723864942 (a := 0) (b := 1040825613692702914707466327)
    (x := 196373786712799298404762248) (y := 1549564293616323333400925638) (dinv := 460890184457928738645986041) leaf47 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage47_3 : Nat.Prime 14927620788518280585691966390969963 := by
  apply elementary_prime_step 1661006631880451768597154216278957 (a := 0) (b := 8263576640876120380314955305530297)
    (x := 5329992938570694994576798352098138) (y := 7954354306301296150234955372832102) (dinv := 10430794041367357664272257852785104) stage47_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage47_2 : Nat.Prime 4001453245707844739054902422606023908003 := by
  apply elementary_prime_step 905524018232829171421770471186327914678 (a := 0) (b := 2747873537507178898888650033883709712180)
    (x := 3392070183192929273660507540131155658849) (y := 386053747569141432766797972148582592767) (dinv := 436110230470570866301231390441812957852) stage47_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage47_1 : Nat.Prime 5269913924597231521339896501637407434711881 := by
  apply elementary_prime_step 1770157005655916166726988443618935274816740 (a := 0) (b := 3211968310477676713539508694922134557901437)
    (x := 4316128355374610172833825047821445546747257) (y := 3132416923174275853999756337505233121774210) (dinv := 4048162470424825739235662086442986473781466) stage47_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage47_0 : Nat.Prime 8113282654295184016384291170580044761513684462631090637 := by
  apply elementary_prime_step 2163506554712016004352533174569908742597319940118573412 (a := 5114251342026161497442766088895027645049317878172398752) (b := 0)
    (x := 5921156222896316109476699341329740331801348785887768141) (y := 6857204012908440078480850177851889925484110103606076356) (dinv := 1278562835506540374360691522223756911262329469543099688) stage47_1 <;> decide +kernel

def base48 : Rows := [
  (3767496710688240703741,10,[2,2,3,3,3,5,7,364541,2734101929563]),
  (2734101929563,5,[2,3,67,6029,1128089]),
  (1128089,3,[2,2,2,13,10847]),
  (10847,5,[2,11,17,29]),
  (6029,2,[2,2,11,137]),
  (364541,2,[2,2,5,11,1657]),
  (1657,11,[2,2,2,3,3,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf48 : Nat.Prime 3767496710688240703741 :=
  valid_sound base48 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage48_4 : Nat.Prime 63150835502947711285329393486709 := by
  apply elementary_prime_step 53795891457105684469978096169120 (a := 0) (b := 1)
    (x := 12840684391376994980674935492669) (y := 15101524826225585784303941205293) (dinv := 18711358667540062603060561033099) leaf48 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage48_3 : Nat.Prime 1841398288006537523311437283521202059031 := by
  apply elementary_prime_step 1645198008903972498752238222515446960847 (a := 0) (b := 1841398288006537523311437283521202059030)
    (x := 1037007466677953005413610322535374302323) (y := 1166455748511727481641429433055837292806) (dinv := 545599492742677784684870306228504313787) stage48_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage48_2 : Nat.Prime 4415899586629101785016324738040043511603857857 := by
  apply elementary_prime_step 3700141834603986857238074981621480631878247747 (a := 0) (b := 4358495069630023700061646977857737490433620911)
    (x := 1710998413041514722732255710350220595251531333) (y := 2061718245003763253722908214026277498011650030) (dinv := 3816318129329766977800228796821228955138169672) stage48_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage48_1 : Nat.Prime 1797180800235329630434515622563831911519130886397758067743 := by
  apply elementary_prime_step 1414310830453806273396230795837354681540186915029320111202 (a := 0) (b := 72573347376458659809799429178002471712909859743254428804)
    (x := 202805851663085772116503052346522031960239048670547850901) (y := 1564066843367329191534007008262093743634431558244669341755) (dinv := 1523682725672701725364327114704537402593149645573379977737) stage48_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage48_0 : Nat.Prime 6486192645863726521893797291785753514728160420630208237473285383 := by
  apply elementary_prime_step 5592409691285221743430062619639937490995393712840025215040738869 (a := 0) (b := 3261918765162467889347974929666566108925560489447919659468175824)
    (x := 5851679586161453732870745164698736505740778085913963820311759900) (y := 3751488248959302073077008678793978573436940246604239128837096351) (dinv := 1511555635050310330292625114941719977093517505696215689339942192) stage48_1 <;> decide +kernel

def base49 : Rows := [
  (478003233051448861,2,[2,2,3,5,7,7,162586133690969]),
  (162586133690969,3,[2,2,2,13,271,463,12459479]),
  (12459479,7,[2,19,327881]),
  (327881,3,[2,2,2,5,7,1171]),
  (1171,2,[2,3,3,5,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf49 : Nat.Prime 478003233051448861 :=
  valid_sound base49 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_6 : Nat.Prime 18173598873307656316230489989 := by
  apply elementary_prime_step 12120702242837608766491623947 (a := 15261484016783876242037338807) (b := 0)
    (x := 14717040732959631491590711629) (y := 3261588926726702470055746288) (dinv := 8358770722522883139566957199) leaf49 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_5 : Nat.Prime 30831328752577705583495953428555797 := by
  apply elementary_prime_step 8109601079196141289774949020345565 (a := 24468924539819627021504641414141694) (b := 0)
    (x := 29411230970307339123996727859438073) (y := 23917038745030144044350947504137849) (dinv := 21532895511243759547124137067813322) stage49_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_4 : Nat.Prime 32232563404283838135464167778149467161429894749 := by
  apply elementary_prime_step 26963673813891264035213776826968283444570511408 (a := 32232563404283838135464167778149467161429894748) (b := 0)
    (x := 25393154059159074402758212514547590364246891262) (y := 26156649554740651692543639449308360830816422801) (dinv := 8058140851070959533866041944537366790357473687) stage49_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_3 : Nat.Prime 2893629676216277695731872978203556223686352992613267463 := by
  apply elementary_prime_step 960295469025987614649619605055182490098789104642761047 (a := 0) (b := 830183669092273908985037275081917572277746357545563124)
    (x := 661329366159907040859340863167499682409643833561679749) (y := 2363403481484492830550424732231603595299753906305298246) (dinv := 1899274928307954888549125158682802857246402949151713001) stage49_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_2 : Nat.Prime 60476860232920203840796145244728349363017349472298015071883 := by
  apply elementary_prime_step 43202280052547254699813070585328064405048426502268517530493 (a := 60476860232920203840796145244728349363017349469945155231371) (b := 1390483697106419712)
    (x := 53502562856188537717768748285610315455386031221040718472425) (y := 21031727422152504688704792100972246344760953503153099343442) (dinv := 36481607484813656228101067309394142775494139852811991983105) stage49_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_1 : Nat.Prime 9629972362328815738385333391899130308788876643642874020141910683 := by
  apply elementary_prime_step 7014588935536136723797295658632806743484895477922212404383268307 (a := 9629972362328815738385333391899130308788876643642874019991382683) (b := 9629972362328815738385333391899130308788876643642873390734166683)
    (x := 4889292265088396326620202901214099671009129047059700626153559696) (y := 7645273832411502650750466998905643488710498106997723579446854181) (dinv := 8739264333976800981770099903934384930116012042256289833101969239) stage49_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage49_0 : Nat.Prime 19259944724657631476770666783798472381845864907898574445238683029 := by
  apply elementary_prime_step 3434838381023993181595427306811714180593746082150650172478727515 (a := 10308050382013430967260550246458938279719912231534935384661917854) (b := 3108237844183590981279549235139325556399239023494137507307195317)
    (x := 5174174035267671246280171995270244217398054172872435881622959824) (y := 13739342429758345747072953720070584335279226601407704731286198140) (dinv := 13524983525441785900111400675845976528290034987682633001830280475) stage49_1 <;> decide +kernel

def base50 : Rows := [
  (49380987299642281,7,[2,2,2,3,3,5,19,944533,7643399]),
  (7643399,7,[2,7,419,1303]),
  (1303,6,[2,3,7,31]),
  (944533,2,[2,2,3,3,26237]),
  (26237,2,[2,2,7,937]),
  (937,5,[2,2,2,3,3,13])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf50 : Nat.Prime 49380987299642281 :=
  valid_sound base50 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage50_4 : Nat.Prime 3754213435991572262416574715617 := by
  apply elementary_prime_step 813198047436589721067408977213 (a := 481302407829242489873180648712) (b := 0)
    (x := 455293791715542869980124120637) (y := 3725678083440768154440955841495) (dinv := 904851556751345580494043654122) leaf50 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage50_3 : Nat.Prime 109100916005863033660666978716136150361581 := by
  apply elementary_prime_step 60428384821120868848470671585642935773094 (a := 58140329406750366382963279749876325545848) (b := 0)
    (x := 31274696899136645544607019421399841002873) (y := 67477199629078901061966636558712626713938) (dinv := 14535082351687591595740819937469081386462) stage50_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage50_2 : Nat.Prime 14498925647058413677285819692248076816863873971627 := by
  apply elementary_prime_step 8991923242818334859933040127797576764672839597423 (a := 0) (b := 14498925647058413677285819692248076816863873971626)
    (x := 2795926784130702437467678070773500713500073986669) (y := 6394321556235431845653523253596775435880334233260) (dinv := 7517961446622881166000054655239743534670156874177) stage50_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage50_1 : Nat.Prime 3252306488625668436464347287565335067322427762337794190794690481 := by
  apply elementary_prime_step 2225755762201807685763024399575304489839652084356896238521331578 (a := 0) (b := 1651558279492085338922429691342835932106978712056327932311614423)
    (x := 1476555742982703027973109081866535947630472052814959086465493424) (y := 2433674617005760476849518794530624769974236714044500580452677377) (dinv := 2464764032856137122226023829294733512184577388083011686858233680) stage50_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage50_0 : Nat.Prime 2840167705774046480858712270590480570610404353713803822775742139334623 := by
  apply elementary_prime_step 1580836270290501438260311608750853857449628050557382903191953665952340 (a := 1260925337575968079945100893858436719458421209778125256451782810215827) (b := 653955137643444976229943474316983390207704382370594019919126580157966)
    (x := 1364778994769009121666452404917934851191655930752105055934619969043388) (y := 1106808930882881244729318526560008129358596659565299696209479528738022) (dinv := 2808285011381661207712918813240110420795232826153215072491742808298230) stage50_1 <;> decide +kernel

def base51 : Rows := [
  (545938112831622971383788743,5,[2,272969056415811485691894371]),
  (272969056415811485691894371,6,[2,5,43,59,2441,12953,340294403201237]),
  (340294403201237,2,[2,2,11,7733963709119]),
  (7733963709119,13,[2,41,7351,12830449]),
  (12830449,13,[2,2,2,2,3,267301]),
  (267301,2,[2,2,3,3,3,3,3,5,5,11]),
  (7351,6,[2,3,5,5,7,7]),
  (12953,3,[2,2,2,1619]),
  (1619,2,[2,809]),
  (809,3,[2,2,2,101]),
  (2441,6,[2,2,2,5,61])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf51 : Nat.Prime 545938112831622971383788743 :=
  valid_sound base51 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage51_4 : Nat.Prime 314166550936213365331868182976246909 := by
  apply elementary_prime_step 42029918149935456161513532172642336 (a := 314166550936213365331865830116406397) (b := 314166550936213363941384485869827197)
    (x := 284164046358522897060590443976667544) (y := 15720189523265301859972383607888185) (dinv := 91093783219538178111172226604832753) leaf51 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage51_3 : Nat.Prime 5656390424038881954886849897791153056151001247773 := by
  apply elementary_prime_step 2737564688964644926294088047252195393568305393792 (a := 1) (b := 0)
    (x := 4930078424528431569475887351853711158207774001223) (y := 5031342894162471824117910234672982874320419987795) (dinv := 4242292818029161466165137423343364792113250935830) stage51_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage51_2 : Nat.Prime 1125480284623136536973610957348522245506453658053670851 := by
  apply elementary_prime_step 117153947158493928648349836644545186759899561135610930 (a := 0) (b := 1077545092008885488503003526792888014160068644918476120)
    (x := 246963526626087228163141036392351290351365951866112365) (y := 244045683861523571666619916200683937472824814233622932) (dinv := 240682459259176699740190618884021757387768925662675394) stage51_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage51_1 : Nat.Prime 7630991146981807102046124888327826575938908252715051643361389174871129759 := by
  apply elementary_prime_step 6060382346327985620007091231895474957349919584680902582331699509662859635 (a := 0) (b := 2831682360564601256068408559669421743388139919558220903383583395244611714)
    (x := 2767605602327687181311246867008151453988354581088058687060600123912149729) (y := 7293128040968780832142502781675034807768380750764368164579973658437966841) (dinv := 1945020907779617532882550535787620639503328633838393898791162590420929557) stage51_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage51_0 : Nat.Prime 13463502478677016249929739465696540448438503064479599563030011569069175818093492743 := by
  apply elementary_prime_step 9556998631936110274229661964025253141204384004164146126627240875711016376618584112 (a := 9541075701812584375147673534178595263129987147523777570650904986132168087977443821) (b := 8663264022337043461858123531889481036643765059745872209463413141784952181950792789)
    (x := 878935248466977605263399815407474239514238428996316079714182494872401631131975469) (y := 2713944046203661293735881804082830337288250079039942140510660081326765324820195922) (dinv := 12151090406608997725275853408891238598867571125344356888675083725117394166086803704) stage51_1 <;> decide +kernel

def base52 : Rows := [
  (20387747520378271725036853,2,[2,2,3,13,541,100613,2401006216976699]),
  (2401006216976699,2,[2,1200503108488349]),
  (1200503108488349,2,[2,2,7,2019587,21229643]),
  (21229643,2,[2,7,7,7,7,4421]),
  (4421,3,[2,2,5,13,17]),
  (2019587,2,[2,19,53147]),
  (53147,2,[2,26573]),
  (26573,2,[2,2,7,13,73]),
  (100613,2,[2,2,25153]),
  (25153,10,[2,2,2,2,2,2,3,131]),
  (541,2,[2,2,3,3,3,5])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf52 : Nat.Prime 20387747520378271725036853 :=
  valid_sound base52 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage52_5 : Nat.Prime 249602676874677100786999160214804925088533 := by
  apply elementary_prime_step 50309801473832341685988634261221864879605 (a := 0) (b := 66277469444053150488683844261863122573159)
    (x := 163759485378193003201251505333943092883049) (y := 64902315372877341634780738169836731603530) (dinv := 213973931525290861758559111382847925097342) leaf52 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage52_4 : Nat.Prime 1261991134278367421579136500573277496784466979 := by
  apply elementary_prime_step 606544388430473396911855978633713983907418518 (a := 1261991134278367421579136500573277496732799104) (b := 1261991134278367421579136500573277321010356229)
    (x := 556722053603680118693354469423869115404771262) (y := 617582458439094824174521162851269208903360010) (dinv := 223165992751623955831588672813698721313630243) stage52_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage52_3 : Nat.Prime 5648069307378227152353366350975134926390211073144928871 := by
  apply elementary_prime_step 42076507519809082639200891123159741553625126244096078 (a := 1804760926931971999965017118053160070588533119753363753) (b := 4467548913502618542240533125451719882723626602230188497)
    (x := 383497803401553109779459232949819142499735701892305743) (y := 1715315624586209716907612035813935122295288905510940455) (dinv := 2559599885203658410766190764409129777315543959845300806) stage52_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage52_2 : Nat.Prime 1395439262628870326552282997036896660469125024403622558634771634001 := by
  apply elementary_prime_step 1374751864653186784139308951972844942973319680533913581735180408042 (a := 0) (b := 1)
    (x := 1310263438193622490809559499009471423109770325624953609021511452448) (y := 441487665829402615323783253299138708808852450189362715074236624778) (dinv := 1343756326975949203346642886035530117488787060536821723129780092001) stage52_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage52_1 : Nat.Prime 1069114567262875675168755231827629975023482699734735683839502901708082535277 := by
  apply elementary_prime_step 930743018315575101573849632762131490925863040324783972937963947667988897968 (a := 0) (b := 371780100021007894499235389276312618683027731760219677721111091585165115070)
    (x := 815457728265054536098115389840647204997168236113317981597132817012598474415) (y := 741089755940688524410390801167852892146652138959156864964820518637783611721) (dinv := 889536949076538599211214659282178624566718974206426266173769559891466966582) stage52_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage52_0 : Nat.Prime 21688107290764790038754426395595965744305505433624069834793285242480984193453938087 := by
  apply elementary_prime_step 9187425479027819681677200382582313469730591298037231758672111614436411446692546477 (a := 10943854391180466082364275189254740701967851281621489200225298286541469162812223449) (b := 20263213429743660077026426357868218865876445060382093869352009684864177762684295949)
    (x := 10257028545666889592737633757346301178382324183706227119823359356876907766561580541) (y := 20898468983101468630156628168993775311980478919543285297926477502599515257000175305) (dinv := 11527208427675840693697753541691665481885831941003910850498840810950074778817570889) stage52_1 <;> decide +kernel

def base53 : Rows := [
  (11120502913886731793563,3,[2,3,3,19,449,44711,1619711246849]),
  (1619711246849,3,[2,2,2,2,2,2,2,2,2,367,1009,8543]),
  (8543,5,[2,4271]),
  (4271,7,[2,5,7,61]),
  (1009,11,[2,2,2,2,3,3,7]),
  (44711,7,[2,5,17,263])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf53 : Nat.Prime 11120502913886731793563 :=
  valid_sound base53 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage53_5 : Nat.Prime 55378996542089098283300596284163 := by
  apply elementary_prime_step 50096966996926084070378915077217 (a := 0) (b := 17493945408091697346341210970640)
    (x := 16718596850803595335653078641061) (y := 34470880237394110976012844949037) (dinv := 36854971009025237489627877769647) leaf53 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage53_4 : Nat.Prime 259932174553617432260437717310560641961 := by
  apply elementary_prime_step 189687001613579693793075256905913364499 (a := 0) (b := 106029782903469783962424082765993082365)
    (x := 232606454503624006674127990404339609260) (y := 224249712270450111649526226282690766334) (dinv := 112151872289631361486511001047674045806) stage53_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage53_3 : Nat.Prime 993936706955533499617804903150664662704083759 := by
  apply elementary_prime_step 324693724116045581648075043084810718987412617 (a := 993936706955533499617804903150662309844243247) (b := 993936706955533499617804901760180965597664047)
    (x := 89763950625500596387686885265602688442905256) (y := 506273897151272613376743554653203835241685455) (dinv := 426059836465331507047595924334056519203512008) stage53_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage53_2 : Nat.Prime 2655831703976214395951572072390064437479356655069546095178743 := by
  apply elementary_prime_step 1998496873992188852472029498316391390934647021684861095312063 (a := 2655831703976214395951572072390064437479356655067193235338231) (b := 1390483697106419712)
    (x := 1830379124436868877386619440238649815333615598104476109171074) (y := 852024305020810567519976654547341054518606430690650438154603) (dinv := 1933230024962182338689524626166457502919301633988752351813880) stage53_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage53_1 : Nat.Prime 18653931409967748007549765555747811873791077165529556937617603772407811209 := by
  apply elementary_prime_step 6013641938427579399111497966993620969654099183536615842738886930827270882 (a := 8396465368342613890992583591777848982430059109406344975573164943061834111) (b := 1017604211191557655717504300453574523459392129589134005705326678864532348)
    (x := 1376556968881055062185381762602126382778730329221887079184977649097419267) (y := 819320300026033697425353651274836864676575007907762053127092003687209260) (dinv := 6738700126982039200998340900384900064946213555944894533068541745132469558) stage53_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage53_0 : Nat.Prime 157782611915901401803897737306242805109993087715626214300035043814049589566781571917 := by
  apply elementary_prime_step 68225537719642788317215397311474202191670965375996849097559282341846853401501516752 (a := 2352859840512) (b := 51867678402501812821593919201714189550352512876680303993329203635868523919298407146)
    (x := 2336522002150079884920567444258497718123536332044108005815916664026933738103812730) (y := 129790010084388773883343896217181166230543451884395243927025439739530427373723661278) (dinv := 6661562292375062518799793977389414021687677123976813909154678254122954440795476941) stage53_1 <;> decide +kernel

def base54 : Rows := [
  (36049304776340227,2,[2,3,7,97,8848626601949]),
  (8848626601949,2,[2,2,7,480329,657929]),
  (657929,3,[2,2,2,82241]),
  (82241,3,[2,2,2,2,2,2,5,257]),
  (480329,3,[2,2,2,60041]),
  (60041,3,[2,2,2,5,19,79])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf54 : Nat.Prime 36049304776340227 :=
  valid_sound base54 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_6 : Nat.Prime 2943539876928603232684072861 := by
  apply elementary_prime_step 1556903492659893073803857608 (a := 0) (b := 267140246593627445664162753)
    (x := 1872887895256785043114521102) (y := 2748362038746948040168162019) (dinv := 1115321326751392829525788058) leaf54 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_5 : Nat.Prime 859081761092832063544004192801809027169 := by
  apply elementary_prime_step 436679606236103551004409221754405290149 (a := 834422802182357568139432300994481742440) (b := 0)
    (x := 372728752012864400951077798444803504354) (y := 143405878210677338265006423080927913968) (dinv := 447312800051575410319284599807942877990) stage54_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_4 : Nat.Prime 57832815788276315500089132708052645772463995047577 := by
  apply elementary_prime_step 7032703945962048050181266556785732620916670010456 (a := 1) (b := 0)
    (x := 9569529635831499989111336627005694836805064395691) (y := 25258207212987120866504826704763570449910441036442) (dinv := 43374611841207236625066849531039484329347996285683) stage54_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_3 : Nat.Prime 61005887830832462426448518089273755391774692663262525885933 := by
  apply elementary_prime_step 32540522559376508426635942871548193081680740071092629505778 (a := 38230261170319090675444161264118097243488314265042871729570) (b := 0)
    (x := 546891030514642582201199147417120574646482813687861170456) (y := 34390907705237232358796928360238754819224044916775209480243) (dinv := 40060509207996003882085299360666402006759424897891980875359) stage54_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_2 : Nat.Prime 5658723137524526717290085192406915139156420647895065828430887361 := by
  apply elementary_prime_step 5569421250121195613173704739253806935532034809498436339637909939 (a := 0) (b := 4205239220952230014952667556426449197669986368242161056300145226)
    (x := 4956044237321428933804340060103214205638852653002979736418175876) (y := 3404206074032775806719486782916530633355855333572710898947416459) (dinv := 2939125145729014770234093373117262898179328543125719025928706039) stage54_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_1 : Nat.Prime 183531861158685349171761737246174532701410594533621635337326445448306844358867094637 := by
  apply elementary_prime_step 73878990858002864696558011313402199040027182415296337967471868026639367140379023303 (a := 183531861158685349171761737246174532701410594533621635337326445448306844358815426762) (b := 183531861158685349171761737246174532701410594533621635337326445448306844183092983887)
    (x := 12625054440185460367446341095949751966353125964179726564035907449374010237564346152) (y := 182696438389537208504734262181881221507918261498382815861723795193310891376370677001) (dinv := 11104289706540861716096719383074558985521809081187102037437827873589488222222744881) stage54_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage54_0 : Nat.Prime 230129489232418426493236897668744631603943468762809127976791593718203103325858873710697030747097 := by
  apply elementary_prime_step 57496290057694718923602867668058059824204289545355643827139713818454435335006306362777250210515 (a := 58972089678237484438998083160663723092658524695286897686767923352566483411112524602320670218934) (b := 0)
    (x := 65513782511872244399072636516116275541754961198185922519049769054730794833989903571617707173875) (y := 79644903917588359600875965042790674976456196818981867443159747521200928213087414371258840339962) (dinv := 100321722196649842136868928044206385028807103207582839566703816020959930810151305704768347818815) stage54_1 <;> decide +kernel

-- Apply the same factor-list uniqueness argument as in the parent R1.
lemma certify (p : ℕ) (fs : List ℕ)
    (check : fs.prod = primorial p + 1 ∧ fs.Nodup ∧ primorial p + 1 ≠ 0)
    (pr : ∀ n ∈ fs, Nat.Prime n) :
    Squarefree (primorial p + 1) := by
  rw [Nat.squarefree_iff_nodup_primeFactorsList check.2.2]
  exact (Nat.primeFactorsList_unique check.1 pr).nodup_iff.mp check.2.1

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case229 : Squarefree (primorial 229 + 1) := by
  apply certify _ [126173, 495056820952423648923564303249326797, 305434043708697333924965376193237456156781510023511] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf12
  · exact stage38_0
  · exact stage44_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case233 : Squarefree (primorial 233 + 1) := by
  apply certify _ [5981, 32933, 35077871, 226523119, 2840167705774046480858712270590480570610404353713803822775742139334623] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf6
  · exact leaf9
  · exact leaf21
  · exact leaf22
  · exact stage50_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case239 : Squarefree (primorial 239 + 1) := by
  apply certify _ [313, 7174645079748110122986720794600650220537699, 473094590676495325683498520561997542595205386365913] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf2
  · exact stage40_0
  · exact stage45_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case241 : Squarefree (primorial 241 + 1) := by
  apply certify _ [3499, 23154953, 14209707448699806612680132420076872871953, 222401033703390757472499600738273084231948675841] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf4
  · exact leaf20
  · exact stage39_0
  · exact stage43_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case251 : Squarefree (primorial 251 + 1) := by
  apply certify _ [2963206058339377313, 21688107290764790038754426395595965744305505433624069834793285242480984193453938087] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl
  · exact leaf33
  · exact stage52_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case257 : Squarefree (primorial 257 + 1) := by
  apply certify _ [34259, 948293, 3733159, 335215943, 62633748760943, 6486192645863726521893797291785753514728160420630208237473285383] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl | rfl
  · exact leaf10
  · exact leaf15
  · exact leaf17
  · exact leaf23
  · exact leaf30
  · exact stage48_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case263 : Squarefree (primorial 263 + 1) := by
  apply certify _ [271, 19891019, 3957327431, 25098482428840021840888422712477, 8113282654295184016384291170580044761513684462631090637] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf0
  · exact leaf19
  · exact leaf25
  · exact stage36_0
  · exact stage47_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case269 : Squarefree (primorial 269 + 1) := by
  apply certify _ [17291, 805843, 531489841545151, 157782611915901401803897737306242805109993087715626214300035043814049589566781571917] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl
  · exact leaf8
  · exact leaf14
  · exact leaf31
  · exact stage53_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case271 : Squarefree (primorial 271 + 1) := by
  apply certify _ [15559, 3423571, 7683041, 57470069653, 13463502478677016249929739465696540448438503064479599563030011569069175818093492743] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf7
  · exact leaf16
  · exact leaf18
  · exact leaf26
  · exact stage51_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case277 : Squarefree (primorial 277 + 1) := by
  apply certify _ [243233, 18723894480431431244395492728567362363491163, 19259944724657631476770666783798472381845864907898574445238683029] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl
  · exact leaf13
  · exact stage41_0
  · exact stage49_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case281 : Squarefree (primorial 281 + 1) := by
  apply certify _ [62131, 154236286097, 2254306890769, 1983989029829662277517988545921869, 575086045827890563107604239334408940912577161981191633] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf11
  · exact leaf27
  · exact leaf28
  · exact stage37_0
  · exact stage46_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case283 : Squarefree (primorial 283 + 1) := by
  apply certify _ [307, 2111, 4931, 9484896326989, 230129489232418426493236897668744631603943468762809127976791593718203103325858873710697030747097] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf1
  · exact leaf3
  · exact leaf5
  · exact leaf29
  · exact stage54_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem case293 : Squarefree (primorial 293 + 1) := by
  apply certify _ [397773559, 287683675991534887, 10070764744578881500043, 212536532647480887561479147, 8344242574183898590808699510627731713353504227] (by decide +kernel)
  intro t ht
  simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
  rcases ht with rfl | rfl | rfl | rfl | rfl
  · exact leaf24
  · exact leaf32
  · exact leaf34
  · exact leaf35
  · exact stage42_0

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem complete :
    ∀ p : Fin 301, 227 < p.val → p.val.Prime → p.val ∈ ([229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem upper (p : ℕ) (hu : p ≤ 300) (hp : p.Prime) (hl : 227 < p) :
    Squarefree (primorial p + 1) := by
  have hm : p ∈ ([229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293] : List ℕ) := complete ⟨p,by omega⟩ hl hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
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

end UpperNeighbors

theorem OMA.solution : OMA.R_oeis_a067874_R1_H2_R1_H3_R1.H1 := by
  intro p q k hu hp hl hq _ _ _ _ _ eq
  apply Nat.squarefree_iff_prime_squarefree.mp (UpperNeighbors.upper p hu hp hl) q hq
  exact ⟨k,eq.symm⟩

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
