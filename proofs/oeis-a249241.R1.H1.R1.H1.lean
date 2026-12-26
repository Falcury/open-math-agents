import OMAReductions.R_oeis_a249241_R1_H1_R1
import Mathlib

-- Step oeis-a249241.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a249241.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ n : ℕ, 7 ≤ n → n ≤ 53 → n ≤ 100 →     (¬ ∃ p : ℕ, p.Prime ∧ x n + 1 < p ∧ p < x n + (prime n / 2 + 1) ^ 2) →     (a n).Prime

/-!
# Exact offsets in OEIS A249241, 7 through 53

We prove the stronger unconditional conclusion and calculate every term.
PARI/GP 2.17.0 supplied elliptic curve primality certificates. After
multiplying the point by the cofactor, scale the coordinates to be equal
and store only the adjusted coefficient a and one coordinate. The kernel
reconstructs b, checks the prime suborders and verifies all inverse guesses.
Lucas certificates handle the small terminal primes. A gcd sieve followed
by base-two Fermat witnesses excludes all smaller eligible offsets.
The certificate code builds on my contribution in PR #376840.
The nth-prime computation follows @vmancier in oeis-a249241.R1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a249241.R1.lean
-- Credit: @vmancier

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

namespace Offset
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



/-- The order-q point has been scaled to (x,x) on a short curve.
Reconstruct its constant term. Inverse guesses are verified by replay
or multiplication, so their generation assumes nothing about primality. -/
def invGuess (n t : ℕ) := power n (t%n) 320 (n-2)
def coeff (n a x : ℕ) := modSub n (x*x) (x*x*x + a*x)
def disc (n a x : ℕ) := 4*a*a*a + 27*coeff n a x*coeff n a x
def check (n q a x : ℕ) : Bool :=
  let b := coeff n a x
  let d := disc n a x
  let hint := invGuess n (Hints.denominators n a q x x).prod
  decide (3 < n) && decide (n%6 = 1 ∨ n%6 = 5) && onCurve n a b x x &&
    (d * invGuess n d % n == 1) && decide (2*n.sqrt+1 < q) &&
    replayDone n a b q (.affine x x) (Hints.batch n a q x x hint)

lemma check_ok {n q a x : ℕ} (h : check n q a x = true) (hp : q.Prime) : n.Prime := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨h3,hm⟩,hc⟩,hd⟩,hs⟩,hr⟩ := h
  exact elementary_prime_step _ hp h3 hm hc hd hs hr

/-- Store the signed trace correction instead of repeating an entire prime. -/
def child (n s z : ℕ) : ℕ :=
  (if z%2 = 0 then n - z/2 else n + z/2) / s

abbrev Chain := List (ℕ × ℕ × ℕ × ℕ)

def chain (r : ℕ) : ℕ → Chain → Bool
  | n, [] => n == r
  | n, (s,z,a,x)::l =>
    let q := child n s z
    check n q a x && chain r q l

lemma sound {r : ℕ} (hp : r.Prime) (n : ℕ) (l : Chain)
    (h : chain r n l = true) : n.Prime := by
  induction l generalizing n with
  | nil =>
    simp only [chain, beq_iff_eq] at h
    exact h.symm ▸ hp
  | cons u l ih =>
    obtain ⟨s,z,a,x⟩ := u
    simp only [chain, Bool.and_eq_true] at h
    exact check_ok h.1 (ih _ h.2)

open OMA.S_oeis_a249241
open OMA.S_oeis_a249241

/-- Sieve by a fixed small-prime product and then Fermat base two.
Only the implication from prime to passing the test is used. -/
def sieve (p : ℕ) : Bool :=
  let g := p.gcd 19590340644999083431262508198206381046123972390589368223882605328968666316379870661851951648789482321596229559115436019149189529725215266728292282990852649023362731392404017939142010958261393634959471483757196721672243410067118516227661133135192488848989914892157188308679896875137439519338903968094905549750386407106033836586660683539201011635917900039904495065203299749542985993134669814805318474080581207891125910
  (g == 1 || g == p) && passes p 2 320 (p-1)

lemma sieve_prime {p : ℕ} (h : p.Prime) (h2 : 2 < p) (hbig : p < 16^320) :
    sieve p = true := by
  simp only [sieve, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq]
  refine ⟨(Nat.dvd_prime h).mp (Nat.gcd_dvd_left _ _), ?_⟩
  apply (passes_iff _ _ _ _ (by omega)).mpr
  letI : Fact p.Prime := ⟨h⟩
  have hn : (↑(2:ℕ) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) h2
  exact ZMod.pow_card_sub_one_eq_one hn

def clearGap (v : ℕ) : ℕ → Bool
  | 0 => true
  | k+1 => !sieve (v+k+2) && clearGap v k

lemma clear_sound {v k p : ℕ} (hg : clearGap v k = true) (hp : p.Prime)
    (lo : v+1 < p) (hb : 2 < p) (hi : p < 16^320) :
    v+k+2 ≤ p := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [clearGap,Bool.and_eq_true] at hg
    have := ih hg.2
    have hn : p ≠ v+k+2 := by
      intro e
      have hh := hg.1
      rw [← e,sieve_prime hp hb hi] at hh
      contradiction
    omega

lemma identify {n m v d r : ℕ} (hm : m.Prime) (cnt : Nat.count Nat.Prime m = n-1)
    (hv : m.factorial / primorial m = v) (hv0 : 0 < v) (hd : 2 ≤ d)
    (size : r < 16^320) (hr : r = v + d) (hp : r.Prime) (ok : clearGap v (d-2) = true) :
    a n = d := by
  have hxn : x n = v := by
    unfold x prime
    rw [← cnt, Nat.nth_count hm]
    exact hv
  unfold a
  rw [hxn]
  let S := {q : ℕ | q.Prime ∧ v + 1 < q}
  have mem : r ∈ S := ⟨hp,by omega⟩
  have hu : sInf S ≤ r := Nat.sInf_le mem
  have hm' : sInf S ∈ S := Nat.sInf_mem ⟨r,mem⟩
  obtain ⟨hprime,hlo⟩ := hm'
  have := clear_sound ok hprime hlo (by omega) (by omega)
  change sInf S - v = d
  omega

def l7 : Rows := [(696729629,2,[2,2,7,7,1789,1987]),(1987,2,[2,3,331]),(1789,6,[2,2,3,149])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime7 : Nat.Prime 696729629 := (valid_sound l7 (by decide +kernel) 696729629 (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact7 : a 7 = 29 := by
  apply identify (m := 17) (v := 696729600) _ _ _ _ _ _ _ prime7 <;> decide +kernel
def l8 : Rows := [(12541132817,3,[2,2,2,2,6983,112247]),(112247,5,[2,56123]),(56123,2,[2,11,2551]),(2551,6,[2,3,5,5,17]),(6983,5,[2,3491]),(3491,2,[2,5,349])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime8 : Nat.Prime 12541132817 := (valid_sound l8 (by decide +kernel) 12541132817 (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact8 : a 8 = 17 := by
  apply identify (m := 19) (v := 12541132800) _ _ _ _ _ _ _ prime8 <;> decide +kernel
def l9 : Rows := [(115880067072017,3,[2,2,2,2,13,17,59,127,4373617]),(4373617,7,[2,2,2,2,3,13,43,163])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime9 : Nat.Prime 115880067072017 := (valid_sound l9 (by decide +kernel) 115880067072017 (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact9 : a 9 = 17 := by
  apply identify (m := 23) (v := 115880067072000) _ _ _ _ _ _ _ prime9 <;> decide +kernel
def l10 : Rows := [(1366643159020339200397,7,[2,2,3,3,11,41,163,90901,5680935047]),(5680935047,5,[2,2087,1361029]),(1361029,2,[2,2,3,29,3911]),(3911,13,[2,5,17,23]),(2087,5,[2,7,149]),(90901,2,[2,2,3,3,5,5,101])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime10 : Nat.Prime 1366643159020339200397 := (valid_sound l10 (by decide +kernel) 1366643159020339200397 (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact10 : a 10 = 397 := by
  apply identify (m := 29) (v := 1366643159020339200000) _ _ _ _ _ _ _ prime10 <;> decide +kernel
def l11 : Rows := [(40999294770610176000047,5,[2,17,6131,7333,26821586837753]),(26821586837753,3,[2,2,2,7,53,15031,601219]),(601219,2,[2,3,3,127,263]),(15031,3,[2,3,3,5,167]),(7333,6,[2,2,3,13,47]),(6131,2,[2,5,613]),(613,2,[2,2,3,3,17])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime11 : Nat.Prime 40999294770610176000047 := (valid_sound l11 (by decide +kernel) 40999294770610176000047 (by decide +kernel))
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact11 : a 11 = 47 := by
  apply identify (m := 31) (v := 40999294770610176000000) _ _ _ _ _ _ _ prime11 <;> decide +kernel
def l12 : Rows := [(631337064719648059,2,[2,3,3,3,509,557,41237710879]),(41237710879,3,[2,3,7,13,31,2436353]),(2436353,3,[2,2,2,2,2,2,2,2,31,307]),(557,2,[2,2,139]),(509,2,[2,2,127])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime12 : Nat.Prime 1854768736099424576471040000067 :=
  sound (valid_sound l12 (by decide +kernel) 631337064719648059 (by decide +kernel)) _ [(1132,4844985386984131,0,502567823964085397929872211143),
(2595267052,102361773084366,0,1185743631959992896240347432)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact12 : a 12 = 67 := by
  apply identify (m := 37) (v := 1854768736099424576471040000000) _ _ _ _ _ _ _ prime12 <;> decide +kernel
def l13 : Rows := [(2917545815829409176319,6,[2,3,59743,8139156653860171]),(8139156653860171,2,[2,3,5,23,389,50227,603731]),(603731,2,[2,5,60373]),(60373,2,[2,2,3,3,3,13,43]),(50227,2,[2,3,11,761]),(761,6,[2,2,2,5,19]),(59743,3,[2,3,3,3319]),(3319,6,[2,3,7,79])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime13 : Nat.Prime 109950690675973888893203251200000023 :=
  sound (valid_sound l13 (by decide +kernel) 2917545815829409176319 (by decide +kernel)) _ [(2277,1131386625371107360,67904328936239379677401140621712682,14141134173547378026393304568805117),
(18,27791306466326415,16893911921344017304849683035175,35892542215238763649100622628557),
(919485196,1747642012811575,0,1608337462670434538654263127553)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact13 : a 13 = 23 := by
  apply identify (m := 41) (v := 109950690675973888893203251200000000) _ _ _ _ _ _ _ prime13 <;> decide +kernel
def l14 : Rows := [(16863664722329851,2,[2,3,5,5,389,289008821291]),(289008821291,2,[2,5,7,7,79,191,39089]),(39089,3,[2,2,2,2,7,349])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime14 : Nat.Prime 4617929008390903333514536550400000041 :=
  sound (valid_sound l14 (by decide +kernel) 16863664722329851 (by decide +kernel)) _ [(50,443681074566532782,1068181866441958213781138779363786393,563708367579387310619509987328757736),
(2296366473,585844537327574693,0,81638080701265895364946122131303231),
(2384976429,14827064291753,0,39128775865432123864960924)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact14 : a 14 = 41 := by
  apply identify (m := 43) (v := 4617929008390903333514536550400000000) _ _ _ _ _ _ _ prime14 <;> decide +kernel
def l15 : Rows := [(31699491174153353,3,[2,2,2,11,59,6105448993481]),(6105448993481,3,[2,2,2,5,17,8978601461]),(8978601461,2,[2,2,5,1831,245183]),(245183,5,[2,7,83,211]),(1831,3,[2,3,5,61])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime15 : Nat.Prime 420600974084243475616503989010432000000031 :=
  sound (valid_sound l15 (by decide +kernel) 31699491174153353 (by decide +kernel)) _ [(700,2417413919402721306139,0,255698136788703771774658876121225832162122),
(38224119437,66326448031821606121,413664669917037873011283053552657753018,337738478225089005572306966834317694733),
(495886692170,111555544013243,14532256346915224345873910133,12563801702596064746884315135)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact15 : a 15 = 31 := by
  apply identify (m := 47) (v := 420600974084243475616503989010432000000000) _ _ _ _ _ _ _ prime15 <;> decide +kernel
def l16 : Rows := [(44535739156924698307,7,[2,3,3,3,13,59,5074187,211910791]),(211910791,3,[2,3,5,7,7,13,13,853]),(853,2,[2,2,3,71]),(5074187,2,[2,13,195161]),(195161,3,[2,2,2,5,7,17,41])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime16 : Nat.Prime 131175012912718250806592304873426282086400000000157 :=
  sound (valid_sound l16 (by decide +kernel) 44535739156924698307 (by decide +kernel)) _ [(953010,44357170660821632331424934,56433981575504466584653388967160660809226728744398,68228218842698456122704890003908137478821035768132),
(765640,1139664485210342393783,112877236899565168062063812943550309382298981,106891129142955760570169310092541527796015800),
(23356835472,27600230721880383407,0,20272489428355751268649922090073236772),
(172824925,272056912164372,0,3180893583927871412179838295)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact16 : a 16 = 157 := by
  apply identify (m := 53) (v := 131175012912718250806592304873426282086400000000000) _ _ _ _ _ _ _ prime16 <;> decide +kernel
def l17 : Rows := [(13524547489048885561,7,[2,2,2,3,5,113027,997147251619]),(997147251619,3,[2,3,7,1723,13779223]),(13779223,3,[2,3,149,15413]),(15413,2,[2,2,3853]),(3853,2,[2,2,3,3,107]),(1723,3,[2,3,7,41]),(113027,2,[2,31,1823]),(1823,5,[2,911]),(911,17,[2,5,7,13])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime17 : Nat.Prime 72127095056108748061547940676488545036232818688000000000409 :=
  sound (valid_sound l17 (by decide +kernel) 13524547489048885561 (by decide +kernel)) _ [(293904,6016174798171742595110306927,0,1501206828548740327893365555475501936223400477022832328689),
(654628,597192864487088079237163938,0,38518515525822934694696769761019388701558218155850559),
(16184358920595127,2317267605722644892807532,0,329818428943173020605318854362777101513617457717),
(1712695366468,5344663230999246,0,22150394875281547380586450679815)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact17 : a 17 = 409 := by
  apply identify (m := 59) (v := 72127095056108748061547940676488545036232818688000000000000) _ _ _ _ _ _ _ prime17 <;> decide +kernel
def l18 : Rows := [(7656938929972602883,2,[2,3,3,31,547,108571,231057367]),(231057367,6,[2,3,19,2026819]),(2026819,3,[2,3,3,112601]),(112601,3,[2,2,2,5,5,563]),(563,2,[2,281]),(108571,3,[2,3,5,7,11,47]),(547,2,[2,3,7,13])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime18 : Nat.Prime 4327625703366524883692876440589312702173969121280000000000031 :=
  sound (valid_sound l18 (by decide +kernel) 7656938929972602883 (by decide +kernel)) _ [(633864975721,8202047590262513892877439566081,0,1875696500603370375602911200867125946518840910159244172596693),
(192658560,7901557307376796761671822,796726436989243079482684978149544459554489964343,734095530102547170621009835521517102011200525280),
(117651549882736,422996604959446813231,0,30073168686741688669372746825784497971898),
(39337956,60325854631502,0,47606652692351577356509003)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact18 : a 18 = 31 := by
  apply identify (m := 61) (v := 4327625703366524883692876440589312702173969121280000000000000) _ _ _ _ _ _ _ prime18 <;> decide +kernel
def l19 : Rows := [(98900168009035379690359,3,[2,3,3,89689,61261177828716379]),(61261177828716379,10,[2,3,3,19,179126250961159]),(179126250961159,6,[2,3,3,3,127,14669,1780579]),(1780579,3,[2,3,3,31,3191]),(3191,11,[2,5,11,29]),(14669,2,[2,2,19,193]),(89689,7,[2,2,2,3,37,101])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime19 : Nat.Prime 4641081518632318859492593303493155822657704661332315340800000000000151 :=
  sound (valid_sound l19 (by decide +kernel) 98900168009035379690359 (by decide +kernel)) _ [(9268,250275514146294286230436913682145830,0,3772536493547289348228503372639213837247550921614007913531503582395968),
(42220124843807174749,2296660482833458295514852435088093,0,11947755634412124708730799484596137024938033980990887451636340029),
(6314607,213868933750827394591073,0,3489330886452579194035224222267689336023651100),
(18991982539284499,147344291499277392265,0,54663976970626890500257636591278781632)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact19 : a 19 = 151 := by
  apply identify (m := 67) (v := 4641081518632318859492593303493155822657704661332315340800000000000000) _ _ _ _ _ _ _ prime19 <;> decide +kernel
def l20 : Rows := [(6397651291193019625694569,29,[2,2,2,3,266568803799709151070607]),(266568803799709151070607,3,[2,3,1087,142049,287733446623027]),(287733446623027,2,[2,3,3,17,940305381121]),(940305381121,19,[2,2,2,2,2,2,2,2,3,3,5,7,2129,5477]),(5477,2,[2,2,37,37]),(2129,3,[2,2,2,2,7,19]),(142049,3,[2,2,2,2,2,23,193]),(1087,3,[2,3,181])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime20 : Nat.Prime 1524316813979598806211747344599292098393696518967985650532352000000000000109 :=
  sound (valid_sound l20 (by decide +kernel) 6397651291193019625694569 (by decide +kernel)) _ [(828751510056001,18091158188285012800134609913227236317,0,362403423886654158539631278487192232915767153663436074029154494490445843497),
(216571703826076,4723509357540175455121445498515,0,668807661100850620615529018829743306466625125020813460906083),
(920493,172898080111948580736125,0,2249412382624272131227178643417221392535028681),
(1442142378419407,375023053805136352788,0,2863304920094839119061593794276642457680)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact20 : a 20 = 109 := by
  apply identify (m := 71) (v := 1524316813979598806211747344599292098393696518967985650532352000000000000000) _ _ _ _ _ _ _ prime20 <;> decide +kernel
def l21 : Rows := [(12458806171897887379429,7,[2,2,3,23,23,241,2749,57373,51634523]),(51634523,2,[2,25817261]),(25817261,2,[2,2,5,7,184409]),(184409,15,[2,2,2,7,37,89]),(57373,2,[2,2,3,7,683]),(683,5,[2,11,31]),(2749,6,[2,2,3,229])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime21 : Nat.Prime 109750810606531114047245808811149031084346149365694966838329344000000000000199 :=
  sound (valid_sound l21 (by decide +kernel) 12458806171897887379429 (by decide +kernel)) _ [(3,188082281844582937901239047405823470929,0,87320429715714415342046714838906651508547107632263051358104413768560098625523),
(13900825,757328203832533162431952332123598660392,0,4640959246536267294498966158300393613295706636264801533031224695239057380293),
(3,199874445448872813736882581509086520,0,1342199147948042721050270023738944909562260253333646468134221784691612),
(4660,87958591895744071605467390166959083,13555742958513390961884509028753980420034123065843145428613617639316,403454988228487878675415224972561881394860437936164775015642905112246),
(15023556,1158884121680622669111036288249482,155654585632464082453717249241910661338367655176853160666945380593,172021799485048530587030018367544423765388645513750790992284996943),
(6717,389464358277555999255745900661,0,6945095796838147853007481784630915829099827616105227292949),
(4187,3686793652641705906644517369,588220490116331316579689898958757591259991546276111873,173441810213737200128953868629193370861480003488953060),
(3153300528,49390314041034715883069711,0,23609733527940986829643498340397335122006135361590),
(292,1496313327113964804835,0,222461164999498221256646339573138824810),
(29811,43742459814596240105,0,101264628365365598897238718192902026949),
(63,348533798982257525,0,5724727757810196450797128820468259),
(20679781552,56824643164992378,0,133746440631945028433121791788284)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact21 : a 21 = 199 := by
  apply identify (m := 73) (v := 109750810606531114047245808811149031084346149365694966838329344000000000000000) _ _ _ _ _ _ _ prime21 <;> decide +kernel
def l22 : Rows := [(5125271943152203363,2,[2,3,3,13,75479,290184972667]),(290184972667,3,[2,3,23,797,2638381]),(2638381,6,[2,2,3,5,43973]),(43973,2,[2,2,10993]),(10993,7,[2,2,2,2,3,229]),(797,2,[2,2,199]),(75479,19,[2,13,2903]),(2903,5,[2,1451]),(1451,2,[2,5,5,29])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime22 : Nat.Prime 278035108834491952374200462632195223836131498049515522896518347698995200000000000000191 :=
  sound (valid_sound l22 (by decide +kernel) 5125271943152203363 (by decide +kernel)) _ [(68989988,64077261457548820674402338376532067220743574,130002420851444675736377066205673729491461008831364872288354343492649295391630790072540,28326254741598086844077891588991105853242165323398987358176202883556405416953063120353),
(727,7460433896814851601005347854946426034857,0,698676690126415724213151694899469612042689792361252682489272223364483707165231),
(195011,241766129833929926166615504198382046872,1881643773104880822949334439738428601832434581180130551265050533681167229304,1870359018475166374903860251499603333963267729230939020997498097821896461435),
(9327,532580624302879516283211434160912713,0,25273094645806990375829039364929332828350055742713985406453738933647683),
(32,6676234378634976892609435337043574,2764607612990479628304190376317702047071694798356715962288120473876,1794429863437328267441393558572883676455720962934149517592202851676),
(1471312036,991225017088964573715394128734911,0,77518305028727868954563824330609008987040249181674047377164732564),
(846227400525,26980451108734818111176033432,21023586026392060906171881478460666974851914401282177343,62820406268823138781078283158566193966856004089162078580),
(671154,26197902292326121105546,73641728890375517650756375674395053641187610,36749761220364445520853952468210921178634639),
(18,42559570536016256151,25859140863454396046185572649214131360,22501007441964456317235266039857183044),
(2720547711,1459631876971832273,0,1156678487648032832515706776924445118),
(454117539,106565028480329,0,2152145239381974573246660047)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact22 : a 22 = 191 := by
  apply identify (m := 79) (v := 278035108834491952374200462632195223836131498049515522896518347698995200000000000000000) _ _ _ _ _ _ _ prime22 <;> decide +kernel
def l23 : Rows := [(680888642514553882574917,5,[2,2,3,17,3337689424090950404779]),(3337689424090950404779,2,[2,3,4348523,127924256277781]),(127924256277781,2,[2,2,3,5,1669,1277454127]),(1277454127,3,[2,3,13,16377617]),(16377617,3,[2,2,2,2,1023601]),(1023601,7,[2,2,2,2,3,5,5,853]),(853,2,[2,2,3,71]),(1669,2,[2,2,3,139]),(4348523,2,[2,2174261]),(2174261,10,[2,2,5,11,9883]),(9883,2,[2,3,3,3,3,61])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime23 : Nat.Prime 147736735430295643813555157824243254137566832803590568246293989233338089472000000000000000131 :=
  sound (valid_sound l23 (by decide +kernel) 680888642514553882574917 (by decide +kernel)) _ [(504010,34494450060415797693309663989593029540940330879,112489777204826077896846095598448781841178009832746450381940438289176633486196502764275630616,109149395822223793789498970434937649073781531874039179144980001595350977794440514929437981711),
(24818,9147165516200722458833555597863943833807062,59640350725771275967221691289007647923829416495943279495436428258404037241195812278390,108674571704494252400005434614438035876077952558108644845934060120276718807475995077202),
(21,199515160077255943540340631848990051021285,0,7656884611888247436339011476955069272390403260335966813543493660863492147062332651),
(531657562527,92212375867184060317340087690501551701905,0,366827267441137979982552248100135606426191094506239380321715990165259539431489324),
(194378,104776708545779465480881739255885731,368242384482065260297716821409614727421588049442339120758041148527096,739371605542641254849378979791977544235091254822742265341940581100398),
(60253100212736,294791892798741111822621729338047,2651332498371118479632687046507068376227878041525328081841449288,2838666939769489819239937098930728182396716696105180709643887352),
(91874979,28659190542533915255753564,0,68169674995288695989699568082081125336545080344725),
(325237923088,3862987011860678709967,0,509557119671820690794975385184846916010925),
(4439461,6304052402031721,0,2478763305381742956672934504371)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact23 : a 23 = 131 := by
  apply identify (m := 83) (v := 147736735430295643813555157824243254137566832803590568246293989233338089472000000000000000000) _ _ _ _ _ _ _ prime23 <;> decide +kernel
def l24 : Rows := [(421370852879536913029,2,[2,2,3,13,19,3911,2124869,17106703]),(17106703,5,[2,3,313,9109]),(9109,10,[2,2,3,3,11,23]),(2124869,2,[2,2,163,3259]),(3259,3,[2,3,3,181]),(3911,13,[2,5,17,23])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u24_1 : Nat.Prime 158248291346624539255855971253 :=
  sound (valid_sound l24 (by decide +kernel) 421370852879536913029 (by decide +kernel)) _ [(375555856,22000695353143,0,158152002611519145898991446749)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime24 : Nat.Prime 694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000061 :=
  sound u24_1 _ [(819,1351943947356155729896506863250528625567990066022201,0,503811473055896887107010331686414415010545068768368321602677851474290157351449790576140830876567970264),
(84,108802927134506673661705286478635460906730776578174,0,126817237598366684063733949615432816299047906303543594245024843599315324775633259307327808961814019),
(310819473,4340931861254385147830467263531463847716285192364,0,3853071449429803215108596435042869706102890977537807954324653677444223766429750783490571949662553),
(3469510597,299916608490740706484950213865509153046919460,0,12051237236763938532953881704639999433025146419412979510838299060415697046309488795343518),
(2956720647808809,6910264909066507005055144096780828227305,0,5848180275320040206643541820743757089651217764851389496708132276333037609627096),
(28,159657138604776113147064555678018,0,1185274880169575948808988587525380360943085695018664943046640305),
(68943,35143131886172100334254617542736,0,62538975087144115634602578556083895859956383305898294707779402),
(134270137,52262489674540117897464594816,0,656956960800943257643314031499743585637099046843483712677),
(3099,13443713665027298915987837,0,11796214541121677253542904937773067630340081560895),
(6228701451084,235403796978908170211534,0,2017496004462345895350693501523734799040158597),
(3999,100619914633960097,0,140741760454231366146073616002165)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact24 : a 24 = 61 := by
  apply identify (m := 89) (v := 694523725020825051446420532149209597411955055040671457338706588955510775037065953280000000000000000000) _ _ _ _ _ _ _ prime24 <;> decide +kernel
def l25 : Rows := [(16155394635696512601082207,3,[2,3,320270161,8407170259661141]),(8407170259661141,3,[2,2,5,11,43,888707215609]),(888707215609,17,[2,2,2,3,9781,3785857]),(3785857,5,[2,2,2,2,2,2,2,3,9859]),(9859,2,[2,3,31,53]),(9781,6,[2,2,3,5,163]),(320270161,11,[2,2,2,2,3,5,7,379,503]),(503,5,[2,251])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u25_1 : Nat.Prime 351343169632815340933757237481694924421825404044500369666225742113 :=
  sound (valid_sound l25 (by decide +kernel) 16155394635696512601082207 (by decide +kernel)) _ [(88,1168715835745930536964123049620082,208930264910976729658075850388985752518415764650830983001184306967,69737243456948359025473060754042056216362099978790376871201342004),
(4674649,136979799605828025815761517507389,0,1618746319039565609577379559866644729771551799011361093480006768),
(22041654961,114493790371589081071074792156,0,57612710099164640990374177307168536337605522169377878203),
(63391904670396,773942280076359817308902,0,496280293693619192498403131923364226438435154),
(37835917,98035873903100173,0,338505828131781879427915790101827)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime25 : Nat.Prime 41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000103 :=
  sound u25_1 _ [(125147,25750510449650310154135256577287481307891029373122119245077,32421204251449642116698925256880784001662994037062446289964927501076827266969658214545323695615404664094101454913301,30303308398509111896822590103072846989762509626030310510693783407007803613885673790071372056157323092294063157807024),
(1824875,42234008125480840952723150920980536486673494626410217045,53479568287263390474588709607430282127257759801676611889900215411644699761543090818737940600142277033333564849,238627782130738365047338801322010984811954167195039242725157685638624504740969867404096908132561049438002881425),
(5224,43880011721270672027455245829353452603930107491844771,131426992323196174995645049986917997694625934838849544969307122227461153748921848639118598259422796614814,125724684745134883418431012865930719567819271907532628428736750189254065318165945198471206373359696969047),
(26608933947851816,339498950463883802208347335098686742934669131370619,6962812091557815762854108375558912526623895618628720213858648593928080263677632901885643187695861313,34239261522437871322474281751027265586522320222694564697552627105822176681607565955776915301730421316),
(14170,4039186722166612121996612309293829831734766,809435010688290920188040140066685784538959739228760463778783737426472620342750044799,888495697629694728039288890292808852742855980465976393143670344200786061928676795486),
(3934416,10849682451438857920802863759324625492831,0,47543915105076877342616064414993838527462336458474531440075659158610222355422887),
(1491029,10246908926941927832284810079951884164,19069015036085281566075818228006834776494239327361732991554350149575517463,17622765664287960380176232109570643474655710937701299708151146283310187562),
(45,9159326901250843069699164462989392,15019299795612109857841519182851628009572888768420163437741320248411,1279686152053274346855942019080382645589827844226897313319268009540)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact25 : a 25 = 103 := by
  apply identify (m := 97) (v := 41721936280667021214842775197740704647938666856859336935449248035545074425279071887258996965376000000000000000000000) _ _ _ _ _ _ _ prime25 <;> decide +kernel
def l26 : Rows := [(14452339688304172210654001,3,[2,2,2,2,5,5,5,7,127,6827,1190629122827509]),(1190629122827509,10,[2,2,3,3,7,7,13,19,23,101,269,4373]),(4373,2,[2,2,1093]),(1093,5,[2,2,3,7,13]),(6827,2,[2,3413]),(3413,2,[2,2,853]),(853,2,[2,2,3,71])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u26_1 : Nat.Prime 51282613194644320383210268231820600105692609467271188199506935637187001921027911831 :=
  sound (valid_sound l26 (by decide +kernel) 14452339688304172210654001 (by decide +kernel)) _ [(1478428,451828939070493153111663583100976178735915,0,45431184162145954298361461833067675130458506718199278724968395487708738401184269121),
(88752,171165852651896315683213143370032607655,0,11174062903184218277122233210879295666731470601194608649911721978086066838903),
(1127536297456,719309034198872242391447537615982727,0,83057703896456882457308925826313315882444680412909443042285181142841915),
(15497,1505206175314510921107798516921,177697753071742536680805779579189623021404834968058346446271,235210057575298046856187142247671499593464698211301158644355),
(7189200,15150827910307386703002567842,21740283702655336393927888837166835745612790033388927266,2697117364687584216312148162054260812479771727820346541),
(5831041450,452457409318938869989459,2614114682579061281516779087174313895793381822475,585924004938113177785460845470035437149130722011),
(127306565642,59071621107886753214,262085830389649724316002788483153040596,375401484623906713548939569759118168478),
(290,257231912645174,1203253901679060576894980304,1484797394516606314607934566)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime26 : Nat.Prime 40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000547 :=
  sound u26_1 _ [(784,15465910564722739810883847322917654146961908750927446784705755,28442304116199538263743251302590805017066276549217239517631588389283526057294106917792569476911369599533322956622574508068,28174983902858738624373013516283558866607167641297763182992905992037515685421975565149160986084476734495042955654908224291),
(618146677011,810727173461122185789786333330722388451723534868071620323477,0,13589628970025625849777320521661794161935410313420123885427888178436330367893682016149801899807983821414669660930190805),
(10584,1148989254294978618907377338953888428108265949226366287,40813653780498876560961046869372668429065096808910924458240180422751941863442070070938366987191679521410888,43682817597420590720485860990144805062799999107816565927212185213259754693924465983380504116787209305526255),
(7,1343357461250680601626195037604201126304045213994928,0,4936482291143107383677271447704540839037412801848042644505420876052518203610725610342514906830395156792),
(1227327349,2376639727967754454228275905296051740671296080968101,0,499755439498361107621248840909644171313669988065481863689319095628356671426425824750614900878505875091),
(131704552,84557148320720539239220111917484646953155011770,738074755976329318662742125699895006407346847979497292218543390474955068311077712684477702362,755967064353024768125649234620099472717975697851066359840570267462984940954956384230493906194),
(136,10047393927336084313445323229141474261567306,3182344348253092949746811724434574816729804078241257559153050996286255736585130395813,3029146363631209709447464889301275924909484914931331159258710453199865750647697726554)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact26 : a 26 = 547 := by
  apply identify (m := 101) (v := 40478622579503143982640460496848031649430094584524928694772860444085831207405755545018678855807795200000000000000000000000) _ _ _ _ _ _ _ prime26 <;> decide +kernel
def l27 : Rows := [(3272302275484856700541801,7,[2,2,2,3,5,5,53,73,85022569,16579415323]),(16579415323,2,[2,3,3,37,24894017]),(24894017,3,[2,2,2,2,2,2,7,181,307]),(85022569,13,[2,2,2,3,3,3,19,20717]),(20717,2,[2,2,5179]),(5179,2,[2,3,863]),(863,5,[2,431])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u27_1 : Nat.Prime 14799912055889643823479768200477052530424485735341355468188522147 :=
  sound (valid_sound l27 (by decide +kernel) 3272302275484856700541801 (by decide +kernel)) _ [(7248009064372041,168497534769642776923422436032620,0,5756086673155693510009126776672206794827482722388619101582409565),
(99834731497893,1224874928364978362926325,0,1854577628837777765937350345711373878475866529307),
(6250364409,147865144271285348,0,8473625926708507203547759816508782)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime27 : Nat.Prime 4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000179 :=
  sound u27_1 _ [(4634601,219000323729306119104169038078294062456892633691506686863684540,1575965249923408002198084568980787364766851668102664077973812237346466835643717985911808314469464877295471298670298368745705,3866439147403075177018459636861836961191645305194664374831646795179191765941410144062543753991720279079098024760266629268135),
(43289328,115915824818654818961633199115709757871112652506529613519802,0,823966333978774755775642017568921157222920633817279825149132284447927096806783421729511121027593987519842374047070210),
(11891050,10126003921205291458527877285423169141038245479836049779,16525255048228319584252904213054668887161716933100019436804313100279697127005478448399076618129212118495658310,59792969912285021307324170268015333058151906261303363848082064411715493873460569680152912544738749854641452),
(656637327615873,3914868176879914932588617904924185229965138922567248,0,109045400323459315387272574946835284177785910143260692537315229811909402803791536881873900555829201181),
(103,113718746055953362966181573433110236255062777,2070881733525320522999728293866069430226014871489919086085347281653913746732023801758587,735197641833433805861965165079108841997982334553072240926093362915764755604871563308305),
(3400,10197629108463836441444250021706990592260567,20213576862584658250002376666832087712532397045205044605290301398732624924272689080036,23012537771503172822257201718452570688734525334322574653306175737159984074406204626152),
(30507520,275045747658192060661916987820626923861826,50437233283388638419092176846799121125933243758043951581553330723382859643217143,1851764500071981045195154976198301612824950072381802227525384840848264344545360361),
(16668815851,29804663318554269867106061408534368297,0,86463879554309779761193416499384699521534734863634175078200214829818328003)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact27 : a 27 = 179 := by
  apply identify (m := 103) (v := 4128819503109320686229326970678499228241869647621542726866831765296754783155387065591905243292395110400000000000000000000000) _ _ _ _ _ _ _ prime27 <;> decide +kernel
def l28 : Rows := [(993766218870457,5,[2,2,2,3,3,929,14857167487]),(14857167487,3,[2,3,7,137,2582059]),(2582059,2,[2,3,430343]),(430343,5,[2,11,31,631]),(631,3,[2,3,3,5,7]),(929,3,[2,2,2,2,2,29])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u28_1 : Nat.Prime 39666722998046764216010128443349701507717339346430255135971738995727895311359234109 :=
  sound (valid_sound l28 (by decide +kernel) 993766218870457 (by decide +kernel)) _ [(212,291564856817078906165061536896586323548162,27048507049368547157513718930278625461154290872626037561369033404221615956500478061,14248715836319084399495182381436015279345516809016028818168261008551391156377758976),
(133347,51197414359897733576980972829609276731300,163287027902816755864840340825989329034664057546454242800237839147333998651808746,17033746322355368866226292277950640977334103984697249700417513161621519401795749),
(3999976,117111319648211564551803454257999221286,548120772487877097997420827543217919687062138390019853232809747929121551256,85278835329957425020023703962048671268111040945768158653229163046038061443),
(17788,72241390723986004549733428801674086,335122143583320060286648118015515706089022099576208781323724385222438,10753855022556982083740252197253939361581076048024780131202995338338),
(38070768995229,169374882354315228021000577023353,0,16298669173783699799712790110668879805087239635679692791587835380),
(229,68055697093805193025686481,0,137900106295276163146096914923032490680785457720878),
(432715387,3165812482606808643594744,0,274292797294663042759796496123280772179671231740),
(208,88646036747076245119,0,5091423942156224353097372484332384043507),
(2572,19664496074950659222,23909089927295016636629011673418251331,11433092610566227602985765593711816387),
(6611791,7543103573263692,0,6148359904397330842270199410958135),
(1487152791196,150612488127462,0,1253301434176690963558175969)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime28 : Nat.Prime 4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000269 :=
  sound u28_1 _ [(75,261762628468454185868281094307597513421564062524957839027785980488,2367148115033976819499549947324379560031287645149548245213561282479192817206506055561214986177652824877999064607777541993955183596,2914912527245095663736308894977222904180957985359148098096760172336091917157958918791325200748228799810548085654966066993391496939),
(38012345,24415171362157934895404006373111983603615863212307781885971152324,8178506539630989110923008201510063265199225216478593518997215228184355712200169771504992272881647725344931045787531261312225473,32196139645713730513830259683187023130127780728127237862403801487140039701512375673181256751262109623519499835304881230280573673),
(137671119,575410593058078782069725042700725395742279003302445268046796,0,1171727286301459359618455793191096369363312180335130273945367582152985934017082646802285230632137032614736728017949776093),
(330295968,426232026652499306085058945405460005073711746581336508631,8246656180220005792490591131201203167709315306637299344404763402454242762127283090234993960236898990885881786019,4062059287440580042969408488084243428047602210174349604658737433535709499721105057774039314655427985991066797915),
(2842,2906862624954808777713405719407466702348368956587783,7599852974783403022940730993904436519002096358607859240388376900972743517194961238516957011881935728637,36183853684777946513483307369284434413305958991745204339559260161813472406958955370246015274382685630744),
(820007648569,409207878985918460434943638057372746943236473980765,0,10748643304415017133571225788734292136182814631621391042536512503610533698619882377834518965299846985),
(398799,476762319328316763973777125380534595254089061,0,8801511165770022414659065578424751754757126347951270326736280011516598912594340665742652)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact28 : a 28 = 269 := by
  apply identify (m := 107) (v := 4779191151239100880724170555099776426674528954514888137202895104966299596598023636163942157215813188190208000000000000000000000000) _ _ _ _ _ _ _ prime28 <;> decide +kernel
def l29 : Rows := [(89292875593317521135191,3,[2,3,5,8623,5550157,62191624343]),(62191624343,5,[2,25057,1241003]),(1241003,5,[2,7,88643]),(88643,2,[2,23,41,47]),(25057,5,[2,2,2,2,2,3,3,3,29]),(5550157,2,[2,2,3,3,151,1021]),(1021,10,[2,2,3,5,17]),(8623,3,[2,3,3,479])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u29_1 : Nat.Prime 4960055052244413735926607209194467055282471357733494398460481148803774847260755403 :=
  sound (valid_sound l29 (by decide +kernel) 89292875593317521135191 (by decide +kernel)) _ [(255474,102177185092674143185305127370765007198927,4602453327152335700361603267820388098095770752168227181368778481763864522506635137,1658406730813892226026571124608561918404912992747053180490280079025826149568439884),
(24417,305596557663871309065209307995295322532,13454340851230772473260501508094014338771125826886930989619099685224055040490,13579326826094615702038267925852162840943791243581441196610295825468498561278),
(2936396,7350381351992495355943301005678662,426858384715807169041507916565961822559440883857789027624104921707761445,546694478877879929820170717325219178496373129199739142536765768085937089),
(222548,1553600867024214348078553017866458,241050989169623208055643166088354279276630471216021429910565726385,196198195150457803720455129237625411328776018959955920937146088257),
(148063,469450953502140165970416793489,0,538962312517919996134092028815708996657803929664910679813113),
(949435860009,4303791142635140813877047345,0,889002148679712569590584324765506015910013347434407940),
(557,6898142589103592178280,5281655529422532567419144665944715106808531,2943217971779537029143143007679111883721227),
(5630410140979,354758867990256345421,0,7049798052300109547312925456496879207915),
(30909,105471414375008,0,1220653431033124336419529558)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime29 : Nat.Prime 516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000000389 :=
  sound u29_1 _ [(4,2787264185385947229997325222917532095392789929986282705612674463890,40297177471032925966392262413699992679581656211674834921505925240310611160231276083724171520996273234285910993402393254740015981059,379324754443172959482550825506156030274795390620738754153207982338513731428974547639822552816866655584777993129686049890514864277296),
(1484982311017528,494892782633840661240001974579216785694652154236537885621388495827,64522970533724882819490102399360892967296873620064789237446460771015618339926961933070672569724809798746336072915471531527644115209,40053153815167315461712640231017236871845530302263550745448690856045851314645131754496456368334738278536354403678240803814393210889),
(817490,14278216031550826779420119941588938751685158167719543947315,84772526141121945195012595606965273955705196569645942044226548038932337965205015197476403797797611036928949637254670,64182809449423676367759715081744119326606094826931998276030606817729596934797504928380619646024014458219000911862814),
(4675,36839853858834024156647253286311011926833035218929850329,79799028838975703500825826305022253067431014665828368009068616796520299680166109494412048584428345281692601018,70989817927667822485518211568985660319651422416063038890708240067358841186581555145207850861796628451809051171),
(38831517285398,133928316210196472820452955529228434409917520808247546,22113784465125200246676679401064619480543421045640910310745515602263719082922222992925284989739027800988634,16843720126613810091841230288620231641400762774878001731134479019269809461132185199112707450506905783326053),
(4394,23365012497733706555920397187526528368981453819,144788333814559004292951408597137980086285413767365486166110489187850015839313100173811842865,464496531927210455643811112311068565889195979628224597220765673111964855235252744902155289160),
(26865932,1443119133933784679406189258756560879942150095,38407636901280980535959320889512882963813604684919269204931176569100549966875841976607251,68117757916230557227788058940374635363386875282589951933348693352684131151857147501894499)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact29 : a 29 = 389 := by
  apply identify (m := 109) (v := 516152644333822895118210419950775854080849127087607918817912671336360356432586552705705752979307824324542464000000000000000000000000) _ _ _ _ _ _ _ prime29 <;> decide +kernel
def l30 : Rows := [(47616269996924631585673,5,[2,2,2,3,230597,8603803388039999]),(8603803388039999,17,[2,263,16357040661673]),(16357040661673,5,[2,2,2,3,3,1279,177624019]),(177624019,2,[2,3,3,11,13,151,457]),(1279,3,[2,3,3,71]),(230597,2,[2,2,57649]),(57649,13,[2,2,2,2,3,1201]),(1201,11,[2,2,2,2,3,5,5])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u30_1 : Nat.Prime 11463899672225603437058871513846290653393510162481332685493449636469811517508821349038132307582644989 :=
  sound (valid_sound l30 (by decide +kernel) 47616269996924631585673 (by decide +kernel)) _ [(200409448,407798738853896520643298373987387222351123487516330,11263122752218663976344271601785588495489891280293389202447509930406056441490431811130693128593028569,1158316319739920183979161371473497642700346147099959030487661851419517659370497440457785871006765540),
(1560260,14015568203308801758213021198929799151013137866,10644840535260273224484199364926939353895388899586014312609168565479888298304635423558349002,53993363233945475217052750418031514937445978320573343758778603996359725894116619624174589227),
(28923139809650115036800,3917778924183592984596939920001710119698466,7931174127895002427386558203125043832246506891960093529422121708968970142668384375214,21630398203709073267614315348507331307557589459090041269817110044989695033204052615123),
(97,76356577480709644997405854554493,0,465526495557567084592635737003997770427856235740870959624356821),
(155628361,14096341941609827748954940198584,0,6987445545526986850827662066295969570281147395084253236379255),
(76,620339835427969445247517206,0,27318340268566601822242174958307498996310527470973785),
(40571163243337993,109927096313846677913374116,0,1003402551141135221864804868275721811371865751578290),
(571906287228,133028964722901446,0,7053902276510123964974587390210394)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime30 : Nat.Prime 705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000000317 :=
  sound u30_1 _ [(17578,3146658365573195964298890074388833203070100058856608709396042369885851,627432178886721006028789085025625680631891882309437622738347114938007148883081813772962511271603165725788251851210788449898630307034035572,362589038308525270452041291450933379160520390702840331525757643095291803742492630472730959865225492199672450534120422773064905445655259066),
(3820002,17048084993075384857055103166335914473675530249126648993255028029046,12394583378223950983091495339070031719273402056493367601746474795415203182433842529335801757637359000810023154008719219573369558675436,19250532536496459573177341232067839973494368302093846739883948064114845928671909741205923832673199769257873949955807972328573463844147),
(1896416,11801849970852215071605094993656594851133478955451434683820450923,7006404310509485771626937825713182772757232522185459277704103928199155190107662859632605111741852638910820129811503176696025266,1621165693341167782865912216294387088926743922410614574487312385402503405244190474761531671704370616556799870346994027844038131),
(2215128171100939,2343437655796303329833942304176206844495686100447167328349484,3711273240466149078408143723023924624883746418102518062059631597327313768609393009458316797977388524935505143389181530987,1937602926218308759459512295769552788864299682254661427666497346592049647276497351719701672481215119814821664327072521903),
(1819,154484501291317203332618910480969043969021795032177228,91541866677153097702582740457523731937802778848746622852947392602796453267049586075757404436566919386998,1276697182485361319531159436929001736396355744130800287717309503352096140936893486698166424128873356514091),
(120,3855631730850632241830279182988850187935592594775799,930826792688766031245119130778596389659163366228782627691101048774477120795631059378775857127845233508,381877346351091975782437424472284141711681635662341635971495966791552059697639340219409238499428645953)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact30 : a 30 = 317 := by
  apply identify (m := 113) (v := 705849064179389485532055113491084995972642798274845581141871936305899514628690762556106731314263035920298310369280000000000000000000000000) _ _ _ _ _ _ _ prime30 <;> decide +kernel
def l31 : Rows := [(1439740571740703110057,5,[2,2,2,3,691,86815036887403709]),(86815036887403709,2,[2,2,13,13,103,1246840881361]),(1246840881361,21,[2,2,2,2,3,5,439,11834101]),(11834101,6,[2,2,3,3,3,3,3,5,5,487]),(691,3,[2,3,5,23])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u31_3 : Nat.Prime 7048580184638484010414709894501431833883015875037 :=
  sound (valid_sound l31 (by decide +kernel) 1439740571740703110057 (by decide +kernel)) _ [(52796464,5295822099741341337377178,0,4672053634233935362845996046173343028934316376773),
(1371283347,610682807196696038096,0,6648496579828968468336514499208852124475),
(67621587559,39462207872287933,0,27221447072076261744762176579629)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u31_2 : Nat.Prime 763459583581888305365556344396748871282816207179334891777740312810172181454452888291456223455618534909 :=
  sound u31_3 _ [(6888,529861874015113677445833003475142227308725297814135,161323733452187497028060844201173619019028287573426800339502215606269715242159573564366106708824015309,618717209027268128104621913312227066012301355011710344355617186084809715594268857788562401888731649121),
(19,5944813418205180101656319481619229118002797694581,0,91275639241412396896020171312788327018463455170145892071367518823910590939141748125768038117017684),
(19,9344845382644782725651895536648121078546458269764,0,3433534253740978718053127880488588279970229649380755770340399440521083256120659391256531602415781),
(12,1386137745975799824268014422542234209502473044555,0,287500949164348868842686363470210934251632776467487298588499518807729251779096679977298887880404),
(101689465848411,499262585747720371190427228638922371698644734873,0,11103188393649266940205581431536234274260681983058948802958770262344871859741551844709578450152),
(22100,56524605268807706259277530516606499147543,37803851886817706000460423829633513014302203263785942399520595063749966582827694,175758664660450180381070569282308604123177070645100402602041489986512132395751765),
(523113228,419203238113370259671164406034251569306,414629106871006145159816582231018056273958748830856783608711550722430117814,6036109280029722415774154536328627223559449608563938699792607991388035955103),
(2875780,6201738628741990019482207450575607,17911010462509774532016559295811879081938747644998645776065697431684,13485740355150173864574341928605820815615107887892538236834314946172),
(1073700657490,10953581657246864889869520325238,5682925616743055157395236080275146478797050513469890576309721,5117592811599818431592493265868729845306449312442107024846853)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u31_1 : Nat.Prime 415322148050325711831396804024027747216652090287562300657266263704468296550046534601858340741913019263977656643828199465166195674673634727847333220117 :=
  sound u31_2 _ [(16244301598904052,2455910516501007150053057897911767345100094357322518878364644472404721773682,124739210100504609183007657136767186792724186615314328860309708535688202712657319878440483537202017171115054269692397755829371018820668966374576428768,214214803811180702138274347785678606083492400755204547389771064031119672185391770091392243545030094450743999639296742933630701127795061978294598274513),
(44865,12892936376149317994181318378726159258465498421596801958780393050765,21241366546672212517299064099056629413622327861102817792445774882292860232861345174076798515863405537101926070550535455099711728195672,6108632336822739498436637633817201869223900550521452361066653955905357555875587979040235570921798869912952446956469805302719246589338),
(376114100,74723053419303297115150038964592944058419957252525419347631808615,76035439882227948154493980447087018778166156625742639350793179311163584721609874768182284379688980091738008230022301393865123149,489964895701507317879763031531499129429961204366379660195772111227343438836201355562809058786516578922777383573489704338637973584),
(344,4744586631816918719404880718777880487464389537765728364520838,1068957624732115588836953864193789161899066500545459107318691807565886743924492586841579007196529666681169026315079968147,1127582446979064016253004505625385064910905869833141767495245091644743687664411370304997382166673181083861678834665924123),
(105421601,112599280862631329462192475557909211728531995194144551207376,4204362844381416592149129029982326475537975854515316826652610257725966349764378005337711881766405022578658907455764383,175367049680144493469890176061779995567496833514925680449184561376967344579076379811355688167750547481935452867413902),
(54724608,10290472787441415337328243516968968944311123996976159747,24344013172087756593101783336888655378250497614771652033015800661710824183804923170239078989796213919061983047,14508801472070998013960642039067373393682955319922400890851532331470511455119433726467307284627266089980574673)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime31 : Nat.Prime 750448953620887367410573061184198797002054435486520653650279640059827577807585058764462842896400614348059994236655173989266694772621312000000000000000000000000000181 :=
  sound u31_1 _ [(94300,27766700213475443685854417487623710341807427529069345464682443672837111156675655439,705101748592658367247812403629694356639077530608603916829097448280191626619170003505239053478603822205091873326815551174130683506916062304447861461651085117127278555,568240258018827808141096584126524579146191628199712900487476543051724160621155977973527947241940154924148615577633920443475849816999059751445589329785896679184954663),
(784,213678034933910407576216151140201411208753282781002626018052628368208504366048911,4604838978476532602543052096079796337089050182461753883956735154596500790212920283284245747686369491265159595427827434787441255231313810561951258441172527231685,4491776370484182343897732905238198492788451036190365816719568894827005638476653387242430551587074424216607531824427859153268967813408769179073202231917241437644),
(36,12744022664289214922361120780244450086516659675971401906196405745787911134195559,1609459599554551089325028878488665388161072855241604260929196002881807528731493646994030092124349078625159074199125868740299321333575292258778768987414725728,3177890126004941468231154486349768646795108946054097882477533965919356694333997631345245426366235244582974134671119415141676307767938837394661717262625771763),
(219,43951758795417415879862741629283638820238212914170759991240510962832594994417,0,258005642832930428711184176296708729892865095209323633844625267626280530469805259941175815370771706399423398388655931049387256564877326283337140879853446540),
(3100,138358166697168504928868329592477004411615204306044957065190879362453397692939,387371432024147431528967371763452314701830360824885583596201312652893659100946449088364181898556769944526503472401229618480207294662131343321862017918619,1112743434570319394986952350127263603840721660961987620920818070426519875451137116162153072764287334194680858869775623874564860064243125874027534327483833)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact31 : a 31 = 181 := by
  apply identify (m := 127) (v := 750448953620887367410573061184198797002054435486520653650279640059827577807585058764462842896400614348059994236655173989266694772621312000000000000000000000000000000) _ _ _ _ _ _ _ prime31 <;> decide +kernel
def l32 : Rows := [(2694065891144186772523,2,[2,3,3,75931,518981,3798088939]),(3798088939,2,[2,3,3,7,31,972373]),(972373,2,[2,2,3,81031]),(81031,6,[2,3,5,37,73]),(518981,2,[2,2,5,7,11,337]),(75931,3,[2,3,5,2531]),(2531,2,[2,5,11,23])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u32_3 : Nat.Prime 315923381956028867857612312135257853341883387 :=
  sound (valid_sound l32 (by decide +kernel) 2694065891144186772523 (by decide +kernel)) _ [(6570196798660471,70409341710813578644165,0,258030143065069455193981958392805825248162596),
(17848231,349360528886652,0,2338794447024926288522213465)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u32_2 : Nat.Prime 31820739462321455889086099290422743426198008756441291409871216527511586822945194328742995204914381781721 :=
  sound u32_3 _ [(528,22357015048682393391529930948453319982969937054396306,11631439502141115257520962391345303866672435253672987204617400343374170773593393650138496850090534414035,31367729141593530118438036799388547951313723678306091074574046613375612018707409112316471163966186881701),
(260,380401566197517946777383914870715920356581265984842,42416909213096504393879889887704284029495261518007837563888163450884858089240767525249096413067772235,60236721861065323220230072072138054117822883769995932922098112612974773391037378754970638073574981396),
(3687,59747861431849292492847455495232230331124291249048,127092444919418300063971471224209882803402943285864577485383345149737055714463920306166757047009860,20943019925750918463617226255982432705543402341259653799179836373390482370990660506905052859923138),
(14154013808,1000378169681716237660313422101226760052499882898,17600482635463780591132730655133889210317282208255094608866723288481396580890860482237468698140,46019415315317728516004366585594551169861944819650637147468340813557318860738180074978544308949),
(311,8367994117204559152343159714228249931083765,4073060442804400248343280449879271230871713440860395794046103299235319079917128344561,4289641890880262801006888284908249102768923296971543110848530020615238033367247076589),
(89420965114,129471626744186209117219082308994070735506,7740316657147159084602009348181695716732040354673005878857005813163924335551855814,8649681212750273201267256134813757278526034761757605189838026564500359853304162316),
(1018759360629,360388697734986357429684112317382160,0,104612253842381789720313835715229663457305515116990060344190337174339753),
(1164,1503578018575163457234445233974,0,102798092731091087236381051734806804520178343098895935529765),
(426328278411,20634249491104674118632896744,0,16678735662941354991736467294915957634560373325691228695)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u32_1 : Nat.Prime 6218692948827038504007018150245015578626249543067265174575524221378371272408502036219171445990546969077088550160320275347919060463262877764057331 :=
  sound u32_2 _ [(25355058414727,8347424821923642966313330284550782161847555160135416740123564779648245625,495081101528912963333073324708314435999006085391115579964288595950404666861148345773713987604967370046639992345541481201197901765280366004491651,2646079641157651531459231591602465857749607758967360308604873521824700033975465782860210910438741840450720763310705571338551801412923124064207211),
(85131,1968991038495138755162779549287933107885841361286683203871611113320,144997258127065739629255615528387215275169975596600310084012652246456474139727056105249941363716196491191109461161176726689355610847,72824365842967464663409670612381646131191216907643909189875834041234326249841106971239469434742456566938161378028264148299808913892),
(187309,6772544947295433677048690930325550605838166227692490576362114756,1528104117025956208882452321742509325937896511358074568742119730865691918599039933187916841332908891363090516462387738993975009,2792172555053701923322210203430632447219202185892053310989083316885775740258984667694149669205822407017178229815911646363441164),
(16,6275720502041629977218126101908029202147305738316569756830687,8995603063714161289196260281604517866405087567186874237884536555198496537868950176478947618980453988875454103630089376329,11235110684689176336990570043834824838988076485554053614463479829237259207809044083113473095952902111212209997836084496518),
(970748,1351976479935147049499536814605599586767761193238047726996622,150774337335369354281347705466603729443181353325567174271658571320124112799772674040850641687475465770621084939384120180,405377263867539922982545085391256881006499207590786957514915852714551177197314567001471378217496921919020957955666889081),
(31120843770,3974573324554569278428683309734953221609697328976157810307,649699556859512658186501743550317468205628375217289747877916379097904023190767129413394160176393846491389991038248,528439921376000312093702777985265196305536181103233011745865551503671593309138092416180846531348858338898452656952)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime32 : Nat.Prime 1610883705884451987388839710215553769692729969037945774299544264166823485418649783741445360047697702734971661228634530278400316331118003486720000000000000000000000000000331 :=
  sound u32_1 _ [(2,78193005728267432002658378010244552442698375488981417591509501417947590001310756841154,18198863117197454328048646093856291237013020379844842969589472022463855700144217886743674005116946599587822819604270853514310907002950294045384928700555577551347324179845,1527795532679777916534499271329525011222853601954529670886401517014175744138711916163257905607539007396964353499086913241444294688101308108995440215344797306605142808872250),
(1058704059,40053079146741238141626815076316920126443044623765141643972825090311197464026382574933,0,450027687736124122299981617928736093104167284137134078748304617127196085480222189357835530801467792743772178255814783709951852880483725993055950929462474019625550721500780),
(2626923,2470278196531113857283731847144605399850666407788697307826066495083103287339793436,0,6695516026818141026577140540057723575801088941698074672872351794861403117652738488294744830737034555921871601114081033179419110322918286310513523904095076934360),
(46570742056,362606008632529207444904249606061506825599504369826608373299003657198438440394,166106698073157608820631176239466795097636121001650220410260387222022876913928443467781860545181527587878174641459177754406899349114233892180230504935107382,193348583021515926423760179232536809841766945084080983839400885109827053256834883766944133963048711586257716768132173354752877317579457771162597425999719956)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact32 : a 32 = 331 := by
  apply identify (m := 131) (v := 1610883705884451987388839710215553769692729969037945774299544264166823485418649783741445360047697702734971661228634530278400316331118003486720000000000000000000000000000000) _ _ _ _ _ _ _ prime32 <;> decide +kernel
def l33 : Rows := [(48032604336507213548453,2,[2,2,18917,634780942227985589]),(634780942227985589,2,[2,2,7,29,2837,77521,3554587]),(3554587,5,[2,3,3,7,28211]),(28211,2,[2,5,7,13,31]),(77521,7,[2,2,2,2,3,5,17,19]),(2837,2,[2,2,709]),(709,2,[2,2,3,59]),(18917,2,[2,2,4729]),(4729,17,[2,2,2,3,197])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u33_3 : Nat.Prime 18181089598471194902275344769223771181091636766066674585849378636918043674043388103983303967159407289357 :=
  sound (valid_sound l33 (by decide +kernel) 48032604336507213548453 (by decide +kernel)) _ [(64353,63618792436566476544093845929763491450583981759933,0,15913872198728226191876738299484416313795621550430025052314850993173188493087776910264034259931352399338),
(9,39512854028979998338840112910012850034001626412944,61054930733156667772007521410912398734450980332728155972877874177258961409046542906482392663186642,161381888261935695799303120114968874305168879968823797817631263454266360533407168562912962880711283),
(125900964668549,21554960546653845592666277122280736460104896032128,25279168454995215976569832736301550607543708000671655437466555214274158096061250337801864584067506,21352816486956804788739719047746036360886345135399533619113809820808618091247225408123202438520880),
(14508,900227470091576045361653518953877198766507,0,100925618035563344756599297459524569409297828351450691347070078543462760091045130395),
(71365,14498647256967147931651574734394581715797,4625804073324636138743993433146936800488021777398760245422222500223490719901978,12399104481632928139839564938584238003098777379915315671284978072641189873206077),
(178328349261027,60603279507603009391961804933335071128,0,12894225274823451811196909833689627225534007164793000114023037477201169340),
(676,4596694506760342446485457006246,0,863762204394256468691630529055768829175280545351533068125633),
(111243369964,107553707195486108445965994862,1969736938315051525693390617252225821596788040411890769289,776888331799610366981972900950210755436450994743802413536),
(1989601949794,535394769711142164351139,12965462122391891241362895307787671476765562123,16885455578851107766812905273714029746851532466),
(187907091520,132458819990876898,285887757241194905729861011849496,689083851967722323985100504316607)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u33_2 : Nat.Prime 1955978162144737916619980861597107455012937700172805027658792702632422856054183877122557033440825518810816421721548378542814790083 :=
  sound u33_3 _ [(1427020,81104065114360459130279949270841228243521693494469610143364112275,1144840602023248273624088044440478089101399958540998095651928263151467410616429421884942843958951680332979128435531484013892785165,796993332803657242946991899987306785525422812398507501579782543907544098709271313562838875081372811974349839107419869061579256072),
(100,133136594854484816482850558791077378530815517629884310800491879,910273017222981039421867902012369683131383333414411633963920316880196897310638167945279893363319332490680358304374065487024,1084531464595201924182852369051556013627131233912463695345782194312690362457651596688682543827481922682313008224094175756224),
(64,9894114262085762718944392929986797404454213810752544897042015,6770969560901762544795854730130089280086329727774787634402429920765712769558392585632296441888352313150646864465272975929,1535399528377874766015007370400404387168934592629809635948737039690498895367056071877647438953767905580502472859979205615),
(47241193,1776746690781318781335215186925552816108257971332675233616592,42393794268683864688373612360930699650598861644787450790071987293317392226315500225704441230956985209346972801125090873,195963172377578783657181776149588087689154450290459986860576962797416472303522478504120727857488239375696002018082963320),
(27705800,268223168694518879325690343058065813473386951730166381722,2646402227023119549430293663905421950538849985811811033618603490451064038591816686191843168851848758113956334720,2880045874751137396205650749571144566446678766236036269670522481452010176633936286306392068081548795707261168312),
(9,46198657043144265366497321232202092263585803240705493,99941931397334332242338691065904128318401876407031082663996742520531603519626476133470522496744523054437,85325196886677278466281081806681395270325639428833182897490665592327347769697198824537487970578870648786)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u33_1 : Nat.Prime 8589793675921722160027620265850166589010002165442418565333741678346470294744897301979561901103858704251444173784795500501263274090257807267865271671004229 :=
  sound u33_2 _ [(2173183747,25017562804808923704584719589017945289278061356052551133914283041773518999860,7407800335872184075446171866429169979537311790081665388325099355498751456664068230675226073592730521395998673164010967156458999043380733387167613711614518,1313678933457938302656041861494955514886304320437857727365843686859410221315003836394581242424922162958075530838160838341615783711408652891275969718118899),
(7,6483626748175161138302584282839012421796869193506648305011696770725872192,2770870699969297437001654231310467935831474216487088351308987218762325113826994999860259776271951592143013284360415865057301875525595149056520953,3043511526318130995725827157960317147112506081259183090176636240814322169640040803623426366151311606068396671450500460799541272870681302281331978),
(31562,1511784417157872005120105814954259094444524309337839347114544643544190383,128933690041346554405576248634790379019203357162706198513169614356118075418931708856014342891154458984240498342237472691157256914043516550467487,81502826894648996406022279375844165582108094543300917861474393047750808590384593905576609907958901569141735108484152143759119569018674479729521),
(4573300420,15610313915049829045142127373081403596428411116053189335612587567174854,11631298476751536597681694892670272911837747486814265731018150675957250953235577300013282496492834393186206593516208510158261927514569517806,12113476059461585350489220154628989771943053064761429436805079614930360697757744483614073729878395185283182440391054637880601237213116060818),
(2,249986591033419733963079051137256753607015939630165717850279382434,3443502539680992981065369359423912520159594502222679966794881769284372615060463962516533457388591445938698619121894999090668399626,1338817316438263830774686372897749240096457750471464860678875799863123360810785918745926344830549712361991299254031301908821666583)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime33 : Nat.Prime 69577246239490021948253979716047495095460269783778976235706150461997783711370548740022251818391396309677911350939860399251542268661247052104237632716800000000000000000000000000000307 :=
  sound u33_1 _ [(17277052,4272161103992260362311528842568767526999259518562222200355893193657103920694999666971725550,0,16102276821492571036061936974742150361297848754363715147782168214763194989759682717535703276304762266240699861824095444291101067305047579290686120662394253336176692039124260306642009),
(41967415872,6257626662232999671876815319131200674396731042339279862761655324379065212800091115814370,3276568410559449916166801377197524122623778012076741175068750901539940990167226128083983887301244884954269304679161781172197486627138641174200302654274404791531897789163984929,3666982781935398467165124132595161474453746081914827650500746748306549097003475308423635274682035350639046499025073072475782271024584278786331841380979562812269660667354196316),
(26409627,31381122620032104653720714054429906440100566430225465505591037849481615330362451240,14959192874605927888585770036702949853207491290162799538609041284768675277966509719898371869656558589698829384461751987946485128491621616741794647917980000645317791,85218292605102002446657594763626981058310205411165714236019859582744947503097290487507949706608261497150614886441822660776833391552678289080283107606684270835149142),
(423,1002636417339108114348613481809615214822465739413602402852206260999507189211044,3105373972609901093936759061239292697822573983971172269190646707098230462130404433153084012315900552678561010466307135905451944740652502293181854663873455348,1375494365660937117591800184996279632898342851217632723738587819805850360812273658998496258152739337785993772281817152951974330085530737592948033514646165552)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact33 : a 33 = 307 := by
  apply identify (m := 137) (v := 69577246239490021948253979716047495095460269783778976235706150461997783711370548740022251818391396309677911350939860399251542268661247052104237632716800000000000000000000000000000000) _ _ _ _ _ _ _ prime33 <;> decide +kernel
def l34 : Rows := [(79925762523330544729507,3,[2,3,13,29,547,389903,165672446143]),(165672446143,5,[2,3,7,181,373,58427]),(58427,2,[2,131,223]),(389903,5,[2,137,1423]),(1423,3,[2,3,3,79]),(547,2,[2,3,7,13])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u34_4 : Nat.Prime 246846045571801947894685804801750133690270237972629 :=
  sound (valid_sound l34 (by decide +kernel) 79925762523330544729507 (by decide +kernel)) _ [(9084,28311482513950971445624562,0,65833839399793981359611983378878353537768260478409),
(122598853,579037451537659971249768,0,1372556695036802077595906790318224134303015955),
(324,57754200555419100986,0,158330963225603647816641206980491705280),
(8559154053372,3208566697523283386,0,617185651023551554496833781516898603)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u34_3 : Nat.Prime 440792789510194343575814117454393463546854733643894886313525867595499323668534030947563126463737 :=
  sound u34_4 _ [(4,1962709381045143802894329659220493984025373206010,319789928929638585931592724671957248598771862621984378375352120796103278200562267079207764268256,294882344146006649746472358555960789615893287119027840368599745536215687212843909779065027315303),
(25403,1268792373319978925820960423679588852415692352557,1507922938121514076352326607472829559902879849146567335229875229683148557601928326337307851918,86919261870039670843695474805202642765434723905958318623070489764873486218613085350400360407180),
(124,7089326796420865340064686996719913693821819446,1201942764943097354236541806692265247298293861158661904895181423499909980577413857513359153,4271763314293213871891174026515807042556052055017278184892786495978233582255537739368727343),
(16831,583007443151028588029852264610529625617736040,0,18478596624697715518126100151230087181223324252050549860633232373437287532627358739559093),
(308425,1223774298741860107484033964544064196927672,0,497114076920943165058340579908351523984468236374108687111250987271088230174926919545),
(1518152,5289573187606341064779071201505084982279,4354967604052284743851534704256319264952610373880082358192810691548324974975686,3968972682643585388632788999763822743528133434728461971293307613335037016139030),
(201351400,2166379735532852481301024727383879466,3076239484905764042249673549476863067579306283481470290209366414110285436,2734635250491842264748290220018346162819829176970622762855649918990393870),
(6217,464976236730461249262804454170085,0,3913062529368745715039440549171318506725373468443194133006089576),
(7,7481709374504266488738307692336,0,3468596831564394546165378596355260096486985831398817121144043),
(2052264403,1921569991755239202242717904852,0,314873934045858151871546288340087137863190615692675396633459)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u34_2 : Nat.Prime 15478335552627804059399019482055627600249139204442027664374355861364410347407178590280689605590122422615143888807922913 :=
  sound u34_3 _ [(14480640,170722116476080102704318437696459501712991711412443342624706,9975125161832024234515367821332459709842304107138221702736789165467139479920694322921223840271127323563032369579413442,11963707966232903043928738075834537985999663514270128695982525968825988252626611858076182042122725547228028963679916769),
(225,128907930153728346311965117041342859649125253299507356508,324245510734006543824257910707710510734168640681460129686207797592623634314192082321013128511697696251172978241,344764501963175930856765259918623737509267230131016202686962680316832422022803311870721831891621203978453536758),
(8,7982954859416968749879280657108774654226618128519768686,2752740398220480136262609537783373032386590174339575763055347793838820714444104105499811788004539592990048359,987496442761322111895409084513941789546069878364618792675172683029986409214480878840731280677235193912982363),
(147,2002696395242466878565956190633741399260190494535871448,0,109041159187632663028837222340473367905531019017782032544698537726932454909927204838188545413221475487649750),
(21,135876441246237903042234685012825926503323149093895940,0,2361252361616662451921448136149727438246415074140519026289974694797424438777009155896251233248824887105987),
(52434,40717174999063854726259880932652992166967190384797191,115815507677064755958176091780716394194330024912575364401170208066850479913264189878122292410860079716744,108055879029980460068633970943598057547282437887653025844946853399965380417209252649665477098283833495324),
(8323,242142206225194900394374925173284056407330552073457,588464668284986882542554744820238592401114105789366047249165040518343256943921719916324919073806016,2511041606489584177455786878685586668254213460332635749590901811267798126903506003309491494450510664)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u34_1 : Nat.Prime 476462367045353319266543894112305436482248188353859787901346050200059903430849948368880361248201336275094623974211404549914873056593205189637387891575639243409 :=
  sound u34_2 _ [(2733000011748,10858261802585352237640704234999558784118839166781543941524842699991855829967527,0,326990165235289815492223154057568072994954840379740974537172017048568703776496160902757314261000465473363681390239616292379105629777532142181517848628630101904),
(24138,45561074746046757239778583104713506307216261940953985386523295816644351110,5638287789856068013589544185948310027672942555387067294975283894971506273717980751717576160275102321317533544779262403221894477460654981985551520,145954837757085233393166320367379373463550216809934334103305307480403929251033569094260510737133755520810702576915783688540601843999416199975910102),
(1860331234192,324208675466894256774712888879280515480327583060555108462306155559810118,6434402792063564138849342191779666064352067563444402857886884257878639966187023739507935831176888511610929523677870111414017803589790233079888,5318802289266636658858822318559396553636073541618606880586420906572400838516754325293966853988960448548883627800573095965671485412621146387554),
(16,237521705531650643427173610952425868163613512901624626702056478735,3675718270492512192046016500475991516261192689397392228114994718661584532681772184743901878475705546496514702600484194645800130793,2301366984786761222160821661282377637009937359472182066678475552294933630091206436493893492509355624925918045458509006045422129946),
(15676646654,56911534317209473680911408949603861399212094569042858281076454214,175046518485160867577073712227622610869658213478103958237068090258032587797310830001379481472074336353182840083642441299539935230,38814749613183819137542318476803723189212715184998463403492877396670250815931715577438906698597367653601240933966854529657923553)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime34 : Nat.Prime 9601659981049623028859049200814554323173517230161498720527448763755694152169135726123070750938012690735551766429700735096712833075252093190384793314918400000000000000000000000000000173 :=
  sound u34_1 _ [(32724,121647175274814351308471461161109563082206116291937048708953288820363256789885655858351570847,7251936281564092613469529598101578382340365931352726124878903985467548680187529742536845678829031963118936332793901087669665361927158623915639560024680886629998219348420531045371322129,857327433511771845760358945574918651668171547066520418314531344582137038901436521961140908970299384864517771441141077164802364467978539185061432214791410884101603507865509371407198737),
(515,1330454978876998328834501618703283266287164004812743453718957611228071964022278584169391428,230471948490183365028077787688427113411962117594297073921856767296315046768296444099301455787575335606777373866570442099048121172563284716273074132258158400307042407968104510262787,7981444352184153688437714982371940531891847142229933445146251607979241623558653923169548655911166752214961958559618647446318817035091546206884611627239973045274950010973530070669),
(3138478296849500,44456248063326861028618079617412958094753413844706977884602261049786433640235720898079539,342842610617394080947277343104042320533787705875667109903001880459689195148627339766736792530618750943283118227068399377650283304348893080534489435002948219301538077272362312192,17165436848956949472630404397494494093448100791121859325152667247652079918985793113467781044847444078426792174026848586564089591496337256852055102285218068713775044950951455931),
(381,136708630066188545047785836977926836868581105899046312215930954332797340637480541,0,92603303834439232664035641129155254693118868044926295379044033461569365123451015878893446802208013310879621116203474395238784368390026996839039253066510174658019)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact34 : a 34 = 173 := by
  apply identify (m := 139) (v := 9601659981049623028859049200814554323173517230161498720527448763755694152169135726123070750938012690735551766429700735096712833075252093190384793314918400000000000000000000000000000000) _ _ _ _ _ _ _ prime34 <;> decide +kernel
def l35 : Rows := [(102215820550546411441,7,[2,2,2,2,3,5,425899252293943381]),(425899252293943381,2,[2,2,3,5,223,3517,9050621353]),(9050621353,5,[2,2,2,3,317,563,2113]),(2113,5,[2,2,2,2,2,2,3,11]),(563,2,[2,281]),(3517,2,[2,2,3,293])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u35_4 : Nat.Prime 129364332856479883007341493999892461786959073837106146346230726039 :=
  sound (valid_sound l35 (by decide +kernel) 102215820550546411441 (by decide +kernel)) _ [(49652,83828256697728102981276044946571,63601951764316941182277514307764962804904249302976908083825507150,40475856174379392452501809220225073771236726763301443389099096867),
(18,3947164672632308743115306117351,112226685899449127769651898939584910033226177652019667173160,1385990938762208337412998171655407775709644347257284106018895),
(127834887,505729310771976058740656145436,61527095607367071186810102407774462263505968572626263203265,7165316377509571732563889821620510750239650888476784032515),
(66,131970979853298043378651618,424450246467658104754524709216052379852025531788604,101176182106743833179671851297845756410018169765125),
(6886850,4890373550715399145049198,17086100078636114234532979323985055349022533798354,12928227315276967163104338236438587887559356735281),
(1234642,428473238736151674590,1126696920702479348159066366720583457410651,2417469480048204707429580784172219957187882),
(19739319837477552,4667496157185121367,0,282467159870427052582351909287304684)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u35_3 : Nat.Prime 91185399110811135147277412067789195459004087224267444710767436974460379602615051850181051476182816261569843969 :=
  sound u35_4 _ [(1861,24251883446519803305980777724705885047913469092233985205,0,52444132579468049191328061109590218020213852523321479553782817125200784929502474382714932524887454326185008486),
(10046742736,713018776723060779613789304089403410665980980430281827,33578202298402492632828563667302871031414191862064479655141760907815859921023014689529279748970128139994430,16751733924304330602585575868471996448671402902031828276931127103748537797985022022388707095009079993500382),
(18118144,2257463913680260757652849124700593931142880323186,2191046683737132449352378553694804919672944988646959569746577723599749565832121003439619000501430,2899648398364517030941074299539569044986585238509926391038020096901751880621244340708419307442716),
(224,1598008003993671970149294255785347426944300935,56981450146976470704692271488787026588588713040143518128020182616834332632068420073953743,217173788666664777967968447030651560009530679252801534370103096652999562692429017013391519),
(1611687,28998963726156819197489160376246446073665640,959542073999023903461563519937812947545797716787397892501035010720653341001706511989395,991819685536966898113551175633008701419264330263711630487715927792655368058244404648661),
(137546,103968376549022974649816369968609296596975,682532582464640191060438830454324653773056457548926606615231058545727034561048389,500506050909164239928787330348020923957171429817476725644746354167402516520906271),
(40,256886805930332391762454067559779824938,972644802859836770840651045824209137314390332542111493040991819238902766918,2382077083972559729181146691917008633770398687226013298396765050786644326186),
(65473978,8758754882363410092759461689185810163,135416995856895993493523176495641755991662228141289061255963199120861265423,124244995441706113049426370209375258223118304772725914661230127498033625441),
(16,5483958399541003385255255231112330,915994242823035302891905666181930163566570521657109212833744274775,1838312628039489072638641635636572777999816208776589947146946453042)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u35_2 : Nat.Prime 7261285039068620916918975895862613481423697166928825600296568544734752908747885886342732412402845378908670882430217337705505476842694195556397623 :=
  sound u35_3 _ [(5021,5684693928931607925866910085267785004135208129793583062090921568123849857,2643362352412313650679735060207752401263204856286554085328418831171078298557950489312218741434401631079824326733156536691113960434197387518961025,6329200421607225779469632588424206249853820188965081739094281149004807439408667970405316486679784050949908119113757829249777278090059145098335060),
(310500920,149595828489378894878336594795196034876050091079934759496722857273839542,712853015465196027942596305934291607913756857312635476281311515280496431841714033279528916040645288525154250506622710725269761165905994919019,311878557173960941577601557900682619893650173348963948013760995951936572581773098799536957388149347866357741812843890113907174708046471453916),
(955,8498745783006623885880640362572616167036293465925601355795884976856,4076439548299347657586999421216983269673862431212625554986871011310358709426854890834358734630130055884500114052800776949955345509997,1325577148490169300899526639126840746908420031018540670267836279964485066978073150329007339853565233932402442319884448610223739289064),
(2619,229096455204701317192592272794721825279288179640809996384091426985,0,3401536533508524943661840729354480953558366881700033598888230663086350783946544572084162831011037239882202776605866285771337529733),
(1936039,2504292382232400341101704342971324451384318783033947157542983449,1328035440242587047131767358711492041790842136823752233316508950531809772669496525459793453087269921048887200738210943803720662,191074027355292869853668351619517207177577448752095358368141722180053505999563004524706208954759834006025097830029315007024420),
(10548290884,681082519202959047824594883359713283758277295693043381422722,415212727505576985543232007744023379955245061633916027913011197421060922200618701243962728589417904259886529528774262917,263190653888813316472276495687926001446677857795014782583628462938103691024927810733066746872393721718226090593563218774)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u35_1 : Nat.Prime 449482938752783433511425646403258190124260479907465806064916994982685356143065328563384835531845027680530982022321995889625426222700211051635373453583151886058221 :=
  sound u35_2 _ [(15649,768707190632692830409027215344284478622316129283760492131442188628459570869762004,349660112744104816843337929575656452786964337368834812804062355806448338622797547773691448803838059922608289853408066738594825794406972171564501379488307876990792,325235125378401423136632740719668011733734939085793986721250715938760112646853643008963327027363266684997702148445638628281832932742143356617233434496037662513573),
(130,1220416238773212985047252337607851398290780594883397956134776006215503246763082,10860740965203960126468647090122243634551287341599651585939653038890487783850341478178216159771022833586871957293529107659448911311771016338860149029313863511,5519354663365227046265447153619098763966791257555107794139613163053238883109909365787225194198703633516553032162063127590514791082197424059975839164681008947),
(952534,1190210581616216516129119898580287615866155644248863142002633644870403435367314,32016272918281962066687573369161297684312571044929798923103802092386172819064535335120201457673607017439316462649052727140350982401131676845864343974102073,1042109935233692356566915831193502723420436026428626835887066381686509885310222310604480942099469537256614169808914262615624669499128587803086833963711056),
(1452,1926039853433520913462864285674229948493052441764908968006508371322967123559,19179081685443801805368645672254025134226580584528739068783644758168281077872100266630482936361788114144886398123723952015824164112009422400194408917,180354436091785146871687389568514628265659156582753338944725206219611636022752647179859245479086533849052367259118009355155920919130296472774072157716),
(22,49998528365706567184511396416955232047780110366739319615199404960734747186,115397678533104974255563761686525834056103800601291458252581363037599589256146435249642018200303970373778511436898252194160915267816894549091953112,12634060462598036579489205588274469208344786948129844428954349918639678207340989471708559537352810189980151441322286334184612112057111124474881200)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime35 : Nat.Prime 255258523546601338812586341688388862839463785323690388053812266472851793999216323259703522643165561222383427561909357091039427476598144788730719982049815342787957599764480000000000000000000000000000001259 :=
  sound u35_1 _ [(594929785204965409036,1317309790534807556299079052251507749184672274386121293434630923682080296462919537777785105358480601955,132512315156930106989186871391518537046358279761653918526448312732795700661537973383765352497086453758751867506758446482765481791918184902935387026313394544268437506637140802314809471167283220238108030034,10387263359866428623362551427048643085468935224828015835847234596282793763629528011823493655566570374887825315968627603802808658966796898444838215774994499428615229536586705906995157114985085190494496749),
(32919120,31362583912931451748244541288654927250891003034072710563970559909048123260203656121193593722,324860341902389604256503852782552815629840807776036984042519173644369961237419440224444937020351425595030203965291502550017685009961098910245133990423775048409329000247810503835672496,202538394291757072920725502262628062011269406254088146800984359590620570267900122302511465878309483717651864258370234639100786999038440228668759093068822444778315390118143376761031030),
(3018320275,12050030050121187834687768148593229241734214190950325555338413089612300091250096429989964,8794772984377435406330933579670605869045871100421410803173524015252745524923042616878955747671324549964527848703156515072225135200507016129393649811189013878992647955066641369,7980423138613631122151237642340827851836277206245258250079010621430779056798405490392289825258553118668128613513591210452336855893964744791767025758309587750465428109896807030),
(9607,70829134331819441895158417548093056728563634414163029827829654664829999366534682340,0,2493487650022386627888166629899125306467615380713687121682357297977798634255934576898634279530418072135756709711074181119661115083982809039197430016913172945840826572)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact35 : a 35 = 1259 := by
  apply identify (m := 149) (v := 255258523546601338812586341688388862839463785323690388053812266472851793999216323259703522643165561222383427561909357091039427476598144788730719982049815342787957599764480000000000000000000000000000000000) _ _ _ _ _ _ _ prime35 <;> decide +kernel
def l36 : Rows := [(21913475711791412683147,2,[2,3,163,877,27945457,914242913]),(914242913,3,[2,2,2,2,2,11,19,223,613]),(613,2,[2,2,3,3,17]),(27945457,15,[2,2,2,2,3,7,11,7561]),(7561,13,[2,2,2,3,3,3,5,7]),(877,2,[2,2,3,73])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u36_3 : Nat.Prime 18095738509784652505508854660232436901482832095149 :=
  sound (valid_sound l36 (by decide +kernel) 21913475711791412683147 (by decide +kernel)) _ [(24440959448348,16788489198786795343808959,8939733981832098064978226100178944387957094254650,6345621316198793778084911112174461392477290684969),
(33786779278467,3076651560132388424,0,187519474514006127221250958452926622)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u36_2 : Nat.Prime 4685369569463091892463596692464309469419313403571230249148903482667973907014275810206073053490044635401356793507092592017928050669 :=
  sound u36_3 _ [(5051146844354,15218848687784052257382522651039326011974124379386965186839378955,6315505793669163035942800363760806974077368068592612763050457037470181453219822952419354410730608518135002581481586168465659958,31136962282679119689319887479486953092168757454681253982289679188786926162295111443363156214967043866580229645949723770450584213),
(1128897667,65141693537700748814083140026704219468430667277912440248952,0,78339553280764538769536656973158234046050005339434470342515165376065868853798705482884827749481571922900386942956076),
(10981163389,3575561243260215742137923101663287764791268523575121709,0,170660073421366059495233353047905931434631604461461227538280265315351603463767478318968053663835001214714016),
(59330352,11192591265823254019263396201718262774265999708143,0,54518032271241774798399628825494506779386231466757512799468400813589177505655404772884970276851847),
(73826,3186360832699182694128093451506598105880083234,516140820673127008080325612042336567676700402552388085757090226479831849416161036654190473,83328223925197920590007077731459838567500506521805818797803497002292710042421255220201016),
(21265074,6809978578921300856046564403035518506850939,6167635022448042052012863591297769154371147648206604551470932123857037226093627727824,9982506457326672853701466509141661696315364715713124014420267829901537007119302821958),
(3718136358090306648028,2997456698522110694199231139826865700951,786581333208935760516303036096417293035743353109178138182293135024420011061609,110111161968494380973597573773195840432487312688212853545940137353184417091235),
(11939775,56369829986317998211361991945,159930319434948253122016493411299181763614609590994165192,195053329735126775670706233975023122440853738184758239314)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u36_1 : Nat.Prime 1855960001734535749893520614770514974141530876579134565626045774438846273969065335261407390732238205358935278683680168116009885917226534728312653390653161620809695717147973 :=
  sound u36_2 _ [(340764487,164658155517967586155959224019669177643325830007688695698531787783296783738438403624844,0,103573126706192106273180566249941504691153753179261464012521557304222936819385327294278117254135195497744742152355338744699637620604364480448191196470254334210320906483196),
(399607192994839,7423875775350967205999195305632575070786172592397409880389247666907972214366582861,1307925794158779092675073413037380836216196342685983022965543741303944339674402774938483064302994002888336743853800088512432571572179805623427810250139918591956510,2765588880306136757880756510445865605275522335635873766078826643135298500898975758486627621633897734571450205057715341220480501757464285398572954028199406136950741),
(169611662,349418232599791706999958639820632289221736248804338273020411678489337075931,10279047517462702200855165792773455344876062721951221574418007788371080630555052212613172561466435486707479498232609060328363833763848756222481380309,2831443898322889733814271997979457179008231789167908259420060678953713342211401610558507774777147328294629525274282960332368418854144151480801586025),
(224,22895664699146899456487697241954510226261195649282009165563408324527866,53039568569117649742169572961593403704768524866787974455137150182493853742842733390307386298968617647000842140978611680516288489888451793672,60387660808587531602708535035501594474811544525931795258962670746871036886121857873287209062829530361878735517506824952182319559420544908030),
(76565550,2300587754283699368720583911622503429106496199243467038610721692086034,110603108245958623519799282026913111477534248842126242031415598214958062343928984885691536775333986867763677582518780809190717224354223752,4573005349973155277967027956772915069223254673230294249564818365905664071396557040833758587329701218444773884326166921806842995570046930)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime36 : Nat.Prime 38288778531990200821887951253258329425919567798553558208071839970927769099882448488955528396474834183357514134286403563655914121489721718309607997307472301418193639964672000000000000000000000000000000001289 :=
  sound u36_1 _ [(2026440074982524,24317810704067172168194419916309485669823000624200555789606479874902972706844277903864693267661654418935,35422725251139818104072314552127349130150727531773622688251074429304832431856393266537184052228499049079630586819895094894852985016896391641741319695188978824014952151435478132993475136279244477602165842414,6243470901180894492329331152864485027168212854831153990086877417820539953575924841422243303009553670209531361972671400864647550042481006852699609995934797686058366031339383221124309071136119866409926582595),
(3894920767,327045868937315988151073263636277633984022192787510136503198101813080406012612970335293291845896,9849968319934439481005012342192938611174023104939463253487876068120935773048049766005817921668700689821314095164386401032810505216489294712667298866765349082761085163079500174031984289799392,4659131741475701433881459726388037916053711287908149121457518908742939698099002291517740718789640450095722992008395750289369055109632754746119365501208384145164415719860236210942885835527799),
(114259,8096631773040568645335200944480129623067327802057684525668297668441332061412191922958435353,0,151798861912897741217693238884046588989024584664058672386105151450189365017636829268993967080872506547374452369482496579879678803136507847812320008110068091571525432670888152919901),
(22876,19301083649597320154454125979071170201132746001976334774162054775033708412042504962874046,0,24366708036208592276773019796183898831454925754959976120682145086585515669196397066327167228261887909910368724035177288727711693308000366429452179390719393494342353481646985721)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact36 : a 36 = 1289 := by
  apply identify (m := 151) (v := 38288778531990200821887951253258329425919567798553558208071839970927769099882448488955528396474834183357514134286403563655914121489721718309607997307472301418193639964672000000000000000000000000000000000000) _ _ _ _ _ _ _ prime36 <;> decide +kernel
def l37 : Rows := [(102845862033737239,3,[2,3,3,13,19,33679,686844107]),(686844107,2,[2,13,26417081]),(26417081,3,[2,2,2,5,271,2437]),(2437,2,[2,2,3,7,29]),(33679,3,[2,3,3,1871]),(1871,14,[2,5,11,17])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u37_4 : Nat.Prime 10109310694337877246069759392412067808969100591403723893207751085686812887766713705557739134022737 :=
  sound (valid_sound l37 (by decide +kernel) 102845862033737239 (by decide +kernel)) _ [(2041100617840,3436818632450902376084688263443808563027880229567,1978439068125024121035374597096632244042542993468450560755219504542000752360619338181508825301086,2378276075937399436046495034087895895388575705704848974734057032058215452711362978676083814681187),
(87088,6684097879584187258359938102968915043849159,1637699966041330242208517903845227138869530121612715706838496025747944770883132703013,614360686929939714318309582203551214771136284276799098289304939807862912579347250029),
(513088,29979286358095683475304670455442813003666,39288199501121971599262221821220137632518205321748100068942112160436342997257221,28570416325817298454175016120503892575980202236875836871812036608010344073262397),
(120861,36063618175956058988733138319446277688,0,71158071044302779294208515853270621068074540513080368216477867332387458932),
(194933,100213846383274113141611235210502708,660917004036065879893212441018522086802716542276634888551844806775611,386783957002462613663688583506748517030599541815515094082455374384920),
(3962307,225582923269008743637360269790653,0,4564491285728987268025917102756398565135273596308036286282149323),
(24325824,81165573539017376493904580498,0,806090937684035291784855553531516420233733781026140657677),
(120666086650,26359107251309984748859467,46259094891414807656124262912415354743514087436479,16083973246256667222220355785160869113548118351661),
(22066930,77506421975110360494,311229096644920940365453928730143034581,395524701763632910195941614152618710521),
(46720,8270614084267298,14442321357311476292204042265050,13587181707309115515401850743795),
(3815073604,63337136572530,0,85797769308332567914514346)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u37_3 : Nat.Prime 8057130568319121828883945367591350720797093763100881779091652825270721637802110695826229601705877249536843445058756275867 :=
  sound u37_4 _ [(4431,4865632537979867197692287792886648536682422938317829380892760,0,3339754448327016873549580277999651491364953911133040093997549770338750246865226856028909437920280132442999234040231623652),
(6340,167923873715088033032339877933910879777310183350908477900327,417404617863587464479838910695636183638681950219774055972705739438543187029749201257194576770789628140029031400633972,376069679957793013024798294956765933051070518385598229531012730892017835912434263210377240995969536362020192710831959),
(4920,1651242298934419452595431482825345629947874469430029356522,242190356652016416167747345414040444397247800360809775797147192360644423972171136222083839359542631449168145484832,163938721350890682689827711529388382339025206713754865722604654383980369702611789316052571135804059761916945626519),
(172,9151362822190395326048155861978299332377032136348549266,41103347535320368740676567397833873899157921376242372128603848614309103488237525372781300583380572436161361046,55235150933852419692826975871628265085539795113497555393872207816433571383048885469969500717948408875717342687),
(4,368828020910640416930859956783542795523013172034813911,90027129239556087117893913096603052274729168238334623727781640175169322201412880226691134109635821153479591,54580760975490982929659286351855688868979958976925243551979940600355113913126331357224211063905906018973227),
(1581388,1151524549965476298775011048806479548072885500293447374,20598119097470238724421872268947524752768496920011999327569589189097965095531091392112862802897494733300561,37798980749063164731056703712579608338391887004642164603178683099616908567168236516498232391210589269082799),
(5300,540074498914827604154483800490297725272987481725655,30161451876480337603245535679256494209897128660477608519184292096644513030450593019158693105728818111,33727219376361193948192183018114036109515550774936538357956185555834460191087528906486051810356134335)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u37_2 : Nat.Prime 225649493526629104232137333213871087364837703795978557222950260943534838380719834812855016530638859524374316585675649950798059572392375409209194975697385227141648398474827555967 :=
  sound u37_3 _ [(4669491281628,10620621070332815470317387148730833751326500397409697843505783930326161445061859337268523,0,83609020575763424614458838016652740476645247954474619068619960582865496764285282035810896571449391859935984325039466613362791282563162419597516652727908258170006267047389560779),
(692814442865403,23963551165776505358089864497275148374157651535453934135295263948570235696357967520,0,42284993590234028798198558538977467842612692843539623614927143380912382543167983276863139372209074942319777549931298513493386746784428889908522685300283581208593783),
(327935340400,345860718573314985278012925846833783957183751531175897050834780296564325007,42598655290782187274097226965159236314804331676965823614437999805910540270901497390297122760556588530548665559223809037349755521852532773309531796622,9866193188289947461836606719196258390873999284198917169266619661736839292222677402083166805775990113137481305235267706935042858266592741755245563797),
(1308,101109417841067736905267612895343491642677721891705915071296997556710,0,199137801235352304792545936003125100833126866413779515504601944543550807263359491240708134849804803129119599265837103995793017446473505589),
(20182338894668,46648078026080574754450663030246868832330324760250888293459516250806,104719106074953435023097648691175699503582947904100068805664215852485801823636268284757226071155533061372610427608702567897694235346767,115180375130650866375889861111584294033283299995592707788751013477468144981579860241733793408146387282639475474937156512247129769810091)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u37_1 : Nat.Prime 761950682687853247709460033391215251382239622656179914921786636725173466900800015360683494165622865057466023535701649694625146284589725344060947930970050633439086659339301607754871370860235561731802583 :=
  sound u37_2 _ [(444463140,96215887826695342736276491053738284160603408982077036766948244865328419138290684346694749539998474395,202396097480408799861950876426389515930109636684296056224894818415225913399149205378438216503344820190117495328179596769208236795823850071055455665379780478733565263579774223809710269043705584552326961,279760578083462797443924070159342768890450342498327229311986314448905720617621600745788281645994611669428502845665757767413457003186283672194830606652742226522350742312598233951142057615104796734373209),
(4,3482104727808215596233379953144902807060173372797216733564330372294270129645452290070237099471431,1412450537647439912727553366912455283155468969281454862440893182411419588480477816457641860303511976395045945373777793504689896792255278146615624634361292242235777700830469763532289446189177091,292400121025829148511916539461040612676524712419703579724979772111488444491931169785296491854546916533509324026844646482090475037850808590691322263440668845402152489411600282254519867841115057),
(6224,2585024682856715114800762027030329252732495056253991820432150263541977496658246856491519048750834,271041573645033661805053967159913544329208239753377265425650778017859642337911017563339065019418603028741063553942234652278246341686683203306449733323673825750810182133483379424516951549064323,219499085260975011516130094635269037011426495573998101672512802024482273001052908785282716894092963265087431587208307368581697302586781524272592945990903191727618522547223038226258048484962069),
(305159696309,13622256246683706380831385435108487050628851155455366644082282796979914182062903036512437909032,27708006884444422384954885017198335412862951253605977570461970620587652169043142969990533076880263449701725024219881391155056091355015265215409231795718783511509739442286616539941096656217,62027354686600151712422358031777034903030582892998075019991721005019550613504260235832039670196927626263624466454424420333724394313786445066312456551171771765698384227749437314704608266042)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime37 : Nat.Prime 3315763511829435156857800876409251923598530513593811125800172940156247551112397488406097175543322644544381501127098225064888953183208519687356016803760805313558649224591081251799040000000000000000000000000000000000619 :=
  sound u37_1 _ [(176954998748,2609307021161936853878383899214327714032993526469684042949903579400142367928988018624858966217554747913895651,2771178744821205966022945956226540050855910427798600708655441168367302530090072631512074933271269751138433517425878301936330387687318692274129030445296989321406646815179222468482264224851744802118861729648828032570006,93696090582792676436915211805906040057142913154146753258334151261687168172487781244951493843147866077225915472510555292160128347309508948089453962235641079035202785884394540211617320055574054941446931860986381453581),
(16,13584164771428095681079343465407473756838838204859459077176427173457643025595005363282842093585615985759,8740984378422283700468669416234229949918228107616235571651471393974552237190750672202066789032250483964653414259329663277239186653849672110028741731956980763051928905648818258103966862584274631463926688145,16317960787361272044918310355618478536211066197716399318991982084022702164150302849536258215752325184412784726725070601335450280534668277027304923180551119951806966350792306708776819997356366315738690641481),
(1537,3505318208635879680258087856369284089649510860169979853343858573726253996912762431801540539096619647112,845854620690118499840998513839786403880091691444850843954895431939349658236839710901722401354534961493595040890487945513622855585014696555721880964323592195585384079379417475669348058485222508368149992993,76220935557743835349888288916726173448245527672547020269185974459801614143139777387698135477272138302036605342525583791464351910835105308529286850324668309945803412737945709426000398974534368046382970208)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact37 : a 37 = 619 := by
  apply identify (m := 157) (v := 3315763511829435156857800876409251923598530513593811125800172940156247551112397488406097175543322644544381501127098225064888953183208519687356016803760805313558649224591081251799040000000000000000000000000000000000000) _ _ _ _ _ _ _ prime37 <;> decide +kernel
def l38 : Rows := [(402118110890134234687639,6,[2,3,3,3,163,41125649,1110860449931]),(1110860449931,2,[2,5,7,11,19,71,1069441]),(1069441,11,[2,2,2,2,2,2,2,3,5,557]),(557,2,[2,2,139]),(41125649,3,[2,2,2,2,37,127,547]),(547,2,[2,3,7,13])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u38_6 : Nat.Prime 8799983020864328119992339677162998725680295314321237231256934274801918611 :=
  sound (valid_sound l38 (by decide +kernel) 402118110890134234687639 (by decide +kernel)) _ [(14073235650,8376838042061351783330864322254258522,2518987013068143425581276987919864458184205245987103520874672910159499803,6299374039934699489846405233505098016364759481365536616621576151994907070),
(3960659,100023420961656294401706009853681,538588977764814051201594931096698397072344700332753055968760425,240921919731737160016761855672986580064017602903022485610197218),
(30526483,25304350145306838940265600160,0,36954313718354144620433934979448152010869525476365019380),
(4268844,8438384320435419514480526,0,363983923997526701385865407330146364181915551257),
(34478953,192793301012151524796,0,336305835876032158933633399033505378046473),
(87382740900,695179497094317179,0,29621573557754036219919585743612495)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u38_5 : Nat.Prime 55531376290927145950266864447877245317856942877325443389640741789832692288300368411294488424431828895412935069563120519383502612593 :=
  sound u38_6 _ [(1323053784704,831757686695730107742207641232892249687139543946396428138467333090,43709041942749008375457675881795776524274131075450760129546531818959610127093479802509526908591243985739108487925293425538989846932,6776777667361236278758553685476637913552794685922516045650298508936061619287987530258679977744952569484798767851344882566137063627),
(17357251,8708662079378128927922217494217860025186992134169858569753,0,31983582158460539363211340370615674356074161624226670663509513123075282338744006915687035973752094896082715855009067854),
(4262,183749362250586708699149444068368572605156423419875303914,267823327664970449713512471519180407983189288427048328440084638009256391959950105641965120632293125529290965310,1292329902239518681493014837965359415355229948244430018127036481127214961168497905685765220886472553836693556934),
(1396411188486564,1883399962554601288350304868329885232350857932765141894,0,526239497339921064636649512037508967878016416777041508041879869361807123023202427427224997695339160920076727),
(2547192,72131937948048875399515693865655473639529901046,188751110858275369267023033188850136069819827137918994037217672520331849520528699511641714030,100787923423359382925925631131927618570739629797394308388066469566037522963008092149618479805),
(28311232,29242464859409100691480718072523921218162767,64785923630312784930663550637619674335057728168465786880319635971514454131087066452360,142293972919619093046494357010682252088886017662149998514269093853896500127334687785216),
(640252,9127326698425076409614511954839918511239,5322671525083696434063832445038491487392180576135421838246499619335443420727169,1285513100500558256393165521035165031289201280546956233012089993054718562904520)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u38_4 : Nat.Prime 101747571067879501469201512794117355256980804735995810698233753498259020615174419492376236113143998931901157196343620176210760369792896880908661896638655497 :=
  sound u38_5 _ [(46648,954832804989420132775805173717437195576598898672365272649993480615929865746559,11298404115245938876208344479269824297091855607557267393253974034246744627942831662834592010767446232197943791021230092891603895903105312788348288684218949,97719124413224623191547491395803241721250885962732456790461532068522934328093696937309034134811105665988055069634770418904239758066920497016539185668821309),
(81692,5388548722158509972384455252493946956004140284522748436092943313813496168171,77418851367355694198996063785529520028841719672596112128058769577324656232114510373848153844571147231938294897029571544106854039700898644610457963537,1659669220300980740620183884053665349550374251262992025453632937814543229310390231243120297432400206113864231694050557147414881516003545394846482614484),
(184148,3746712623473936615360138764396038937953492949985546223285572286545335846,12185225343753096297129572582671947843482001067374795795129545081289677745734702149147416029042001335356027132897314112512879892276363566475640126,16713312619207364111482067146936077376553338705814679248571172061336808496690000129068221752269084888485207007370895987399709859561247660238710911),
(145055281,46652084521683651191045050493032044296600561119227136839068680286455164,0,143265935190606901699949138966425419177222919081643912679915146718122904550100923540147795161998860929790145941954003920366882386656972592044),
(18,1164810530928019269065607168034450885463612340691896416818344039371,985268709043554602554890069660580949396989273710871467382029433186367980412805559081896608614232895088245951596489199934843563502680,529876043325476033044526280866359116696227912452960548293576478346139888998971543938441851755259499492691060395977695767986886681772)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u38_3 : Nat.Prime 3163649049779923396557443175283052548392574696119426659014397877162628288446400889247567718011217543491983001628668355591694684719147046910940256772095493851123852444045281 :=
  sound u38_4 _ [(8000,224169758748488109799131246294969982221001191247350111788829542002911421581564675722562,1796932713446213299668768977583840375676850734526622657939398153647529466871548967351915090817195880914108511271642106516010048661680641114267614561068144561059148853406400,2621565938993071495626334557831494700715184122689191970913160221782350774309180474419499489561573207229120967054554303744561248191231654686953143545818855644192899944191598),
(274829552,2165110585221196570523590946510806649129898061675123117790319905046866639250494411407,324300623760017556394554765025678945879541615180201519259753975337549577130319343380742132838391444544809558514953296829726331191767262534159373001820839840922021062114,201619639803008724490720055691731074030014297547599125049125869703224989535557378408259876368281261032208386478663590099298101768250196047377917243366722749640172976818),
(2357,5986006069509855631294698443271810599990114088926843979208247942207558759347728,93334178894335629505824216498442731070194028944705570670022247558617375328781599856739500260523435119395556604929907949793718847938439162306281937843520700062,597403612699911510499418364133220947941087128763064370562892588680469092998835516892225918050173370101046943699411286466918884855866502192342611176154828484085),
(6,2943824526163639954345173167621237302275936439430446107040976576096168365707850,465582433971759065206783341765913645771408286580073188555707329750597494089266341062462254195975917794244253771267145312626574314578083608883107631240833335,597636277048882734478827021898304782489507978101711734074714691685359859200997839232345546356509630319336910582712689483806202269849903001865706574244475050)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u38_2 : Nat.Prime 5637099212609027902138637274955480813021962040927092308417189675119005824787445812076049808123825497701543122424719776993926083099306405297869614654009470652015504514933281719865073 :=
  sound u38_3 _ [(4,2378452298790625301334791822258376516251139144059351497272658857189986284962706053828370327,1301074417154592152029599226592340558472417656405255085847016557782205986627747222991327545625240299914578653750829443694927935360172317770659785069388163932786601494223968449871352,574372556911590484215510600499988447660597079370853165574538468139263873175871417184456304006126821336654221214698124755010046936115908311574476576697562488952096311671457211305375),
(9551,1432676306512527219956185411365900222222604107952787086620560460405125011113226394482797109,1188626006756449907094348585998286464254978341461330615013709433813117975334985615207870879664430517162652091581770991581748737076002219909109908420961112842038906527152375018178391,510929092597729063060094040238127312732562609109451714565190577545126634297117994678899151012533859710150159454954774914817518676708509502561997401271191680596522144374655071167922),
(4,46899136291896641754412036314909775468558527787108367147841688125049793211594418529900998,3604523368162415990660994482933696490904233429386057348153218067287832107935388328263340372497931871378939636041937766975587892071618642212069472981859485792413317450819208642,74912170756371715583267861482324088174547177908821180573136732069374369221248379941191474332864742606309950386218907230682521658175609783595529764722544796504207640773961110316),
(11660,4717024145713013572204366967603873062337244873599377495639824880389382116613718668091562,23149505997513177655003726907679248610517203794543493197673905778718414722234895487841566583966325487011505446380089233667578089159207675000433485396548610251286705182295758030,36515230913405996382602843469763179559873236275593960701234560389137163113880031843925430436863178739205131646150440574470988066962548953746786629744190855717417053129470444913)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u38_1 : Nat.Prime 3674222219779980473292169916760668957190431204964107772469178346257819686082553834952616868960890328582281142020871643385430291232635187181404649390114633496877455580352551950938646535265540618918965769 :=
  sound u38_2 _ [(24,52605838799797010644738132861940723171463722499209174429773706279946403868861578127160639090186209919,329011001826192108937668919879720882080966597207548557436823773390483378871877148347510863570299917988891394160359350649573585749130166334115303256433601574121849663261647244649503082873714538819110558,2269017839327695333281485285232012664740734675701819523338966612809147749685399483898337144154320201146923994451696876496808128668535902763887667535487833666287178505935661365638201211516202830596090673),
(96534834,36661332147642157703089663151553526037598461109481209636856963515771341185206891599994291597615344895,7328991626411468145333805713718501775314671400694961599632329196998144880876187521421737747328271458424958344317455046682127333556579847949896071595852296901337801833618136250839199868803412039072587,90985703824545409330878172057404102645409815720517126458282529238110621741365779738891853824815007530774516749004814540244093896611408299905795977530125218298686572454480839496107579269558325110528324),
(1587,1446971535474238394120882865987595461593727624915883499298175865418215657418680865177033028866028,1584111289545194696609125200672845215139141084106162372071637725347383590871565283848566679667266506464058109299465803109466992358886310049124473175184814346739960454469701149939739267837575242,932164893505195506859794995410616277276318798912743145739223498707791630684323900830241317601842446432780352965101817864941235872521307757227688371017000887665741369765776833035891971795500518),
(177270928,35272874767549966762562521592739846942144197017172346011755025194956972865140075905155277311554,10279256727743114953357600250644918489134837314998297756961820240028569632904079201076453479554089372052767014153458437539987095903642949896122318761758302762826199422738160403065139796056,529992427806072397123082209443191823314724151560323166276364951314121868233321577605448637686534388340123438587391787113951806563879627812548297275384581048763779587214969014000679588992339)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime38 : Nat.Prime 347615099303372560642558593805214473926451206380355536952886947060024024965674981691663010903998573632543161267845892594257635013071343600739157816285738752361101136473897639862898173516185600000000000000000000000000000000000131 :=
  sound u38_1 _ [(534966141,1820620580535130901375574967287844886119871711653621066881272823944265268472058359412035177962711172047462150719184,171045776870479093810739065275971487756950039766409968217927866799772959883511071743990163231028784519757071786038308548036579918689724304501454766190920741701005417723167170583269439432393228530281647092649409143401378440260766,274873720594667091370883076952911176263633928918131704663565787331540153904340360007221103362093726102492302135242079328207753199950005581783208863982445775838393001655737505007675101087807787814894361359346564548625639589908240),
(9170620,21803160972894370213543039809382700843200860690331299161642916664151955582194030772581575181241952223393709803,532934981172730928950276838583070670590388849335077920628020010891788423110580322593718615352993681308774817502516228696375392080416800147151628045162355673714499279603028834167923624841217972289086569292503150922045072,487124079976191570597754404196008971794126375768593200310398547285428692862653877224613176855937416250045527036567347998111777024256556829233199157043915616928879661524886248833231915182453360898899616615525254114881597),
(19284492740,33526917509723907440016017930063685262773522977920370764499368034556404769144410705907535363267105356806623,6078326771591406133674541118560528130132685524100645727966540083611988911165801396222909752941908052752768524101319613514500737585138012939510616541765885120167720134111763052818023311157147203155318690397466590,58457990962693370140031773239824833902788473571768076764092613415186203074375493305174808262796935125183672674664402738753089863355150111194912319203660167718908587894248915134213039905984580299610752894267242780)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact38 : a 38 = 131 := by
  apply identify (m := 163) (v := 347615099303372560642558593805214473926451206380355536952886947060024024965674981691663010903998573632543161267845892594257635013071343600739157816285738752361101136473897639862898173516185600000000000000000000000000000000000000) _ _ _ _ _ _ _ prime38 <;> decide +kernel
def l39 : Rows := [(185063224070910781,2,[2,2,3,3,5,7,23,29,220203260359]),(220203260359,3,[2,3,19,1931607547]),(1931607547,2,[2,3,11,29266781]),(29266781,2,[2,2,5,1463339]),(1463339,6,[2,89,8221]),(8221,2,[2,2,3,5,137])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u39_5 : Nat.Prime 14529849303724746602504547230604529988914191128549258615358425004507649046027554014381738659193029 :=
  sound (valid_sound l39 (by decide +kernel) 185063224070910781 (by decide +kernel)) _ [(243080072,14282072671193711187142480439798009014628902778695,11107319220944630661662617219416459742641408489726474465253598785835663602181764245996329553187724,10281818775101557241988780922208159185813859930763976193605879536617900881761807457818093758200169),
(614880336,245155351782511421769542496135102950037771239,0,17439114286881554437840165801025079099481150282491798870030793758743162833711613594214179),
(27981,34887180392289220295448424164342197790101,71566791329140516180663735758501451890837236815007502069877455628181628235829153,75494745356611196795755411498266717454730268579907994533233380985394790989574621),
(435157,57409370500549377995793494805201511105,0,162355153798953708725031270773668961329390119057846112593266983545748822140),
(4,156609279100450365555241873998899011,0,445232993101802640960170366621872420755039620881730307621932566399805),
(30474,11541139232649773211674804266456739,602191292010577626314924770473647126334672168600167912526565425025024,364758236285875004429361881494252031546495314971246562119717236995925),
(7252,914681327281680997140106814750694,0,59948542966387706688651946884420603549132055590570678949378364692),
(9209353,3362966868040300590049727247673,0,854285953856997523233440913330207125576978820190176745218109),
(5514492,3705792017918336308026484643,0,43062538136141277340061173211728787867028291821787470),
(6180891007,1534521050135280210242893,0,106154425230062443737738384531461657164629236936),
(23889,17256250115544212864,0,28232138298412336818019135715821791962),
(6508199886572629,128771435703552228,0,180114424084884669541658600937156)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u39_4 : Nat.Prime 120911553976485128418663084223128062554546981957061539087692389991902273955512006989623234870583598407968005097760991524193183268866849637853827501043 :=
  sound u39_5 _ [(3043501697991,1388519652274500018633291859968624930723055512290833303936403291798261742449,0,115058747039403977271283627893241997981570071418636336723371637213185313459163662024039057037472371487998964108632003792914908373597105045906705536145),
(2059406002,577884090752879599072699025935615716161526209256198067103209076461419,8596043657404098796255708679735853996291822982978821235459561361684877742121312863687264674899504067902537314459592740512863228040593521,26040451428803818451411829795223564721471102371313485170821830513734762299621971118690858996366164599026379356886335718012597751192853604),
(4487128432,13785643541763281525111536132790748874849574920537618818474065442,7324220694254300855902883189912246488407467795577466129161288352226357831362337417693007756367051557338626890513222315395803992,1793380310810404461759060772744207054356428833657653216604784032027679658316675623870658319062202852291628728827112832970787145),
(20071,223496956143212657373035677503488541574172979641842591498921,3211019118662661394639434377665255384379679824337762649566528408300675464323151362874293234990947951196023682729514775,134158660089269643732037338352669254146331784623849133747930888873845553822852592016721364504114056792523778678573031),
(6370746209574,1427963546378407379829123760978181952169433046076832706615,145517104664172684479584378808809925049863285367022863986319938255378460001440790534314331759035748321401443798678,54853386382588447228426204952628643315059848780556602623449762555268342183716654072423073465298059856250897596903),
(2314,733448417950186947795332655458041690604803839790222,14634933176585644638208210541807524198996057429033926565762658587775598839354402143996546823948301035,24158274183181969873463150882142469964291344276476508994611456867855853238681400707828861756387734544)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u39_3 : Nat.Prime 2670759993420363713068585405762966846747179966941993036276147164600672521500495508196519128243292632761381036057052612459053586060357532820094387846934071404286233465963382827608123 :=
  sound u39_4 _ [(1363471428060,4549171284698845317829706488791080977299291634779815677772260444092177702014291103588096035,1725055421137701289138704979201770218993288734014548947258581490700837632165311531063819150757723990429532740739112737142678860861232998178486062888181030825597083824656135616551361,2252748400293151327297151646394816471728165503838698186800821228214729311599388197502329357064363581956476796991499592983491073301880322182948702330176232533473044353909244368404867),
(339183453700,777346671324192359534399037844073294870191281242330585897069579494815762523746484738,578455375934812181385278826746621924959534194803074302630998827434164631018880459144270209844124098613060142987772353731301114183966427462440144780010839646237621332714,1213940349090498278263487908926233335521868764550340660218930711559461231511168813099779211820145780572994585230644626701284135747224078695590450821015197260055274869267),
(19802,4272214755488761807376739237714560164688879828865821111728158084079950378845203,1242365339888242901743575462077450875063494298781949596206292356195944802515898537329235876638776733140476086730633675395767729337538708781632774692115859463,3406665158684203450436047905029458718564758588193861828535812564242586655549865871818900458281045108054194250547282445833821105860832246778294826021005236001),
(2412,24626467053668206718361931023161185572972633716912257856640739893279030280250,0,129748175113173520843770781979823154069597360951474501196202165557678549755494385673956572206745699832595520978186998960900774815939877264743927881490995)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u39_2 : Nat.Prime 547950756974881300604655633628852474990242710947089548969300357522701143127012349763852667464765469079046726728418866739582761484376148593431946220451785703121540322295496041387433435109428654941470720676199 :=
  sound u39_3 _ [(3396,57267048199677088095628760210001460747979335862520494636269170162202528377694232878529572248529665855227,0,250544315264462466221099995341039064699245392099117295629189034847132102831524168451460302448897346391998921032636866854069534638534119621108288048644664323614278206718033193866589394011930468036519283612360),
(17262633441072,423737524988066154826594018537633861211813461792476242587455420677945809976001452211988108051200787919,82386297405883243695444249643474448580337230006608529931865256161794917398198925752352418180904661161812854089461533388742578590958710446586145507006123728149619655666902436483029064263586479927573457139,119701257217788260593496642776727976144493928070681985581888508995562806828871851664214220065715022566370879812289512088962242948491541074571062390345538962063368001380663390997728667106984985220811602784),
(8815388,175594944069712791527766047366677888947635371295738100937167697091565373995970062987245110162038,123113657884910434270404146450087639716476234269092860049063938129259608879445929337166391067929182085413191385580161697243983814416541900794398674147387642772103183965810285744179855596569,2012836246619765935938350083590430341666857415157268450217458278931505421947511746288242091766811876172293890217086320783256311431154971765063066405101170250045351355933692640600334697239623),
(397,98832535033884406615069735228378845205034027535339065658650990796958153473436357154037480804,216890657435119240896510043758087091844616153464967126834415084903314549364982152746816126160730348629499791707494227947111874032014060752059545162923361441975660859024130339297395667,977408418583531445063757167639098601145549226518608335661750603498956032459431470493454238293113429957611382060582046965838941890929659861867277795262283837542341109275334572653162072)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u39_1 : Nat.Prime 61750143033105416196889770029993543789758320625904096392099325481542153222958266440629909790252489715669369136270196963797934621293440966801026193758543606926075226945631896138683693777680457075862063093463030745486418390097 :=
  sound u39_2 _ [(33987996,10789648816661110974042083374240375425650531400632171161404400532383514760004335612613470007600982743854261121978,22079610702222562699099588777135280419712719724305325987044347642687588997271578546132893415144617914602389413568965371473393644577179305466463790092880828168587883008318095119504207195737950716348455222176162433018128733099,59013942755447586663357072375360946667919332738008028429020968657850185201363968275032295005323562794490846167662885616774415258866765527646443961576198127269452746818891152780997681757318996162244794382296416740486833723519),
(473666683,3889285623904679521773219413763588388904245381512602593861592430413895490134574900870903737020411523927167773,0,451453507209516219123006374365264671322957530051599209249034776930767885717494440875714208860505411054308352418979179379128976236081341289419823597593674993329311128498837718382064281471445588881133852968566489819376),
(7,88357585993010376602079256955601833508323770146870776786857634037414142569937115520382781511206360119860,3228220438589328576164757538674008303520934348185121920559705425111727135538547298069922636800942138834873362763640603677063209619419574928442779537745612819368953244737313032874061484724552766767468140216568,2998902938539352425706790492868494229274700603815689472094958286344049429106491282954129641622644804460458688394118459861255487996408782685111447200445093982164209023624893145607227130701871481604949463538066)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime39 : Nat.Prime 1561473121466777407503947501029271208298661761012301857770890050715745519184813390759682578460325432814438578688713035697701526173315952600776267344442887046055971860995289242358544079507765067776000000000000000000000000000000000000223 :=
  sound u39_1 _ [(2,2857342456317333415325367945291791478496135536008090339587111651603074382695863683477275253776168930298252670757741847,70003231947473985197347118685892626740765119662779123322878239572400444481568264756078703247053663814980584764893144307746396118038550850303351775757846746219864786086418234095429659963353590860214611056572107684334160460799503499928,331249883007049434736889589142169260050874399394314317920464145791263622934063097954778238526096190555758562972709776719785457572078625204832503411639189769387322222440950086764038318546905015657764654825190777213939778412558851103892),
(12215,1245783009714954634798763139266475138664000417122271818183259997423862897918510673867060226629132704057688521144257345,650622681122728682406632736068283624889874782521650948078165355459629888851205362244699131662179721247080213199867135654090398617207092823548374642108278989330990101479279356377463167903230307726126468927794187352534306533930443785855,280612267190164973172839279613210905870974998022330866970143888818768970725623859213707796814057696422113635195442889991536161391035562396938131019804644056456245785203962965791274492072268897773683471414493820366779104344659729847012),
(1035078,29989484601042526673437667721151769631377374806111898704336005695871160759228146894245524419074426721333549785944154,45398582708423367966112868577444620457086427449922353395094939601949407881349982630540842360668075316336324304552338445306354413399026902917596555096682639863000902617150245638041427579599025341931846030138143264825927182174366215,33665412688989019092393329971005784644581117447270916328447715137808237780885645231962336410188977287580110176023363945505536620465335862906561676215264077110668212497315024430359360925564668392037875584166315003045290337527237326)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact39 : a 39 = 223 := by
  apply identify (m := 167) (v := 1561473121466777407503947501029271208298661761012301857770890050715745519184813390759682578460325432814438578688713035697701526173315952600776267344442887046055971860995289242358544079507765067776000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime39 <;> decide +kernel
def l40 : Rows := [(74013238303784642667776697823,5,[2,3,47,149201981,1759080476668686791]),(1759080476668686791,7,[2,5,997,176437359746107]),(176437359746107,3,[2,3,29406226624351]),(29406226624351,3,[2,3,5,5,43,1583,2880041]),(2880041,3,[2,2,2,5,89,809]),(809,3,[2,2,2,101]),(1583,5,[2,7,113]),(997,7,[2,2,3,83]),(149201981,2,[2,2,5,1019,7321]),(7321,7,[2,2,2,3,5,61]),(1019,2,[2,509]),(509,2,[2,2,127])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u40_5 : Nat.Prime 304022896430128131318383130297668316538908008594672671150351560148872193630760390311090585110773605067 :=
  sound (valid_sound l40 (by decide +kernel) 74013238303784642667776697823 (by decide +kernel)) _ [(36,846289162955670657031028436806175763863683076369022,41485214152190684225384878587830486292000764038398976503515807660233605909611977388287481718906408059,67281008573114047083805162467217287533335388986070668024610599157954273482395449761801004586972031704),
(410539817816018,169803661712609141366780051430017335191176431662295,3092949079513958390049944234676597443294907412324912060665466540893631249729062107920547004966069999,6769896698471776937484385983512983453362799244533427720206166288946968002658638799473593904524478469),
(48,8808597108236798358218285992560092634844390,14830462146388636893478048632221266481306693728003887660522226288302074707440047846927,11219005760794366047605097510618584581255260987400817068645286412016939546428454742741),
(11813,1896535652557626294365737279574622429473696,142191066947236210638103596543324174867823420281909925721633781015674192017110713093,215855249577442342923828312100044048547507365540890028131681982798029521772350400623),
(1528,11915085301271172788893325522727052714627,12337074743460164898087712128564618685243925693411617826321132792374532012911670,26737740556192890867707016163035080636544454324840165801349981518638292477824729),
(45999504661974123008,84588166913487018281799698265546142178,2033195107675029754826464438300789084256026202200108054416430479667248112350,18681439984335799704006935235356615834559119378866793966410964477724432068648),
(6,18375229973918810160878159991,424260568132838178639278155961052380906421843928929851778,226495881856001969520333526590852777928493177465686340480),
(42448320024,27102112638218478214040565154,6494452031021707255662684711143176314373029993813171914,66465802776644961556346242781609383300241227368363794431),
(40965234,148594175716203475919434,219688611333939690947503783276116652551241583,1204959178279157495882659198192531749701124721),
(1208673,13991360022544769433,15965961401254438747122882851899704066,23549977321907606719495337555221522037),
(553,25148727553695600,0,36744541524675601305069787652658)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u40_4 : Nat.Prime 25546536144920626785829256675594005805303383865366188810848115035234032342895982801825887725123408943088160627939589993976607 :=
  sound u40_5 _ [(98,565882101872210444037459206229299614482754354251125184650260458,8569108341247844501323108654940709479133890672865565426208737849840823793347787163846600561020382129908964094112906710378463,11635292241409617774677276409212743252426137004680863073832072981660467260522179742235616920983702276880601882988191150164856),
(2131,64505487842580052659695535738994869832442139568367893636530924,0,120308667580378052614063125765916542164823947335900995668623684627119424058662750650626258217048714415903403985604715876079),
(588,840526945391347653424450561843778864473441913730138087873842,0,95440286695507538327713732601142943490002552583278288659428473968792834923476005099082315969754504951080020054828317081),
(64908192,49742717037575911556303696803938077820181213086334885779194,184555429862972829492043714766291860747934390533528378948741177989375659829023539731665709492559877347775469272640899,178541886214561459303168614390914887471190526399326983019442245805802790545191678579389817696479213927626691925432716),
(323,1143943954329420427784894917159490368167889551396176552,2630452414580283431769468022874186168676862457481306636265878688972676515757786359143316428235295539599489093,889116669222938292888485453347450449465484842861099302971549674358231476716792760274639838660454552082867404),
(32639,39517053228484138917131569462823655241160122195587233,7028111251986259908089285388839497207805237237741235089616943005975733197705589192819666026654705339213992,5717076747038672509790301085503008954892366720533335861839137679714672049929565942437003824381528855847968)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u40_3 : Nat.Prime 436667353003430401077950633380721585906296713093704876317646173768300096607305206031307224565053615730546173004735287323227316667330386188791296884610336152202837094249 :=
  sound u40_4 _ [(2642240,2333494359736907085436635716268769516107645195703631690858780044585566003493719592018,57639682765549031660212045314092885571888373145994136085828904543220494134132688785669029459624193499260795108271902028071924802801926069311916590083820762266705455228,228585147766049250675573965720818654383540157995458847424703039702933402899182510421554150363620485433105051719378558106844791179779118718376394831538179278046425606556),
(2,569448446488354423291240341612593640086734308436115760350438558658656415182229507,55318096709693024043463183143077033174235996510387220486228607491373715297804712923545314886211390734258610534833738376592125803846034376967045152682941824860012,47318464426955783516457672375443928728416247493896310325109486198073599170075159785336062089165990001550834399837164930751584376746132172316382647034484994903051),
(35901812873152557841,594146491849927292872272789741706969216951239009439243297138480113201964498399741,0,82131904208331665261822571246160728543813291154754167160158119466528634440742134023388549619138530815126351694661904043529712348175212701394624344388835065054901),
(1413448,161269077385809352824254911423110614718499535873459586846426356804302195,2222562537747970360629446390417501437835188772160862246503503030370568329034036156669368672565150279293025132887694977967947689168801999201720,1296674799931888785202795540208236978160145800737959474560969307782568247435508103830909421756175864292659199031237515156774436239227570355763),
(63741198910,24134790722493805097055210794440731311072323414539266649302600729655,651500481758912381632890752397105255863944955734832317178299109952837330043931425220361531829555021543860150155825361737822225899295980,139461321790656212094052152500992860322094510709187728841132949137997843685711087159156332298580424146899974806169291025824352430077978)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u40_2 : Nat.Prime 26554590934734236255996695246532281160452794090478002512738713650955992279366778175842271976377210331338713275866858663675933041388208229655360626052514018712248571184132209146988045164979744597720008191211023689 :=
  sound u40_3 _ [(802648,19599491759455662619824960768638727511926454113158118195942551224922535051912680891123175351359726250461890,7722095376601470656960434447872936751798072326301428618061495977893279445837215378230413487357182157947263985563678377989063999275697660328231247094121506588644196850937429706707353637213980064484841233155387985,6496752233615810210512855899429981057441271771793057855307801350223390318801828476411336140622991731906285668067765761756180848044120202470756404087708758981588131869200724744555354638674364543074496025712482489),
(4819934948940,4644830670197835975613816560759880926739754765612219070872956814627312404613569522298490729762500465446,21108899620777020591277265766139918542842737462908742410737963532561704582553591193545192178775451009270861707438771037961047139972006539108227996908459760116497277731237917210355455442484677041938807686617,6483537240666953917251725142410355127800691757432122631773667995897701777255421978432079988298026217607486990208427782026238370645601820692491066800160783480552549761515636809800833733535191586173717290090),
(14124406325,1396383732313673634227542699318757227160567730731730113553599905089820739683164922156298159150304,3726560223903792440559126484003433149145414809090339244009962244487018699425640347937757561560888806838673802789362232206801877683884804737530493408458582970850187296113914019041574623749613299,1118180192583080220723695283516276633141837608929058534074194667397568037019552972595083768947497096289626199511367163394373791989525671373546800780705171992400744274121552691065575649376916456),
(1112890370498406,60563559571530933741592062882863958973623331386215942194812586211771475337687011108223464575,327166768502988989150178377941664948648488701622540618345557186908919687980465089666302899843249972119182098757087681278601254185368944926434517558048144831214406487921214637999095826,393754019928774533379200096525565112408582679339791844303427991998452378245802350896976061848059410793930269668253692925848539388596193725692493995573774385924015927037530950077386977)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u40_1 : Nat.Prime 23078345820154446424996023777105986414532631164027376520648538574315615733745262932588651102425407766349073523706376354755138657748709423460853146116158597597529027673589198358241400351964522398619310279766710818254258423770584138647 :=
  sound u40_2 _ [(2831836,9741899191385274442317613660421773997317271883663905776157347121198929199268037373990037231115259888493088926147259,15265777983271564874932865330352953952780677037278958459048137276796294769348101425880795237800235025877485701253278315442245901347789300437503545493002701591765114506923905592433271889025048629582531672966841036957579250563843147429,14420914703929851146239255570062460281831459632008934298870488567558750083708568082061561006376121340999167292558572361755977543687076955979259086463135032043456510449197071491037728992965542712527727233525531672508868537328336645360),
(318361050292,325473720897455645092571774205644812798117354568040192197753376886802754547456323962971436791988594877305753438638,5089538562117629796844217300031360249540802562282923063317133003162146156679638097466698745509734089829814412389284298234233260354702123691129676244747345361837775772335143571451832773640871221188286409494505193801811344738276,5511413692620689956613827240014187284622230662805087659964473126430340616282916732261303569195059342839554068286744866972252405923611485070671501221392848718968084282779618432876235257427896287261648735355703732964098593755020),
(964,332919853434098875068780474862021624011803161873276410620275154906898586862328535223350176697402414883099690,11424849228267781497899333689236961631811122239134256266772776426919072797016800439644715919497937550675692956518239209460032462880970155027786150136851232876857706077025607925224916140143471440171994131290376323305,9737255728164919004263392919837905345352710401386142036814997217256768288021298401052336602718015302473926163856200783043817620293814003824848153626393336791765334096508677061965242036075586306311435006776857989203)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime40 : Nat.Prime 221668497657218308159026541329213309652803864217495118180129384844020030761347336761116156794538504264725239332254747745266089821233177142667248561808409981956066230233014355975305679278262544400113131847680000000000000000000000000000000000000683 :=
  sound u40_1 _ [(48400,1147795730274807661052446732026860418962362484717813565147320023488789063416623681207816580689271237131359186121155066876235,137828492620943198699889655676373485326940144071823640835976609158901933328307040130158794321181513688415907887014314077244714030279453697140109342603217249619233076441682678956806860307195091015332367652804099350787438860085003769713496258542541,159746853571433777936519756271904512150324749014989499307593953457864303604136022821288710688439249190882872205379901823417152096211941883961197917110167503785599394231436256401805906143966932541505812710097347235754694006496025143853976478206847),
(24806412,3056270314114232366226387060255089705651414001906475646089206909748560659974783214394321991991071699503278909867802528898,4230510243348431541021478668113048282083703227299399240247704282492852228157353562079309800571116059949737137967330745607870645313490288808904793944223990140744194794675285018153410513264604294284333414244566705085929621279565794589570631951,148360655985337882297222287846722835653508021151170211768397927469547857506574089845249383725673469381544028667172382507116156222931415233391993322474165643537416436958787955627720142171041753114547853101241253392161704105871614854020392086),
(8,716871919717416407179245771743910797070995005308364660462610079746656849544869133958013526620598566430511910395108235,172914659695333681734432603045847335084495024200833026362370379299787511107125870060848906785522231144948038529000822055843911326295598270139746742549270913957404682632991797917478428336382912694028390362200582062319005079127369081312,18511024849208172908638546500814921663801230825403163048088681695236935664929084281267994434309714902625062900019413551064320739822294978957358950498994464760863863330244200952389997939357932371785649967828421198717160071884590989542)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact40 : a 40 = 683 := by
  apply identify (m := 173) (v := 221668497657218308159026541329213309652803864217495118180129384844020030761347336761116156794538504264725239332254747745266089821233177142667248561808409981956066230233014355975305679278262544400113131847680000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime40 <;> decide +kernel
def l41 : Rows := [(2714021736094977457,10,[2,2,2,2,3,223,63697,3980597287]),(3980597287,3,[2,3,663432881]),(663432881,3,[2,2,2,2,5,11,19,39679]),(39679,6,[2,3,17,389]),(63697,5,[2,2,2,2,3,1327]),(1327,3,[2,3,13,17])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_7 : Nat.Prime 101984348168466067758242511372433040235123179184721 :=
  sound (valid_sound l41 (by decide +kernel) 2714021736094977457 (by decide +kernel)) _ [(1140397081,34894025311578132023335141,0,99581856092223974936241633625970624502118975803371),
(341777127,261300842763332638940,0,61432537718709610301582012100187172018475),
(96409784293663,54246058161886584,0,23073853462310541636058065097348)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_6 : Nat.Prime 2271783054450612285042047464864225188551223848408313817330006849305360273493110550653412499223432892910345473960575086949767 :=
  sound u41_7 _ [(24,176911081946078994331236646165437355706561400879740340968008515,764702424222735058580243206185100865989817896099820102073589269321467048873063783892595950590341146754433428587723614062231,1591341167440096606798075803231853378175418666250390731404655816878223875958849140117717846273239079242677542630374388599409),
(1124047546,24273323424200489217502782303886856814930057172386698389505658,59798995007857642467858213645518569073603423958051437294998515150509391117444341895676041876579507732349047455426803114170,2991379542221746139735594403840649528761542395117020855851806483035167444015255439465253376843206260141563365150646479606),
(303490880672706622792,1144415365027631619557785487106422952657824511885378293938,6384714244617205446079977772569844147311134201435280655019930538903216451302832728362602536507444550152474006835,7474848436763058051602409743272644053307890005547644866963205149435885565109724644192998486084835264388808559365),
(4215723751336,41135490834620453355541913140905882254662589882,207249081683092761478713482328035793336488623791446979732420265566863989754136029252807677506,258304812611736349310422383511570069147605407910613163640574219116084914174910546846063591352),
(1958611,32277060381162943098565170973790980720428,61716646402448281349921779615889273346941318971756914383175485663037241002286058,37763419422563493648168284850466334230821629864144708942905926648858714335634705),
(1764,22971747812187632982211060516135629422,0,6343310628292754319279915836375491182148639989027522676217089842808286642),
(55780452,326218870500802888456320538128961079,13985414624392861321493783625887897453768495107560248467001409427768159,14179369852935235472546757171249223446139409500289552944243731510158682),
(4837339,72490050081478115770893240300444,0,202561994540032169042106295714618197895830269542028177199727464),
(692284,30372343016259466621034168370,0,50828589366410063565491504703083387389802724374915785205)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_5 : Nat.Prime 467538706787644110149110248678704267323085895473250644811829524044011403309320577027847783969113059836510218983651490743325754956333337230638458394808221 :=
  sound u41_6 _ [(24243541,84741078981911877178265763523082173308836790455422355816023465956000682621236,0,324924283681849975933596071919698128808857170309215593881964253272461311195875881442252787731158134820007196615704754077465991915857253392935088549318699),
(31817903713,2005073298194674081802142601899722479195502257964353596249852612950724997,4624150050391629548917642760787721366964031944065622005160792350317307417191654318497134866489709503523904423685430316470179607778262425540336056,7022575321975995869939635001040079127604797643757551985360099778090389648542175552737147756533197724298084900335842716615339711598578363517345384),
(31612,43319566814352574273181593123364791504773076408522296499835526846666,0,242157541063937721168146362423294408497096069718199326404179470121136800640677402360370901627574114904486947913230940688142274718397907),
(2109945,499252487916350087020372505899359477891209183878320248073533637644,1175261776894987710579876845367527300903099445869559286145532414164473470519506788745724116973465351142478854558474521560653389886,3675315375832665849930585203465149307380648652237460029862200624183530438703242924332380388163759555678793112573990236904878207631),
(4,276952889074737807218896853878407642746541090154028647294203055,5220638591384651715406661087667431475043035026234091907619170119652388447475046697159662611090101243308501703436457480145780,3217598663369467014062547937442984648028233705615023583965273671032118827837579387010941331553850568667011203458739029823237)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_4 : Nat.Prime 182360366935832472072043980010899171585772412221807967386816996404745067769206860042393649359579971471142983410803480061036420755891105611267341824750263147637805399905601838873517981 :=
  sound u41_5 _ [(18400,52797663833278995790517694519500303764354246039785413053009210443164437138541025285765063162,54590196836021771671732354679475609056326051383082675325284093667530056347310151518567273901890649125748991835533169157289914623429585872912194974774426866932513687038535963407867823,114694819751251249580836960159398958707523463409022163958889235680138954684120411401260050640163463440659124492226965040580232729207857045073027373986458829617261576909205573851641708),
(689761488652,297843174263842230947426577353141575613816795330258004019694654219143165031065484453612371,0,3504842112483230760617541009745218982677625181416487261731243040726797252039490480985551399701575067602064039759084889056146585656280938321050840403883247035389465909219957026167),
(3114,45471206853999217662918422907737768051323947840044612423664325084161464684547527951,9154078615582512344901589213521974513597290376582736699521499527278087591289822627381867081844130012581364862051083002506469771842813987404471961267915397511917314847,8508368346394716485100140402382948999504817713677925235723930527094437504454884104692075673966410032993236767587120620564432919647945349272336949367508201521096484229),
(9869099149,8278257435521026853061343723415900927505788327733831834727903214107997338266137605,0,2167827917032483981883301406865801957149471553833718976165040875348563043936030049864760375554254598645299478864402715339949808820221756677613384287325729996883057)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_3 : Nat.Prime 24981666575401408086132980887738532797235200877566042131462553072854375845817097759426948330187440541913041763080845704906155684431429708349262362343636443111074956601944487090494173369970978996633962141923393 :=
  sound u41_4 _ [(3696605296,584899803187855324812943370183284683853256149626988609146262188210400982422555035215092945687452310378530,1536414990060721610732039476176753165697644181656100174236106891176390885546891934829567538270059448127004117324806708487209508479754272615273891869176270795352380310280824251385895680530827609791299575993402,9557435305373092223173175486139700624983399192350507343627677031538534654902135419654265992122117319960583459231209475121413948696866653467598351254106493972800242005588507965241774606281130895950297839998402),
(1500400,9255479987290377370892795120191471595498338010123073448253103260773684211806390668097181254447491415,2609960865245634118687304110961633132537779053661697172481715852528608982939088438130959343415266800729152195263526618085035484607041745565308028699261142374669802516287257013208387081865345112388427,6661777474223226281836414025609362371079279690501357965128535412245762461820531093460548984241535112351579901408711478016844229477650890020207281692250553987545475629782719178339637276983075935528621),
(154369263,8121515838013399486462108107005728962925857105447280776739202829219437061677381779692150006434345,0,2333059590006439112599817719834585025084654145829966907348297990063916726254525150252016463496929867872478430236387879810477254051374669329968997771562723034747060759419163488185357321520685507),
(160,681728534788686572482244364428519146380651983183732353847712183171876118587395288005142963479,2403110167717368535430024092573804152522040577466967197401265206295979109416643094173574393354997901338319406696324842901497874551697033778607631228726841057756822547471046416142145895,3663094896810362276114332260737565606243995630745370970863627560138355264924592728352834840078659382536890204894715059258021252379644289623198260359413658198800396104844957170344312448)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_2 : Nat.Prime 265659977980848406150898846179174347694864557489407194899412369900871243469524061479433463509275252595623880275752448882823547812399941554129151285497095719590229372736237815800828736744127340892332951568219027296389377604068791 :=
  sound u41_3 _ [(107100,1783602840687353329516618583934738582914023494164022188986048845560210477996485408175791383002189875124350861253819,136064060577388161914483799124458307916168450839991280169533438812212896914476635135217461122253009185234023284738986110594327778653637779778508276846892970156267314357801689558921702011961914018548946494629264206708400929866305,220527557425599785455523563600366242156024650748415699402848805242031419013070028951482473336676180282502840735107821150454261564843700652705096668514106158988671519984716577801005375754906570754876069625571594461460696326015524),
(294429,4875400979254286554098363305652620071643008888218348942412786242245142884218495189180250821868219862903167389253,1267693720813535522767214656922998601325160586616110011474700765593446375540417407249278822327261137388053938414073980826213478795492511272437622527268969164726771939028245512848543511612415405143615065465335350151228878542,11331890783360982819039855157159434128990479306354202504479766666801220919828396397275259746961590968641108759844130239388961317534154519951748932420195291977527363761975999287467935322248026642564932074819851771229128516),
(337236575,9824951825867811429232355001783275338796051763129175243724379756674001840954917672718171985015707884051444884,7151126039742138681491878791674198121150164486693678674017194655368778028449056609846154468900122105690430012751758277356687367150938301495098724508137888197963650274746742500483089957696261733372872039085785766408300,1821726710554650626482510409986226403553228637113173408838246766144603215591236706002522635483817790242865796599492501906002679566158540176813251134451192295218104384061281638850758060087788057354321899122889634480945)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u41_1 : Nat.Prime 40203759031722885884208737246063821578141405753482433602980530763896309978957811653614654973561574061659778171083103786147579148431348477358702133490161888446219361649203458415371766807102090460794590976349135288271589467992460767751373 :=
  sound u41_2 _ [(167,22083037206909975410863599276264818386402356501140719378580346181927599552162882162965943325130016551634092373265029144,17377463490481290766075835194736901592357691082830662404233852999224935174250416536417817528766530534713152603719157224016328851195130544737467335323486637969407348858223767433648785018073465001391089831682442964953030431015273647200453,25086394552386169710264515004154475088986059308611537692626720482776638054224147904574677956810791590444254793311072309416224623761126323522949907284110148032700531568985402567043998722431956883318552891480645526185557925660216577294895),
(394,1507927206093854814751254375762946042300624175482448366892993764399762621562511656453494175314316468008284292569308743,139407687151711300519041220543516516105688657657612307870178319889166593696189804261831468098913380817997434610737575725697644473654218708346639667137243355183665967726140245647315435134762140951890463331341071464932921237131343106537,227721720639817879613624606880928217622587261848193866339391651602194626097822327796535118535476012007089185670612938502828965253561116388942857104246933733790583077157203318248381831524395946324338437407769458319470480725011322093183),
(2300,98837158347785508140411991668132389128916238044753685681621300548162047052917590222827399493671990687032213079073559,176924681451682250245507462428298372379094952585952212851725606031148814982835354304780777253735543698705007094361382729632715660771080477740010305695192654215752987475613323561284842730621801118366398912872706901920518334666779258,126576135052219876169990506132314613882128671423648631534162135630985225323305374825404837340781309778115409084384603301193635133924059700303361198897578448396221980313322670143021206119542500376771780650013610339266143383293786866)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime41 : Nat.Prime 37428050893179644634346948899424628146190701615918281275579011772961809121863835661743492828283618434261071425842495307532244480124934269761600926422929031206568723144386660524319290335402364168163912848016918183936000000000000000000000000000000000000000139 :=
  sound u41_1 _ [(2,30410845441505968714142275735977669911241582343402132540648547548177102290126265780411247844260101109412360956165890823760126247,19486093142322572012051989182692133398302416915286415440484053691223219094252852887475835114342597926715075455615158861052899440318536591761020833792599447508441076404863953000553476688888236125535710057022450058182795451235682972148504519983797585170345652,9044178787931518934671536719564104330764200672678661704216910696250890648433306314344293207694665293503073333644724981019112835053208788498933057992728173893411845539181333311570175786075125687163457488432229315168462656683468657932099713826580906834876214),
(994548427103390,485896181405310178839222646249693153260838097532021414114515520358673554922919532653252088648077556444849542324525523176369377322,5361666739252824132741874651556694096027559785146035247008742272508796550498605248790626293494917275013020953888236396468303230701755655601343421588729482127196248327015314629352606622854332748018381858011591906396085024161893090088038361324931780707079139,17476776855248885076852780876006194702065158245587207253803082520110115115084565428743021198959429473510400537475459005828719376121407314803295246266242084051654858212789029672753033194270947698571058743832537704858233558979883593690050776359658607286850745),
(468031,17020677729163328047549120375823219972545995271227790461492848952915010822121847017784818681268755363193346130370341473920,6368886457942934461430207289199441507974098663977364530702971903669469480022829497070608001567355047636393957768499598441523508068737448132410363103423151868371883085408358590733403242148716326260935607726955047183410277709306925998355756068,1719430203180916556225707405779189286749632094793162487046803968891419392806754330766210574583821934920518896876757384966987624384049243919616850088217973248078795757536105229564132913440427343449528338617452746964103549736268758284400677451)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact41 : a 41 = 139 := by
  apply identify (m := 179) (v := 37428050893179644634346948899424628146190701615918281275579011772961809121863835661743492828283618434261071425842495307532244480124934269761600926422929031206568723144386660524319290335402364168163912848016918183936000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime41 <;> decide +kernel
def l42 : Rows := [(15527980172044009477,5,[2,2,3,3,227,880949,2156928967]),(2156928967,3,[2,3,3,3,197,202757]),(202757,2,[2,2,173,293]),(880949,2,[2,2,113,1949]),(1949,2,[2,2,487])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_7 : Nat.Prime 280738709778848032270494724298308063662888445174047017552553684683296829241419 :=
  sound (valid_sound l42 (by decide +kernel) 15527980172044009477 (by decide +kernel)) _ [(51625858376282309,730420110186890085577329228829401832896,13380642963367473409034237872807737573778472266054672229211301592543193603628,273494893656636638668231683124897576874643245552846803609737150770760828687786),
(13481292916,8445785097530949337299364178107,0,1486546369499625526563512288014592683056569045084718570048692),
(265356,79535727377111192970620198,0,108505081415431095202421321170114597102444568211021),
(31591,13838802074982778752469,0,1463352173657381761504287071174656878111465124),
(2922700562,211657582148084316259,13912640349028563875382480418079719001023,30693576747169819558703150723106713568719),
(1060258816754,8538492307935990,11760416413596087800925805577262,8175641855931636577049589030645)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_6 : Nat.Prime 4680601193820460648504544540888602711640785525525239465042326419501902057429884479511153262202318177034277512843404360533845889669833 :=
  sound u42_7 _ [(7136819776,8652777371583309974057366748466569159167961533069714985018823025647,3605721739014311067595696868856903398170170908496029837836435380713212664958494605351122570805738769199554709524374967676732304646764,4373730173534110687332778658711224668009886315346273440185986680322153021680797953694920972366153847136365588120043127520543533148160),
(3884681718700,61543465321805847363417835321429073875518876965275929699057539,40262013089155339586704332770783325675780684973784145203708253342386442488978502977089929924993585048861385655696622635104,160213202007515944756934047009715207664075388668791724227593497303917066230263304747413899982172767702708399766841314440692),
(11404210503,46738581832025339871035907761391069982293680410259363213,0,132563987769328106742758228564705181225843613464408581664261624475486203359988227252914813555808877792775630825),
(35280444,393431020764659198704180615104132684177403489929071,0,3786293596339637122000450216197707673313714789188711320722442123535694379210697039253038674650197076),
(3,71400953306465592889955956126934664945616710764,0,299275400513280243796103853515790348398919827115520122403252613061018406627731938410509733801),
(1271195523,34555297410888640517813522609721009682090957685,35500803004938286265213096475607235932845743430343328990635819773994270988366732649646797052,32642584887229394863857195986477843692495359080790188427558189453166995683495567926171318007),
(391928,751530595305669540595767274989004348219871,84207345271671325738149110206445945852289339750686449330358210014696479175357713191,76834644328739887692137253456340683772516041944506025899883506420862289256500341920)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_5 : Nat.Prime 3484635862707916915455824552994354250533005083308928609921609844448293147906595642864786506546813473402108757016778903800297857221887903489058193014880551 :=
  sound u42_6 _ [(2083854,235975693223166229311001573860341626324276567660626793284320564390691356479415,2617674724327446390082062509186349619412567674164704705012244527132893887868535079233222513165708064557939188056389346405819688645911831376006722209832064,22489564796155133338176103740077979428325550891625416788509473748532687592099002439851688303882244342687888025678927210189726434133040252610190135794714),
(28759,28720617380355031720417147524336332687146187823522938428376675063752596665,536914190467729128744820829021188047058606696966321388413574649280274441971129590135382872175968079714744878890317957030177997055630530468964792349,443993355824899429888926800440470567246149387446471036078809110941352044642515116038554724138978570914017819941610468105116711811027217441326081006),
(1508,743804080793399135765810901766099344844818239805408693563684815982078338,56822199792048437686790252132370968846284094673410139230124812751849490611995680822238718932709886988536290094396532167637342177755021165108100,20747697974961405947020009892705552010518306161841702558605105247234432618698842285888523491796135952884168898903048350917544041395459457064579),
(1780,11528043338122624413737351620477832133263996192494305531182952872637018,2509816370241930784402048665878596537881742058206360290174713495884425692767131319229765107368934074179696710223935363475897684030908510791,17703866478192482161974489110533507252100658377916465578159756589933977252550409570515932437554751533379915476946939608284056455041883097732),
(4628,302477515660425350515096448485477888902791051441570572696694192802330,3264774714393304657142766322092586606007820983837037918245832571397669397767769416573348794143435377314099049495845195418103646690494146,9989587639925020955570690058356549981097651319567323979982278270964007240631861791783662311559658125079616373654512346818845081246576944)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_4 : Nat.Prime 13147743846491612269136596501256363049336243309617550556609534274901753677044642972344662545787007871835500888194340532905700859088813974798137009312025960459538601602627007 :=
  sound u42_5 _ [(71276629,342057537361062953314090684206175570676734131939630650689422847686897645579166062685265,4718143865677637253205078490597028331852221546795725304988241943911118815487702629674926802396708409195857633455990261322797463650181501303206247344244028301435233230061987,9438553525251105669230317185421068293415671374245875898515955988203992848764092635453642544778389664804019120055509988317606772377063417404648395491284399747646195937823490),
(63,32720069240806933965991389202335207220996010236266357486649517094872825155652015864,69103914349395033645064680346780210198301456992456004409189428755667058061351563607090913366849405018946526912866355626494382340372806930103454648230559092056323799,167199953988304434663974599119572782712910953324540888250842858115495034776876139177635068751152795390447496422754768055988740371615821053694024408092133620580962435),
(457152,210798329857352083415249389881738345554034789595637588758627949441785930993198690,742031841642565327398138938297933100398197127979149013335596290977976501916464356246759383934054099353128955435203850957731111692996865072412808159797424308582831,725274220985229131537803028966658298375429845640031592961321799470249706667000755251489713189808773574203255992334354049586482648066843882438211764453097687837312),
(1838,1033818460580964365271041889311377708655091867166669745717106878766186149929279,2128969235857159418983762536042272469906481765598439196868050873112421169052995678742878823593514351522357818759042155841395967142814380589452488468446123830,624613123165610823902100143236894646014718134619702299807993633973933553725253326754260882041643613726639726594480334072016554914790746622475092063970945957)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_3 : Nat.Prime 826490112509599842086180385490422816344681486997050367541345769644764570873152656683772801379268798210949829567236259859250086482621945116590326527832914222515662792476796114322916008012893 :=
  sound u42_4 _ [(1561,83171364062198633532359608580644693004751952526014414772878789106153488934343332606360811797084,651637936071866601361255804888421551913472382959215880767338224842857928147262961437522544490713720388818810034150057764634800307407781868345016103130084653271231085080281606681640511460712,204850039785354608409796201829308240096928965302730424343421334082334579007655641716555922925516427533792362883861830364207727996376086680220812340925505419064320680669869331678048538380779),
(611,1371798453067285048567465618187220346220382623596352037733222310985680001037500454243578876516,59059300886902676941890209305699080898936145557616280253105081974301947061469602653774097346422119509959660421203661580039842420600874347327696792622081335605671601706219545572587385481,219676256635000680836011853330661671447054088320814785733602087332138479593967718776577021612224611395495328576716834614099477537798885764850555564207979587117752536738683012547426379780),
(77312,91618213834236048166890033762293740610569521333515449783931558515269668956672684846617378254,846259123944543767558534176021380653874482960842685473748710716802297882709349381990191623567753548491133890469152962792475614543662212873608763980131805020093303962983467325202967086,365395022148664597466287784460146779150566564024039887701765320504285739255870889752995311220731572046590610966888283309371015667625093241260627805407513589024341529064281507968043770),
(852502,190403420390520128207501897615917498597862604154351514000932878423413070407314556103473983,2638139614630688957728540275955587735519222926505942128218761520962246383949260078747616949782203250137450866597092126218264676603767870902336658619467719844888775238339080676198,10538691990047790215669552576396641450880200566679726206409236744485936578507823916097046195120946049679515690127665600943256744738999930721942150795472962598613937303806631992031)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_2 : Nat.Prime 4813997079297924823092812514751062517411830030937680088814334810397449352857803550217610449444636309764107120977751583458490550783002554407134073594402445949039907297038467379619442847094002146500449217 :=
  sound u42_3 _ [(4,274618312920845137278894420120284044145426929536160759537618132333684442253644305906077425494569444858,2266323401466655558374658214752991711111283934007060468798210377854267898553046011192506474562019519053455367466984075519743417696490127428275920260559163152430646000260330457618478163647992328187130469,4350636316182425180618261015278055034199516976952467506831331494304131493480581682990374577635069163918954466363438159083325665198702119407701352060501783335909411301783777282816836642777224912336797626),
(10396368,11674040579642186315223558042054997543801578075962968571404310791329681854958282561381645141143952191,128745358026580153025911476522131614320815718729147256116802751400054894263215373368457896865696079313767387398241540733351367426671689573357049635312609611529178606264938630773100090715691824916030337,448324390529130286134029046015201530815400526902491868346862611482666240633783762564450986653489688640854572289440784790648055916284324329220151141078749721178503343476278609644277952387811250090364856),
(17508,38099421017101692347262040789527238895081652172932203758218737512248229996823180064463872798806967,70132528206379537044820790598344317786821308482601806303286301098462670447415674069472714317017726138741647313506597529181873116091534431650255247976873049051004648887534913828647539648001127725,31151412912520376669035287116938127135315213933356761904717629003117810546852547077952714118503724504992795098923484224332069781526350054663939445330915221678887600571925724514878308969005196135),
(8,124487244360583492153055846867618061156221403802458514677024641267442828006091993622924543020550,6112031932613257664764262076412654788903757027881063981856555825293662498466882215911910162716229916636188832167038471939310554209013426839458208202303282082510004660731765035666800160001590,6526388199608548805457011876962592300226080500317606055360260720461278741684941113401123856594385846934225356298217628008908540126048487612284115419768626145161878062476015598039376212619595)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u42_1 : Nat.Prime 459961883233948249995097033381215727232147191854920359462367131797397748698362208331479864507583150249790440916447636907520628150499081371856319649168479264502911708238321359726555431654712146743213449142479896032915313 :=
  sound u42_2 _ [(1119,55734905963875893987501453702029437478750086393150242574341556872928336479694944237056857381076311564510420184,0,269087715522364849437152590374025507648471336111682170603582366460585618862278325893339642460229611351398911498784144581659234562149120546105820086291247928919252482656608600020290621992466073900743159685681924928036501),
(3172662,2226566111497016591124238173609565889780016466950626911356351329860860740766110727012425648586796975680795287,296146057971004426114057052641870336093135678041272934294375711595218085864230161513469148606268740633269134953428369414495337877827531180448814002069100064966071051564703444690460985507781978654622594238602959300584,52499543503456892698846720042421986550865047251412572711368175022379612359114553621100681958823091299514427986532058329335668161724420223812119439292398402954264633081806714449713136874978389449589359140980939638102),
(26913001,407724996292527924659442614947775864827689056346962667001974058467846742519044753072275150675194460710208,20457445324865887427368175663261229556699236692901569477544696319630376775314177275457227022283824365298317744852010502340301411673747522318262906480799675465375287701603167227352969739317049986314427667420898,121167261228758895833757723917595362420488291001956430835039362916723745343309208048449651437485976532540962520497736623628253967162344571703153341458595163392082408515124044915019420534298098166221335036995371)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime42 : Nat.Prime 6737049160772336034182450801896433066314326290865290629604222119133125641935490419113828709091051318166992856651649155355804006422488168557088166756127225617182370165989598894377472260372425550269504312643045273108480000000000000000000000000000000000000000241 :=
  sound u42_1 _ [(2529057064720500,10375495022412258382316326084654457212733584292450016493463863199169208570771085844129414326158220922836005156017702725809217756519,4368167228282975875340514014854474900259841716360367760996383445325748402122709533461565510551448182266547380959528708788011495017549860247679996131460130883784882047302937268335906311591170004166997294697942968194000782778503522890747722756217013795839373071,2903575366959219889829305156353368983576495106773050848657767004951026040769953047698831712385567416069938435441787541931189370604474011112333821495165591981323498823298528786357653634999697797511726596850958773931708853207473555793301760910708030132852048697),
(2237106801227103540,99159337320128013548988191716244688264107368069969199461831335476590815997747860476255122109568478021757758408049933717714,2021730589020709211261196503812574156185457703737576916873590238190408087957263818229687626571943974043363405017119634369676424215516129383877979037470909482888072936232909313515123458219531640501864714187959926764913402544079184186144640070174,1240599039338917989180639476693520622366948495896860123679087234749731409268596542236778152506882446006976634648071275972415993147012532672631485441258415566879120377762428600790733527453562565160009628346921604361849252662462343735673912299475),
(2588824,106340229347671238363033927983858869744965067172292738436727746656596560635420048907077194483134162643040503442402,1090366926302899065101565261995160936010185796785772248198307168806574901601398890858336477686786029752574656972263436248739346740159662253392599270499430981183946875087209266131595452067785367144215994582694020660393178622806,804311939642873761497653576753609308493976186774662476059700051588163788686026320082862388483746781963034019066867806607172196760504843425440941346096662281811703864299957324972667096234636320631982889529583410943494547461728)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact42 : a 42 = 241 := by
  apply identify (m := 181) (v := 6737049160772336034182450801896433066314326290865290629604222119133125641935490419113828709091051318166992856651649155355804006422488168557088166756127225617182370165989598894377472260372425550269504312643045273108480000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime42 <;> decide +kernel
def l43 : Rows := [(170854391857676581,2,[2,2,3,3,5,1451,1489,13457,32647]),(32647,3,[2,3,5441]),(5441,3,[2,2,2,2,2,2,5,17]),(13457,3,[2,2,2,2,29,29]),(1489,14,[2,2,2,2,3,31]),(1451,2,[2,5,5,29])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_8 : Nat.Prime 264564803190364661183653278422317633006848345987590281870282928131720537545620383084408594063991971572579170314717 :=
  sound (valid_sound l43 (by decide +kernel) 170854391857676581 (by decide +kernel)) _ [(889929372585,2020095445119680871937596358810270054268659408682599198037,187478500695658867178886514328204559754925619542718976640778341324023856707562636767692430406235913321386104172743,64556585191084062821694403438226747601196727683182632381159962266385628469501942124952957360384078708144756529062),
(419232689661,1155348232255980281813858287801114443291420426221840,0,7289529686854829183074456497142493259974193307975666938919732390728247976723155921681846488470367148),
(2076190509,2153303634521453539126404450325423803256825685,0,122977047422665866182504646452556858323273877191179052046881522154600152643871136695973680),
(19,66158913256414867572376235370281057837268,0,174110813807363121608258592243065379008980516591877597176888192594403240926054981),
(13983779146869,16697123029109507127365184176646546126953,0,65454970960142805793689203567168435301011204135463270759914227102975166207147),
(5673837,4105934121207007200346100899743293,0,1220996240455566994089987463738151965612653160425109782746773516902),
(15489508,832298393569107327705528665707,0,97705830522847886500097761039093500450722073127417816903563),
(637672487101,457242508491374733450174517,0,14117612018411162332608631923896931516008755916474431),
(140304,49523713093957689026,0,17117543680000033800567759761974292686898),
(363909,472062461704991357,0,24088169857880566477607316699884071),
(2629510283244,2506020767353967,0,180602006329007005605948283974)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_7 : Nat.Prime 72224123341478013944185316263477148658638603471773588085328100203909479046883674910244654321020042001193392939517734897340332792627339170320636407101801 :=
  sound u43_8 _ [(261749449405626768,28194644175482639030580341290569591137714444299367830008074880346780464652175,21482756160030244946481364949228254840678980541609241258259000398319879545721412724253498670906353663911487411705472892180580171165749312837927501818893,21926823282376781319970651431361649510572082744525542760937961434970125176120934226802281007380553126454520567355281219730007551664607346592770986022181),
(16,25456374264688183895485595328332874480572430170567429506823000531531,164643787363204907431864747827151745928130885144242637181433297671505793329536541924856424435814741697220574791562532397142368855255769,134697187216005847189873930464721015728503875509172126661481836231889953002999802536059314261703528783900425991963803812011255111818166),
(8,7141757616788388035863734707988192089597921279151206727509655209803,3322935397064142634938995837001885446306172507402446217390059879299765386952969442057977629486869455672932435697470494568406225548519,9918565046105584480153211262066996934430091594712000231238530790506605548453326095726473655548310612894720520793684742260490529013844),
(29226016732,2204439420620080595252993994741722934615047709708164025018291319271,1540314732557892393970070606135000827262201386174312641699997870149824142767119508147315158442555487747252628912385195368660772271567,1814725097623301595417475418428685670803902138213852182802352804996527501720611342525053338561315015236703684326540948162332733739551),
(3318987,12867562984173061858088141719984284601651132988761088565337508,0,42151801205125565640047723290692751353492251662507344408858703842646116403793447481005256152255595506105146500612085302152),
(84,18844579704488706340744014086856313607802892627548620925239,0,12474546943683416049939961132134270715389773449214677805450639168808925612272610437873624734856909453243905324049891)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_6 : Nat.Prime 759973911006857170203683450700199286603520335961843655940747545454527850076596037621176206061006570681373880710889732017074866922934126379723095262099246242686772603094223 :=
  sound u43_7 _ [(589972,30807121435641882593128041185191524416743495307446566772457247023823187819299395149931,385686968001847329175979216432838082030251981064250204223395691646450051929282870696245374756618207380621013461886480465690434934232941804547720908180390948713139392071103,286130734523549931943922969790200799577686744710116593387770584446039998176251727700427345441500781605074413794240406512593602729231607555765004218790108650200698309906834),
(211716,62363528961391741575431225614219241632104698840152037187747002227169496435673430111,772311971355236517598735027099652304251731384934470577619608709996285313760665442507997623890266335439376135839136542154685972813389504379874610882205750900246116627,497447916228918126039835862995969105258904315629981076735897345289682221557102786524374131498709951145844368384662266706125343226891424543671609448149982982629084773),
(49121,57214827394762017583910695129978090465302089601558747784423598596332606510072752,3221457829088789255075754767425957033797639270217674245875533574041590439615691269109464448376909828675065487700050096169257256687806382939301913558623414356398,2428109364691040733773073852556255618430544980403636658184584006509120763350512673837030714787446684216561619285021164692598069351106412534357141733707402038957),
(1715,1267015461513926858413096086602995431433381778156128652497440540114094190788296,11053488719340074671272799640855128637667137937327928749813718695096394465260721171366657301340389828684472535061624372834770173018640698312940801694247061,107318709284134876770360491744990135426062743940096293282763687803714502895145871178857219526262674578961238746650255497528577875819542617025742430205956504)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_5 : Nat.Prime 178880503950757514253281314275076993730956003286851475346143466710780501645577335053155660143354514863630357193165018234275192890400750981394400220954111274196863581251118280636737930660700090019824000913 :=
  sound u43_6 _ [(36,876477554859869075905540365768575188965162163352465004704409305758184855963679009868008394634812033703,0,22701052992558797666275682637610450011596960035129821539103616101357337952007306018022871128332233182427568363505997995718863241233073239584770283957420860516962738314492653484032157195969701732005759849),
(346,280240215011315524929621392605805422096769643520315476981699728825022285389427157239009218458578231070,2600191844471117105470936721089982103582672439560761686824705480419668104546764297695154605691008188488208218172723439558561221467416656518925021689568126751098672476393767399716023334442793721043422040,2894024315042570951657131091539484009352154177402704378621361299270463201019650174506739887783694889342841628898935303522526103223378827062725786598992160018127988924430968465878269157614690151442123895),
(1128028533877590,3317318701353788554346453707136943710895551747404607386213245756026061788275720765983231743214419038,5289892902321853081160909770643664110860221615813288829911798094933516760079910765108762505364947664103354416837050541372348545150034902276988318778085773399480301864328229216045641196231781772370775,1198022728913180578407017229309342883319743231970239558774654748213666022488941517159810836207762016429453117418459553761820279359854396861583485130218807113891794561999937076094873789482408259148299),
(16751960527740,443593824654590015759752516381209096406478970158617349280783841681934192680253829231524803402,1907278308578100863023877694356413081413888541003178967749072303401156989930236769976884172469236746137748254589629772293404753673315968561010267560551188878546372100701738492040814494,9259509110002058019292252923579190447217833706407819528462127978780720943164828439109086396490882268676386280425555334324341466428441914576207630046903665763547435077301077780220858367)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_4 : Nat.Prime 2711844409841235003227180460835507097867528532191260569973057793157566490036602598557157455121731219776901698650529383860613136619253083290493518680091130443721448208272984026085267412369594572494601603314494428953879062217 :=
  sound u43_5 _ [(15963680,4591938951463797530172188052191676701764903552327805022080330583895860496015323375611485339945481219746138861487,1412766237111625245319510986222380775599428660366564573337310017927467947276820252221196626796538010601348528949681616525223553350933020596491660528700380949848827859068712191854117924725381937002453251644915649990578829931,714266106643822885125421344656470262567212441694641729112078515957385203194606097866314856198194472053775236385836263213729340058469550872569700623884996759820737549257207181418317884282496728335708066822413684947757635324),
(23162471,79198235611131251539663538687379966338641676078857109122171501001990876925696251374409627004286008531687716,153088055904510070634492384298179977984353984845962260450008990131913576827993100152794213201327674600116361128694069691748373913874527543673143797859808576052064032761414618633965880365119705905599875426670113105606,99416937671898469236342563828984275913108862299467079272886461917727875133837408341185796691345368690692751544635633883718862361734548209632962315893432975346464617159312569844893221706594668155902234551263967315524),
(41000,21842687063858812968339247912785900619861511621734239690332660036385455569251814397177805703505210988583,1435882988915740290339761676107806843770464484804050204460759178123715660040011817849568984236440642660057483309308589304759566212370421438599790774849817135282565114686915252468569188032063838250706938709508,727160897239534606763300252204889550647133751105962169083970232789254060771623769070189914080976956582383549876101196638047701432247640967514133224390462345755193099414895940523499931704409039320191737723403)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_3 : Nat.Prime 1865467206760273547567867960967009718729158136251045231012858931392365365582618363720546509764505051203769026003564067247741236681657967409846732148497623946933512266635733610321178251947966490067012762622820902276365678161341910294300688153859742931 :=
  sound u43_4 _ [(93459537982,164368885568748934412957873250710349742536774201202137192208894659759177962522090030824669616208095160405402609808028305585130,1237356688096513013244945422839135834210488612486873149252196759617736480529642869720927414306322872028784304049657104340586248963266452669478564157144958447750082807016407367012157863454630396240706966328957378914045033878794455327650337051943670239,689951441816367604721480695209092184301857869166298557576629027495688694369812669646383547130555261031093030925405487797353784638897402413476676101135681552563905679841581094922534209213104786443936450872573826566694832813572198298278771139251978283),
(474064,564098109467171570215049658084932027601039567123198091152960559229580160833288769322373915173666914593057956456849120767,0,8665690232000055642540968878735759141933828191042728088600098911405017461299977269659718510234540251223758629562464968400927241778997261782525010787832702271067848795023672464510287255258014789557677728047193745081259167265164988221265204),
(15526095172,719121718472724132843787053745216617612758914686788913360077426855054148487223338225759860878482077460070881636114971,27028951988495652184258113389537621333638977894191836227811301319338108379765909185561361127771452296146191234593711828901707145645299437362225509727999176224638511859120118534992676303725737677253130400247365627267596246233236385237,8792067799014796207594271448801614894666022858049822125636907380295471751657104353817357245196397851267005522590475638320141153129725554502201933269289060110541890580019512104347932185986499471771784413608560730871659772167431467210)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_2 : Nat.Prime 1898584532683397948131884329476239599808124134145343146823431405841073554000425169651792266900540668940940935289008971534827089294364848196057656130907615175682068141329454610236999708477252036828300137358707649284653576911201581966472430539302609686757930797 :=
  sound u43_3 _ [(64,5455935901593299502394363072405218525443202288669760619464970704861254717811437428419993511448902502148138335039638866385133803738,1529221105556648656180527341199908108080582505589118098436335730953136846873319526899804166035740014327297129315773706616062167225037567697093861115139927327945758383200553000325813668211909568730748291067767470026548401224820975121302630260417458507658460386,1021731955812742750645489923807071181343286089849654299977127132412459243394814859209586057652121769247944373481802846266684302278409440571107612536996894218422169708940272647185537017239099538470498612430023241838762618703386921093081802682174791233238776107),
(18,28986354036688531194226010404482422959561458332268617429776499536984253908218736385993346951009329762109098941516281741765877271,5246865017195194316535732958983736393289791164524757416867350158077168908285417412396238015387467338976350594330167177999706295519735105975045123807456358184410206923368846668672307892367712364700788131543240100810945136943933689454383943834428277489405917,17694174959512377887737972816961871716145790830704585108037133558441074914319306289298141724222830974229046257784330254265812552777170250899966072467971223312952655645777504082813439950098794318985465218337784790012231494648700978316129676843639851606380920),
(883466,98306883311978859458067299748542181576803061003876304793404101141795775685028591629003259562504761460343020747083098241548406026,1290447311775898726187272754593112527737970575285201931233151771682117252939930957149959442244225152820505082367419213486796347688162048121744561040256635219631950064261515377156809925862031367359494355159537355833572080747985373030590224764292451664077539,1279199816127260514457435510373281691691237967376451740941924099299519694320313528466443021728325436332395723126578587348190054006030672343779388733870141084546581888576374454862404686173232531622797714623951694292015097205105014321148191573090283495702191)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u43_1 : Nat.Prime 2683746505230761435528097192412632401035960833430083072255018350194141518459919527085099969885332084047571194317010907772107762978969414962785282552946426244544722287455579291023017278754216115577236782488657978511610242465375263378113368298635047934080530315414979127 :=
  sound u43_2 _ [(2459,168068184275231678198568109239739461665470446482635114213167938060434009715212398185341917759257909262828596504524351634775645865249688,2007211598418785052370523255602920717154125624419238771962026977065434537141007333732379807933986468314060019966624742216816442445262056709997889204750422154153384537825461848204663283411674692244833867734666630890412662374099530372959658524890918779759335702774732651,205579240233899723206562266566453804425143947852985200347423805952347175293128756022153770382093067868928524379256973560097346367450249481881225893302394053914326399585741745292545731184301336816706135765036808781712476234335714154039578708384841548356728660048788014),
(7984,79237621684241271454922271721787232817146570161550991844379548452240783666179485803726648496899459486256486567140951614185537470466,419029413532738051893016674422268821163940412013482385544448041014201573310316539666452193753472813632410449897195405749442071280339942867175845952929264462888387446544592886093504868851742252118397779004573934941421809958534431492472414830300607639744398613202884,628373923188051113073782118439478037515799908724367852188765710333718099987222411351466668642350476742717547440710250321670236168336202744956390616316256507791985615895242345633927715741973243409386942598312150316473082745434125736774876239221071551432484724291633),
(72,5522260359779461771523891236138745685983884003960382706142622137297011284554430021024571789356168034626846742765435546293716529207,82615289635117874891022244495966313120537717554129324672483056305526052655335365569927945404045037800842356056880610241793685514084899356250818407854386645248401548162901024014718280913268361628900534630722011007481327454663410773472383026882446377500883499599,116111894410303499720531399823206581759494613956116339884622079736749166553870682892439815741134174545343276577968503842814663334055588478847850015812136739604492932465607187799248762645940805261664740287949734627310956710428418897079466836385973701672403647999)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime43 : Nat.Prime 1793533738637214801607316417625949413427144353187661877319502310841071968354961492673089865291773097715159156422119119067151758973210028234815060559481416962825113565926467386951937011675531999134289714150845047123550159682162038669312000000000000000000000000000000000000000000191 :=
  sound u43_1 _ [(2927830,146586329982777645861334975612115967851994790580105730107431222007536863150537704670721365676419155117081154268035383660613654131746235105762,1104497251814058457010033955475825089167032702533832821797958492032675830650287678180569985607927071244613708867960683368847689769180113334260325705963277788201408453481586782752164514291339922220182691544872678310458191629502146634433641736643644528446641795891868168270301931052,1320978574582498137499538155172841859019281514460268315641844766167917223179061503739619617583553629867897005528397162507561647093653997838743610023874391936335211297723962735359658648639330030879131563795231711540842320900258863432825369933524196639456200758084084749853757012962),
(228256,89442495618968011747445213682352953428122707325342345855248519081815114987190108825025464115309284910812729143972565039912017146251671511,151212282178292813594472748307732282463603219924783738570680005105041498013642091005566733428890629061096250371366324313986919650944392847585059104649434236505235488160033704293326839765767441255719807363901037700840985996150624427672543664804923926033297083520431790810319,559973700899620860566790995630578479132370171476399593675373192546801155715941585580917440089140981962685121116983731179854871868593570533065358366748164314112315102166078889550764435417525295715967523645607268863565274327769593194557563959873511884232219314732807520485010)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact43 : a 43 = 191 := by
  apply identify (m := 191) (v := 1793533738637214801607316417625949413427144353187661877319502310841071968354961492673089865291773097715159156422119119067151758973210028234815060559481416962825113565926467386951937011675531999134289714150845047123550159682162038669312000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime43 <;> decide +kernel
def l44 : Rows := [(40119978617703427,2,[2,3,13,288349,1783806083]),(1783806083,2,[2,891903041]),(891903041,3,[2,2,2,2,2,2,5,7,398171]),(398171,2,[2,5,29,1373]),(1373,2,[2,2,7,7,7]),(288349,2,[2,2,3,24029]),(24029,2,[2,2,6007]),(6007,3,[2,3,7,11,13])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_7 : Nat.Prime 70100421904715059673248786176851997294613382835096101057955578096345046727 :=
  sound (valid_sound l44 (by decide +kernel) 40119978617703427 (by decide +kernel)) _ [(240994853888248588,25572171969249162450473634112373670,0,19664374171538569498691631106526059918190978699733612140384609817451811480),
(8581612,27556535620446347546676542886,0,240878126604417745281819900090080515733214005228411054059),
(12663,23235770126773507070837648,0,14193310564370467092215776807017345140028158792409),
(1289389,111238490772292087781209,0,1780911295704329867001534732380949880846318361),
(19,146496535205760723649,0,1152986416236442725738959349742128773186),
(232711024,12161032794597257287,0,75967234386805407035708930410345574241),
(11702864300169,769156791509972,0,342360836081515462262804344139)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_6 : Nat.Prime 327796922467696918509026761275805273799822418930143339354862648187185233338540947722224869882995913058976127157171492110395287871 :=
  sound u44_7 _ [(22145861,19251228505403070903666807438544849849648500495448250023857838980,159412758242098261553734746309826433692159364031903395998429519857736323358620323244139820692968854210880246785494355391216676143,231035478822481905736361253465294878681391954650906128196531442349194215604721310163335439055705265927845496945797058172019234935),
(4588437,5586005040791004753591635983771986915483578775176239082625221,0,13906224311363628209744656508789883464050947359120158387906943417228955400950490691030838240727549935096494529534145014940),
(3871396,5588437895237878184377100154731467394335983775625219639323,0,2444792322295106587562389126731928383116982841224208957957861829030455228718812541948776708332298983341659076092304),
(3052,2632982325103483519653874947614070482781267133275063750,0,351279967095081007259027709591281585929756745383942934907448126845596780289316544828107093718679552551085306),
(231542521,32802568526004829136505907980075298243985868720438840,0,231123461645754959732871097442180895420922091624964141017297250031528458723906069113935083901559635099059),
(43687,2745953682598231311093816611181577173980963227440,0,439574348426084652796121093483569839798618893891417210438924146216681185688369629925569861481328),
(385027536679517767,9656339525967533380890010271086988065397716164,0,4953983405391436724010491348567935967931230830148161983935934846112931893813067703120606467)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_5 : Nat.Prime 85345645263911934832254807333297244899322422404620768448661456859127094308400191907526444433480256188271704191710076056156591242809054115594475493133506715252904906132416500379887 :=
  sound u44_6 _ [(8516071488658328046349043700,987220117707905672237032676236237669905846778985623181875003574774353663357743128303252027,48733387351484013069273726386927040963396811709237768189760178056775779621583687932104163847958371695443032445946347319685898699953248940175217268929757135787049981171669489790346,45821772440083266640791176053145961452131142372971936612774813583597213194255129169223534461156976101190748201145380480834660877205882421774920001303100493656447136036689706195289),
(44,5044798643812399806117129269529558552853387468578762089208458183345610546918,7549093858691475348291939703981444876798303892756722651022301821996799547412178467564420118896077683845548694370166851403452741376177891188162408019139,2165825985205814920641621131521900996245823500911541949882158168747624610698018646206855165289621263756863454849950262263138157480474434627232088804261),
(7408,404724774718919834628704120106688923233632254643212267913107215969873708850,0,165255011005852703254946478412859010735947277761437894457085418963557847566405211465934491474548291050717295913577343574913879758211948492898029415727),
(7215064094087605,12373887053670181006282787114366987456483111614449574034522286625373472993,22078018452757947101220070543679488959876237497486654274683755614431069136982279486928629026864200844570972462738422543984876575821965552988446625,30718524506217603848842235681613236405932775603559738126313088476005334099063444036186528096216551377273070097547524269983639491473474114531205328),
(13,220773450451784743215794424211321759769623019440729487187162907249,398605662553985825157502873657916058974592121186064853685462930445460238431394211696679795042137350915740588794287445347352469903,2354438363671219614455439013498230341386906484617887230696687650350929591761462273112309178826448851076684951443083239825554133940)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_4 : Nat.Prime 6797861197846464665121204151729905231023514028152529773501004352967449628326787536280501883626980942647993001999443166654289982431649490345942147657432546550612941450402601144753841151009980669167013842676183 :=
  sound u44_5 _ [(1950638,256484505327852436472271448704750542180146699525437802497562553959042549178025681236825280978477262712970,6591861788493558555355520986336937996992991748835941461510199458366114555921758541846102561543752913619697520976538549629293756211803193967263201234418988026682133026581338254381319873088397453960442409568297,3502056079958388498059030969718259913951042197210167235628074112821611947312368366926583503138389648227402871945287938266097241839088399661733604480837026438358806377642890706781071976742794546937992866778479),
(80319225325,227724862476665524899605471036645401458089912685105960098661343392595186828556379742760559087315310692,2349124212069485070784392863698335835650365842019208676980693392935149834331435376992380836876302040329140058323994186412466817171961753020186193314381418237862614009460242349838893492517075566440959484,3446028761974359158463181260192855080105413683318406715061271810159614708627482942415346011310077812579959056220965456215065764964213283748624044770562579451735463482411331942952387077979127876464274029),
(8069640464,133586850745332480237315529903589170593212581166437108575231420326611959767065369390798114033122,43312962919822253279855168913696901207276527649713500399266350419747269662696744132036754277513326168317282436985082039764443823667152386990949753481467042908672044472356193157043827264886088,181140664172029732069972671194897866995964962652969300148166555497977500757820422978182129063831585148031797934370190458071761860436720225092051449291542024126945088284622237031874115251525),
(63,1949986912369030658996668729451188378526656396917763707199244933534468365643550396580238216,0,2321705385633089447448450878921650296521605444107250351203434525836801162881935590846115101117280334394544139364134632116586036403837976805597606798219017119122024736557466616288819)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_3 : Nat.Prime 64041786022619186580536036923365640634693956905010754140492214935404305910422691784892451523777345846813984349340857977955362848090040729353208242162821721577855761844726715289847132362123594486601043628688106311900879003129969 :=
  sound u44_4 _ [(54187,8188445614219626366761016582358603597344834689765780832880483445604425989732896276054792445077108147480044646709,0,48819717689584803526007675756820108913219077476717377660274874924089820250490859142337098307502934507153987979946004381646723187217224357615881724588962014181399011079778819659967797824239926942905852652065557257821089566390220),
(2476,4743587141861244433202382686146340662036635553217701434128650790509622152467601989750001580728949153760313591,1035188344048007997851440436296910166551802234318535906742504883201535469253221834720465552788425349816846447462792821992317551279244924672727169378592858253655310554094744014442445823710264840433393874903082247134327558493,774144258494823888974432001734695686708882404305391973409849603190553515109595314559802109979518162648078538144815700529998314043968059197208637144616498905814752697820486827990777435005605643997929971146055803037262667212),
(70217505133,35416258777102244099325855478769815877489993365048088077008388807275380697824444275395970025858046340298091181,0,189370371253645637281674445985394326642222374191892370440655142186728956106481011402216655265680405113062288835556457127914979852958931076162344478344582884495005574703369018268921115372984938419647581993711738523742293)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_2 : Nat.Prime 809869482830857569423921744156466641434945774779617700941446644111979631822763751241806720396896817914295555937402830169533772980701958308077919539749732957829082212066665789241405358160170498404298086872576597949961338131203702986454172198574052083603859 :=
  sound u44_3 _ [(756472931395938183,16182460204064321489433593525010875956403541558815945147180614946252541444063466974016684981465272312779903070756328789456793912,0,445606842276476765264273406804485213396141695923312996047489304113428589125434720635652763226392230099309002771881873870483879882297579268845486505722093035017173435446894403134724197199075254830440898067321400979904794447364758433988778836083538692764436),
(928721932,94256576840788745777187148807096484363430309508601273439441015203643427131778330528916508233409901997003490390901470375,860604338494028991839570196500191818492904336073860348691630645772648103764819388563722971190014670242704416597491584167983385547333748021788548902128062778304207582037723653753243013365072972576992910269028973515243235297282773166094082,20843149682185423945556725593693724157247132077012196503951897602065065229202623247020682876323675687107884521328921122402531350836190530449032323289941181247814330231622936437794198011597753380033471886432848290646541160550908588970905),
(18,186379648481101782439909192015415380171858645201037662260507101860929173641115944481661329571252217801955725251327,396862966261718928161190777407799047949709803371559559729296385442948453260739582798132486439335804352527087011547648109627848693593409724794968227512494496945233965076859175515842318443726662035615393927496676733003496977895692,326385795253512394774032442303036584603657363106765819738521829134031869417488696751408397248776991024901150274655001737810832276487133279118355415109284400959489929399199796511444040091979866257998418442332139625329170409173184)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u44_1 : Nat.Prime 2984382286446238487620644566671150864835209612324872864039751149127610994237103546181463695103459328102572880554118173755503422363161563774357919217045287309436051610218419305259817286684122679183308498497163861690364559937547674376671681172402663171166224712529235398127 :=
  sound u44_2 _ [(38660,6752411247149372605963232298821440574521572182689140184526091976614020502729989609446069792991100974596720635497483854460791690591807867,2932198339195466616384649517316961581195825359671213053016307868017306490986037766341977118292885153238556892332128093380196139582683157149585512287478840063933526129825482323884991688465308861984715545601193453666124009627032310607181865243376294611427521269909638530829,2618359617942535689575020402242868037030706645193924775757982475163571540751767046602565533510348992284866854660813240804969614417195750563082413503144640604707368931005554638403323358263276977671774272094133925074278652348666834737587462117775624191051135988949459113016),
(7943215104,34553220621187384343704178870662163324870360869846638070692236436751902687640221393715001345877871816545511667333540393461276131955414,11647499790693825296599673266742816163184503944273440858953896800286579723077697939131281385344524282318131273021299726825599477829755222413501978916189168935607911027979078091405768126763255031735461427043350862978472785444570195121624949595032268221366208057173665,48259619587352942085570958301404800358673504124761134181922201975854576985168683967349155400403375652412372857104235507823895802749186526602283585682159305182081896028444628478072433932939115276898383497730629888043126065012345709482579954903409282358097048631614690),
(12,390323553586574054637306625009230186067382664595318595045011316103696743128700909119019518738034706479017755719858750812704396275,0,1546317643384103890695606590455819597389701266220748873268941797275392048725275925982079110072517104830185707378162786588374641911950346666512836813019353217612774566652323447447626383843609005595117121962636494639520988069149929174727114645830592658892765)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime44 : Nat.Prime 344358477818345241908604752184182287378011715812031080445344443681485817924152606593233254136020434761310558033046870860893137722856325421084491627420432056862421804657881738294771906241702143833783625116962249047721630658975111424507904000000000000000000000000000000000000000000101 :=
  sound u44_1 _ [(1722191824,72536746732269303525131637008778668244306334509393022437640338593095348610710073096309240585551721018373593133158097774747664632974049426794,83548252580047374147663956147732325630710299141910858950328834511052621227548302623565705267276283194037809277264084773860082744915248756526260867491128404996097217585627764980943600399610284388448443557419053193945082637221761197979412538952307170094443607388833133552246027114060,36918292850765056530320814832441727998573498702500705275570556617660496520599216140905413284416228968480901163659722037043191651268328885530250175606410492988085860282589191899055183639344739912784523969657855374337406253650973175522503978752229650254699527033535948080440116733248),
(67,48512073909072909080314082842999207993005474657537634417013119684754579272979533519040475730895166525490238431256381972960514184862463277,147687823360985517662361279892710835319175120357166333351325506646229578252256918469026725349505640104179798871069101497752549877225033743897830035065831035490646965562742260417811519008767261447942725000009431069033807565603723944488243556718836157500130559157227206938278,79837824333482900400179145864237400012623161591041982989367658547425707169967308821560244383681478771834601271129578186757165455365047023409193106344830025481139292665144592632963630769536793509031883198470302361138042588936419168588956873182041821442847269353720048832226)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact44 : a 44 = 101 := by
  apply identify (m := 193) (v := 344358477818345241908604752184182287378011715812031080445344443681485817924152606593233254136020434761310558033046870860893137722856325421084491627420432056862421804657881738294771906241702143833783625116962249047721630658975111424507904000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime44 <;> decide +kernel
def l45 : Rows := [(477513757028300161773283,3,[2,3,7,7,31,47,79,14110809036056501]),(14110809036056501,3,[2,2,5,5,5,1459,19343124107]),(19343124107,2,[2,37,419,623851]),(623851,2,[2,3,5,5,4159]),(4159,3,[2,3,3,3,7,11]),(1459,3,[2,3,3,3,3,3,3])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_10 : Nat.Prime 15961584240020944700348429952705190206745982336649735385004684961213633617372449884846937669535308784058199783687863983 :=
  sound (valid_sound l45 (by decide +kernel) 477513757028300161773283 (by decide +kernel)) _ [(10070296729752475,414599032391620902417304000343096540377545978490763715131585,14314130404717937879542055003580770693928448425793083201867263593697948089343861551583358958735355574059106889073602665,10423246226552864349484975512965501552395655604487352481239015806296805415699797851770969348934373121018466129295926720),
(42095084186479044,4443385117664012780053585039950651651261249519131615,0,1575589841206860996594732168255523503409363284300122957910820206933420694819788186543801429154840694474),
(4685945668,22786194587449959380140967243258564061918067,0,472369402479908192922570592384906704571467004669324418532479579829168865307111846928),
(2360101827,43137479159912734761153132466675974077,0,262338814424898923063242034044308169539060479085882850500503098773908326919),
(32854953,4302648673711797721879087875157880,0,2759898765163197533747402180905203181155084232217722996503950294421),
(12,903893192516120397429633119051,0,2286838353547103244661717004181975684544497008925644924177),
(331207509,264734348883717633419736988460,0,4799811720737824251620242403414700015260946204429424200701),
(2490753156,15268510704135433817918174,20525931772766185187606250718419597708272595063857,13085255738413446944173352540937246189444168602634),
(94424,395506881468453861046,3940743140326426011605500085484085723948,204671940001947050925346432403956302631),
(232163056300,115658943764511259,0,84420079860860565039766440737636489)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_9 : Nat.Prime 55310717457365705557046074321924773389519723048623842080614923435284132762463565293862471151958879176626692832446603700092201677736166966581809630907626131 :=
  sound u45_10 _ [(22565088,849645885517859977547073749847527762575010548520000039765945388645962228536934,21138452424830019147771180322368949375489370089857918022179780908526927182939678500199528650750560769296858610319183372379131137527569253620544666102154429,42889858176144749226709918881922422775047406664521453087872173426772144468690620236730343380197470162132333222827070297654586090032140921492452676073378840),
(1531720,188351078949875119534663373310376788948873053209260318446676022782593897226,394207350305625475029390067030337047522421174642960569901131090703332552097740141703015206592899154228416845923229916041192913382426629311362374861,1189453930673897368664866832262772495869942165073305194142361576111060200359062043186539020365007450325142746302803660283188833226335330843036642390),
(3357935582476,137500803397586756822760596953254185084771460716494612914677986640085026,1426653768656679052846390101180525946539137547393599068727325620434252695066784781962659266383280514631366917233692838028597897261725373377424,567561995372952248349176698658981377374358486390806791208079212643018693821287121265420071997640629365547954345705522617465307922581833189420),
(7184044,86689384806206543332623938919117044753185670761616032427173941831,207259916028522081724870765872088526327539593113102554026701605408120824723736805644229666282020416260363553714395458640774654719,436375718097331034081333193765042313954635553820023499447538538931272303051123331862749119470958779476629556438972279710289696083),
(4156,16887960814999789529323000325825525449971689514737434071205086,56812879981706218847413871144654944707319474841172143102491096142921368937746131108147370454626490460866234591494460403695,26787264250269564357476004755241355891898597978537600178874562298209568869106069460615275456672701982251295344484742372557)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_8 : Nat.Prime 60315440071825829976294184460384108353139085753962897433255197121785278505656544265515371396605424613307053621863985589764877707760030430602332298291690946745508523721052749 :=
  sound u45_9 _ [(10488122,965167574925947063389820929102856674588950385451109950929023792980633857152075962894246,20000995989759431586126923959991523217806345614474739928386158234764668966673302803395539642867600311192988179557348414446690103377539941946838575970187548919402714841423728,32920824837858329205897364559102257179623212473173397565746552961364035013925743550760691635937057333332778260111876257493597811941645878850786678562176447821105945190898791),
(55541248,257384656113661211904706900168688947281217816507832261683872715112750581169346447938,1355608014468359675223310693727954975612519311115917799996298761509162608094447959944270776302242831603942415100486830389644475023059930719626487204262843101596198872,2434416247026088943626427223377421579967657814071402841702007886748841081340547474915487043683036787705603559670573806702462273703959806488166276119895977707076938996),
(18,29423572626305338112369367467605803037564682210751742142231948099472385563815747,42866371860126708191422011420599755544018795465453016164671756657010458136099431417660096594985185465098126943731213676832287474394243737388260122429292283149,50288851002176635984601565361170622405873772189908281665301775401980752747365023943345960645346469089193475812664308927265888331040012536953570997940220528289),
(104,8924808963246441616836708158481950831708085374535969677296494247362972484881075,4880307141090280768744374056152524871484460351549262799696930309135822264636971646460569730037531099387227896086909910477969645041283172233802264852870258712,1937508707756525281209779898574180940489042259450824747960156030748286773390644320468935721767132548227902757042078987978515865423404183985161482816889420347)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_7 : Nat.Prime 8399724091810466211499568153382657129711984034163431334984411423364298694834784203881834109575411310196212993235445611015138732952627790846997573547335610528812407857340680998844708213014777785741 :=
  sound u45_8 _ [(4243554000,161312664572299516593165343118433642788465925378740375662256544995341583300278420899278736038544519,5512230658974691459823984844553136484250341978015030557001018627248739228589969896823445781451147650774107887208034464729077119596445785422826279051180084380030252888188286786080855443587092465687,1015458561014897833005343612559698738986820447361448806325458472618100612612325042044029142644331720085912289484434095289226150419583133451129143626287778487471500739484479323473939019199061456895),
(156,5615333503121254355827562565016006427568412521922704382247755924778357377469018388854586012506,0,494057079216072104790364420062925292739560533454464544408496371658171455097682328121307934978629765439933438044894584504695105418523418043772913277775810135560198322416599950515041178562),
(11,438952692311990499018365163114643403106416556765432279136230622042094391566148082854147693112,12138083521701253031091078810167766122253304101037244135988148024477281662875410713060153662599004130199088705144079852146573358734183804174477742530190913474061211013307101793274507853,5637095487443516804541134116196439922395443719971761934966337917566136030068980972977410899299792141667823694321116859323784808845760992872982518148391077434451196977191629048320666093),
(19124474192,135803791266720313967374895764072980200149495001391709852809705944948150429658254251769626770,873328498337922701259541923178560842990814352887222786839056684025259416521798449616564187295871452764578439129414431790048521840120148403768943755950578038382037145072048642167884670,1149717134530878685756688469812165366584422783654812998537283187457928652138864642208969334425293848141828158825577049555854453433469765991742505749018455234828341609309242971811919662)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_6 : Nat.Prime 277842496444403483397894217228995573765161034385097113030563201275517575424324303028976164578070722009773490765341958547673686438971713554273736966870859878506068163469873943113587050249723892674403955683673 :=
  sound u45_7 _ [(133,59173969076758492170564922225119782988994692906198033068303884357099538964990766117647838590207423064512,107242290700530837960969490529823254180735570506627237132522674286115036865323502208869668086388013071095100668573108935617920487967770709923567709442681451574883990839416605703508066061414150560411894878548,191148410889553660299000685219389409686823113079037297308195908921018890663037569860211800361759044044180323215023096012885593665560685416734650480623297225030789342729828289610033815728181180873198416496957),
(35585,5439354470581981492181606775388047462504061456009990138727835940476976115492143312754753848434865102988,1905156931442649754721150051809346592244147993228382706705679076291138494122704177359162764330268247816845271047178790806346770943500746157572067423113386590794598752885623111347330315098921196680724850647,1408346274350957337766302485205464710150917632826697845797929146957663349191780713851672891118074546401913404032900014457410915704330785272073372632837226986912990514408348935297549782467699636196985822328),
(6989,30639184616077762810050172373214637838578346268673223514055246285637190501748208243679669001249857173,57707140066765491873611803912400709057686618694893507242621394898551995398405329878997144035001005221430494579681612419718412939683524636887681226100183352898079670933674405430504550917861082045985030,49444492192434235894082909636164504969227930799633303207121579166054066342169799325508453996158888861188887430470624530354133906300625583055063131415362772882167282638428081342289193172457316528655570)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_5 : Nat.Prime 259890314378765526723403155253944515708301581741865848055097092122770332784606904030522733237247803488804802582103113470888934974704101612174757752679359377204313432220905977665156094860335520378280390068333552755529516089746993 :=
  sound u45_6 _ [(24,1999571456821636096575218543180955272678933608166397413517533461983362162096012349138370815562988755826255907415599,101079721574697921744993940255463749893922783360645195071076911291339649958231867196901598009785777751758492093994070388147621686503283310746380289263354755293155337677661389355291516093326869200828932643822411316504189935076404,80987939185356841624335887759235429889600587798283040880056230838454636636767866459574719466834380175517595108529148852924920146314987223918904446963424561910275209995601374687367512705118046907326567486159208878190585821784191),
(3154808520534,21245354207131263277109857208526330774314575410684846345196719759203061257380665151954941763450296224511778959322,5468429431227644703529851501664341671265971033747866295991150251623711854302307254432526410647273165666587252666313145331900014046466404058636664916303579933444045506818269667953496609149148113469644757648673303837338262820530,10423979773585059703108053986421276916414614180386791685246336992195048238420094206443597501785502480867887456961140148985143154671380465885683678130276893986973867676721166658608879972904865691467904366797813549117175675281500),
(12353988,199339545084166447504699663568163691058697847146305758408101660669762271336856781271930301173791579630615783,199357391371351110929224663844938067015429883192304748326796468912938808906183425572248463196329469557092781535316324372608767603060202654244379474590737995688630707346242990249515665482307988384266702516020832875,267319835034058382262337311114890394712622140971371398036287307214727767145657435091258805356630850837935142828507956537036464739697264932060945848284515095726206177012284179405132100206730437218269142998526483058)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_4 : Nat.Prime 81217668969378692892507716653728163970328887949951135979099792344867266382295522681738897531797320558126836511598828400951277308368613317254349528579704097740533165068858811289386020520598554760015556285672820889325703751947004185434631189 :=
  sound u45_5 _ [(44,478338381377369691809169542452385048458116140954890177731717243954069322772722626524968009976690815234258674780350260450,21213367042705019260697166740984626478461586580149930257617396985479457611973454519422022153097414158840491112095892424428906483706518289646079345665654032281340627050453240767592301365752791154190027341931422893819735689548374743458148070,14631732470563389267671418086373149590676852609572026817053129483681839740758820441289801140146515346440900839277611541998096899121208175949002957637963853801745331814140961988748349032297812783110525772193077277931168789961701308533978353),
(39458016,138676079433818388927474857930604772850453360001855157974798140285107254081628994409170104128338736800746420851937241078,1390920552640897232307412764719261956259441065170638167325512838081176685612317828583284500296954406518930627563613789685508809065137297412169690507261395073125819555596933831604406950958164050833784652232734800534834945426989445331833648,968596915295972602688002697286247619378859206104196188822289703360496181872835822760856341928929883866198269085992867878315780796477381778826828757270290132918455312861007992111472398620441584490964982384599285684277920983688727008390696),
(180,20683649215935482180194731400981840759355015486844991381417168712283213897457591906175605311682822168420114284801194,46132833425004801938453915469734295456383687107718588622554647402926220064105503067487995360771569546440393780015032334768243466013577558541290925671501058633909786112075821821506844672530163502019699649820439652762740647920416798,45550483627376695126031294732265828693684066649847353430773062188404806261331731229752554407625837066366620795023034914645482312822176263202850248549267300028084153883780171048992770661065161158544906094279218611169817168043564164)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_3 : Nat.Prime 637122662165788560557240780427053595762481930196828579590410084984104880226513635907602871703462100959487520402251222385820750683105413127559969587613511435131290713913801694259042201581810733391477814000248408688064996253673044076705537245399247461361244181 :=
  sound u45_4 _ [(216107591400,729064637350306440446721325516485931901127532229626608064281159686629815537845300045582712026315044465529159712596294817221775962,561146322665763284453483411199617785600710782953180281606641725223628182893428416606920019177616876878662105207554203017303248794134485825426418665672881058301838704544889369723327014659493457512237035463154118260186204799589567032439075346551675040472803610,483919503686901985464426533762231999700680009678828608452079608495665748028065252822587972502082762185178577784610624746267795682648803783358911307577534905466028706166318124424002926395213379558255692692970766941821420736068616727937772284220630242436339183),
(115604,4838227064444877142577431647338847898228169131466852286656700386331055765452085953869837689445445203637767699430832563906151,1404007962859031985838456258978698517019545772455994210466832230307758278292805627814923112983416793254807191464590756666746008538759579651476816112146914730336623382376525632764457575169830628135072050870227820238680014236724741057851786103814382,618372718921375618398855685290306537801033970918993510989874815808646799341988202239305592551799732633260425555542227055734861851779033788325789426929626730855497246223514156515600454258225049228373066485436208032586996337782754513385904968390211),
(314,14145253425607820395670496416025525773800792949178742554537483364505030643287307027401442674224791286248725417991331437939,12950414790889277793053137109374185417685136915376349329233863469726233172519084015078310861097631503725048036917838037665739321390736404932742301584135598700871218857755792796405865798292817583318407313543368892392323760717640948185952900169,23537024238384029364959082041766351731674183952698559705131532467545986407757493152894084664952296836593447736700666750423278611920406015212924111094892250512783891576602142002787570941870532794371145096359992805293124620812084246660509571115)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_2 : Nat.Prime 497870656642336918233694274915377020645556437064046616487165074796148426428155892310570742473373581737478588838171092160328383065807252159791478774404904641155961468585464121559737268840501602355292386793314955443364805022832128512157351273910590618384185593209155338091 :=
  sound u45_3 _ [(114464,1195403417795994693504819467565760137605392495990456905034064829346915119015575162448190585132977835796112026863900750012398597022007958,13107406383788629924555417649352211277590731445109644602259698482569088973597518272355900005087103503540532464379465732526748494599404987947324248060312863879008437007910166248222569114699373529080430304705572938870124162778150691953872344035611281056553288850039012493,475996059402417582251641766697780991852422092596875117643829886919689323117205783659545270474046241331287525841910990666219262319110544344009731936064257468182173726332304648517804019607926456340847200197753361729939178816900979569145555229363822862056533716400405917825),
(4,8342194020530206991679851720810244419651072909564093425080899237007989164264391286121023248761626700607609696992708545272143264297751,482444891337704250281873758161601115473333706666103319671827790147145787083418235294112857405770521510675144053279965235784945436836224677262340588211562246193638305936432519837839640796332838697699249450300730572424197026088827567654343340998720114318027205748248,2082298503183225454748657080556468473984414720024996396392058587868644486805579361032671919380069918644615683893841314496654570529270694778743008784267776459110451651215784904154891399181776013643531529891743851572295273957247658460734396353009459626101500548021626),
(1706729,184260919534251859759914764211293581709528409446865554600885461503034456763970515742754742841862927654223195122472568892247416199656,528418019714068180617247411758384448322106461864881440172116292176308544467445529730111479157846035036485465980272961177133564793252203888927247550067107095981702292230637813636060201076515172094471583539373957285277582826723345513727257822012510392448446715448251,413568913039940516969237228094570286029862860821028160113625235864701007830996151258514981896902926730555204615631822464392832732219208196648111445961183213679920966998399951305392429876307253799591529339372427779512923122972417223649443628285422144436385103644595)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u45_1 : Nat.Prime 2130539850631043785588819713792153453064942509127182228740075668313590862931245402623099666461335094060138209181339444959690149499457059869069965984929662635078599115830228624432548261118576183565834514768292394521003541772467457799625665978383202569283788371714183592849334605801 :=
  sound u45_2 _ [(58,160202415928095649065446501243917141365696020017783121501361918454167743152398157861413093775627117653090825908337665180731335735955478153038,1033251889162056320389404998051312237891523899659060708335781034195502636029721212658992665379467683611919256040812741596143073901939170134775280558326088207176520076061962057839784884107864369148283730884344304171295380780817792147918326888425774529793476393147028068627337195934,979287945282096936058222808796949428237530710917284413132335025742739116149708914101013832339282583490070333414965208111521161631890252955551917829188182006396295324147593446703407812709528854724048923934961492486169448458109452434613181275311440741787353545233990147653489333824),
(73781102,13611445318062958966917075377426981299366087194116597808685380048675487982574066775550997033073168973696710708551401682064061871707809491894,12781487432734874108588927625358068494581965476960063844746197547316873113752373103189987261409572455540857069377880728153484756688363695828804752733176978362315855663764395637977688840184254935141310338514797711208313367805669206805631443479944166596010248887778420930583581497,1980255752922799063529171316612729537324086697958637120034490057659644176736913929627041314182043750277677597755554420097515522203983245670040372982471211468293535893582148089877686188409441252774799247572524398874601781717785774514348296595529574963685048714784440736614729877)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime45 : Nat.Prime 2553307918310128098274893483925012722575995908997150611556486539676239264445855849054714744777267997215994168436471972434847130410908338973206758380001729163376661706560702567299479357772224051841478769482237648769160620414489579177070265630720000000000000000000000000000000000000000001039 :=
  sound u45_1 _ [(32133,5336665917310741207598211610686629425341764274821823689366331653313826564989259767794949033661621643898828163082733956543836339339417107701527532,0,254263644238304092328967549174749517397972412908258665911636092429261295418984805528870775900535175652255575874004046043217926724008984215838380379594924662345714533788045923742984651069786830882609936693214410262217625638628149267622208513950788178325077345856879702287984293842606837181),
(37296,33210800730550972041670373275445951222405748391432081011524296734486902954493792559637192368718860495613088140665106233626812344620523910515031,0,29817607069180275980101078166942639038627515352711501348295010706016083587987274247451761551999046190406865749598249948587946536879105346419477678059609847216271996289205946425342687759370621736571273086598058583253194053499046210284079406975744076631936587599871906250179944355538284)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact45 : a 45 = 1039 := by
  apply identify (m := 197) (v := 2553307918310128098274893483925012722575995908997150611556486539676239264445855849054714744777267997215994168436471972434847130410908338973206758380001729163376661706560702567299479357772224051841478769482237648769160620414489579177070265630720000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime45 <;> decide +kernel
def l46 : Rows := [(171986002017918647897501,2,[2,2,5,5,5,5,8906837,7723774534907]),(7723774534907,2,[2,109,35430158417]),(35430158417,3,[2,2,2,2,31,71431771]),(71431771,3,[2,3,5,97,24547]),(24547,2,[2,3,4091]),(4091,2,[2,5,409]),(8906837,2,[2,2,643,3463]),(3463,3,[2,3,577]),(577,5,[2,2,2,2,2,2,3,3]),(643,11,[2,3,107])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_9 : Nat.Prime 35106353335408542887312383538691299572627023198583271276101894045727351974432937047479266926976047 :=
  sound (valid_sound l46 (by decide +kernel) 171986002017918647897501 (by decide +kernel)) _ [(376744,14452017763749940968551156733698153491402756719315,1206183300973651074509443509872802066115585435543618634994863732953601355103169648624630120291868,26207383656678013565623084422026618791665340698886590531833480111424855024278954489607335513785210),
(25,37770870663092912376585944508804693663361583532,85576123026470078622933118211762820234364252396112638314122574949134048921067797677904208760,3659788438303832744200722895512283453014364171485674042730459254410086453279785526559657828),
(1473541463803348,7702339210714072222775869284844093090015889898,447856954587816264250204163636685152071380409076323845933681171268204823048118193132949574,1407956076747112758480497934965310315087164069258727926056935694480628586683249906814044812),
(19473607,54361290244567256215369606434773309381,2144301421781801006342119007174790878053092029105120838412624465366941680393,1304496439783296794455387017098207733773234281301391386847508519059165224496),
(184520781486592870113,43028327648884906327421983803398249,0,100645850999218238659900725855381763857168068955446769853162853299976),
(450,2754285844349854828815419,66730687542005875994912319778819384221276030229,460281118897050214318974168609552044953299250702),
(3993010,27889435601644125067747,95581625076077265850778768013326744630506273,1203335337710764564497392517697320824982343280),
(2277924399070202,58313473938677633198,293479061923671186621510298745828051950,45749259956677270503293942531243777823)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_8 : Nat.Prime 233206050031771246800457445420421076951234086029370621460990027037974111703011889750393915595572492936172167631521800427930599 :=
  sound u46_9 _ [(78177698,1907120845521658398247427139160075620687097461048329525726104215,200347927779155716263536433238344779887335613043179912628665923202124782768725196973945791095881351954765488890751888754671296,207680556200113932831565131745904896749719325678813082357945180647443152443156331300120781670345584314320542837856762374964462),
(387,147985399873343436311626543710547864011312632574966489546248,0,463424667061251345348524403977787236028414066074319872710313459706978070643728199722116150623599268997373113354050078),
(3,11062261827805942669257680707781476940941897781582401798832,0,6163341909659971745015817151687886712708881688259072738947078617467688463361505983073686158104445843402208425775259),
(501416,3195916883992696495018566477693292267257093724448470577703,1215415432300063832069945525260922211240921283628006279964262943989267396623054167710674605550777143391413217188485,233701500490472980515736979510228663279470573941548241791186467325876733560225421075767021783364617100229466614257),
(4,4330901864058143425134461466451410916192708465638064135,0,2255870542074870892456424525299915823218442942379090173144762303252964854716875962642825829404408393367409363),
(242,2587771871942822265030510030466282598489687712874395475,1253927840968730264485296670688292657025981504580660543591251105573967790847743447086499129652665673799836147,418801915840756799743887961009869353018708127646647249917482551888476039024567200729615426138060578864276141),
(150787538,35495364359282452453718076798516608868966246320794026,3975060977893132467147734864492846517307742622555081328320082484116451068593506221934799412091373347587849,2232556555219457816677521696359801377954066199959227068723846158876583552866275366939160427420317564430772)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_7 : Nat.Prime 114631892149597539502245084394435893833926062254995709367558449782798876176861794853553001678694692449728376051179428318783409930843809652344147252721099954527043400923899 :=
  sound u46_8 _ [(195487063054,7219026354813997828430047513133214681668845922286105870563732771171515818328854585575,7855337978246294559163168538468945705433598474375574672312737376662121652254618895161615238996344854052389173713510254725986598784733794123369788018271829517908001539482,11395764807415964296536914959802115025802266174738086803164376029851010503125479984264914936769963238294529046237996304766059607514938859971420487604177387913082823617612),
(78708176,21160828001222951401126443728943076752312236583981868640592281013146684304781762,559775506860457339960752417300202047067503102956823567064221903341693807296621065868180543172232327737358128423633262957451094749326739109122744448670889653094,11441854315480207487162418271029405791215089650763032113064616270969906943055704512943269561750835645861503863049847763403986323334401564794560387516620136520),
(97938878418747,10301127396629027088885112918172923264139279082628015218056262155120720620709,1684175001181128832545104797238193201060400120491897598210806808108948552905526839245245696032893236999280728772574672738799925750426121292805728511162,997115161961519116013671198086249969599439898907254629438574556039794720450040304531625236612555938188008451458372140752874733100138403953998601474580),
(4438644,54040996059460346758448799400899610756080161633881945192346196525867,33234607973781703546652683636182417683485892827701627969406980295393110040710878436971859758772819975615718106827891152323073626045614069,27732302018026646579173833464591891187505366344123761142202425252429025512032229574073369848722953238301287613150382854424302704283781642),
(73489,256034227236773684925996916735726567726848204372297416843924945640,0,14942572847668134362543278733210260293779334040692139302954733395888427132038192341678602101095368906238827779285318410018632118999)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_6 : Nat.Prime 2193784632144797125609873033292214235475709707430231111827675266551680419334163204460407984588137339936745631299575908705335903762694624968822759993271595597952357936924945568492337717397325970298705517 :=
  sound u46_7 _ [(803592981,52051147139526937632041805607439919612315925716130648999688000940436028615330620324654304900573383469,2191365981510786295954926803687956599302738331266817193428208242874836559375973973591363408594061184132838306886993696601099534573187227130540675561936885934096734228954660714921699130295504740211801738,212213216759212606884218215052749844603267724885848225010463180055291220915248628144913917200438801184843200430562645178597387964123252238919332585471701801096127206942444065939662557370335241167539224),
(9800398273,6236353360684980903444291281323595224582327172042140832739016469691601503416763095428727988433416,1409414934167877524795746439862100631672421671416837644481618158844926450531669745618457244883402994743258898875704368070953578160307567186749451586892219234308675407015565427796649805082374295,1390421907908714221993532644903617954959072833091846521615466172286183506583735322203136862197825404610158033123812960803922309868872357510591143206626635369071410201665754121261160796109454918),
(1591256,24750637380574507196879362967732378911835114615634111380647441444029338682406783726022832971,133221058654766287220653643983381341904419898176105047733256582792353977533687811951131023943334977258548791900479630096885360191234197344875681755373663837798720941825557043362003436,139362167739994873774550275765374815245865567621166294315538206692477091698839454661147307100125989791223119150621378938105025990870397625201203496691267131456354866071085103074774910),
(1527104,52777945505192108647232900283805654375678865791571818589302638910311361170469145116533071,4409303757800281970879465323498221587049515396087432144404530434767710522390921195400723924880822864461318978403737934360982061951497611253801742314708596094797210862070579068,152459896245194093137878286048885043496635284918157642887941834368488747285355184414378643483110254015820521760427043378930095988711025372335735229907079327015318930172169490514)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_5 : Nat.Prime 477373406899223022981121175113384457771611957849070883935692768325969698131097507222865132107536484986362637421336089110936313981749101001443884332989515136577092874400366416753166354606767630415571490794936712254471 :=
  sound u46_6 _ [(1652,348344597470098392749483037164124319116064499793349410764834358557825593724740155333246751961422732195217606,386241495668478818397688068071968327349904403142406024947139083435821410437052262152671426614034795376972081587238404400177155847180462366937559904496474468174766259163346871805493787024771964547972027783476032519886,361832407836072293080558310951066207433498958387221923046608117204867045305387634517029995771404480409469914251730745008574966096643912828022099207635479635601431408734395602312456911677350412648461376349078095557364),
(27597056,35236723118428165444067934601170891422342826584754959270261970501795747859644081866698957253369094006291591,175542743115572876684955811110153258906111619790043846505671230400508512757466652030453725330189499604238020613240416213685292701615951763464714268335630318871321273426139608347874212070729233735560366774756648288,277719161580652179559215675211068392999807503448673091300352669314766926238906367347712347379220748348298880728603843340804256374852831254955752137868524761366541705986045358152376764177756872010448152872943381877),
(4773,295389544783659436611662985526180721288790155184865945379494576683943328353727091103855767654971274365,0,5146570187620355274348257328357673571655797072727480225017660099111824253197391958720377123952143132967105387033963381002395309480683490259125246610496278171230055820539460500160608943298430513113865465497)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_4 : Nat.Prime 2425090512211620146084468049392336485569895969036918090551999051282422869833793354993394124023943460762853454337954113243527887033740801286222620865280193442460618418883172160296279099315378382272151728561438140631073793536959555309209 :=
  sound u46_5 _ [(84866492,5994420214123023021173586557601803921182637308812996213123441518311714347924017546936417844582453472813889697408343146,82420450002168289447951864728119795170271103133472934584371934622160784166988424420906907329019102658999178646778508201620326748903583555733251388931704487524909328210365997662648582113718426016759242093917652692943090802125982842477,908980922540816596030122999376288492554815348384141893922302809059595001000733555531517160056562175842024152148988209477474440020327440683898965075200083780971781164476780920610956055449042715739630084615182078785824986453669746589472),
(4066,540534304120700799199166610554534173249880312386615219010871452859294864743206813236655349965710679275381509951138,25027000951243406037596954623470898707435682492381447118993146924685699337133599851870155326641852831300669949442244800320759582243489687699327348071084175279983176846142627286601329994655454527060066844921533505687499574352902,19475032930399654780100084420177112818171293825897780812629036192216972280712602145857346915313008630607958753684900092060240854432827002077091948505938183848802147487163433524875708345173792846549293769556215300712186440124790),
(14721976,10430672981196126078192934569442883324157333521632921920022490322526169829227164515841067096076520619326109234166,3457594413031892989626011911686524029144809835858863566320310599323619872383581657023054845993584428961935168298862772215147562420583513895655727744551177935504286048879259715201547068974667244233433026741274210247588282483,6130758725522384621148060141763594855712943668607479073528562645017393584230466280696769099422395136234663480154651596295647894900038174009480427773652211291473312859570692950807099849425022387590279521763036192396024850128)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_3 : Nat.Prime 16695529145979455799269381976936357244011343808745494393332821264233427665588210589190075152610369024405468812089309617846645356851974951335726207213126781664343125489734429434720656046598257299187004074184163728702133455554568810020059994812927130380287975033 :=
  sound u46_4 _ [(12960,16215740951366077481247071763223009278028686296749153973113457325112761844052542386811634764766361625480797022751366102480198987186,1415642283365114344337684185614130430981603619529609918915319109418706097221296462711249179059204800757713617373730892619571713625657132690422980136366910257462247177646506872039855873324369075629074203498564372723354264233412832527384446705915145365020768073,11779518057010369500278865232243919995196972931243310227506723795700409818222608197934741853706414895012982472524347807434415815425073348360583000535222568153878561780174571873013350028960662122697178789576804179744116149739304502675840423593378745565450100290),
(851300021482793536,107594437528614332084387163112178524563299678915453887118188542295894817531327278079357052080520981421052827994547632324908682130,0,387034971262033857411448129897037162425859466523914773357166429570126091734840013860176342185637341877638076160836822089763653361438620753334811247407755211791965909442523525861371276191104580945378793561463452680118503014336899902310749786680837130375733),
(624,86449705858048768411024962879742754545098122227001774321080095970966175996999807770830871959517272727814898637816209815,0,1340922281429475581498240627853839811513683508857649432482656698090241550191996702599073627138661711165221028897797001037945927008973079547922747251704291215573664633067463649098696360943920250054638411113279527461515342736910470246720525)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_2 : Nat.Prime 400323008981839717518609024351489028779150288193210136461919298471325222874907245711863939323820614206438059358796269465376620394631895847102847984609669533842406010241854501067951330140346753791063992288305889095456254936895582122270073631947633754778154440110964980849353 :=
  sound u46_3 _ [(55892,80011151022127769048055179247779626331863044166752523742586763439589143912763366358500731543311321867283931350551826875521515837620944887,58492257713270943490582026631435522213893443728938008074818262862293508396362046460013824204370862223869487718057254412615494145057348735805775775816233200308057487827870115020229049549113973880354221372601939114271307179354860246951251550323043634833743945039738034123447,227283806731611833609452278744878875726421830574986949852691987585656545034172158570387530136129604278310529180644338229826165362365244403031800537327009278921637124628452738706864149874618155149193245274120737483046945351058324179583197805280795647049913718876321546248017),
(429003380,304763101289288091740297128187041383384323904438309105601326914430943371666700266436481647195440672354784549699330641093012085889611855,4557277479060627455173664984621142627588192109905709847250489359125655449598134986225554036374774075261378081072014118257189580551616285848546110641246203650835788327772349910878201547317981605169539326339242311997446608547589153480373408386484883906003943889128256240,4240107015964104106093202243823700183631150724955626258843330703510157696850661174673613390257778075994336060880594611992594675621241885864815753992251707067493852963496442084440709307002201532392662749821240981858542320524020301859228668188108547586229040025884200045)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u46_1 : Nat.Prime 20193253348265551766960683849947550185289410497157182987466718021209975422345221251096125572947888950046831165400144942880313636594179943079819270710595693107612976352625396478372725309251136231599515500748674953634434287587826382352500401736291454930270746705990320073658894243853 :=
  sound u46_2 _ [(40,565255187380774108561272212571353398324249036308049932440764266216796305939649010442957716163070062821458963675151167812076774319416274504266,8774093896457628660179315806284832594380222061400529222434302067848422678217813131208740925002401737737357448095089305151487504109502329938920505974779463608065271002736099332360002568122638114994669248528185278831183113694950376627843178202502247300039691349038383049133377728633,904530774716166239048829929875485486001783949494298572832661321485275950063478863536455993069817833765039822955619833843356522143247443402325102770221116254916730460946705635286897710340524034998186595677392227028108957853513716417971835069399744712241714657376888519512246983433),
(1261060,81797196901525577972007965765799914727028630781284208597438352151831791027798359416874290631328470407670332609033679263504929648197767661226,389062062225794558547534278963840644571658530267755473707773063087567822497589924892118719896191981753031039153410579914109379584987026387922893307914128098531229622464399564699470659886401524857545463814841416369032078678354602558708598333598139556167831377823207401248550975035,99222016953567928032911205190766558651888462896063276386924571817194810516024141449780155057754786240273939727026474315797244289950799673465821881246218171577665689939318564108883289862974121555564534266030819045617568930878818938153528956269239635366459802767322164586101492613)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime46 : Nat.Prime 505554967825405363458428909817152519070047189981435821088184334855895374360279458112833519465899063448766845350421450542099731821359851116694938159240342374348579017899019108325296912838900362264612796357483054456293802842068936677059912594882560000000000000000000000000000000000000000001367 :=
  sound u46_1 _ [(129435,87707106455261267553577382349283821810025082446785149881267146095698785649947727930742209573494116061598503608453348750968962701116485940324575657,105965310744723982629638838153329962190288663678127229476668591597422201883708640378282786923388635964706915234843032414847952855965843994066161318223441497738731290260812225106559706605607398956195504051805588343356830821135614179212558305034334393912817664844099571608570236992596394746924,442593514290382812790239424104730421411579151575662715411871889812757078727751500798566953493307368113561413798032422654953460335389911015773104459932106438817466388272996516282997452748245424703143688954240886571475811237256028675212526066535473893138070504610549618695446141525250090818981),
(193424,249648744311275377944257963757017343264928724178612119450518493190858244606189583813438286351901905001084061333783559273454148944223792042387650,2253767810089427633750965388826901614662591974179045137910850604835460124717151347219746153115529928260153852343214099570689251143654633448631915144756648871681336875630394921297432473109258542769596186993877741293425667326503240255058480009456218140591822325653740885916820533280922686,123537406946759918276512947681734878715403436101906469046436390488849731639409347769504965763600186024118129487148794502826364166368367148030939352154595345914171210691756000301226358380771131629583780779146251457466141013620510671181860473276422776849518909970499085753697852819121533)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact46 : a 46 = 1367 := by
  apply identify (m := 199) (v := 505554967825405363458428909817152519070047189981435821088184334855895374360279458112833519465899063448766845350421450542099731821359851116694938159240342374348579017899019108325296912838900362264612796357483054456293802842068936677059912594882560000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime46 <;> decide +kernel
def l47 : Rows := [(13099734639583566841291963,2,[2,3,223,241981,40459929127913429]),(40459929127913429,2,[2,2,7,7,206428209836293]),(206428209836293,2,[2,2,3,3,3,3,637124104433]),(637124104433,3,[2,2,2,2,17,2342368031]),(2342368031,11,[2,5,107,311,7039]),(7039,3,[2,3,3,17,23]),(241981,17,[2,2,3,5,37,109])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_10 : Nat.Prime 1186330202750093311217905423153509308392146428278229609587790190370490312897145640304940553 :=
  sound (valid_sound l47 (by decide +kernel) 13099734639583566841291963 (by decide +kernel)) _ [(14186388,1633318067680891550885601813122396506061316458,0,753345681726131620165818942105446712577603975807882134760901221701812396729394476165247525),
(565379443033356,767888707952194817807626605627777081498362,0,15675837982724747108172263038099527477574405151003006808380513151414788852099123611),
(1979213,22112368242849867281473425097252336,88880225175470190644636349280696368270796742997387128471574400307911,120522986682194912917337488864757060391260364109177936708698149636779),
(1577676,3613859701862307765519894540323,0,34382350068798219929472195626831333018836937120854404802950339),
(1323,26051900609396727405404813324,0,8922671018712810753693989898572969187902226354509015154),
(19574373,742606209567813771925543352,0,10411456831979074744954155643683349289037811573796107),
(383772,139085059850858970866555,0,1807187121888413342720197142742825195661868870),
(296665261,263385050041455642276,0,1516255909262035030474402853643220060284),
(28521,13423463075190821,0,6805275873553306128889175915651),
(43,94741419572064,0,157135578915906202006715508)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_9 : Nat.Prime 376231291897959104718592987516834002909174240106364424670835661366039686434603881571332507158692203624335220075458819822241805907473 :=
  sound u47_10 _ [(2305268032,1654897472809414763623565932564874242484614783998145787436347965279,51713716834700145495963105488258924348019179952199074991237195701136184138843825148232687866328199771813715934172517355630927158578,252834559790293729609970194415700468220008057536184842698357854600756291803441377262198385172548328311553082195456377551430597313903),
(283,3116496958282554355156716721587717935136593550274751132799337,0,43268128744889914365422634160979771749378224950683872123543321440761189017154043960677339969407440199816882334557038237536),
(6338448,1891453275996439881483374020291216342327728785228870828668103,0,408699014123680275112169010297802304500103691727046420870040099453154889929104510762309381998923207523952455027994195609),
(158179,1063487517455788191107514847927320595198607867082205973568,31809947603522317190743264133829960944520765223719871840431401205370475886135285265269077692431232120967502048078,51032218178075199632277177010405069593082295748316951710284691116800650220644588516620512418675198159369541597969),
(133599,712999341708693881168852506862151835239288684596719865,0,90006121274256642184814310487436162950188341779068518745100779722063263737445168219293043518411776961391154),
(383673031,2474675337386568502339796545624930723436719337126653,0,1967784522007893857282135545200416354486408270955568205328316706460818654987631252071226424839899239634),
(9459,423626903442348311710130719247070653204740665749,0,7972152432324100465057125098253280826017582871229296421750578497219726636959324630096267542005)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_8 : Nat.Prime 4759392006406270464769450213001934591561159075209420950890047292897702588925718251768807033655647453289833913161585171722572388366407850432673269501101349527265013686347909179 :=
  sound u47_9 _ [(13,7969196694542882891321345218714808012390244657673057912929205714300140194470467803180797,0,2202588456013212733502223478645889994817383028007798479334334652339161932817782923753106845672001532654485306208825745813654356790248645207746370397968708915335105219065078038),
(35172812785212,1000296721699882417844414258157728603829726346629882563721498198190726875490346986267487,365324663575573498348465932609422864627204662212002491101814170028890917966323516374819343487827820646371134210412798913217076362263051874218337809193597883378931230366992768,175728644647005425212193413994311836192917306992991121454827900122461095670300647057141774165216759315687140483171567852386375950686440315082410061692161047647453562315589410),
(7526813778692914,296532885531189427535415504517401158115374817814806392770639344716834376895160358,3705820480707771125807098741931380200225727079434131951071710027839802340611317569982953990394422035820467667488624806417067305847317577602262307086495380698512,6614038667382856738863106583286949934742895111592445527186773827532300501845863207885123660164582005220799189638058924298669973810199932979071284303445334838906),
(891592,1973096477718670184385854118438314303809846544538073329163432057064666311,63238293046737827085750927894965559145246678258794261005538892181496939572975774734657396566104209226634767325423162473232988185056055910955849,273216292375047931650143624018232348666856407799978479225487086839371342910678947701695551050239141496096496158062528445725335987919055651211309),
(4122577,4478219881590689036370888234425806980295552523998226913723985700160296,267771250937863742802903145480567715555803477974583716788998047133360387387281741555309495922988754432280125178507503630931992816742521335,798568346495276626890318553344265262255650823728831449076764421873640913596505567550170865653765063105818711981963283050342550825032749696)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_7 : Nat.Prime 144738720824877436531227269363908654488048661041098273823196191877874314326258780683196672047578440889546662614017139832823036173765795086938517354342073721426123966975869705380316989857684660929111646756790525929 :=
  sound u47_8 _ [(99438675126032020,46659628452559950619016182512325200435875461617591337054324659822265256327375032889749982785389891236003223,138216674122797172570646354692274248487921578520460175154349903561028479577602507858016115509540081668041450901093393648123339760186039924244804235726847529675339620833300001081785464795083377404883848672174892699,118736326633420890325518656232435767578888232911321494166504860844495297703890918282605362039566651367706836699437810544338439947186393006493811148385886164247878408517442885973516373622169815725279324572030929620),
(155236432,145453199524668336399206958348291542862007379441637904513989153242686554915511711532356884864768719,1372460511430532210804722398955855493199030829971704353930485762366070078335763170492652944032766868470809104030890036213750508050539393325572150976137324961384307430066819542139516300619148522762,1417648491215044096544320507888185654953501760121342089004357436922745122138354710420423080566992699191548313265978071713057341442957484922882003068351968430651726702772249357494147069098522381236),
(271,8097802277412409927362255904312238281497967679246710844825415149847468351573468233884715243629,5927011239620268811436054358373649856372255226938617110823813293396018321822721735133248367618335711435133431360139000850998036118737916273974185580755915086032784165854300136666051920405,2222766996236740677001600928124697003432717472326093758610203781593614368643753875179223388860508842427311643053433618756846936428730610679820733562084944848192639991659703860484579533126),
(7269674752,742334521183409272791182030331773375513697055428630643309992806989843914427232629525136961823,25747741708301758943320307217069142650470280567222037511647465647015922508210698498106536855422390108380066709427538579856845892595945213338892443503822546009049499614461506825388279933,16360786988718210397369101043270433561232793469671110391491725938858050568534963884768197652159081565780985426980037979853743159265814202159824098954683940155029899653987102881272319204)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_6 : Nat.Prime 2804868698193315969329866726170569391570150529221357192562335454311816826699568315853638209382235815132005892323564694163854352583666455257772395925205144432224880365933047701303563867766917412972075108084448201053787855894034349 :=
  sound u47_7 _ [(3139,5618759412951207121377919845833761268476886502151008472165155140542885716375689690842121869238799951915766710579120,0,254430201466430067751530298838384578371022432645995206984535808790105338762183278722960145388989909406304732639397487625824939464959117113365169239557297437771487148799293620806129956623110977496376244752204517493764010669015114),
(26856,85320869180384768842398180504220041472536267195636392620280826274197474815606362293079603470116107969739075220446,327344561513193924156029237901249033504657061160212956733032553774864459555929282116046230569969075643261621815649278641264110569184502122915872786465993857202595553002340788750779608448384054404105908560918098145989155947726,255987618606439394873541579767872215667865982606924161485817134551569298436974048002922051362898566320785773606208633745758760027309494158865375833476627560361376604255475258932993687240732141820060643322065991498425808216242),
(229876810,255316822353030280606229676366267446641387196506675532068316306396321815782734749061900937884735157969064625546,32314278893967726627542603566105621811063229318309880266735912098562012406527363196043258357558826066266322608127198713786805850401834401344853126753279855779700025138272903299097564966313962307532107048500903655461493344,5894311062602863873877646424296953347707453823634044715206946608946700047309486969334685737783221014679581014682174504867334617483519707975558744897245782517480701821139176759191510817794161248236569904684714211704395101)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_5 : Nat.Prime 22883510502589919653492633417612594385822118336704559221843932214959086120609253428436442916902298529748663618296369794794796411880624922364646391442832281411566805098428709203648735239255860618950170475654708897795099447953543455872113836924909873823900165881549 :=
  sound u47_6 _ [(3093460026404658732,585149491574119715361289712419748870366298061648896217617547219107368580161588447542903669520391380480860416751627745387693522132175,15026252821186077960418182826989602905045073331029640824726311970448450938118536228688300216534069548919944039858487988219040631703462179192041721960908894803136233692343722897177420569460271484285856947387194450682204549142511566414107770172983728987229790367077,6099958648203410521878490436444247089814139961608195322247017122533491394376708403834518301532014018141003831759690406324344679775553468116096539038597119240861605178643929681196193988528389534521093004258284839672734591470349715124695411731515637083495374874921),
(71587005301,223583109265771746021357305014191767648013875373000138538671384445893481335004271802142460092152932303776262369775962839188,0,5344016005813689985120440020204869021204913403803242755733527525923775834418813324026803996233975239572599078020055109176348294418292771950948609897188246735419832729746259406369605368561910253518693761754174624965350791858835650698533292386811),
(36841,1258494400008354047958449038280913851950578033246211100417911044880014647822971009573847669637535594557001846358235240,0,25376704261269388463661383834369324823791613259072251573306402124524707052459029593888037718410726810864356261427473957073252613346663308656044294305239078445889640989275661503814376602899790226339238421453854006640246789102822671820)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_4 : Nat.Prime 83109733548012660659198625339368443499403671515731931113644222317437049029553889957957238840929195550574440671163577665825266333491718266109665574454364531155289175045016748864789071527411831406063697690563990219309172631300043240818153686307011253361524408147960732484731 :=
  sound u47_5 _ [(989,35404186342781031819678696691700031685643272642614027787085078634593107023404813852827509600591084625182128149005875427588176419195263173,79684926875463807491732273404853737451291095827931103301416726686383593634604648058160692589985708918759613048730736163902492972446896235925819297241468676538368559351169090643060617718457199424843130812292245720665256321768884186985619079561070867058360437288564762035395,81032443193122443406899371031487465902685715606992570926725722478765927511648619989500865020941354010039586163058792046232650004765320057268250845328388206103774227848680555450710188130486374379395063871777715204602344768981762428886164448968396515403503238012787495469632),
(3672256,377376311471947397620048136123023571412211263903232112056060917443895660966004033678816203318147060301648158138853103897954054219161218,19752973808026784088334652093396643025026771084225515502363626225555490783445811501311170375446130756657067892270335049353292356808349423456480536247223997867466271483394348145950572854634013894644641638598892805839192156926877038230736158433508823635335418131956841460,21275480651344439401581440971280893597634231659805263742945303361413463364819702234999009085802944536760995396958260821755190483434873527228822644840000322598580085157667288755108858494316953558134127267291155429417681261937005891661578354245227591655222478584149221890)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_3 : Nat.Prime 202164094416606605002858019343512381338525433347331859506215116210276352016193719107171151651604904459990124634842718017809297055153270715440840339202487866822530045083675946765168395917614070796846016996020155472736219002068161880522530657434904692112505134122238056897985584063 :=
  sound u47_4 _ [(11,53352130412373032830899730115510207262453848671725728625059431467931282468185903344769928956739101825498242789371992567522371579536296315901,113174508579392659690727294066951363258714267945980416949874555688050185931935898796055608121741520778630876471705064380214683750456056343162636266001148106267200865883469580933689921460032935806836572107887816031609438649078769334875943925892840625641511840592588331043975070978,164490956788577508782942887358047098988526414952775055474567919495490971998671501069401369287349141885687768070092225846500635229707216294442805884453169178543499250296614943192263705001833509836340389877823630632603879156856769392146564160073541586034038896617696711137789273290),
(221136,5239878765587359756520656909295997972689338712606139065718438609541755046240088270092053886504524727428539352916655771120207628498173731534,6056676672348513904095756774211162204065213464684246360934006116655489070190006212636161284310586170576057344876742628719717600155609956884382631279584230840392991395347751993992133831414806432361834643720331211312913165937203775124207981506076056231776457389655851198407648610,15241783902013796123767040896728108951273073749891518772208070975854273680458961112688855880817778668219806184256884811077827340283575862917013494903600900904369075105898311666313738671456621680234205300466725877324245120542841350412536952903895525212970938467914655914089127450)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_2 : Nat.Prime 36969054307065683293423848880346362507241332808971994733268575165541951470006529929132116003942040971826730203762692191495750557054970688151869507841880227754068632490644701361158896837454829675673443482138550472866177798924677097635512165990125169573124996442466572472494651382838737461489407756919 :=
  sound u47_3 _ [(380,462741781678547979883155988201920190629132704157648685945037874078389788858849923884239852962482112132554214126726422343315583998546795110198335453723,28208334488402480528256891396217915033854539553148714028037873723603424194091848256693697926953041434437922193637941583645046091975814263081787596317883446042967117203561104533369116083140643303344325642109135510218385187201639703598160114183255691693690048662403542570818095646256352596695112175697,7235833922554301057650797977400953875255586418277599545454233981501692676504648422761230463118378613886855609737362933134394780508456546265224203966891644424565143734768826363570503518014692275538387913661107133100023907253443754837281898603483996518593784159888965617348700326465413684067445757077),
(481227812977072071,38202909967531634468731868065028197298742941900888925662611893020339983655096566478015951732063205325230538317980420551780549591615798577763956980085,0,51627946300571489212193434395456178443425773879618848098991632335546316528201894458733142499362508585019631735772584863659895713706989979495875968017955638737566976172014653232899103808585627277447042575925069907187905985436027369500342672424460923818867397389449494518355620189811732547380783238)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u47_1 : Nat.Prime 130857121979717759511595436361294179745202881470696559080635845215658554840584991958731903969800727270791217660798263235436325787946789871673897055258043673765254653958662508095559889975738742891415588606172012970147273546938012640698236988831989898299745300209538722091603264584122578859348780113716499203767757 :=
  sound u47_2 _ [(199663776,1194464492895738191499589168742901852395212732168054263394728398555733991050190746499101438314914536841802946076415938285223524185065442896654798849122690343,8890726294358811826293277653766894687613075845594627052124955349230693203733100128181627121318995406314797480722836404138261017969679565406947040526089686637682535758972477035302289838148295408565898794324757461439853976279122107187260807341712206125153314446212124544792523824123393458762533544139088965280551,17244735334524794958953123939472426807397395257135847072244257970821459515089566143874513767374645100433086348447530423976220225141389097990147021524085895723561779109134950006536654410715305053753542784701799720329093723632888892458410267949770739909156741220817368628593248434216658835871143878003629641818281),
(17728,96261744116748534524893068730670960908149563751241941307270872507843744449924628995674837395408321207350563659205547179128835392193241030588938997031859,114870226281453662390249740203934903031282317018225965623659635567893669701893987688857055430992457328299754510306603960606402267359025975739875783953499158617159175510329212956031671347609767525363455467487422431567615908969554155507247299768245930086507811621818462114574390125110825044148588703979370,330054348117671483683324252569339820378800002458111994076360690358033894698917697323498968511894366114899692970082738042065250306969038007722666848112313648391297345592665038497278029860948194897570432054912172709546261864813694525879710907958903767184631035435958457336295406408551958906849381638453463)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime47 : Nat.Prime 13567266406857137306162214841938980555982634750881819245480324431959478965871851966281323803588939403435633447071563932250038257694323173895149646689153968102297245450706731486616398653242464773407459400363193518155289073149282034904848342276820687304588612853143961600000000000000000000000000000000000000000000001153 :=
  sound u47_1 _ [(1152,197781611993908560874859658876128819501597769278496419450090245059084152829898317239296845654893535632337636266177539576193622668982526614511924689820947566594,11692280321740288508726189114572653958821791748901855025193029371749406069240711963332711557033909004028029104403976506576176515908517549926030412367448163411766960110962091751992963897794848071509286990311277295419853696330200071940339428497510992825630769167838053173666016246430979833147710004440123565652480432162,551719609325449809171986097728992812836859445436151307786897708357768897425577712010938598383540625748485231564394235227261694686235675364063764506086203042363694621490971885968005449716639666886337019969903241680506683576231960764438562077786123437369027733783462482257565799876759378727383860195707905506340315137),
(90,10792972434506333970193262901249665799782451890687553825842664286932650708163725646970610333023305993595920431875787853714967638349603220782211651072296675646,1181994099093815583858164767463811113030653966817338745798708113564660786574282912001286027300172625371291674430604734370503618934822332399744658381389592105738193729473242363480666104448199118894841346840906438391509538359214602918710060982648730823754458321872491746246615019272061740074425172796281166526875319,11168476845972287258631802925881357175172036949369413543510182236524800362942315248074555282197310636649284630622931870742595487711790943279346723241886765513009369696613941995528516628626638674734125004730964644538513390288124864999193524813580494114890395226735257532401726664154770308595939368756438684151898060)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact47 : a 47 = 1153 := by
  apply identify (m := 211) (v := 13567266406857137306162214841938980555982634750881819245480324431959478965871851966281323803588939403435633447071563932250038257694323173895149646689153968102297245450706731486616398653242464773407459400363193518155289073149282034904848342276820687304588612853143961600000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime47 <;> decide +kernel
def l48 : Rows := [(5280230710521478027,3,[2,3,3,7,7,331,1931,10457,895709]),(895709,2,[2,2,11,20357]),(20357,2,[2,2,7,727]),(727,5,[2,3,11,11]),(10457,3,[2,2,2,1307]),(1307,2,[2,653]),(653,2,[2,2,163]),(1931,2,[2,5,193])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_12 : Nat.Prime 1089166221714028102071668328570951622706855101395312503040980545477 :=
  sound (valid_sound l48 (by decide +kernel) 5280230710521478027 (by decide +kernel)) _ [(25909,3805193292188751507968904704946708,0,544862935470068013738405395556780442796806278875764098806532871553),
(58981,910924755005365442961227595768,0,41632213120898543260457002389157490920790349618512661252019827),
(247,81796579253718427238628210444,0,118135561398268764390743530916548756843860785612308737358),
(696098896743,6787288128605641063132394657,0,2771029308574063105484874277527843275759890763134438554),
(586556709258916,2219816669940682955946,2939317480656197518400306278734004251012905,2991736925437663157549140211732760628817680),
(1338445147,90634311806701,0,1509008953847966231849450856)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_11 : Nat.Prime 2382336158251352277710566140934627337947362965001703180820636035547582918004667073501543790779375597999078685097 :=
  sound u48_12 _ [(258428,163818875176652103455747190324036259695054122852784608650,748653836707348681883975516548483750604220244329255216387713061556646505074261192077540155318690120195038201191,986753448749895934789044902960909146420552182804369031918994388921802824085693578754054536584132132881467289038),
(4,296588040351491092342644414557780439482693413419765931,0,7901155285754755717780608578578402366837634588176907118151978437307656015235077186102774248988983155908864),
(71,44217509598502005788388785101560446217113390201748520,1121853576248469512901203062954867871938546114920156077459681091313023176232572854168886230560371286907878,132908703478907134106623652621310483156388506776468314772338767253610375193130898161566652238637467610805),
(4,20858024099729583555638198355626423833417248700227058,18007617271724381237548092955463929983061289293239091595534966171515462319130342711919299778313725269489,11602724343397918561772641243972221204482285799572099035326214635534627327229170241541080477026699797641),
(8684825890,10429012049864791777819099177813211916708624350113526,2214624569682744682238177698612251716383830253521057779186520165254058603426259106099220994945550735720,2547365433095808475837072708111805507182302377784835844800693572946214744390008603143907838329634861346),
(31203559010,78093219613780504353130712065834852354282442046,702241476893647836837192883297053393770357217250738056074340110972616702599550758493246827467,781589893662647356906527591645380404232136413491530312830009450148128057360021758365373207894),
(39938400,452654881044280689976326239680496119964559,17575384087887731433860943862339279251631223975411268126578334803684510918784086155,4951357139523527392803257311150402126774127859481536810686003798805995804490792191),
(688390820,90603734080559308345673310456612225103,30202903787474353238162028513229597810178876885292449272835474129851093736,464957208904279238742086281682698673265900738434120365998352289783594083836)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_10 : Nat.Prime 2076014796413963999222775238297020807738369848353526248403173801238899376683710735808844924678612189562750541343400575720075226826076557701823 :=
  sound u48_11 _ [(9908,160991733208820342804671858210767580663475763788259602316243197675263542,192731228586346894195148729658723932503602893798569903797989764735149452648031136438429581171859829999388002825502050677880091487581874192068,1153651239934294573206443266106229461383440762471966567042406400401551672104690487184870591621075630958223088800756108900444798097843664667673),
(105729513236,1101902011460361523442802083423776543692882899349132907890871818452850,122251628181386166551471234867704384773394955652205731697471682875396151190511742787599060431660835646616555325977571114547853544432888464,139636586999015135165891143164727749777656933375658866441521754621200078159970569775251779823246925145402120330187761297991620265810920098),
(2304,5556211098535446326713596934431913047294186802641384349103448626,657118489820797810102051890021972939520423785890893656714655630121157251980818083684087609100286839900436066791089446054293959,1111590506357571009248365729437642821052302128848456662234357937931147669903687904478751037689982171281527990290458759296395916),
(60224,12169387983227422076479899150386324320685773497534496112232511,479720948611184330945738294080096805416315004628413667437411281027919676565706858414265435457793837036425540531042478582269,580919223601799813440157380958663980954977819290865103561114051134021409267483078444048750876411009671082380698971782442288),
(58,201873585679151795866858405124085357726829338484528533060414,12065416651778433080831319030807704134133885785816228425688943524274735703119152240942790814753720423015416925082688492,12230362428404987531082800488175570389500517094619599717180808965533222766120810981315073105905578244544508377903158826),
(103363,24584723381631031174001764085244233235987869940151900475724,0,240347767105808069429375158285093969159614118215717942195309641722557254176983283537145063245521775582995434336868833)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_9 : Nat.Prime 18988487848430067979463128504792169524402192510489025995092773280156685844543454423743861314745638006391266155641456393352230709887185570732198136924851611647949166493 :=
  sound u48_10 _ [(653746,326735624720669206359156992216759351983911028030648404927549390619356546642626611430,6538735084275995848153293633768648132214809341842635080097539112935174838133741424799409445821154425016383898859034716215408735468771535920779635197532710818615434826,4583518821276498450762263248767725874512176979930469486881539408682673165019618181887502518994866472921906985454281706595364646839909007009680927592652684221017925066),
(21,374012657943113479024774496806981980259219196924127058847961466688342179387458164,0,10713266257341875612078634249053505632443592759902247081368012326226758548505129834426410416840748937156568307100091488923079504241710133660133004326525381390661),
(225,148537928281090516727723042480138125277296943128382442102590130388008018400060232,986378254926672770985285461827748866264419487380725077614695138105298138096944837152413420606655783004301159294829954456658639503175166562443967064710276630076,1219993457166174838060560298510428902752094875697854999989569760065171926207835341118371826407033992903667979016458201159812004100664143456360724031076898197),
(26478103204,1065972515225946820014024212796678648057419743689888721121560671203497595664355,0,549676884541615828434614138732069276934161667569264978170967162301586616955663455498020823917841828049351500089428869245213874285372805453599698234546893066),
(111831,55180289477083714688387534265476908206883890592942998360679698585308777153,136352866939076802358646029945553726549303860017845870499285509367750752273144966969334094751536147071010183854319943523464823985273699037662450142,99504392048739313202137645506548505109270464063209265480707500534795445910550812504787976804026261305284261743289819678281945266889464089057451410)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_8 : Nat.Prime 217058733207878977469986528467296823225422371931364791380518637346508053273295641548988815460736490872708915910522485575520224076693511075160347577183700355107371347070069042617892519107 :=
  sound u48_9 _ [(8546697,995501380884552054101319620301682131550973789295805712783142587221301016059942620051989446780,201641636891610704781086753898883569572819221788631271664943902300836736058570685869672213459790018552747615233721580056280744379834383399324729653264027789303549890712319192805274781933,142065628063398318881031286057457921876957508251671894831968740850536006199387708611763668724308950372286381437816833000464623846984241445098900286550031404933541062387693277476052442721),
(3541,630336963850460281968498390995875595889245600415266036654544367307059626615175233263035824,21541965932773152914343813843799167869955271249024110677087556822096987647822650027155188618944337033036696126483763584096758901832079263922298183932234775539384929642432310185535,13360155176933037741591519266012432706246598947262404904366674349363541161365263940862976583881710213085672584571067810524867802932984524477095076491572566548332900641235902417247),
(47649,3279321815069193999554575244329792292959261706561542912594480073593219975957161606336485,0,2294864745789392851835527415876835885450017388503461351423449865522445462887949936891332712622969969888529243821711449940664725321459771381219414115852265528838831329866542861),
(7927,28776719674660770469961603948594050499265276584847690292261917652263094157675051587185,137863612867539912204372128564705259069005836834075356434062603941014844623053219219092098035984451083923847221220999116224681846888341370290253093507662177575313992534249,111915365595537831542131896368760744689058576714357965365005074768096709463753688991750252767206701182229118595145179679355259176704348953460701306869025919180785658340121)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_7 : Nat.Prime 18539959794048183517660947241461921926133657515719537022279592417975426219113347569464200847014626476656883598051672350002347355795484012975206611016708083648858118961407611037196968081395544266520084145439430543 :=
  sound u48_8 _ [(10379,8319536534645249172802783292574632416038187171644055048917842387602244626707356161917668051158110601166577,8484209507093108302197346774169547095737276507400439139119939277516507293427451955555831182409867427431869815900317085335325527115353218091236467351108451653120545230345186340478288472999635054800619017660891231,12244828114157578539919974145208371650955741785197028921605276863989972486074220875435537240464825958995683110534231466457851913960178110515590689550786610166396201350171897735614190846981998980982309695527884207),
(1271290945277,87818306101127595987713919130747514443883945799979057654277229574651242724060378955900363499311721474825,1717580804364474777483946936561623199719584209913092208418567185418820517528796441797548364926517071830117555587532010833085824513919654244253389253852390220717259530614873738916301394777619154825991411679344,1398541181722694901121211833062063713079875831022576041573365488875126717030097662610232375002049234258626187488065202147690961918535549156664501369236097525879224107076702779565227498734589631892714412599698),
(6473379352,96597656964400845953990664585451920979715960640626467500722525882569717435055803840156116008936503,820171422440956782916032993483858689653371146577557861901568018189462404960804170610556666380999977952140202336974854995664339190350330405828294930962997633207303869082677991496277208810028341171,813561329528643603907326331589403143025630906939646965740503620466454807660471824116914415237235423390947154014025405762407355509047027508344134007378605151873139358743810195409483271370101935651)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_6 : Nat.Prime 6105249362586823041211834451636494006023357579874208625904716198673371408023960470746939616050437257890657369251519619241797674363193938783721026249423194337574999896092685515923538398467249729112316620055690538046838259241052469097400689235201 :=
  sound u48_7 _ [(159566794560,307488055676742908017154387531627062677680441330054865030946094624922875628014520420602887806482742635083119540231640648322,671621499599156133873230803513978537548892384849025744885967584630499651857775035433354922584429910670088358431738866089355781845829119385102541344144582540114451270271901448458326814885103416721580127017299671742598876557508976267279860371158,567370565175427580379639641795433388593779776448456962091561280280513042572435660790828627117592549407178583658823116151610730354092246996181544214455245286130880227124611665437503726934717760190134700853936205069262215339904766752333862743419),
(6548018881,224183497387620672631601097714972827675548753186408619848105507615854420097825419492592193524647760784411678572179936,0,19746811325713158533966579141194842997679223271461890630497741526054975914253843657703455406342838699808388749392400097146544763828993258024139088673334493307057023045934252808725340916158241487891562791062296751395572901484237739202),
(315168043050,6681522067217199005482290685190798631110887738439696029271747049788047984939216576267782909473221047050982790922,4824019354570262064616476607516763217430147145612546336269307804649625433906600841668316509227641859495916639457936956932936839279594625550939956479583454452648110676977305307120321222342544707211655814270083996096573432044,777463168016959826557359554311187168169662684039858405262307243760562090309234305489460241195454990701400546424193417545278953847465921763516940387002462073827149062775798081085143755913730578387883889962414162260473230128)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_5 : Nat.Prime 487676469136459112555538168131156099046422730497201411386760362554072112468160788094887048696247406832487943839604037393058003341076856896302488571298843680583012337952448746573041879896993408548594798267308359054070379754847653921437708253335616690008985675716561134289 :=
  sound u48_6 _ [(1673310212042,2042881140360273484341882401090736548795102904122399183235110951607408048923668675512617853354306437035045952706614997292318291243740486,236254880109187254979878128893483292562150479509731760113202218692825820741820911312355441967517020513868653267694520297163862222967025894732944812497052688930533234108861148254099951547792371754050758353085623904000382847793469230430484169669015480930441664625747006806,107323570324658748815592618330069957522707408795256516579496702338435000799780289552480791180030990230766553263883139393433402857872289147857367595916095967493010170127406714824597624058597855976258892238344259890855658676845644622219825383499647295148862561618697612424),
(316136750676,1542994750044356211367183538489742080962943962611000749847898114338494085467536705760032086370631404332831910953211086075891663651,158089212903638103625775131714129357624584024117584080422819720698591029339610798173102390006207250115740899586318357313061805662202894186047290021061434737802998955729882365562006464169076344300726815895521570843615977523793970391833248508394946399251807764,155632827734704506880891077754248761131594820063485986182303127598731905882759014339093010519453323443681254768990689025669637730905935879541163792930287884592043347639232365622974519215905793136308743534121080222190122031090710439140464528899794274948451168),
(151,3513500491376720680452721698530900335838355831558002024011569622565261178766852363263889516978182034060168355817397496019577,0,754294586230275200276131707679908911721200432756177247764744651094606707832790539006583835756458898843949501561400265776958887782375464289566932301585231947772796099087299579663344723139860583825348005758583777888874535814502957264253511931831049)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_4 : Nat.Prime 115513446086695056139330104668262298519285860249150123614418905253394913266225880651716503072597658657956825183685342766437671875454229156629597151936899668597434154826747821694580540309940496902305760845457458675767899808206324377991903173609990124476617875090652518437817232473146561 :=
  sound u48_5 _ [(8636,42376885014057933055019914804372428474039746281011612869384796083411229307989751615622197300065638481926300951039247472103892284280016619795274,93954526952079628093654358985788762168219968548533075689700778958799473116000462768955975168012243405037191484659358085697858477786614303240983970866517186749731188217050359124209165930377911579778980993367328078630375967842163837414924488296029827495028179036172379349866222249100502,85792654120610317641820678625752599868894512701450591342763999616569460328760372817811664914532205456794883776752428169336213932735814476087903385813780040879632030503048562963797692075388975909708382349696958219425606099167569202075510319486520471835879512093100621222051499642427946),
(27427618850,92567753493506606241302023788016813500019632290987540408254070358701815886442020673152748427433690560325609001320327534345124092170649063118,13138777401536612862966566178443280721749976975786843822450178439983749006450439546624926943073390457101586797511209805246005451066119289750904787454581347911060693129796121192528581454528752552190367240485487174555972114039633692697779366379202432819400203337904674144508613691384,13215800852532770116144664340442308683325186918148318533935305724476111939573681312949086717210391203436775309026666417406090050133211195380974433290307499989081322541633549976650151451907275864810419137032980209425460158994573795773042816970516402164178706825104149509372191582991)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_3 : Nat.Prime 1595881790083039882845722027549611198308119766565145990301185106473540093975206965437821934024626583071935416166464037256857977678931675624874032248677530696564353573334405279099559694180295607013122469143411871936286706072622209894440013987929184602896659400636043663358801308296531963640043 :=
  sound u48_4 _ [(245,131745611524892939617770934186039063718671600885307081862201960511755474687197081380700563492137975078376257985637983532044923304424962520856381816,1515644485770445965977613278558253479720108614518466026516146304266086952617389041434971408193897390304121599458733785457037599701733145261950813208302609358828118545253865889178952251990999754065468330510135200126083838854791440985139908156535004881950723249082556645501387197589195837554139,31618824419660537608065792764655466323899708719939794270348702718768978298581823317044467651253192333623423187169357643988878908810170865306244725095810952972981496441838807674565433601173442445666921106372899680368388501957682593083105065170038648694615641308473828059379650085766504648988),
(56390,10207044005858176345524344998514836454295228544754130050479950790390616686973704625590071773306357339970208610028550494801957498475344660339303066,1174825554761292668854616224386392522787894704262401866517374989740380898866854941158195837559813379107144708834336091642525213998283101896366105952394278800762731029566572464228637928660971914606647399998531024105161358964481520612381885369734807316925973904379270496811847519997155285140,2511966227185070540227971423503712710161690793180267467188778842584979639558285750162684841700833436163857270834459524462718863756432565766064145319427827528847864366967212881107794346403859631274393525817891858356450804613182284878205208511815535649978349359993384865716141242670808032210)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_2 : Nat.Prime 880240111993478782685380454013656247279557161487332141625675974452998878029392621496961601781867532673011721486829963252103941951529172375403032219521900273231923477887852620020098803955223095290369694769319620393339440062653282340308378500945689953020859623653242703656031711793523470170285734383281477 :=
  sound u48_3 _ [(4584,113131272928302457265785796320764133364344331452825423927200480514351138007751943035663188019268636040329896267272104719639148891358283580602085227185210,366047580333586125045722694528268449000723193153459260303480388721246599702699285927887684790372666482928589279890904309637009914098740706447820292292206820578693393508804625539271759716986289242933019900779879272281544618852897923791360642981490639240069040141777637281598649487227781377284900990030885,331474968533996577043196136077209902658440189811647647888990925975613916733404431638759633120665948635136865105936988559189464303059687484772158745991440336279804708282426862712842523892341893279663817607322694167441796527852243013989699285274867074205261514079808914155055369335225217222469248949596666),
(120324988,1747917953225699957313334996066451138728722210629373929206393860227205604810856795567727245648759896410780337965922999435593104043660462793599843726103,0,190253515951515700244615739687801546018811593400732648498573752599085105197921319256014486036427553470900898522628258754124883525180176560432023318487230389079257066192290797210828697290061440063077461765784952636633362664043388086929085938868176663042780859232289551099296310228591283997332726725862)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u48_1 : Nat.Prime 688313705631532226060958898370587181215490317965967013163884077587534287708899648651495840905717703301704725785531660610848397044783350224109336167054754105062784792286039680347967373491285729086828510493172772422165660947710220960768153120640812942754286294029154172578964878150798335272553159525928417952104201271206547759 :=
  sound u48_2 _ [(1107900625,1605349460996989844914159145971128273430002605189341788090613167122792058014052157176216754831104820027977949380606751602914571300457379817842973578234463294930733,254254635272318914717673536337839854087518120546216273405074187402280502680261097241370249045582603559710173619493325674453791052763030553579498917134796902790846496383415488151474446629364630311396722756499230448834412368840573575531850815477716069393199391384494971012698367487603135948466624837742533177299333515530743634,134591543819493429370770035519665491636255637810087455755316231128975549099747114453060086125962361470701986010923043863844223981920101843560123842153737609629296352740688445618794365951162854548619520619143339857938055631125582634389130560969637650608359278949997598236910300813373839247648633577226824363400712802123342509),
(705804551559,99436373137125339316173717891878558619556198163723295469465694665794044686967399529509296904589495564134797911579161436551735576312909244644888384302123980125,520333296571342431497160399597356614223697135834425023787782986863110135966126102581028034625882204830010631281460649880048575312749587498272509479503275839245746523480560349289263913099133492604434416717967651200724596276048568542098871273161911649564634453672061158910915207677574586834773028894685340158110219155,307877619433333233461696674685133835871894328479388520990380121278522399436317678470336460447342697004080040403743714292799196349313827544952172833629463910409656836504008391381683240987044407406292681054389630596923254549886181254104929913022040999470384749263160712141153650085306458450595437634426065058784318575)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime48 : Nat.Prime 680835312435243431034744034091454878714407760920831389898385811291116998630040492435838456541682590461117967361991676261082232166422994604503098271001185282459343317912502750307960213276059834675087686303432477837686898640795803962165595742588769770221253090049043129455078533634709845442560000000000000000000000000000000000000000000000000241 :=
  sound u48_1 _ [(13,3282365859827227726566046196183336830610214701544845465332180295640115017512302786898410839682420862175302189659713351624917774592267114302644451329212338736441949797733837,0,410716497013989545292453192471306284594137870185910976911326154403815179212496977130683026625283737487720689559045476647354216774114819005646110332971988957770924680682713057730286781451003276394617512405328513524540858306336686997072266905245489220996962461935926774346239325270482702753799623696665309200646898078224301109693591895089585624),
(76087322803418166,126514106239713940966335702258817110209911527238934158448384607650900218399548337044790755362209096565894469549164790738910655056654109794167235568438333331175553914676498,50307565008908420779704564638695470469050707240076941896644601211643773116261658852451553924540325253060667816708107764175915219498187897814888102181454628896740433571534936844359983177987253637431199302825124304033688617349971348097703536345663254153593977572842220533756514237343664079207506128182201859615708640322695190409015883962493348,49963454257921771854792052616333985448324906710902419927016595722666380312335374447134140054406760160113995316533833723505065931346677623056466570019239691290830424287613783779512285043161904574200158710736101049505366507447208555592117532587331049765661849497059090494534554705134650055033158829134535791040951004704382471158326504578862987)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact48 : a 48 = 241 := by
  apply identify (m := 223) (v := 680835312435243431034744034091454878714407760920831389898385811291116998630040492435838456541682590461117967361991676261082232166422994604503098271001185282459343317912502750307960213276059834675087686303432477837686898640795803962165595742588769770221253090049043129455078533634709845442560000000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime48 <;> decide +kernel
def l49 : Rows := [(29176060660176457327,3,[2,3,13,61,73,461,182212610449]),(182212610449,53,[2,2,2,2,3,11,19,83,218833]),(218833,5,[2,2,2,2,3,47,97])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_14 : Nat.Prime 599399172142696972425582899714701061703106727632094610403 :=
  sound (valid_sound l49 (by decide +kernel) 29176060660176457327 (by decide +kernel)) _ [(245650064976991,72315691178015576156447091192,0,403528303268438187974922900274961671335694775924646055528),
(233323987,4409480685915664976796,0,557186730655955627698696602399776210386873),
(358437313174779,308584206323243033,0,10243054572070122050677070293902858)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_13 : Nat.Prime 1029344210137382687051014017944958918329716971502589687469115984717069142219319133747521502712162771764235364192425095986217 :=
  sound u49_14 _ [(14217636,80050371691102194925209008788017132532039706854406535064049591,0,70015371673821487164793895796298805356630121017597630133135028261240613415218342209159499366465861250158888254845883754922),
(1677,2011305918007814076182866431903286996695493937302218519140,0,64845692767670160247904024747450331788918019856109108736400215916103649421053248958197404147350621270824484640276606),
(6900482198409122700,819239106322223893588324245601693006684699776340400172179,0,26423494874699638796594190944046691239398346586004796441334885657661314350759150071596079831192455693781771356261),
(327505099498,44732529258361406416594811007011857142858414878,2608656660613356476942657133577642571494784227205415648220446246619684218547104352600661733842,67435241298667836569326344412698502945222423637254501666386101302761724794807577994749170802),
(4628,551822262045700716382821058938184193358191,17729521327492999068722458860534314840524352868874430977702960065364388155936611607,7102539704147818774202863429199607753451871718912716810359808490195044615549848912),
(26768,5242707473967322950570918764330150928018,2988715754945136756898677144137177015833716357947407470421873360962286778705565,777391375020181925691253048189205163191503121262744752393702642459260255197071),
(11309252479,6726276264825962175520181869171808953,0,25172841072823963206466367545079851094016940168543219238954732130100891910),
(22748007,8200126286549551924772207017940,0,9897444213229479378598372142075587950835549529947160984586630781)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_12 : Nat.Prime 99839823942421798375875555562136107845119142541351529988471541385264883650648924706011307365736106978575170416547501348233735419183083103770199332152647162059863742171 :=
  sound u49_13 _ [(4465,1026652401033312144291549581967610808818551392386808589990849459691824243456686977572,76752581273760559144585488706586320500814853690770515192575763348058596504032461342764490496971247980299438301029450817711273260269208931673194034481695944057439842860,14259717952956296085100882577320771398988682596388582033989345394765668748492576708155292234870942215924865121608092645569149719240998334417361907206999019119457803952),
(318638,2982062826550494064288348551113095314709309623128458047646253665675204601774925235,13840547022053582221665435540584608748872243355871566570845036873899986919488999092557428271429319765673447398080370741225248646287398000220481250992359335642405031,2555733382216858692264582959959809699766616982928681050311027514265711290684388003337378178663611759003432810772691663888864141250258535260496935980177438106985157),
(220341,18404448159299791529104543910566621912094583298132309296511522879376843829058568,0,21609787027295883007031925594066389426392907607367317143128768868260719711521836903862628658474534662594727140849632840254892392218034800431208703024566689968),
(43131926405464550496,16606497660273785029771604996502826919774198153581162678561662456153582802499,258895892564285268653240266430965245087110955347421202818679790313018369142969551547164881214966577282985584670256555648516654604982308386142837831956766,148725195094522174679675795908865615357959494232321401825039604466190592365377774449433624496220369735041413807994784104571838154079165248561121182021149),
(7173481426,10255573572433507446175409797981456990464945758151227787531895144151,6579253515287320858854419339441964706357456087664797429160031460303549029522398321350091235669983150263670718004930224267324112488679,2538238619576822764692919948960685339389281703357015136500246754176163662168101567469826168010600636883402037734379367504516381502448)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_11 : Nat.Prime 29600701642838633035953901433098203171861641746437982900780548553054677032387746362231204923695357687205904049499197868664947357534442813253732609024168626855227864263497359561144964912009636677 :=
  sound u49_12 _ [(412098,4212674471459233428996006909867303675741005766153835211907160976583708319763309714103270512331531,3889468726187075206619732833651457118929011469622222258366085492615061878660599494627714416639331113028996501850908961493052536013944777248990519657292983104737714150040242367547702834472618257,27509723102038161352100736129488667791702121067982762152893420444225407207217667266898115088993569608377905863400616151096677964419442693667101351862065968727787622334073130107716501322366693661),
(6488802,32383802954478128459283111756121100939038156740723556179735779323658279841023410139791106863942,38211463506846106500889549915130630549975270275248764930124069587275993789942115158485254131076992645085672299205733235291893997204760440488761788389740162661601377294758286445803107329689,67520557162072204399539895510035195707887233444548028138675874277793403351716685580179458120675578615467032997248478014159316996998330084933271718416170087541611793577836577087809812749248),
(1129,538222061749861840750215937262851169528908781952606513945181850768918778534547337903975221,2288747685564022152927378216903222263317183914818133290795862931649170750429516401045379853393271699730137753102594264375679360721114131703073262272668952919911836397265602619716633,1063469768562427414089348146372163676169617484206467080735541998087494386554428312634248890665282782033963882470316469401062005915259746215416622247016455901626009893389054570284316),
(98206272654,230777919793571953321333922229886340995737283113931576266378289573669137705072382892965714,2013578655798402969969944137657810641956877960700787965808893542917883141555324758484063957453184485958988260917815411662933584945151516356551807130385149122595125563192299889693,2857450566917123476607826679251085009990707279704227440162272786668388170998225551461229285421243068784502679701675103572768478699188056989219130399594278418131538500789838803060)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_10 : Nat.Prime 147099241311445313382729418649964408540322576576267758090549854764524059553891693413180359885546294619707530267399374380609174216194776223384476682736328505594809191431096851077082038535873408158428337207833632659520806883 :=
  sound u49_11 _ [(13800727946457,812623349965984445937361053790183995484985494890498513813523129488467779704346664735736232474456649432655971049,36742163921322747730218150640612040146313332453007583692357592040394365160824302823052594983167766205820207398930410677755217591760458351312736455448883749003220832396344976565810749691145086943148244244083249120939443513,35109986432704011512091338280562041789435776164938671025044411217878622666067770069027404525717808826887132748855054441597289574058185207634809698511841045848373639891669795649743922922137340330050107571151963444530754419),
(1525788824356,379243695102859893367871448843260499610842051154583327201391193153330864605827840273988051861568626115206,1122568092078762504000775261333081804286560233986036351014536008225397625981835635833009966447525154952396867064296054685091383723507037520491606020111726523891802759389472981519802351618384504106440943230024,10417080551993316629564906210734356314345570152593169217605647005403436153653766386850454507434845085643613262767584801597927307408703915301852957314952188220581954809513400583382463080679445146487696809572323),
(236,229546702410320679973205266534830594453009854771903733706913556688643771492858335654970465705644979,6049160450346986770376155436771718346035957294588580970546018147209525754713390649160510696020211732995537346802002138265916133431599971894238998122098403539438885543575798376293272854263252122455,708637243777480582149813382930232994551366024974787839003288142385257011068741144990504426887019400273088349832504584779641604710993606369521472706288267992447687816565270321064004220494083850935)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_9 : Nat.Prime 56614792548533077952585317270191837545319598461856342679006054018574994485000365310113775412070366129795217253319001764548093318124709584105659226906453817288378194482962394129859088989393325272139561629687317332011151953641176672167 :=
  sound u49_10 _ [(75096,138657085733627753432896548084133966697678076579325397258237415965428101549483840036541814566766300220545503411478883,53318299264004194020924315977810101345957079553419992348715842535201599551928790633613093630481121308714865147111345756371251756949633645716094096523769170868286651021280446004029236522329405886518193069052382887626563176248735726307,9631759033803578157860954804483346975174514022419198289546461008645956930326858725690158175278285247401681823021387902487730238895353365886579102439136723326728281321816864755174194529302278553322412606394457245608047311529414871577),
(4,935641375799695727201527573860207233031823823811969357772044542551783033661350589211948602513647478653284654302279,452809003546065968874895624792711792941553407852732427089846153774152845460408886766462368371703184630628267532911266889260196612569427811166897121665782430160454337159495968517677594780067577801096804716162844818536916671608864,684236029422581755351978883734075032940182002769224591158870846503868535580219827986089569652527057942633542602602990692388482423207758560397732452671950494134934325348336254004544157374048324636215820697848248180416658447325955),
(1281276,1504469202213890962004440963733278795142495713832244578096260852388204870310183807861081177587776548869389574653511,20455210052715530248632669659805052860492405262485048552877584978037649674013381774357641059566451419392752578223906465453442897221634396940225965125208518116576259715591892198917917798108064923463987371612553475064383644949944,20968755454407136670613604031028083182991321049647165211808861816743019200389605288284896051871960345346731926341824302508863401132403186977571496966230716930125116895420839979662014178292613047457891374755149539190081984997664)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_8 : Nat.Prime 14288783255515391501144677851881504801264987637967973482423462171547886827689399648792989252870967695315290987878494697513274765106014321392773875256519676758271165585665115376909793692616396847141273041423241205554033346349442387978633265927918834693831 :=
  sound u49_9 _ [(26629505612525,7882795185387657400182279184397622496902961555869307115434827319947413647683982598939823868500130460677903556879583262614082789,49889480807827301343936663695474407491286276587930480957012616165980858799789527345326318406601739708033468506804531109174247002007130895569198490928203130946008436612585830681872205842353429439442454918145920420994941679387793526286869304948441977931,9938953982499186808339984653109581084142919910491287206161886142042691445163446926474668508293021050131663204944943382223628281957466820275223910262674416493949353360959094773690336629068516844010455570246881886451013790102679532111765513936107788022041),
(2,2252819188858455121776271372507622631304775315877596856401185033890757958013498143847219885133442418639445082601105560686,84988900399399883813247840174124379863169183892943566716012779217370215355314775939611839125280390070236736852576133683678829607180539554413342426300625571710614863318839802367487267094559393995035663754236112451192139812665674722142583140,229182863512744188013281888076858055412700755698208071068147114577479170703813852880725435586958306103349608057445062104930674899972467255560472878444864170743336995797672258818064822196446998350343252295160098773357293786283375487703953750),
(4738842,296333439537127272242785138488831608790359065309525279956603538604570637972340496750724649428388795603017722286407397338,197794253482415681934180285771328180037839631178576130093454806554095837203493085887875051420337559876075801455288336580170743881826755404177191108497191630159040630061468377889096185788355405207167375487766532212067323129891203074784551314,219395176195551411424588045088283818384315325112825476020814891028203165951575797517240561672214094276892870579296413521894293425262908715332549438026679317447555151635588809091699606888245163192014654927526235847054305254829332481476507233)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_7 : Nat.Prime 10747345244810209255322558046074577813105554756589992375529319075299476811653089122011752223191861734331783659878347102757188579606399284242117952945859726791152494883166016573721425011102188928233817381494651190325685755981179831661892221749016147391009928556360641161 :=
  sound u49_8 _ [(21417,104613267844836246680596580818247139992536192756108217738443492994952504113493522126833901806623422858199104754554514423449621400768924,3602201013409557490657846313103881548749969795319092906866648165979762721214689581102801081104979496387466863118312409574158226823909141679859241238492554497953093979860333104082636717871068352128000763578430779526259079567188961035864036394996413726452187946626470503,511399643671801535041766324741665204007390533007017591917540060478603106510618479879494010997943655203112873863108881976158184549903979555233683425366404295805085092749487182270486811557768064613448821027911857693390669227590011277143367936013863468954045990987247295),
(47,2705178714537838585467284159247887300324753165051327549763221914908069582305376972122374427188186951812885869237009234052425218095113,281367872092510555136806202140337210184598288798192806209562810920926745115569562326056384339490245409575046070222108393680700982345930915401325382415574962966019674699443979637545341398131750088325340014501095253120471449455401165202737581348195570619148144270603,256144237805522452338690633872853928374128347250447004524149028111356026301401635312633659651869714772736932991140234568698559807691041729533397537366695124811502632866174989995488409993328996807752912533950005315198836802681817825482344288411301096555647260035532),
(747221668,401882504859167029931312196431392729341722992733999571435434612544257646323809525420819932165235870922591747092051115311974262219482,2470206347434375971850193363716863157280509916520485452854172892265517575577101717566075048661170836320415708500981785398834627549829535442475521405437657584397788772991665545986108087483329202497279626564274039305013602777941943102518542240998907001420088890027,7268509505426345310700071835672125251079314950861419487943938615596998495767059270167396467456202101504516763836397482919429502873357126457552039335229241929375448901792729553557862952350056488784951444562836730008071543078793042824117231589378046962244608091264)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_6 : Nat.Prime 30968518312301597210048972299996080266774908453333089390057235032751743630685622917433352078136242354923971943074096689983249920890157969284336605474753964148361991436976994933245217819288418851338293684658039743756361221170421434977053368056226135174752425555801774431781097 :=
  sound u49_7 _ [(424,357523647465095305018332340332319665620300016807592267643019827220633294950326829527199112272448000206376555133787691433260614601644900418,431940049155155134807373909283484464776525053776134578331662316832958178274428030936052505264326648392496369502649511149385731276690902608951664519663023236774423125873754103720702490634605815258766384533763394642691726799464063310338532221152785619263483820825107776248408,28633825398439210017765693178222336644657925466231519267811292331647000594020565233073709659927769193976702889948606674744711498836171074043898500298855432635228808039313242418228586138390288561075782106066000346215371502007567095690215307348821448987808876803075862249373382),
(6796,28135730810645753421941428031391484682555899190378779637850787369595731268325776988910226753250471623492119205393910952998823712550289362,14859251384029448335745609978350418610034128863362974081998359069309664564976503530826188261105570038315101829039816442419778771661340785152400398572255795222102444823656739387149210600775582007198614102722537165128989185407139272918867507976270864069446517085328005760105,1534210025751157189749969397437900620978822405823658432964103469402649372989551202441645454066072382372189087851467510171949033197777546313746118363807681544089338346319752831995621827472257409884593722088204050335725080048513464605384447751148787567200810966281516767473)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_5 : Nat.Prime 5721349028331617627386580938436063040011054440603759945480502975705835026998595278131509698784384994313120744495703112745861628712673129329975278453511681393895970302287244015021276989074496729070744922893023274364260318105027038671914525144232773063830141771592537013724027604226041 :=
  sound u49_6 _ [(46186816,9493083132741572567572594125453960206774240169153899745145215070302264907219237437711149398713959327589033797089258391766521238206748984732786,0,4243647989743876020335942754235895172781751779302713600586666971889506149415239320525401496046553673330432900643030875490270491513164192161265793816342845874335288694726375095746845942114434868852386412227894799806882779568265388968368549106291787186118317106047368375892111665659749),
(4,1000575315889404688210236617927869771752225863077795275191630450616521367324891939674766183227109959995940595709110762687044232742001356371,61568035004590765981796810614547383003422113260955256465648963168210631088402640495230215909602409403691540232248300510047769217285512737722039192915325384297291619856253384040253195899859814658519465662045021095463298893722408519929253832086118428131239127335191187907512444,47282575908229986098991467137463554273480021425378357907005491070021021942512945723967180113407885975030202578130740059247370365055580406704775511444699968606126348124771910717747193635201283796351414090577287254118526112383888640578972447265121504095671309240378682544948188)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_4 : Nat.Prime 31045838005600668978014175183895633060008724705525289379762589189692181790321300333846831326220094999197279060356172047525519202557089620697582038746844219557025189274899719340724726530563953727175975976135528296372972421608704523390491816648847255198018877644829856999999811604452361506850115777 :=
  sound u49_5 _ [(3337929,17603096084926003412333197315677690124749945811626507565967480280202913081690280257453143755368785440956128472644919753268668009040556477925926889633,0,31019266011538111683714643672251875912159769117209378039741128758490215672904068678361719167678631338805151636044912507008363161701809845139349955587918281771507594649005137644788432936639693262272497785637836452271326160663515302521767739466479615092107243895995216054500123391915844271362910835),
(1625653,10721307386039638988558861349314503201922787874599660412362587912289218943937119115626780746375316363388980504205433998835881601842887835007280888,1285721907380585010087588503081275187528382776525016250089718966092600029506951025844807196991251164324542895361662392384051965431492626068202811464328350811871477791686545747683857820825614378019883795050231963716601708813614937315106321792517324488759896655410344016187927598443891815846,4757971974096167194717679088433552583684517626443349558471272192589671007173057867357028711243028171708166843699556364611368360818047381866870855749163464093728949754436371097324336273795962997976410008971570513535784114197383240445326382955005351705420354083559405651147360187750542095242)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_3 : Nat.Prime 36399617266188474722445765163884387747027627339774641695798876112837689208676094515016305472932965014537811786531919130910875406975359106944922524807925126212982600806402203999057859805416458235061839842665668047618094154404713323419697250184812292147358397747884398180224523962400008247729710111936910381 :=
  sound u49_4 _ [(43423984,761050778935633992627735266562146324771679306243180896506871696643725065485720882028226726507847993322328141021640353766715146944645129325075539186298298,16148042391303349147047464886086763710419671629615941148881923324491566162389792230153898458640306085312297567803078996145283263581655960959946353338982687211668572963708439255489106926219588478823193531291265919914628593734287609488905449579285813493399583453754036092665784741476570335297842125406514009,939549768444730601736581479344778452716203234419328683713670818103449300321878044173459683227029323235411915818202482216456772057388653705665001740135096054870159731276851824264124352332168614728540089113049009471386419830668151025657536042470687179094676713718054331496505666003283289982897649572440278),
(27,59622682566348011305916530067378904983509243209157883303803334936191135515075070177858305582108012300745843948146110021139303511495889623462281178113,397559391461345708147664674225306365436955183635676768535634118299750196641601651121936723055042509519048733131414288923371876974799869479679326207255031298733346682127388470057967095490005768050679508694119085999987902540442175475478040575843899128862005061339395723444909150449518481301703721817,270372182988648246960865093800898202200089387054124857572495762076970870879016130124079099711192071627127163982288886834572398316167436810337893609146773235654795281673047963379274337943686011925353475803979294144318175790510470605807757860770175955286903194116080059636636070540508870000027326710)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_2 : Nat.Prime 18918503988373771959494801761333430679500153028759638811594003956632676006541179747465973213770925370766956461068046791214793175840551827752738928985908511820904175563024118100872093348977668605804668672889764878785834246162803817165040329389672226109484568138215000382749588800178889245841599531184816308725930103709 :=
  sound u49_3 _ [(6980,550174258384796833700569117017346749360922398304469992477308782905608916167906940445869492146527119349881829172420829638508010282023741115505518988803147120943,15618914844246074967546897410863469340703416414010787249791662257868588887254890740167687628399739437482529350518746927766307442843062304389409473363541140873709555917646132200388567549247840502898078976005082559231900146626261749220055812002441027364007443148118458519462203286193712002415856909847222945438231563252,9736143212658882419057924342784396790255263615336598917713198040736500403070826364089270961836754613175606726763457537435582666954174300863781694269582121697845573451080740503718841553323999472539376375515222204071238708674442110916376174842926612767363115722370165989451126055525349129720538817743543423490590835798),
(74461975,4992138648314889038984066426245543197643308780473253002712140965892676919850459653358220083379566065198929053027260099107260606156177475475422989193408592669,0,1632071536968150874570661398637160430990562603565070575158349323940345654256927455719163893292760476500155273573590164225816609753195361963163243592909818846606745065378486229293879897465122406793280196127160571247465645578120622463256915886701883464063990465925668080829471548999433030198437531924467101086944391)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u49_1 : Nat.Prime 2065081607398146184816884587911484697034771670837118432493294794717510657793792545694711336059459547707743431737701368527822175630655442516737601168481705148294222045931147975970190360027707192554888142296201915500601289841903109225841439324595057622135655171926355287696699446545234838681797167593693314524829940680054041368208551661 :=
  sound u49_2 _ [(81399483641698,14762233832612691829835032823938731945709308185625256767263681808327452660515839151237849823006829990006816086395453521455241788232347301498769513261779283615937094870,1080334096125830212167512155155875792967595582755112310613194370577275511378054355633830653768332163243636632494927440069222416789799123468753400854370169503797195356522627723579174920683662266305123896013520757147246185191479117355091418858699891624219474946916527729563931162470122027210936354244051186390094849933565503344806952801,942775275294099854149187698224429342794272855603236767638219966818639678058424121398017988953484567377180808761735165629881780428732545319317198518394939114739213299482224104717637005258091707799462009652727424649045210297586869539471390418255621649247999322181697528353510283722392890289683469376173248702981258415169947845176631505),
(1341,20144520427697048765388626834254847326906582917371157946039314007895476506931372188986358357485793561092403015899779376032751523413385737008989077190194409901136,1008377735016597701036700091207512576769461468799349399089786348753160725162664710754153932740728859132731768102221886044877644962480914665234261718409282874290033029420227068041969940955769285194233895385171636084899133137803763981365641100087043407518862132984182368601181206496730222521814566436685661222854766381703,20355872415930428273081728337936020201822802090472936005982347182230369884214259289473354134037023881298105856579168917918595998798113856800882373943164221150556365312008884854319706741060209467863946547358603396954898216795819539778826961345913777903783893288416325384878803355987878817468359996893230482368954373304831)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime49 : Nat.Prime 7754986542762396776858148445915307650508590159992637863498573744930339061195613225041174355392381378388318095440029989284231057268424477743132090546011900841324904128350571327107790013299631940883118782070617295562388850278120525450651001746383123190728161196894620861745126529512799023528935424000000000000000000000000000000000000000000000000001187 :=
  sound u49_1 _ [(1930,9123091599794511611013555273434415338402861131958172600029184322869501821359480902662878003171024108454057219710560464058953688179860472172785070512156969268822515750733706794,6024924411660459063331226355318313925251580009443403498086238093562225461162453652337522169767554829025294492731535062064202920382548760944806599057725406613463990039705698225799350377967385495956325930853087719651963256291613278235252424909545030206533764588535132533268672995880724351649345394720775315725080404219000757922008825250913270010274989,3529398368786108888620934263628084092786142122286373905095427036307869674457251233201360621582370831190908961532093423264693369046190241198643283240299516838597219085069089766500087678953026728994478539745293463357495622657524490024805582019142923751810448103978247950080105866318591289635893744282789218916732794938956902584309265531935243373658448),
(1945747677946,65818983509542868939343301676221841522783952937806125258610921698339406658532225940374206516224522063769993847800454806498066704688593355049605519959627725726196001451717807,520097907023791603597368021834414205517495122511118318515165996764912990825534421609906871920248970853982459538451202048317164856875136154761954918687973968251358799183848110170321532230909221992171703732047153278368658978742173275904939165825096963606371293253354501829308280733573034558855960855842280049146017829858911041088286613137886457166,1386558788269934655947954913876247528025596147759928566410353752337939112418829463434248185084255821894358766513297678147881806065403808513291824546947479690819130268415354720904443305651877297327021288303163773690747709968935197580919304046259588661280157144127315972994077797766324954094079896858719153040394664649943185532025122311086119685787)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact49 : a 49 = 1187 := by
  apply identify (m := 227) (v := 7754986542762396776858148445915307650508590159992637863498573744930339061195613225041174355392381378388318095440029989284231057268424477743132090546011900841324904128350571327107790013299631940883118782070617295562388850278120525450651001746383123190728161196894620861745126529512799023528935424000000000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime49 <;> decide +kernel
def l50 : Rows := [(1238278131102198665475397,5,[2,2,3,3,3,43,131,577,3527596338531907]),(3527596338531907,2,[2,3,4373,8377,16049431]),(16049431,3,[2,3,3,5,178327]),(178327,5,[2,3,3,9907]),(9907,2,[2,3,13,127]),(8377,5,[2,2,2,3,349]),(4373,2,[2,2,1093]),(1093,5,[2,2,3,7,13]),(577,5,[2,2,2,2,2,2,3,3])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_13 : Nat.Prime 135421948171090829252254630422319549817227091205532750458549693241781988422842880498947 :=
  sound (valid_sound l50 (by decide +kernel) 1238278131102198665475397 (by decide +kernel)) _ [(317848492,22489035038432323112918936731942744692323166,0,73750384332830216874522906725462063076644227707665543050646904540700522298214257042508),
(189,880601396312025131271559541493835467581,0,246590275186594122327058890566505462504007607830586914617471623383157045306992),
(527461282412623,96688020310305802991273687266047701233,0,1013885954975810816532214266278903346764310421365084378116241263577398662714),
(94175787919941,8132313469656658928380547997224,0,3301399228706512153132270257541020701847602001058454590642152),
(76,224153804285037471079803,18772950870628823565507748877692013748592052240,20442946588864330872373046113689142763559089469),
(202613672,39507387373637615072438,555085533474205748009115854258764306298995187,190718420921008195574725148126573469116969779),
(2379998625770,704291662566250518,2456077341577842756344360272046855395,2248896856903202371494724679250142385)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_12 : Nat.Prime 6271640018975347419229769066493102359095156505225293491111467823782454756801429739875530775931236835927142043147276620802254135947 :=
  sound u50_13 _ [(536527,115760839133683307753798096358426831705620181840562275712607388756,0,2835401375598081771335573787662186534218321621764689457769086195149401156682232146065039706828235919636135493250711936300424645381),
(55,432115113325279650587770919538150105031651386032370374164649124,10891085041664708405892421944344897466770061881919094017169189144517446915897064397581403260570749981136491503849396448722214,899633493541602299989278723873771425323173572633912653895550157930231566590035457707070906851776442874520961491722462053603),
(3709069,56681403179849816890442886111728901708372564665708307370605600,0,80251174746372602637331528227805894469880792779881478355061748405513159198796430404351390133098658240144208747213628663400),
(32611,21316637300735663496532898307524939038505364842859651628284,0,15011017939812264747708606240219334091909956708691531443202752645253058088489235594228127449165160685190242850780005),
(419870750292,152972024907615325670983223978639486349150967380440765075,0,1340031205295874042321130456541810353485757720945300193475620525577590811730625660781705771102715072408576683703),
(122628835113,194295794366526389870286288736961800657534926700280,3604574745487884338994522097169868102870628235393804342495203880693276214811492070852889654544089226,3116484091967095823882076775077848730306229234693725506875997634458929350199327601430750301458654657),
(252,567845146559390019771751346668658661947360243,0,7545592274970530613143532366634399192081308471931306649144113175012015265015753278715156)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_11 : Nat.Prime 164415708583534965757833497230093168392661029803640091675851740976015212000598944964381781697520548970588340235563457049450920270467350151471947912637637 :=
  sound u50_12 _ [(306248,50777025216630219815187865504792974210260531934989049748983996640099499900039,27740719219265893249698836152589929076516830946475228314456651466810683672134118542797216748125821962602229787946051911332535826524494638543212109651832,71988391530816243787663074305051882257460276159435525112762706971424629657197917551707285654521461638886192389592751188447900066205852255216498465539217),
(12370298,78426733397686162593878693219231229308649790483668492983239157762797940419,357048579680220918596506475674484133547013599957847868982202507753510103701145680858904471571669204503575849360530046954782780666634956320158041118,534516321113719382279990619030836994660108742104389561457362938206984897171885511051942060328140295084896616681601930021583670735538510147528796050),
(5787,23761442204327556879681046704766967475040952450065395674035146612183776,0,43338613999770205394021683379050392024756424098597141735192388388539467994098383569693349579321885733476436760747779768788079468134058993643),
(2003,151509435502369687824173546003236021672768249036374405560114628471976,3462082716772967490382458763780893337763972123554909333747744046978028254027650857671614017318647204041421835459638185296539612383453931,6899139949898301842787241394309177984099046941615974389403568052984568628337836611477019720901313657392352193710776475379642073676696813),
(597,5413590117405895448177176998789794055728613406144860618221309513573,0,2636988099001584771186103392104293077881269528945666746967423187435314404209827805440321338938195205815278156631337409197115600038822)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_10 : Nat.Prime 31386675270266466235976117864696468083981181650357493255431143710356101759557527564351513972558734907508857651065813377816622145599753666758916077716551221338879293998829281866913102855776698734093953 :=
  sound u50_11 _ [(1007825429220,6297903971385638091415451388769582043391500104010019815813419107008011534000567455595696707610506746,8327545940242779557071573744969712338759777484400033082802503674603909681983340014651122155424205968586920063587169115405999030852044665501640964915499364820101356882036424571447945824755053771416149,28456267482011160101883155102793333179469016488489292591411270446365460796146893692784683409471637512073796999806890146799303953059023524432820578529788979175283445238698665834146704030671337994231892),
(1482999391462500,4270260334700319202474225278158061480869592371588260578378697116195605216235113449797767599178,26359721566137763572848516315684952722524153917479014412161913040323384108121078389105150838511509439804704874211439468390772859068877815772448449662559443636382301935706030869369376771663,6626303827176591625647294073601522210152620786575888563367070132482100526329907527873913740676150607672592434715038619622597329069700796869617702061438940014590830223324000891663950035603),
(277953295752,468517083403993360144074197031690597586836287761675397330411568789397751766578733805215,14778775217779210513595933472989704690104273124108463839464237234149433145172508775286348715713867481864397583207566254574981043874839623983237097648246225621914724113986353,20597245894464806050296369623092900750223967978395593989938037641067408137466533132301349215790680351835352891240874470322825364140509030506103263536463491546859701208410049),
(459519444,949762170560287680617054417849812320950165062337107964178935533395362916998057879,50034394553761009397639349209846477917631143160064465084536687968469054451531302558130821987102571081012543651305940596106233298678215371826834982515888773625858,29897425625915473130418693271171955630031808788908187831577070156218437899360228564563063065350112265558535751103765099079919961441682174905890458183070722005222)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_9 : Nat.Prime 26526135815043211208205851674066566741930531147867259404685865824802343835589355241220769525552176611146312421744977058169280926002295410550161211905539008507949597806620430046923697576744836771720120182274576670632818843 :=
  sound u50_10 _ [(280962,290777531675497289119057081897030522695249897472062016509107497946554131589999394105071857030658800896700708554,9099334484094758198320950439647908745909855766509025597737512057518120437027706125693945100343697346065068689408954057106488892224296680017655839531863699361425857558685452058985391364995772166248035519334107919724217600,11652060714223345664427010619971509439728292091441573490665847404600040293812181341342188979168995149761613428300555719271182927170430640378834328806294144243176833383082647497458016911750462484445048723157923623323062686),
(231118,1064617948702074192457218436516263396493254282080661673601900707356585384922443891580847217036375125851808194,39760762342555824779960565692286865195700537103993351939124222756611505192004125629833962951534123277974605698549024401655715116858712489551897815171664994797258637853233945335761804773839956100511740761451986128421,32646896241778711753943367994140152996151221856158330459860860389279923893162351373719016168873995402448144640055158633418342468804223416547561340083517595125792098083228004912589225929863905026351093510412947000659),
(13015094278,2337312282770831209067910673418617304807073150362563808571587724406399677819067007366436207472318746181226,123696609623375984264486557941454366318838637893687857004971840312459408760695505659421033786953394875215551876960754942000293685885623645647857486286767026814150393329390249859167449684839061270281640536378812,125465538844651439389494563141671596565932425915831825758092449601741362066637160937239455168871177742199140901870509023604634299896365113811009371226472849251319126828669670163194568968705277470247772859001292)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_8 : Nat.Prime 1602550895705868920417779877471976021938496059300269060090773548763643488354230682633668903008581828536150111602754899591774683519345390821011237203064287624930477736238164652161572733321232139763663430151445093272693685771046201777035481252993 :=
  sound u50_9 _ [(2291368628224,51720479805464192038625434105520118884386671097652642265787560199116482640229829490783503133079021951282927966094686721791,1021641681672339353842614339874082677688338218483362676773542073476250521290033886630743971142351963706719644444661561023723564086688539164248482984524252322313277325803405428658023555236769608114083203119555937847614625784401041959575991944869,1264171246256198345163996128975525849677203579266788196924561470765406622390346696593742715587225680894140661067929635842397489971039623199643149224183602301568814019988652472007564019072012511602215882153241675776398558099146534597876134972361),
(39545,99404667633915648928393307955018885744633240949370182767345996995567258394026571369445699387307404266113065186193897,614921458914375090920211033663372236464154785966316276135436495918656534157767008871506068866222633228692856017212944327895497180918319485815408977305693573982215925525002228071357173229674980559273876310882045548415292802892280321,489828202159496350594466886327494344099996567155494809735167156406098548175591777343800999138605423681749837754498634460843377892701383873554784021961470804592366328435637208428329302342668106077044804562320954231939504952639402339),
(666732,350085313390360366689221538343734013071983730852995355937122937156116767941854630439654889013303920772896182366647,11624556574874610118590058251589332159238423194971155597292993095834525565293340963909605574789253636833156163530129697237408501939322475772661719919122880196543051747481254480845643203667418657051700731717338452214948541076203,3420534982192357484554556403549290283947111051836087025233307633120718773797771083158139679039057194555855498282497140060935879925558110184938777898213724766510660808998016461808535624891420949063797557824592090263689405071134)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_7 : Nat.Prime 6546977295394732329356475977980443561286380029622205953969191490507679016039235433720752668733852251755589518061035722160016704149511487884048473706750664852270608006094983086620628020071656499229677874486998531520160372519528137610453118760721373324699 :=
  sound u50_8 _ [(5,9325336789682718101235763430164597827044710000525837272330201559692120513206936745701343482978839967520911576465246421197670493,5634692459692085686060612212293726263530035297766964823899253206692098939929260660159975363096175472003821643545418233530605708721597548107755705593777593846124376503712878326340857290661109268844888175119119253506620717472180154084209564441686536093317,1651419056128255130896622164973653844202769945171659203044817872469193652871506560710256591687386511656657821392008768301071439887736916923250548503702142455288432393238962146398412058229265541328173954098996360248771115083537762248549134387333356459768),
(726284,149197618973083431820057721547271211909188840299924964073165460629017266949227212368987544263438271245773209364344645231135186,696752382224654791046220646015540682055482582242963779425881323698672465844974813624156100914788716083986496364108076398167470770825689803626677475104134594898659100037052585426662395208020113087006820514417114963321639979834234263753222442921505780423,401686757712132215788608390243851868243931841563356415899349286019607649434425327382235660408583672791041870212670718135270217058994493453504893063470632850867164380305114890171323947910249885139632437374867549589439383107776241404773952311854135990908),
(1125,4948235201073555555534416312294517627168910195811684371514856511624848485514823224363817203284244682964025543126644549023288,285497888393579272948994915134825448362927719912727253933461769436826017062781698972440882908098382030276431021660211278111963846251362500684762298666653698454101839760350430737142431828691014379342556178515954735002934908769523548412838628666507,35186112160025504568075779156226402442453360786787970582574419313160867283002455669468922785431954051949071088729572129594710648302651232746992702179421865682103641022281728556253396548200241982363314174851685015129999960212108354285753319842719)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_6 : Nat.Prime 963663670864692244688247115954917119718177376412089727423252165776806199976130953560276502716519637217928770685974612290521548373545742064195270328273588291032011341089519640847117312347443785801979648982633459036424847869012568522525325600072943867101806129106810447567600941 :=
  sound u50_7 _ [(10798084,3838647728839254724769471108937322133189907748990695149778222595870453820347379279570661018814080467809668815425751808271592846663699609087,412438905298174906753854691033001610276692996850434982292164058509641611164069382815115624899959685354222770209111615448657724001100640061531401023182844040409579574215196920909350764291651917980928820806692149126147923738591277845833620975383413897835085831870325422363249122,455182040877184690008094503126996280075641618812014401853202198317529458357891781378292049086734129912370919160603155977981151318905718642533776070975178344361720972546235727280672495444585353611110617552825494948019129728042861847801228652483561714111581557703814293592256646),
(3407830292662929,281895190325377191067584632780817897026054694956274425515985526132664945311442700047231738261129143105666173122120710066786443229902705,60402865396158616504894598895201351416369393560121906778271179469187148874761619655499858203801851501096883649219161823847380493868879968115938221197048733210066121194649782938101236531899289798887726721288282645014481629800928587921423353816270609605457490946527149350,31103947950715169902321892336095864516814553298780453090552109354045164622170372451458000046886162782386721145624903207842585649962608194269815782034656139311687202272061069298662192470226008689530773309063476625599785742840972726508660316875056552441196892839293402485),
(4,18650673579365436202471526860329195654089420001051674544660403119384241026413873491402686965957679935041823152930492842395340979,18422366633571971664213469425964732594401381949408826789098479155684270196312638011101379669010857569699719334658587159286427030535912538671474396064024359338787936018903509183706047188240771842590967937997705623126174105762249895101131772721584498457397,19839879256554711818439997335636378608338367594248578882281995522837240005721887617255679160554574287753284331329137445216889638354927783406588867992204381561631677317794731302607520100458875126800161860621243199321856508043634070347579539089503632989656)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_5 : Nat.Prime 4674853325590822495871843544097119395427218071289253845471713345226028553913431494175849220037124493432421222532892783174271307344647420407132723312405662344736549194861809074264490453383130213183982088803871566360911621454103944647827701361463525916657703719928886404432447313537984778089 :=
  sound u50_6 _ [(937296,6769720496253210500201930451317031150352642788592827923323649698876152635063951129750069309618997338234233596761587145161622288798942620628678642,4632054241381688456569817379428439642147539248212435166696728986561429703050030208615996156695807326286645054220722178665041310899348511803265209380637486091243340403977779702862510136789219966540457940816475880417994769396985711515387364537782692589509308904112822424135381184593562199488,2991229370637817885255635441012223223154825411403134974222513693624051910357727606281010785295824094026922567977319992581316168539068992333502913604645870994259607126364293654329608843438263765301718439845693506080179237819567910265556799943704356172732275677139326972804835704967289193518),
(5175660,8567991651985430602500200144792708176638506814487258533357726049993572766519976593414806563298595523764761049374176415746649884405528724416446,73593118513049983035052346768043669476201145886254579513501247124937287059864259282061606818328828718133463209840135439732852073540395759384199347870603529313343836017382453015150746913661745975776060139540918063110726087588714195640382817546941494594749004456286702186482094826415,1237285610942329324248788561619077733097901835885418794927326534394915293842974401078906520619006610113863384545176597698076539533781727686931780043434426359629396932028750104438221817545249962033656947278434939078094546722682566887779409237991581325779555149524358260942601426572559)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_4 : Nat.Prime 13067682649779971556412866728826308383493597348385892761288670807707496686688142393251054159404504533858587517568352415200866902065432089270508895277067573762580643922604987750564188432276681127464769689733634207140280267662870225019626747510407144237435557776536956801339010773393778191669373598227 :=
  sound u50_5 _ [(4,378615444412554237633238736528835783534826944173711455482426220316064347623527161516231242990753741964237500158062670232126254951870070629522733202515,12218313058130080064195150624829052057740890968423137856390758271931853996859572679786964776563585060412823425654013094411206171979177453583260324293501355197926581807131719311949364001865125592019305251594918081191007510871585915040712047187523790304985093564815954498352773346852292547998241418893,1179891948895608906362678599760991716563771820974117542969365739318008916989798108386615900155605356817599218728389726518333029863874503998188369597033485666432721185813621487042933610938013131080860848805829902516729341759888529223089988325404195187748220914864200918274793870096265812059319802403),
(698828484,228625923617204414237406309682908604881636183667894676333497778547753690179810232455548491631619423934511927052746017411065593051605161595441345525590,0,737473342077290397643410065263641028349322415083466899535748397174040660405204490714113324433861471783560197613833408348490281918262595744421113065956192272975436237529759354993060834474891511663727062359067048482948229362693740653027392720304989592800995468464146322521428570536602606953403414774)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_3 : Nat.Prime 227197589367777137533490507299194313739053991937987003061716880578051535281807323805378280123432215473872369501482775400318759823160642930239680343948629657095818618285780680951230746875985546014207727639993468823008308889120616103452099489570562848059191368896441196999723755590276736287767851702982627865101340149 :=
  sound u50_4 _ [(119285392,46851848987954449588600367690523993747472822535438189545268442659731226307032930172641284858589688570940894759983379550649753833799522120230283930165333178231,206071995719962494065462787134897794771219685988524208744082085571275857793083488955412212858121107047648531312753338497377912149702839273295986725354272624420921317962037551048499337703779891276744386161737032713394746667827479597383701060090630522507841529503022850916644396644151857067156081252043524916759987418,130014713805933231857800777274105180257674716730164631574458909267579897545312417716936553739789665871526095761233460360654822494555620675515125007458575417201377222992536029078137796754553329613592498852001617763106307850813684886845728269797118937377419662633469484955007918198142475480856027673865804821183050430),
(145753126,5285819955134607149916212413087575005815231568224265530621642484189576411403211196138323892275279979080405997197008244113730511035900249694623354406832930,1080626546201014845496356675400929915597676694074707738413751558702085549262418758068598137915203490516677922485599620625910636055007053791791579509721156413855143906270698377861654223233806395165997135510217290819930472038772219803517144026261447199026062418843367453989770820105673291233360828285799858101,704440109592254131909397282891379525454374679953983919429647873273328945233092240568992179060219735624015218510169230698798601297552280591560071638768439498751303688012141365541676911284175726389845489361245278131855401829530273644196716798328165311910635947905635740675951926678168133157060655841079114742)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_2 : Nat.Prime 3106446085707359442542466479598843258418666979832788540631872069983281082134965477159967470541199256034073399360588502249183490807021138885024677580169414305379873443223060479075237477640135898833853499389833915482113882513967226900706519747695403871658425541388028980337019181740617652985136200653568847609684263476603696601 :=
  sound u50_3 _ [(1525,6281258607830212720990364593624959846800573799510372855616583780893102916167987180936445822085988528292755943071141902532301799976052894804451869560944750529112652,2403683965204245398536648447465259702395293569759036135044036283077484798470685820741573723723252057484260270732250434675798849296150495848456508204092144003548381220291425396046525236064474466079276239352523594645417537416707922025575085285897478188364889550660702009282120071189072357808433855866398437401317442324539593304,1289525704901530508813239429129582540585291493197176312737663914473814187007200016759647527071660936652260752389713308335766264936990515728154507867724989636587800905908412474534818058020785340668012554627838916457137636821721798783076937675309770073665188901945785565290737033488248403677363394117013922785975388808022400214),
(8965825,110939576013817783888320634714955393628525102332609422475861144613754309829547019889215230469605405647105721504052402206646163388784300670225656432780457753190749,581709131299457649486050620721869293644667015479307108083816872326869547288848353437601597350166890771722428455469893770957079777536317717488697549119985413212193045162088146680598725801934581566362446106700438030742885308489230284390230388871481201326394455946166517120381866458945205924815753063192267285670066437198884,1805451419658746824850768511337515863065923072487409485601646150180650243901327261468275760912639299410958654611564397659603992586318957282334041451809319903085178075850345774254722762656854912026817861456592279895626419090264367727026042875378296768684101464463822569361516691428172910748582823656660803795090155744558303)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u50_1 : Nat.Prime 23658594349372120389242064632078721628049628590824511437327439145201083394849012078763536874426573389826277794020561708185380174883649986817260158768933541206054318511397099145367048494987965635347329423843373215892791310283961242684931326488027514502604545798032195610972734456722383710370083743181163293467607219865816014703789328087627841 :=
  sound u50_2 _ [(66080,751629810054673500918346223971644388524853029059814006328404236901837683551801652056741770280337654079397040440038124448652458709597703528424780266122319705149751671359,21985022721808375622147916941211369503914073307595724434244680467874980183040103134841264174777471284945899663381277131798491823362047742162658536815409505179265242680826101615103899914255933617332990341836801935253170873029961468226637071956380932767408202502574032581322784496464748850685575344000204936266760990765849805314845559176658989,3136396845170680390380456978682166378400110856924882788049991645700957544757506481439812410263658335140500231175958528226326971869356721923464709405615623815128606055614476474378343039245939945345977575964370573045454289343262433355407201147659399072400922561070838210462416650657405016696126167560904302098752064302032628656356547133413147),
(115253754814,2047943098225229725725989762274571732775126185260253182143339883339198924507306443496437076599459739599978043292456525255508866856793313444591460625888173825698730609191,95800207902628270575384826637183758551682610173378166469778217098376637590529912781794072906803770128248187104882941863891420405058006762796393208581754156814247934327047184457520761655564764583869017209396737346363326832131448417684364362301593727322712268230041303779454264741402401499791388933389496646362040917695033768255749801796,173445596720435207911703145255282366506343116733415724053238973489368145196636513897863104806850533400728757981289198260337640904869897224422811639322588770779782817350690918072543144470209790294399937147385606541745102084744380695344245277210780458004369396161123472626014369085041447469510702865853618171919835134576472457733041799984)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime50 : Nat.Prime 1768136931749826465123657845668690144315958556478321432877674813844117305952599815309387753029462954272536525760326837556804681057200780925434116644490713391822078141263930262580576123032316082521351082312100743388224657863411479802748428398175352087486020752891973556477888848728918177364597276672000000000000000000000000000000000000000000000000000479 :=
  sound u50_1 _ [(274762876,55903087835334504792387723245780768287622380128582498390591213977013344932689893355068665277301340964527404950984785942874284002606849221048108971429448334144426676304282655995,957598654124141141749787961208765636776232723617680695005207466484047307773125066260334840966803799815070838709512788688918955174181058088696175454026630616146689000087953142003957884351004215240129986426505373812347230627692578748750534703334641348805694548780025877345940549091991602368735661021199150445067057207012861961682797909985514309054933921,1644801420350181596473753941283181537685805509984900066621460758470118302474082744542430180962162532297577026052552112172597003086504160783944924855279038325919394856861574528085969542685027596209861363409197811258820042782364903343593023530943456872618162643888858877368388232291925016215059317222249880484761787273536459632969149065003774630329863761),
(272,5106481265364822255307623047898728591395174770236788130624897116063494488028746089063706116855371069548033644780013129365151642945442723297512618620205538212042415155635698,3784080878041816295068556438877821794215769964857180832299100405649558524103649896511822227160497722965977036784551767693076407692988347921809696568155796023159606282880829331436760309592429406240776766689722661780537800163271121214953261353841624926173522892467280772424445297164445246335318679460691395496609311189581128644026168014534609993,3323609566807451467712210841460136534326131333115836294308019775705501116108500166175411924522136868524043746873193976924717093439448840988401422962203078677365570602947518906238622176818565239473165523254487985448472046070890126071131464632496565291178022185798104584987940450539408263928613919650459348574625142675959920627720867498510495415)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact50 : a 50 = 479 := by
  apply identify (m := 229) (v := 1768136931749826465123657845668690144315958556478321432877674813844117305952599815309387753029462954272536525760326837556804681057200780925434116644490713391822078141263930262580576123032316082521351082312100743388224657863411479802748428398175352087486020752891973556477888848728918177364597276672000000000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime50 <;> decide +kernel
def l51 : Rows := [(2739342360356767513,7,[2,2,2,3,3,3,149,173,541,909416701]),(909416701,2,[2,2,3,3,3,5,5,17,19813]),(19813,2,[2,2,3,13,127]),(541,2,[2,2,3,3,3,5])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_14 : Nat.Prime 423543759954094753374587051066407066596916836794971675692509987730554739123397496225401093 :=
  sound (valid_sound l51 (by decide +kernel) 2739342360356767513 (by decide +kernel)) _ [(10380834,2364318598011604675399671762924722872286427110,261044351204004634008968318099992558197922584111930816845775453815251104450533809649365180,134435392657089534998195216673906105109472656933086374179847556761847196589990632088555918),
(2,266097882084834802992583605367828295025150,31299490143310067215876013574774866261385403098648216435810197768337897657917009522,32473814029752738739582300042699028856905763496593337971469760667293596303027001119),
(5055211,152351654008271235661356230715101744131225,0,9348254315882849181102856088923581621814659676499603099028003572332884948444942930),
(1738623767405546748,56244527314400558606245976366017828643,0,3760271216260002602627455905922678919299441489587993209350343416029833756269),
(1260413285737923302850,164509246729947983393105661995,404698199910231589114127338707060517910735946963380635621,286221271754759772194034923920401795451333195479964317591),
(672251624613513640,5371603813492372967,31249752040014933182479812721767200,1523667681334979507936522966776728015)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_13 : Nat.Prime 860924192206182400677558592117211793205487334459735475423361130742195033846137269556204424010376823742518885909324195774744410803109061146799 :=
  sound u51_14 _ [(696798706781060,117286184552443236013369229087006191750975751556331921862788752906673878,94529183159813328548589817187567626124449355090228023202282513454234507190048367024585373129357153799584491890342203486037721669690360109352,41998686187038815693180164076015194790268600384127322417124361725607828426384118464322297976567146208857335822451517115550042596995074257504),
(957738106,4372818055974381695783069007247370970895494726624345113804695267,456604695621412494548032488256921313454926887687501267612663839479488651132393756082203392423734053064934106891045845829673123,270126194850016838860593834341695813818400659341711896731745100725074867558608461475729594360495108525247913634657939877288904),
(247107923,134700516825613026606910114432990047912710570108294535075096,1102653380837063427891912270274679575188032057041252092165807713840696312611250314361244660723270966482452895028346019,677319221418480797079547469154214197199888936920307685541902380464072130487495584629853234700150889983586334958222547),
(3,4907011940653158144486621072614053173336194723766829745,0,712736084653968558569362053872802833150408092528774462976413185828041833500064723808955861155209949815140845),
(1486830533457,4451649474645673295878194679244173280588734772944960664,0,617541654671501271173698787818294974682356706089671375495516675386942859206984053531753299994968851619778262),
(11372,1283602322711715610029897147421131231231297346978,559389708135206477358680778243824108850093861869924062272737357648375375424655443390149412157758,817172899345750711361866551991245936594402745107354806721022040330322489145952093422561301687482),
(243,15831341014138523719656718990792689966416561516,0,28179798713156535205961340378210612673011907013679043905242047367044512200045795527443402357)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_12 : Nat.Prime 11997639529970518961330582198382899999420606768103310288043616457997689945066793996685766906364530286950638124318406219297911114428613776104267010288449887770107081503467452329 :=
  sound u51_13 _ [(123389036336,9478704076929403871783388064802165235146057966534169062241359129554024547864081883940402,7649540182777155795359882318842264713654468969561842110395024096392242237475453410865652758134472545663484900325086515855121202217403828982444586157107029832809572675862101388,10151172070488483261165362560260183032307991766264606934070345426757662461421819390499497185334599071315313744335320951721612385430657289989218904439796714097238404215202003398),
(33683223,2877557157444816345986883514740320839466246767969376369875918572286895503305747452,0,20458677601442203360675747274000854345718709354336162726142043136368816875554598288894886785540027817454819816917548883449054692343843460332224511078310129755200102),
(177987792,4736702136377243483794894960221429457725646244269054911083228098362251782649531,681981836043469742870386270952718480578108840815016541599179414560582741393885769905741835764088866641974386809743730932020815524544598961288716613351182233,592403360128856039606222714927588069211235392675886259866151024396487853314631961954314481392511199515887377645070421491444863090107839354600154474813210119),
(410,491130563792734139159607921248648529971377776671907585093009060423327570894,6001144967721699522096260558089988590559248574281912808073651682179153486785830104882500469728443739340805749273769651365029590784880993095024127664,8606678229888104198046107324570706971334464243163252972002431416611586020630702580140556358542085355210110242000512788232267531349077236345278455763),
(45948,16552720334550512512636553933931628331531697545627963124160999247998073594,0,2491437751186293947342384737350352576950471193755456135762243982012801347029694118532698748821771998524873713305058388914260286098655261683546114)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_11 : Nat.Prime 813341624284055750583792993001961916676016647173469490703982496953589069160081619554831707737538166452418571694408047332927990232447592431680480745774208998566054053736052731725377774168310057097889757 :=
  sound u51_12 _ [(155497,102150936136408140573429918546982417509260057405184427516387501067245681727188679648931873346238086236,270621994368729778369203408063309062610659912845487743932510823796792209552263393587563629593925684087927707475491503687712219582496222766804257333333524994628184545880978582202118157498887566997405849,669878229369260803829848360040081390352282666901854423229625413903510384183387403050281359981702673882709936919173212819501430725407004896361456818072841664422021818800359506072013598495237811297372389),
(38513489449,102731675492542736598229395654500345707176796268252623743505613957664137945642979789983321911507745,2011934819299811251836949803160252426133059753172123022199783797745792641036165591865389022727088800503060199479892635215482763971333808791847351615452567712043008684681983546911363519794995989162,1233436943431345418744625914588771710811232356295715621923732253009694653910568421128538938615534085627014262086289787589962690650105989263947623696307377340393164554236083798220305545823360972873),
(5677,1462938687070480697638660826661392873729277937495323855070555881242687560703284781343044330884,51592948472184676985885449845725466480004690866715411578773047845283944980221094738791941121463100554813848423654897723172865368013254945220249824726163306728037696612723818134808482674,2664685889256609173750756415292067277008604974322789881486537167146421007564387072217236935701836368647748212023505775873354439689033044407044675729823216423947721259349563305693293790),
(1993992,19444644797970816110900861604818295277938617183802861016539034147534590918293708116318198863,18512129230855254860365387694865285465089514635510930392493091927116189024096086776849401735049342986010286815228488081835507891988797848511091362330757956236006979763956583705871060,7335161144218833814257272474797452384279618239070787161839600403547762788816930650479992266732722644049120725985430416807955942709952828910627057957388978943021921211597183744053522)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_10 : Nat.Prime 94872379906915508422669707341314143031873316340479914200109364960782695369931066151141082097139697632709770925675704184765397279484271624692011121784371104896549967722957060273359407304062976510860092239576962900633741 :=
  sound u51_11 _ [(13739148,22652775470302702310954707345834537337873693822225089831051466490440438946370984622286085170307235830729757186,0,20610920028290533593866003072387479874969919919227154086720283327251891596372641764303227757183574964899312132778947232322678266399370206721902604417369581050765865918275991133129766088044475359558292142020699937385502),
(3771651,10508803359711646364709436112216391459002871708832438671273369478881031242551057778914572889506944187935857,0,2570976622409625336386937800566780297971993385019674315914381612134537619623451393029547422898853484356457444757649546489530133771515416770639203489895206969230409058099905931578341820434410767382121917112641261),
(2251,4456348559476869856298634198654568597108154854687611020031555423754056079354273286599999992089621263144,834521616228504769458480113551892279394083069186865168194741303256028524071254652164027563970910193567671067381032706115917253223411643277694990622188140172098598052527826890493814783172372552303221245237,1775710388844040403390696302442033758530209807329072021967017728440053833298697100209121037896346580029701612300648005903392398827984000816739691173855473454808446853496786819796221890800032112549533383085)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_9 : Nat.Prime 759928848420155913417685757213538784990660798934585319799477131070935266809842986270154130047034014736594971546897916697839902638949265956029035544272013839664123978976294473051926567198216419118320980563346762770062264627386045032392189847987 :=
  sound u51_10 _ [(65454549318,103518209126867730729369006232261818308735304314158829152378108802121490467375343645576298609700945793449840363250712888639,734318234134741360887826283671085123875462892165731044367824906157396026157281393752153773534884570105508120273859256620505689708527691577926756481354179439789177056230502924039062983221586132463755672366005684744277409480892955382815599735993,65295810554335170560434943042550278268588516103809304710564147370968909372890150650424002400234552849365231769327272448309943350065650056315574718075818214556682436490064798314187895985998583415569162641986989327100900174438380465935266784991),
(8446344,425731889085214985053848312896765447525008372994511866460535326425370334376510317197112139387775547155321695723593931,6318872957117970832503698506089827984222415151678390206440953541968923014756845396957095551740797016364171814273149652111193367761466887324432255921956873599664776092019797407595456771717082646578883110704973807125593800071923120162,6096749549077837340786791754744744939727471125265819405178066758735355501185059181835791946964801384927539956138676618097621512393846552982260639867246667618214115093634463660680719777227880962568339463053851880987298556804479560680),
(14488537,147399478636249433260074408299207108697769307540740199902782969489585819382401264298470860397509110986351323400672,0,862060449248961793355752445766240988826691469283621676698953660723940195938938125111596748517624016629754185876871427183441817640474270696883866853094276455720166115188920707941120268330751989847187054733030110038178566938725)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_8 : Nat.Prime 75829165770911952951781869501819793703227691930936064918650113753975604387102786054053370998926068465524645134019727982609807996279540065354562343405749253331781084553114480894276078536993321039022782122258501273482027534461718127908643765412080079973 :=
  sound u51_9 _ [(1983,1082100149643087627714704787346613281525162969439579313919472498280247691093221188447977120436648121891903079374430484295414748,0,54698064289447429179583512660636672146978396574423227555644590128579365404334403771700714934236070776359769712053508028595856235988961097578730243528410828913008659792613192810516149597286836620078332843651358341345750704572696681015198336876691560525),
(1360,21727119936095273207875356482338468000957073803722312810296268138672408844524589996751514349777688541117916055132684767096335,15647356083076183196733887782245547734281232983240516308636075356243090487807843201641873857865322757469956053868152242246957741534638502996251638019644860674360460318426785543286440911897257363644638009650823147850543591161270249108789599947199587,1520064031451192221126555562066466791496865256316554220618962421897739043732625307547643415303394775462336283694170484174307356042534424373431733009594426760215756558700716135774898280607632836940195151231398706647174541169149358512364113120305445),
(37,577435852918545483078642386932753914621257243401740267381434924491103466191054360324562041348098884531747696271113141334685,21653259920779706746337926372681270867620273376546770832532842676682700547886393845059041701058065506956012158902039845807330336782088515103080378372859960349253968735675547014785762629366031691957351517477119077966088186388988346432361035340945,2358083561366890053167651723870304364798363507073095355605448141519555828144577435630545387915045106323955641606720748910726857290382646891850614952703548419102054721296534096058028760280155557581160564858329882837474200359031040147881221017037)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_7 : Nat.Prime 2690586535666641347969150071419904305974190049364162813889306090042678237691311120560565169098546533620260149870056400461293520720064446507271119031960648026729035457523562513707967513586833135641419007686172727551302692378335077996213525258670703681804811153 :=
  sound u51_8 _ [(3492,3714015614931521401941789356191749426077646432240522100472652801592201191178812626887171062024074009275720551273694541509746095783,2312846174621711884235800296127514643039544181815877554780470780974787282074049201355204977010101365363459550169670150580069242518099428639607524757361224835322053304012494157427318053359575179708119794309255608872958832473514423304467543413317534101061153180,103465993642829314607745187936181194690416463952648177751325319321408497307088369043907522544752329514250185933859116949761713753100049741995167736574237101546068866025743187149416191970811296213066858703785905521600243047815471502691959804108670322069818465),
(9,65779174084132299118510345532425049228621573726012661757299411139916547046722542393087340600515655727335042393046399716943219973,0,368421107485627886656057845756919379060499154090832889743065430967965815490524168451234154086014753220320677087616396287059507950904323681007038163272564330545254298489637529505076620160128845123824897966580250504741072306486126900510554408773865724597539),
(1129,14858472725227659269308324359098834373427015411994761523920687573313042135596369606614320073356440053077660697749631041584635420,0,39968325746758492278492105064333317337250470844252502431210024447510264225579581511989610481238327494581744383700438663379138119538352869455810317060566258822482873035792200236309091747095642053682887200602044992746054562710942641446096082201842310967128)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_6 : Nat.Prime 42059576720431879524452573072353570572019221016610127286234174262102365347231811224096644732403099427384805919465864777882812177388310848812244271651216086830406663640105625690921468367253531216987652493123228347307563325760779844065625555411025177165142965815293749197541378688614689 :=
  sound u51_7 _ [(3383469,18285190777412783258646534833164364363210010233796427605169967186170943757941888185056627540020482396749093245619422907352242503074263183733097,40695912494669873105771799627301361941381260194159986465483103378095426573016967481070102647612683237405932152349894081770781844352274150631031597417602260541034241975739421698048128291587321134864142489432674665732823412594565479972229289945467788026496305805764666451695317955194518,25449866233915137800824190726792091285434332287082185775307469636884013271177774847683145246000275800792388057384757139919656686507701883450130183299249996722764125200500625247002731325310995767489119227603255634831647141152702789526084961996809690611425877664216064915349815599289532),
(4620146336380140612,7774838392315245926850966370077431497230675911097397462622182948692062674023334235449334686087392087583939596142663458197657087721028212874,4848433810618393340082134670195258226266717353670653339752446619618417497404726781248881949575353711697227946426664452085465557800917435852210148664414300177473721303053500323272582930347257635294833869815703578122955259987296865563811740944444789720763305375765711062943839881,611915027369152579439299862012646014633219654839205893182817639355853621673802642470123589022701603587031109103348574847076366776950184847424929304832445836039559211968768881832864686631751541613023659227647286958629559726061530221998023091384269117569930293768732193972905121)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_5 : Nat.Prime 397318941566793972705617343118119802172659705056177139034860306047171858966539404863269669917311098910364042759704513571892043633646391237278875017214296906257027668147587022525276490970836115867794451656557601481028031857854154726160320630231616946923473847197168744303667284957178797970520643611 :=
  sound u51_6 _ [(1425252700,4800739267092906299876235793835962380847020589778851562184571971311005431313654695939311106395965769870384010027028040396781450453327006230758693379,124480224303825448590963535426470995260784019672542700589073719601567810430800913378461232700988008313004046858211986163310745930998999600619116038557929515440012848539764382568260904771963317975615313867359467119809158156923585994807277091338796362161201137288060122561492623417223534678953844980,324229388616506915716439942753696106654998029260829210960065625316594737414106630197357593428418710663600923540928153855230411406336914849244279023111139140274189099823251293635186574974263202184222990952453265960825705543394778655970683368518958534028876696240426210084285613911829629763032365310),
(6628,1687758827091964231687217221231628616208553153973394103941204160142161150270416427843887755701389338189155917240410707518528879771253226549832794,37083102091642038808908883963909131795847039311032026561167984924840213350355867119172513832849080027631562547061463224183781810165863928075482911263712601832308754495036780633496162663568980514345910275354978854049502976920302869587289681705436576882242021865076259809338447630696588458,265817270058171773501311584133185769078285975954720031235786391171560596944537916033762477815924584694578929308887121026058913031294085871422499738393236734523634390528573500217750760143358032351011951520322502709322038173147607747202081284265777797484559265629679925219497699173582813185)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_4 : Nat.Prime 2423886140042509005594437679602655970699429854927077316179190426546075204615087557602559939444216131089165831780290671856734925392265341119614871827773858674863110402354597284147601661283265753169639258523929005572681941558293838423338707966231503361126114522825204275587848309434362476358057720616577137813 :=
  sound u51_5 _ [(442,5727978822205399695757037464703385147480673141741959135091826884414921348427566668598584131836597991907397769782033265004423577399058146101449285841639758,815546196959293231195384341374273214755529269543477065014828029975901865532613538151312496255143745887353374295117883698281843261714029016975701588123423101323527373467437462080990472955742511850911871512494883654002412005306141865214974881337595606914046655647344404824516121044020513541028075486530070558,149125925702399532611963674229750885810796587020102336397843421935897189845733967693758525078327867345844504970463930467144868783324613648675963326743178187519751686286657927705217691583406237506214354695100141706107664454307867955986063678385804149447284072086129984949398931895121850561257486431779603334),
(13802275,133189075807326470489606772884463848487256879825839325070306925828492126616483135601690282375181311064430559052426818235915956187934569937918456240643997,4542855451424949351195948165592620282990817056018775615365870253623417073237189569848737292224301569498707686296089833396495950324981861691643560648491663790964012394825961177482889445885467614865185643966579327852777964123849495934360243858827011294889982874695488544088024534801311867355726949332525819,2663809779312999470650780974529385733778618381205481243373693062423397321017050733802662370664316024198594969258762548147514880759775067449988654980190811692102980653097412110124715406423900228894967736132842036140339888009270298951729087037111408401787302122418719077168474990564899628521084921205837748)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_3 : Nat.Prime 4043042081590905021331522049577230159126648998018364963386889631478853441297966046081069978992952506656728607409524840657033855554298588987517606208726796363941894316569851331505483217562180445594203248176347008266915729289324717669055280257530304287250113134754473598611585874832378644580696993836440664707237 :=
  sound u51_4 _ [(4,233097744184732616783396802106198977849103415446775811544194387475622459976008705948262500115917558309865966969734834592698565670940011994412306674815377138,3484229163365937653858383026228013893843349072230873728326226771943705618727439155274626950732315527158714716618121333407838197223860316284435567322418916229817952210471747835066698939007961826237219140309634711864651019670119896594055405638579422932482920993584050908379005623914597119492049270397134909201701,686732586516383982932093777193827458690491393199219901359390020204202356987106852405547549673018729268955437555760624810313910197503263551272334479246423488386285665755780889849278296934324528922844457517940651603347988871466488291498803274637082230085513200307704231669905283671331948598707704448737904067438),
(417,11139322963461962665075558703278897877622231379214736172562755743520569696412713329380696950638943700411150726000243120727293486717995270245152673704426709,427519889147455611584717665624164180528661999016627148444086930642504366106130471618053968751544004000242225009805853550055773844075116009368947155791145022733269891094667429959758721655551694257193955491423197732895619358878942801448118779112470540566964808940663495495582693958916705496696096046441352904843,108677840647749854861629693549372700925200849134861463757016984563301660991648748248267623385147000942442948229430283353469536139247469216248984102392861491379358786819525667748212778298760743609039279431887750850714993249466485419096669291829789503441773265409576383887895107636123528389259961967891507287681)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_2 : Nat.Prime 678972463180701170830042242677825324282476698708147692545856556703107213914287263332648996468187365681575604881231465668350511353731405488847582213082505740106002983142492072743211095010686092743799408647734517802098692680752151619817263612446737387562757558316048594339799022874513779644466071062402723433782452609079078442300708839 :=
  sound u51_3 _ [(11806,104223157922151767204522671439394327722115573892026707885851621038647838266557024914428915978467589711799330437738550213284649003066138014033483157282851930328739573490,148012989198876081660125850940294456300150334037530869615856338725002900941576407443911719186293279059890414854160830910446561355070564512272248356650582128707469835221399463058436645985193578890114636621921071108026946557402929388831685142117210022042253162008598145541338577180779787526615015513561018562083838064210431756882425794,31239185579675200997031280007061557283049963206805250012695481544386177663852985526478645202900570605367225112312287199451914841683828388383834342334532063672416509889914859803817900287933507168343434462832891511816761096676505808455146774755808081584126471478494131459109043820445472810951634111368944364014989918024649699686647235),
(14224634647409666090,394129678229439913640186626048253688594840514172579556946786457796597674140405916070397949392274860397048187333361220743370078354988359853031005909359647713195434638,28174141668250650383732216780853199825567678907542348086678540641790923516988959094903222933606771584496987276996315780040932001539845509599323462506423483336328177989746149663673207395012105303176708972118238812816887262740594566721698337416825538871680099061197353942253670596872882396846614317502472991369717777246062953045156,24876915450519305821160505588868484987234827196805671988884669000119048961810056051328761361417480921525504010089915628144415696441842483165765272120433682813593321642938065886184371638950113453943246850079254677545674262299593917096014937176656724343701605708721759311178674149170262697345879352837750587662908840056358578178674)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u51_1 : Nat.Prime 329983651352282027995248828900600565681318855046629101444346550885159225344109727259732774291986396474400491051867633952490644496146641530783285956741298189839769294721740716318852346434086525760163436208783894422147197412229530893104840684991090075995203945233925594302599940698000307161110453825631435232400209717144329199724248294997731381513 :=
  sound u51_2 _ [(168459088,58141628582418128349996889854376775311207430795047913864121069804966079417814236489356895255576812282606152338026711507356681004788060838376357149052471096586436309572678130,7454234959535773633336305362368062155832401583079144310979095111312682312708336073576764560324891046185764362204161366327676864823086378645260221520342727677357846511642852238038744893760384537547334975011059947820890147163180752462568788009081085970849948340673511118478216607931689560485714284240515399309670456901220567427321428522789108211,90902483507647369118572701530908339832856215250293042906421776672454962408381769787890546884967895694302179122181609996887818625414729895892645777900398057136104062645006539055751741068514932913153354780611291266369216275865962837347164843974176190019052656364533699733729316817672384376878238575304185636574617329597793456058393262470365895348),
(2885,1445643884010313903270824624601369000692376076737162406799851775721149370946916113594505961130443949404806949165482203714569707426343561080182853550405601389629494464589,1547175607700998332717895266216243953124602509931699112175754740567061532649287808466327836786620098939127176734120256847704898357084162333447612104775554761977961700695177648583774525863261572428799017640818761795265528830466032184306163888621867808697538071468284421239664575387266562413715717947378429366713256304034421149702707864363,44637083872622563681892689883625943634201868863629218311294548160958078383078970014699086135461358553314997206814926590741906008825737811412363317513499120054118680646421685055631988723636879895686874773644618188732218036677961701524727308191200611250012052371034979452860469673571902787662346734945949640261266621940535910685441879580)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime51 : Nat.Prime 21794338722657440981348626390967581709261595720520826513079480183412804971940697739473962945881645088435968822365910252019183587460025977811848991218655651781741626701721806645410194184676013203731376856752123699122199248769668045885445568184453097886686689563466928772915494411648442081104404367823339520000000000000000000000000000000000000000000000000000149 :=
  sound u51_1 _ [(1942550668205,46043367013767952738330511863331757630803604435087499663240028157423589232198992241225446358521934313287456081692257530224129438975147947760459737917400045620566933866958559711288,6522662724844760136654095342740682367556319721078146546469692995587942247798066101399633709857039430738680643474417954572343727573003071338785911430957577379882108892270506491233446517101823652810236835871072137637666966654960271337357626489333460359379395021326840634847138600910827297616084721982963742004862973053453095266663451232339147167417553677557071,20428135431898683728814125707256479802073231800044109015170001585077405148167703836020496362806573481151845068449551489141802373140738320486237039813079748872184075509355282365687401277892522062213912466334835968253382387505844174371990894822874505899221670505301370937480181991468307688147292207767885698727400465187030698073190485980470462658424047408387061),
(34,383545356283014628367164388128310949865103079331919460769561657851695038566972473941884565193545977781836464802171327624615409256411664921999204971409627708575131917882866838,3688714019830999338836119648805057464479888172163707285491030830163029606183513184507359828097864006969141467560647677877538291209743364365254501465485838973015726323143114816825164597615178921300842975507220574233764262805070159497478199049613789120330760806840095288541206467657191175289944923521402223671468828127897277805684077955848494641749,10037040639129461081983688056151582190648085019693922335269596995398363173175902526757216874432488685007822697317928637301257650482262045276725894072056054233428607292801886108602856577714645823737645731648540215339368392149531458735471072707605850278801950148828209204613476642421215815483003859150940558178837372834469795799080209612529206265889)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact51 : a 51 = 149 := by
  apply identify (m := 233) (v := 21794338722657440981348626390967581709261595720520826513079480183412804971940697739473962945881645088435968822365910252019183587460025977811848991218655651781741626701721806645410194184676013203731376856752123699122199248769668045885445568184453097886686689563466928772915494411648442081104404367823339520000000000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime51 <;> decide +kernel
def l52 : Rows := [(27454879958884290529,13,[2,2,2,2,2,3,7,11,109,919937,37040173]),(37040173,2,[2,2,3,13,283,839]),(839,11,[2,419]),(919937,3,[2,2,2,2,2,2,2,7187]),(7187,2,[2,3593]),(3593,3,[2,2,2,449])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_15 : Nat.Prime 3590074500978821630682187664913465322221667648301811314567578229653277132953 :=
  sound (valid_sound l52 (by decide +kernel) 27454879958884290529 (by decide +kernel)) _ [(95107999,104777982221692238526535438636599205057,0,171977269694786273246098008070356787601516483018451642885941915142127394323),
(981,8724876062643796331955404181934577,0,3356963164491522291891904693208928362380145390590417430869756955696),
(812631,756832828205245022077153768185296,0,30387649787195086696718126202684048098423855670865779418169311851),
(2107,868805630110159301234035139677,0,41000909471140512175421747669825501935305636158106839928544),
(35440,10547092593875492713344479682,8261727773629067405881494411552057602501884821242576146,12287856038365077614501673374891543400617975077601526144),
(6720276,64894532827918032042291866,0,144660218206250238136567190773968616160578121122591),
(90548258917,16271391508563674751204,0,46172060435012736236712100507171658313793685),
(37955875353916,43075416183161838,0,927340807413134514785325319349520)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_14 : Nat.Prime 5328887999186422569148886600179721377677494836272947316352795901632381755284415517843163731178818369237411775730786948309481325443 :=
  sound u52_15 _ [(6722534,179402849001346252729544203971873914474644893134709800023542939682,238059199084046465060517890843833632785216830407541009217951300755645635528055358934325000697414352855677873860578583363369675554,3002891196907444894774469024495496152492160340603029750269016825838453665731859302685219070641718542715126632586241363495270561529),
(209258323,66827316260789600501454046588052519733912847723824495045272281,92082547060131163018439151364786610109305228897489648534651778448036730193526983123267648348890084584561067717503727101938,173477519236879920369192246851820256494954729939747238402463624485220799228794875432389249444471836494428286058535380592020),
(142975,2009577349476571514268081420062921007361327523863947320169,1250579209799798309746764653921809480536387372474387343342857495352523532640150572669149602959435279349895979037150,2847879154592611831312865642800524688452470472230813039214207619841372168340994804907105066746520259080817975330120),
(6891982624,15910427887977231645434169163168931514146170752730617299,10101644300130943347537865038868971735052636420217104170496080192576534681667536195229980531118470262825402234,19347348443536612292514019397298384548225273281603394343105753025845858697714116874386806902971398196410683978),
(297090447,48560603648347529197380729515246374572033576135848,1147891067754548412257224573724786372701007566192883092307530453816464818641306790612719367760419508,3495423262632984913475523585104287314374297375862396852597581031085283653658918790348005311385725912),
(2127,12902598465295826314542919887820107900510292916,0,2309010898661633116026955848803881592329769744205988184077440144163602215646571165225197899),
(1694559908496,164729330480835447929605431945266132995384538,0,111881693792441825595214418292796347393913874622320016598457713327479522897818406493046)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_13 : Nat.Prime 791400103750747422973120336295422790793065121371304601987422640935310628097394326947528052983782130541572419109311985188518806289139640123004965179831 :=
  sound u52_14 _ [(49840468,2505225255542849784518597843988050482092258024392028969111626839644122679067,0,288100628942546177616685991609519324563811969394176083755607477190761594012427092574020842073423371129278450073133063034495430273117131203482515387215),
(13,51470020955883089881975505285545407782836265503277546739926951594521153,0,15872540589288977539920527557852166294499890090103444771145791116909740853474669556017956079765952250917903315109263136162928894844700508513327),
(417277,110105380546808259715202812358500749865604176112498763938205279519472524,0,130185868138144943384729817430701857840333991361345696881261283710675259262728915615261772517584392942865014907969136682523302448544511140247),
(2,198082381209826436904723545152031722594031223148227637386625133910703,2431189958424363118217005374650142369512082006547294148342673867972471331421302467324740485437827483546396596903282746511613105717102531,2217437137967075463276250966631561426627483677423302695909732298519272397032785911593363457003264948310564548819600640555451897023899969),
(274650,91368610582066924068328551987540753327435748010918853625146658824207,1428604954278565836849196420617675655243724585324972148955646153875575076764246516889313552676734358431262979101346545612916662589166464,388342348422759527445589310439234268342117916825757739517088193808071763780701703066176195600418893945212124670914054313406657859453111)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_12 : Nat.Prime 51860295213563699819686486464344371128356880612893604888112185578639615348000100189206676254907456128038299619545026776445256722203564590353773728105639642446292283326383 :=
  sound u52_13 _ [(2,27016639492939980632249138214049903934041213844739130705259818424052059277344184967543,15591213537729351493169109349250963835596638250243080394247584992611727793225634704654390709302826014694240719051329493600170587027603656521892949504198239743756757061840,21998412074196540117978377759083995562491089905343595026642581645022643327318800138612395136606569708271474133973676272063023211522069652761555260504654608036561089282947),
(718311716,20356499486480110197647363761138358458045331701840387064964594812873777257624447631391,18174287662727506039926256820649213197333541282605422174983592362480226286921690113000350621089523631272666614342378454469427662068479477404396971453362534576431385323458,20379496267348224951245100415308920185812440170843206995108469627458630926567293179879720516952327738496765194807839708460058686577154212357789569104124324643825023067079),
(17201,642635598168526172352073979739248958104556103485680552612323406715248446513319085,6917971829291085982089313636400704863086968178632348486503026392495902556146513525653243039504837070993544451021227015054871288419542872390289539793680745715622,34019128083890591723314764288984183043748144515102401601128287165235477107389909890090334113973999102564992182808251615754523801733661870873972371390159144208274),
(2651809,4531544991847920668796252949198255218981975341173145013228426362046070829133841,1620183847071271824116126002752518657759732251550717478659197985231935365274191623577122291972184408853753319174045996608450341186238281049850353965064599734,1507517156209542274097946256025613281489607652958056257974130757375614219809975686178851659850608815237820586474485804676276448116884581925060420706788717964)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_11 : Nat.Prime 892343466511585836355787520858975447802448711683873247653118084635903377272226564210480906980047930628327431105458759092484801106161632478718100409031782064947593281631069714152305394664441870302710931 :=
  sound u52_12 _ [(1338616070,20344371661098922405589365044143475936806250950876919120157684900500672243814114163188780192984189042,5063971030384025086203902181274158525554707169027995506995322046009867916945769803864646251462565031046967582693092646260105953945342130030424026481016822650275235483078012137238673714746448432453182,40897627679761169917812147087975124273993083833065446593289947151837076085906444824478531039802082819386007965906168358488897239981492305624064115308882352142184540303467851998419081430133555932593192),
(59939023805,1492150280749930830421903979176933394522507026745606274047274076186018064342282733873188326082005,402079371928945542236025541304277075929668685316826834028120032330074688113526242078480896133445282735659544953246173308846947491045833222586175875394069390284591855616500031813028079773952844,173025846902426554607595803783408202457753126310896371372670159251336016503080142040659104926048804006821139186223966077885566802454770315413143378086041182948905856839412044439278266794746933),
(22025,11309587833547510064423566189848244607145171205915949652670932137829281258986400932918136305,2996519133218559477298980102595960813416427006898521493351173201768284452829149514690478406105037415121327887994459400748950279548637125755234430083393897072138346426997548580692523,2198595254151369299429148099295199541731811285590164772604811321251292893099798745566706795472783326114530236523527597110271427872219039253610422130488730237708260335324607459151000),
(9736782,42792751150778168051226891128294344851564038536487000049274889037799202270225379305691734,236808032385651974746136958404815819259391758426444816736719535145076357537054352129105978085813269600759570409685598106199248081809668178685765107388126206860646185245713745018,381070503980546780880267807921870257818019481934464666868772959199066404204639506405015843725732668928202696714601734997581451153114568928957495158225912618560057263787302717648)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_10 : Nat.Prime 115346279567958851456985305713322797956891240939033033372501571335594444510787282140343282942366063761378738113077267491762182721615648350050747810550956143369434587702348994249397896821787546134979245155012399202331171699 :=
  sound u52_11 _ [(948142768555628,398435146457047276391979451032460396527725272012359429302379864186126445611677063911790395578508197916515908147,100052280538062543062592453381669275313459032786749104525091060594937624442247039603855982128763152564983079666594040364302422349943435453689279217442391317968282327717308972169580180358520422316124481589086183926201633449,90074400116121629248833989422938680416810164187471956066568161974650824189441476992506013349004466636776062788939309104403761183449917217733300583254111006193097260286359687342056484384025849359260585252932981793985544019),
(28,30663663498903211303119803631956602942212659386986274851228841444809471874783556063004877450824716860634,48115911287366954232516435692846239301233547622910447942052276721122355554400409829191365958155823855923997076664900874205756016764982252314344444379648840115752123453622889052566285569715596256398178062951,121406703447839359328285405030098119054036158019611289239043792934984685281444725476490988688808216912041926790356098991012705191232851933968987835395171889430784446215144771947985589266226985275362494014882),
(4869,8239773110338957759159984700452000651044880817926955696133399706774821263225969731506554842669994739260,1833716522148192490896710841342482904370424631898087146396445183231091695908092670697871121464591220083070142813994373631502495877137041526174133647379765848112497139301096083463786555927408927803592036601,1867066555696268454357809898305887238567235502660770408321058828014145194975029214990691612372750883788034218105277591909428432740737646720503095097229523975359578075564667499728246050773588429431893565811)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_9 : Nat.Prime 6339263767975161253444437543796957371126854570738044488684590289225580876144535392516074902626933372639098308859182915058614602056952871864104877149940147230909369814832045948460883541480290500990520678490089993989284542653064918661253850168539 :=
  sound u52_10 _ [(67140396,262021787928312102035618961016756884221723290588769922825726572395817438923934104553991803507007900427390086490273613034275,5373434607550031567336265884493528032538441320664859312393696600290559605301819532899878286462313455625969309709661887221520654111006686847534711506479866664157231142736912135683497030507089583214690928765092465771588725045403383626006472904767,3054059571984532318816980287699996099046228441879274777206861526300692432234619049778784401892264128516702013788808054671935642519306487680639556717746812900062319897898597806168583613033714286204422913409232179420016475248482172152175801027428),
(49179,28818301092356899034927451824937040654211128965063214123541278124177375080392408272364374569048144411060386825689534384,84418433614922499114564943305521698779221497962693662956047693890069698663898626039661105748466839373595028814794113994486593639845129089209854413797973730321540789401773731591851305599003202949479652073029919917133824631569121416395698,79654658221437708664286221749456843582434007098134496271118117245394316622001699245531937698181964124651196239864340795197725056898755085698240717692701450646038594504769300341711949500882440253415922395563045551410829897345288518084498),
(16644533951,89338345395508089326342826246890930393442473528204853722986299189916329433486343893618625507599555874558127874944284,1663713346334775099613952345583817848757418114098656574848612555516213005165250313538841980830816537098946272208635532304389115336454595882281142720777872931326325682595450382843543510819484220334395055741055102448111919959949053040,1495050148601602435896826029758123959904348882503729456443444425570553865714674722034753112582795423936307521006420309914590660759999514703973721631647869124662469621627940860806123461523956999542123420590376899831749833660827778725)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_8 : Nat.Prime 3561129016150566754927657040552055603810303685670179059499552904469950887385608921309812568656448850153435818682762569099927772402433491874620281565193926102707089298552061381054722699269663635053009724189260755391237362849932851696082644474078632226460860909211960339533 :=
  sound u52_9 _ [(981750243,7157245795613788696351818714392965109930677428251263277958517505740846173199707192491468611067048799323492889907231019700575350916938268,0,820523952477986531264114804851515004141011227725140227916413651168714420470264485101575464169111476140777644572166957743511674906106249994992650546412086589337442174781585375162341967343997059605335999100281331682629034194153497230176723874430072750010459289501923243663),
(6638652,238328594185748923339563040632303358174715362091653928148759993507514104583867885966278536057500060249181849662487212585361776445282,379233795952395018699906007042099164402624376740727823255484454439252339917369901089504890775582619604083310646614600812791471240306888378337714309017791395709190522910878305839920517301938106024699994360955865411710256463898368103047225753270048764995470667562,2477500072886457003574787409709700919985656712451544919410288390471836975501192460644140089296029627170194619569664014936540825780146972707691297855359392829884626842706882833896026743519559050383792207898631031389542672468064968190495160568708893989634155700061),
(86192199741,76389143496030220758752548040150897458747784645820237274220991771268205442492247255202094367736761087054688509085578586420939104,545857840576687189870377384672046000999598139062157596392321684835653666387601766064138948172223764124767650297863201764260253740982016110063274786562129904147556470100482619419103804407850567737232313090832828297702678376649352572185457318204693174952240,542904748912904563922627665541178149928169762295521997423326351178846841591310396114627585738696662200233494522110545611264890762769382892353703737075612534214068439902522121826976877737104047259411930898877813381407521065797981719757773638810745178842169)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_7 : Nat.Prime 40031886262969063876391268194452006414210913936316065854591950525094882295129473438846295484646326443723107549047981583945726806327368501291208672744622155640699681553949311936697313433739533369737089369016153360864530414870709028490575051479958351379101260844023775401182040440541 :=
  sound u52_8 _ [(11,776982785236400375916602128701352175328703563332927550557854664316115757841707468426445990079503088193199732306655527115444367076425116641981,26702367741811015897634166639034959620852491387460277823798020639278470310941251505417705406728729549071253020937558520575820663956562904506442730087024413038006635186126725468405671164621116628438711574745271865750287946594591761171156294554856385536401785935533799171030951857546,40026887108256523447999809450296595112567898180661393568756281385876473631905037317856366929813035048347211957116520809481252891285327512318153032353327999572806619746486350897606696456683444470697417714990525072552828814702238127321253402366675738514159394553111438529997480316515),
(1021940618,204464636638329748192177236341507857792236302328536926804395404018836054330720584917659053345171074368272365244857524591335869113948669746147,469054041460103156191827213735894125049309828067368536777667522360919972142104180603554106046725676290894220540420267991490125184296615490501226626780456474176791711722085173603238963890732750573893432224327377487171247472785611867663146896454112333340815583686192545791473832746,2918388198846336228438005154308559953664210107927789370975836610987091759248256541110649746181649000249318884269220838086381838270021999575943677827270602536076292733001415667539027007914630129362384808535696285697097625031500894987557671696891996254826978570316727161095256979075)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_6 : Nat.Prime 8431184959229246368266854903731284294671944915996080095741651326899728347371198563567513385761040299844107266768200999755820561835787543291586658170987342775999666761686540609760285041058986432732743015173479494245021098710568436940342251709848170194712522687241490583383379305227739142687694697 :=
  sound u52_7 _ [(1115360,4432631812680698747565279602214311930697004294191916228847003852824952779827748250771203247298306562393443701245299668105455726022895680262177628434,6325726178240156006463993433309269965498040727287418977328598062386340581920568556441483078808493405576071003961424425067805108396728896384886156742565994540366017045816567825627657387935567681650303856268507416408779605524821389576561877856863563105992645489716304214757894911239334251838022098,6309617288716651602545637837088193778200879605430931292876049069633205496827042014149363497147859251508348317954770695051822911683702767870398690138538008224483062067297178692225322675438993296689429122641043979393500573176841679540804020092757366448287618446956495285892819354006782741754107998),
(188828480,8163708580586018720501308433904532120843583913658778988029961007992426799128694064589499600477337190257022109586198697668178948197902858714016226,678330911622182761126907498012659992203690014698146624555400004805465651571288485374869144192201117339409388963673916606652782009357552857370638376670759491839709213345193626622840237314362147544118127855775285168428304671602988578301900417520773185831565942476760468499814075967775776737,3789439756021431371023534172437488808345849125568417007234485636400936278001912520982384964789714930056258881143891532919520982285155934048993250689694811868484556075993518932750154933732494683663248776977751247393628895983864014766012395090132322850242722293550087423348254504411254508158)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_5 : Nat.Prime 6550497940708279210018149891731209518561286090470719194318303940143263939362233674195373641162926954950478850216137352918763635552694801241363581128631801739243359446276970433547193362227703059496906639928175430562999219348224831223952107418448692040517183401034715044984102280033049440677146503208080070796486963 :=
  sound u52_6 _ [(2946194880,6448804118597251482914989070621240703049465570316846925674612617670808264684984408861310978834939845059818165947720860642943644913450644399434745925772114715,4273273261649299110419090400150805051072667046313921148357906250551205493138591230423756613968123181776118723626072326103094362878890139886320943971506296052484652978279887161883255636368992076926157010968289137853971083457664608991511410739360305250761723625343544036785355746214483997313594636294974118797442265,5039850384764509380201737494978343159508481061107418533238468360824706963989961076664148836161408762670954299840798824900193442140197085355379673412654799540609508486599841113561656257824999744118524726127971321904150160231024605685600041619042543039733618360969542694335505478923155942620745443831349660233118757),
(263708560,188601508243293483767270226726607156256423686323304377609997467407982195954141421738906069363979340208541953022274924671539171766596200880184659322407463,179808066977876791200704207152920564412326164728561841159862059264638753332994420779133766009795532977519335924729684987921508189718248548538456461886692879114601516976636596609387651063092120287597344953523994029863777257917718967919085257665334373335380111269615421058659012418464208928734100655619933,622082859013099177131956978503794177845348515427047622648588214337481876771164948440420941324936851434380659777408066821098985914411631248622490977128114725630156228575727637716015562774639521338085436506503926240448547911159642601135043247063782446147847612712606571754144153250597111108546285194185886)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_4 : Nat.Prime 11059028809853388666734971972162724287530018151817272506349345947937488640698896331834846043287058179015109779890948857224219839285454710176160617202778597817691625488254279659896907911268386800089162078296203780680087117075111643618115181611804028963028951862501556846975496369175632481600059520682369715474841207890157 :=
  sound u52_5 _ [(37,13286888602038492256305959999998088461326412120910229298348081617401774671908934054164616542091235299146347590693304297154672484904267896317281135974897304627353,10042594858780412303700051302319795372465558511773315594826864366866935294305792336373996769543340149983481259290115557617797128593948676912909090601475191985199249200017152310426663514300210987513762636850135175610585683201737348287287687247010464679025635968502519251805371257273111577180011763915744226231950981900426,2006113687535048141913957415589486882850548697378929911262086754262390574841582986790615648926893961682446019730372564558272375079836284423410338097142707104026388782720330187864059349015996897465762045445069485380277490007475148795160326541183969762807666118547718836632699822216595723358182072502767205711077942695545),
(45629,1045148642651935066538372322154869353848420505664952613709471522317462136804629600474610347202459311348127071936124150857582040773412685922681334156838247258437,99777590229195513987155629211022122575267803244970127325074368972401344794124304032730825826779657658552618396604644671302201308376893675038530914639524354756528882698801301406890788459764547689626623842731661378714919310983144384971972939272975399982864617006466761833546086213638313816830560183795808124560411548314,66951638827509712379491242661055928912083387541531347756202808192794350025469175180364459893039712762638671658054180737508165468368994276929380195802034199029592758234397418757194434435869039791491132616322309910678426479472298006088706583609750231650006749797075278415639255934687706708039146011440420606382138922288)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_3 : Nat.Prime 984110562650758867732444008951003138164717879604820823386803037624813655820335942686547387735422404237667052569659221204929502187960827205039231643908006548448608204776733036033734222563626516042443916565352849713539364498728083266953580320191611322276735872855741046636794679569619784510962657761656266653834275140210145640753463 :=
  sound u52_4 _ [(467595,3472147046228191566245850347767119552037772312574699368305490950343508508091824667664347140370866933750140640808990204338237513265418849339981532009123262606395182296,477896186603854498947287369901352078124575116749827439715831569551317576860740946744334079441209075325891685821907157048351921843101954403286141951582071101372916497233759576093168444484941897195249168404753704305995434585417277590195880552876690465977798194271490821785002891143111302788692894571372654518473409532131820899909715,131575794372734896298909825972851060308111695195982325167522020277515126662195327873210263920255349731571508570673268061064413289792812292458074762428327505755555214982397756217155172465315250264350672869034022152227703433609168242940855980690737544061216438178390810213123699217885425951462473136321960030083249578653951200300093),
(190308,5678437987521966731677281324772374041208696599130445206137122997809461941750371444545252951539821218609542160037818420611517882972004126874066954599248389929819559,1937598965938593703542019263664537835292391701328940136051639605414239859241254430966663712139442888411682491536161784785635767021703724634556340122906083531505592069328246433769175786350371236800343646412495853864748914608858343646086100821281871147440624534176400126239562031131254683997321012731337176004210242311743046251,1100605014371802958258536913728695663303322209160728188076089096302322096783757495814003257412748324661407437935618557507929235011881878312657990013622842288472089736037109742947243095242568772116676694769923174708903243160880529466123532455985789679748911241144826897955333189633274221545137607450603738131379101970306309405)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_2 : Nat.Prime 215080015986135093016308287593611452496198207465940594041592115384833407755614766568038228350306002729941799837806666608665600608843151217637795677706442093495478734834764447962477763896818770127529472026811027866591940001237678431531291699675899336593920334742751257995109176071460537214257938246735100076842553414108830010523852441324058576591770917 :=
  sound u52_3 _ [(4739510567728,28517119456974822040237772547204715298632491319505661989093305557251827259568798785064674012674402416297754181456521683180094943660128112701993570923348502371377590718461570135,68720949575547466033181031741951699575698685252623286813496667139404651663185099136554939966173296203633041389223231128340492190964551807333166964478955061522064818093329041897861290519151634607875178364258582072409050502663255087518483602790104896034746589600314121871023519702215179137766397308033790442833459537013871327754543743182437190954641078,99475460541979361593140183406268166714246277222579296257148728197935632606532716639985945002778888405177172133365275269243421739543741384903751609295892475539204289256874210713410417160052862231372633165912724624118004138808059843568883319329242630446724083532152039473214040331410932711623842832420748068915484634616663351119017028966093798131624111),
(46112925,26476607041626163355146703525035004093263681764125320371702164929639860589286132089077213295715841910691870473681869158752119841486457479145664429666787693849134234398345,18601806454167920761086271823923246546190916128776273695092290593319321580241241427078934336442736820072269349612087059732921226072105923730283439152246522201130541193430595463979453333485071878423535773432299483577169217515365315811166976651161430573708802327506759738249084708044047684037822984721836043162313366462138158870225936395400,16320746448108792327845861469692916889411937052730950415589160295647911468824765706063586058783305439246737623385152655281645527649636952309102690799977635990830973196656117269496152721587164030863684450427718178402351543472208942190834366403625969972696580061686943882271433994937923822638090712228875371744991534515136324115827537566230)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u52_1 : Nat.Prime 47200654610070478659016962505467618305412087682860523853209643462758256732400833194556030475255707105115498010448200562979707370570895404497365051286836998861790331401563539802034803094768778737638586476277728837311133618684783186587964113646490353917939321176632458879329827223485312531884754781098361577226852407504370648912126124360414526968324470191505188752481 :=
  sound u52_2 _ [(80761664,467221373638501357374953498758393020660744689989601142702552263229041865387834427130002654909564029999942696121932580834472277428483190048075454766903228617907312143464618308201518658,38339430463223716667707015215165078977964091602924068381494370148807761039228388963181956987652984152009607262364666361047060892903226136144550193073020202153788924850622048453457602793647680124078145160469475939187842402790884409329783691289316941123217621072243959725171266225139732640817251203377823386310895586150986395799769414638039258823077246123637575151537,32683175673763718875216348433977557319812717558251797737193090395311952924502646789133273293240504275864792274777102120866359153373134556661691765743345617616398105005715289037413898046313409463134750916797962722123485061366145499052887806028311070833120224724198037707746691514371758161117592452019162886269543993486529377542975230174555829592792748832473568587853),
(2717332,96489248222457948361153646282241182470580021047948430683828914121469656380509396554499267762648870235667633429483115520887199118531635898601873745760615261701089027187459385860503,206280669039918866940367808478310237732299116768918849301877784055798208860519641941508565401196675278601312692718829353248158230015147021206414681158902218660563489283326330733399507706102001546033921822795952689016975256487417134804554199135483300983734981734283273099368147659775543236626042837719925772821977930215651975005950816857828235619195481211441,423964790404245187181028317135854283443577528581634971325501654400926743242157128294080667524021549702896108588491527592336314197726058379518674960894429621113293338411644110953360063449972812369513147585770319543149748554091342716117423151653445698818786900923850945052700344081652234997009768460396290301189705620683684285868444322062450823895879772820702)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime52 : Nat.Prime 15953821258203821786747733326848054987229285636806857062384859490412290775551481619759938300636429001529038327531491790287141091252962646720109387334950905615285132013728476453087763445592134134916526691884407129774554744543653006960784400407962284546368937740878384364279524915177508548690836736295993284605299916800000000000000000000000000000000000000000000000000000181 :=
  sound u52_1 _ [(8,459551326727388805751599522023382509678052132523164994976626818538747413608675273341814284322480756500773798404339368804112694503187685846003885570129997566020285301088630455684811606298,1266472481249134312121928658194660572951579261697946806372944068164725134669690279798280004520859710934333146716804438195132004412453270060320443906199402596525019444562641917939494443956807843720528863449669646147315149853218268809066109789564049095837368396652717551793118970828523609947503130125321036674061311976006165291618632697114972875808807751753650125678082782,12327726470512230842120281192887269839238559349111269730425494211630860528839621159143595242554906170842852381938047030458332932312930550182289153028481138913157255105422298435730496208111747911156056700001918647059883995203186780271895134615183891866185138612317212966516304492696769855568018546456105080359042100242522855953752637014683713669135138513038496250223826138),
(42250,167372185442252484993316244562074918352707444091882491873216216086817064905290255851960274711900226334368277395471234332638430862132580050583560353774704723281359080367260995410186095243,1562975990710700622352373204882075720386266421244074249273488842466539638194850487675648898444973157339615732332037706417291671143244936518754528308296241084087894592323638586584817925941624390716436176067736241489593248416837545597471791786700584441417507843324178620407260386247323978045766019918114938599309155367624121891872264128772551611408731561340711637891252985,1528942364540341114751871192658886154453827581999123068953052754156929894512950713019837694748350043971395531678347623352275070346488720651167063238688609658177302080817702500808144240012057925560665401501694505370541754113944568163255417964813704476052689570272668394751628118760646048446705069333761344128901124089493484600918059489241525490327643498102455959244740137)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact52 : a 52 = 181 := by
  apply identify (m := 239) (v := 15953821258203821786747733326848054987229285636806857062384859490412290775551481619759938300636429001529038327531491790287141091252962646720109387334950905615285132013728476453087763445592134134916526691884407129774554744543653006960784400407962284546368937740878384364279524915177508548690836736295993284605299916800000000000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime52 <;> decide +kernel
def l53 : Rows := [(8378104972868743069747,2,[2,3,3,3,155150092090161908699]),(155150092090161908699,2,[2,7,463,23935527937389989]),(23935527937389989,2,[2,2,2767,2162588357191]),(2162588357191,3,[2,3,5,72086278573]),(72086278573,2,[2,2,3,3,7,11,26005151]),(26005151,7,[2,5,5,520103]),(520103,10,[2,11,47,503]),(503,5,[2,251]),(2767,3,[2,3,461])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_15 : Nat.Prime 1729106990404564209004334153240724546231031469095492449018635583589 :=
  sound (valid_sound l53 (by decide +kernel) 8378104972868743069747 (by decide +kernel)) _ [(97965649271568,2361624947706623039396632288106519,0,213375840358337543246858572752507386624817164584276156374763721683),
(1443,194440744210838755643544965,0,15016114557118124812472555737701235766064392035418292),
(4575564,7130749480608549393184766,0,6229973151371209865232637193829168546076299616212),
(1955792761,660357691148370025560,0,1158626657641645510845143241305455178683978),
(39,99327960386674808,0,671641228759785252734941484835496),
(4183153884,13209629541525098,0,19353690827186655488814945808183)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_14 : Nat.Prime 2388465716647340984949025524484905718925548543924891673048175306812189265054484014602287262906606846138170695941 :=
  sound u53_15 _ [(190050,164386051225374298551387294359282636379360991742656177582,1204885503261175946188802030423900991835790223991533499838703738247719958306582876292373676684942024481824058771,1333695313019472639237474332834675913640764902218317983448775669319338922307502301761933141478961416721786835551),
(2,31526019982551710636080028343583178383944876750896970,848707579282482503701429133559374615267310419091667273138423739647232418946703513140590194847520292041943,79081205578712741773723055888569747457705838224595685595556969078909112158457497156725062472421013601248),
(3482,131159952000310608021242381256189407501310917889075390,1865356180222072527634645353846787628256501713662224314727157581679199396189874573953544386035445349334130,3473917532398594462449634778035254449572907352990446157597265728420125141112434555153770227406539564838576),
(39285490,4853850551173562003571491158373575465437871601938854,892952084896374042329563648421388701049980678171441814000148763907890358371386886533951657389024357039,1098607070949359492596976145860262115087731615093155660436450236622067243680114417636509947842478387339),
(2258594,12154747145497174585820007805254558380517555291,800040767319652138297071333911490160249005182077623454116579864692394708594142278599809544191,34206550044321603692224560976813896549748925058415257512832742037681114539046357085747110015169),
(168443514,164526624961825022659149046784649254094127883,17571992217731070304322661280455847181768699978922486407370347574992111044720888671834635,16884399689508027250631531215197751482602694215048158672975518793686248790647414288532345),
(245508,18177325993179917849543318218249326093274,55096863347434166873259982413556001432706993868020319765441320246114480543814986,6453804718262084133249288082773035428709856741064452511846694015071199114639576),
(284433158,86866673512104952488225341737030260570,388863177488116357832497227157049043603392945304183436036423914743170554903,201786223385822620936986155050700788324501568199724860813458399244778106077)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_13 : Nat.Prime 26587131934136399546556584723362341187740639730916347571849120686796161778930045965242073986349579396259906431971662203515442265038514459069012190282542291010739 :=
  sound u53_14 _ [(2167275070623,201240950885918333506341931078912536771047910647383473285053731845993153039545816,0,5354409298181470555187132011677666883199475618381415769358449476818648710365595044807329971391333979547387010693762470835097077826200625130871934533746189698681),
(4187509518623236,203204002881636863895661628585396716586755647358469265872493910492912980202,6807200131359480075003734723736840371063265028425898010970393499647962373013811518270099710168611890856634353834351267660496918612296019161412225096,2621958846471639135058462547695537923685920607858967147461229322903892843441652321790832589156026259617319145332889446323717830137265519033398526763),
(2401723,6785105111540011774561350874904639951678457829385806826559760439141,665738965579180408773613182725483213550180670874977392923288467693373813187011122863268154100035255796239219316152789090610457732763,2792506778009658152006429116324293786976457835903385568328704487810657143303959826257252589482682804131069886703224727564530508093427),
(788,2857867248723955287786100249067766402875448885170139962890008631,222960848716238124931139400099616678893979716909148421437387236954893930085688247871606258017295886159229634684837779300338920,813424933623887266372546306205858772744340404151394087925398094050453407086417238885952985534169566380472369018722676772165077),
(648087285674,125298975297131632237328809453556046166606689962788139858007530,1493729483052087012718746862232239569339302124822576170403281797472970842253752760742436328275929927478245431798176482864327,552118872549292006331250655342920684317827486627063046936862930425682090130458295735611647945491216266500275081985520638899)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_12 : Nat.Prime 70520445858985894420698074998338164289852639130378327966504077451935929115377851737903403592785906389170747568327248807418894915823329761134652782592291657274096235924749264581 :=
  sound u53_13 _ [(2541,10054554109889280611162486790985194489556205089140976123043711846805564237974710299935637,31299766515293429486433292044372002350221967666628436064319393639158292347008681438224899070734447181584709114515828521300344453154933738845638757176930617303245027954429176780,49496778193156050130201407595112392113826051761509294460178486434382442481543084825324376086624580649700645677108816260619442136035093974098480635305306223879500206892259880161),
(5704,525050123595500272060073267829149365089388316972355016511463957449484404428783261029990,2122540713155410562087280264362161666519309403903104274748459231318248034679232565747282275749788093946329027906899359333530131911838346597924721862667920836691585320346184,18882569858623124524508961604115233891407840729772687408005088204411948594665362476303373173735688622273305865387622103243315834006416512131916029179313396385027883879384464),
(5692,8692207421087896312358935822541145031708480245193162661733409673641635197296870861350,1401888144437030482183435446922567736886523682047790684236104585404940965675976818054976494401512772809672990022968910066541788551917365282594049273207341147119207027093,4447489267333325699829984228104683590507800532151274784808346368010149382291617184916345349653718034145806313934799327181789654998715177216650682094466247121340241504068),
(32151,35730585654570015021127151398506946406796957500196012918030785503087119054588380288,0,23558430638127370303968000703686331072844993508126067866121650458948684544100533736961210213541205032740258959955119361552955375510661113303894511870336767801842459)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_11 : Nat.Prime 72277595471474387209163649069118647865826358046322156997050004360374835243346133574708807604681871897242206533820969995194150524543923624432823813345622987564111535814875707499916786269418349 :=
  sound u53_12 _ [(1316,369934808976907387002495620537151580508016625655347953763065828038851828403752511961131540723122,11165544726135624973195201024859066893384894424267462480549593584423939430074641396777161395209058430560478657157506450230330787736754238015916580267420346862812606542377271247486759500567142,25902983859796109494691135581412082788591928791453696156930905558806143651549950545055364906831716288025291533260618338177663231096909820674558736903633922696558390049496846883160436643106453),
(145849,26457041985100078452816516123513603884952000287801716665847905240873942366149247841125686575260,54456852600751061900448247776449626602591105064343163943367774735671977044066880022365096407701183039459669673106813076635921371573222901222407660709848859421058450437436652432015600956994,52718314701359962615216359829278752252869390802722964685548362797504685050798076055828629376795983456023965073830042839782031366309019648739020421397929282897780625891845774000378336993068),
(18477,70584292460028800923558255810895766770025602808286186228073563077760207614074169510949935128,0,64713803283682417101106243879955768488568003279036054612676537229998222203673272277416270832521306450898403056619306759767710995177852310745810288315167179434192201001421487081973028),
(289,7994883887842723383924379543333387401978007456898803286602045522329301628977002189613821,18446129356471380633654250787185676808490841528211730382668343313914751319677519073434805071336555754007418464966223699285222028049109686419714125311445663698811958820467900318297,14864508348607932001747469308934090855341534490716855498250297669767626245388606422955305553040894248413112620401848067474134987309837882839831260305768948501742585464000799975428)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_10 : Nat.Prime 13061408557057448991834549401261725244001541709330871953389503860632573514832580330260958239821506088084468161922110007472413315000427651552126522138984017812317142506533428413699543970212921284059218483023739490953411839 :=
  sound u53_11 _ [(48045619099,436836412096233643930399866713248266742606009618985513223701132150200370940804113969279942644829859844870767677,13041404351089663161343239172171106075263270474674594811898589357364658924074027419978369791404889484543366229548789787573097360691240968865000864569834484053771128254809756084876227439157272430450792728221837976786687215,517384302328027947446313802494125000869226250226145823663054012845370327399955631275071376362661000753951242483100738078411115253088062514651760882262329759960235209812619235748654443508702261848419312624995598970853900),
(333744818,1862205662368645208383152158389062090744713570416707052577565043698557958276550492884020155160260097931930,223199310105266869615779055529985245082614959002238965621883331603257172705743346745222488059874670731685197079022513757678715788391046404958189705795894325006996391205339327804410354010400030926990039416777165,256968996938116368821909662873262003410064374233887360543960148549303818794959198695989815118738968739114993105585299158000259884196090417574384397649949923528815106243552664737606846258479991624572018293976506),
(11269846300,95277863454840117807825131798321658629753004785879239700544501444355247789918901760199422706110598639,702929453186354548467457705547035139913132392815470862454493237857050559719274962906004736933019429054808299660710859877516661627745962405613553541001963715558989856818288203381990445667762147208522992,618648518804390557763616057934214980378311371435148924526338005716691613622590977697613735353028048680486851062136300206589663012290880483118868725954508066834760800964255211071380450092788285757595421)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_9 : Nat.Prime 20705262877291158676826520972925574974701480465597521701357569263442484241632690795255458328697074829619063493436535860130315959931335210027356786658901045302310448835855066773253644300484262100354010870487516442374030971966473710658538341215125864177 :=
  sound u53_10 _ [(777682861324,488074420125349297629037070645431152463325597592510279016857490607928684476438745453176760062848105594832118024445087572326922,5065740237550531455208685072676185637953402302548800870591826741323990736984742169019113133299730179060475223276276108037018296922655552311868712256877377453283882938820506971358542933419428236279092198407771678983581331964050844762300229674884558456,1756755531130125959918891992747828538344681977964332990764328904204026759759302555552468098442767878244152205999725152676003942414087471936967695520070636777013643718328948799428244686604987617849769488783959248632162244611644534259285373571036743377),
(550471063452276,652676109060983046564582369233227505422546810296620773471931718171776589380242250719362865247569534825810986692409043690,5741633218043350528815541763480599977060473570329592016141928665237999853815936979712767868890601281748154656872976350996877368530668295265868161535593718674363455904632889797521635293375709922395094652610592948057523676085272481921388423,9171661787460734060318868714322552387530679645186623153478783681050797660627369152565927675073656355405933328240867953196031405363414983681807389200290987708664282422642272899897002950860825956089424078303354105510656210142652072260754090),
(3703,26754528624576358954309853129096230766358968501941488998171437375765976493731089137665943239273068082406396964144,40316288790380266778609440319262388867523387489877126457211517614828568293059368702849207064236790054696102479230841685311820165833464451269962330384778883865628834088252244522792843429271390945593579114776068188665273673540,18284567580342285750242119847418121694831403844298536561079675617138714334711145910691933584230990286715905066706226095010336407567866623765305579459854373147545645325257208293798824144293177571521820237753515654660213739065)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_8 : Nat.Prime 5303860079189999624727390794637173908656003547059087506355236487890169257216758115109582244137876294477958822022690559764424975009111851598589581896054718259422268134134729331167658373053672658345056889679546785389905433115080013804934166309597806433249937246118006587 :=
  sound u53_9 _ [(976044,185210679271606709892984626377648431856479501868700541700071246786786116626523786786610446849204275135631271242177040471775516059531662,2827303495212341874899082581898869883825106497564018657894980692633313627465809543421456189744475459940853643429037952141937631535044442688137894373390499363268893347688724898076716781997112410328806255322033589930435949549842975197680788945817891286774218322970136900,4917723207527618839521554280613294927522020201460908751711348888458251777616451869833024166963615452331493761700384868458356532719638718631801990164955878680187658399054433827580411416638423474170261323045789210866093716216045896561613421738496756889283949760049331938),
(25538,230444805125825330345836024839833083261264420673433936985119264955353305009014251511622081072193045953183439337863570196238711861407,242190820968186644562871558394836397069198118146167042867374606183417997146324258136172152246134493648291960649794117589977931395354472210970858196893954122004408174153055936354883529746693147853508602354553770439972308339525255942630522901684059514986687439304,2815091509479318007009393252229312801010468617391312268767459457371653979077600446193983990178039315910000752662641929877848813558265783594471550656390246389887549480870896740562393720283392408933447611764373091227386668047003735912792735113953101241825688616598),
(10276732,231949268257438529634645631813854855482774791101510358492366969230584198312155450898134123185062461895345858447059943667213572371,207392572933853068886481496801648255079798848339754241600569874494631105596343363042587178844431144902843014684472681260524319906936339610799588375501045820588821849363043896013795655677158321476960687061539030845420220610510505095176261379976519420976733650,120781105101161966855218809560824261468860389972616639120426557207095950385432113379608306715369325895374917135532038661749620276069395601821740613554382053186799661829492679233670476893514284500291965950859022746500276925010265169691395068444951835342186336)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_7 : Nat.Prime 9407914707261319199596637905941577900313717945119761915890547055739118667871503116840661456102572391488106562494648437710053311090114711163896592952123214369654463732681859404307402639955778192473588157138833523628551062361047652927373048439870455835337632717790755704955668841755767 :=
  sound u53_8 _ [(346645762789,7158874482572235939669355381171361168268926035226851369875854988186418396671424926683219220603600907002151558063979036645532996844467413900856,0,4570977608993314950359927897113261668366806694947581038129767949079372378655869186562275905671085170514026547079918991407156904361993165734269230825462539164695975144335764816515775251135905354524426210969846084978088782402650324806051084327842888459910185547260051035364765653654654),
(5117,12882559951573102409742717658771437342063829228617648848472462673155962385431504121799105575615130517648521629607432506285391091597735457,2041485659015003839331256377523360411586341116468504471749782659866938337309366514823295140693848274963951765485914040148895225874633738688309437295081453976546098144211205055028452144837168930457330635542283323713954284583340781628225334472254132693663996572758943146058,8369562822048715706691165450158558007473997216098473568608689406816172854629901513162155866165843513015653944255113585393758744493111407686369238233794212983188061728387375407380609155381720065375074527995002650925617394145712167594644423910035757162394634042232403361870)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_6 : Nat.Prime 12820978962354735428219769704699254875440444806584902672497468448130409701269642876232354816075295590604845286878575748209836849961332448721616585114180467964174988441453933778854699814763053326426908583875220479373901551049916281395044323129147549878577820075821115380231970254925738531968521913825239 :=
  sound u53_7 _ [(25068404,11983949405567469352063751891690830023168457972627580102930090330196790839131742942607481438885822687124993066603486752684214593509940206757451319715030,5901247310116450620620717577222938222648683397952681601558681136521401044618762732223911972384488264513122164688800598645450883832165270643993477576898496960531758258231185366934663732852073676985968970512118665493905731290087330812929548419256157634318605094275942370456683170159982313307732418260473,11696567109479098309266615385898983272982770949655033543193782576864595850063021902174676901103627812962115940601309248891841079486461311142948134064263136549230975423329035690780662346640647569924039915894730979300699004248672960876371098770878511455277306601772808714452691094733365513339478899100871),
(54362714092,2261474116868651943217162886969381322709455824188167885788734934650860019292871614748756414361712366013710963554446133217220105799603510043044526534,466530281316257732987814099792221142917996911145314446643959910764868521687809663242991733631422967872977546624037889907182849237257956305880357939316152740327174053434431499810790330648263221631865953378935542324014373849460723678767913340809800244131330808569942351158685026149576065146601962,221826622701632586474893815140635402924357081235739432717814699609490648020009668511888556229841823454946047797470423560050484711802014447006386982811048395541536549960771686644012063732806295935143928439289566243452965036997966732532485034761190900349031764358968762642576337588109876307252212)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_5 : Nat.Prime 10652168742370472767193688637051205175662114953272492877758631562914116231533687886625747931623442596709617073556389615095098364814129111196358753225243189668121691723858680778799130314784944707260238653039276602430323519580639999349543617439881029131131969689186749049107977608481651663833657806301195806366088863731 :=
  sound u53_6 _ [(2816323,48513255131106613207138288446016662253336633562529025498315624003988183216569481293731578056921553039021606920784049482802848983443731373806451859767338106781,7085083546519402272992010575389074647444702955516437602755491078834169436575438747869873050701650656068287431950717999596352500439260475927731307902828038651918929499163058200734315701698927766811440053314342462130737390574154285875833131591760951716633895723293683715449495259239652470666012322641631788774755822044,8944966985892585272285856354287623445117337845488862422526637902938196885132561264822027219214670941194119588258039285433974441665514448542217899387272437192121051054180984303669570596060287552981592863886290867540355627111228662434851386698739896541397333552670580552789014941540537089640455692134320574006972108798),
(295008404,228166750926478939935749596319772518402693221316346905688215299934202107605465756988746135249340247863189529553168753591343280814327635227146231114723483459,3452393896424368704424324485031351996658897944467814741056952120111161860282836014377663910844348123445456847513428925792655143099428821780821086868186267861076717941020172152070488371248080469769564771461603623322131780428555515735101955127754945602396721035456399331819989154636093212202569232211207513308649,2634211356448975428165309321592915993718805436137807278771518492756523175078139172292880624222160776219640525314872766011108439416792265245211661437769407469699449225933569022108270991223535135308463234978070407216357884781583243340980676734216242184539095561009026020923446101652870236832720890399367944641623)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_4 : Nat.Prime 116960812791227790983786701234822232828770022186931971797789774560796996222239892995150712289225399711871595467649157973744180045659137640936019110413170222555946538494073325246027152502073197276001503809255006619331367312477336764539078689279568697586535504451988110505415457942504467775133926845337727392510409577358423 :=
  sound u53_5 _ [(4,24588950705137642365096765212509003766614884412301283028719773701490287390854217795302751726964237394100452516223802253888914681154219276007046444590953356384214,46522823912845756152007004921842388070315181989616798167778319019027239654321350347418813619984244934607613154839371524693798712505985146883797436780159506157917913261748473223614171225526241920944391993246207385413401744161496586254526088263140587931677501192653124981558257248551481583836080470841303403037854459317409,54451328506954901357530839015727157274087109755002765805336304572456896134473922737416996759706030425899737711139294404998020862967808600550070210404542762404910429418552386486816189471499464659064849349838285766365221772494856823800793091891045334639277471714036885867768250538647162255477859076723697812449244399490822),
(2745,20965554623779263184923368435875055799612021661200558433972409684417786007168669553988189068387820716166310155951018662784262417168372752926462891842361412300033,21267069054118852194973745065810296076682194356814158417105334055555246507918577011305132818803242017180542227887580001115858723690861799328639779154215589864279590744450101102678986161631711506161713701640369206101679833109619065411138817089222080311567519101483227375942611746690220552185981094160879953086255593482274,3329504167415931185435537134527869015365810588033914489686577620835299924075942438676982183796063494607651405673847964407102538739799346938051719753657448586461750599329765685816950103339929360729157645374598369998156683528895410945047362078074197807756228525528513424905376944868649849157622056483445441683999841823035)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_3 : Nat.Prime 26169587527487284480212694654590394379931087937908525226743226091775498432045442813643339794136192939203886913683663962812660226975766306920286483757155888189355991534511777652409676441335286413474941789894654376940644171540447695071394391411524880595225157042320430550125656915316148808638667004137821229281644158586917359781538011 :=
  sound u53_4 _ [(2500102,19757487522330963863750214971563584050239430865482615487044301088786236918662220066511343314525472477254722787777163639266248356402418460884278916639891735028661817050,13409510994533404905861264406262965908909890428718183304527635821768458352224727736481209781575925014725882585580805851037555435089257928947070861694574255680720758286863141805995403315354559228329498913678267303188989472821861751426626545596704612475094062339761659611376814200678394625736499225490312506985914016635706817361170620,19047791138272698589007738390162478420706099349409557052995900384735613321212057300027607434849144298194464854794844921072188861623498483219412007042418706562931933367050949651499154301080175374683277436809414183352028865913029389566762198769681583903291672918138518749747481351307512578817098157012711362682134897015136574476388906),
(89495,2508616148877607729100753675891618151018865821598055847428424680865083370267695720449976221594669953839579034778921315660116320391098499159320435136501213227987416,7146132999312912353234382583413854181689514335852343817120858154631751792121448917974259085282781739281121593247890895212124965077503848737479772802153330499099532126969635064011565402859180126477462832254494853400352286596575289088049446261474984797057678785621188291333471003884056838780727650425595010048724703526898241249,4007568799348666850348304278235703006940204703872494667986447995175291504315814385400458293077372698887178818681051964556538455981455944487452677548022191927326433356952288898720924851006980301211136530321298616688406991390076403276495957102175379003788570348811567492331635814788670743049526688957241498992993706867288258749)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_2 : Nat.Prime 54861504579223903387766209670768829331777453855624425748940871287180686504965153587436879250990408698660001263655814193017055897268364873566777859964761489505954870958408443520585104091700642404600922399723244732237663623551004309942545093551052748574242620177108339885460362975284313139691361222233856634399207551231425220813608386917717 :=
  sound u53_3 _ [(8189,2043852034385189547896465379933638051670714852387033452536428791272073322998662304931445245498730174470285256715791028604193069585111283960392791669962998815391317733425,25909489376056184257405849335120907397749247554407477484250767235759985982387920544679817661587075832013814347244101203123872800851189873376240953245400686692368930807149509975663200475210508832634204099614165270776093067551367657869971874089148780221423841699721931694013398745902065023951370575079404890462504293369492005118953515162417,22366053014817777983936348086730389369658506310720779804885308480450703399448075997188633452931368826414158483222573810858245509881109306882066793825642053250013597405160217437257940298542600811887344511986569834254709241696831547077427297974702100979295205066204497094545703840540037617519882999991866658044861888063290607372036335759055),
(256,323245076207861655802260975617202796307867863796683782969012730138876803118254708620092281640945129196312341056755178739759261074178519979595318998488540861607777326690,5655526576239374849705995002269756467485325210630843200030011315402267185768906066115561799451821813485072509859964501210398424151600033908584713286266791968985441396253036753680829020905548927622652423540074290979471307923538344457200994950040972639106132557100690328904947209576924090791623816674090351337099451213318201646328383458,3411112373001910975702123905067886372365038894897560530635050576592568607442541737906939099855219903867202165800750525297197641902742690894498993166951406707583737769606453087757948903532138404587790197133434190727094095328068279916256343356022277636882875517926044404032459621284718124330997118140868289390516308928605617719245709665)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem u53_1 : Nat.Prime 199690114491275183872143871818172908477902356288372144699002977814790494625041947566547971047281482070350544512233671896439266849585674093930799243494299112458123395974547409116058610522707782363614880719244244878751527964847495801942975402009128337974356806970491836193961716079199699798200517854579362368274214605423438080012778420023948696953322751862831 :=
  sound u53_2 _ [(11361,56464653950797844018065624810404939308007025594654162304936965576148393420918621690338517689408956287653810208056937356812830289294551794709036432615345889117626141461293218120756,0,74743388910771594488560268030759894376393283960073441555042552029112712036575822468498979436248295821676855727904323311154232791728336272777597045153631211899646778277712570156881233214385760132699690005479558576954989133872878628433210520133067701250463638718006159727613839391073885218046289103345588534085382803862297170476796400509175220696300654174448),
(320385086582553,83778080110877962063234005119777832161172079150306914245918582668584088999397194156569176260894260537301482199857781169672155616924491710049136575051781409841307511368113851344,6061968866613703160739671555922027258187946929514782585343633607672516789265029434001858441644720199655527217043433442450430479854118224069655825210883839822503806816494697488350432415255421434412362613882047346666581767303765638665168873692014017685821825575582073337119633390928676411533160219809955298873040353046767556020482515120534816153253660079,1582882954450804176147186436007468269515097872822537502337423399034081166313994055362041130775821665926982933249441482460274771348986029904413982235079405851776015005187186985213739577047847539147607465402283332189524900232417399366191376735217076768448397139582664139904815369985046151456061556236070928189213520806431490841783699236427083779668091828)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem prime53 : Nat.Prime 3828917101968917228819455998443533196935028552833645694972366277698949786132355588742385192152742960366969198607558029668913861900711035212826252960388217347668431683294834348741063226942112192379966406052257711145893138690476721670588256097910948291128545057810812247427085979642602051685800816711038388305271980032000000000000000000000000000000000000000000000000000000487 :=
  sound u53_1 _ [(158536946,4668097768009022101099534473105838673650633230604180932639643749102629161906130509920510127190661139536327841198384406801644631967582199962528176776149739457954129396210669566444742752458,2034764303781291294300372392934273996195371777427708206920757580504316608931775167699727863160704238356525471687521980230057058830879500322130252204730215975270554765445025381758810816730960549561242563910562636879151285670102331268508167190678135269630954450720565131593643440598899913390478104492421885821649737110104185122483074842821341347921858355418704542873243420413,2089630705881371480919468812379020516789721453676101845246501181121444456606627907443461083395963817526638796324699587653973832222033681128874208490641806432173945678608823414720700504626014815567655152863447917890354606289532361091188452325558258963011990899253139873636526007381919532893920383604818308107121874030447921856178931922118231298333025051238351943972144590380),
(120945276,549925911378609791799822976865076892127411482927436731669342557137141431727693756977834391482090312485667756419150650912767443303384199525047945546578288388699947911169570894657533834,21989900725549341271281209414485301948495015880561312381895115023392700632532499956026201441715994256791490324638490312034803569431576427274680294584124087589179128280356670118280016996873475783076579200593236893311940742954299267501757035934658628781472875133591824404087244082962107843551795660675871233225679348618978329483912517918105795148630403031714284114992,6300513830914679756651653299121902794053242901613128074536470752383249181184968532400073669709539004367151199762614324129420868987907087765715455476898204406414768797185254496093171093451761352791317987706891426155768983896175584843743748011821919811410845241024838331224203922390330184853546555293638788753094050747910385083430919077327004748529566218662551535163)] (by decide +kernel)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem exact53 : a 53 = 487 := by
  apply identify (m := 241) (v := 3828917101968917228819455998443533196935028552833645694972366277698949786132355588742385192152742960366969198607558029668913861900711035212826252960388217347668431683294834348741063226942112192379966406052257711145893138690476721670588256097910948291128545057810812247427085979642602051685800816711038388305271980032000000000000000000000000000000000000000000000000000000000) _ _ _ _ _ _ _ prime53 <;> decide +kernel
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
theorem all (n : ℕ) (hl : 7 ≤ n) (hu : n ≤ 53) : (a n).Prime := by
  interval_cases n
  · rw [exact7]; decide +kernel
  · rw [exact8]; decide +kernel
  · rw [exact9]; decide +kernel
  · rw [exact10]; decide +kernel
  · rw [exact11]; decide +kernel
  · rw [exact12]; decide +kernel
  · rw [exact13]; decide +kernel
  · rw [exact14]; decide +kernel
  · rw [exact15]; decide +kernel
  · rw [exact16]; decide +kernel
  · rw [exact17]; decide +kernel
  · rw [exact18]; decide +kernel
  · rw [exact19]; decide +kernel
  · rw [exact20]; decide +kernel
  · rw [exact21]; decide +kernel
  · rw [exact22]; decide +kernel
  · rw [exact23]; decide +kernel
  · rw [exact24]; decide +kernel
  · rw [exact25]; decide +kernel
  · rw [exact26]; decide +kernel
  · rw [exact27]; decide +kernel
  · rw [exact28]; decide +kernel
  · rw [exact29]; decide +kernel
  · rw [exact30]; decide +kernel
  · rw [exact31]; decide +kernel
  · rw [exact32]; decide +kernel
  · rw [exact33]; decide +kernel
  · rw [exact34]; decide +kernel
  · rw [exact35]; decide +kernel
  · rw [exact36]; decide +kernel
  · rw [exact37]; decide +kernel
  · rw [exact38]; decide +kernel
  · rw [exact39]; decide +kernel
  · rw [exact40]; decide +kernel
  · rw [exact41]; decide +kernel
  · rw [exact42]; decide +kernel
  · rw [exact43]; decide +kernel
  · rw [exact44]; decide +kernel
  · rw [exact45]; decide +kernel
  · rw [exact46]; decide +kernel
  · rw [exact47]; decide +kernel
  · rw [exact48]; decide +kernel
  · rw [exact49]; decide +kernel
  · rw [exact50]; decide +kernel
  · rw [exact51]; decide +kernel
  · rw [exact52]; decide +kernel
  · rw [exact53]; decide +kernel

end Offset

theorem OMA.solution : OMA.R_oeis_a249241_R1_H1_R1.H1 := by
  intro n hl hu _ _
  exact Offset.all n hl hu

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
