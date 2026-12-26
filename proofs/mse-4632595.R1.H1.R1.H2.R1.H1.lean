import OMAReductions.R_mse_4632595_R1_H1_R1_H2_R1
import Mathlib

-- Step mse-4632595.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction mse-4632595.R1.H1.R1.H2.R1
-- Credit: @Falcury
-- H1 := ∀ m : ℕ, 30 ≤ m → m ≤ 330 → 167 ≤ m → m < 3000 → ¬ 2 ∣ m → ¬ 3 ∣ m →     ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (m + n) - Nat.fib n).Prime

/-!
# Prime differences of Fibonacci numbers for 167 ≤ m ≤ 330

For each offset coprime to six we give one index n. PARI/GP 2.17.0 supplied
the elliptic primality certificates. We multiply each initial point by
the cofactor and supply one checked batch inverse per step. Small terminal
primes have Lucas certificates. All numeral checks run in the kernel.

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

namespace FibDiff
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



-- Offset 167, witness 468.
def base167 : Rows := [
  (845954218833605347602391,12,[2,3,5,3119,3410111,2651195265557]),
  (2651195265557,2,[2,2,19,23,24611,61627]),
  (61627,3,[2,3,10271]),
  (10271,7,[2,5,13,79]),
  (24611,13,[2,5,23,107]),
  (3410111,23,[2,5,11,29,1069]),
  (1069,6,[2,2,3,89]),
  (3119,7,[2,1559]),
  (1559,19,[2,19,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf167 : Nat.Prime 845954218833605347602391 :=
  valid_sound base167 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_11 : Nat.Prime 100949052695125681948512489644413 := by
  apply elementary_prime_step 39637955729921030587934202687518 (a := 0) (b := 67999968093472831435651600959566)
    (x := 81641677733687360008101487106206) (y := 28759540507462017527133603671249) (dinv := 69375941792207379531058951165077) leaf167 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_10 : Nat.Prime 1374285800003313565655091393554360238781343151673 := by
  apply elementary_prime_step 938460943022714239341205555694368335469429443241 (a := 0) (b := 957575534595268143197066793835727263827145140887)
    (x := 877208013815147414016838355738350069824227623348) (y := 985037290315196468259413635116184138588774668894) (dinv := 618195864801765963572600049662119136416951370911) stage167_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_9 : Nat.Prime 724309085176946394897121990057910837673592400729488003 := by
  apply elementary_prime_step 147214008475438227115363659723083675566232060311549319 (a := 0) (b := 724309085176946394897121990057910837673592400729488002)
    (x := 597417604405981795585701723883290195239576372162789630) (y := 353333826686413531282094463698092268100024482802238377) (dinv := 134131312069804887943911479640353858828443037172127408) stage167_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_8 : Nat.Prime 1134611535316597732298351365917217091119222844274076355500059781 := by
  apply elementary_prime_step 176929709451830053384004444416373805063094721743086579240168055 (a := 0) (b := 882379454680601296137159911688467309628245047173609006966504660)
    (x := 991207803117323109900227018313358310340312848803223492840398756) (y := 523391701279553957568827721282297128527905221538553035113264917) (dinv := 546294442930213722958465472478660080909255443539370097092621376) stage167_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_7 : Nat.Prime 64672857513046070741006027857280918960196318872880557868387394357 := by
  apply elementary_prime_step 4747114316217964411932245013268074048852495839113908363531263526 (a := 0) (b := 46772115599783034158869965131428096319002844619870463981522872131)
    (x := 41471887004074171245528825263912819676251285387464464476554678520) (y := 11509035051801753605956394227903335342265780000443478732425553782) (dinv := 9925822137424555764014453444271289553049053648266105788738221253) stage167_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_6 : Nat.Prime 54731184562033991209798153186026220024391034154800170970819771226944433201 := by
  apply elementary_prime_step 37239441471313021717789025637413010092991102718836668649194144196324355565 (a := 12188451350765440516930820040871166957816451303183609564851228594846311910) (b := 0)
    (x := 29554553288560995269822740566436281383542544422430656855794327467308588918) (y := 32450311442610419085733877714897567803607785918438873220940129199812240487) (dinv := 35290966249056908803006520057072229703270331151645997827968905805078314588) stage167_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_5 : Nat.Prime 431995610817067408115212081995937821795510211971904417026728458992556944569907997597366078481 := by
  apply elementary_prime_step 421631314497903010641185292798783461367482975084172752572561078152678148567966708987025695274 (a := 1) (b := 0)
    (x := 405197837623461510559887130600693640207497761392040584398858682076512689268082344966404418611) (y := 2272026635423867647398134128761236379020862485350322106589580432764397934364166682400604850) (dinv := 323996708112800556086409061496953366346632658978928312770046344244417708427430998198024558861) stage167_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_4 : Nat.Prime 29314439999601492555514632616467942048220554171279670547239510254609874841949246963688453959200006072465101093 := by
  apply elementary_prime_step 19662909026209927166896955745379049423782142862771737892665579868639747830457180249890898043069079138062886397 (a := 29314439999601492555514632616467942048220554171279670547239510254609874841949246963688453959200006072465101092) (b := 0)
    (x := 24240251692529783171767419995122850408744709456746798681253622743731513106956016489548537810594104469926429527) (y := 5695871657675228721971332934395402706879063646635834938991795698164015992863988613520839659902445950738079191) (dinv := 7328609999900373138878658154116985512055138542819917636809877563652468710487311740922113489800001518116275273) stage167_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_3 : Nat.Prime 87943319998804477666543897849403826144661662513839011637164968958548335738034268235642747806774953845049025051 := by
  apply elementary_prime_step 59510072665092781643212669803363055774479208358092923512904165725384004047907951906924710456576167419883566820 (a := 0) (b := 84621532268077972322070608163444692675206441105385709053067426138785390639364159198592845062297454859348909670)
    (x := 60031458339365711387240873559247070324373566386209868044483185398317621646053874569501043548963407501131171600) (y := 14520115750088145318753573305429451071741686477463870825458246948585018450539416422943691254947189737328268180) (dinv := 60257602065887782583617442754731595457506817221886144035284724907519547598172083090471669259113993383935104769) stage167_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_2 : Nat.Prime 4267713432901983692202042274835868875148141158471579556728925345965435348855290396847178645567978850504813941064861 := by
  apply elementary_prime_step 2563222710082103230697341939793442157784381006023678293209050146711712617694206885202025864112307868466624185821694 (a := 0) (b := 1)
    (x := 2368969183841681427391448878559090121393399115852679955118242063540268861571809877431250343563389814011318316942764) (y := 1011215725096957154710918370894683998858087598200026619258020142775374117065540000340948744691128228733707057715788) (dinv := 1738698065256363726452683889747946578764057509006939819408080696504436623607710902419220929675843235390850124137536) stage167_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_1 : Nat.Prime 1649198108156910970079788408518473824636747076715123317584101085941438199650876167859370298105544787658289708333238202129 := by
  apply elementary_prime_step 952661325748021046521861206889416376372274327205443411669166446941320419522726975584312597494037081098484491642771119268 (a := 1243237942831070210942775257561716791269909302214606351598709676703163074985680639465200555554524058310327352903857114842) (b := 858209610176238191878358325403094320049042114799909169500869240053911131304051704021966894935742895233370114038890188312)
    (x := 49843287813110571964143243057916597480439366660792974755273025543309876464870344696678360792559443588517982962730966935) (y := 901392012069252454726445401288458450596596855754433006348798246294719750839335984276395496053351383069945732548801689124) (dinv := 241053137776653569387928462241792787375114244387347980528363248899172405911545150496946454141222570650961743021722996250) stage167_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage167_0 : Nat.Prime 2278591938635595904112529225028328810158871539683986488926758522981172916504186055130966061886621674852675920937545946529571435151049 := by
  apply elementary_prime_step 351778191979865641743046959953360498211242559218865548000142469815447717649978018182501890834243845457799614195309084684246222101075 (a := 2089701478973420121584581423903191195727873609651836960387350723390733311485560753447449123248135594088162735932235068973849378110290) (b := 102068844708829850677230498748597108744932406326129746187341974048877652442962117580234001338475637091169100893253988590859918971034)
    (x := 1924523696512710317082330918987700493579749634110367929686672139614377261051397001305538715230234847402168429293386415636391038627642) (y := 1110680096007114551142888924635792769028387095158247670765435681390693970505201883715867212760741545013773058015045971640330716626989) (dinv := 904779910561798695903243012072002809453331583649158564474910313012461096528004442539368732534534568176081585563642598071638894568075) stage167_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness167 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (167+n) - Nat.fib n).Prime := by
  refine ⟨468, by decide, by decide, ?_⟩
  rw [show Nat.fib (167+468) - Nat.fib 468 = 2278591938635595904112529225028328810158871539683986488926758522981172916504186055130966061886621674852675920937545946529571435151049 by decide +kernel]
  exact stage167_0

-- Offset 169, witness 108.
def base169 : Rows := [
  (28406779102152536299,2,[2,3,197,659,36468600969721]),
  (36468600969721,11,[2,2,2,3,5,67,4535895643]),
  (4535895643,3,[2,3,23,32868809]),
  (32868809,6,[2,2,2,7,7,191,439]),
  (659,2,[2,7,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf169 : Nat.Prime 28406779102152536299 :=
  valid_sound base169 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage169_4 : Nat.Prime 17470704672423580625949226987 := by
  apply elementary_prime_step 12022101499485915564855407817 (a := 0) (b := 1)
    (x := 13076415413384136611737636362) (y := 12090498489441835844328556467) (dinv := 5176505088125505370651622811) leaf169 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage169_3 : Nat.Prime 3439929337886185640614454195116531 := by
  apply elementary_prime_step 256728759170322926818854767393054 (a := 0) (b := 2557996250001557606317840189012695)
    (x := 1590737112489770741584753908751208) (y := 1675924230911420667392502055069747) (dinv := 2885143461026029053342344943544823) stage169_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage169_2 : Nat.Prime 14394439885976423032834424502987892834336826096797 := by
  apply elementary_prime_step 976776102259926190119077975041639086065749283062 (a := 0) (b := 2105440416456253988872357235092654673993955092997)
    (x := 1089911756820528168772318081715073884182910645452) (y := 8735745416518382561335991923291029263101309724364) (dinv := 3136717289642379412601786258667297200634341259513) stage169_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage169_1 : Nat.Prime 867024472039584821699395413020218166553964457392950182657 := by
  apply elementary_prime_step 518511149093974202682088798026525284241069394237564413321 (a := 619803254827165844916555642198312332845637158014165070796) (b := 0)
    (x := 569682962888042914108241540960411417046052725476044591388) (y := 634563758643867885627523228087622847282076782762226138689) (dinv := 617331058417577965627996671842745181756399054976320851599) stage169_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage169_0 : Nat.Prime 3468097888158339286797581652104954611793142221026131172361 := by
  apply elementary_prime_step 112621143062682345511847677100977125043720278415214429734 (a := 3468097888158339286797581652104954611790793943070571748361) (b := 3468097888158339286797581652103569538391066134520298724361)
    (x := 1401921282354448518664525801825833569153763532703449461653) (y := 692240914048586751773567861436791351292810776112187135069) (dinv := 1883525019355747736803336580210896892455570338041002787035) stage169_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness169 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (169+n) - Nat.fib n).Prime := by
  refine ⟨108, by decide, by decide, ?_⟩
  rw [show Nat.fib (169+108) - Nat.fib 108 = 3468097888158339286797581652104954611793142221026131172361 by decide +kernel]
  exact stage169_0

-- Offset 173, witness 36.
def base173 : Rows := [
  (8943750371806215080833,5,[2,2,2,2,2,2,2,3,3,2293,25419941,133195207]),
  (133195207,3,[2,3,19,337,3467]),
  (3467,2,[2,1733]),
  (1733,2,[2,2,433]),
  (25419941,3,[2,2,5,7,13,13967]),
  (13967,5,[2,6983]),
  (6983,5,[2,3491]),
  (3491,2,[2,5,349]),
  (2293,2,[2,2,3,191])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf173 : Nat.Prime 8943750371806215080833 :=
  valid_sound base173 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage173_2 : Nat.Prime 476666119815742612299759889 := by
  apply elementary_prime_step 429343542253918197527983641 (a := 0) (b := 265586462973178571238762932)
    (x := 297184488668371704677422516) (y := 199083947205167963066042865) (dinv := 307894101076020521965350420) leaf173 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage173_1 : Nat.Prime 1817278141810643216539365481777363 := by
  apply elementary_prime_step 805064070554282021651279570182809 (a := 0) (b := 1817278141810643216539365481777362)
    (x := 806029009980770000801448365269985) (y := 1447919979073355200834801678044671) (dinv := 1346131956896772752992122579094343) stage173_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage173_0 : Nat.Prime 21327100234463183349497947550385773259999757 := by
  apply elementary_prime_step 9510077817570108037186841819174592808350139 (a := 0) (b := 7030691476806517803558706000178247741718007)
    (x := 3776850504841818931471696712879544021334480) (y := 5167095762151646568966304412821499617832970) (dinv := 4670996155661504079355103153932252428929082) stage173_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness173 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (173+n) - Nat.fib n).Prime := by
  refine ⟨36, by decide, by decide, ?_⟩
  rw [show Nat.fib (173+36) - Nat.fib 36 = 21327100234463183349497947550385773259999757 by decide +kernel]
  exact stage173_0

-- Offset 175, witness 89.
def base175 : Rows := [
  (9832223316642805294921993,5,[2,2,2,3,7,61,241,542761,7334777443529]),
  (7334777443529,3,[2,2,2,73,12559550417]),
  (12559550417,5,[2,2,2,2,7,89,787,1601]),
  (1601,3,[2,2,2,2,2,2,5,5]),
  (787,2,[2,3,131]),
  (542761,11,[2,2,2,3,5,4523]),
  (4523,5,[2,7,17,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf175 : Nat.Prime 9832223316642805294921993 :=
  valid_sound base175 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage175_4 : Nat.Prime 47464739339742110132599303073213737 := by
  apply elementary_prime_step 36354921671670365867383995435784025 (a := 0) (b := 293139024752731070955711727415324)
    (x := 25643163722047773080864919059114524) (y := 19814103279596959733315162605470155) (dinv := 21066368377872034802996581278704584) leaf175 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage175_3 : Nat.Prime 195578790702582742995625415722379223198733 := by
  apply elementary_prime_step 131051127281522691100308652325902981017521 (a := 0) (b := 159866822858082469538237983713054226690004)
    (x := 55326074763318913023133789475219682511143) (y := 103203826285986769756377814028792754667016) (dinv := 27368202831523532174447921967413819093828) stage175_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage175_2 : Nat.Prime 7823151628103309719827552395048635915892093 := by
  apply elementary_prime_step 2067210787275651127765243498304406157471008 (a := 7823151628103309719827552395048635915892092) (b := 0)
    (x := 341010409672288321819555826398187338772650) (y := 3443590521674289613253103473156175939158384) (dinv := 1955787907025827429956888098762158978973023) stage175_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage175_1 : Nat.Prime 2584081251739641845341164579517125036275287345553129 := by
  apply elementary_prime_step 2320852128493593087119277530147469424135423530023072 (a := 647203357781491529627130556403831902900544659344929) (b := 0)
    (x := 919328712745014369610485495540961824121668579118125) (y := 562942197989724323596855528196701556921218289715335) (dinv := 484219473489537578928508505778323283343685671552050) stage175_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage175_0 : Nat.Prime 6656593304481317393598839952151746588243573966126279059 := by
  apply elementary_prime_step 6278625857537997035800434662616196754094406082139621806 (a := 6656593304481317393598839952151746588243573966074611184) (b := 6656593304481317393598839952151746588243573790352168309)
    (x := 237394134061539446460193086089402695012943482773001873) (y := 2766177612216632837807249881842490374370597031308712866) (dinv := 1956036454787866519571197838243438401948522782475488830) stage175_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness175 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (175+n) - Nat.fib n).Prime := by
  refine ⟨89, by decide, by decide, ?_⟩
  rw [show Nat.fib (175+89) - Nat.fib 89 = 6656593304481317393598839952151746588243573966126279059 by decide +kernel]
  exact stage175_0

-- Offset 179, witness 129.
def base179 : Rows := [
  (9057521617878367219705897,5,[2,2,2,3,7,157,459725947,746967022943]),
  (746967022943,7,[2,7,7,53,143813443]),
  (143813443,2,[2,3,23968907]),
  (23968907,2,[2,13,29,83,383]),
  (459725947,2,[2,3,76620991]),
  (76620991,3,[2,3,5,89,28697]),
  (28697,3,[2,2,2,17,211])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf179 : Nat.Prime 9057521617878367219705897 :=
  valid_sound base179 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage179_5 : Nat.Prime 552006271161134025116243594088181 := by
  apply elementary_prime_step 66870553221685885984745877117441 (a := 1) (b := 0)
    (x := 140126196110558098071676823799981) (y := 289227277708490982527533676093896) (dinv := 414004703370850518837182695566136) leaf179 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage179_4 : Nat.Prime 975395081141723824048027377571036543 := by
  apply elementary_prime_step 69613776882652531914683096677222618 (a := 0) (b := 254113236859283595642330780761850352)
    (x := 144417039064803910633832480657591282) (y := 645228079551900405206669152810737149) (dinv := 871250454840908485822585930261719365) stage179_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage179_3 : Nat.Prime 94914722802875220852690477006836489211432213409 := by
  apply elementary_prime_step 58380154912665163422404959886020210119340987500 (a := 0) (b := 1)
    (x := 78553788086325664598336086400880181664389126455) (y := 2596803994531238800854680660168478436963671337) (dinv := 80853282387634447393032628561379231550479292904) stage179_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage179_2 : Nat.Prime 1518635564846003533643045241145657141198120010021 := by
  apply elementary_prime_step 1444082289940597340649253238983566849185731528786 (a := 1518635564846003533643045241145657138845260169509) (b := 1518635564846003533643045241144266657501013590309)
    (x := 293082206133722473008140655218735974937934684343) (y := 440762118894900502994266802856257648478973079483) (dinv := 1249878311823098171279587481909974183749075297365) stage179_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage179_1 : Nat.Prime 10148378533177728176107891277818307724379045002393412866457 := by
  apply elementary_prime_step 9232585704334889413727264790603419557118870947522910646244 (a := 10148378533177728176107891277818307724376696724437853442457) (b := 10148378533177728176107891277816922650976968915887580418457)
    (x := 3794386624825162265578586571694471846225509145626982207465) (y := 5369021994725874189254936532962725285582876300738188025749) (dinv := 8695009265415663270616179266323372407570943677195283112191) stage179_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage179_0 : Nat.Prime 10440185009520720572083697583620800653379075912845028268418046667 := by
  apply elementary_prime_step 522223923801359371081713349849741264529194758517018388955064461 (a := 10440185009520720572083697583620800653379075912845028268267518667) (b := 629407744000)
    (x := 9895750333747468722113459695528117462673685098612154523326690049) (y := 6879441038280573221141786920252702060135237146450862802764736316) (dinv := 439078094105780561183922047059322629720146364633292120294940631) stage179_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness179 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (179+n) - Nat.fib n).Prime := by
  refine ⟨129, by decide, by decide, ?_⟩
  rw [show Nat.fib (179+129) - Nat.fib 129 = 10440185009520720572083697583620800653379075912845028268418046667 by decide +kernel]
  exact stage179_0

-- Offset 181, witness 8.
def base181 : Rows := [
  (38454093348939952922353,7,[2,2,2,2,3,151,5039,214883,4899795727]),
  (4899795727,3,[2,3,7,17,97,263,269]),
  (214883,2,[2,107441]),
  (107441,3,[2,2,2,2,5,17,79]),
  (5039,11,[2,11,229])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf181 : Nat.Prime 38454093348939952922353 :=
  valid_sound base181 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage181_2 : Nat.Prime 1483674283682178186183511789 := by
  apply elementary_prime_step 809314470369814887172057385 (a := 0) (b := 314675537050841176061477574)
    (x := 32406314043397988765037411) (y := 160100822426369296733276668) (dinv := 1053006994160765121306572108) leaf181 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage181_1 : Nat.Prime 2340763243879698799598653860773369 := by
  apply elementary_prime_step 1349542794447427378654979778148545 (a := 1) (b := 0)
    (x := 1475204687566340862191843899099605) (y := 1642218113830618063081385531967369) (dinv := 1755572432909774099698990395580027) stage181_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage181_0 : Nat.Prime 1409869790947669143312035591975596518893 := by
  apply elementary_prime_step 1208502122144864653254616714202520505926 (a := 1409869790947669143312035591975596518892) (b := 0)
    (x := 932216503747331084261120298353341341682) (y := 204157447831851975444015185356585076229) (dinv := 352467447736917285828008897993899129723) stage181_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness181 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (181+n) - Nat.fib n).Prime := by
  refine ⟨8, by decide, by decide, ?_⟩
  rw [show Nat.fib (181+8) - Nat.fib 8 = 1409869790947669143312035591975596518893 by decide +kernel]
  exact stage181_0

-- Offset 185, witness 36.
def base185 : Rows := [
  (21997064834936436146843401,7,[2,2,2,3,5,5,347,18523,5703910244914619]),
  (5703910244914619,2,[2,11,259268647496119]),
  (259268647496119,3,[2,3,13,73,45863,992819]),
  (992819,2,[2,23,113,191]),
  (45863,10,[2,23,997]),
  (997,7,[2,2,3,83]),
  (18523,3,[2,3,3,3,7,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf185 : Nat.Prime 21997064834936436146843401 :=
  valid_sound base185 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage185_2 : Nat.Prime 3009000495835788744131504833021 := by
  apply elementary_prime_step 2338259119676261523478459158696 (a := 0) (b := 74594329501237754618461770438)
    (x := 262993203348120329561186474536) (y := 461238665151714927810511889995) (dinv := 2591124384659226281841965744278) leaf185 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage185_1 : Nat.Prime 631065984343667703827598292679117714435117 := by
  apply elementary_prime_step 326946317140564415804073589325951344760554 (a := 109637145979462815474498933014727965757020) (b := 0)
    (x := 407076366444304894796512232416338193240818) (y := 126258104509276046444453647780422173996286) (dinv := 27409286494865703868624733253681991439255) stage185_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage185_0 : Nat.Prime 6867260041627791953052057353082063289305665669 := by
  apply elementary_prime_step 1940123796497503968265495550111816276089394870 (a := 4161384516946746186166678922683792684366105843) (b := 0)
    (x := 1403758728894028474617094463401595655863911182) (y := 6316918375315871462088421490146049572427797821) (dinv := 2757161139643634534804684068941463993417942878) stage185_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness185 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (185+n) - Nat.fib n).Prime := by
  refine ⟨36, by decide, by decide, ?_⟩
  rw [show Nat.fib (185+36) - Nat.fib 36 = 6867260041627791953052057353082063289305665669 by decide +kernel]
  exact stage185_0

-- Offset 187, witness 197.
def base187 : Rows := [
  (186236706295361986096579,3,[2,3,29,2741,116931299,3339459833]),
  (3339459833,3,[2,2,2,10937,38167]),
  (38167,3,[2,3,6361]),
  (6361,19,[2,2,2,3,5,53]),
  (10937,3,[2,2,2,1367]),
  (1367,5,[2,683]),
  (683,5,[2,11,31]),
  (116931299,2,[2,11,593,8963]),
  (8963,2,[2,4481]),
  (4481,3,[2,2,2,2,2,2,2,5,7]),
  (593,3,[2,2,2,2,37]),
  (2741,2,[2,2,5,137])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf187 : Nat.Prime 186236706295361986096579 :=
  valid_sound base187 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_6 : Nat.Prime 76022705153589418188828027916003507 := by
  apply elementary_prime_step 55010589947184549086350166489819795 (a := 0) (b := 76022705153589418188828027916003506)
    (x := 22303741361405902966425533796648756) (y := 55981830885043623638263673607079622) (dinv := 56313114928584754213946687345187783) leaf187 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_5 : Nat.Prime 11816234225537809107193826465802897902976259 := by
  apply elementary_prime_step 3469167734166439062399112534504886781486428 (a := 0) (b := 3055060303155719100125880012656212648248277)
    (x := 1972842842258024668022909316706473623953458) (y := 8226324423286274608861153239783354929517784) (dinv := 5042173349821603964337771745701853584397465) stage187_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_4 : Nat.Prime 1772825069560114113779613857294233077245069997307 := by
  apply elementary_prime_step 536073241377627758682697549644080318503458012377 (a := 0) (b := 1227498154771702970559794666439244758248439465968)
    (x := 1675534773883502945920929137199575131620267172457) (y := 1731525392828676669448329535717504855707225521764) (dinv := 592514654637991369198557938251956352450840941681) stage187_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_3 : Nat.Prime 7578617300019278101418717667929978109998551184066159368867 := by
  apply elementary_prime_step 4666208578258812294562822434231569900782477156659059821938 (a := 0) (b := 3156282474408047514886472045937488175625491512251961363845)
    (x := 3684339703901817997289113297580138727849347486218959276848) (y := 2307509563810181436505479770022423267306872748834322377215) (dinv := 6602859647430490718077706284911694125842182074855243691472) stage187_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_2 : Nat.Prime 11758232319597209993629241880510948820326898370768076838554515623 := by
  apply elementary_prime_step 2624305726864681217816749210707064506803024095858772800864842173 (a := 0) (b := 505348757677808246448571443423772834504283301720284236616485236)
    (x := 5700390513445220766966565733204667826458669630457234780971117330) (y := 8978855446521034066652447441674817716983090450442068270510432610) (dinv := 6860811292043394633328395700563148776448808874747121431043522674) stage187_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_1 : Nat.Prime 42177159205523333342305700034271773512670125824940011749555685060905397251511 := by
  apply elementary_prime_step 28649349813247712055113227528169830266071093487590542053554828386516212841565 (a := 0) (b := 41223954460858457148322070638785592168250451108067521321633517308240893484613)
    (x := 29736204395423442513975884707803191884239996476487855414291456808328894511904) (y := 1733595321967640599758025078671984402651083477949996923863883259678346199202) (dinv := 21405555270906349997917298600111330810956052257374800574822120535903857114835) stage187_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage187_0 : Nat.Prime 79757008057644623350300078764807923712442905233686362932271501013004127872831611 := by
  apply elementary_prime_step 33589347924632175982884910806138967811470521006237839971778995023662554624972283 (a := 0) (b := 71902079830719362615774825951191408513186652923032552953424128664619419298779977)
    (x := 27091940039153808349423809178754564925014160863080369857261111137592377341014519) (y := 78221883036543832676831139692491829717276814712292806221475496417825554974922072) (dinv := 11438302865623365404005621363349795512981498681194445926709800582474642811116469) stage187_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness187 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (187+n) - Nat.fib n).Prime := by
  refine ⟨197, by decide, by decide, ?_⟩
  rw [show Nat.fib (187+197) - Nat.fib 197 = 79757008057644623350300078764807923712442905233686362932271501013004127872831611 by decide +kernel]
  exact stage187_0

-- Offset 191, witness 640.
def base191 : Rows := [
  (3542906611934948649235783,3,[2,3,7,41,6827,301367666159776253]),
  (301367666159776253,2,[2,2,75341916539944063]),
  (75341916539944063,3,[2,3,1423,8824305052699]),
  (8824305052699,10,[2,3,37,47,1129,749093]),
  (749093,2,[2,2,187273]),
  (187273,5,[2,2,2,3,3,3,3,17,17]),
  (1129,11,[2,2,2,3,47]),
  (1423,3,[2,3,3,79]),
  (6827,2,[2,3413]),
  (3413,2,[2,2,853]),
  (853,2,[2,2,3,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf191 : Nat.Prime 3542906611934948649235783 :=
  valid_sound base191 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_21 : Nat.Prime 2667189519835849180221809207197174903 := by
  apply elementary_prime_step 1238120471793298874487870109939678044 (a := 0) (b := 1758211324066742980344356564221602715)
    (x := 1514511658687670198560297819800044456) (y := 1776484038035648540460113335636954927) (dinv := 2224345013803182635437313341257328496) leaf191 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_20 : Nat.Prime 235023804280156791815498619408094511050861535953 := by
  apply elementary_prime_step 6855627208235214925142841172165112799860034121 (a := 0) (b := 213903927447379024599022700695186788781021370196)
    (x := 74592258874004553148039012801403580417283813755) (y := 223382407447900620302693941679113837605854055604) (dinv := 231780736558904923897004783615374773520214423491) stage191_21 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_19 : Nat.Prime 705071412840470375446495090785757283055001480079 := by
  apply elementary_prime_step 261761962827222744378499046591507135376059920169 (a := 705071412840470375446495090785757283051610385295) (b := 705071412840470375446495090785757205068864367503)
    (x := 109535550638199923890178104381033084074281456839) (y := 462092784105536550751604308815520145530082872629) (dinv := 663000495547225022159032505808756473595967299266) stage191_20 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_18 : Nat.Prime 4523738184784457928864712620664690523405907753265387 := by
  apply elementary_prime_step 989048638780638789280908700859578885640184413174530 (a := 4523738184784457928864712620664690523405907701597512) (b := 4523738184784457928864712620664690523405731979154637)
    (x := 3668541018351724630057200203639187187013867314152134) (y := 712660920978727337483576818424974134864207768583739) (dinv := 3832115630754040566604158183668211239777790403424589) stage191_19 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_17 : Nat.Prime 9738820731393405755547366880548808301721963665752877809682411257 := by
  apply elementary_prime_step 3526035848685920929496956923903923185568136838566952882631677684 (a := 0) (b := 1)
    (x := 8735073125754508487105436732037478684415817149926751454561630820) (y := 3526157472026898770584115800440063750569355029890767526338584112) (dinv := 6131850090136588809048342109975175597380495641399960102392629310) stage191_18 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_16 : Nat.Prime 19477641462786811511094733761097567175541949479440614789565940481 := by
  apply elementary_prime_step 15001173641392487260467477016185365259040038846808687184693717240 (a := 6806287170147939079044134027300634162550020134986786413940447940) (b := 0)
    (x := 11703292833521223336620814963377720817461990090607539295484133525) (y := 11181134705881497793740429170148435660500842387375608155342081779) (dinv := 17757270193062883228764974664144031159673655938081796569664629961) stage191_17 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_15 : Nat.Prime 5568988814115616786817672992771733255811651566503835783488997923156637 := by
  apply elementary_prime_step 928676952964349284442706070513833935584689978949804810330174336882231 (a := 206777679108328028700194019213312000) (b := 702946684053861934963282614843518924504019353703243268902746054464377)
    (x := 4930552180988485562854694453809718271910120682952252613286964853275338) (y := 5273589922964599552984858616931415502175551842055640171160711455086881) (dinv := 1352540046569523434950531375172346680309584090830780922957745218841687) stage191_16 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_14 : Nat.Prime 6959248714584026381438039599783261608864790297187018352490565250461682228517226317638169 := by
  apply elementary_prime_step 5981038477214990438669655571792938665957739664467109760064322767196085673372766671333925 (a := 2299303583240438905198417492933109444105181284590637287912151027306399707128162086353032) (b := 0)
    (x := 5487764445450925813029784178877677569485683231145004134641120506375607329643706737173585) (y := 2555588576692101485982540683850308112308913647404403733651741220366989283229997527186768) (dinv := 6384422818773916655138435226549984247838494976039359030512527493635082301735185796049911) stage191_15 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_13 : Nat.Prime 78862784051309497428645524102030702562369339425354290246575483616177496855355536551932916847113 := by
  apply elementary_prime_step 31502269232982654274208094394050062927429188313231813809204240912717676587005111651314795145797 (a := 0) (b := 25029620537282413306666880845420778181128043595825454649027219627055299140175308248995388061314)
    (x := 12014075666220903903917694458810232639874608025861068131604263471897401312664340556561444826929) (y := 9455665473761236881703199743242096787924407315083631800805967857009393378562209611215866360534) (dinv := 45741024184085141847644543779655576756287414133205486988679035727644518596201039052832161568902) stage191_14 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_12 : Nat.Prime 57016452201767894379454426951858463430649472125761213685650532175961066163013212932313027929175598101 := by
  apply elementary_prime_step 16035167454820819250596222487194013567724232278360935295435395511782313558335388874674453170076963718 (a := 0) (b := 44705329975288537611592419007542481155143149329878373747529765513989666051092023885898446118720255073)
    (x := 6411969074576161764673208033094198191990744963462688939759101584140305167007471997378692218143668592) (y := 1760419407925265797234595444835634070950922285900611661183265353961812387620448506649128963329475179) (dinv := 24648120977397025210565773317087703275941658492756386033864435361609106876130588716783662786161070118) stage191_13 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_11 : Nat.Prime 74997973622725814761133026055524881959827610716813783392703308948206430971647279196313374762005973195400746249 := by
  apply elementary_prime_step 46987007656142111881436251065112963341789684802689076229737444899051064944100923592944004956758461057707783055 (a := 4525471421316248555961893797930923942675908241553139407785042017766990099357629749398816662419875035607768404) (b := 0)
    (x := 1864107444240936030492784130177161981871199627705380593869785032338615909376001616199334885531697443801494169) (y := 29191654711059068240833197499102719354773739289189326575000642283557084666384022273455964044549610093831552964) (dinv := 1131367855329062138990473449482730985668977060388284851946260504441747524839407437349704165604968758901942101) stage191_12 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_10 : Nat.Prime 283365443722533927718507001409798105707872340192223252302892870685589212271527342377154162545709783509135757946846353 := by
  apply elementary_prime_step 53874967059305356309696568056738895436120628841022307400363686071553363358756399384190991809854200418036428668592146 (a := 238061282830785885277457212784744521472888863162398557711099987618186109551885981568455353296095487203545240099218646) (b := 258559300645311722157182303384185602679326843581729179775710154462253653780196956295677938995455556350459052426499378)
    (x := 12808076000548503485508402066150124778544844008234892903527315490296347321651733780904995819834706636010517823958293) (y := 139057032732411502805620281538140033040372688018746436007729651561748443820054172366834517296398313959830808422106596) (dinv := 6161731536250836829931673659921015777396268905904090971293381861885630440034482266859783082091033357293319150349908) stage191_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_9 : Nat.Prime 6829957290044235259799174254980363741876847015653157050256622207179784011517408864295780136111496928026835236577883019443 := by
  apply elementary_prime_step 1984595547748469011810407571361680349221519659389782478142196533544621596281234573833463400822003817635015567714782879075 (a := 0) (b := 4407957143705808612398856875160289088787048566976461009136947001295791737356913456741502562511173932121710551029048768070)
    (x := 1699632085981108802353942659304145089972550057385834993744119518839571125810401019097799116462909878917154055665631853973) (y := 6506188208226485980068870602347971910087749826120761371950008898111675105954339434228283101693088961136686748569754736493) (dinv := 995746969051141225903339173269482946504504449467067745386654732029552840531503803197127716388737188293025783414941292690) stage191_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_8 : Nat.Prime 40398443363179862878358789439543139723398445465566161863541257689700379403147890598668207124503454850629526024463222146258549208425256806321 := by
  apply elementary_prime_step 37935731853909903252728918033527490392309697189162525241345344788637001959878232011883172547512760555934799359927897994238698628142336682081 (a := 19500859943086858015267930640972069020729475757209569758957156353474722178579391325935467768208123332689785324257319425632920248762787960677) (b := 11981218168906840727924525687911025994074805542300748950104149168949988104487573611330439785010356370210342561017103076204271014900817722982)
    (x := 158484568959619041702605404833076981416004904785830679437046547027515393569834263122303083751145025307591103861763703897848298343625547754) (y := 37186490650464313900973568868664245643740300899308755229635278758541006852182246857649812055381662828319474622729010209626989552556023387764) (dinv := 35169436652335443510511251633832719221930868702762351724687959825215198323868447582242497219802172541233405925730277761470748782276949698584) stage191_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_7 : Nat.Prime 809162237280545590716602507430906898815398099390376061692274162546161337251734832327632365255304914474346591560063453546268894125772380967415664789 := by
  apply elementary_prime_step 307459723332214677813968955915346343595221789935036557590272646335123956249116113761574373110330228099222507270312339127748465316300842562456890638 (a := 1) (b := 0)
    (x := 797205212537427858263474497356460934270978399279853627952130063641272420838870297732070959267180570072117290426481739993284424537751075087005615288) (y := 787714143809631278022028613677555403508394168566427134971903859164998628881725136142332017721809465119804506782520222585038818685210987064074190306) (dinv := 606871677960409193037451880573180174111548574542782046269205621909621002938801124245724273941478685855759943670047590159701670594329285725561748592) stage191_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_6 : Nat.Prime 13806188261045547765578064160998541121423538560782798846437570058191269692462604262640249097347231407323374115361323827463729093980825753736740206626235797 := by
  apply elementary_prime_step 11941440964153173096300834535912580546405282199007332381004936087229828627350039751086176910420071226734137312931759114558552241235639021457361224722995564 (a := 1) (b := 0)
    (x := 6444715485154140207712392264592052405399231062871762614883294990253132379159693241084698039044604966135332205804367098500973262353849925538201685876636336) (y := 2976326455198719000198321925312093353209927651356830361499952734326262756132304510588867594550498522942985287275114445282810125287205338551551376307876566) (dinv := 10354641195784160824183548120748905841067653920587099134828177543643452269346953196980186823010423555492530586520992870597796820485619315302555154969676848) stage191_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_5 : Nat.Prime 466593248160882280008087977481898645812573838023287430674261795808129240962981551700228143156538906915272458449962435978579716106949830043535046964565663064275191 := by
  apply elementary_prime_step 101759229564357335414069286550783677844126303115527493905946410748684883366227051424642517934131002245919207021508634485675177304345647357187967017088507731742974 (a := 322279271606224043679019507297797292973730221485724820474625195356507770053443515916604602834437242105249769296441554185102318698909752575672867806051637314412589) (b := 229242085476553575299297471052006009337718642397822786599316611076944216210461864481229677440417126235946653499801972667344944568412373273255759992752905180942449)
    (x := 403791965712717215855432771204589708272029025178109996410544728381886126467624005019525992887860643102192982819819056137426491363116790803917073925396758783989005) (y := 80184812972270655297096569752087326488352507212487443175007133945434692390352004473493654587178434718344658081863784947244183920524210523554613285309805034925961) (dinv := 161232194703143436765709206885810289126166183072706494273984963700482819658505965241769274925326612920182658605961968065101505569478427894559728678138710236625834) stage191_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_4 : Nat.Prime 74654919705741164801294076397103783330011814083725988907881887329300678554077048287053642629757366920573572249066005616615002242010546899427570502423419665534942923 := by
  apply elementary_prime_step 44926472778698545700771864347757863853209631760377153941980976299334509255563540444044194454070836720330932137029265679819243832908155330718469285663199750531411290 (a := 35108998717510730107060576233179656160329442839219423848636694026891755057606663792557961865242980304849326905847257546229720222541034359922162704704446906360547392) (b := 48785172245178170941385336247731910330597012287171414244145408703902029004230579359781067079315030071169337625206936064838338135869916867662501246225773606724866265)
    (x := 41163079338935802017977132576244730720965908408503681882154537988673597148166166781455773735001160161418729902213755203281350831161985543731030332682870709944659437) (y := 40187776035343833142762183927946647734297878333223237936880818947822655994696299477163423640138605703678486853369633415964275446941532365087162977711241456846970607) (dinv := 33077301816804110110274824039658542179849955258851253675296282448935396698924978073615504466818482867212143779904604059112919915168376884296381461144071956564797460) stage191_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_3 : Nat.Prime 373274598528705824006470381985518916650059070418629944539409436646503392770385241433850202378694531776736069917189681278880584517685928644964193643168653378587066601 := by
  apply elementary_prime_step 53843221683992693887795387624683197949512275988631566165660533789378945226950872212172194091024530403839464656563120337800455464797818428026895124546409979946016751 (a := 99030931515085672868299958913507782659271695339104133554807498532670007113591201030007810864247898380951684649972938553941941172224535447697530364410654406464958754) (b := 369268778928116255162857528960557048554721019925430416795509377435561451888260001574359929667915020005078329012269097342939032598191639291186384546227776999706927394)
    (x := 44136570404239333013062090524405365128426347756923046024560380374677628889619502678229700324606627747274883786037845248676257655686367508090060633133272290917433217) (y := 340791091248816894712591054224141925508679099397989392135943929896179863972005828715947975947003394068140744138003710935827229365655185047946847556418663584395981317) (dinv := 341406445837044098325944183809013667341966393150331476626701381100013613711641629204769843897694985933128479427430223424856728856678308546028817077322272794494980546) stage191_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_2 : Nat.Prime 29861967882296465920517630558841513332004725633490395563152754931720271421630819314403323423935812301059660085439970301990348989050227245922407500154780848295570223417 := by
  apply elementary_prime_step 25147343225722316554502103190648640163547650465416489814576967686136741855222937373579731532603279478046730270412469736234818185260510890748137058314179748423770843220 (a := 1) (b := 0)
    (x := 29281609445992678986450724544245350675220359926539353922043379474383229947599057574560122428730005917590806882076015573959291841429656559588571655912536194346837262421) (y := 11713235032219605539428889565571380181009892164480230251026538181104084578936572482016985137037718134095506850050803629901345867330076990653620705623206313756103114283) (dinv := 22396475911722349440388222919131134999003544225117796672364566198790203566223114485802492567951859225794745064079977726492761741787670434441805625116085636221677667563) stage191_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_1 : Nat.Prime 59723935764592931841035261117683026664009451266980791126305509863440542843261638628688138105912523167257987153111799465886737715706312506473803847672845428172880555673 := by
  apply elementary_prime_step 31476648701781576291625358074780111043923273546381653368920846542015227495441508416539511124072880393711482268912046626427256391436962784615559752487693723755873948134 (a := 18546414136156648144687934509192301809123574970496535166913674986434938231146907165021636603634982607146255218181497148409838421932517077647957649650826585715271605331) (b := 48936784712470523488997306965327322723197376691155896672613401161422974869207467755582806606968478598202113376520870399425793246723647968259749461624837002298770546425)
    (x := 890533503284556597142059552667278994668207616061509384444316094851605408636911739308548569827921006684668724427378401098926381872524814061332961432876306990527076632) (y := 12971956716309872670151591427000973944402620594065396635195310189421590719042871262712699835005651255643896129933516541166266016719874646804871217204744330559740171621) (dinv := 53633329578279248086068049699238703251321212654616762287424633674563427584876605255083158301000669124964664278564523534178936437205658859531906154907227569803044259918) stage191_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage191_0 : Nat.Prime 208566256206910027973171789887861370591307213449914843309132564990830887382038683093223232699444519214550596518932378181823306966200577927928264849731610922797308827875363239 := by
  apply elementary_prime_step 47818498255101987490089920661996394444930786714912035915610300921840352136913459066914694915088889423954245998346815726136212546565028733932084529463018534711664678886951308 (a := 208566256206910027973171789887861370591307213449914843309132564990830887382038683093223232699444519214550596518932378181823306966200577927721487170623282894097114808662051239) (b := 36191251243309190333816863458093815778056469479424000)
    (x := 22682394884617348382023108304001747281157058164327250598947648261746173487772836469090390823531323167845686846631324733861356540469858450278880017046316864215571345974239965) (y := 67465518915113704145917152839861859444950833666914165757251547800810845748448863356695594933364094813009159063837421363238046054797753176717685030693562828092511068594748530) (dinv := 122719134686869604256209438192166088368984663750921178298043433891156072359141260903952234908458747968747420551484867987147045301665314682628753177083611668173651254039027163) stage191_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness191 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (191+n) - Nat.fib n).Prime := by
  refine ⟨640, by decide, by decide, ?_⟩
  rw [show Nat.fib (191+640) - Nat.fib 640 = 208566256206910027973171789887861370591307213449914843309132564990830887382038683093223232699444519214550596518932378181823306966200577927928264849731610922797308827875363239 by decide +kernel]
  exact stage191_0

-- Offset 193, witness 24.
def base193 : Rows := [
  (8160464890909141,2,[2,2,3,5,136007748181819]),
  (136007748181819,3,[2,3,3,3,151,16679880817]),
  (16679880817,5,[2,2,2,2,3,19,19,19,29,1747]),
  (1747,2,[2,3,3,97])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf193 : Nat.Prime 8160464890909141 :=
  valid_sound base193 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage193_5 : Nat.Prime 40154480708872346229142879 := by
  apply elementary_prime_step 4470726634406038613331771 (a := 0) (b := 18700216341146813510881846)
    (x := 14206239631290855863615363) (y := 20303136765260939446093814) (dinv := 20706473304403063762607201) leaf193 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage193_4 : Nat.Prime 2088032996861412822048863611 := by
  apply elementary_prime_step 964933277361569203421893883 (a := 0) (b := 2088032996861412822048863610)
    (x := 1207779738764633912339145961) (y := 1655483179524587287853037464) (dinv := 618676443514492688014478107) stage193_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage193_3 : Nat.Prime 470222372610029731264034011308380948213 := by
  apply elementary_prime_step 1407068140772189798701975405811555829 (a := 2348277955559424000) (b := 140185480089994367319803951101506179256)
    (x := 98140233544224713709004340718927385539) (y := 441006476444810277453737907739976990489) (dinv := 298736876593276484443211285694615309522) stage193_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage193_2 : Nat.Prime 76646246735434846195929674688136869876097 := by
  apply elementary_prime_step 71308175674451533416547965712765898884576 (a := 20087833322988463021695822077775921849157) (b := 35508848364834081386183454396392679297056)
    (x := 75836528017275917936163566086770788382517) (y := 34117389267765380584842841732698992006672) (dinv := 10013533376508704873643736476006469328143) stage193_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage193_1 : Nat.Prime 250479934331401077368300431943349419135434153 := by
  apply elementary_prime_step 162220548825026697157346590966348259335629317 (a := 0) (b := 103704529128425052244947329937810340975934656)
    (x := 245646056031367462393016226579820956363970593) (y := 11939007200302930243497253157646642825280788) (dinv := 191622066176948473428362883516826095607865906) stage193_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage193_0 : Nat.Prime 1001919737325604309473206237898433933302434929 := by
  apply elementary_prime_step 698260602928942243899707939972157615267903994 (a := 0) (b := 28774541806501237206084698479091728410653026)
    (x := 952979889438050332835234296152625249330727772) (y := 740919906731885022025800570231649165189200439) (dinv := 830552351677619899565074140647750501722578795) stage193_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness193 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (193+n) - Nat.fib n).Prime := by
  refine ⟨24, by decide, by decide, ?_⟩
  rw [show Nat.fib (193+24) - Nat.fib 24 = 1001919737325604309473206237898433933302434929 by decide +kernel]
  exact stage193_0

-- Offset 197, witness 91.
def base197 : Rows := [
  (417214472634073,5,[2,2,2,3,3,3,1375211,1404547]),
  (1404547,3,[2,3,11,13,1637]),
  (1637,2,[2,2,409]),
  (1375211,6,[2,5,113,1217]),
  (1217,3,[2,2,2,2,2,2,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf197 : Nat.Prime 417214472634073 :=
  valid_sound base197 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_6 : Nat.Prime 92439986206167830289435121 := by
  apply elementary_prime_step 41341327535271126751216952 (a := 0) (b := 5204229314413915770208302)
    (x := 78638284680334895448320368) (y := 66219316167108850315198896) (dinv := 13067523249193256461277688) leaf197 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_5 : Nat.Prime 79973252346445403468539905356059 := by
  apply elementary_prime_step 65118481035571544112783147067253 (a := 0) (b := 50316035879632440239193652297063)
    (x := 22418245815108855836169934609935) (y := 19087012630624810954327297054131) (dinv := 79643809173037566762816056971143) stage197_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_4 : Nat.Prime 77765167795990351240065023493303096316969051 := by
  apply elementary_prime_step 66720753915085746520383970961073028107463763 (a := 0) (b := 75044195291447680373214320478446070372749895)
    (x := 352905026826435588427139495380502206511564) (y := 21669045328581000140082020357839128575987715) (dinv := 45027093584577579624197365792398197596819744) stage197_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_3 : Nat.Prime 110659833773694269814611900698728386469186211621 := by
  apply elementary_prime_step 68459184822350949522329936506336839582319293387 (a := 0) (b := 22111756709201872334758383318174579021555066339)
    (x := 9260398924993885957332399881764573238460875616) (y := 96629722123975195656243196486240614638919402535) (dinv := 73545140209194565310869856424085643219081988692) stage197_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_2 : Nat.Prime 5201012187363630681286763536495146383949554566829 := by
  apply elementary_prime_step 3500320855729898249832899809352048824198644862792 (a := 65001711982057095168000) (b := 4045661753730992746399877725615935374781555823531)
    (x := 1821530738866592041089562569064897669583089968158) (y := 189589294184245381165082353593241215598227078230) (dinv := 1933055838542601718663747124880562728732107925469) stage197_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_1 : Nat.Prime 56347766037897574801060795691324730998390610743061649 := by
  apply elementary_prime_step 9913713670020369900534479488125441588218527408027986 (a := 6468549308372445659076757363535918574072056642795463) (b := 0)
    (x := 12233770126112968339613212456865320042267850608118417) (y := 45888635713816559664709556437422686341453011600264132) (dinv := 37729336924940243394083254803861840398611009420206243) stage197_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage197_0 : Nat.Prime 690168906931029935139391829792095612517944289917187717785147 := by
  apply elementary_prime_step 144541948026942946562358116746232178302179319572991943990039 (a := 181092485445385232960776306828570456273022656952457379677803) (b := 516259442558747702294832468470241208979491496033056571744400)
    (x := 465184067423676643515891169668386867830957749113555037823826) (y := 515713318100128258116246107921258128505498230187959537001192) (dinv := 442451906270483727656748222973587237489595282288270014331173) stage197_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness197 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (197+n) - Nat.fib n).Prime := by
  refine ⟨91, by decide, by decide, ?_⟩
  rw [show Nat.fib (197+91) - Nat.fib 91 = 690168906931029935139391829792095612517944289917187717785147 by decide +kernel]
  exact stage197_0

-- Offset 199, witness 11.
def base199 : Rows := [
  (504522688127624239259573,2,[2,2,313351,402522002584660843]),
  (402522002584660843,3,[2,3,13,17,17,181981,98123071]),
  (98123071,6,[2,3,5,3270769]),
  (3270769,7,[2,2,2,2,3,68141]),
  (68141,3,[2,2,5,3407]),
  (3407,5,[2,13,131]),
  (181981,2,[2,2,3,3,3,5,337]),
  (313351,12,[2,3,5,5,2089]),
  (2089,7,[2,2,2,3,3,29])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf199 : Nat.Prime 504522688127624239259573 :=
  valid_sound base199 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage199_1 : Nat.Prime 1431491063271049697762135325272717 := by
  apply elementary_prime_step 449595517149362411773085949535943 (a := 603178084646117656232620701826827) (b := 0)
    (x := 1394238421241529667753200255128018) (y := 1108862581685041646125926891949245) (dinv := 508667286979291838498689006774886) leaf199 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage199_0 : Nat.Prime 34507973060837282187130139035400899082304191 := by
  apply elementary_prime_step 5912312212434213150046826725569784780137689 (a := 34507973060837282187130139035398546222463679) (b := 1390483697106419712)
    (x := 10463914392757118374715903832455681372005451) (y := 11626004675952830585133633058670172756516824) (dinv := 28537261238385944608203566114295047472741920) stage199_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness199 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (199+n) - Nat.fib n).Prime := by
  refine ⟨11, by decide, by decide, ?_⟩
  rw [show Nat.fib (199+11) - Nat.fib 11 = 34507973060837282187130139035400899082304191 by decide +kernel]
  exact stage199_0

-- Offset 203, witness 76.
def base203 : Rows := [
  (6334755008453251,7,[2,3,5,5,5,8446340011271]),
  (8446340011271,7,[2,5,7,43,71,39522437]),
  (39522437,2,[2,2,79,181,691]),
  (691,3,[2,3,5,23])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf203 : Nat.Prime 6334755008453251 :=
  valid_sound base203 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage203_5 : Nat.Prime 41007084320633560038447845761 := by
  apply elementary_prime_step 18611162886873389878193323999 (a := 0) (b := 1)
    (x := 33458284921454481700241943917) (y := 4788031442824417616561307309) (dinv := 12150247206113647418799361707) leaf203 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage203_4 : Nat.Prime 60597644755635754794408108000546997 := by
  apply elementary_prime_step 10417723245727988406849699585059867 (a := 60597644755635754794408108000546996) (b := 0)
    (x := 27308380296603581340310941103961553) (y := 24371865272019615382511554850068) (dinv := 15149411188908938698602027000136749) stage203_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage203_3 : Nat.Prime 14328298498437688112928295499348703959932171 := by
  apply elementary_prime_step 10494860941740639373824342785627902168059776 (a := 0) (b := 7792597636002071382170835038658623942132025)
    (x := 2660887322919301037923457820388489464368063) (y := 3336382106112034993312217269980777929252519) (dinv := 2779696789806961342265480026487079624266706) stage203_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage203_2 : Nat.Prime 6934896473243841046657179980140072674202578131 := by
  apply elementary_prime_step 249632984337393563268527996493016774722872265 (a := 6934896473243841046657179980140070321342737619) (b := 1390483697106419712)
    (x := 4306920910721212746500847041379264875897846062) (y := 6838362409470754335370556519964557447509110422) (dinv := 6922988817471029851817564333855708920408754833) stage203_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage203_1 : Nat.Prime 1679230284355513911202310791379861538981852361371738751 := by
  apply elementary_prime_step 478855706068912685176985109359750921186727620298254540 (a := 1666276426442490527166449794271579685193642554790421277) (b := 1011087484745596029039050447557077380477395665626152114)
    (x := 918916009087126772976882153035186560795453577742487834) (y := 415229057368540557195258286720761345864639255638622788) (dinv := 282234336359470107928298821955181214663823150059795434) stage203_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage203_0 : Nat.Prime 9079598147510263717870894449029933369491128370059823359439 := by
  apply elementary_prime_step 1399341619622021958746412116094043665781971674769339362279 (a := 0) (b := 6427900118794376693485614644615499584669875957545489633965)
    (x := 6569230686048980118470517696201293312777144196794960535912) (y := 8964100572079807658795833476636265456636270878938289410763) (dinv := 3275877602014454101125569399976996315449542448643783903408) stage203_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness203 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (203+n) - Nat.fib n).Prime := by
  refine ⟨76, by decide, by decide, ?_⟩
  rw [show Nat.fib (203+76) - Nat.fib 76 = 9079598147510263717870894449029933369491128370059823359439 by decide +kernel]
  exact stage203_0

-- Offset 205, witness 72.
def base205 : Rows := [
  (3914946177464522561,3,[2,2,2,2,2,2,5,19,83,14771,525211499]),
  (525211499,2,[2,7,7,17,367,859]),
  (859,2,[2,3,11,13]),
  (14771,2,[2,5,7,211])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf205 : Nat.Prime 3914946177464522561 :=
  valid_sound base205 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage205_4 : Nat.Prime 44965944289867034723217419 := by
  apply elementary_prime_step 970990599456218632084762 (a := 44965944289867034671549544) (b := 44965944289866858949106669)
    (x := 36835756051260433052373970) (y := 43629620651351403485789846) (dinv := 32186002691573327008067410) leaf205 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage205_3 : Nat.Prime 132469671877948999858146887843 := by
  apply elementary_prime_step 52878559496782722916437636270 (a := 132469671877948999857996359843) (b := 132469671877948999228739143843)
    (x := 53655289342853859316138748038) (y := 31226527837690189126401554603) (dinv := 1972126835102512332284216918) stage205_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage205_2 : Nat.Prime 446128976496462839686232490257175251 := by
  apply elementary_prime_step 233984567497099703341317604256112983 (a := 446128976496462839686232490106647251) (b := 629407744000)
    (x := 236967161125532872588483916753330439) (y := 222575577923987391563978246999098176) (dinv := 252517322663126534783862195440012245) stage205_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage205_1 : Nat.Prime 2061889350867026924374305381806392065904738132182937229 := by
  apply elementary_prime_step 1236213899048522801817511797221442419961385201222288374 (a := 1834987101261845838070237485510595161182254716740773000) (b := 740051991123325362751718322097552483476060595607799600)
    (x := 1010197009951276154868471493009426579257728720378844724) (y := 1492741297713633778177391753782369820195106557357172757) (dinv := 400111225828648552653845078462528835351987117136678443) stage205_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage205_0 : Nat.Prime 3468097888158339286797581652104954628434169473192682955193 := by
  apply elementary_prime_step 783519510615692891961040710366398432107238774936483897517 (a := 198492076332631264152664389586984346767097340753571463129) (b := 0)
    (x := 1910979858462437312176899510864701532870579301076813602557) (y := 2802481972606046978028027036035874614394195853241206001519) (dinv := 817401452956427005661229315629492570416768033109777873016) stage205_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness205 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (205+n) - Nat.fib n).Prime := by
  refine ⟨72, by decide, by decide, ?_⟩
  rw [show Nat.fib (205+72) - Nat.fib 72 = 3468097888158339286797581652104954628434169473192682955193 by decide +kernel]
  exact stage205_0

-- Offset 209, witness 18.
def base209 : Rows := [
  (43514830306912000903,3,[2,3,449,16152498257948033]),
  (16152498257948033,3,[2,2,2,2,2,2,2,11007701,11463919]),
  (11463919,6,[2,3,293,6521]),
  (6521,6,[2,2,2,5,163]),
  (11007701,2,[2,2,5,5,11,10007]),
  (10007,5,[2,5003]),
  (5003,2,[2,41,61])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf209 : Nat.Prime 43514830306912000903 :=
  valid_sound base209 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage209_4 : Nat.Prime 8552974792797447115605456631 := by
  apply elementary_prime_step 7364671358694700148640648232 (a := 0) (b := 1)
    (x := 1957238004683073893209414764) (y := 502423329600652509239064883) (dinv := 6335536883553664530078116023) leaf209 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage209_3 : Nat.Prime 2434339132551216515869534362276157 := by
  apply elementary_prime_step 937267187094026010029635941712504 (a := 0) (b := 1084181155410248149001017092556383)
    (x := 2050046775830254442177775957627729) (y := 1220176447304230639843441603445556) (dinv := 1891892715753659410748215643403815) stage209_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage209_2 : Nat.Prime 31646408723165814363066573296085541 := by
  apply elementary_prime_step 16845383727025578172839795190156383 (a := 0) (b := 31292201056015082759380750440666219)
    (x := 2517178311314094500582454016769906) (y := 25851291478623444606094622452111099) (dinv := 22786494804848441891938336944201058) stage209_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage209_1 : Nat.Prime 1982552567280168772489976627766070126747 := by
  apply elementary_prime_step 144135628982442543420508602128241776862 (a := 0) (b := 1364485800648365283097552913460563378432)
    (x := 669439637897185031083550458074291679382) (y := 645258022786714093808801615952176297174) (dinv := 660289265542179212882518993943712433666) stage209_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage209_0 : Nat.Prime 123227981463641240980692501505442003148737641009 := by
  apply elementary_prime_step 52546627728282124705415474396923822477066052910 (a := 0) (b := 79722388997369726944640927260837125897811248268)
    (x := 104418323887594956390455582172698663659641647144) (y := 57271254850849873310955885183928146141253317633) (dinv := 98201155458750031845355973907123492350330594795) stage209_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness209 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (209+n) - Nat.fib n).Prime := by
  refine ⟨18, by decide, by decide, ?_⟩
  rw [show Nat.fib (209+18) - Nat.fib 18 = 123227981463641240980692501505442003148737641009 by decide +kernel]
  exact stage209_0

-- Offset 211, witness 9.
def base211 : Rows := [
  (113654373146697379,2,[2,3,17,17,59,1110925782913]),
  (1110925782913,10,[2,2,2,2,2,2,2,3,11,19,257,53861]),
  (53861,2,[2,2,5,2693]),
  (2693,2,[2,2,673]),
  (673,5,[2,2,2,2,2,3,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf211 : Nat.Prime 113654373146697379 :=
  valid_sound base211 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage211_2 : Nat.Prime 44201256681895806376058209 := by
  apply elementary_prime_step 9896439003267726305777383 (a := 0) (b := 16237658649871991153297931)
    (x := 12695694827438152507428735) (y := 24354335404205151487049271) (dinv := 5495450806627412539517231) leaf211 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage211_1 : Nat.Prime 1771519826942691781302331989447694417109 := by
  apply elementary_prime_step 1585565550841416260955176833306448695418 (a := 1691095314854805617575940813393745953441) (b := 0)
    (x := 1330097209778911115040271585862250071517) (y := 1601808259520595580144075252674516606644) (dinv := 1751413698920720240370734195434207301192) stage211_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage211_0 : Nat.Prime 4244200115309993198876969489421897548446236881 := by
  apply elementary_prime_step 2152413247204140695557324218967039719026326663 (a := 3831098790809200538674210838730076416931021156) (b := 0)
    (x := 2112553567348325455890109973549209327796817575) (y := 3570342536786297301875157854698487687541859319) (dinv := 3286425417607693064208416779739378444213481592) stage211_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness211 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (211+n) - Nat.fib n).Prime := by
  refine ⟨9, by decide, by decide, ?_⟩
  rw [show Nat.fib (211+9) - Nat.fib 9 = 4244200115309993198876969489421897548446236881 by decide +kernel]
  exact stage211_0

-- Offset 215, witness 139.
def base215 : Rows := [
  (59437464144300475149421,10,[2,2,3,3,5,7,209427143,225245829719]),
  (225245829719,7,[2,7,13,109,11354261]),
  (11354261,2,[2,2,5,47,47,257]),
  (209427143,5,[2,104713571]),
  (104713571,2,[2,5,13,607,1327]),
  (1327,3,[2,3,13,17]),
  (607,3,[2,3,101])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf215 : Nat.Prime 59437464144300475149421 :=
  valid_sound base215 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_6 : Nat.Prime 41679471827824075380581753613013 := by
  apply elementary_prime_step 26661836406878887187251340783311 (a := 0) (b := 1)
    (x := 35738250239618678890217883829565) (y := 29646307612933945371355091615283) (dinv := 26242630410111454869255178200786) leaf215 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_5 : Nat.Prime 84150853620376807955979509654081569 := by
  apply elementary_prime_step 41890497313456294882956975742465461 (a := 0) (b := 43781121367630198092854674921627269)
    (x := 51663499682699500020822996655894693) (y := 48013272146126854187893962696081489) (dinv := 10148329308127161760204648195554661) stage215_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_4 : Nat.Prime 767716989267474138171347679501239259119177 := by
  apply elementary_prime_step 197222505913946569188135895406146654083503 (a := 1) (b := 0)
    (x := 269854466807083532226442362098029780775436) (y := 485305209465711426741513437035060768013377) (dinv := 575787741950605603628510759625929444339383) stage215_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_3 : Nat.Prime 27637811613629068974178912241536745430411691 := by
  apply elementary_prime_step 12773622970435045480359118119009284661008066 (a := 27637811613629068974178912241536742039316907) (b := 77986137112576)
    (x := 17950749950652627849217652126700410378412835) (y := 17289904525033969381464855527046232323802270) (dinv := 13841411307199735921845930361013224189631284) stage215_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_2 : Nat.Prime 2821489322931147464872974303144988473096127462419852979 := by
  apply elementary_prime_step 402456432151490896194501412296395654112790470321006288 (a := 0) (b := 2821489322931147464872974303144988473096127462419852978)
    (x := 926245238034064090339150682121802789150488624689034386) (y := 626030597246769862609997476971935966737091561086038542) (dinv := 835996836424043693295696089820737325361815544420697179) stage215_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_1 : Nat.Prime 885475331938618625727326932245852262648358514501598160369216824957 := by
  apply elementary_prime_step 323632378654715419244634289370262354424987322998510028059861156026 (a := 0) (b := 381699083579244369431316234944334065064250889715166428555718562893)
    (x := 297534781191617663582846516095584583232165314808598784673342434010) (y := 838563267539495980025625862751065464140409810671526286426388270701) (dinv := 524726122630292518949527070960505044532360601186132243181758118493) stage215_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage215_0 : Nat.Prime 42868634127888159424995674777973502051063092262347146976030019410938951411 := by
  apply elementary_prime_step 9739910773150501127911487141943150348591891110066539924441312363243798506 (a := 42868634127888159424995674777973502051063092262347146976030017058079110899) (b := 1390483697106419712)
    (x := 22364309975846819110598499086933650708939011407769338823408229507298434583) (y := 18058248722343389878447438138632522168960005696434159873477279001818596016) (dinv := 17588613567920554933700406129331355612728084806676654812901209987981489892) stage215_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness215 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (215+n) - Nat.fib n).Prime := by
  refine ⟨139, by decide, by decide, ?_⟩
  rw [show Nat.fib (215+139) - Nat.fib 139 = 42868634127888159424995674777973502051063092262347146976030019410938951411 by decide +kernel]
  exact stage215_0

-- Offset 217, witness 111.
def base217 : Rows := [
  (737269529665656397,5,[2,2,3,9539,6440835252347]),
  (6440835252347,2,[2,11,67,3373,1295473]),
  (1295473,5,[2,2,2,2,3,137,197]),
  (3373,5,[2,2,3,281]),
  (9539,2,[2,19,251])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf217 : Nat.Prime 737269529665656397 :=
  valid_sound base217 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_6 : Nat.Prime 358683210574586134311073141 := by
  apply elementary_prime_step 333943070477731472555117170 (a := 0) (b := 283125119871891452589613316)
    (x := 237089748972637338317896493) (y := 223500156769567064883833399) (dinv := 129291869031686761904486891) leaf217 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_5 : Nat.Prime 3947439745140190550977714442023152144607 := by
  apply elementary_prime_step 243784828748974499868093183904620601791 (a := 0) (b := 1129297126163454078488368209816701012711)
    (x := 1313101053727923415308302011179939744579) (y := 152785778355229041433005236574166386260) (dinv := 2074285127901981454717058045563430561712) stage217_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_4 : Nat.Prime 1781759825203672949185281212781322263197024689 := by
  apply elementary_prime_step 319696243793454527555379331293818865362815930 (a := 0) (b := 114277300496897178692470220929576142380807952)
    (x := 1568980742393891243077614279307957883738747406) (y := 1586287243385416779580514184111678557752010328) (dinv := 1503731863895496047507785336217253931518459122) stage217_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_3 : Nat.Prime 23703732704348148466806796791366959998069759395566449 := by
  apply elementary_prime_step 20806606313077101557808981850540901710534128847154003 (a := 0) (b := 15377666320153774841351090589690505357912934224246333)
    (x := 9206470407571791740613078076744988431525110161967314) (y := 180696996003045925985027262698580284500541665484469) (dinv := 20923274363278270928868713926455751008899334425908517) stage217_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_2 : Nat.Prime 658252657199748082923224746844992858998916902573137924177 := by
  apply elementary_prime_step 632026896462252677893015159552006011796253267437027014494 (a := 184339314971522584970372606924453277690691893088771793926) (b := 0)
    (x := 46074003597592286868805190668281711405364282264055991406) (y := 604191982408432245683183116031783968586221238218660724328) (dinv := 253997703015789741056416524717066971591486139567419563388) stage217_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_1 : Nat.Prime 156365027672129735804831839809940598820749268745753056768765048197 := by
  apply elementary_prime_step 95661840644729646729037353003063932049452810361059307421258097959 (a := 156365027672129735804831839809940598820749268745753056768765048196) (b := 0)
    (x := 115084575912412307954390174990653122393343269458940840444187122064) (y := 23226730847974768870023446267574191852614424477793192614806127018) (dinv := 39091256918032433951207959952485149705187317186438264192191262049) stage217_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage217_0 : Nat.Prime 157928677948851033162880158208040021697730983519806294423290355504297 := by
  apply elementary_prime_step 77201316208940907237602549249978377263798821132967822219099239256454 (a := 97854326056543401216202228115849042245362314033563166063584830807780) (b := 0)
    (x := 145777502229116285363994289042028931407800828270629318477762249954150) (y := 83452045525582153191967731324981375522058581352620160653004900862761) (dinv := 133465096434715182858829601179077761136390405011415502907394147802352) stage217_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness217 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (217+n) - Nat.fib n).Prime := by
  refine ⟨111, by decide, by decide, ?_⟩
  rw [show Nat.fib (217+111) - Nat.fib 111 = 157928677948851033162880158208040021697730983519806294423290355504297 by decide +kernel]
  exact stage217_0

-- Offset 221, witness 49.
def base221 : Rows := [
  (16963754233031581,2,[2,2,3,5,13,21748402862861]),
  (21748402862861,2,[2,2,5,1087420143143]),
  (1087420143143,5,[2,613759,885869]),
  (885869,2,[2,2,23,9629]),
  (9629,2,[2,2,29,83]),
  (613759,3,[2,3,102293]),
  (102293,2,[2,2,107,239])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf221 : Nat.Prime 16963754233031581 :=
  valid_sound base221 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage221_3 : Nat.Prime 23093803819584528327430978033909 := by
  apply elementary_prime_step 22239262920821818471497688195029 (a := 0) (b := 19978807079564058877725209141679)
    (x := 10438711423911434111327648567969) (y := 1782725340109734392593949884170) (dinv := 21272584416190571592670552608187) leaf221 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage221_2 : Nat.Prime 97432758314827125407362976266315753 := by
  apply elementary_prime_step 53824052487436044061508965569505455 (a := 0) (b := 33363150766131758864485741917377374)
    (x := 5750645565950004418457094925890830) (y := 68632538988058705515489194870101386) (dinv := 13770955934918014415271560239594580) stage221_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage221_1 : Nat.Prime 338094401681309121311321562301699426263691416277 := by
  apply elementary_prime_step 242793794870444052552133068551078395296990162344 (a := 0) (b := 274452876150414481875224182737112347144141578704)
    (x := 301753124696387181682330782798164210562290446824) (y := 85657507904916857915198896220829228215921071333) (dinv := 228654048505957548148117063234887069487319382653) stage221_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage221_0 : Nat.Prime 119447720249892581203851665820676436622934188692398346311 := by
  apply elementary_prime_step 116419927867388501832992267702537591710999877128907527678 (a := 0) (b := 119447720249892581203851665820676436622934188692398346310)
    (x := 6480105998701590032583856188042758562530136564460751688) (y := 11784062656652294577420317705702501794871713418025294660) (dinv := 61935854944388745809404567462572967137817727470132475865) stage221_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness221 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (221+n) - Nat.fib n).Prime := by
  refine ⟨49, by decide, by decide, ?_⟩
  rw [show Nat.fib (221+49) - Nat.fib 49 = 119447720249892581203851665820676436622934188692398346311 by decide +kernel]
  exact stage221_0

-- Offset 223, witness 71.
def base223 : Rows := [
  (19590446934800913733,5,[2,2,3,11,148412476778794801]),
  (148412476778794801,7,[2,2,2,2,3,5,5,11,13,13,23537,2826563]),
  (2826563,2,[2,23,43,1429]),
  (1429,6,[2,2,3,7,17]),
  (23537,3,[2,2,2,2,1471]),
  (1471,6,[2,3,5,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf223 : Nat.Prime 19590446934800913733 :=
  valid_sound base223 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage223_4 : Nat.Prime 296233249976811204729905409493 := by
  apply elementary_prime_step 288639556028168862180344061872 (a := 0) (b := 92949121334475323976280037303)
    (x := 194341545962158470135753888707) (y := 108220782941466004989935746963) (dinv := 274290046274825189564727231012) leaf223 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage223_3 : Nat.Prime 1113644012480595031434516567505607909759509 := by
  apply elementary_prime_step 431419421272099112313030577098597514166006 (a := 0) (b := 658759024960857337483353964414413747172677)
    (x := 98838155455539232265672652660787821309658) (y := 826480295452536477444597838719809257314662) (dinv := 416831492390448893107387980763117035470324) stage223_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage223_2 : Nat.Prime 1788429394406342677315048985844154182833942533518541 := by
  apply elementary_prime_step 322567471022108869487490901710771466426804750695508 (a := 0) (b := 1395747981367085494837110113461957547043619189024048)
    (x := 1010939545854308167051501288130307775695169199903259) (y := 1120046755376592170612168269090191592788218386034900) (dinv := 1539798139791942436710059286623345914944640213072559) stage223_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage223_1 : Nat.Prime 63186625152027062206598436874041350171472348068546003022139 := by
  apply elementary_prime_step 46640492367885777818250395469355163040307699978976463070397 (a := 0) (b := 29380840214563249607016291817500080699211695849953392841832)
    (x := 14453653602142583843868654529066191964414367333464721689691) (y := 22377040493500309612572636500898927032624591156852464757983) (dinv := 17084465906788290765905144113168300241338238983861566316274) stage223_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage223_0 : Nat.Prime 12384578529797304192493293627316781267732493780051025316846263 := by
  apply elementary_prime_step 7503499470642298567349878191796430509533394791779343480095116 (a := 0) (b := 12384578529797304192493293627316781267732493780051025316846262)
    (x := 12297939632684809461465618436662981935536844566868806550347092) (y := 8453300493597552738468252561057702641171369529985558945671515) (dinv := 10549826155012518386197990867714295153994346553376799343980150) stage223_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness223 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (223+n) - Nat.fib n).Prime := by
  refine ⟨71, by decide, by decide, ?_⟩
  rw [show Nat.fib (223+71) - Nat.fib 71 = 12384578529797304192493293627316781267732493780051025316846263 by decide +kernel]
  exact stage223_0

-- Offset 227, witness 114.
def base227 : Rows := [
  (3799132132358332239024901,2,[2,2,3,5,5,389,2897,14243,788975600957]),
  (788975600957,2,[2,2,17,83,139790149]),
  (139790149,10,[2,2,3,11649179]),
  (11649179,2,[2,23,253243]),
  (253243,7,[2,3,3,11,1279]),
  (1279,3,[2,3,3,71]),
  (14243,2,[2,7121]),
  (7121,3,[2,2,2,2,5,89]),
  (2897,3,[2,2,2,2,181])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf227 : Nat.Prime 3799132132358332239024901 :=
  valid_sound base227 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage227_5 : Nat.Prime 6692855094933022471257713027393 := by
  apply elementary_prime_step 6273061336095602135099359746921 (a := 1) (b := 0)
    (x := 3758771783741682243699218067335) (y := 4836200956497770586992181912915) (dinv := 5019641321199766853443284770545) leaf227 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage227_4 : Nat.Prime 2677142037973209085190267775430691 := by
  apply elementary_prime_step 1281301479071425133400778782470678 (a := 2677142037973209085190267723762816) (b := 175774110750)
    (x := 2479018433974422393999445709204054) (y := 1615915130609809642723664119572814) (dinv := 1464395795101670610697982177942428) stage227_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage227_3 : Nat.Prime 5774522727911012740564394062223489384099882911 := by
  apply elementary_prime_step 4276203578753726340882233889588140484909972027 (a := 5774522727911012740564394062223489384048215036) (b := 5774522727911012740564394062223489208325772161)
    (x := 5090656313340919695324027386779275169050488736) (y := 1789702255970054322840782000812415386760513966) (dinv := 2675954660681469776317878500445551419018336657) stage227_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage227_2 : Nat.Prime 411677274318231920300316758341862861650498731086299 := by
  apply elementary_prime_step 324062864624063763820696467528715175954556129689303 (a := 0) (b := 1)
    (x := 141428412846282034201047590277980226912767537893503) (y := 369459979567175884332554751453723350057331856315184) (dinv := 396429967862001108437342063588460533441221000305325) stage227_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage227_1 : Nat.Prime 471146171791335968263304017111265422382818066740008914523627 := by
  apply elementary_prime_step 438900744286619591890652852700035900435514065415000546373278 (a := 471146171791335968263304017111265422382818066740008763995627) (b := 471146171791335968263304017111265422382818066739379506779627)
    (x := 362237546401165620233755208744509697051651246829776610351717) (y := 457955953443890852938386540973995881506890162374046184359064) (dinv := 257317609960113691390345814464610439553470127010113506729485) stage227_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage227_0 : Nat.Prime 82281144336295989585340713815384441479925901307683841704791810209061389 := by
  apply elementary_prime_step 547983139469413760081927911728848199243405451835724965707608928496547 (a := 82281144336295989585340713815384441479925901307683841704791810157393514) (b := 82281144336295989585340713815384441479925901307683841704791634434950639)
    (x := 20424485907701153618533205819298283175052174320764557648586442489095587) (y := 61751994818049441785736812764561742949775764960070401192508411827169287) (dinv := 67471489197041549858122132497962702943460747674204319941177413370754126) stage227_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness227 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (227+n) - Nat.fib n).Prime := by
  refine ⟨114, by decide, by decide, ?_⟩
  rw [show Nat.fib (227+114) - Nat.fib 114 = 82281144336295989585340713815384441479925901307683841704791810209061389 by decide +kernel]
  exact stage227_0

-- Offset 229, witness 23.
def base229 : Rows := [
  (4504960976987095349,2,[2,2,73,83,2411,77096183413]),
  (77096183413,2,[2,2,3,6424681951]),
  (6424681951,3,[2,3,3,5,5,359,39769]),
  (39769,13,[2,2,2,3,1657]),
  (1657,11,[2,2,2,3,3,23]),
  (2411,6,[2,5,241])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf229 : Nat.Prime 4504960976987095349 :=
  valid_sound base229 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage229_4 : Nat.Prime 4034107501228589017611749993 := by
  apply elementary_prime_step 3253177249638750490192717241 (a := 1) (b := 0)
    (x := 551699348076536614618305000) (y := 3456018564342505187750930255) (dinv := 3025580625921441763208812495) leaf229 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage229_3 : Nat.Prime 41147251055331411632074662421441817 := by
  apply elementary_prime_step 36045580164557600862667018937694907 (a := 1) (b := 0)
    (x := 932634330337120243593217955999475) (y := 28289842091406603436033170304304354) (dinv := 30860438291498558724055996816081363) stage229_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage229_2 : Nat.Prime 21984568716489121232708614519111725611032243 := by
  apply elementary_prime_step 19832265188809255902271291645901691361112697 (a := 21984568716489121232708614519111725559364368) (b := 175774110750)
    (x := 6646205008566564355915259969824836924863783) (y := 12953482188305682107961911606789990972553939) (dinv := 17291534138568894273832112813902660232609810) stage229_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage229_1 : Nat.Prime 5168212349764115773829943138050063070086917938736357 := by
  apply elementary_prime_step 661641983342395961102193633002499586873892381252492 (a := 0) (b := 1)
    (x := 4072114083407966776348558617076961721644218673223935) (y := 1685356398458312263774251937210198128513234886495243) (dinv := 4402551260910172696225507117598201874518485651516156) stage229_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage229_0 : Nat.Prime 20672849399056463095319772838289364792345825123199967 := by
  apply elementary_prime_step 7222672313736865697748661891106802819037384156730955 (a := 20672849399056463095319772838289362444067869563775967) (b := 1385073402076086505832448000)
    (x := 1396842495626464390561116729071693732741112874588052) (y := 3461688905725886963833973570224198258969539145324536) (dinv := 2235031524768135231079858111893682544006301702558242) stage229_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness229 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (229+n) - Nat.fib n).Prime := by
  refine ⟨23, by decide, by decide, ?_⟩
  rw [show Nat.fib (229+23) - Nat.fib 23 = 20672849399056463095319772838289364792345825123199967 by decide +kernel]
  exact stage229_0

-- Offset 233, witness 24.
def base233 : Rows := [
  (1902176420775135259,2,[2,3,13,31,457,503,3422238811]),
  (3422238811,10,[2,3,5,114074627]),
  (114074627,2,[2,37,107,14407]),
  (14407,19,[2,3,7,7,7,7]),
  (503,5,[2,251])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf233 : Nat.Prime 1902176420775135259 :=
  valid_sound base233 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage233_2 : Nat.Prime 107690809875303298724409788386747 := by
  apply elementary_prime_step 26170423861434704455926328683850 (a := 0) (b := 107690809875303298724409788386746)
    (x := 40768269006961596160961670963808) (y := 14692023953770072303203626148323) (dinv := 91736615819702810024497227144266) leaf233 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage233_1 : Nat.Prime 72449757379123648371297006925519573987801 := by
  apply elementary_prime_step 30120703240204727795360005558458757111105 (a := 0) (b := 1)
    (x := 22870075046079752924874030457740762594250) (y := 7331176830602331596934440884964403040504) (dinv := 29516567821124449336454336154841307920956) stage233_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage233_0 : Nat.Prime 229265413057075367692743352179590077832064383222543869 := by
  apply elementary_prime_step 94600189959057394565035550802321275387283201295653763 (a := 229265413057075367692743352179590077832064383222543868) (b := 0)
    (x := 144022206582367228988573000127803299765890758779377227) (y := 153063949204353017783115567416587707442537765227582978) (dinv := 57316353264268841923185838044897519458016095805635967) stage233_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness233 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (233+n) - Nat.fib n).Prime := by
  refine ⟨24, by decide, by decide, ?_⟩
  rw [show Nat.fib (233+24) - Nat.fib 24 = 229265413057075367692743352179590077832064383222543869 by decide +kernel]
  exact stage233_0

-- Offset 235, witness 48.
def base235 : Rows := [
  (3612847051523106547,2,[2,3,193,257,1123,3863,2798359]),
  (2798359,7,[2,3,19,24547]),
  (24547,2,[2,3,4091]),
  (4091,2,[2,5,409]),
  (3863,5,[2,1931]),
  (1931,2,[2,5,193]),
  (1123,2,[2,3,11,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf235 : Nat.Prime 3612847051523106547 :=
  valid_sound base235 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage235_4 : Nat.Prime 789594890998946138274500341 := by
  apply elementary_prime_step 250754819697208773212033735 (a := 0) (b := 543539745065095134051684711)
    (x := 541559595919744866104699514) (y := 277867235815840439761449858) (dinv := 643373614888030186742185463) leaf235 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage235_3 : Nat.Prime 1371121263486086918109405012052963 := by
  apply elementary_prime_step 828384846621003975687336760526792 (a := 0) (b := 316381158669037572858599400114933)
    (x := 440640090074350994831269790501620) (y := 1110377283536725527146714603600889) (dinv := 1148638774224013139506036172054909) stage235_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage235_2 : Nat.Prime 178126476703268009767882417131953736121 := by
  apply elementary_prime_step 150112747897733953471331406430500698858 (a := 0) (b := 36019937196592802844275470681582531551)
    (x := 7209648081513841329162353176937392) (y := 50685848407629581959477153403261076234) (dinv := 55203759289506291651189758471686253701) stage235_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage235_1 : Nat.Prime 6128827782316363916685679105987025294347418329409 := by
  apply elementary_prime_step 1257519222702042741139666273509844097598899803892 (a := 6128827782316363916685679105987025294347267801409) (b := 629407744000)
    (x := 1293771348653817396408327860545892824387453571613) (y := 2321706767002888444434369568918302495954240336031) (dinv := 2673141466108640209291564500928645081267884370538) stage235_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage235_0 : Nat.Prime 62232491515607091882574410635924603070626544377170678098821 := by
  apply elementary_prime_step 17450552515534495092385575716715277926217009937115120737503 (a := 42888119900536771116233894679694195019537698471045445942342) (b := 0)
    (x := 52651713829392767333383841204883813496724573476778085250999) (y := 22529675712305432728163719052738000119779455715127289053184) (dinv := 41838275732937738720345678987885850290197696806346700534996) stage235_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness235 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (235+n) - Nat.fib n).Prime := by
  refine ⟨48, by decide, by decide, ?_⟩
  rw [show Nat.fib (235+48) - Nat.fib 48 = 62232491515607091882574410635924603070626544377170678098821 by decide +kernel]
  exact stage235_0

-- Offset 239, witness 36.
def base239 : Rows := [
  (21871319252864216889973,2,[2,2,3,193,2971,40813,77881669729]),
  (77881669729,14,[2,2,2,2,2,3,811267393]),
  (811267393,5,[2,2,2,2,2,2,3,13,325027]),
  (325027,2,[2,3,3,3,13,463]),
  (40813,2,[2,2,3,19,179]),
  (2971,10,[2,3,3,3,5,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf239 : Nat.Prime 21871319252864216889973 :=
  valid_sound base239 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage239_3 : Nat.Prime 151173071426088447735004587931 := by
  apply elementary_prime_step 63901905333663490124439696611 (a := 0) (b := 151173071426088447735004587930)
    (x := 86791350486017856289795309196) (y := 53713722294541293041748153575) (dinv := 61589029099517515743890758046) leaf239 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage239_2 : Nat.Prime 530564113159017610171656721236128487473089 := by
  apply elementary_prime_step 431198535724603308621324778315956175131806 (a := 0) (b := 244292022481763545273908258418777870857043)
    (x := 309890232343061755761411690649300609801972) (y := 350900101262706626862379292548760263513668) (dinv := 21107386662083864755744582747257457088460) stage239_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage239_1 : Nat.Prime 132469551696475414252185050723460630896569492218018121873 := by
  apply elementary_prime_step 95640410096444289693377063341988563005062567405977718622 (a := 0) (b := 1)
    (x := 8161327451046973031679235131566186253174878695065945815) (y := 18305033446531128904232945566677431516588294455809748485) (dinv := 24531398462310261898552787171011227943809165225558911458) stage239_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage239_0 : Nat.Prime 1324695516964754142521850507284930515811378128425623306873 := by
  apply elementary_prime_step 656936176226555396719849267418864488373823648286928890119 (a := 997577458432754621700193075072486181433222937457509797619) (b := 0)
    (x := 73983042536399881874663130427745585529388511791516070834) (y := 717398716679506385076045850780384490033733839130027946036) (dinv := 744127273115376951466339611695576341500227861954840030750) stage239_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness239 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (239+n) - Nat.fib n).Prime := by
  refine ⟨36, by decide, by decide, ?_⟩
  rw [show Nat.fib (239+36) - Nat.fib 36 = 1324695516964754142521850507284930515811378128425623306873 by decide +kernel]
  exact stage239_0

-- Offset 241, witness 114.
def base241 : Rows := [
  (2298791868791401,61,[2,2,2,3,3,5,5,83,15386826431]),
  (15386826431,7,[2,5,19,80983297]),
  (80983297,5,[2,2,2,2,2,2,2,2,3,3,35149]),
  (35149,2,[2,2,3,29,101])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf241 : Nat.Prime 2298791868791401 :=
  valid_sound base241 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage241_5 : Nat.Prime 1063118196590626925943868111 := by
  apply elementary_prime_step 383466900357699284948204238 (a := 0) (b := 871550621943598091561050271)
    (x := 27560333881290133464172234) (y := 314225405187655559886132613) (dinv := 406799590285175112541792415) leaf241 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage241_4 : Nat.Prime 603651243145115844035318262376149812582113 := by
  apply elementary_prime_step 193848816877633432745461189448455344871639 (a := 0) (b := 516949879536392489193484545671439189586294)
    (x := 366900837377564115778368684943025302438048) (y := 243351151177750295676467081102359331893943) (dinv := 338898568517944035415677947427932291493994) stage241_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage241_3 : Nat.Prime 414965343979457277501513803364864449001253289755102417 := by
  apply elementary_prime_step 365869896753506146515720544720120364749426059147085422 (a := 0) (b := 257229586844267667623693900993748666595200333632168304)
    (x := 157226531154944351264845456018797482196159519119364877) (y := 27843765650761975067557079520772080700536228735021910) (dinv := 262144098586256201408481949145648869301428875373774853) stage241_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage241_2 : Nat.Prime 5104488696291303970546121295123794270541328710641673057493 := by
  apply elementary_prime_step 4287297226872789520292552174993670827008629461508934531471 (a := 0) (b := 4598772383467872511207321108006659584266328559739706240921)
    (x := 3129548888274207574754954810777165450966850085610924483463) (y := 1506997084281212442686105554054579710968132350778246009861) (dinv := 1277539583996462082187859787714483313936152393729533212527) stage241_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage241_1 : Nat.Prime 5790858830372912714516296590963915124899085299423381448935683567759401 := by
  apply elementary_prime_step 4651029877725532372029460032635954808696666257173900269851232248374591 (a := 0) (b := 474713838309127285453267030831789094573358488634587862523188104502961)
    (x := 3516807382189346163499575840796926175126381125988407018419125697251901) (y := 4004791176569613877688712310867887120313423876093706157936530721049458) (dinv := 2888915859930438847711491819073076054956339532705973369648198603027534) stage241_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage241_0 : Nat.Prime 69362907070206748494476200566565775354902428015845671186873877968160056093 := by
  apply elementary_prime_step 42635292238854443138301493568319117151694369706574846117281271317998075532 (a := 1996182845187157800579211825315446829859793929789203796451336699102204884) (b := 0)
    (x := 22571700951838589007742476581003897834603644633484491988938246233580058558) (y := 1193224590212976264069866960357542426872161372100595051006542409165550557) (dinv := 499045711296789450144802956328861707464948482447300949112834174775551221) stage241_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness241 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (241+n) - Nat.fib n).Prime := by
  refine ⟨114, by decide, by decide, ?_⟩
  rw [show Nat.fib (241+114) - Nat.fib 114 = 69362907070206748494476200566565775354902428015845671186873877968160056093 by decide +kernel]
  exact stage241_0

-- Offset 245, witness 192.
def base245 : Rows := [
  (432474582828713726285029,2,[2,2,3,3,11,17,701,1453,1375727,45845909]),
  (45845909,2,[2,2,113,101429]),
  (101429,2,[2,2,25357]),
  (25357,2,[2,2,3,2113]),
  (2113,5,[2,2,2,2,2,2,3,11]),
  (1375727,5,[2,11,62533]),
  (62533,2,[2,2,3,3,3,3,193]),
  (1453,2,[2,2,3,11,11]),
  (701,2,[2,2,5,5,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf245 : Nat.Prime 432474582828713726285029 :=
  valid_sound base245 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_10 : Nat.Prime 452726935068000032340749944993 := by
  apply elementary_prime_step 193325331766271161415359049646 (a := 0) (b := 263928538678721377594728166963)
    (x := 133363497428369845692473693891) (y := 404632401311061647400356556560) (dinv := 261722166176379382296039256916) leaf245 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_9 : Nat.Prime 1279493242073701145715595604717629261 := by
  apply elementary_prime_step 408284587081570342842712768034803343 (a := 0) (b := 1)
    (x := 702728742534149901706477145767478376) (y := 723635011145363852066343736974802017) (dinv := 1232104603478378881059462434172531881) stage245_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_8 : Nat.Prime 363376080748931125413513395315384423573 := by
  apply elementary_prime_step 287156261572412173621644466921842210686 (a := 363376080748931125413513395315332755698) (b := 363376080748931125413513395139610312823)
    (x := 306858469658681605308310706232819149294) (y := 317354632020932802442096285230482713500) (dinv := 184387664350545354452025211279432932189) stage245_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_7 : Nat.Prime 44277375439257257631623729864290539649882673 := by
  apply elementary_prime_step 5798936809330055625997493544556403962517033 (a := 34773857090435504402917296852818530263620160) (b := 0)
    (x := 9587484858624662091759803531823359849703421) (y := 20198458037210215389930290292909019713988241) (dinv := 416870591032823363963155567151872506154673) stage245_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_6 : Nat.Prime 7659985950991505570270730706770970139978828303 := by
  apply elementary_prime_step 4282990835710697816153983857243761396996640001 (a := 7299247941288788166655138385783213311781601807) (b := 3678411900755422153872164135521901504793177958)
    (x := 3985847069748906031601101644343264688329071634) (y := 5856312700360968945003428361192620142860779777) (dinv := 3611671325921713063310719071925647445208494826) stage245_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_5 : Nat.Prime 868363583353820640865943006981727299721885340178544353 := by
  apply elementary_prime_step 653970137711952921088896689122807069571022198283714150 (a := 868363583353820640865943006981727299721882987318703841) (b := 868363583353820640865943006981727298331401643072124641)
    (x := 643323666248181530551004224311337761181346528612928314) (y := 605532475410746291460893085852241664361026043233536920) (dinv := 441457373942671415368776519007418349428988120021291256) stage245_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_4 : Nat.Prime 58703589088401494149889391962872805395251257729198701338539179 := by
  apply elementary_prime_step 46867579432077334753447540956970025201130905957243590687297014 (a := 58703589088401494149889391962872805395251257729198701188011179) (b := 629407744000)
    (x := 19890574665589763925295209608281560151931090082655198136438673) (y := 1997415089996350642128265971660569041448343246867629624059039) (dinv := 36339825255244385276608585610124130520776859495138678006200717) stage245_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_3 : Nat.Prime 98126029998362083224458313765757061928443432688630162753821480440054362748887721 := by
  apply elementary_prime_step 75881614011084518797016701198251255014077720935266028431587695735931811325085081 (a := 0) (b := 21671492346286489797510590753536324492640943311004348011434534274070037410820290)
    (x := 50068379465610511650807519568830452735910389670235279416127279935983532644839432) (y := 64465475715178646216122973382788245138649254749598295489918969680595573634556684) (dinv := 72798355600584306184794006832214485776911141134082737918976988641357672824303713) stage245_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_2 : Nat.Prime 4906301499918104161222915688287853096422289477949766859649184907881210988097987509 := by
  apply elementary_prime_step 4160758524938171055096591548807131698809721217458256415133226613736388043914493337 (a := 3366609954712467654352145051264052327377670925970456082084760770090719493615047456) (b := 0)
    (x := 4535877998105392578581702892924430972439404381841881154022682682403439871583680972) (y := 3186656909391966335395252440894373223102239611906542392368824294743985264647031402) (dinv := 841652488678116913588036262816013081844417731492614020521190192522679873403761864) stage245_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_1 : Nat.Prime 883134269985258749020124823891813557356010237406810059763147214602626099253671823337 := by
  apply elementary_prime_step 782836997207753847756028455473886170283858078454452518790051869756371622147899154913 (a := 46947927157704817644804800711474905935819318555380854795887569449797746843840430634) (b := 0)
    (x := 78761870443618930491624251706522856514945972224800039369753520779367429600116736373) (y := 134914960319264796956144454704416647376293226615474954746463853132656320946262144776) (dinv := 453304116782055578921263612123775505161959948342250243580545499663762486337796019327) stage245_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage245_0 : Nat.Prime 9508538889419983751537370155126617127476264588285660028472354890839756372895148988651226213 := by
  apply elementary_prime_step 7663512525962701230674489783845637338541074782069246737303236305354861037836315887791315526 (a := 9052567519708334712953469365178541344008949696341307202968224208680133177719834213148880414) (b := 0)
    (x := 6897585323219140458797058998147697134195415694491392966845539281406395758662401136730158291) (y := 3547939625606106129975348843239969404124142409438321340601645999566499126548976327077475573) (dinv := 7017411324637075554007052418857943899740369718228156814978233497589911480877533047612833210) stage245_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness245 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (245+n) - Nat.fib n).Prime := by
  refine ⟨192, by decide, by decide, ?_⟩
  rw [show Nat.fib (245+192) - Nat.fib 192 = 9508538889419983751537370155126617127476264588285660028472354890839756372895148988651226213 by decide +kernel]
  exact stage245_0

-- Offset 247, witness 89.
def base247 : Rows := [
  (46966026388456997257,5,[2,2,2,3,23,139,1453,421273679059]),
  (421273679059,3,[2,3,3,3,3,31,83885639]),
  (83885639,13,[2,41942819]),
  (41942819,2,[2,20971409]),
  (20971409,3,[2,2,2,2,29,45197]),
  (45197,2,[2,2,11299]),
  (11299,3,[2,3,7,269]),
  (1453,2,[2,2,3,11,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf247 : Nat.Prime 46966026388456997257 :=
  valid_sound base247 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_8 : Nat.Prime 128886705733661957833444709839 := by
  apply elementary_prime_step 77372481113026042399206339327 (a := 0) (b := 37631752406281008943875062963)
    (x := 67972650196051051392523104111) (y := 111439252609236205877944215384) (dinv := 31543265234602530030700753189) leaf247 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_7 : Nat.Prime 8119862461220706320093097581689 := by
  apply elementary_prime_step 7741954688495180176372486524434 (a := 0) (b := 1069889419701874409998959204987)
    (x := 7492164874407895009182785129449) (y := 68789823976466703307545489780) (dinv := 7007813220759470766278901507886) stage247_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_6 : Nat.Prime 30792109945991317625770241356402991621 := by
  apply elementary_prime_step 7597671466728611249868383043964055362 (a := 1) (b := 0)
    (x := 22118493866892112671006193652878643660) (y := 10304809570598201657753831443641573794) (dinv := 23094082459493488219327681017302243716) stage247_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_5 : Nat.Prime 61584219891982635264069934638062423801 := by
  apply elementary_prime_step 10030355615435335324925263895723239008 (a := 36119193285421148450464689006412369868) (b := 0)
    (x := 33298230468201088679132217255328747848) (y := 35610035077150850241654514719700396882) (dinv := 52554421570627348151453762386459331334) stage247_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_4 : Nat.Prime 10469317381637047995045319265732713918049 := by
  apply elementary_prime_step 650125453053614006291710454275173479342 (a := 3867480098398427686030355915142578398442) (b := 0)
    (x := 8996443153304375134246426597691678659012) (y := 4194506199536746129031254945271343081321) (dinv := 2590931526425850669412006770429479061402) stage247_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_3 : Nat.Prime 7659427975490812099920717659949134545831717965251 := by
  apply elementary_prime_step 1540719856184468566703793901182289240748145047552 (a := 7659427975490812099920717659949134545831666297376) (b := 175774110750)
    (x := 3743345968305083045279776692855266638641620907112) (y := 2027910387957539876428644823532382895812802409391) (dinv := 108199413714510597707219469617747553581744602070) stage247_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_2 : Nat.Prime 4794801912657248374550369141071045470898072859159179 := by
  apply elementary_prime_step 2883641660391303450241690254900981029118836246512150 (a := 4794801912657248374550369141071045470898072708631179) (b := 4794801912657248374550369141071045470897443451415179)
    (x := 2483983347691354615152517521546080409501111762960325) (y := 3524372633350826351402882833279553436868411298458782) (dinv := 1398983270742749043226436432432280128334584940683124) stage247_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_1 : Nat.Prime 132487252793681793106833950867114765921354316981420373320418279180031 := by
  apply elementary_prime_step 20292546817677811957118993182466012325458432563755239969494599666516 (a := 132487252793681793106833950867114765921354316981420373320418227512156) (b := 132487252793681793106833950867114765921354316981420373320242505069281)
    (x := 112517327577193745994143160199218889571720169741233612157726043577169) (y := 73448251963215387311812498232454035435487008088096990992074752663208) (dinv := 2557189703372088751566099983769990690918617770533776630452851646205) stage247_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage247_0 : Nat.Prime 7419286156446180413982701248558426914965375890066878063624783266539763 := by
  apply elementary_prime_step 1159707226214560066254680689305209313138851759539398672467650889891836 (a := 7419286156446180413982701248558426914965375890066878063624783214871888) (b := 175774110750)
    (x := 6502102080450183336561837942057735941556553622746674847060470701023534) (y := 140375860556961838980117463499755294335432956921246783594141600235888) (dinv := 2153944674080824879887760090460160854332549245601150196550583280705623) stage247_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness247 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (247+n) - Nat.fib n).Prime := by
  refine ⟨89, by decide, by decide, ?_⟩
  rw [show Nat.fib (247+89) - Nat.fib 89 = 7419286156446180413982701248558426914965375890066878063624783266539763 by decide +kernel]
  exact stage247_0

-- Offset 251, witness 76.
def base251 : Rows := [
  (338191520477329399,15,[2,3,11,5237,978444519119]),
  (978444519119,7,[2,11,971,45803039]),
  (45803039,7,[2,22901519]),
  (22901519,7,[2,211,54269]),
  (54269,2,[2,2,13567]),
  (13567,3,[2,3,7,17,19]),
  (971,6,[2,5,97]),
  (5237,3,[2,2,7,11,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf251 : Nat.Prime 338191520477329399 :=
  valid_sound base251 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage251_5 : Nat.Prime 299299960135590821927411066353 := by
  apply elementary_prime_step 109139888577157922115111425148 (a := 0) (b := 266197764606401819421721309417)
    (x := 200834222632866534391800840240) (y := 135168647219111359139485145333) (dinv := 163977929747696664912230725355) leaf251 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage251_4 : Nat.Prime 1425111971386253529308029087542894499 := by
  apply elementary_prime_step 1211790083450983775676430100133904183 (a := 0) (b := 1425111971386253529308029087542894498)
    (x := 265975044018545836845587895642514633) (y := 474628176069660316645499007641271134) (dinv := 105563849732315076245039191669844037) stage251_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage251_3 : Nat.Prime 101937856006570812641670183097294526658413737 := by
  apply elementary_prime_step 32682393040313259037027470151514940033044148 (a := 0) (b := 81676867645469582903942909484556195592237121)
    (x := 33233644435946490327152311348688581624511712) (y := 12192722146641603903015743205233922990307694) (dinv := 19039023869070469303008297802031032147415735) stage251_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage251_2 : Nat.Prime 23911144235846635477996032167763985797267441417658074911700764137 := by
  apply elementary_prime_step 5470671859195437980845650387521607988454314201867675322977491650 (a := 0) (b := 11840810261457082161035083489849410081821189492033563390177086486)
    (x := 4860389897442221109969392981803692269941096583625988200742869999) (y := 22928346868828972292390520423164214950583060923392500492486493609) (dinv := 14104826120886913151978658709387266999018020615818775847454148806) stage251_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage251_1 : Nat.Prime 47822288471693270955992064335528006649540194837756106371828746789 := by
  apply elementary_prime_step 30548912112700204529252435898061500127299323902507407239816335392 (a := 39428632660451787297050539610585184668423737466604770234422858809) (b := 0)
    (x := 24138754482979174617391523607265889501417471844970258115379411458) (y := 28863484496792934774448285567284474810582954464542460795747175789) (dinv := 45723874518882900041256683154292301154261080494968272337477274794) stage251_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage251_0 : Nat.Prime 97605290770725966021179803308812675106786783237939043780273801208911 := by
  apply elementary_prime_step 92901163795985598511011543617912784554886628609026924090814079893023 (a := 0) (b := 20682375622715301634622998266481418261280794227277840013983823095218)
    (x := 15299278165619376635343320625547291042417236839925956974953892645704) (y := 62767931435984778063199717266381708662556052089174411595314879055178) (dinv := 93900194971821820146492692903029526866423403404468553481455368364053) stage251_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness251 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (251+n) - Nat.fib n).Prime := by
  refine ⟨76, by decide, by decide, ?_⟩
  rw [show Nat.fib (251+76) - Nat.fib 76 = 97605290770725966021179803308812675106786783237939043780273801208911 by decide +kernel]
  exact stage251_0

-- Offset 253, witness 65.
def base253 : Rows := [
  (133160620584055523609,3,[2,2,2,23,29,29,181,25153,189013849]),
  (189013849,7,[2,2,2,3,109,72253]),
  (72253,2,[2,2,3,3,3,3,223]),
  (25153,10,[2,2,2,2,2,2,3,131])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf253 : Nat.Prime 133160620584055523609 :=
  valid_sound base253 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage253_3 : Nat.Prime 10156452228807589272579713286917 := by
  apply elementary_prime_step 10104446087774504517045331340654 (a := 1) (b := 0)
    (x := 9617990893842595460004155581752) (y := 256028438387560432704698272960) (dinv := 7617339171605691954434784965188) leaf253 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage253_2 : Nat.Prime 2833539907361526437538255647132102690756652083821 := by
  apply elementary_prime_step 1190379070435774794947878246810280794092370669720 (a := 2648217574677722175677778296740961602605689686839) (b := 0)
    (x := 2340155127144148235111185912807322416121264816159) (y := 2163240993606715006574298896449826401284022749546) (dinv := 1370439370509812153304008485968266073340585442665) stage253_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage253_1 : Nat.Prime 43759863068029867181380686482366505686148602376281003433667 := by
  apply elementary_prime_step 21585229893065473536673754641213749459417234585368164320506 (a := 0) (b := 33996830466993462680752887965358683081385012878030101611111)
    (x := 15752564881260293587320218332846144389620258973131224261620) (y := 4613029464760037355638931786277875694349522150312367771625) (dinv := 13106323275114478387291531955534527136972445375977756490090) stage253_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage253_0 : Nat.Prime 1284057871006996373036197088663606849580363983512256635671358289419 := by
  apply elementary_prime_step 984076239340054903930041740428745779841775781760134373118850433639 (a := 0) (b := 1256315956652559755322627324826290894854624826116524400349212698265)
    (x := 722875248048829725963457834575357270112795210797463781981315653413) (y := 1253721257855011074166603143101493236626579638755803736952325314928) (dinv := 1258626864027658879255760545159307526207676181209707830658211848700) stage253_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness253 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (253+n) - Nat.fib n).Prime := by
  refine ⟨65, by decide, by decide, ?_⟩
  rw [show Nat.fib (253+65) - Nat.fib 65 = 1284057871006996373036197088663606849580363983512256635671358289419 by decide +kernel]
  exact stage253_0

-- Offset 257, witness 156.
def base257 : Rows := [
  (216225289952103428089231,6,[2,3,5,191,569,83857,203339,3889373]),
  (3889373,2,[2,2,972343]),
  (972343,7,[2,3,3,7,7717]),
  (7717,2,[2,2,3,643]),
  (643,11,[2,3,107]),
  (203339,2,[2,19,5351]),
  (5351,11,[2,5,5,107]),
  (83857,5,[2,2,2,2,3,1747]),
  (1747,2,[2,3,3,97]),
  (569,3,[2,2,2,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf257 : Nat.Prime 216225289952103428089231 :=
  valid_sound base257 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_6 : Nat.Prime 449113464629326276741494707478627939639937 := by
  apply elementary_prime_step 165728607608505130078773617089094385312923 (a := 0) (b := 33608743177590367299186179425435516543225)
    (x := 351747203276572044214398211263530946351093) (y := 404147971252965496927201110197829982677769) (dinv := 228662495130430316040228531533578091446345) leaf257 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_5 : Nat.Prime 76507744960647622760212454883507365294655877564870651 := by
  apply elementary_prime_step 24827126418095824844740070772490103878875317543667472 (a := 0) (b := 1)
    (x := 29601483445808644068410533653769651422089852080994703) (y := 74453840655964264050339053493442992303998559853251350) (dinv := 22668961469821517854877764409928108235453593352554267) stage257_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_4 : Nat.Prime 12586149345279744471328072877174965903351380002919474267195231547 := by
  apply elementary_prime_step 10845794078237357021415437333454758507583934306737133483596392766 (a := 0) (b := 11857666279808976635814869520593476014730498485110480456421746501)
    (x := 8916952488851928637790726047340985773958245324298646788214554391) (y := 10653202791415976594942759392369804233592191636745343108839324852) (dinv := 1743604177193451057875911959444302286280571200920552455063833788) stage257_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_3 : Nat.Prime 57312428521651570896060264816131978614693664848685272624403884668365217301 := by
  apply elementary_prime_step 56626079327732116158170142957174852642998754164962998208939925406060801272 (a := 0) (b := 15246746210869235510045941677674207139229971903617229342275649646607916112)
    (x := 50849848966928115479386119078486030615324119910442211591004698242433668670) (y := 54892483573609480433064431458233349644403770533147818577768369391777514801) (dinv := 2131767410118137098903981071020742643527465805590130219600654403307312299) stage257_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_2 : Nat.Prime 196563519101852046277083553275650788943152433507463541756513994311468203934803679 := by
  apply elementary_prime_step 133083568769611969986053557643746568268438860708555006342560144194127659597913983 (a := 170229724915096259128072584510235938534296215846929173878731636079419417130983287) (b := 104711574461437360814051251401339264101990240702513957858174344897156711131436648)
    (x := 186018318942435311423576243903628028543499956517950537207369997062199299581662377) (y := 3546689177750939648075416718813058174088611922044520034264961854984249990773079) (dinv := 187521341252863751082539384515979818351666203956654053545501128184913469370961852) stage257_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_1 : Nat.Prime 3145016305629632740433336852410412623090497703686451426927865476407508532422500623 := by
  apply elementary_prime_step 1910101515867131641995848404832657457392709646542761250947150748944597829303731076 (a := 3145016305629632740433336852410412623090497703686451426927865476407508532370832748) (b := 3145016305629632740433336852410412623090497703686451426927865476407508356648389873)
    (x := 293608227910031430417693768508967055423274380421392481785715125306465429234962571) (y := 1359685429823015206734053948677952804123129252301022653128455543359757740996763284) (dinv := 1105961056640299909180301415416795204583208797714920840562324518593831055380854212) stage257_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage257_0 : Nat.Prime 91708675472160090711036102616287632089318911882123915052647394777434521666051350410341 := by
  apply elementary_prime_step 41878712701744304169984540309458610041829737614329625327796387554946874949698107837614 (a := 78110724038015084826895276337274507591540350608441194091656162092227015686940879028453) (b := 31193453274833283820106003968099627856324756040604014455564279549185414147411492182772)
    (x := 40472577587453285327322660747824158394156820740150941037768253319216949058512155918532) (y := 86044522348819609394678301405607228157816264322531234062409353768103655189373056408281) (dinv := 69338996017346909004330739615643082812682916774587864610688064625545333259183536756396) stage257_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness257 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (257+n) - Nat.fib n).Prime := by
  refine ⟨156, by decide, by decide, ?_⟩
  rw [show Nat.fib (257+156) - Nat.fib 156 = 91708675472160090711036102616287632089318911882123915052647394777434521666051350410341 by decide +kernel]
  exact stage257_0

-- Offset 259, witness 201.
def base259 : Rows := [
  (9737683964262198797119,7,[2,3,7,7,313,105819086351765869]),
  (105819086351765869,2,[2,2,3,8818257195980489]),
  (8818257195980489,3,[2,2,2,17,95987,675509459]),
  (675509459,2,[2,13,25981133]),
  (25981133,2,[2,2,19,103,3319]),
  (3319,6,[2,3,7,79]),
  (95987,2,[2,11,4363]),
  (4363,2,[2,3,727]),
  (727,5,[2,3,11,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf259 : Nat.Prime 9737683964262198797119 :=
  valid_sound base259 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_8 : Nat.Prime 2737036527850367460594670651274881 := by
  apply elementary_prime_step 298001169774796953463667415696731 (a := 0) (b := 2041687265191310871479977737553124)
    (x := 950321220117200375993288756676818) (y := 1723327633557607718913218400538058) (dinv := 2647841382248128043637588495649268) leaf259 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_7 : Nat.Prime 41371979447776820741811268660404080511361 := by
  apply elementary_prime_step 10965431875922835844702877126361353730373 (a := 0) (b := 38330650184370585092277839798965106601336)
    (x := 8012779548439504067997122893553441205868) (y := 27796868798187451618240598435381038263220) (dinv := 22443780585392239518957049449446370892958) stage259_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_6 : Nat.Prime 1158415424537750980771349367000335322430789 := by
  apply elementary_prime_step 50741661209455053298418704946260736853959 (a := 0) (b := 745101946075069643715733017678268890364489)
    (x := 653573521285146699433079154450935899250515) (y := 315669490188837165560359832998226060408001) (dinv := 1072606874571991648862360525000310483732212) stage259_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_5 : Nat.Prime 2394663623034768912189743990303408774426161915817 := by
  apply elementary_prime_step 1025222654939985174264384454795093680375227761837 (a := 2394663623034768912189743990303408774422770821033) (b := 2394663623034768912189743990303408696440024803241)
    (x := 550461164269091246682958978138456036061813983598) (y := 1656111081270224311950458529381413848438899280742) (dinv := 280811459989652933724297429234671406461276435664) stage259_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_4 : Nat.Prime 4707339796688075164869094921659283350855708755582693309314629710302297 := by
  apply elementary_prime_step 1504983016002165026112910194596187491172027179902280127096230558099366 (a := 3724722169171555714646883390657619740920864198940410940532991247507729) (b := 243113666639143750326880198626876066447798118463748254587665315930247)
    (x := 90426297845063046354837591546411287750746871320237045975683387304440) (y := 4655742312194471920603335397580984947608491944626081571676535501222811) (dinv := 3130483501531856935194230761829883690469397120322116170416439601844116) stage259_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_3 : Nat.Prime 97197152122015376004217071942420882621867543546935043886265951150791953197 := by
  apply elementary_prime_step 47208618299826623219701207545262186003446855164092250367094928149707039787 (a := 97197152122015376004217071942420882621867543546935043886265951150791953196) (b := 0)
    (x := 34858258379431167070185119888149634897747791481366595507432372636921541173) (y := 55323625002543485236331730549382973781257968317081902351009890886777181313) (dinv := 24299288030503844001054267985605220655466885886733760971566487787697988299) stage259_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_2 : Nat.Prime 16523515860742613920716902230211550045514810476110188132512610796109008145329 := by
  apply elementary_prime_step 6349750950032856782641774702694691661934160908865552733860572319041739131629 (a := 11275737298128557384005155018232020772084702605583082082504490671244602019768) (b := 0)
    (x := 9667738593979237753666201143718210583278625499813617562725272084095919410539) (y := 1546800844261163566672445778829676057082806691177665825682838653521005159634) (dinv := 12249369930810619139022893784379594853009218410823499944156880867282495699837) stage259_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_1 : Nat.Prime 1303628400601496178302199851921574901032324834992268006532720334467396597690675218269790461 := by
  apply elementary_prime_step 571807210296196451515246230541620623311022903422937396651670023354348619821645473201504898 (a := 2352859840512) (b := 737795445525306900138136646446990260332627948960564169697043785257924494890380862826948202)
    (x := 841767510741770737055573633274598271027174574523496750244719764981295024500876930210177432) (y := 887267557586276080022299047785659963663441049596278105696648459986144914851194834445433755) (dinv := 886145101078740157781191006878618223823020735252274351429543261979584838107403158342674558) stage259_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage259_0 : Nat.Prime 609297663643530892791951979990217206693894175329255045990667525308288317672518938767977590366769 := by
  apply elementary_prime_step 378429998903907670602797019446346974953763917964838308227575317589763863714881279211415808380819 (a := 521495186609020020123089041482255001824566981830262105185055822261654148161555349429904416564282) (b := 0)
    (x := 578230281038909036218856053438278809622382086893935834871659429702484447124684978449637718520160) (y := 522570084736578926446929562038848639089082860518782673959759339114592942475924887906350635619457) (dinv := 604010278331840680013213487280623836346479146417208984960128207523896432056968188268900035781744) stage259_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness259 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (259+n) - Nat.fib n).Prime := by
  refine ⟨201, by decide, by decide, ?_⟩
  rw [show Nat.fib (259+201) - Nat.fib 201 = 609297663643530892791951979990217206693894175329255045990667525308288317672518938767977590366769 by decide +kernel]
  exact stage259_0

-- Offset 263, witness 67.
def base263 : Rows := [
  (14293485457640758080641,6,[2,2,2,2,2,2,2,5,23,37,53,61,8117511367447]),
  (8117511367447,5,[2,3,3,13,47,738089777]),
  (738089777,3,[2,2,2,2,46130611]),
  (46130611,3,[2,3,5,103,14929]),
  (14929,7,[2,2,2,2,3,311])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf263 : Nat.Prime 14293485457640758080641 :=
  valid_sound base263 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage263_5 : Nat.Prime 192998885703216874584318451561709 := by
  apply elementary_prime_step 1588997127272433724695626706807 (a := 192998885703216874584318451561708) (b := 0)
    (x := 137341158700957499997130867714516) (y := 182188047204879176963885344334901) (dinv := 48249721425804218646079612890427) leaf263 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage263_4 : Nat.Prime 79733243652798580980834717345247222061 := by
  apply elementary_prime_step 32497915639842855576868016796848262780 (a := 79733243652798580980834717345247222060) (b := 0)
    (x := 51649258407246706717646084230339887063) (y := 19605088355909564059913277608542608429) (dinv := 19933310913199645245208679336311805515) stage263_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage263_3 : Nat.Prime 8292257339891052421837624018751778525221 := by
  apply elementary_prime_step 1902850499389544379636639330466319026919 (a := 8292257339891052421837624018751778525220) (b := 0)
    (x := 1222244426523255598298419894777091727133) (y := 1599140823020571736139092055684163412766) (dinv := 2073064334972763105459406004687944631305) stage263_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage263_2 : Nat.Prime 130487298229476046223420960875456471792954209012778061681 := by
  apply elementary_prime_step 79532714816706737370139668061415011235660364658961158913 (a := 75817220091792743305114417952992470554589780250884391093) (b := 0)
    (x := 74376093245872686877356328174864434525276807515156742512) (y := 57784591160951063259845062866109103579293926966359592139) (dinv := 89716855821481710966769730898849147372296882009330040243) stage263_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage263_1 : Nat.Prime 13029011365362955579093090052464004029145728231637619358539936803 := by
  apply elementary_prime_step 2136565846926661272563558168194925839072979695569849850480446938 (a := 13029011365362955579093090052464004029145728231637619358389408803) (b := 13029011365362955579093090052464004029145728231637618729132192803)
    (x := 9785255301289479229031789793269405729120446303684119863458589181) (y := 8360854303311385734862572901299087714110664924089071550047991017) (dinv := 9401033217495111597674764982142266044153003723265938284658356227) stage263_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage263_0 : Nat.Prime 413462646668428032346940119724892718502248750418536685532541816539587 := by
  apply elementary_prime_step 100352763238149304185980919491447092356867859109653146436832907829927 (a := 413462646668428032346940119724892718502248750418536685532541666011587) (b := 413462646668428032346940119724892718502248750418536685531912408795587)
    (x := 98612485498037260578907558838099977172217561552360011079730803798446) (y := 367201478953612812505910574623057007925015582676385007854213100664386) (dinv := 12500442073261996910210946698389767284814039356132703459403765723862) stage263_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness263 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (263+n) - Nat.fib n).Prime := by
  refine ⟨67, by decide, by decide, ?_⟩
  rw [show Nat.fib (263+67) - Nat.fib 67 = 413462646668428032346940119724892718502248750418536685532541816539587 by decide +kernel]
  exact stage263_0

-- Offset 265, witness 119.
def base265 : Rows := [
  (1401973148129352510731389,6,[2,2,3,59,240098029,8247414902059]),
  (8247414902059,2,[2,3,3,458189716781]),
  (458189716781,2,[2,2,5,51157,447827]),
  (447827,2,[2,31,31,233]),
  (51157,5,[2,2,3,3,7,7,29]),
  (240098029,2,[2,2,3,20008169]),
  (20008169,3,[2,2,2,379,6599]),
  (6599,13,[2,3299]),
  (3299,2,[2,17,97])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf265 : Nat.Prime 1401973148129352510731389 :=
  valid_sound base265 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_8 : Nat.Prime 435743068250640873346645245577 := by
  apply elementary_prime_step 335811159804401701574496718333 (a := 0) (b := 75884466108585476823578552541)
    (x := 255501343492775754815643526845) (y := 302279431891622739171075911683) (dinv := 223683033668053831015575392816) leaf265 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_7 : Nat.Prime 313433560778616430723409407402803097963 := by
  apply elementary_prime_step 143461025091743232025491197889366322619 (a := 0) (b := 238734917931703433163755574795477680983)
    (x := 280015905184187175279365377410011440502) (y := 163560284033673569699946828153267643581) (dinv := 305461182179437424212835692098884151301) stage265_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_6 : Nat.Prime 1298555242305807872488735222785570568139623 := by
  apply elementary_prime_step 409454956401758040194398993348305418560574 (a := 0) (b := 253772129497438290352426260150397076990278)
    (x := 1111264611716642512969338829434165573507742) (y := 996798645476166243425602657329809937929430) (dinv := 893053347676708383964807358039734605480192) stage265_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_5 : Nat.Prime 16916279141517759154910495746109158792964217781 := by
  apply elementary_prime_step 7579740944115157440043691204245405232023521510 (a := 0) (b := 7606778102279744337687124137875236174727021560)
    (x := 9596904587481289539280574377645228377251615461) (y := 10104218880833513117007992922055630580741143705) (dinv := 3788048589683451663082273749616643944058766421) stage265_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_4 : Nat.Prime 325701105059468985963295710348734567155424476950997293149 := by
  apply elementary_prime_step 215298853495034730077492127086984020273257702160049113591 (a := 1) (b := 0)
    (x := 190372589885608758862795399540194394098517068382241728315) (y := 324561935317814629955104873392635083064230954954744764754) (dinv := 244275828794601739472471782761550925366568357713247969862) stage265_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_3 : Nat.Prime 1668926335239645268850467402580776508728594585221906995106072317 := by
  apply elementary_prime_step 176034821342985357373281680859429486637075952739407275685984650 (a := 1668926335239645268850467402580776508728594585221906995106072316) (b := 0)
    (x := 1641633699903798182294144036982826979625042021919651803527938470) (y := 91351321160517630783056396683376485760494030217303419545697879) (dinv := 417231583809911317212616850645194127182148646305476748776518079) stage265_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_2 : Nat.Prime 26702821363834324301607478441292241698769559632842574722689251869 := by
  apply elementary_prime_step 1437214506876742844955819125992405564128072629579871487156562461 (a := 26702821363834324301607478441292241698769494631130592665594083869) (b := 26702821363834324301607478441285862952774509217202045818431715869)
    (x := 17667875856725312821613231579111778535061849709556620943795487143) (y := 22546559055831464213797239689566554879640172172599358097133771158) (dinv := 24911502334549595482961699615881702812396855604397419629388467679) stage265_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_1 : Nat.Prime 1586572668741687355287449348812570593047772128946284639089701934851998967707 := by
  apply elementary_prime_step 1259464734636581821824239054830638777217972832317094308786194108565562857558 (a := 1586572668741687355287449348812570593047772128946284574087989952794903799707) (b := 6378745995050415640528904257536000)
    (x := 628780993242547164542099499113727395938079928971079546304089044093718803798) (y := 571293222285000087612284477147176729895432749394721636982309025230149509677) (dinv := 248331235284051873294654666655765113316167788143708865945382750083699537131) stage265_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage265_0 : Nat.Prime 79757008057644623350300078764807923712509139103039448415241611011642851062550607 := by
  apply elementary_prime_step 79452797491977543819208727150799257340622837299248016892795975772015978727101129 (a := 65930909052092680976767990440722539372410873266764292649824468115055057571485227) (b := 10967047545666815862833967324781987053371085890040877824395532892712574682220209)
    (x := 4560193571642283041293459715091357986259909294400456431152340695324899465181273) (y := 65407189169615842623993017601386821975748493274862475841189843579420494976038329) (dinv := 63423810392248486116581652912283376619312617766955637931065176429557349346467926) stage265_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness265 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (265+n) - Nat.fib n).Prime := by
  refine ⟨119, by decide, by decide, ?_⟩
  rw [show Nat.fib (265+119) - Nat.fib 119 = 79757008057644623350300078764807923712509139103039448415241611011642851062550607 by decide +kernel]
  exact stage265_0

-- Offset 269, witness 463.
def base269 : Rows := [
  (15223493430946069,2,[2,2,3,47,255947,105459371]),
  (105459371,2,[2,5,23,29,97,163]),
  (255947,2,[2,127973]),
  (127973,2,[2,2,13,23,107])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf269 : Nat.Prime 15223493430946069 :=
  valid_sound base269 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_17 : Nat.Prime 861979487799435415481482087 := by
  apply elementary_prime_step 537294037561938400523564405 (a := 0) (b := 409446275874603476523337651)
    (x := 424115151123338727281892762) (y := 125541154462286008073088209) (dinv := 328970963539537546182437853) leaf269 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_16 : Nat.Prime 15881489077496014265952502316426103049 := by
  apply elementary_prime_step 12571698435770352755032869590601033603 (a := 0) (b := 11691605787158843785018445748177064598)
    (x := 5393813832276249123745791294937712766) (y := 13117707362164181316492788277003290161) (dinv := 9629528412173064582335484465115770915) stage269_17 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_15 : Nat.Prime 79939963491574338374034682966893326877135286770721479971 := by
  apply elementary_prime_step 79600003772533749847510475162505186826506078842640346283 (a := 40987597915636346537888467396185573806804177456273285576) (b := 38811103428459911853303128193303437310260655674987207825)
    (x := 67449754340741782470758129932013825333646826609571341376) (y := 70147054132957046465497176175077998981270826209640876990) (dinv := 64303534937159277939590210752832544766122819579253085038) stage269_16 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_14 : Nat.Prime 5683943005334297655667542028751931313626666581642578443091730891 := by
  apply elementary_prime_step 4921890235757997670448419476349808942537271684262808003686587411 (a := 5683943005334297655667542028751931313626666581642576090231890379) (b := 5683943005334297655667542028751931313626666580252094745985311179)
    (x := 2655423701208176563336636801514709256822526669254877826698109524) (y := 2292927977642550758295124432361634471255309683137018373854724761) (dinv := 3136888807261482456140754501788203851359438522474884668558125074) stage269_15 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_13 : Nat.Prime 63534467705772533799914924557048442370469070307762914609665687172802078403 := by
  apply elementary_prime_step 23735101835165259886906237963674503676962571086901657954331124222404483091 (a := 63534467705772533799914924557048442370469070307762914609665687172651550403) (b := 63534467705772533799914924557048442370469070307762914609665686543394334403)
    (x := 57573071276990794855691828752757073555095987114055944749402698197781277505) (y := 53057005684123200747214811317935810156624480509075608509370917925708112908) (dinv := 362128446627554210942906360922028336781668306678556870019884114248646934) stage269_14 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_12 : Nat.Prime 1016551483292360540798638792912775077863740311666044505785498522050088336077 := by
  apply elementary_prime_step 737012605925896292886460505386990087046183760017830232786805664002117494480 (a := 1016551483292360540798638792912775077863740311666044440783786539992993168077) (b := 1016551483292360540798638792912775077863733932920049455369857993145830800077)
    (x := 354398774465180629688398500523522371680963556684831379970518977065645294542) (y := 463381987634228625516952520129410123245786903683617372032404327204813413685) (dinv := 787704830226303590240221030276729294328635134134159081385248868498596110293) stage269_13 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_11 : Nat.Prime 9451409780043354560007241747159970367489765406554031425845161471955357507664697669 := by
  apply elementary_prime_step 6213683775616924131292885621249853502371989588414420258034471745658779697346149702 (a := 5112278353112052098242985354961711947433865047630120370568790225341836876622455449) (b := 0)
    (x := 4318149246911244857350187258441741498802249493153019825446731816323921492471850239) (y := 8746949855713386288021007027241366720682479296138368965775320273659376852633250812) (dinv := 8366626923310528944566177649110405762475790316823053662026068660301977349904137114) stage269_12 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_10 : Nat.Prime 215124010574055795308052829769195443532952924695414479757877028137716996943257022539425381 := by
  apply elementary_prime_step 131933980105292203337478570386957377985230607944114389325437623453065829419702988787038020 (a := 34299572446785029877968750472320247180741980948496136302682832665739050076830033922057939) (b := 0)
    (x := 199782623788459493279580200131738969623102935935763678715540786766817733282659735970203136) (y := 155294193494051773463758946013800700411111413627342839240895931950374476426961599663293727) (dinv := 62355895755210206296505395060378922678423726410977654015139965200864011755021764115370830) stage269_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_9 : Nat.Prime 125805540211021907824395873787227282287691442426918039845137964377221152849137893045627906244946929 := by
  apply elementary_prime_step 82898435921147475311534945367448012507509143020849910141331935589717623892141873363961486247265196 (a := 109815449917136880244668343800268807210120691240657110725420024256215762447977421340031348551335314) (b := 86583456577335258871788131493582867174257760525116737670600243021889082790686920451666518326598797)
    (x := 125644177391160590383500653423297582502569670930329915925087375521522234633378373057855513039803998) (y := 120362070391784132831398210364957758757189280334393711596037943864947964731140773855719645489151492) (dinv := 28753936032363789713551969524680007087879139120906520698007649626902072902769304594953687011181849) stage269_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_8 : Nat.Prime 511563825006208293294138413146579001925769955092294467098600026073600298567045329341396283726579549508868369 := by
  apply elementary_prime_step 9662676975322225798922126289932596275931908030411198583630711950806755907875956753392915657486205463623214 (a := 483226186432176289360064984369347552023019837804803292935580239548352267925797115057218240154881260953054535) (b := 410264679025888066584826718302642223735543161896988260441204780674342309767292925989806608017991716431165660)
    (x := 481316383298039717370723714241895054254960000311217009851876393290529591100914446583172582957375664075004823) (y := 141524449636267262927953219170732053839325074333063727318277447282979398401397673160529452750900036127316576) (dinv := 457004090055346061525433906717013596378276666931558372971546875229536417152208694584285350838922861826680791) stage269_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_7 : Nat.Prime 76707460868205914954576172636090081601763427456224278458559379731177392923092008022567728475384274681785258609339 := by
  apply elementary_prime_step 59579673215308545741340893079018591509494480398434404850119452937148505338440485797286086655245732701679755990914 (a := 0) (b := 10055031014703411017831519897050053515914811683781976806963079534566866781280046350710292710273650271805857170605)
    (x := 46238867931963287631935147372088382730368669035662308015607354146333456423825048905105208454467198880460541185305) (y := 16588667271750503151834305569583448749270218658964515793224142222918288705001493300893278015919986634887049435213) (dinv := 23911105815533244460790517620123948577278708262263740729939677575418290335488374910233376072473781376811756663755) stage269_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_6 : Nat.Prime 1619112855660490953084490567971059361299992977804678179168796947825853859755584913469809784937995162683692689389569403577 := by
  apply elementary_prime_step 1616580470372241167128961756718376333912923619047562974084577905943846746910144379022920613059065935701794815150880484461 (a := 0) (b := 388160826578240763444703308060494765880794455989586604557224235400026896416040987871981684167273364147138957626798479543)
    (x := 463588610099604389373212793244156920650996985151932208023606972986855187956839241375997470904645431942219068227588629506) (y := 726828810972529576540689211726525187299384264307674364797112321690120930431043061915610613318558345762806326088755011017) (dinv := 903351666577550012971817086342353498437675188521463668532133713823136130219703917437517251929495150599336670507350733068) stage269_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_5 : Nat.Prime 37239595680191291920943283063334365309899838489507598120882341853321413736893977868947233455926650185251406737625509543557 := by
  apply elementary_prime_step 1810782649022327376769572559228751954608866528098441052271220732912647894994416735319678116701588215964618517441708850679 (a := 37239595680191291920943283063334365309899838489507598120882341853321413736893977868947233455926650185251406735272649703045) (b := 37239595680191291920943283063334365309899838489507598120882341853321413736893977868947233455926650185250016253928403123845)
    (x := 22427308542491469061395245792476524625277069879607493168137991520920360219323125286498499941270686648377352987614854399934) (y := 28323465021829720805104082742203219845279827550009645949654946675039440447821634169135578850864015625027990456842571135324) (dinv := 18224044080119146468918354677859022260736625960629711868931178306891647052407222556027026192411319721598715240429399391115) stage269_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_4 : Nat.Prime 5474220564988119912378662610310151700555276257957616923769704399661975776925075791307540819928202997791539180711027079612851 := by
  apply elementary_prime_step 751106424989961987594640057749270262609363742281344262203050007087754452905106695368580343387093617124627819699205065409481 (a := 0) (b := 5269787211886721073313506711941384284797365851663583955920101073963099427865769001088792639356187096989512024730438943946202)
    (x := 3477117498085354084102600953411697882059038314283658136416528624572915867884665233869864926404593693458243911353534710347199) (y := 2329998284934415339881334273022957498492266350506675066949408916828140161427130137525427937059964334582192070270575437343575) (dinv := 2155156213476190459359527752894922912189506654336938929770561210779758339205997969525494859940378952702794029628871186093054) stage269_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_3 : Nat.Prime 1199379741319108080512596865209911232022431598129061910208376374835255798597974633972651207192686769401677188323645157463384453323491 := by
  apply elementary_prime_step 575653633695630349440748881404876141182507752868596268001643445290573178857457829022418047680329088529072405106586957617671398698996 (a := 1199379741319108080512596865209911232022431598129061910208376374835255798597974633972651207192686769401677188323645157463384401655616) (b := 1199379741319108080512596865209911232022431598129061910208376374835255798597974633972651207192686769401677188323645157463208679212741)
    (x := 933594912943707312913939704569948824329104094193236116040048545699712720919852931220886003415595344015092635572896469338140548180411) (y := 1142823947999349437804750471189674520153127666648129309359626974822444976761814634928465968034760305734490426643651786838920230879519) (dinv := 436728987299707093688570360061558602210488930776393053446780790166013076171194101091453218723195659037300297103028805632629012555555) stage269_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_2 : Nat.Prime 11243241076654878741770450400703023304957085873177152771187736986870428867205956610978571212021147871253720747345227906215593975624271305050097 := by
  apply elementary_prime_step 10732877433507862114478979227075594663283324862165558685409045957760986124892256745496135342662122971964574896008090649436781405597570962573410 (a := 10137097433619894580650221087042704860076600660793440183448180513862394876980793476894219315676473791674145837435541349745704024216512610742131) (b := 3663157609182010443641165239425145999356469546545533395441202144453889540590570290952342775699705484556584722267588094736208189406073363030098)
    (x := 9392090374691965715371721139699981276068392589765505266448884923738010858962878405024243979475614180128196915886567393321101660050736979832028) (y := 10345159891687907806784307445951930915829121662665980440115596915882072370592646930016943625226687700737107079407554450555970677260850613405405) (dinv := 9880621474997426287240834846371676361587256219351231230120399210628576054511874390465504745154752339432589708069390429929338915082768568987476) stage269_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_1 : Nat.Prime 4542269394968571011675261961884021415202662692763569719559845742695653266549865757583182535099576032614155210171973504946175772984369748838270753 := by
  apply elementary_prime_step 4173089287212017681589173365538339248407852868319395997379036577066541518653063424041424917565932608590147158441152066446425536385916705107108198 (a := 278233872775157294921746484101335955693322389966961111806545935917683264144874662144855286811378801296869660667971491774732235168328827806970831) (b := 4184434917323335876838294181821991938507803605748108415024737023740734206959774102173828468435597001192723520245171304151199939200226017802797648)
    (x := 565101812923370342238317378903558189902257545382335453777740427101743746470953772093220796172674643513480472862747215730615337881060919363284674) (y := 3485460043071337448913298345145469472410889501391647081813934916369540798811169508556863293670057820192568766198862798536459910121197257272152768) (dinv := 229656176613573034916407109081189384971163738023858245091682300493499266140174554938709344264185100142487017562765198020556549841845873225811409) stage269_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage269_0 : Nat.Prime 426056956614765925644437233718383606780704477542812045556262057413568500574423426376270113029246837281011761963692521166391232923936205967531165437389267 := by
  apply elementary_prime_step 56830791395415432383062355131438878939453459788597289621899827880427907749884402306257343489707164781323709557381814627719457029106284787310873595719184 (a := 426056956614765925644437233718383606780704477542812045556262057413568500574423426376270113029246837281011761963692521166391232923936205967531165286861267) (b := 629407744000)
    (x := 360774003617342665654966063440277430108803002568857830469059843725762288236099289720400208156717761583518380121723182897408794906078755446091556320914849) (y := 17220618092442185181212220217064864908198181248834614956227326739607395472969992659450185905387822848010456302159429391166992114570519459381069706785514) (dinv := 299066553943528549576399126326110024453444716157072771799533131277411590929301525873895158198778172464854397497500842994886005999791452470122289516606983) stage269_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness269 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (269+n) - Nat.fib n).Prime := by
  refine ⟨463, by decide, by decide, ?_⟩
  rw [show Nat.fib (269+463) - Nat.fib 463 = 426056956614765925644437233718383606780704477542812045556262057413568500574423426376270113029246837281011761963692521166391232923936205967531165437389267 by decide +kernel]
  exact stage269_0

-- Offset 271, witness 20.
def base271 : Rows := [
  (89139184108676417377,5,[2,2,2,2,2,3,3,35803,8644835794009]),
  (8644835794009,11,[2,2,2,3,360201491417]),
  (360201491417,3,[2,2,2,13,59,4787,12263]),
  (12263,5,[2,6131]),
  (6131,2,[2,5,613]),
  (613,2,[2,2,3,3,17]),
  (4787,2,[2,2393]),
  (2393,3,[2,2,2,13,23]),
  (35803,14,[2,3,3,3,3,13,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf271 : Nat.Prime 89139184108676417377 :=
  valid_sound base271 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage271_4 : Nat.Prime 24522556844165656733777033715343 := by
  apply elementary_prime_step 6703873967714326994088135740598 (a := 0) (b := 1)
    (x := 3385680303409272338308099580117) (y := 16912995901504134271323003431004) (dinv := 9990671306882304595242495217362) leaf271 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage271_3 : Nat.Prime 101342391994995591375225102806874921924006475069 := by
  apply elementary_prime_step 96724027955576266040826141083044266305856682427 (a := 0) (b := 10426629966795408453171582943926854523298199942)
    (x := 20312751613500787959601932848617643034935675264) (y := 92988023971712486142417554194213501967712962053) (dinv := 31577015291477427557761162044359745552077232256) stage271_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage271_2 : Nat.Prime 349428567598744799061776158139096391886140097352543 := by
  apply elementary_prime_step 207598144405984145507619366071652429645264067072985 (a := 349428567598744799061776158139096391886140045684668) (b := 349428567598744799061776158139096391885964323241793)
    (x := 217981633106036502136530776599501064752673687096530) (y := 106176174368316795150106228659556045129888060200368) (dinv := 312970861637736723347588225198990755965837172777117) stage271_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage271_1 : Nat.Prime 39135999571059417494918929666604218414894296315984077 := by
  apply elementary_prime_step 9710964257061061097045008076730959502363766118585673 (a := 2352859840512) (b := 15825661435199576187601098392313773003360504865272833)
    (x := 12361226702687751544781279066741734114808875536183476) (y := 10544239628170507409497640646139857242268190848770838) (dinv := 38886813688539063268497544267821166786035418884862396) stage271_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage271_0 : Nat.Prime 2923602405716568564338475449381171413803636207598822186168469 := by
  apply elementary_prime_step 1151178571390508702921977484787428645290740438108082726198010 (a := 3391094784) (b := 1563145527420299196880480625515348821379806224116392216144537)
    (x := 2447838037510227387331182576565599982614367874102656908476936) (y := 1494731327130833366705655676293733225310253010161051259945897) (dinv := 745185902364615301398245763778204159917892398924205426417417) stage271_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness271 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (271+n) - Nat.fib n).Prime := by
  refine ⟨20, by decide, by decide, ?_⟩
  rw [show Nat.fib (271+20) - Nat.fib 20 = 2923602405716568564338475449381171413803636207598822186168469 by decide +kernel]
  exact stage271_0

-- Offset 275, witness 12.
def base275 : Rows := [
  (7331235775206870744307,3,[2,3,3,23,29,137,647,6888965343709]),
  (6888965343709,2,[2,2,3,7,127,439,541,2719]),
  (2719,3,[2,3,3,151]),
  (541,2,[2,2,3,3,3,5]),
  (647,5,[2,17,19])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf275 : Nat.Prime 7331235775206870744307 :=
  valid_sound base275 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage275_3 : Nat.Prime 334108790635128955335235643881 := by
  apply elementary_prime_step 184575791129091822502725878406 (a := 0) (b := 90471219721024146915099728895)
    (x := 286481722222745498833390637133) (y := 79869867026463679201778901392) (dinv := 251564032640593384864322247599) leaf275 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage275_2 : Nat.Prime 9114153699735682819226107476896839 := by
  apply elementary_prime_step 4267865666889479473278265429023480 (a := 0) (b := 5377247505309637778487662682093056)
    (x := 1042469732638187049013697520092591) (y := 6405510246799921305061433283905839) (dinv := 6020174917933386061976148039954338) stage275_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage275_1 : Nat.Prime 89626104287910803092641491229013517292366715959307 := by
  apply elementary_prime_step 58688277645771071696162411786955703187906776031901 (a := 0) (b := 41547651747235208863173115214782633640879110059575)
    (x := 15239811613196535071120520945091010448018932320768) (y := 81520785952086691083561517528913876107212994648932) (dinv := 61123980248111027212065097600057122065285009916186) stage275_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage275_0 : Nat.Prime 426547842461739379460149980002442288124894678853713953114289 := by
  apply elementary_prime_step 95200243963481369554966654469414886244946274116159526840628 (a := 0) (b := 1)
    (x := 124657544101207393811208826802208352499008005605595044713792) (y := 378093640435470630053035532717699326953355657130285050240289) (dinv := 268567160068502572252687024445982181411970723722708785294182) stage275_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness275 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (275+n) - Nat.fib n).Prime := by
  refine ⟨12, by decide, by decide, ?_⟩
  rw [show Nat.fib (275+12) - Nat.fib 12 = 426547842461739379460149980002442288124894678853713953114289 by decide +kernel]
  exact stage275_0

-- Offset 277, witness 213.
def base277 : Rows := [
  (292638595425497467,3,[2,3,113,3879751,111249497]),
  (111249497,3,[2,2,2,17,818011]),
  (818011,10,[2,3,3,5,61,149]),
  (3879751,3,[2,3,5,5,5,7,739]),
  (739,3,[2,3,3,41])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf277 : Nat.Prime 292638595425497467 :=
  valid_sound base277 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_11 : Nat.Prime 90716762489276406540603674873 := by
  apply elementary_prime_step 22657305279950326390930063516 (a := 56080516987770533856066830798) (b := 16505975742185258036120079536)
    (x := 57736283254549863845756261207) (y := 26238489237268671449921807261) (dinv := 369515947112168967765117920) leaf277 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_10 : Nat.Prime 1414929312393269152347244460756810086457 := by
  apply elementary_prime_step 950759891700501381810722720355554149540 (a := 1) (b := 0)
    (x := 430312343291193571416067786576847216872) (y := 499271240077830847477304888728893513355) (dinv := 1061196984294951864260433345567607564843) stage277_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_9 : Nat.Prime 51306471640688478865971413992620700428913650307 := by
  apply elementary_prime_step 44269915520844536254835351132821283710036815550 (a := 51306471640688478865971413992620700428763122307) (b := 629407744000)
    (x := 35053325447094932024929638126244811150193871535) (y := 50919809497109096161854188743833564327548511670) (dinv := 23462175301617393836131797977512706512789017661) stage277_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_8 : Nat.Prime 14268323409449387073801949596894645269388223497398463915273757 := by
  apply elementary_prime_step 3534580149011430768406058999054635327520074739868775262090161 (a := 0) (b := 1)
    (x := 13715919916900042916082701922516782555264296488238254120589358) (y := 7934590414592878763509822540908530279017330206959574969154116) (dinv := 13739866986877187552550025537750399148299770775272594881374729) stage277_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_7 : Nat.Prime 4158830272901300497744760743352344179944489184135049127362677115866259 := by
  apply elementary_prime_step 1208595197903497241245652230547756460031679886643086231756286775167316 (a := 0) (b := 449681887785760014994655766305036865356725628205482221652669453331654)
    (x := 187109974971717211211185375873861608399957648841174151453788430069597) (y := 3914247548528428640793044203806037413191443641452230199674068088832995) (dinv := 958843673606310340802136809042629398574483657972416246794028909737340) stage277_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_6 : Nat.Prime 564964616082822968717132512702185899801983247837544906783365013945639003677 := by
  apply elementary_prime_step 255519359475478154269925000635292949281566720690917677666291806570447289003 (a := 57442926290986680240329035730597374203432201755350622703580643464569661201) (b := 119664869289550972835272295262397069604513028212722381273151365561949555384)
    (x := 293763463677796712966024958190451030008280296471486600125048276709535981872) (y := 362365860809340280375302071373527345893277685171164901896873874246252369032) (dinv := 91242826279778642988909375117107498642079831771271348969478896075430606076) stage277_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_5 : Nat.Prime 1129929232165645937434265025404371799575959060405474093829189486758875811659 := by
  apply elementary_prime_step 600128972017079501857955493815738682847376632183299402436994996069431411281 (a := 622738402522309705256431938317785213709628474177166764109284567789795271608) (b := 576402235755001882478230483266939675175459048578826257927402149352614139167)
    (x := 5990571906878898349506541634417498062442000086511322144704153123462315173) (y := 916948943016743066976081818817816815599671381758909438611972911523754967647) (dinv := 504227826074497303997004091011593254593337850291245747094448231939171533781) stage277_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_4 : Nat.Prime 50502187031643545173624475310448397582033282497360792622427985979689856159356433 := by
  apply elementary_prime_step 3008833048932769371653948848973501741204731540422414660509681520295094578370674 (a := 31088516419983904918674038565545632963664180124353796658752543846928768580491888) (b := 25032326431415646070807221656758416039302470677375417845899997537551544089808287)
    (x := 38161298479064885735757347843673020443568464404172508812083935371154663975673294) (y := 30650005393852755881487879733488736264350267805006503411136300875883710956565337) (dinv := 22314307964679743454789437849967605943220390043623314330781384809728441021251271) stage277_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_3 : Nat.Prime 5252227451290928698056945432286633348531596884276640836692262244821049668500750021 := by
  apply elementary_prime_step 2244663446685781254758766936747499720377724564313662618588491486914506651217471395 (a := 5252227451290928698056945432286633348531596884276640836692262244821049668500750020) (b := 0)
    (x := 1042319134224914078157846133245210895440298871912749492816116333883891900937331371) (y := 3597853595182292956515661676109670725800216772588965114493069619882933988218498527) (dinv := 1313056862822732174514236358071658337132899221069160209173065561205262417125187505) stage277_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_2 : Nat.Prime 1868133268784962683039686579137438895939112501804383284808737247416319771143979426523883 := by
  apply elementary_prime_step 1560242447714247253057171402826701870739474622391832240719226832838997036404463486263023 (a := 0) (b := 1868133268784962683039686579137438895939112501804383284808737247416319771143979426523882)
    (x := 1183243056546063346544657691773740194354716907616892854850796730505710864694163501911030) (y := 1264115446787049439440984540968276714941001316897008275500340941279095044929668707441287) (dinv := 1591372784520523767033807085931892392837021760796326501874109507058346471715241733705530) stage277_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_1 : Nat.Prime 755774720826083660311090157358561241264476528894233112502385443249189382537502272649776026677569 := by
  apply elementary_prime_step 751795929374907256743152526232844304716043162705424787830357588339940262752096039373660959906186 (a := 607738703684596377391090075162233195520422071118724939076919421089224128336230624186307310215750) (b := 725985598500276698190802703569104309831272928094234110016871810883484541291843504256269524307148)
    (x := 70002622836607846904870164646051422990169112974099747720830989338236959404881758969676758747718) (y := 117621948044582482401809965042817081447321477769698548930449556758312877890275061032619144725415) (dinv := 527683107974947515648506248448962709985936719878455543395678756127602181520980913257725952167908) stage277_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage277_0 : Nat.Prime 1133597084613134447271848482284309025629966048359864130559903206751697368841023886440145105727330979637 := by
  apply elementary_prime_step 88837585113067514344575917373775085132682952892296360488331647159119331759477439792539137013855240317 (a := 351137722995264979075838848798767070531269740992137174126862992692175566434177429775196331632379088909) (b := 0)
    (x := 204388670196245171467079565555387910449088960051894961420041676494144034984017643757244305206657996686) (y := 1081307518148367864099451864502750277750768258964866315321372273972489032386926251531628184072182503584) (dinv := 937982244208667080222846073912923536855291971517932391451643153236816918239312272273907912203593006955) stage277_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness277 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (277+n) - Nat.fib n).Prime := by
  refine ⟨213, by decide, by decide, ?_⟩
  rw [show Nat.fib (277+213) - Nat.fib 213 = 1133597084613134447271848482284309025629966048359864130559903206751697368841023886440145105727330979637 by decide +kernel]
  exact stage277_0

-- Offset 281, witness 12.
def base281 : Rows := [
  (1753198180872127540612141,2,[2,2,3,5,29219969681202125676869]),
  (29219969681202125676869,2,[2,2,487,2293,20507,318995548241]),
  (318995548241,3,[2,2,2,2,5,3987444353]),
  (3987444353,3,[2,2,2,2,2,2,2,43,191,3793]),
  (3793,5,[2,2,2,2,3,79]),
  (20507,2,[2,10253]),
  (10253,2,[2,2,11,233]),
  (2293,2,[2,2,3,191])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf281 : Nat.Prime 1753198180872127540612141 :=
  valid_sound base281 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage281_3 : Nat.Prime 916973491343366089412131164913 := by
  apply elementary_prime_step 429803770484653429003329829838 (a := 0) (b := 261156876644005885382724241268)
    (x := 395858970241137026191036987496) (y := 384977515589686004006987826483) (dinv := 268483153186128731571663748777) leaf281 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage281_2 : Nat.Prime 5970772214362713702942266250276361574693 := by
  apply elementary_prime_step 3742774612819948050167896811526869937201 (a := 2293997975759494148947850214147554581533) (b := 0)
    (x := 5421963464249083825584882208026425424590) (y := 4986893420872340808781396802641153068360) (dinv := 5051578654711908814443662241244159826403) stage281_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage281_1 : Nat.Prime 326329141033615357497827960251004601331363765279966463 := by
  apply elementary_prime_step 63811108718607334092472657406419760208775040005737817 (a := 326329141033615357497827960251004601331363761888871679) (b := 77986137112576)
    (x := 168943666622161492913607999791486818460098915749042261) (y := 323226578271447466930940781267715978082069289225945458) (dinv := 50982034194038050576917041686624726327890063285196331) stage281_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage281_0 : Nat.Prime 7654090467756936378415884538348976340768064993978954512095669 := by
  apply elementary_prime_step 986690852297616665091236511906590688023902094172802114070262 (a := 51667875) (b := 5513756501603424880698932256272295532429487938756209258824428)
    (x := 5772359539333222977164960005471645042311892939188621255543440) (y := 1842840925652506446545076700909006004255420455836163364270514) (dinv := 5909828617948254043583708112837948376028286064124068814195405) stage281_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness281 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (281+n) - Nat.fib n).Prime := by
  refine ⟨12, by decide, by decide, ?_⟩
  rw [show Nat.fib (281+12) - Nat.fib 12 = 7654090467756936378415884538348976340768064993978954512095669 by decide +kernel]
  exact stage281_0

-- Offset 283, witness 33.
def base283 : Rows := [
  (3277922518677743607577,5,[2,2,2,3,149,181,5033339,1006158539]),
  (1006158539,2,[2,7,11,29,37,6089]),
  (6089,3,[2,2,2,761]),
  (761,6,[2,2,2,5,19]),
  (5033339,2,[2,2516669]),
  (2516669,2,[2,2,7,11,8171]),
  (8171,2,[2,5,19,43])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf283 : Nat.Prime 3277922518677743607577 :=
  valid_sound base283 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage283_4 : Nat.Prime 120522409322554900649808592561 := by
  apply elementary_prime_step 42732603044400715357750391276 (a := 0) (b := 92656933893727981679351401167)
    (x := 80455621018845712007494928196) (y := 13166038720543599760739638535) (dinv := 67111667372002928292514423835) leaf283 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage283_3 : Nat.Prime 1002221088381419754605290186746730333 := by
  apply elementary_prime_step 320187832141220312110258019085766396 (a := 0) (b := 437649660956714352781543209626070491)
    (x := 671020624330238198609265212144028862) (y := 633479565934853738727733460567834743) (dinv := 394552499600134398926403774448524354) stage283_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage283_2 : Nat.Prime 1637313872467600395186782955678451069415720857 := by
  apply elementary_prime_step 1532955550334327302251649839906659755730874728 (a := 0) (b := 173243825163028919138817676732003881827460189)
    (x := 1384179657740972782287296845370331577436537329) (y := 294671527364710773093419713934738951509441315) (dinv := 316748487890865198159428046801882380836473391) stage283_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage283_1 : Nat.Prime 697577575364821148369328928242480466264949047567697 := by
  apply elementary_prime_step 200809933108748453518263360163561752293814826872375 (a := 634856162638566711230519829693768050223833668858988) (b := 0)
    (x := 231643722301729561739936936407663376427021960688379) (y := 62181086810291136437094565695334974653644064723832) (dinv := 52004825962521249316587137151480486806124536314839) stage283_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage283_0 : Nat.Prime 490466463202844446442404046536715720760753273372111614880761165009 := by
  apply elementary_prime_step 310590975620236878888163958052541215888902251600680587823185379214 (a := 490466463202844446442404046536715720760753273372111614880610637009) (b := 629407744000)
    (x := 349023094343737950304327151582906403919735499817078917331715586351) (y := 69790696169791241872174642182877006724946248348950542900191905191) (dinv := 102618472274174300756298085391046204571409092807159941911503768657) stage283_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness283 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (283+n) - Nat.fib n).Prime := by
  refine ⟨33, by decide, by decide, ?_⟩
  rw [show Nat.fib (283+33) - Nat.fib 33 = 490466463202844446442404046536715720760753273372111614880761165009 by decide +kernel]
  exact stage283_0

-- Offset 287, witness 303.
def base287 : Rows := [
  (647008193855972732929963,2,[2,3,617,6181187,28274926440613]),
  (28274926440613,7,[2,2,3,71,109,304463609]),
  (304463609,3,[2,2,2,17,2238703]),
  (2238703,3,[2,3,79,4723]),
  (4723,2,[2,3,787]),
  (787,2,[2,3,131]),
  (6181187,2,[2,11,280963]),
  (280963,2,[2,3,3,3,11,11,43]),
  (617,3,[2,2,2,7,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf287 : Nat.Prime 647008193855972732929963 :=
  valid_sound base287 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_13 : Nat.Prime 37078773645242592190517795889081691 := by
  apply elementary_prime_step 36430654689322033862493390927277069 (a := 0) (b := 31256166892778883581674362539599740)
    (x := 17483847867281587350819162363763026) (y := 30863721048770373076162020089479311) (dinv := 28763272684909068814721980377076039) leaf287 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_12 : Nat.Prime 124929295020853720262598714478664797479566449 := by
  apply elementary_prime_step 81159523742198578926149234186586962971018595 (a := 0) (b := 122238062768439091948543118916804435651301842)
    (x := 114830605396667557291614402499972414234238464) (y := 114966594285679721086443197078183435296063617) (dinv := 122344746964788896936669138030726134060978651) stage287_13 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_11 : Nat.Prime 1867318172676700556765065706062117868131450874857 := by
  apply elementary_prime_step 589908619928788347667037963295681653937787126486 (a := 0) (b := 1650564974654606135219454354631663736325482026721)
    (x := 1511158562126615058354998509185775216521546767032) (y := 345921475848297817949612171669604813383483033347) (dinv := 1009816141751746865380181446618138184899377113701) stage287_12 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_10 : Nat.Prime 3123768158134960005133980217945766607799520348799258683491 := by
  apply elementary_prime_step 692077035663566331414163981509687065871914750348877569659 (a := 0) (b := 1208280627582782077587763556780249778309180009816041369199)
    (x := 3061048416306693116724557736547334811376600057726836623651) (y := 2266628376397511024029429502380361603771611221238253038133) (dinv := 1186665676563256221334058424205859033876224026299684344264) stage287_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_9 : Nat.Prime 1322350412933533134413311371880551493268878163056637641483496101 := by
  apply elementary_prime_step 1141185070143902133921488891984049156713781910214926731620783832 (a := 0) (b := 431593607995447649445494241322805801300641378104752091047301034)
    (x := 991868452902687876723980233317512674085466527564786174049070111) (y := 841196113817606188068921081514754854242795523395345136579082652) (dinv := 1295000672480123930456470623448702248781407784620995271226649847) stage287_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_8 : Nat.Prime 38291105199455204810302364225462091642053556459947941706198596417117057 := by
  apply elementary_prime_step 28487665001699917190287957990154498318920480977344637036645657409626415 (a := 0) (b := 1)
    (x := 2647650187071548334685770680913494852950767604923711642444144406217375) (y := 3196378846369746895044508382848407093086249109869238124433139246599166) (dinv := 36872916117993900928439313698593125284940461776246166087450500253520129) stage287_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_7 : Nat.Prime 114873315598365614430907092676386275380679175716299335263336332810789469 := by
  apply elementary_prime_step 78184133520886371340091696526400279988595055981449951875133385286135636 (a := 114873315598365614430907092676386275380679175716299335263336329419694685) (b := 114873315598365614430907092676386275380679175716299335263258346673676893)
    (x := 56669634432002586888382278311771492521613337434962078470044973609013651) (y := 66590408913795394102505120370580243336956979211749276496654579451863982) (dinv := 7569466908585030239370149362906895302048070259585362167728212770372358) stage287_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_6 : Nat.Prime 198061813795127631627023667422400982740035953108307915959367613420095919006521 := by
  apply elementary_prime_step 164537325094745361718347882996602730467768708376996011829166099008463553544868 (a := 1) (b := 0)
    (x := 3973471070969135258154827611107958439225543757571191645384451310298913657476) (y := 58893454106079826391636385096510502355935986635031865185785598527089370743011) (dinv := 148546360346345723720267750566800737055026964831230936969525710065071939254891) stage287_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_5 : Nat.Prime 1119044915934479791661124774674911689726908593005593921344385951730632280579023937354853 := by
  apply elementary_prime_step 762477582661430700942708302577183664965100348521549409936441210989279158707315586222108 (a := 341866396748909594222571237238108680246771109282516411904529603610385786896046120499723) (b := 585248845797443641731532744380959638931515672410938554792741904570331030976567121426184)
    (x := 1014570193471734095158611078680625432522349465838800466255084550332865775325186669778217) (y := 613351233933190974348822245294947608858331430967276997362121310825589760755948068968913) (dinv := 117454123076070464412294436284197997121965482290806460759301955597661553150529482530341) stage287_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_4 : Nat.Prime 11545186397696028010567824300321063902912515950563577968374687708741630670414755389429297223 := by
  apply elementary_prime_step 2902088079278689663843629503242866805470611392101555383814892603552291641801790712489280450 (a := 0) (b := 10092240229808595952961814703218796144387447686336189602364351465511205945800552565405915475)
    (x := 6385420512571876744523498684342591844435538449975592764087049719924462589702800494750272050) (y := 9067131479233683934891697082035753329877168794660129539218130532823167639252877339483857949) (dinv := 1459304996908568457787952625055241104693574600642625470524282319061919963262841490141601177) stage287_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_3 : Nat.Prime 601678451273077087805319135651067874838164836715065710083590019723143398893971373149115804177583181 := by
  apply elementary_prime_step 502749921292157116095375875119454125409071690141642020884025365157252868958249406377871512178413060 (a := 0) (b := 552579072940724669877353137600917650383233257524913365288681589898316367200075034730876695449905686)
    (x := 536895525863295634033043518266120062405050676483317530919755201934001910068841598935666651948402988) (y := 498755668683107536455992439664674325498809056316202905011916413972056070087776644412248715183682947) (dinv := 356550193347008644625374302608040222126319903238557457827312604280381273418649702606883439512641885) stage287_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_2 : Nat.Prime 178561947508537895908175006338630120361759498798707049582479235837533132976929604727548229278112347429316724153 := by
  apply elementary_prime_step 173742694760339383190873062723656785573218290093535980129647540134805524509963331196016186004843649255058225091 (a := 0) (b := 58649106367933225103147975391445490184199503572767736956231735183614830097750240485158615491812051128388133525)
    (x := 157763509712058669398183538502236565121575465367851186030588950134021899743794294470921490653697674837495427941) (y := 147671249265413896853516141925456651072503909995058218716329615175990678338306270726362546571050267096944818409) (dinv := 16659831296262763818167996911836699167229325887834606039088356109277766110502939543267162958256906988995615403) stage287_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_1 : Nat.Prime 2133279586884502242414966800727614047961940732148153121360570684676128299413005760156507610600975925665938541631023 := by
  apply elementary_prime_step 1230313518211416476834238609146084090668592191503634639226241646944119724337155240097089088482851912743604718339589 (a := 0) (b := 81926232943899055409037401068693678922508097755637210903336685716661127323410267009065931210443124806583427191419)
    (x := 1352074700906673514445555657332891460138658229718704911839053601230614338846286012407414241422231592483575110054500) (y := 721081034954516770145018493138002924615979752349406959698022902654139754505007727959041415250777153723707728222557) (dinv := 794339104133962855931922038364526883572576854866140475422103515021341891211692156427706988544871135199235933609067) stage287_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage287_0 : Nat.Prime 897889194859191704881857622613605161659692872156509128465290683556961860533546878429330249117572123618569090950074246331543 := by
  apply elementary_prime_step 763574844692956578123503251042873275393401013560021443851987958807647429672216749015031525186092865363983338049980673363172 (a := 0) (b := 897889194859191704881857622613605161659692872156509128465290683556961860533546878429330249117572123618569090950074246331542)
    (x := 211955910628103445032795855182724694072022158531221946338714518040431499035029306924395474347575683911692202739173978276260) (y := 459088856167063806136128124210580612049100274548902331592236262101308868473431229751215117229034675238756153928076038663013) (dinv := 266041242921241986631661517811438566417686776935261963989715758090951662380310186201283036775576925516613063985207184098235) stage287_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness287 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (287+n) - Nat.fib n).Prime := by
  refine ⟨303, by decide, by decide, ?_⟩
  rw [show Nat.fib (287+303) - Nat.fib 303 = 897889194859191704881857622613605161659692872156509128465290683556961860533546878429330249117572123618569090950074246331543 by decide +kernel]
  exact stage287_0

-- Offset 289, witness 66.
def base289 : Rows := [
  (23820572145937714518521,3,[2,2,2,5,71,8387525403499195253]),
  (8387525403499195253,2,[2,2,13,47,83,41348004473701]),
  (41348004473701,6,[2,2,3,3,3,5,5,15314075731]),
  (15314075731,3,[2,3,3,3,5,1193,47543]),
  (47543,5,[2,11,2161]),
  (2161,23,[2,2,2,2,3,3,3,5]),
  (1193,3,[2,2,2,149])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf289 : Nat.Prime 23820572145937714518521 :=
  valid_sound base289 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_6 : Nat.Prime 1044133094015922804114207354857 := by
  apply elementary_prime_step 475465654696039606024529289061 (a := 468107295043410949011232463362) (b := 0)
    (x := 363782292924749330540406663034) (y := 89658052659047994668566302074) (dinv := 405039723247108664804295561588) leaf289 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_5 : Nat.Prime 35190249363805221840803723541366383191417 := by
  apply elementary_prime_step 20635569649316693359818559473660045345387 (a := 19556183780372740277436038161027777096880) (b := 0)
    (x := 20313513053322835128128792294407965918009) (y := 7707691729041752532588150744352667842845) (dinv := 30301203418712036771444714001109438917197) stage289_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_4 : Nat.Prime 1267271260089353648931080746659871594328124703 := by
  apply elementary_prime_step 512893019357307018369863942549719475102478555 (a := 0) (b := 1)
    (x := 876820617726923914953790511471026532400622542) (y := 741958702341383994460264920372284766857869434) (dinv := 93871945191803973994894870122953451431712941) stage289_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_3 : Nat.Prime 132770742648301492444860418574947264147287696618793 := by
  apply elementary_prime_step 18833222501577234115554631513637797815103806136227 (a := 0) (b := 11484259484539996256333291430052365227752098925797)
    (x := 71357030383187880047323347405648729814139808871530) (y := 108953395526341631480252959373650966760055656933393) (dinv := 95034795983572026230483867729784837649995085209678) stage289_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_2 : Nat.Prime 161330878742862655830050879350922484248947764506183755633564621 := by
  apply elementary_prime_step 135412947863647864421318095464125421467600536828026184656998793 (a := 64786270726830944830475895597155270456135169294832901571476392) (b := 0)
    (x := 159988279351072155805024222462380946468097994456622687302841069) (y := 68799271223999523459883858125502687080088106710388117111326243) (dinv := 16196567681707736207618973899288817614033792323708225392869098) stage289_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_1 : Nat.Prime 45199104312115373107970374562471833433651704961582128311624721541971 := by
  apply elementary_prime_step 14452631604583518386116708302738350065945750519058189254518635789285 (a := 0) (b := 1)
    (x := 32813971046057254455634513967994432323771241797465910593755212494017) (y := 29199300323641967157892416266553390701011173113280504948584651706883) (dinv := 18414449904935892747691634081007043250746990910274200423254516183766) stage289_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage289_0 : Nat.Prime 69362907070206748494476200566565775354902428015845969798000669167336939357 := by
  apply elementary_prime_step 12160545815217162255790076404141492819465109946015060742250627222165835516 (a := 0) (b := 1)
    (x := 24761018263471068181108257910418633800633574697323153002284941657741747886) (y := 41044889798911857256703988078210374306793703805399639196201354272346219413) (dinv := 5137993116311610999590829671597464841103883556729331096148197716099032545) stage289_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness289 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (289+n) - Nat.fib n).Prime := by
  refine ⟨66, by decide, by decide, ?_⟩
  rw [show Nat.fib (289+66) - Nat.fib 66 = 69362907070206748494476200566565775354902428015845969798000669167336939357 by decide +kernel]
  exact stage289_0

-- Offset 293, witness 61.
def base293 : Rows := [
  (53703063594987136669,10,[2,2,3,3,13,181,57223,78193,141689]),
  (141689,3,[2,2,2,89,199]),
  (78193,5,[2,2,2,2,3,3,3,181]),
  (57223,3,[2,3,3,11,17,17])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf293 : Nat.Prime 53703063594987136669 :=
  valid_sound base293 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage293_5 : Nat.Prime 3700054297543723034788151533 := by
  apply elementary_prime_step 548986550152274209884155085 (a := 0) (b := 1)
    (x := 1306302706464787080858011787) (y := 557097909530388423464538985) (dinv := 2329663816971973762644391706) leaf293 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage293_4 : Nat.Prime 8855641711939682819623872579336935131 := by
  apply elementary_prime_step 5354192342489644391677936568479704365 (a := 0) (b := 1)
    (x := 8549595084099143488143279350120493727) (y := 8831936666040453615213870122230513528) (dinv := 6559734601436802088610275984694026023) stage293_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage293_3 : Nat.Prime 3554402232806365250595479825435740608135490861 := by
  apply elementary_prime_step 3087916284007738180064642443016533734744063590 (a := 0) (b := 1110431858823399941540478941849084755773620678)
    (x := 3375913245965016857670568296605227554139902243) (y := 2869667361760354868164645862999827569724087814) (dinv := 921511689986835435339568843631488305812905038) stage293_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage293_2 : Nat.Prime 227481742899607376038110698909228541164812142297 := by
  apply elementary_prime_step 198370726937688652393837453637542299000049520836 (a := 227481742899400598359002370880528347145598830297) (b := 184125046744764342396295568808207100483111459512)
    (x := 188265034692425052459004339566461827712294054458) (y := 112430449845424387524320025375923527913469005015) (dinv := 8826617577340685460813390009461536351439420103) stage293_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage293_1 : Nat.Prime 7129191110995675670297169109834426244888375300366358158703379 := by
  apply elementary_prime_step 1891904891184702248408155100265754425179383466539673531321205 (a := 7129191110995675670297169109834426244888375300366358107035504) (b := 7129191110995675670297169109834426244888375300366182384592629)
    (x := 5304400317724633956045963162796838528500527679938738810108620) (y := 4666293721912771829467655257990776233660634227884856495822212) (dinv := 5465965447296403158834296647431942961309595386817945227811175) stage293_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage293_0 : Nat.Prime 42868634127888159424995674777973502051063092312442448224088408045536085711 := by
  apply elementary_prime_step 27805253515040871804511333090253780092936170760548920444329264264141473454 (a := 40135813488088815711260419317887281406149185991503919710201848507823266574) (b := 41921221196271900308475098647782523920382409676112268844129687574001236596)
    (x := 39198092396774395838458242354684252883671858997264372918030738364558577068) (y := 2641845451933893315654604040595020205751965146544755993710848795293730925) (dinv := 34178638781913718142301529046796499843513924525008856334955441701521094813) stage293_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness293 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (293+n) - Nat.fib n).Prime := by
  refine ⟨61, by decide, by decide, ?_⟩
  rw [show Nat.fib (293+61) - Nat.fib 61 = 42868634127888159424995674777973502051063092312442448224088408045536085711 by decide +kernel]
  exact stage293_0

-- Offset 295, witness 276.
def base295 : Rows := [
  (3225281587041419707,3,[2,3,107,48449,103692606557]),
  (103692606557,2,[2,2,7,7,11,61,509,1549]),
  (1549,2,[2,2,3,3,43]),
  (509,2,[2,2,127]),
  (48449,3,[2,2,2,2,2,2,757]),
  (757,2,[2,2,3,3,3,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf295 : Nat.Prime 3225281587041419707 :=
  valid_sound base295 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_13 : Nat.Prime 1817124782412517629553549210362690571 := by
  apply elementary_prime_step 766936911690869291235440739306034108 (a := 0) (b := 1773355767079292501409880913279972555)
    (x := 1039718714274311493492424034870505740) (y := 970147168562447459402941241041818460) (dinv := 368931617519173294701263555232089167) leaf295 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_12 : Nat.Prime 2163663198292061629129985898204114452233717 := by
  apply elementary_prime_step 1702782729705557914491753821209087604054979 (a := 0) (b := 1787830097063743038204543368311464265184618)
    (x := 2057096809387073121332156038142188987707244) (y := 1678047402765027916068834684758558501364312) (dinv := 1596943883537291473420042708855002701783201) stage295_13 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_11 : Nat.Prime 1633636786719244027633533050431051409255566491849509 := by
  apply elementary_prime_step 1235303436460846901359068961891542957828170321598227 (a := 3391094784) (b := 801715845409875376723595344492578721354768772104864)
    (x := 1219919681505630101014552590330084010999036861600397) (y := 1314844329451145692736231737769640689501001876081565) (dinv := 1273064714970667517084043694583457092850713340096139) stage295_12 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_10 : Nat.Prime 34800185764232065065007092398943728159009702145673864957719337 := by
  apply elementary_prime_step 2427018874937073273695078554380505341102995590882400865279755 (a := 34800185764232065065007092398943728159009702145673861566624553) (b := 34800185764232065065007092398943728159009702145595878820606761)
    (x := 391278971284082051183126460810690049186847532047165991533644) (y := 5454594586809030981280513303427506650585525121195004730275118) (dinv := 17452025237452698575469975451380055834363358671872687538923432) stage295_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_9 : Nat.Prime 828371291112357864931350213371392602643724173958148644072900659019263607 := by
  apply elementary_prime_step 804485541271274149704389991518461477909082297685867011631672287720724423 (a := 828371291112357864931350213371392602643724173958148644072900655628168823) (b := 77986137112576)
    (x := 16843937783815565401008334208002535254904959340805238173009739240624095) (y := 798397402519989262302198628844686752588244741973617119861226200689959477) (dinv := 684110229924318966750463936855933975398799460957521124550684964615782166) stage295_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_8 : Nat.Prime 1383264084176881904334264467300353651450849577966761934868394787875576520757227 := by
  apply elementary_prime_step 1290141944972149035008547620126652486708097742321035243823971396379811622940980 (a := 1383264084176881904334264467300353651450849577966761934868394787875573129662443) (b := 77986137112576)
    (x := 206529892016109464648983186868088635492589330030093299967264797298084609759857) (y := 777822224399845481908899428479719995595250998347765852247370637255634664024155) (dinv := 725944037582983854267001984429694855940883487315635883403518232126605686819757) stage295_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_7 : Nat.Prime 99595014060735497112067041645625462904469142845199621351982278671318482071821121 := by
  apply elementary_prime_step 88560837277940696447251879472277638454016161394738114330751421957841337295436321 (a := 8962814820614083229279931102641525928743711980547581851802622801347979348653076) (b := 57264563362067268494807815524648996716560290360485919131546693664988451351662614)
    (x := 75789874148432966700314959095548857246080332936912508516949529596807522637314502) (y := 37950803220112381553476145330780527612020784350931335136986991870097637967880647) (dinv := 39722668531809989073550780475991211127006141145946142245245734582064552113726613) stage295_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_6 : Nat.Prime 67127039476935725053533186069151561997611808959658705891074584325948072959772646201 := by
  apply elementary_prime_step 44000312668719156436626210401373209961815326349764215614770311204434052052102621011 (a := 4444351367171782640039039061803218232001158767948254255912443247854089282743142001) (b := 0)
    (x := 3197977938427246699611093761634681700760093370407423750446811966262810268996617840) (y := 65569959342342216712302915863264049363329968231362491938785995642602565920468464758) (dinv := 15670672027440985603373536751837085941402662547927612908790535269523495919257376050) stage295_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_5 : Nat.Prime 9062150329386322882226980119335460869677588654614742004595527790951229466301913834793 := by
  apply elementary_prime_step 3257152923065453441818444772603280206516012608424953810842295890579672425998147605039 (a := 8076428320309094628249724569779784421067472885895542259505932086341094631968752743464) (b := 3626446946304642318660967795032317982915790252205240392895750159238667225638265939727)
    (x := 3774125142957102702931669328787423522107725887949998656615328225720021503812260032053) (y := 8140624055668146744465759768156657516064811289787444074166550960106914549883583734343) (dinv := 4692036712063948750630934257593758949719358791023008290938645629817538059287548889685) stage295_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_4 : Nat.Prime 373294367376109347500128266145908884282681048713803675314413958926667530270766036081249955289 := by
  apply elementary_prime_step 306674813678436025053724193249740640799986190816823878359789683730127510639287608279608090622 (a := 301691872148492592271359435589483696715760136538955228543783970099713707219304423015156067963) (b := 0)
    (x := 284150249368544021083645144220274463520226924674749432766254223880372108436991784072659562945) (y := 220528198824404003107956456820889529185845946535886881992372587827454491130980974504406394306) (dinv := 168746559881150484942871925433848145249610296313189725964549482256595309372517614774101505813) stage295_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_3 : Nat.Prime 17512705791733411313006272711480662690380814841919534507527093004387693754820856456699814510792939926197 := by
  apply elementary_prime_step 16896989245092396939225703396461957918621634158909217355847039436279593043403996107766928044518508367328 (a := 0) (b := 2732449657817631513493315814507009953115463549003517889006138246227350034373060489696783166807499685085)
    (x := 2995660680564522866957308516476954466830046866535405061251383571417685945157842723879147966446870805339) (y := 5056473461516999072068546822957366408954185643639866131731585296478367704912318875112264721700666118791) (dinv := 5165855055748445574645638717697666607570389607157393259806633559870834988942422365140245530974353922688) stage295_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_2 : Nat.Prime 764464633220746870635349816401553887760503329479471520590455939144840675639480033107089282190010988856297327 := by
  apply elementary_prime_step 617479897983546625179844873002102388162640923524814233696724529388429242859206491894466177557036558869987306 (a := 44655950071559991396557558882155552218995019457522044329108906852953527746706020899438765198589030097184319) (b := 382855002889107063458450275705790086541765482577715024821946703875334436236521451087621121048867834051013833)
    (x := 104242231097069586900452265561981767742016437149269103948956851186104319790693061115013099300182886386434847) (y := 214089011443808506075761426718181429121265305700986728283366022565519791193042004324900020220460673163368058) (dinv := 620482127984215348985628926507525751943029271800378749490979763260672187126316727500208723690898862263390772) stage295_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_1 : Nat.Prime 6112601872385600421584959480710594769991402584768143318280444063783112803636884870519347871171590262311450915574151 := by
  apply elementary_prime_step 3319863330776319224369904854378258215071864035561764971901760787736343966239964834746607777742513807067926425788003 (a := 4281906835955970194586743408778440906689091894000560980379887984389709746420360758490202185651120419641172824370370) (b := 6105123798666121259398945391386047219220472534544272140958351283346498921663830172173073300113556439919938214605494)
    (x := 389959467808531808495862994645797879208492974039728697979901075999974668931015716884650969790394881532436091873208) (y := 6006528805576608258249801712186915374065012996152690205117048122455111812532594728864467736813261576589299112010148) (dinv := 900205010053807135487006626898706399293147233096040584710386779383789375716661556028887452608324195289270442285704) stage295_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage295_0 : Nat.Prime 96041200618922553823942883360924865026104917411877067816822262645626643184723334588461444264161141708845802961951477397 := by
  apply elementary_prime_step 87113473161442708566643916034773183204843878188602206925055602233717379576342064662314991956605897199169307759983276625 (a := 51667875) (b := 16898827235057813579842013065956330786336097512671692415727964084021765360867522264835380538690787732844377540462449749)
    (x := 54703448945148363727120038804253789575303602490544848651382043873009175479386647345534358349327043219683822334943570704) (y := 69219080291158157686551085558733097773505061575842523438904856646878910699944512388710396180823819322263468271253263367) (dinv := 85425012137441659697150036847838849553629124526843289624364665244905359029698077792302201988681979344285345763032835408) stage295_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness295 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (295+n) - Nat.fib n).Prime := by
  refine ⟨276, by decide, by decide, ?_⟩
  rw [show Nat.fib (295+276) - Nat.fib 276 = 96041200618922553823942883360924865026104917411877067816822262645626643184723334588461444264161141708845802961951477397 by decide +kernel]
  exact stage295_0

-- Offset 299, witness 354.
def base299 : Rows := [
  (802991908636308976671193,5,[2,2,2,3,685547,48804817456978939]),
  (48804817456978939,2,[2,3,3,81569,33240308789]),
  (33240308789,2,[2,2,37,224596681]),
  (224596681,41,[2,2,2,3,5,7,11,109,223]),
  (81569,3,[2,2,2,2,2,2549]),
  (2549,2,[2,2,7,7,13]),
  (685547,2,[2,127,2699]),
  (2699,2,[2,19,71])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf299 : Nat.Prime 802991908636308976671193 :=
  valid_sound base299 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_16 : Nat.Prime 192951601042413823707560594221471 := by
  apply elementary_prime_step 44559949940745860573867802006116 (a := 0) (b := 74322735175138425585472807138795)
    (x := 48477895962669913433409854558663) (y := 113074021779536710484501959533045) (dinv := 157930716020541600787965932281395) leaf299 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_15 : Nat.Prime 4504255240632421639405449007060997184717049 := by
  apply elementary_prime_step 3021289544928205331520774487045728554461442 (a := 0) (b := 1803061167768785122147326042587503997905016)
    (x := 3254643798582582893546628650847410329542884) (y := 100300655464666885290669327181282783402216) (dinv := 1900883892621635770929587249644406874238063) stage299_16 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_14 : Nat.Prime 2360175695028501349988781170622876243376819577321 := by
  apply elementary_prime_step 1471679964188518492851057153552270799016459585946 (a := 1611699874426698615419105462363196063095824395580) (b := 0)
    (x := 1731755760647908793877452801059902628362574308071) (y := 1155760048638058646683909577057745275004207402249) (dinv := 402924968606674653854776365590799015773956098895) stage299_15 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_13 : Nat.Prime 1530578600658661626471001437985120159453425989604028074733237 := by
  apply elementary_prime_step 1460674015875217083839763774940667421509149562360451457471538 (a := 1) (b := 0)
    (x := 932650472479443823176663719929516454632920742220757288009947) (y := 1025892483858126011961733255697430470926429283243845032585356) (dinv := 1147933950493996219853251078488840119590069492203021056049928) stage299_14 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_12 : Nat.Prime 5321821794490166475239671999874189378241176468054725926163249039 := by
  apply elementary_prime_step 3244049713486124242380197643838831768301852646363513482502342902 (a := 0) (b := 1960154378283707780657474267553139272654354891975388341459492187)
    (x := 2017994990426891444531163673228194640064397673369991876358836109) (y := 1079328354268456172937906153840886830793392348947824696712307606) (dinv := 586220580049166814703620230646565154223068111954058532286775432) stage299_13 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_11 : Nat.Prime 3996688167662115022904993671905517039954217074708370937708641464849 := by
  apply elementary_prime_step 1336680891483798951157396538671361171689543269259553427287796533151 (a := 0) (b := 3433774074254641905898427152012537583029980419700127182080424133683)
    (x := 3632937425564906253988428006378142493004174343393892764590313598764) (y := 2926535409114020937562687116258561145740803559752137722640944536329) (dinv := 814295875117939708441260494770271280649776120682026526076530272903) stage299_12 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_10 : Nat.Prime 580463002718574937466629660932869672469657362885430173373463484232607399 := by
  apply elementary_prime_step 128379881626069607051499122355720649481495997442657498390378960582452124 (a := 0) (b := 1)
    (x := 574548903515595933999252434546606128627649602200900022947411776504447970) (y := 478490307100884809636679394140156319846940959865581224116253454267857341) (dinv := 236484927033493493041960232231909866561712258953323403966966604687358570) stage299_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_9 : Nat.Prime 66403226121996817121370033321737491921910908331096585919432661346472771206809 := by
  apply elementary_prime_step 56265169390567333769462137544137992319762056830512144213718008530800797482087 (a := 0) (b := 8689726369374707259787301421921552984849758951128790895297016142208100105891)
    (x := 4705441895311583032867098003104721971344546118186199769757109945448604758773) (y := 50416512453395351840836800504296914625918899588238741503773411805679411826397) (dinv := 59297257013113696267052084931007041608820965873195949514146944662816614557356) stage299_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_8 : Nat.Prime 133952837539763787293523398898741459904362409850507758193463701072736446006358384493 := by
  apply elementary_prime_step 98618029908925814615110952682042287435580651587074727044836972503637614540145674542 (a := 0) (b := 74290210361359946946940233858868490832989456805383192168456157422254788096800632620)
    (x := 39789112637098016219597785183083236231969262032287303361745469317473330548336880710) (y := 117022069432958794325277273266264677224768343524178487147879667185661864421902452815) (dinv := 19844864820705746265707170207220957022868505163038186399031659418183177186127168073) stage299_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_7 : Nat.Prime 62844511124979398370976240836157968475209142042100494662510432594003258033379880296099852834063 := by
  apply elementary_prime_step 5453065109006791743221009654090786557415273727192101824130739650474113141220998961081634104370 (a := 0) (b := 22205415849411717635949091066489358439344112936325746255069595142963632951567006821979865564467)
    (x := 1974881373602789571010431476566719654351473728256594859462979736108114300586000274607495983680) (y := 38405573525946150682810781436584119870938258706711122540671744637487711633384009350982347253040) (dinv := 43520938551473375811826520707333709906173041036383656398488808922272808156061533745726107859184) stage299_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_6 : Nat.Prime 742685623219093033491677406288291052269443904681113041617540974043123184187966000779896892179199004917 := by
  apply elementary_prime_step 140829024943190833119110308285780987008335294214442295771013060038009286419548599557618067439229471664 (a := 0) (b := 1)
    (x := 390495677895854498538047876846189981953017174674478688119950809955992333163784630969235888623799129784) (y := 698419830633206120013230674086512690286743760746962028613925503646483459805086452410109701289839442723) (dinv := 385096249076566758106795692149484249324896839464280836394280505059397206615982370774761351500325409957) stage299_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_5 : Nat.Prime 7078382196291546130858211090433194054641197811183514730487619476110197294378293033383845984491205502989411149 := by
  apply elementary_prime_step 5974310484359217372322668003872895596621027974508239063136305392584036933008831449814315847644984212667988475 (a := 7078382196291546130858211090433194054641197811183514730487619476110197294378293033383845984491205502989411148) (b := 0)
    (x := 3562212368507665510667136517400519741837966870441678375253897233304379908391157040153374746407621217678073945) (y := 5411083747816890058752482437535833652810896569945740609089962759410257144964047306730907762634777851425949776) (dinv := 1769595549072886532714552772608298513660299452795878682621904869027549323594573258345961496122801375747352787) stage299_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_4 : Nat.Prime 858721014525305210411194736646993369932851553661539273043216283526836182976902788403246198782795435012711504239129 := by
  apply elementary_prime_step 218516504441545370800371591682806337359903366795633667187966257630142793088842040292019410607566278681371357001755 (a := 6742955816824726468986307660644681022603590088530555816055832018104833826304318859597952691840115873866277536585) (b := 0)
    (x := 355316314763532303143894680029349314226065807232204335590906630282801131040167288343235205925317287509614706390787) (y := 752573697577924968007771365872296357723038581722189664252976889370183038041160321657550861604113309703144167788839) (dinv := 645726499848185089425642629400406197705289562768287093736426170649653345689253171017334137260056605228000197563493) stage299_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_3 : Nat.Prime 2169988003705446266709089099506952245820315876102709742980298855857591500727046473406102772183810531282978429053132717 := by
  apply elementary_prime_step 1095406178528453132882708371719199546657760001704432021087292674430404231881066749877462531232892554068367120423446670 (a := 0) (b := 857887497324652992193486926488752690376501049357462667411883321445369846667497993690256355254740251298840907776334544)
    (x := 337729322945051706195957600715897841395353024738109182109610477716616764593651284839623730772025322537024171465181591) (y := 566708528028545513285576505216893991545323755489355170574962873625100096233825444960242549186779360496316811855543971) (dinv := 2086693113358148272032410125893506083855738578368324767477333058564097578547235804319960293048885232994202219859563274) stage299_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_2 : Nat.Prime 28209844048170801467218158293590379195664106389335226658743729670802373266752410845341660776211501758785975029531803433 := by
  apply elementary_prime_step 20337292607808466319722737922914554182693633166057546141161799278267886891529339610483924449399616697214689133016494673 (a := 0) (b := 23436946877083539462454778490917025901276545277811286381408298143368324749102364714571369119781378953730907515413259277)
    (x := 4870275440655896851359325934799426152150013378365693947132979922055667563634745937601962377547177739954400903533537672) (y := 24966136886292036766262566406095175662914576556837784818638016750191982816681109071457325048764300848341728631019396426) (dinv := 25515886886311990190644213909603813711645897505538194499158835682358437910650736961382436707880762043773454212805869351) stage299_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_1 : Nat.Prime 1897563369744257131493896635776650446975541780385023356427055721499784883932782694785722905948044184956777154351594915518024321 := by
  apply elementary_prime_step 570222752094587758305288924501627324261620264220744363480792544643132284651458648576827727208277932316388385078652932454764424 (a := 1) (b := 0)
    (x := 1320296737299705374735410604897471703629940809386876523576348778375211040620787234558476901878183876213619964911267312144178292) (y := 1689206243251145975972370846744948092359651090005505711346807640176620710027033505520878404924776714320784530089670899520906955) (dinv := 1423172527308192848620422476832487835231656335288767517320291791124838662949587021089292179461033138717582865763696186638518241) stage299_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage299_0 : Nat.Prime 13165703827079947192981404624962180048698889314434312908707212248936478372607558645975194889620022347948051012122061664052265960691655101 := by
  apply elementary_prime_step 12991260793004656477929498055882304458293860111527662067653956257362647460636130908838174104936273785860592045041906389700098128313265193 (a := 13165703827079947192981404624962180048698889314434312908707212248936478372607558645975194889620022347948051012121996662340283903596487101) (b := 13165703827079947192981404624962180048698889314434312908707212248936478372607558645975194889620022347941672266127011248411737056434119101)
    (x := 5325209782629124747337119825421074232377746154978883714809714573567231933664950734084476076168715217527191328196573649562556889914335041) (y := 1115251823108863359391765055703338601381559861352044063871464651005228895368641519054299854819885071275043783336438761049414645795857770) (dinv := 4684687598718391847986932503395385580348575954791100321798442201782828812786188038844385393018573039489565809336277125533952393009687140) stage299_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness299 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (299+n) - Nat.fib n).Prime := by
  refine ⟨354, by decide, by decide, ?_⟩
  rw [show Nat.fib (299+354) - Nat.fib 354 = 13165703827079947192981404624962180048698889314434312908707212248936478372607558645975194889620022347948051012122061664052265960691655101 by decide +kernel]
  exact stage299_0

-- Offset 301, witness 5.
def base301 : Rows := [
  (10509302975629273,5,[2,2,2,3,503,870551936351]),
  (870551936351,11,[2,5,5,1231,14143817]),
  (14143817,3,[2,2,2,157,11261]),
  (11261,2,[2,2,5,563]),
  (563,2,[2,281]),
  (1231,3,[2,3,5,41]),
  (503,5,[2,251])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf301 : Nat.Prime 10509302975629273 :=
  valid_sound base301 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage301_4 : Nat.Prime 1306339858610208299994663499 := by
  apply elementary_prime_step 931591312835498462401590494 (a := 0) (b := 1)
    (x := 1207098592567407482733029706) (y := 489113897045401905074973575) (dinv := 677361408168256155552788481) leaf301 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage301_3 : Nat.Prime 1419131890393743619803933841212989009149 := by
  apply elementary_prime_step 170289428037747584371762894507498600312 (a := 0) (b := 995270550673095622883534610580459070207)
    (x := 214804560523404601232097684946457938103) (y := 1213036427108601909537051600419797215240) (dinv := 1247445077714752618752615922745290325287) stage301_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage301_2 : Nat.Prime 8718067794342461554924469694750609762440879069 := by
  apply elementary_prime_step 1945736261526331525327557061017441266504105838 (a := 8718067794342461554924469694750609762440879068) (b := 0)
    (x := 735425436347367233973120129004146273904799019) (y := 5387225001159175874643612361815143651348948575) (dinv := 2179516948585615388731117423687652440610219767) stage301_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage301_1 : Nat.Prime 3816638978059638346809069875691566198945386896970363073 := by
  apply elementary_prime_step 782877227288046831769481584655660169851878077395398535 (a := 332696168097797212193874770749280380002238193429187581) (b := 0)
    (x := 403325649671834607923359933441462985561275190701977862) (y := 16260858194144814269491279084319511654310750862555211) (dinv := 3066160414504613994832716093018659490796074586794416365) stage301_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage301_0 : Nat.Prime 3987795824799770715342824788687062628452272409956636682999616403 := by
  apply elementary_prime_step 1788142000767801615931107613149344512593243010026019065738043103 (a := 3987795824799770715342824788687062628452272409956636682849088403) (b := 629407744000)
    (x := 1850240157727130348179694007516974715445984125225655424623434862) (y := 3894493515009846359326863619627900831336583248387319065320456340) (dinv := 2712293492530415825755747812096137774511651869482618748133341902) stage301_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness301 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (301+n) - Nat.fib n).Prime := by
  refine ⟨5, by decide, by decide, ?_⟩
  rw [show Nat.fib (301+5) - Nat.fib 5 = 3987795824799770715342824788687062628452272409956636682999616403 by decide +kernel]
  exact stage301_0

-- Offset 305, witness 42.
def base305 : Rows := [
  (5240244395781573169,11,[2,2,2,2,3,109171758245449441]),
  (109171758245449441,7,[2,2,2,2,2,3,5,97,1129,2076841681]),
  (2076841681,11,[2,2,2,2,3,5,163,53089]),
  (53089,31,[2,2,2,2,2,3,7,79]),
  (1129,11,[2,2,2,3,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf305 : Nat.Prime 5240244395781573169 :=
  valid_sound base305 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_6 : Nat.Prime 70202012097366349073760834421 := by
  apply elementary_prime_step 45193226968654596863846335781 (a := 0) (b := 66257906785333659990624808279)
    (x := 41344047786685760402904378202) (y := 27624235439157929368805856901) (dinv := 54241215881980734687990611232) leaf305 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_5 : Nat.Prime 50201278010443513394696928455197597177 := by
  apply elementary_prime_step 21902484253910960517789386779413800529 (a := 0) (b := 1)
    (x := 36601320255221880228244391890871818163) (y := 31667226012737231255779536613377027856) (dinv := 26030292301711451389842851791583939277) stage305_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_4 : Nat.Prime 304894511065597709754737269149928766563080206415481552897 := by
  apply elementary_prime_step 67522789925167900559457792692166851291082580282369768210 (a := 0) (b := 90994787526150994435200479285992973357864143408982293533)
    (x := 68993236644522512658978725569803832999742761216078710596) (y := 177398295402363489017857067693916416808765240820070796930) (dinv := 295386039279253727758115164087791602481590967762856117452) stage305_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_3 : Nat.Prime 37716365702347633489790264405665833711979798468153666863696913 := by
  apply elementary_prime_step 7523231190636167183439934869300881263887056434075538255942085 (a := 0) (b := 5251200905952092172782232115361883398678571841514421275899538)
    (x := 24953173325476909433453812672773477128907383455469935459652891) (y := 12105733306393460622370133975761370538261118803397519860508758) (dinv := 16493582998587110756839891199605270035613536742915811515536831) stage305_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_2 : Nat.Prime 2734213383400708339410068570206549116770475140026525672628280327628361 := by
  apply elementary_prime_step 1316853207534438166051232056656303628928956947771328723792947077319260 (a := 675269041776359849932230968106270925289283794868764239116394444575095) (b := 0)
    (x := 2696764739450808670469547355909177004439076097222540636731312126033762) (y := 1975695138305667415425686604743480024441035488539127615820610654088933) (dinv := 852370606294267047335574884578205010514939733723822477936168693050864) stage305_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_1 : Nat.Prime 13671066917003541697050342851032745750363621285191022539204222409995409 := by
  apply elementary_prime_step 7986366417736725903398256973126644974275056880450023373812115317507182 (a := 13671066917003541697050342851032745750363621285191022539201869550154897) (b := 13671066917003541697050342851032745750363621285191021148720525303575697)
    (x := 5250441643915536148765345138560012041789033907072981778810063857588721) (y := 9829773947714084285924751510636524493385589154700473025274369080232856) (dinv := 11775724412891400251634463359938763528566871395738760593192186364360348) stage305_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage305_0 : Nat.Prime 1476475227036382503281437027911536541406625644706194668152438732078534977 := by
  apply elementary_prime_step 570678644229721663413433561662106719937391052155678818679845103419235271 (a := 352616598622312230135174494571656037696687983994203359474917620773542013) (b := 854248121291508763883256097664267505682557744108044277655647230552971876)
    (x := 990363723619352592291458205624120384102843293628109083021834984296480002) (y := 950476185787813709794092745308818424921066684749983023454700183918321290) (dinv := 798170026243548236619549874901244067688456568802660121002452454321757213) stage305_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness305 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (305+n) - Nat.fib n).Prime := by
  refine ⟨42, by decide, by decide, ?_⟩
  rw [show Nat.fib (305+42) - Nat.fib 42 = 1476475227036382503281437027911536541406625644706194668152438732078534977 by decide +kernel]
  exact stage305_0

-- Offset 307, witness 144.
def base307 : Rows := [
  (72779128688546456355721,7,[2,2,2,3,3,5,389,2798519,185706237047]),
  (185706237047,5,[2,11,461,18310613]),
  (18310613,2,[2,2,4577653]),
  (4577653,2,[2,2,3,3,127157]),
  (127157,2,[2,2,83,383]),
  (2798519,11,[2,149,9391]),
  (9391,3,[2,3,5,313])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf307 : Nat.Prime 72779128688546456355721 :=
  valid_sound base307 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_11 : Nat.Prime 2563353691539250517103762109 := by
  apply elementary_prime_step 1106685098109642584854203005 (a := 0) (b := 1842232377195476188222565651)
    (x := 1766322364327460284234302223) (y := 2217386350754453674178137938) (dinv := 1287693320231969039105007655) leaf307 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_10 : Nat.Prime 5944987590199487427157209134039088529 := by
  apply elementary_prime_step 5511475226079234687127903434519953435 (a := 0) (b := 2004479585948198589829944455192785531)
    (x := 3564905769975613116292941433398247927) (y := 238099375124546199157498666253742149) (dinv := 5404947393753258821877247654241512719) stage307_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_9 : Nat.Prime 20299651135151199576094027290596739305345390617 := by
  apply elementary_prime_step 19786833681594902844904688102606431365943828490 (a := 0) (b := 16530477355187466449968977616227009807640043685)
    (x := 2416372801502712717581053848402334287230514695) (y := 12970939921377664265994909216142216546975071996) (dinv := 8484514305640621752231227808034731583699429117) stage307_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_8 : Nat.Prime 42893162848574484704286679815564692335863272495293 := by
  apply elementary_prime_step 29374052503969075634729664646288600067312311270889 (a := 0) (b := 34412766183238081422165774448154716154369663039215)
    (x := 9430087751686915266545011625751863889816353206317) (y := 31850104967806564671250978503200112798936653918535) (dinv := 21011479947200471671283837685141202983021324607463) stage307_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_7 : Nat.Prime 6476867590134747190347288493650049357624157140212229 := by
  apply elementary_prime_step 1877716279398898224416721532698535753945820933399910 (a := 0) (b := 51688625044489781854527440837850279485065948762883)
    (x := 6410505129625963524871120944788651759459760625399015) (y := 1281193572946033426513139142427133810284065625406322) (dinv := 4362785581561462299967729898110519663663835003385999) stage307_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_6 : Nat.Prime 5305040321389618054933705322791094665019225089706463137131 := by
  apply elementary_prime_step 2808956937175291393483435441168752287534088804911965511301 (a := 0) (b := 2373826465816712870093273970887993588105097775027326310918)
    (x := 3117137595346884919611716508821545105405103703655426320978) (y := 2201149299297664555428808310091554037475859888510862100663) (dinv := 3832585608208803790095326199158132686435637619750481425017) stage307_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_5 : Nat.Prime 2679398550666193952953146454375075757796794407607727456566961420061 := by
  apply elementary_prime_step 522266590293368302323028002648123329058491509783514128607094159813 (a := 0) (b := 1039670501245620754416713444494424643454881015233235754562399357824)
    (x := 1033822122872395651891702591712928016418425228663538758185234489153) (y := 814527135420627707588694476925592726660098976819833448165102595789) (dinv := 396947933432028733770836511759270482636562134460404067639549840009) stage307_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_4 : Nat.Prime 153558804023541840340763399054412979873305862767873680369394208867781836417 := by
  apply elementary_prime_step 66098818370997286263832726044729049721446932763527960270687236075758989073 (a := 0) (b := 39249228722201031091432670208131344676627459327430969747068783783752120948)
    (x := 87787601644474969193495422673792335904564010547432212961954882908207091082) (y := 133207999288078947034189153030348225597897625985237992586422358915072350992) (dinv := 99874470622722880199094987802187324365679175262980333310815493174302564541) stage307_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_3 : Nat.Prime 7677940201177092017038169952720648993633220524683015760311477256516560734493 := by
  apply elementary_prime_step 5407293222727083874131108370198369299567826758268528118927681017019615201600 (a := 3883280122745681867099717865384526091528345545341855119939889740858280166239) (b := 0)
    (x := 4738829825514397939653522381061412340235493180071922221427606225557624607043) (y := 6028732780948379209849316226601303641417649452040090235809585437204779671997) (dinv := 2890305080980693471034471954526293771290391517506217720062841749343710225183) stage307_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_2 : Nat.Prime 59273698353087150371534672035003410230854321876893025481536988495353297627183669 := by
  apply elementary_prime_step 48018208146372032956361252188971729668616429771286012273943738385782967198806666 (a := 59273698353087150371534672035003410230854321876893025481536988495353297627183668) (b := 0)
    (x := 50743375276500043845019947909720538533698773030054463345620237682177374718163624) (y := 5017779579064351793569417013530653824043464816543006781263580514290112912785788) (dinv := 14818424588271787592883668008750852557713580469223256370384247123838324406795917) stage307_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_1 : Nat.Prime 6639349792395934319321493227296712710874743066019764513521153538769002977572991104113793 := by
  apply elementary_prime_step 2990615283658306942956770641509675722304755605299495500916734599773230239727405641440321 (a := 6639349792395934319321493227296712710874743066019764513521153538769002977572987713019009) (b := 6639349792395934319321493227296712710874743066019764513521153538769002977495004967001217)
    (x := 5493734608094691969476774894224531117304977343256895046143894332767770544394829864910139) (y := 3809550060290689125366637452515448070754915448281237410021901024776077848276479067253998) (dinv := 229671816596752991260253087202664959605666418046945683380033410419527107331120813691307) stage307_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage307_0 : Nat.Prime 8015687004359611503716838773315321255839077303699799498282226546079599685291240453938047154741 := by
  apply elementary_prime_step 2277017279379836347010958366287369358390130083215605772657934904793673193800574240626264618144 (a := 1) (b := 0)
    (x := 3476840288159806895516818037792426604503175722646696713675543989149476448148275557575254720040) (y := 881206563546325116925792258763910138798274179339180633697329946851279563715200854212731251145) (dinv := 6011765253269708627787629079986490941879307977774849623711669909559699763968430340453535366056) stage307_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness307 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (307+n) - Nat.fib n).Prime := by
  refine ⟨144, by decide, by decide, ?_⟩
  rw [show Nat.fib (307+144) - Nat.fib 144 = 8015687004359611503716838773315321255839077303699799498282226546079599685291240453938047154741 by decide +kernel]
  exact stage307_0

-- Offset 311, witness 205.
def base311 : Rows := [
  (3437802629515409443,5,[2,3,7,2203,37154990267767]),
  (37154990267767,5,[2,3,3,3,7,53,367,5053397]),
  (5053397,2,[2,2,107,11807]),
  (11807,5,[2,5903]),
  (5903,5,[2,13,227]),
  (2203,5,[2,3,367])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf311 : Nat.Prime 3437802629515409443 :=
  valid_sound base311 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_11 : Nat.Prime 48303423396853933862737411 := by
  apply elementary_prime_step 29461860999299353900920027 (a := 0) (b := 1)
    (x := 38519236888592052274808075) (y := 19763343244875935107531446) (dinv := 25046219539109447188086065) leaf311 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_10 : Nat.Prime 410669861005821134051145192987371 := by
  apply elementary_prime_step 245726269653775761294445301014183 (a := 410669861005821134048792333146859) (b := 1390483697106419712)
    (x := 17589995759209345056369499188118) (y := 185405275342633578836368305604739) (dinv := 283757757312798158284388221149804) stage311_11 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_9 : Nat.Prime 1591756381258562713265092653361937681 := by
  apply elementary_prime_step 1286373732285082523176636076926335127 (a := 804516867942298179074346394215264173) (b := 450763888594299142184337821263745101)
    (x := 1090930968869361892426463185733677454) (y := 227111737413145613791719646373504824) (dinv := 1038591519889156036161914204245376903) stage311_10 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_8 : Nat.Prime 275211077766671086254707479710461147045472173 := by
  apply elementary_prime_step 259303515924091339561355336665228298546958505 (a := 66582633849103223480213553719947924956117864) (b := 0)
    (x := 78047411669248475614485917857379094874597676) (y := 471971589464603388339698348429544279399997) (dinv := 16645658462275805870053388429986981239029466) stage311_9 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_7 : Nat.Prime 307451505104881070667273916496182797410927950836301 := by
  apply elementary_prime_step 299879453385285091679155141238125274091321548058651 (a := 2352859840512) (b := 27830721827608608267920756045033704661478791212839)
    (x := 222006219520499799084154517965922291924927514987030) (y := 60706098745885478369612515941656039267077971169678) (dinv := 97506591321197078967489745937337109160184160615288) stage311_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_6 : Nat.Prime 2941129835661706912475541246010384639701596971585770142771810651 := by
  apply elementary_prime_step 2503164530710393681398235693378474836472714894375075517810886591 (a := 0) (b := 1677470810073079592033682608512968919059976338611578055814931251)
    (x := 2570144551335400680410055112420956503735953977548910663186211136) (y := 2639260354599924534425710044610011706163104239720092485742204523) (dinv := 2878046540828305311576668027977799163216250974953065066761348900) stage311_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_5 : Nat.Prime 244365725306163798196420228184160158883874866199215723877847128267090081 := by
  apply elementary_prime_step 185183369142083117204200870680933455146695705901192494334831823046966941 (a := 1338272564837151249135385764953472525810399589160355589064932199849885) (b := 51923700541429489808432047104871805885963252435226959400245838444706276)
    (x := 105984729002668918222484902947610127265608804278339236899511138420315268) (y := 190990381692213230124670326288390442435933528638370678916981003794702700) (dinv := 181944195601812642470491558555124631620946509905177243665310499986089387) stage311_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_4 : Nat.Prime 127388830065004412654986650633315427466791937699672062347036265289908699905821 := by
  apply elementary_prime_step 7717923057528644834916882362252356043778017741204742936668338288645748200907 (a := 34193066217538055834173454873263728771640019948026594066443974667368689829950) (b := 89726577579440684367587141796564697542030732827008251816700959949866468338313)
    (x := 76677198246943643020674154265989424291919049748039414041303205959967517219967) (y := 43569548228588302940173898634820854504865479483747332598157782892193091332081) (dinv := 97217242406776665090760807399013825123641480287352300743552343772611623543404) stage311_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_3 : Nat.Prime 24958657804374290199472386075198831459585481777722932775953953691598052589398695457313 := by
  apply elementary_prime_step 13496420228583279792665255784795024156628398448384847305727766984252129811265217337800 (a := 24611343735868156488209623949938903213287942516018106991299773755817994286103256391182) (b := 0)
    (x := 3709401806185357863661442681935465863472103904911339795221270813812106408339505956553) (y := 20063727843837189836893497730211019437547899454551813038514434480428301094300918005423) (dinv := 21537278745409265744472760216150265060432812857487499917096042206222631182241650527159) stage311_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_2 : Nat.Prime 62182789285255064984570228792210449566893890565299756538443176254882250900856342200257261662575833189 := by
  apply elementary_prime_step 39468905741166599423976708146574277983112339735826383167542109865668607096723956128889397577484831274 (a := 4958030842975465181129313223296419908950173688492212015481752465452792214091474472542373074564380196) (b := 0)
    (x := 2343192490178785468909795317834952875469023243857542919399944099457450712161658073382803085133145855) (y := 32858730997848910643676948746871711724923490951068249830418914992046144407609538572537246037335890888) (dinv := 1239507710743866295282328305824104977237543422123053003870438116363198053522868618135593268641095049) stage311_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_1 : Nat.Prime 15732245689169531441096267884429243740424154313020844142483109094193886085853640822275960228522993730113 := by
  apply elementary_prime_step 53474126633974521831266887746219309544991725277433006349642060412733211467088727894748398630767432205 (a := 6628186318170666400557226626279724377896586657682759186748634100862136747458565518555598753548036611076) (b := 9892419782772186841562672882733990007217155164495227747944222738013113414151764934563963777018756655757)
    (x := 15494379446536387610722593406207480150463384513920577209105162357567035641207940344264842862984979674035) (y := 5870555845956034783419318139301667865385325110598708470047061083378628077210045550074200685262002830041) (dinv := 3413396154835951018714290487234612735446722477619554194883880976289744857566278142616077691163971748084) stage311_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage311_0 : Nat.Prime 307706993434466865456401903551551578318956034208374691542093028550401474278226491056501630489880176769822407 := by
  apply elementary_prime_step 177977295530734502268803949812304689668110618084609438980477111815218024022775007767418603049134761043455618 (a := 55071468340772754653839126206685642247484247135035751962153070679575629557795898058851880338435724824885316) (b := 203760650950799792335633126513850641407553060831155594126684785697962607033459973414334089390295190650987190)
    (x := 110110789639795167855368507692708064400900895678511234580669748903764975404457063864078652305205090932832239) (y := 27536340607523680875420497563193158625151226932141631401028983790800917697299835643108532814404749827111363) (dinv := 52097896454816237073439306955245399164138673921542155052050517863933452611981681357167990545924392510625855) stage311_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness311 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (311+n) - Nat.fib n).Prime := by
  refine ⟨205, by decide, by decide, ?_⟩
  rw [show Nat.fib (311+205) - Nat.fib 205 = 307706993434466865456401903551551578318956034208374691542093028550401474278226491056501630489880176769822407 by decide +kernel]
  exact stage311_0

-- Offset 313, witness 35.
def base313 : Rows := [
  (218803140153336967,3,[2,3,53,67,463,5527,4013111]),
  (4013111,7,[2,5,401311]),
  (401311,11,[2,3,3,5,7,7,7,13]),
  (5527,5,[2,3,3,307])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf313 : Nat.Prime 218803140153336967 :=
  valid_sound base313 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage313_4 : Nat.Prime 2011040604329397496216238413 := by
  apply elementary_prime_step 1727092489811918925464834633 (a := 0) (b := 604984820629784424295790437)
    (x := 758785475736509451382855211) (y := 1327939304465280917105199082) (dinv := 1207609496723180047700280527) leaf313 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage313_3 : Nat.Prime 5201669141371829165086777650836269 := by
  apply elementary_prime_step 1510192464954752556509914548515284 (a := 0) (b := 805070420629352421393011294045186)
    (x := 2600413778054012044444254577580243) (y := 1746884007119040016851408113350148) (dinv := 1348580888503807561318794205772366) stage313_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage313_2 : Nat.Prime 445792777738529266141638493552728606067483 := by
  apply elementary_prime_step 237386866517342494661520647534196850440992 (a := 0) (b := 13267544381684736921569500620275537964089)
    (x := 35031553142261354922786557368689670498967) (y := 307032572875751463551273646629084116346863) (dinv := 65791196070898056656125803773931536531192) stage313_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage313_1 : Nat.Prime 1811793237116893334685528634001781893292500908461663693217 := by
  apply elementary_prime_step 301326105817427045829273611391514749248522803001120290719 (a := 0) (b := 1176166736504215058989217654596938270007699157760280007470)
    (x := 1340802742162998111674757684815089232654291791392829474426) (y := 1122161709790304739754081302284123464310112851917668850056) (dinv := 1757851832261001606503933904825037936387127195793345706534) stage313_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage313_0 : Nat.Prime 2388987100892084569134167581129323824600775934984068529143761591644255111 := by
  apply elementary_prime_step 2104804467009279710553053565880365443329254368565369267213276680039749933 (a := 0) (b := 636413110007328296891858837725938139815420417770546697904338561958742175)
    (x := 2316197099183117060728204051320603734096703249169147597110798739082526416) (y := 1802410052580386938820492757473805350661310722895952661258227158456999361) (dinv := 1630339434036402722499842893821603742495107887734385352308195419503154506) stage313_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness313 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (313+n) - Nat.fib n).Prime := by
  refine ⟨35, by decide, by decide, ?_⟩
  rw [show Nat.fib (313+35) - Nat.fib 35 = 2388987100892084569134167581129323824600775934984068529143761591644255111 by decide +kernel]
  exact stage313_0

-- Offset 317, witness 24.
def base317 : Rows := [
  (534090639224198509,10,[2,2,3,21797507,2041864387]),
  (2041864387,14,[2,3,2357,144383]),
  (144383,5,[2,7,10313]),
  (10313,3,[2,2,2,1289]),
  (1289,6,[2,2,2,7,23]),
  (2357,2,[2,2,19,31]),
  (21797507,2,[2,10898753]),
  (10898753,3,[2,2,2,2,2,2,170293]),
  (170293,2,[2,2,3,23,617]),
  (617,3,[2,2,2,7,11])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf317 : Nat.Prime 534090639224198509 :=
  valid_sound base317 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage317_4 : Nat.Prime 67317954389558157290031936075201781 := by
  apply elementary_prime_step 14954891459724999349057230441137672 (a := 0) (b := 13020306822121644629281764879296397)
    (x := 46760497396355198510105836543456726) (y := 33330165635580945777065063075936442) (dinv := 3806269810261728485931983915824803) leaf317 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage317_3 : Nat.Prime 9620621977530306356649085761676411519445570797 := by
  apply elementary_prime_step 65162832756607223513677279190052979113395136 (a := 0) (b := 1)
    (x := 2997165403087143491636216279801326281880091626) (y := 7081844669887974373558605058621824237116513153) (dinv := 1781596662505612288268349215125261392489920518) stage317_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage317_2 : Nat.Prime 9687824263648276311111660729004734417505658894963679661 := by
  apply elementary_prime_step 3059350464568788106479481027203489170297143336486946351 (a := 0) (b := 1436101013029945963863432734055396906188948827501825452)
    (x := 7855050434457172448475626836206377362155912853387538781) (y := 8264766984900965109412932148981686377826985496431838064) (dinv := 5242608116222559031403569749291564753150187082448411624) stage317_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage317_1 : Nat.Prime 1767366705046343640974815778863667346500325589871615905937955253 := by
  apply elementary_prime_step 59559110615741936443024135893117935168877710827580080240596474 (a := 0) (b := 63044077170659751564239019316530249156152514675005112287404208)
    (x := 1198141906282393602900084882171469797035662005546914799406257695) (y := 1755751703621097911393752337840001257379212976084980770826342498) (dinv := 193210935648991986511098253038483585727894483693654067552556896) stage317_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage317_0 : Nat.Prime 82281144336295989585340713815384441479925901307982452831610787275933573 := by
  apply elementary_prime_step 70565262988185874255495189363928743529951321160775111276573272285414539 (a := 3391094784) (b := 63713290005411266175457166869092895627622918132142715139642125548756711)
    (x := 60782153919399862039897457795108822201773041390078193940150638337735852) (y := 28666360685960368164063357246786837311354680501847309384255081394264568) (dinv := 53854874634846924541705756019944691853587308264094957015783611046373443) stage317_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness317 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (317+n) - Nat.fib n).Prime := by
  refine ⟨24, by decide, by decide, ?_⟩
  rw [show Nat.fib (317+24) - Nat.fib 24 = 82281144336295989585340713815384441479925901307982452831610787275933573 by decide +kernel]
  exact stage317_0

-- Offset 319, witness 45.
def base319 : Rows := [
  (5753684107588992398499721,7,[2,2,2,3,5,11,47,67,1384201840793371729]),
  (1384201840793371729,29,[2,2,2,2,3,41,703354593899071]),
  (703354593899071,3,[2,3,3,3,5,12409,209929649]),
  (209929649,3,[2,2,2,2,23,570461]),
  (570461,7,[2,2,5,11,2593]),
  (2593,7,[2,2,2,2,2,3,3,3,3]),
  (12409,7,[2,2,2,3,11,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf319 : Nat.Prime 5753684107588992398499721 :=
  valid_sound base319 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage319_5 : Nat.Prime 320492470798824534796761801281111002592715883 := by
  apply elementary_prime_step 275127488702426405159144922952347759029912445 (a := 0) (b := 11341185028149825125255966518521963648244917)
    (x := 164783078849656144988281351185291959676273397) (y := 143370998506963339026550574650140126056728027) (dinv := 173174314052654985999045716519911289692902070) leaf319 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage319_4 : Nat.Prime 159963561040167704158690132139036161770499663775227 := by
  apply elementary_prime_step 85431083216127640499071706280128104324903899883166 (a := 92645467008917838721808534436865366787144514907159) (b := 40333715057984873416881386155804687238419594644959)
    (x := 31816789098484539266169886304119814119628574078738) (y := 88569462396071361300032550408083024394901241870393) (dinv := 33299535257060187376478641811537347229121362745300) stage319_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage319_3 : Nat.Prime 56854596145787423616167375280988869102633526693027227560323 := by
  apply elementary_prime_step 30135478086255785479502678270431720185665389033661637810246 (a := 0) (b := 46578552594302150720875409812523105930579143955286006779999)
    (x := 51326068467931399484780433596433811046636885253091447885510) (y := 28025226764866294705910010964418704681945610617846912866578) (dinv := 13443431598746364518019062965893053564396190198999989835031) stage319_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage319_2 : Nat.Prime 63286727171548792212135238948653401821150361191920695537206242277 := by
  apply elementary_prime_step 40050658741000920929219280022123778005496976368698835760032104711 (a := 0) (b := 4541873335039994429526279285196241486823921132526016566059979620)
    (x := 43211716620545231347926679468827802084770366768418105503170850299) (y := 62875675881759109048568149337648908268427944811189167502008394684) (dinv := 53567736935128651339138534766883868022301547205050607779672092554) stage319_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage319_1 : Nat.Prime 4768591605649029944392178119542085045318638553483325607481112339753821 := by
  apply elementary_prime_step 3237078001350922848073859023797506251076663117645697187328324229217140 (a := 0) (b := 4018906252848239788137940877578623830854878570630308762567640068590559)
    (x := 1939516348681840460259904081290794496335467333125110721175887486453679) (y := 425994823358885652745035218292567793808809354790957570614454521221406) (dinv := 760037786981907651191624380629088003801346618004206848364140093622541) stage319_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage319_0 : Nat.Prime 5272493449209568587646043973612216714255778679494571578509044290695422203153 := by
  apply elementary_prime_step 3117102614131409345566893794185105521003448116827759501540598230814442870043 (a := 0) (b := 900363197992447677044915740792815492264116787372432795544450156995783163013)
    (x := 309207708235715940106644321848740671552579558527971624668049851646963625825) (y := 4435612467837190636696116042811808788377572722272987362801579813236592836387) (dinv := 4461595569519424810110367773405530540170057267544234669075830009865970414334) stage319_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness319 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (319+n) - Nat.fib n).Prime := by
  refine ⟨45, by decide, by decide, ?_⟩
  rw [show Nat.fib (319+45) - Nat.fib 45 = 5272493449209568587646043973612216714255778679494571578509044290695422203153 by decide +kernel]
  exact stage319_0

-- Offset 323, witness 48.
def base323 : Rows := [
  (2242383035009564959633999,11,[2,3,3,113,42349,101727421,255904343]),
  (255904343,5,[2,127952171]),
  (127952171,6,[2,5,1259,10163]),
  (10163,2,[2,5081]),
  (5081,3,[2,2,2,5,127]),
  (1259,2,[2,17,37]),
  (101727421,2,[2,2,3,5,1695457]),
  (1695457,10,[2,2,2,2,2,3,3,7,29,29]),
  (42349,2,[2,2,3,3529]),
  (3529,17,[2,2,2,3,3,7,7])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf323 : Nat.Prime 2242383035009564959633999 :=
  valid_sound base323 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_7 : Nat.Prime 16821574936962530796730406765407 := by
  apply elementary_prime_step 4164994926270978131199933702432 (a := 0) (b := 9177835094801060096670558890170)
    (x := 4308447982062450486297814382437) (y := 7926542138622572791246577938399) (dinv := 2201444863400001579695457108579) leaf323 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_6 : Nat.Prime 358187026642548563630117857080198197857 := by
  apply elementary_prime_step 229252441181427626602576042961775802572 (a := 0) (b := 46381336200961080884814432191392509551)
    (x := 332444604449939008208593608274313946490) (y := 3812747267927684742101006243625766529) (dinv := 154172492951973730606193936497527837682) stage323_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_5 : Nat.Prime 537928340185418306577574324751707159021647189853 := by
  apply elementary_prime_step 245836700759937841150780780452857686252547989085 (a := 0) (b := 274856497484422484781291274476261202429084237387)
    (x := 408674112346554297769900229795328751007242992744) (y := 509879237203078764616996407327042471614419981881) (dinv := 84954089309751368065165517690068999315960105757) stage323_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_4 : Nat.Prime 2835471509109032431726566261356491903334496670800278242369 := by
  apply elementary_prime_step 1069066036335827256550401903533397537756525696490276215485 (a := 0) (b := 1)
    (x := 2050628404190574768185732617464603810479555458854890965119) (y := 1366832219838208330880968222497587536235055862545965216915) (dinv := 1470244486204683483117478802184847653580850125600144273821) stage323_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_3 : Nat.Prime 8506414527327097295179698784205626362413201801909717058079 := by
  apply elementary_prime_step 6103352922121105855183988676409278343467977237163008142056 (a := 0) (b := 1921726723877796878508717605954467638675806243126019683993)
    (x := 1334223691957801918618645355014765107467771220686920477805) (y := 6165160864513439575651135322123323401747805369766767499922) (dinv := 155820604757838403920866626050470879791491156049548214914) stage323_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_2 : Nat.Prime 1589049272191865737323338811082394941533910809275173626236009983 := by
  apply elementary_prime_step 418623452389705998315557522111349370131501035443730657950601177 (a := 1263669894764586709145430889964044340071841589384321019691996328) (b := 1345404852868684675451102175181059872191637721608932624151016991)
    (x := 183302303439734223643692699673594538674658206426866021298032796) (y := 474748231087880927351681534248281136681582036069559449880935564) (dinv := 413974551701548313488240323209166154175817585172010141937277193) stage323_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_1 : Nat.Prime 130988509605319876459037464875143966686834882415620868840978115458963 := by
  apply elementary_prime_step 120501282520271506184393653803638790143386239343699293538328050800557 (a := 130988509605319876459037464875143966686834882415620868840978063791088) (b := 175774110750)
    (x := 106679212331015499087278720553505181937922144552982163039846857487710) (y := 28064975314600402699545914879090320885271253071499288959479384955214) (dinv := 119017870375276883079611440239849227754528762403818416164989002248262) stage323_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage323_0 : Nat.Prime 153083904475345790698149223310665389766178449653686710164582374234636069373353 := by
  apply elementary_prime_step 13891595045240740038386593516462167503182241659133304951888969033618630779627 (a := 153083904475345790698149223310665389766178449653686710164582374234635918845353) (b := 629407744000)
    (x := 12237189368990813858649409249987968479363623296562332804189271746096599984237) (y := 125855613087583317938952272910265046808950272263269670842391063795617466065811) (dinv := 36126342586298650934320362270693478075047749677562976947768622510277088488587) stage323_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness323 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (323+n) - Nat.fib n).Prime := by
  refine ⟨48, by decide, by decide, ?_⟩
  rw [show Nat.fib (323+48) - Nat.fib 48 = 153083904475345790698149223310665389766178449653686710164582374234636069373353 by decide +kernel]
  exact stage323_0

-- Offset 325, witness 36.
def base325 : Rows := [
  (9578059061226612477100399,6,[2,3,3,7,13,13,449800838791519323617]),
  (449800838791519323617,3,[2,2,2,2,2,227,61921921639801669]),
  (61921921639801669,2,[2,2,3,23689,217829378051]),
  (217829378051,2,[2,5,5,4356587561]),
  (4356587561,3,[2,2,2,5,13,8378053]),
  (8378053,2,[2,2,3,698171]),
  (698171,2,[2,5,11,11,577]),
  (577,5,[2,2,2,2,2,2,3,3]),
  (23689,11,[2,2,2,3,3,7,47])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf325 : Nat.Prime 9578059061226612477100399 :=
  valid_sound base325 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_6 : Nat.Prime 32074575546936571696121108126260093 := by
  apply elementary_prime_step 24383261412493290469322648344389054 (a := 0) (b := 4967960508837064950025374140127620)
    (x := 2112246513763934562762629152139157) (y := 26175599529513072443026063769529945) (dinv := 4751788969916529140166090092779273) leaf325 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_5 : Nat.Prime 1833190290809612818722407695207784583181 := by
  apply elementary_prime_step 639698331677305966403141140915378087276 (a := 561752835864863093649358877107167032740) (b := 0)
    (x := 819636084561526234435222518812373746068) (y := 1629225395540948807671751531035391763218) (dinv := 140438208966215773412339719276791758185) stage325_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_4 : Nat.Prime 72706344680797203870689296911720076758568792185962359 := by
  apply elementary_prime_step 25009993355255650892250369135632951940318417011165255 (a := 0) (b := 72706344680797203870689296911720076758568792185962358)
    (x := 18743616733029991472657726948417251869355763171062232) (y := 41059125340440498467221358192250974149489518309822002) (dinv := 37699586130783735340357413213484484245183818170499001) stage325_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_3 : Nat.Prime 67956685148364777678757859686352369530414630288427267355741637 := by
  apply elementary_prime_step 46987880812141950276127195022573412063715152218659369482646093 (a := 0) (b := 63782457416471699126007335223786518727361920146220310228823588)
    (x := 3202361556049850122588577859230529529043137870261223151830762) (y := 24317034048597519313229519962704528308127618450160249473497752) (dinv := 65814753074248111956061510241628686050249954621808757200827172) stage325_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_2 : Nat.Prime 10113789580575684767596495983540769898824758809958362362421319429007 := by
  apply elementary_prime_step 5144053546550131497869214596717568360588238357679583019620878659739 (a := 0) (b := 2860025815549063268075922499247910109524372980959710676235912279503)
    (x := 182697090375271155727665971980817919987626107306510588451091769699) (y := 9071014488161593717481496769558578561018786127920114514995585905712) (dinv := 996375407480209268275031151218914065054488314182184126200183060531) stage325_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_1 : Nat.Prime 9597986311966324844449074688380190438662267741577794843668768263272157 := by
  apply elementary_prime_step 2449798594339917686971779524462932395717102417492954056115689444519505 (a := 0) (b := 3780616426565142294979270174200653251279099396604547012961854950766823)
    (x := 72601096628002971724395676433280410767636085119928965828176025132391) (y := 5214983890547736334147083482439173246712359245457854144737366090183009) (dinv := 2544813831770429443696120570104724725274942222979329593599825676135578) stage325_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage325_0 : Nat.Prime 1244666864935793005828156005589143096022236302705537193166716344690070681409 := by
  apply elementary_prime_step 460939796822239835238597012113682364092029617511165269234698517338541164807 (a := 1) (b := 0)
    (x := 224174813664694778054519606877836611036183567446248185338373100341434975493) (y := 542937773164280448752437074655998745228540032712562679330915867730219503956) (dinv := 933500148701844754371117004191857322016677227029152894875037258517553011057) stage325_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness325 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (325+n) - Nat.fib n).Prime := by
  refine ⟨36, by decide, by decide, ?_⟩
  rw [show Nat.fib (325+36) - Nat.fib 36 = 1244666864935793005828156005589143096022236302705537193166716344690070681409 by decide +kernel]
  exact stage325_0

-- Offset 329, witness 127.
def base329 : Rows := [
  (252407919091135687244947,2,[2,3,3,7,2624510347,763280455493]),
  (763280455493,2,[2,2,190820113873]),
  (190820113873,5,[2,2,2,2,3,19,209232581]),
  (209232581,2,[2,2,5,199,52571]),
  (52571,2,[2,5,7,751]),
  (751,3,[2,3,5,5,5]),
  (2624510347,5,[2,3,437418391]),
  (437418391,3,[2,3,5,173,271,311])]
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem leaf329 : Nat.Prime 252407919091135687244947 :=
  valid_sound base329 (by decide +kernel) _ (by decide +kernel)
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_8 : Nat.Prime 21045566328956921307141100144717 := by
  apply elementary_prime_step 7915842265709384341332357143811 (a := 0) (b := 16311509596987344908705968104993)
    (x := 3730554410807552840146473260467) (y := 5809642810552032916449637706234) (dinv := 3117861678363988341798681502921) leaf329 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_7 : Nat.Prime 8718587738814626269187999626884478494853 := by
  apply elementary_prime_step 4640395004789633190697417937442161508238 (a := 0) (b := 4653380231651786272810307942248050931334)
    (x := 4930091061675382540416939486420509962661) (y := 6873356523859745409753575394724456174094) (dinv := 8173006791531395737446898352472316949943) stage329_8 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_6 : Nat.Prime 235401868947994909267666740756953564293381 := by
  apply elementary_prime_step 165948189738444654079929617415710087680555 (a := 0) (b := 73097566006209583395702950485964721202025)
    (x := 63379599190802005370348917730040443799279) (y := 142377444251111376377802387230518485824494) (dinv := 193491620488904041029367334457918076627926) stage329_7 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_5 : Nat.Prime 4680557554944178070076208578581948943769334299287847831065341 := by
  apply elementary_prime_step 2298599282253162583141146871329443804084822503082501696183544 (a := 4680557554944178070076208578581948943769334299287847779397466) (b := 4680557554944178070076208578581948943769334299287672056954591)
    (x := 3642260825853717112910027012045825254624856155472633720077909) (y := 1641526432125693772240613890344357014561219296313485785557794) (dinv := 2297984948491616298792685985474881970413652310866168097847679) stage329_6 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_4 : Nat.Prime 874480577192700524424242710991874409737911323042136744880118678699494335767 := by
  apply elementary_prime_step 425004572050678769638385337513453842695454598435496322190603157158957035121 (a := 874480577192700524424242710991874409737911323042136744880118678699442667892) (b := 175774110750)
    (x := 811104545134501404576446753066558128271308320519186387900280363264661144141) (y := 260854326963114674271709906205040646914977633308377371162450828892503936270) (dinv := 365550138830548024380957108148436343778206242050727106356961977417671784311) stage329_5 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_3 : Nat.Prime 35454066041123657361732072231743564194007872989795732824105691033129437070663661 := by
  apply elementary_prime_step 33078802848358882705746264750280477812018629694903628200110393125177424441338866 (a := 0) (b := 22395817370207840842373447229863845262851222296164105128665408269501793606276239)
    (x := 26644644861331945438259197143359225798359918840392573866366144777765180592332657) (y := 11934836687096931354881069587463422212142227857661860702863520086470754494879506) (dinv := 19502157751193249444151542983644825187057701051234281169427087004493481640096874) stage329_4 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_2 : Nat.Prime 597254307271245796798893676516263036047780017862073464144209213027636715473839299134283461 := by
  apply elementary_prime_step 495040689140188258938863794984828876140707357577089275038194180511020911381562089888143237 (a := 0) (b := 14475652146133861339241864014521237182900648991147213040817733762190235311402989197425925)
    (x := 519054445762428130630782868380897769786075887216653569530838206511705434222757098931040403) (y := 468406596163548175411985890771258358916203952237664069104658474347911798205006222828314122) (dinv := 486651657776570649243542995679918029372265199739467267080466766170666953349054243739045783) stage329_3 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_1 : Nat.Prime 5972543072712457967988936765162630360477800173743657749829490544991694104844398867332571173 := by
  apply elementary_prime_step 2625812920989234755784607709524157259738366628636664425365482098241769321522360405130663894 (a := 1333232546776506376201993570400259400791507060955903801937569521900345809531368758592726775) (b := 0)
    (x := 5768497627888849878999408211163818595021585045010672692875443901156715714146319184128531220) (y := 1832736734664201594805556605315653360124462288112366882658400547033079012971520875875463308) (dinv := 1826443904872241086047732583890722440317326808674890387941765016723009978593941906481324487) stage329_2 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem stage329_0 : Nat.Prime 88895331094252224395547334812680590285351577786328700992010571109649134395986630730167108325699 := by
  apply elementary_prime_step 88854384775386987268324493834444291945898044010165285771121684629862756762401945807597813458120 (a := 85314188557012544356059518393758236878956163558142322774261492628561273377951156184137015135101) (b := 35509379883319010426996238884150347251113964621917085361075195150697498640084851353506917742449)
    (x := 55928332635794887174965498657240034618832713993728732537426757726831658046570696210685061649042) (y := 55954034631155617434411068497097146878407846113433861223014542424109765602395765307755029576667) (dinv := 31591317227310644427232830176778694889915668258443140535561323196425349187106198058410819311775) stage329_1 <;> decide +kernel
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem witness329 : ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (329+n) - Nat.fib n).Prime := by
  refine ⟨127, by decide, by decide, ?_⟩
  rw [show Nat.fib (329+127) - Nat.fib 127 = 88895331094252224395547334812680590285351577786328700992010571109649134395986630730167108325699 by decide +kernel]
  exact stage329_0
set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem complete :
    (List.range 331).filter (fun m => decide (167 ≤ m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m)) =
      [167, 169, 173, 175, 179, 181, 185, 187, 191, 193, 197, 199, 203, 205, 209, 211, 215, 217, 221, 223, 227, 229, 233, 235, 239, 241, 245, 247, 251, 253, 257, 259, 263, 265, 269, 271, 275, 277, 281, 283, 287, 289, 293, 295, 299, 301, 305, 307, 311, 313, 317, 319, 323, 325, 329] := by decide +kernel

set_option maxRecDepth 40000 in
set_option maxHeartbeats 6000000 in
theorem all_offsets (m : ℕ) (hu : m ≤ 330) (hl : 167 ≤ m) (h2 : ¬ 2 ∣ m) (h3 : ¬ 3 ∣ m) :
    ∃ n : ℕ, 1 ≤ n ∧ n ≤ 38049 ∧ (Nat.fib (m+n) - Nat.fib n).Prime := by
  have hm : m ∈ (List.range 331).filter (fun m => decide (167 ≤ m ∧ ¬ 2 ∣ m ∧ ¬ 3 ∣ m)) :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hl, h2, h3⟩⟩
  rw [complete] at hm
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact witness167
  · exact witness169
  · exact witness173
  · exact witness175
  · exact witness179
  · exact witness181
  · exact witness185
  · exact witness187
  · exact witness191
  · exact witness193
  · exact witness197
  · exact witness199
  · exact witness203
  · exact witness205
  · exact witness209
  · exact witness211
  · exact witness215
  · exact witness217
  · exact witness221
  · exact witness223
  · exact witness227
  · exact witness229
  · exact witness233
  · exact witness235
  · exact witness239
  · exact witness241
  · exact witness245
  · exact witness247
  · exact witness251
  · exact witness253
  · exact witness257
  · exact witness259
  · exact witness263
  · exact witness265
  · exact witness269
  · exact witness271
  · exact witness275
  · exact witness277
  · exact witness281
  · exact witness283
  · exact witness287
  · exact witness289
  · exact witness293
  · exact witness295
  · exact witness299
  · exact witness301
  · exact witness305
  · exact witness307
  · exact witness311
  · exact witness313
  · exact witness317
  · exact witness319
  · exact witness323
  · exact witness325
  · exact witness329

end FibDiff

theorem OMA.solution : OMA.R_mse_4632595_R1_H1_R1_H2_R1.H1 := by
  intro m _ hu hl _ h2 h3
  exact FibDiff.all_offsets m hu hl h2 h3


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

