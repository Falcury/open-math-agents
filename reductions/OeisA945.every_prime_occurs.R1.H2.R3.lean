import OMAReductions.R_OeisA945_every_prime_occurs_R1
import Mathlib.FieldTheory.Finite.Basic

-- Reduction OeisA945.every_prime_occurs.R1.H2.R3 of step OeisA945.every_prime_occurs.R1.H2
-- Credit: @Falcury
-- uses note #739393

/-
A run criterion for Euclid–Mullin. A strict majority of the nonzero classes
represents every multiplier as a product of two recurrent letters. Choose a
generator g. A run of p−2 disjoint pairs, each with product g, makes the p−1
even-offset prefix products cover every unit, unless p already occurred.
The pairs need not use the same letters, and no frequency estimate is assumed.

In particular, for a missing prime, every generator has bounded starting
indices for such runs. This obstruction is unconditional. The support and
run hypotheses below are open.
-/

open OeisA945 Finset

namespace OMA.R_OeisA945_every_prime_occurs_R1_H2_R3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a7c212cf6d/reductions/OeisA945.every_prime_occurs.R1.H2.R2.lean (via LTS Wiki)
lemma b_positive (n : ℕ) : 0 < b n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih => exact Nat.mul_pos ih (Nat.minFac_pos _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a7c212cf6d/reductions/OeisA945.every_prime_occurs.R1.H2.R2.lean (via LTS Wiki)
lemma next_prime (n : ℕ) : (a (n+1)).Prime := by
  have := b_positive n
  exact Nat.minFac_prime (show b n + 1 ≠ 1 by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a7c212cf6d/reductions/OeisA945.every_prime_occurs.R1.H2.R2.lean (via LTS Wiki)
lemma term_divides {i j : ℕ} (h : i < j) : a (i+1) ∣ b j := by
  induction j, h using Nat.le_induction with
  | base => exact dvd_mul_left _ _
  | succ j _ ih => exact dvd_mul_of_dvd_left ih _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a7c212cf6d/reductions/OeisA945.every_prime_occurs.R1.H2.R2.lean (via LTS Wiki)
lemma term_unique {i j : ℕ} (h : i < j) : a (i+1) ≠ a (j+1) := by
  intro e
  have hd := term_divides h
  rw [e] at hd
  exact (next_prime j).not_dvd_one ((Nat.dvd_add_iff_right hd).2
    (show a (j+1) ∣ b j + 1 from Nat.minFac_dvd _))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a7c212cf6d/reductions/OeisA945.every_prime_occurs.R1.H2.R2.lean (via LTS Wiki)
lemma term_injective : Function.Injective (fun i => a (i+1)) := by
  intro i j he
  rcases lt_trichotomy i j with hij | hij | hij
  · exact (term_unique hij he).elim
  · exact hij
  · exact (term_unique hij he.symm).elim


lemma late_terms (p : ℕ) : ∃ B, ∀ n ≥ B, p < a (n+1) := by
  obtain ⟨B,hB⟩ := ((Set.finite_Iic p).preimage term_injective.injOn).bddAbove
  refine ⟨B+1, fun n hn => ?_⟩
  by_contra! h
  have : n ≤ B := hB (show n ∈ (fun i => a (i+1)) ⁻¹' Set.Iic p from h)
  omega

variable {p : ℕ} [Fact p.Prime]

lemma prefix_ne_zero (miss : ∀ i, a (i+1) ≠ p) (n : ℕ) : (b n : ZMod p) ≠ 0 := by
  induction n with
  | zero => simp [b]
  | succ n ih =>
    change ((b n * a (n+1) : ℕ) : ZMod p) ≠ 0
    rw [Nat.cast_mul]
    refine mul_ne_zero ih ?_
    intro h
    rcases (Nat.dvd_prime (next_prime n)).mp ((ZMod.natCast_eq_zero_iff _ _).mp h) with e | e
    · exact (Fact.out : p.Prime).ne_one e
    · exact miss n e.symm

lemma represent (S : Finset (ZMod p)) (hnz : ∀ x ∈ S, x ≠ 0)
    (hcard : p < 2 * S.card) (g : ZMod p) (hg : g ≠ 0) :
    ∃ x ∈ S, ∃ y ∈ S, x * y = g := by
  let f : ZMod p → ZMod p := fun y => g / y
  have hf : Function.Injective f := by
    intro x y he
    change g / x = g / y at he
    simp only [div_eq_mul_inv] at he
    exact inv_injective (mul_left_cancel₀ hg he)
  have hc := card_union_add_card_inter S (S.image f)
  rw [card_image_of_injective S hf] at hc
  have hu := card_le_univ (S ∪ S.image f)
  rw [ZMod.card] at hu
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (show 0 < (S ∩ S.image f).card by omega)
  obtain ⟨hxS,hxF⟩ := mem_inter.mp hx
  obtain ⟨y,hy,rfl⟩ := mem_image.mp hxF
  exact ⟨_,hxS,y,hy,div_mul_cancel₀ g (hnz y hy)⟩

/-- A generator can move any initial unit to −1 in at most p−2 steps. -/
lemma move_to_neg_one (g : (ZMod p)ˣ) (hg : ∀ y, y ∈ Submonoid.powers g)
    (u : ZMod p) (hu : u ≠ 0) : ∃ k ≤ p-2, u * (g : ZMod p)^k = -1 := by
  let v : (ZMod p)ˣ := Units.mk0 (-1 / u) (div_ne_zero (neg_ne_zero.mpr one_ne_zero) hu)
  obtain ⟨n,hn⟩ := (Submonoid.mem_powers_iff _ _).mp (hg v)
  refine ⟨n % Fintype.card (ZMod p)ˣ, ?_, ?_⟩
  · rw [ZMod.card_units]
    have := (Fact.out : p.Prime).two_le
    have := Nat.mod_lt n (show 0 < p-1 by omega)
    omega
  · rw [← Units.val_pow_eq_pow_val, pow_mod_card, hn]
    exact mul_div_cancel₀ _ hu

lemma run_formula (n L : ℕ) (g : ZMod p)
    (h : ∀ i < L, (a (n+2*i+1) : ZMod p) * a (n+2*i+2) = g)
    (k : ℕ) (hk : k ≤ L) :
    (b (n+2*k) : ZMod p) = (b n : ZMod p) * g^k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show n + 2 * (k+1) = n + 2*k + 2 by omega]
    have step : ∀ t, (b (t+1) : ZMod p) = (b t : ZMod p) * a (t+1) :=
      fun t => Nat.cast_mul (b t) (a (t+1))
    rw [step (n+2*k+1), step (n+2*k), ih (by omega), mul_assoc,
      h k (by omega), pow_succ, mul_assoc]

/-- An omitted prime forbids every sufficiently late generator run.
The threshold works simultaneously for every choice of generator. -/
theorem forbidden_runs (miss : ∀ i, a (i+1) ≠ p) :
    ∃ B, ∀ n ≥ B, ∀ g : (ZMod p)ˣ, (∀ y, y ∈ Submonoid.powers g) →
      ¬ ∀ i < p-2, (a (n+2*i+1) : ZMod p) * a (n+2*i+2) = g := by
  obtain ⟨B,hB⟩ := late_terms p
  refine ⟨B, fun n hn g hg hrun => ?_⟩
  obtain ⟨k,hk,hneg⟩ := move_to_neg_one g hg _ (prefix_ne_zero miss n)
  have he := (run_formula n (p-2) (g : ZMod p) hrun k hk).trans hneg
  have hd : p ∣ b (n+2*k) + 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_add, Nat.cast_one, he, neg_add_cancel]
  exact (hB (n+2*k) (by omega)).not_ge
    (Nat.minFac_le_of_dvd (Fact.out : p.Prime).two_le hd)

/-- More than half the nonzero classes occur arbitrarily late. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∃ S : Finset (ZMod p), p < 2 * S.card ∧
    ∀ x ∈ S, x ≠ 0 ∧ ∀ B : ℕ, ∃ n ≥ B, (a (n+1) : ZMod p) = x

/-- Products of recurrent letters can be sustained as constant pair
products in arbitrarily late runs of length p−2. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → ∀ x y : ZMod p,
    (∀ B : ℕ, ∃ n ≥ B, (a (n+1) : ZMod p) = x) →
    (∀ B : ℕ, ∃ n ≥ B, (a (n+1) : ZMod p) = y) →
    ∀ B : ℕ, ∃ n ≥ B, ∀ i < p-2,
      (a (n+2*i+1) : ZMod p) * a (n+2*i+2) = x * y

theorem main : H1 → H2 → OMA.R_OeisA945_every_prime_occurs_R1.H2 := by
  intro h₁ h₂ p hp hp7
  let : Fact p.Prime := ⟨hp⟩
  by_contra h
  have miss : ∀ i, a (i+1) ≠ p := fun i hi => h ⟨i+1, by omega, hi⟩
  obtain ⟨B,hB⟩ := forbidden_runs miss
  obtain ⟨g,hg⟩ := IsCyclic.exists_monoid_generator (α := (ZMod p)ˣ)
  obtain ⟨S,hc,hS⟩ := h₁ p hp hp7
  obtain ⟨x,hx,y,hy,he⟩ := represent S (fun z hz => (hS z hz).1) hc g g.ne_zero
  obtain ⟨n,hn,hr⟩ := h₂ p hp hp7 x y (hS x hx).2 (hS y hy).2 B
  exact hB n hn g hg (fun i hi => (hr i hi).trans he)

end OMA.R_OeisA945_every_prime_occurs_R1_H2_R3
