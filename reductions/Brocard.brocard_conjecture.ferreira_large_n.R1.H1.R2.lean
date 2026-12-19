import OMAReductions.R_Brocard_brocard_conjecture_ferreira_large_n_R1
import Mathlib

-- Reduction Brocard.brocard_conjecture.ferreira_large_n.R1.H1.R2 of step Brocard.brocard_conjecture.ferreira_large_n.R1.H1
-- Credit: @Falcury

namespace OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R2

/-!
Use the weight from (1.1) of L. A. Ferreira, arXiv:2307.08725v4, at λ = 1/2, c = 1.
No asymptotic or analytic continuation is taken for granted. Even a persistent
15% error on either side suffices. The sum uses a strict cutoff, which costs
nothing at the composite endpoints used below.
-/

open Filter Finset Real

private lemma detect {a b : ℕ} (ha : ¬ a.Prime)
    (hs : Real.sqrt a + 2 / 5 ≤ Real.sqrt b) (w : ℕ → ℝ)
    (hu : 20 * (∑ p ∈ (range a).filter Nat.Prime, w p) ≤ 23 * exp (Real.sqrt a))
    (hl : 17 * exp (Real.sqrt b) ≤ 20 * (∑ p ∈ (range b).filter Nat.Prime, w p)) :
    ∃ p ∈ Ioo a b, Nat.Prime p := by
  have hab : a ≤ b := by
    by_contra! h
    have := Real.sqrt_le_sqrt (Nat.cast_le.mpr h.le : (b : ℝ) ≤ a)
    linarith
  by_contra! hn
  have he : (range b).filter Nat.Prime = (range a).filter Nat.Prime := by
    ext p
    simp only [mem_filter, mem_range]
    refine ⟨fun ⟨hp, hpr⟩ => ⟨?_, hpr⟩, fun ⟨hp, hpr⟩ => ⟨lt_of_lt_of_le hp hab, hpr⟩⟩
    rcases lt_trichotomy p a with h | rfl | h
    · exact h
    · exact (ha hpr).elim
    · exact (hn p (mem_Ioo.mpr ⟨h, hp⟩) hpr).elim
  rw [he] at hl
  have hg := Real.exp_le_exp.mpr hs
  rw [Real.exp_add] at hg
  have hd := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (2 / 5)) (Real.exp_pos (Real.sqrt a)).le
  linarith [Real.exp_pos (Real.sqrt a)]

private lemma separation (x : ℕ) (hx : 3 ≤ x) :
    Real.sqrt (↑(x * (x - 1) : ℕ)) + 2 / 5 ≤ Real.sqrt (↑(x ^ 2 : ℕ)) ∧
    Real.sqrt (↑(x ^ 2 : ℕ)) + 2 / 5 ≤ Real.sqrt (↑(x * (x + 1) : ℕ)) := by
  have h : (3 : ℝ) ≤ x := by exact_mod_cast hx
  push_cast [Nat.cast_sub (show 1 ≤ x by omega)]
  rw [Real.sqrt_sq (Nat.cast_nonneg x)]
  constructor
  · rw [← le_sub_iff_add_le, Real.sqrt_le_iff]
    exact ⟨by linarith, by nlinarith⟩
  · apply Real.le_sqrt_of_sq_le
    nlinarith

/-- Lower estimate for the exponentially weighted prime sum. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, 17 * exp (Real.sqrt n) ≤
  20 * ∑ p ∈ (range n).filter Nat.Prime, log p * exp (Real.sqrt p) / (2 * Real.sqrt p)

/-- Upper estimate controlling the contribution from all earlier primes. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop,
  20 * (∑ p ∈ (range n).filter Nat.Prime, log p * exp (Real.sqrt p) / (2 * Real.sqrt p)) ≤
    23 * exp (Real.sqrt n)

theorem main : H1 → H2 → OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1.H1 := by
  intro hl hu
  obtain ⟨N, hb⟩ := eventually_atTop.1 (Filter.Eventually.and hl hu)
  filter_upwards [eventually_ge_atTop (max 3 N)] with x hx
  obtain ⟨hx3, hxN⟩ := max_le_iff.mp hx
  have h₁ : N ≤ x * (x - 1) := hxN.trans (Nat.le_mul_of_pos_right x (by omega))
  have h₂ : N ≤ x ^ 2 := hxN.trans (by nlinarith)
  have h₃ : N ≤ x * (x + 1) := hxN.trans (Nat.le_mul_of_pos_right x (by omega))
  have hs := separation x hx3
  let w := fun p : ℕ => log p * exp (Real.sqrt p) / (2 * Real.sqrt p)
  constructor
  · apply detect (Nat.not_prime_mul (by omega) (by omega)) _ w (hb _ h₁).2 (hb _ h₂).1
    exact hs.1
  · apply detect (by rw [sq]; exact Nat.not_prime_mul (by omega) (by omega)) _ w (hb _ h₂).2 (hb _ h₃).1
    exact hs.2

end OMA.R_Brocard_brocard_conjecture_ferreira_large_n_R1_H1_R2
