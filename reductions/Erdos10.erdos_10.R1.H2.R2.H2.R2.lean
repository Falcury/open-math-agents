import OMAReductions.R_Erdos10_erdos_10_R1_H2_R2
import Mathlib

/-! # Prime powers in short intervals and a divisor split for sparse binary shifts -/

-- Reduction Erdos10.erdos_10.R1.H2.R2.H2.R2
-- Credit: @Falcury
-- Source: https://www.erdosproblems.com/10

namespace OMA.R_Erdos10_erdos_10_R1_H2_R2_H2_R2
open Finset ArithmeticFunction

/-- For fixed exponent at least two, at most one power can occur
in [n − ⌊√n⌋, n]. The strict inequality also covers squares. -/
private theorem spacing {n p q r : ℕ} (hr : 2 ≤ r) (hp : 2 ≤ p) (hpq : p < q)
    (h : n - n.sqrt ≤ p^r) : p^r + n.sqrt < q^r := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j+1 := ⟨r-1, by omega⟩
  have hj : 0 < j := by omega
  have hpj : p ≤ p^j := Nat.le_self_pow hj.ne' _
  have hs : n.sqrt ≤ p^j := by
    by_contra! hlt
    rw [pow_succ] at h
    have hu := Nat.sqrt_le n
    have h0 : n ≤ p^j * p + n.sqrt := by omega
    have h1 := Nat.mul_le_mul_left (p^j) hpj
    have he : p^j + 1 ≤ n.sqrt := by omega
    have h2 := Nat.mul_le_mul he he
    nlinarith
  have hlt : p^j < q^j := Nat.pow_lt_pow_left hpq hj.ne'
  rw [pow_succ, pow_succ]
  calc
    _ ≤ p^j * (p+1) := by rw [mul_add, mul_one]; omega
    _ ≤ p^j * q := Nat.mul_le_mul_left _ hpq
    _ < q^j * q := Nat.mul_lt_mul_of_pos_right hlt (by omega)

private theorem few_powers {n : ℕ} (s : Finset ℕ)
    (hs : ∀ t ∈ s, t ≤ n.sqrt)
    (hp : ∀ t ∈ s, ¬ (n-t).Prime)
    (hw : ∀ t ∈ s, IsPrimePow (n-t)) : s.card ≤ Nat.log 2 n + 1 := by
  have hex : ∀ t ∈ s, ∃ r : ℕ, 2 ≤ r ∧ r ≤ Nat.log 2 n ∧
      ∃ p : ℕ, 2 ≤ p ∧ p^r = n-t := by
    intro t ht
    obtain ⟨p, r, hpr, hr, he⟩ := (isPrimePow_nat_iff _).mp (hw t ht)
    have hr2 : 2 ≤ r := by
      by_contra! h
      rw [show r = 1 by omega, pow_one] at he
      exact hp t ht (he ▸ hpr)
    refine ⟨r, hr2, Nat.le_log_of_pow_le (by decide) ?_, p, hpr.two_le, he⟩
    exact (Nat.pow_le_pow_left hpr.two_le r).trans (he.le.trans (Nat.sub_le _ _))
  choose! f hf using hex
  have hsn : n.sqrt ≤ n := by nlinarith [Nat.sqrt_le n]
  rw [← Finset.card_range (Nat.log 2 n + 1)]
  refine Finset.card_le_card_of_injOn f ?_ ?_
  · intro t ht
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (hf t ht).2.1)
  · intro t ht u hu htu
    obtain ⟨p, hp, he⟩ := (hf t ht).2.2
    obtain ⟨q, hq, hg⟩ := (hf u hu).2.2
    rw [← htu] at hg
    have hr := (hf t ht).1
    have ht' := hs t ht
    have hu' := hs u hu
    rcases lt_trichotomy p q with hlt | rfl | hgt
    · have := spacing (n := n) hr hp hlt (by omega)
      omega
    · omega
    · have := spacing (n := n) hr hq hgt (by omega)
      omega

/-- Proper prime powers can contribute very little total logarithmic weight
in a square-root window. This argument is uniform in the set of shifts. -/
private theorem proper_bound {n : ℕ} (hn : 1000 < n) (s : Finset ℕ)
    (hs : ∀ t ∈ s, t ≤ n.sqrt) (hp : ∀ t ∈ s, ¬ (n-t).Prime) :
    (∑ t ∈ s, Λ (n-t)) ≤ ((Nat.log 2 n : ℝ) + 1) * Real.log n := by
  classical
  let a := s.filter (fun t => IsPrimePow (n-t))
  have sub : a ⊆ s := Finset.filter_subset _ _
  have ha : a.card ≤ Nat.log 2 n + 1 :=
    few_powers (n := n) a (fun t ht => hs t (sub ht)) (fun t ht => hp t (sub ht))
      (fun t ht => (Finset.mem_filter.mp ht).2)
  have he : (∑ t ∈ a, Λ (n-t)) = ∑ t ∈ s, Λ (n-t) :=
    Finset.sum_filter_of_ne (fun t _ h => vonMangoldt_ne_zero_iff.mp h)
  rw [← he]
  calc
    _ ≤ ∑ _t ∈ a, Real.log n := by
      apply Finset.sum_le_sum
      intro t ht
      have h := hs t (sub ht)
      have hroot : n.sqrt < n := by nlinarith [Nat.sqrt_le n]
      have ht' : 0 < n-t := by omega
      exact vonMangoldt_le_log.trans <| Real.log_le_log (by exact_mod_cast ht')
        (by exact_mod_cast Nat.sub_le n t)
    _ = (a.card:ℝ) * Real.log n := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast ha)
      (Real.log_nonneg (by exact_mod_cast (show 1 ≤ n by omega)))

private theorem split_weight (m R : ℕ) (hm : m ≠ 1) :
    (∑ d ∈ m.divisors with d ≤ R, (moebius d : ℝ) * (Real.log R - Real.log d)) +
    (∑ d ∈ m.divisors with ¬ d ≤ R, (moebius d : ℝ) * (Real.log R - Real.log d)) =
      Λ m := by
  have hμ : (∑ d ∈ m.divisors, (moebius d : ℝ)) = 0 := by
    rw [← Int.cast_sum, ← coe_mul_zeta_apply, moebius_mul_coe_zeta, one_apply_ne hm]
    norm_num
  rw [Finset.sum_filter_add_sum_filter_not]
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ, zero_mul,
    ← ArithmeticFunction.log_apply, sum_moebius_mul_log_eq, zero_sub, neg_neg]

/-- Lower bound for the logarithmically weighted small divisors of
odd numbers obtained by subtracting an even sparse binary shift.
The first term absorbs every possible higher prime power. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K, ∃ N : ℕ, ∀ n ≥ N, Odd n →
    let s := ((Finset.range (n.sqrt+1)).filter fun t => Even t ∧ t.bitIndices.length ≤ k)
    let R := n.sqrt.sqrt
    ((Nat.log 2 n : ℝ) + 1) * Real.log n + (s.card:ℝ) / Real.sqrt (Real.log n) <
      ∑ t ∈ s, ∑ d ∈ (n-t).divisors with d ≤ R,
        (moebius d : ℝ) * (Real.log R - Real.log d)

/-- On the complementary divisor range only a one-sided estimate is needed,
and it suffices to obtain it for arbitrarily large fixed binary budgets. -/
def H2 : Prop := ∀ K : ℕ, ∃ k ≥ K, ∃ N : ℕ, ∀ n ≥ N, Odd n →
    let s := ((Finset.range (n.sqrt+1)).filter fun t => Even t ∧ t.bitIndices.length ≤ k)
    let R := n.sqrt.sqrt
    (-((s.card:ℝ) / Real.sqrt (Real.log n))) ≤
      ∑ t ∈ s, ∑ d ∈ (n-t).divisors with ¬ d ≤ R,
        (moebius d : ℝ) * (Real.log R - Real.log d)

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1_H2_R2.H2 := by
  rintro ⟨K, hsmall⟩ hlarge
  obtain ⟨k, hk, N₂, h₂⟩ := hlarge K
  obtain ⟨N₁, h₁⟩ := hsmall k hk
  refine ⟨max N₁ N₂, k, ?_⟩
  intro n hn hn0 ho
  obtain ⟨hleft, hright⟩ := max_le_iff.mp hn
  let s := ((Finset.range (n.sqrt+1)).filter fun t => Even t ∧ t.bitIndices.length ≤ k)
  have hs : ∀ t ∈ s, t ≤ n.sqrt := fun t ht =>
    Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp ht).1)
  have hroot : n.sqrt+1 < n := by nlinarith [Nat.sqrt_le n]
  have he := add_lt_add_of_lt_of_le (h₁ n hleft ho) (h₂ n hright ho)
  rw [add_neg_cancel_right, ← Finset.sum_add_distrib] at he
  have hmass : ((Nat.log 2 n : ℝ) + 1) * Real.log n < ∑ t ∈ s, Λ (n-t) := by
    refine he.trans_eq (Finset.sum_congr rfl ?_)
    intro t ht
    exact split_weight (n-t) n.sqrt.sqrt (by
      have := hs t ht
      omega)
  obtain ⟨t, ht, hprime⟩ : ∃ t ∈ s, (n-t).Prime := by
    by_contra! h
    exact hmass.not_ge (proper_bound hn0 s hs h)
  refine ⟨n-t, hprime, t.bitIndices.toFinset, ?_, ?_⟩
  · rw [List.toFinset_card_of_nodup Nat.bitIndices_nodup]
    exact (Finset.mem_filter.mp ht).2.2
  · rw [List.sum_toFinset _ Nat.bitIndices_nodup, Nat.sum_map_two_pow_bitIndices]
    have := hs t ht
    omega

end OMA.R_Erdos10_erdos_10_R1_H2_R2_H2_R2
