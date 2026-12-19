import OMAReductions.R_Erdos478_erdos_478_R1_H2_R1

-- Reduction Erdos478.erdos_478.R1.H2.R1.H1.R1 of step Erdos478.erdos_478.R1.H2.R1.H1
-- Credit: @Falcury

namespace OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1

open Finset Filter
open scoped Topology Classical

-- The correction for multiplicities at least two sums to 1/e.
lemma coefficients (δ : ℝ) (hδ : 0 < δ) :
    let b := 1 / Real.exp 1
    ∃ K : ℕ, b - δ < ∑ i ∈ range K, ((1 - b) * ((i : ℝ) + 2) - 1) /
      ((i + 2).factorial : ℝ) ∧
      ∑ i ∈ range K, ((1 - b) * ((i : ℝ) + 2) - 1) / ((i + 2).factorial : ℝ) ≤ 2 := by
  let b := 1 / Real.exp 1
  have he := Real.exp_one_gt_two
  have h : HasSum (fun n : ℕ => 1 / (n.factorial : ℝ)) (Real.exp 1) := by
    simpa [Real.exp_eq_exp_ℝ] using NormedSpace.expSeries_div_hasSum_exp (1 : ℝ)
  have h₁ : HasSum (fun n : ℕ => 1 / ((n + 1).factorial : ℝ)) (Real.exp 1 - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr h
  have h₂ : HasSum (fun n : ℕ => 1 / ((n + 2).factorial : ℝ)) (Real.exp 1 - 1 - 1) := by
    simpa using (hasSum_nat_add_iff' 1).mpr h₁
  have hs : HasSum (fun i : ℕ => ((1 - b) * ((i : ℝ) + 2) - 1) /
      ((i + 2).factorial : ℝ)) b := by
    convert! (h₁.mul_left (1 - b)).sub h₂ using 1
    · funext i
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
      field_simp
      ring
    · dsimp [b]
      field_simp
      ring
  have hb : b < 2 := (div_lt_iff₀ (Real.exp_pos 1)).mpr (by linarith)
  obtain ⟨K, hK, hK'⟩ := (hs.tendsto_sum_nat.eventually
    (Ioo_mem_nhds (sub_lt_self b hδ) hb)).exists
  exact ⟨K, hK, hK'.le⟩

-- Dropping the higher multiplicities only weakens this inequality.
lemma weighted_count {W : Type} [Fintype W] (n : W → ℕ) (b : ℝ) (hb : b ≤ 1 / 2)
    (K : ℕ) :
    let N := fun j : ℕ => ((univ.filter fun r => n r = j).card : ℝ)
    (Fintype.card W : ℝ) + ∑ i ∈ range K, ((1 - b) * ((i : ℝ) + 2) - 1) * N (i + 2)
      ≤ N 0 + (1 - b) * ∑ r, (n r : ℝ) + b * N 1 := by
  let w := fun i : ℕ => (1 - b) * ((i : ℝ) + 2) - 1
  have point (m : ℕ) :
      1 + ∑ i ∈ range K, (if m = i + 2 then w i else 0)
        ≤ (if m = 0 then (1 : ℝ) else 0) + (1 - b) * m + (if m = 1 then b else 0) := by
    match m with
    | 0 => simp
    | 1 => simp
    | j + 2 =>
      simp only [Nat.add_right_cancel_iff, sum_ite_eq, Nat.cast_add, Nat.cast_ofNat,
        show j + 2 ≠ 0 by omega, show j + 2 ≠ 1 by omega, if_false, zero_add, add_zero]
      split
      · simp [w]
      · nlinarith [Nat.cast_nonneg (α := ℝ) j]
  have sum_if (j : ℕ) (a : ℝ) :
      (∑ r, if n r = j then a else 0) = a * ((univ.filter fun r => n r = j).card : ℝ) := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have ht := sum_le_sum (s := univ) (fun r _ => point (n r))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_univ, nsmul_eq_mul, mul_one] at ht
  rw [sum_comm (s := univ) (t := range K)] at ht
  simpa only [sum_if, one_mul] using ht

lemma use_counts (p : ℕ) [Fact p.Prime] (n : ZMod p → ℕ)
    (hn : ∑ r, (n r : ℝ) ≤ p) (b δ : ℝ) (hb : b ≤ 1 / 2) (hδ : 0 < δ)
    (K : ℕ) :
    let N := fun j : ℕ => ((univ.filter fun r => n r = j).card : ℝ)
    let w := fun i : ℕ => (1 - b) * ((i : ℝ) + 2) - 1
    let S := ∑ i ∈ range K, w i / ((i + 2).factorial : ℝ)
    b - δ < S → S ≤ 2 →
    (∀ i ∈ range K, N 1 - 2 * δ * p ≤ ((i + 2).factorial : ℝ) * N (i + 2)) →
    b - 8 * δ < N 0 / p := by
  intro N w S hS hS' h
  have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out : p.Prime).pos
  have hN : N 1 ≤ (p : ℝ) := by
    simpa [N, ZMod.card] using
      (Nat.cast_le (α := ℝ)).mpr (card_filter_le (univ : Finset (ZMod p)) (fun r => n r = 1))
  have hT : S * (N 1 - 2 * δ * p) ≤ ∑ i ∈ range K, w i * N (i + 2) := by
    dsimp only [S]
    rw [sum_mul]
    refine sum_le_sum fun i hi => ?_
    have hw : 0 ≤ w i := by
      dsimp [w]
      nlinarith [Nat.cast_nonneg (α := ℝ) i]
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_left (h i hi) hw).trans_eq (by ring)
  have hc := weighted_count n b hb K
  rw [ZMod.card] at hc
  change (p : ℝ) + ∑ i ∈ range K, w i * N (i + 2) ≤
    N 0 + (1 - b) * ∑ r, (n r : ℝ) + b * N 1 at hc
  have h0 : 0 ≤ N 1 := Nat.cast_nonneg _
  rw [lt_div_iff₀ hp]
  linarith only [hc, hT, mul_le_mul_of_nonneg_left hn (show 0 ≤ 1 - b by linarith),
    mul_le_mul_of_nonneg_right hS.le h0, mul_le_mul_of_nonneg_left hN hδ.le,
    mul_le_mul_of_nonneg_right hS' (mul_pos hδ hp).le, mul_pos hδ hp]

-- Compare singletons with doubletons, up to sublinear error.
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    let n := fun r : ZMod p => ((Ico 1 p).filter fun k : ℕ => (k.factorial : ZMod p) = r).card
    let N := fun j : ℕ => ((univ.filter fun r => n r = j).card : ℝ)
    N 1 ≤ 2 * N 2 + δ * p

-- For each fixed larger multiplicity, only a one-sided comparison is needed.
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∀ δ : ℝ, 0 < δ → ∃ P : ℕ, ∀ (p : ℕ) [Fact p.Prime], P ≤ p →
    let n := fun r : ZMod p => ((Ico 1 p).filter fun k : ℕ => (k.factorial : ZMod p) = r).card
    let N := fun j : ℕ => ((univ.filter fun r => n r = j).card : ℝ)
    2 * N 2 ≤ (k.factorial : ℝ) * N k + δ * p

theorem main : H1 → H2 → OMA.R_Erdos478_erdos_478_R1_H2_R1.H1 := by
  intro single higher ε hε
  let δ := ε / 16
  have hδ : 0 < δ := by unfold δ; positivity
  let b := 1 / Real.exp 1
  have hb : b ≤ 1 / 2 := (div_le_div_of_nonneg_left (by norm_num) (by norm_num)
    Real.exp_one_gt_two.le)
  obtain ⟨K, hK, hK'⟩ := coefficients δ hδ
  obtain ⟨P, hP⟩ := single δ hδ
  choose Q hQ using fun j : ℕ => higher (j + 3) (by omega) δ hδ
  refine ⟨max P ((range K).sup Q), ?_⟩
  intro p hp hlarge
  let n := fun r : ZMod p => ((Ico 1 p).filter fun k : ℕ => (k.factorial : ZMod p) = r).card
  let N := fun j : ℕ => ((univ.filter fun r => n r = j).card : ℝ)
  have mass : ∑ r, (n r : ℝ) ≤ p := by
    rw [← Nat.cast_sum]
    dsimp only [n]
    rw [sum_card_fiberwise_eq_card_filter (Ico 1 p) univ
      (fun k : ℕ => (k.factorial : ZMod p))]
    simp [Nat.card_Ico]
  have ratios (i : ℕ) (hi : i ∈ range K) :
      N 1 - 2 * δ * p ≤ ((i + 2).factorial : ℝ) * N (i + 2) := by
    have hs : N 1 ≤ 2 * N 2 + δ * p := hP p (le_max_left _ _ |>.trans hlarge)
    cases i with
    | zero =>
      norm_num [Nat.factorial]
      linarith [show 0 ≤ δ * (p : ℝ) by positivity]
    | succ j =>
      have hj : j ∈ range K := mem_range.mpr (by simp at hi; omega)
      have hd : 2 * N 2 ≤ ((j + 3).factorial : ℝ) * N (j + 3) + δ * p :=
        hQ j p ((le_sup hj).trans ((le_max_right _ _).trans hlarge))
      change N 1 - 2 * δ * p ≤ ((j + 3).factorial : ℝ) * N (j + 3)
      linarith
  have bound : b - 8 * δ < N 0 / p := use_counts p n mass b δ hb hδ K hK hK' ratios
  rw [show ε / 2 = 8 * δ by dsimp [δ]; ring]
  simpa only [N, n, card_eq_zero, filter_eq_empty_iff, ne_eq, b] using bound

end OMA.R_Erdos478_erdos_478_R1_H2_R1_H1_R1
