import OMAReductions.R_oeis_a214923_R1

-- Reduction oeis-a214923.R1.H2.R2 of step oeis-a214923.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a214923_R1_H2_R2

open Finset OMA.S_oeis_a214923

/- X j is the average excess of the retained digits above 2/3 on the
disjoint block [n,2n) relative to off, n = T^2 * 2^j. All three inputs
concern increments only. No cumulative balance occurs in any estimate. -/
/-- Small signed mean at arbitrarily long horizons for cofinal cutoffs. -/
def H1 : Prop :=
  ∀ N : ℕ, ∃ m ≥ N,
    let b := m + 6
    let T : ℕ := 96 * 2 ^ m
    let h := fun k : ℕ => balance (Nat.fib (k + (2*b+1)) / 2^b)
    let X := fun j : ℕ =>
      let q : ℕ := T * 2^j
      let n : ℕ := q * T
      (((∑ k ∈ range n, h (n+k)) - 64 * (2 : ℤ)^m * q : ℤ) : ℝ) / n
    ∀ K : ℕ, ∃ M ≥ K, 128 * (∑ j ∈ range M, X j) ≤ (M : ℝ)

/-- Lower second moment on each sequence of disjoint blocks. -/
def H2 : Prop :=
  ∀ m : ℕ,
    let b := m + 6
    let T : ℕ := 96 * 2 ^ m
    let h := fun k : ℕ => balance (Nat.fib (k + (2*b+1)) / 2^b)
    let X := fun j : ℕ =>
      let q : ℕ := T * 2^j
      let n : ℕ := q * T
      (((∑ k ∈ range n, h (n+k)) - 64 * (2 : ℤ)^m * q : ℤ) : ℝ) / n
    ∃ K : ℕ, ∀ M ≥ K, (M : ℝ) ≤ 4 * (∑ j ∈ range M, X j ^ 2)

/-- Upper fourth moment to control large increments. -/
def H3 : Prop :=
  ∀ m : ℕ,
    let b := m + 6
    let T : ℕ := 96 * 2 ^ m
    let h := fun k : ℕ => balance (Nat.fib (k + (2*b+1)) / 2^b)
    let X := fun j : ℕ =>
      let q : ℕ := T * 2^j
      let n : ℕ := q * T
      (((∑ k ∈ range n, h (n+k)) - 64 * (2 : ℤ)^m * q : ℤ) : ℝ) / n
    ∃ K : ℕ, ∀ M ≥ K, (∑ j ∈ range M, X j ^ 4) ≤ 8 * (M : ℝ)

lemma quartic (x : ℝ) : 64*x^2 ≤ 256*|x| + x^4 := by
  rcases le_total |x| 4 with h | h
  · have hh := mul_le_mul_of_nonneg_left h (abs_nonneg x)
    rw [← sq, sq_abs] at hh
    linarith [show 0 ≤ x^4 by positivity]
  · nlinarith [sq_nonneg (x^2-32)]

/-- Nonnegative levels would keep the absolute first moment of the
increments small. Sum the resulting quartic bound with its boundary term. -/
lemma budget (A X : ℕ → ℝ) (rec : ∀ j, 2 * A (j+1) = A j + X j)
    (pos : ∀ j, 0 ≤ A j) (M : ℕ) :
    64 * (∑ j ∈ range M, X j ^ 2) + 1024 * A M ≤
      768 * (∑ j ∈ range M, X j) + (∑ j ∈ range M, X j ^ 4) + 1024 * A 0 := by
  induction M with
  | zero => simp
  | succ M ih =>
    have ha : |X M| ≤ 3 * X M + 4 * A M - 4 * A (M+1) := by
      rw [abs_le]
      constructor <;> linarith [pos M, pos (M+1), rec M]
    simp only [sum_range_succ]
    linarith [quartic (X M)]

lemma force_negative (A X : ℕ → ℝ) (rec : ∀ j, 2 * A (j+1) = A j + X j)
    (first : ∀ K : ℕ, ∃ M ≥ K, 128 * (∑ j ∈ range M, X j) ≤ (M : ℝ))
    (second : ∃ K : ℕ, ∀ M ≥ K, (M : ℝ) ≤ 4 * (∑ j ∈ range M, X j ^ 2))
    (fourth : ∃ K : ℕ, ∀ M ≥ K, (∑ j ∈ range M, X j ^ 4) ≤ 8 * (M : ℝ)) :
    ∃ j, A j < 0 := by
  by_contra! h
  obtain ⟨k₂, h₂⟩ := second
  obtain ⟨k₄, h₄⟩ := fourth
  obtain ⟨k, hk⟩ := exists_nat_gt (512 * A 0)
  obtain ⟨M, hM, hm⟩ := first (k+k₂+k₄)
  have hl : (k : ℝ) ≤ M := by exact_mod_cast (show k ≤ M by omega)
  linarith [h₂ M (by omega), h₄ M (by omega), h M, budget A X rec h M]

lemma doubling (h : ℕ → ℤ) (p c : ℤ) (q T : ℕ) (hq : 0 < q) (ht : 0 < T) :
    let n := q*T
    2 * (((p + (∑ k ∈ range (n+n), h k) - c * (q+q : ℕ) : ℤ) : ℝ) / (n+n : ℕ)) =
    (((p + (∑ k ∈ range n, h k) - c * q : ℤ) : ℝ) / n) +
      ((((∑ k ∈ range n, h (n+k)) - c * q : ℤ) : ℝ) / n) := by
  intro n
  have hn : (0 : ℝ) < n := by unfold n; positivity
  rw [sum_range_add]
  push_cast
  field_simp
  ring

theorem main : H1 → H2 → H3 → OMA.R_oeis_a214923_R1.H2 := by
  intro first second fourth N
  obtain ⟨m, hm, hf⟩ := first N
  let b := m + 6
  let T : ℕ := 96 * 2 ^ m
  let h := fun k : ℕ => balance (Nat.fib (k + (2*b+1)) / 2^b)
  let c := 64 * (2 : ℤ)^m
  let p := ∑ k ∈ range (2*b+1), balance (Nat.fib k)
  let q := fun j : ℕ => T * 2^j
  let n := fun j : ℕ => q j * T
  let A := fun j : ℕ => ((p + (∑ k ∈ range (n j), h k) - c * q j : ℤ) : ℝ) / n j
  let X := fun j : ℕ =>
    ((((∑ k ∈ range (n j), h (n j+k)) - c * q j : ℤ) : ℝ) / n j)
  have ht : 0 < T := by unfold T; positivity
  have hq (j : ℕ) : 0 < q j := by unfold q; positivity
  have recurrence (j : ℕ) : 2 * A (j+1) = A j + X j := by
    have e : q (j+1) = q j + q j := by unfold q; rw [pow_succ]; ring
    have e' : n (j+1) = n j + n j := by unfold n; rw [e, add_mul]
    unfold A X
    rw [e', e]
    exact doubling h p c (q j) T (hq j) ht
  obtain ⟨j,hj⟩ := force_negative A X recurrence hf (second m) (fourth m)
  have hn : (0 : ℝ) < n j := by
    exact_mod_cast (show 0 < n j from Nat.mul_pos (hq j) ht)
  unfold A at hj
  rw [div_lt_iff₀ hn, zero_mul] at hj
  have hi : p + (∑ k ∈ range (n j), h k) - c * q j < 0 := by exact_mod_cast hj
  refine ⟨m, n j, hm, ?_, ?_⟩
  · change T^2 ≤ q j * T
    rw [sq]
    exact Nat.mul_le_mul_right T (Nat.le_mul_of_pos_right T (by positivity : 0 < (2:ℕ)^j))
  · dsimp only
    have hd : n j / T = q j := Nat.mul_div_cancel _ ht
    have hr : n j % T = 0 := Nat.mul_mod_left _ _
    change (∑ k ∈ range (n j), h k) < c * (n j / T : ℕ) - p -
      ∑ k ∈ range (n j % T), ∑ l ∈ range b,
        (2 * ((Nat.fib (k + (2*b+1)) / 2^l % 2 : ℕ) : ℤ) - 1)
    rw [hd, hr, range_zero, sum_empty]
    linarith

end OMA.R_oeis_a214923_R1_H2_R2
