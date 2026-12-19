import OMAReductions.R_oeis_a069197_R1

/-!
# An integer growth certificate from the division frequencies

Credit: @Falcury
Source: https://oeis.org/A069197

For a pair x,y use the potential (x y²)^5. An undivided step
multiplies it by at least 1024, a halving never decreases it,
and a division by three loses at most a factor 64.
The two prefix conditions together give arbitrarily large
potentials and hence exclude every eventual period.
-/

namespace OMA.R_oeis_a069197_R1_H2_R2

open OMA.S_oeis_a069197 Finset

/-- At least a quarter of the sums are undivided on arbitrarily long prefixes. -/
def H1 : Prop :=
  ∀ M : ℕ, ∃ n ≥ M, n ≤ 4 * (∑ i ∈ range n,
    if ¬ 3 ∣ a (i+2) + a (i+1) ∧ ¬ 2 ∣ a (i+2) + a (i+1) then 1 else 0)

/-- At most two fifths of the sums on each sufficiently long prefix use division by 3. -/
def H2 : Prop :=
  ∃ M : ℕ, ∀ n ≥ M, 5 * (∑ i ∈ range n,
    if 3 ∣ a (i+2) + a (i+1) then 1 else 0) ≤ 2 * n

theorem single (x y : ℕ) :
    (x*y^2)^5 * 2^(10 * (if ¬ 3 ∣ y+x ∧ ¬ 2 ∣ y+x then 1 else 0 : ℕ)) ≤
    (y*(step (y+x))^2)^5 * 2^(6 * (if 3 ∣ y+x then 1 else 0 : ℕ)) := by
  have am : 4*x*y ≤ (y+x)^2 := by rw [add_comm y x]; exact four_mul_le_sq_add x y
  have h : 4^5 * (x*y^2)^5 ≤ (y*(y+x)^2)^5 := by
    rw [← mul_pow]
    apply Nat.pow_le_pow_left
    calc
      _ = y * (4*x*y) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ am
  by_cases t : 3 ∣ y+x
  · obtain ⟨z,hz⟩ := t
    have d : step (y+x) = z := by simp [step,hz]
    simp only [d,show 3 ∣ y+x from ⟨z,hz⟩,not_true,false_and,if_false,if_true,
      mul_zero,pow_zero,mul_one]
    rw [hz] at h
    nlinarith only [h, Nat.zero_le (y^5*z^10)]
  · by_cases e : 2 ∣ y+x
    · obtain ⟨z,hz⟩ := e
      have d : step (y+x) = z := by rw [step,if_neg t,if_pos ⟨z,hz⟩,hz]; simp
      simp only [d,t,show 2 ∣ y+x from ⟨z,hz⟩,not_true,and_false,if_false,
        mul_zero,pow_zero,mul_one]
      rw [hz] at h
      nlinarith only [h]
    · simp [step,t,e]
      nlinarith only [h]

theorem growth (n : ℕ) :
    2^(10 * (∑ i ∈ range n,
      if ¬ 3 ∣ a (i+2) + a (i+1) ∧ ¬ 2 ∣ a (i+2) + a (i+1) then 1 else 0 : ℕ)) ≤
    (a (n+1)*a (n+2)^2)^5 * 2^(6 * (∑ i ∈ range n,
      if 3 ∣ a (i+2) + a (i+1) then 1 else 0 : ℕ)) := by
  induction n with
  | zero => simp [a]
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,mul_add,mul_add 6,pow_add,pow_add 2 (6 * _)]
    calc
      _ ≤ _ := Nat.mul_le_mul_right _ ih
      _ = _ := mul_right_comm _ _ _
      _ ≤ _ := Nat.mul_le_mul_right _ (single (a (n+1)) (a (n+2)))
      _ = _ := by rw [mul_assoc, mul_comm (2 ^ (6 * (if 3 ∣ a (n+2) + a (n+1) then 1 else 0 : ℕ)))]; rfl

theorem bounded {N T : ℕ} (ht : 2 ≤ T) (h : ∀ n ≥ N, a (n+T) = a n) :
    ∃ B, ∀ n, a n ≤ B := by
  refine ⟨(range (N+T)).sup a, ?_⟩
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n < N+T
    · exact le_sup (f := a) (mem_range.mpr small)
    · have eq := h (n-T) (by omega)
      rw [Nat.sub_add_cancel (by omega : T ≤ n)] at eq
      rw [eq]
      exact ih (n-T) (by omega)

theorem main : H1 → H2 → OMA.R_oeis_a069197_R1.H2 := by
  intro uncut thirds N T ht
  by_contra! per
  obtain ⟨B,hB⟩ := bounded ht per
  let L := (B*B^2)^5
  obtain ⟨M,hm⟩ := thirds
  obtain ⟨n,hn,hu⟩ := uncut (M + 10*L)
  have hc := hm n (by omega)
  let u := ∑ i ∈ range n,
    if ¬ 3 ∣ a (i+2) + a (i+1) ∧ ¬ 2 ∣ a (i+2) + a (i+1) then 1 else 0
  let t := ∑ i ∈ range n, if 3 ∣ a (i+2) + a (i+1) then 1 else 0
  change n ≤ 4*u at hu
  change 5*t ≤ 2*n at hc
  have gap : L + 6*t ≤ 10*u := by omega
  have cap : (a (n+1)*a (n+2)^2)^5 ≤ L :=
    Nat.pow_le_pow_left (Nat.mul_le_mul (hB _) (Nat.pow_le_pow_left (hB _) _)) _
  have bad : 2^L * 2^(6*t) ≤ L * 2^(6*t) := by
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) gap).trans
      ((growth n).trans (Nat.mul_le_mul_right _ cap))
  exact (Nat.lt_two_pow_self (n := L)).not_ge
    (Nat.le_of_mul_le_mul_right bad (by positivity))

end OMA.R_oeis_a069197_R1_H2_R2
