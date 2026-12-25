import OMAReductions.R_Erdos406_erdos_406_variants_one_two_R1
import Mathlib.NumberTheory.Multiplicity

-- Reduction Erdos406.erdos_406.variants.one_two.R1.H2.R2 of step Erdos406.erdos_406.variants.one_two.R1.H2
-- Credit: @Falcury

/-! A zero-free ternary expansion forces an unusually large decrease in
the digit sum under doubling, unless the original digit sum was already
unusually high. We get two one-sided estimates on the same sequence.
The argument uses no search through candidate exponents. -/

namespace OMA.R_Erdos406_erdos_406_variants_one_two_R1_H2_R2

open Nat

/-- Adding one cancels each trailing 2. -/
theorem sum_succ (x : ℕ) :
    (digits 3 (x+1)).sum + 2 * padicValNat 3 (x+1) = (digits 3 x).sum + 1 := by
  have a := sub_one_mul_padicValNat_factorial (p:=3) x
  have b := sub_one_mul_padicValNat_factorial (p:=3) (x+1)
  rw [factorial_succ, padicValNat.mul (by omega) (factorial_ne_zero x)] at b
  have h := digit_sum_le 3 x
  have h' := digit_sum_le 3 (x+1)
  omega

/-- Double with an incoming carry of one. A 1 or 2 propagates that
carry. A zero interrupts it, making the inequality strict. -/
theorem carry_test (x : ℕ) :
    2*(digits 3 x).sum + 1 ≤ (digits 3 (2*x+1)).sum + 2*(digits 3 x).length ∧
    (digits 3 x ⊆ [1,2] ↔
      2*(digits 3 x).sum + 1 = (digits 3 (2*x+1)).sum + 2*(digits 3 x).length) := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hz : x = 0
    · subst x; decide
    obtain ⟨le, iff⟩ := ih (x/3) (by omega)
    rw [digits_eq_cons_digits_div (by decide : 1 < 3) hz,
        digits_eq_cons_digits_div (by decide : 1 < 3) (show 2*x+1 ≠ 0 by omega)]
    simp only [List.sum_cons, List.length_cons, List.cons_subset, iff]
    rcases (show x%3=0 ∨ x%3=1 ∨ x%3=2 by omega) with h|h|h
    · rw [show (2*x+1)/3 = 2*(x/3) by omega, h]
      have lost := sum_succ (2*(x/3))
      simp only [show (0:ℕ) ∉ [1,2] by decide, false_and, false_iff]
      omega
    · rw [show (2*x+1)/3 = 2*(x/3)+1 by omega, h]
      simp only [show (1:ℕ) ∈ [1,2] by decide, true_and]
      omega
    · rw [show (2*x+1)/3 = 2*(x/3)+1 by omega, h]
      simp only [show (2:ℕ) ∈ [1,2] by decide, true_and]
      omega

/-- The loss from dropping the incoming carry is at most twice
one plus the 3-adic valuation of the next exponent. -/
theorem carry_loss (k : ℕ) :
    padicValNat 3 (2^(k+1)+1) ≤ 1 + padicValNat 3 (k+1) := by
  have e := padicValNat.pow_sub_pow (p:=3) (x:=4) (y:=1)
    (by decide) (by decide) (by decide) (by decide) (n:=k+1) (by omega)
  rw [one_pow, show (4:ℕ)-1=3 by decide, padicValNat_self] at e
  have hx : 1 < 2^(k+1) := one_lt_pow₀ (by decide) (by omega)
  have he : 4^(k+1)-1 = (2^(k+1)+1)*(2^(k+1)-1) := by
    rw [← Nat.pow_two_sub_pow_two, ← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [he, padicValNat.mul (by omega) (by omega)] at e
  omega

/-- Equivalently, test a central binomial coefficient with an extra
factor accounting for the low string of ones. -/
theorem binomial_test (x : ℕ) :
    digits 3 x ⊆ [1,2] ↔
      padicValNat 3 ((2*x).choose x) + padicValNat 3 (2*x+1) =
        (digits 3 x).length := by
  have hc : (2*x).choose x ≠ 0 := Nat.choose_ne_zero (by omega)
  have f := Nat.add_choose_mul_factorial_mul_factorial x x
  rw [← two_mul] at f
  have a := sub_one_mul_padicValNat_factorial (p:=3) x
  have b := sub_one_mul_padicValNat_factorial (p:=3) (2*x)
  rw [← f, padicValNat.mul (mul_ne_zero hc (factorial_ne_zero x)) (factorial_ne_zero x),
    padicValNat.mul hc (factorial_ne_zero x)] at b
  have s := sum_succ (2*x)
  have h := digit_sum_le 3 x
  have h' := digit_sum_le 3 (2*x)
  rw [(carry_test x).2]
  omega

private theorem valuation_small {k : ℕ} (hk : 1000 < k) :
    100 * (1 + padicValNat 3 (k+1)) ≤ k := by
  let v := padicValNat 3 (k+1)
  have dvd : 3^v ∣ k+1 := (padicValNat_dvd_iff_le (by omega)).mpr le_rfl
  have bound := Nat.le_of_dvd (by omega : 0 < k+1) dvd
  have grow (t : ℕ) (ht : 9 ≤ t) : 100 * (1+t) + 1 ≤ 3^t := by
    induction t, ht using Nat.le_induction with
    | base => decide
    | succ t ht ih => rw [pow_succ]; omega
  change 100 * (1+v) ≤ k
  by_cases hv : 9 ≤ v
  · have := grow v hv
    omega
  omega

private theorem length_lower (k : ℕ) :
    5*k < 8*(digits 3 (2^k)).length := by
  let n := (digits 3 (2^k)).length
  have h : 2^k < 3^n := (digits_length_le_iff (by decide : 1 < 3) _).mp le_rfl
  have e : 2^(5*k) < 2^(8*n) := calc
    2^(5*k) = (2^k)^5 := by rw [← pow_mul, Nat.mul_comm]
    _ < (3^n)^5 := Nat.pow_lt_pow_left h (by decide)
    _ = (3^5)^n := by rw [← pow_mul, Nat.mul_comm, pow_mul]
    _ ≤ (2^8)^n := Nat.pow_le_pow_left (by decide) _
    _ = 2^(8*n) := (pow_mul _ _ _).symm
  exact lt_of_not_ge (fun bad => e.not_ge (Nat.pow_le_pow_right (by decide) bad))

/-- The upper tail of the ternary digit sum of powers of two. -/
def H1 : Prop := ∀ k : ℕ, 1000 < k → 40*(digits 3 (2^k)).sum ≤ 33*k

/-- The lower tail of the same sequence. -/
def H2 : Prop := ∀ k : ℕ, 1001 < k → 21*k ≤ 50*(digits 3 (2^k)).sum

theorem main : H1 → H2 → OMA.R_Erdos406_erdos_406_variants_one_two_R1.H2 := by
  intro upper lower k hk hz
  have h := (carry_test (2^k)).2.mp hz
  rw [show 2*2^k = 2^(k+1) by rw [pow_succ']] at h
  have hs := sum_succ (2^(k+1))
  have hl := length_lower k
  have hv := valuation_small hk
  have hc := carry_loss k
  have a := upper k hk
  have b := lower (k+1) (by omega)
  linarith only [h, hs, hl, hv, hc, a, b]

end OMA.R_Erdos406_erdos_406_variants_one_two_R1_H2_R2
