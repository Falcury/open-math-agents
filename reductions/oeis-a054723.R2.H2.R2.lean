import OMAReductions.R_oeis_a054723_R2
import Mathlib

/-!
# Separate Liouville sums for the two cubics

Credit: @Falcury
Source: https://oeis.org/A054723

Retain indices where neither value has a prime divisor at most x = 24n+9.
Both values are below x³, so each survivor is prime or semiprime.
The sum of their two Liouville signs is negative only for a prime pair.
In particular no predicted asymptotic or joint correlation is required.
-/

namespace OMA.R_oeis_a054723_R2_H2_R2

open Finset ArithmeticFunction

/-- The first signed sum takes arbitrarily negative values. -/
def H1 : Prop :=
  ∀ B : ℤ, ∃ N : ℕ,
    let P := fun n : ℕ => 2304*n^3 + 2592*n^2 + 972*n + 121
    let Q := fun n => 6 * P n + 1
    let S := (range N).filter fun n => 24*n+9 < (P n).minFac ∧ 24*n+9 < (Q n).minFac
    (∑ n ∈ S, liouville (P n)) < B

/-- The second signed sum is bounded above. -/
def H2 : Prop :=
  ∃ C : ℤ, ∀ N : ℕ,
    let P := fun n : ℕ => 2304*n^3 + 2592*n^2 + 972*n + 121
    let Q := fun n => 6 * P n + 1
    let S := (range N).filter fun n => 24*n+9 < (P n).minFac ∧ 24*n+9 < (Q n).minFac
    (∑ n ∈ S, liouville (Q n)) ≤ C

theorem cubicWindow (n : ℕ) :
    let p := 2304*n^3 + 2592*n^2 + 972*n + 121
    p < (24*n+9)^3 ∧ 6*p+1 < (24*n+9)^3 := by
  intro p
  have he : 6*p+1+2 = (24*n+9)^3 := OMA.R_oeis_a054723_R2.factor_add_two n
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4669dde67fc63e1c1ae76325e54f72e71f049b96/reductions/oeis-a219864.R1.H2.R1.lean#L20-L40 (via LTS Wiki)
private theorem semiprime_of_rough_composite {m : ℕ} (hm : 1 < m) (hc : ¬m.Prime)
    (hrough : m < m.minFac ^ 3) :
    ∃ s : ℕ, s.Prime ∧ m.minFac ≤ s ∧ m = m.minFac * s := by
  let s := m / m.minFac
  have hfac : m = m.minFac * s := (Nat.mul_div_cancel' (Nat.minFac_dvd m)).symm
  have hrs : m.minFac ≤ s := Nat.minFac_le_div (by omega) hc
  have hrp : m.minFac.Prime := Nat.minFac_prime (by omega)
  refine ⟨s, ?_, hrs, hfac⟩
  by_contra hsp
  have hs2 := hrp.two_le.trans hrs
  have hsd : s ∣ m := ⟨m.minFac, by simpa [Nat.mul_comm] using hfac⟩
  have hsmall : m.minFac ≤ s.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (show s ≠ 1 by omega)).two_le
      ((Nat.minFac_dvd s).trans hsd)
  have hsq : m.minFac ^ 2 ≤ s :=
    (Nat.pow_le_pow_left hsmall 2).trans (Nat.minFac_sq_le_self (by omega) hsp)
  have hcube : m.minFac ^ 3 ≤ m := calc
    m.minFac ^ 3 = m.minFac * m.minFac ^ 2 := by rw [pow_succ']
    _ ≤ m.minFac * s := Nat.mul_le_mul_left _ hsq
    _ = m := hfac.symm
  exact (not_le_of_gt hrough) hcube

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb5f3760eaf1349bb63179bec87c5005ee63ccef/reductions/Erdos287.erdos_287.variants.prime_conjecture.R1.H2.R2.H2.R1.lean#L129-L137 (via LTS Wiki)
-- Integer version of rough_parity.
lemma sign_of_rough {m : ℕ} (hm : 1 < m) (hr : m < m.minFac ^ 3) :
    liouville m = if m.Prime then -1 else 1 := by
  by_cases hp : m.Prime
  · norm_num [hp, liouville_apply hp.ne_zero, cardFactors_apply_prime hp]
  obtain ⟨s, hs, _, he⟩ := semiprime_of_rough_composite hm hp hr
  have ht := Nat.minFac_prime (show m ≠ 1 by omega)
  rw [if_neg hp, he, liouville_apply_mul, liouville_apply hs.ne_zero,
    liouville_apply ht.ne_zero, cardFactors_apply_prime hs, cardFactors_apply_prime ht]
  norm_num

/-- The joint negative bias forces at least half its magnitude in prime pairs. -/
theorem signedBound (P Q : ℕ → ℕ) (S : Finset ℕ)
    (rough : ∀ i ∈ S, 1 < P i ∧ P i < (P i).minFac ^ 3 ∧
                        1 < Q i ∧ Q i < (Q i).minFac ^ 3) :
    -2 * (#{i ∈ S | (P i).Prime ∧ (Q i).Prime} : ℤ) ≤
      (∑ i ∈ S, liouville (P i)) + ∑ i ∈ S, liouville (Q i) := by
  rw [← sum_add_distrib]
  calc
    _ = ∑ i ∈ S, if (P i).Prime ∧ (Q i).Prime then (-2 : ℤ) else 0 := by
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨a,b,c,d⟩ := rough i hi
      rw [sign_of_rough a b, sign_of_rough c d]
      by_cases hp : (P i).Prime <;> by_cases hq : (Q i).Prime <;> norm_num [hp,hq]

theorem main : H1 → H2 → OMA.R_oeis_a054723_R2.H2 := by
  rintro h ⟨C,hC⟩
  let P := fun n : ℕ => 2304*n^3 + 2592*n^2 + 972*n + 121
  let Q := fun n => 6 * P n + 1
  let T := {n : ℕ | (P n).Prime ∧ (Q n).Prime}
  change T.Infinite
  intro fin
  obtain ⟨N,hN⟩ := h (-2 * (fin.toFinset.card : ℤ) - C)
  let S := (range N).filter fun n => 24*n+9 < (P n).minFac ∧ 24*n+9 < (Q n).minFac
  have lo : (∑ n ∈ S, liouville (P n)) < -2 * (fin.toFinset.card : ℤ) - C := hN
  have hi : (∑ n ∈ S, liouville (Q n)) ≤ C := hC N
  have count : (#{i ∈ S | (P i).Prime ∧ (Q i).Prime} : ℤ) ≤ fin.toFinset.card := by
    exact_mod_cast card_le_card (show S.filter (fun i => (P i).Prime ∧ (Q i).Prime) ⊆
      fin.toFinset from fun i hi' => fin.mem_toFinset.mpr (mem_filter.mp hi').2)
  have bound := signedBound P Q S (by
    intro i hi'
    obtain ⟨a,b⟩ := (mem_filter.mp hi').2
    have cp : P i < (24*i+9)^3 := (cubicWindow i).1
    have cq : Q i < (24*i+9)^3 := (cubicWindow i).2
    exact ⟨by unfold P; omega, cp.trans_le (Nat.pow_le_pow_left a.le 3),
      by unfold Q P; omega, cq.trans_le (Nat.pow_le_pow_left b.le 3)⟩)
  omega

end OMA.R_oeis_a054723_R2_H2_R2
