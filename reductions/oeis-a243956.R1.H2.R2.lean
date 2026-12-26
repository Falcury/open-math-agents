import OMAReductions.R_oeis_a243956_R1

/-!
A third-degree sieve for sums of twin centres.

Retain shifts where each form m has least factor greater than m^(4/9).
For a retained shift let t be the sum of Ω(m)−1 over the four forms,
counting repeated factors. The polynomial E(t) = (t−1)(t−2) vanishes
for exactly one or two excess factors. On t ≥ 1 we have
24 E(t) ≤ (20t−36) E(t). Thus a second-moment lower estimate and a
third-moment upper estimate force a shift with no excess factors.
The inequalities are conjectural. No independence is assumed.
-/

-- Credit: @Falcury

namespace OMA.R_oeis_a243956_R1_H2_R2

open Finset

lemma prime_of_zero {m : ℕ} (hm : 1 < m)
    (hz : m.primeFactorsList.length - 1 = 0) : m.Prime := by
  have prod := Nat.prod_primeFactorsList (show m ≠ 0 by omega)
  cases eq : m.primeFactorsList with
  | nil =>
    rw [eq, List.prod_nil] at prod
    omega
  | cons p l =>
    have hp : p.Prime := Nat.prime_of_mem_primeFactorsList (n := m) (by simp [eq])
    simp [eq] at hz
    simp [eq, hz] at prod
    exact prod ▸ hp

lemma cubic_bound {t : ℕ} (ht : 0 < t) :
    24 * (((t : ℤ)-1)*(t-2)) ≤ (20*(t : ℤ)-36)*((t-1)*(t-2)) := by
  by_cases sm : t ≤ 2
  · interval_cases t <;> norm_num
  apply mul_le_mul_of_nonneg_right (by omega)
  exact mul_nonneg (by omega) (by omega)

lemma extract_shift (s : Finset ℕ) (T : ℕ → ℕ)
    (lo : (s.card : ℤ) < 8 * ∑ i ∈ s, ((T i : ℤ)-1)*(T i-2))
    (hi : (∑ i ∈ s, (20*(T i : ℤ)-36)*((T i-1)*(T i-2))) ≤ 3 * s.card) :
    ∃ i ∈ s, T i = 0 := by
  by_contra! h
  have hsum : 24 * (∑ i ∈ s, ((T i : ℤ)-1)*(T i-2)) ≤
      ∑ i ∈ s, (20*(T i : ℤ)-36)*((T i-1)*(T i-2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i hi' => cubic_bound (Nat.pos_of_ne_zero (h i hi')))
  linarith

/-- Lower bound for the quadratic moment of the sifted shifts. -/
def H1 : Prop :=
  ∀ n : ℕ, 1701 < n →
    let rough := fun m : ℕ => m^4 < m.minFac^9
    let pair := fun i : ℕ => rough (6*i-1) ∧ rough (6*i+1)
    let s := (Ico 1 n).filter (fun i => pair i ∧ pair (n-i))
    let excess := fun m : ℕ => m.primeFactorsList.length - 1
    let A := fun i : ℕ => excess (6*i-1) + excess (6*i+1)
    let T := fun i : ℕ => A i + A (n-i)
    (s.card : ℤ) < 8 * ∑ i ∈ s, ((T i : ℤ)-1)*(T i-2)

/-- Upper bound for a signed cubic moment on the same sifted set. -/
def H2 : Prop :=
  ∀ n : ℕ, 1701 < n →
    let rough := fun m : ℕ => m^4 < m.minFac^9
    let pair := fun i : ℕ => rough (6*i-1) ∧ rough (6*i+1)
    let s := (Ico 1 n).filter (fun i => pair i ∧ pair (n-i))
    let excess := fun m : ℕ => m.primeFactorsList.length - 1
    let A := fun i : ℕ => excess (6*i-1) + excess (6*i+1)
    let T := fun i : ℕ => A i + A (n-i)
    (∑ i ∈ s, (20*(T i : ℤ)-36)*((T i-1)*(T i-2))) ≤ 3 * s.card

theorem main : H1 → H2 → OMA.R_oeis_a243956_R1.H2 := by
  intro low high n _ hn
  obtain ⟨i, hi, hz⟩ := extract_shift _ _ (low n hn) (high n hn)
  obtain ⟨hpos, hlt⟩ := mem_Ico.mp (mem_filter.mp hi).1
  dsimp only at hz
  refine ⟨i, n-i, hpos, by omega, by omega, ?_, ?_, ?_, ?_⟩
  all_goals exact prime_of_zero (by omega) (by omega)

end OMA.R_oeis_a243956_R1_H2_R2
