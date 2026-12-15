import OMAReductions.R_oeis_a242193_R1

-- Reduction oeis-a242193.R1.H2.R1 of step oeis-a242193.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a242193_R1_H2_R1

open Finset Real

/-- An overlap bound using ordinary gcd, without saturating any prime. -/
def H1 : Prop := ∀ n : ℕ, 4 < n →
  Nat.gcd (bernoulli (2*n)).num.natAbs
    (∏ k ∈ Ico 1 n, (bernoulli (2*k)).num.natAbs) ≤ 2^(n-11)

/-- An independent bound for square divisors of one Bernoulli numerator. -/
def H2 : Prop := ∀ n : ℕ, 4 < n → ∀ d : ℕ,
  d^2 ∣ (bernoulli (2*n)).num.natAbs → d^2 ≤ 2^(n-11)

lemma factorial_bound (n : ℕ) (hn : 10 ≤ n) :
    7^(2*n) * 16^(n-11) < (2*n).factorial := by
  by_cases h : n < 14
  · interval_cases n <;> decide +kernel
  have hn' : 14 ≤ n := by omega
  clear h hn
  induction n, hn' using Nat.le_induction with
  | base => decide +kernel
  | succ n hn ih =>
    rw [show 2*(n+1)=2*n+2 by omega, show n+1-11=n-11+1 by omega, pow_add, pow_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    calc
      _ = (7^2*16) * (7^(2*n)*16^(n-11)) := by ring
      _ < (7^2*16) * (2*n).factorial := Nat.mul_lt_mul_of_pos_left ih (by decide)
      _ ≤ _ := by
        rw [← Nat.mul_assoc (2*n+2)]
        exact Nat.mul_le_mul_right _ (by nlinarith)


lemma small_numerator (n : ℕ) (hn : 4 < n) (lt : n < 10) :
    1 < (bernoulli (2*n)).num.natAbs := by
  have b5 : bernoulli' 5 = 0 := bernoulli'_eq_zero_of_odd ⟨2, rfl⟩ (by decide)
  have b6 : bernoulli' 6 = 1 / 42 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5]
    decide +kernel
  have b7 : bernoulli' 7 = 0 := bernoulli'_eq_zero_of_odd ⟨3, rfl⟩ (by decide)
  have b8 : bernoulli' 8 = -1 / 30 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5, b6, b7]
    decide +kernel
  have b9 : bernoulli' 9 = 0 := bernoulli'_eq_zero_of_odd ⟨4, rfl⟩ (by decide)
  have b10 : bernoulli' 10 = 5 / 66 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9]
    decide +kernel
  have b11 : bernoulli' 11 = 0 := bernoulli'_eq_zero_of_odd ⟨5, rfl⟩ (by decide)
  have b12 : bernoulli' 12 = -691 / 2730 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11]
    decide +kernel
  have b13 : bernoulli' 13 = 0 := bernoulli'_eq_zero_of_odd ⟨6, rfl⟩ (by decide)
  have b14 : bernoulli' 14 = 7 / 6 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13]
    decide +kernel
  have b15 : bernoulli' 15 = 0 := bernoulli'_eq_zero_of_odd ⟨7, rfl⟩ (by decide)
  have b16 : bernoulli' 16 = -3617 / 510 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15]
    decide +kernel
  have b17 : bernoulli' 17 = 0 := bernoulli'_eq_zero_of_odd ⟨8, rfl⟩ (by decide)
  have b18 : bernoulli' 18 = 43867 / 798 := by
    rw [bernoulli'_def]
    simp only [sum_range_succ, sum_range_zero, bernoulli'_zero, bernoulli'_one, bernoulli'_two,
      bernoulli'_three, bernoulli'_four, b5, b6, b7, b8, b9, b10, b11, b12, b13, b14, b15, b16, b17]
    decide +kernel
  rw [bernoulli_eq_bernoulli'_of_ne_one (by omega)]
  interval_cases n <;> norm_num [b10,b12,b14,b16,b18]

/-- Euler's formula in the parent reduction, with a quantitative threshold. -/
lemma numerator_growth (n : ℕ) (hn : 4 < n) :
    16^(n-11) < (bernoulli (2*n)).num.natAbs := by
  by_cases h : n < 10
  · rw [Nat.sub_eq_zero_of_le (by omega : n ≤ 11), pow_zero]
    exact small_numerator n hn h
  have hp : (2*π)^(2*n) ≤ (7:ℝ)^(2*n) := by
    gcongr
    linarith [Real.pi_lt_d2]
  have fac : (7:ℝ)^(2*n) * 16^(n-11) < ((2*n).factorial:ℝ) := by
    exact_mod_cast factorial_bound n (by omega)
  have hz := BernoulliFresh.zeta_bound (n := n) (by omega)
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), one_mul] at hz
  have hl : (16:ℝ)^(n-11) < |(bernoulli (2*n):ℝ)| := by
    by_contra! le
    exact (not_lt_of_ge (hz.trans (mul_le_mul hp le (abs_nonneg _) (by positivity)))) fac
  exact_mod_cast hl.trans_le (BernoulliFresh.real_abs_le_numerator _)

/-- Simultaneously control every subset of the old primes. For a prime
power p^e, take one p from the gcd and 2 floor(e/2) copies from a square. -/
lemma old_part (a old : ℕ) (ha : 0 < a) (S : Finset ℕ)
    (sub : S ⊆ a.primeFactors) (oldp : ∀ p ∈ S, p ∣ old) :
    ∃ d : ℕ, d^2 ∣ a ∧ (∏ p ∈ S, p ^ a.factorization p) ≤ a.gcd old * d^2 := by
  let f (p : ℕ) := p ^ (a.factorization p / 2)
  have prime (p) (hp : p ∈ S) : p.Prime := (Nat.mem_primeFactors.mp (sub hp)).1
  have rad : (∏ p ∈ S, p) ≤ a.gcd old := by
    refine Nat.le_of_dvd (Nat.gcd_pos_of_pos_left old ha) ?_
    apply Finset.prod_primes_dvd _ (fun p h => (prime p h).prime)
    exact fun p h => Nat.dvd_gcd (Nat.mem_primeFactors.mp (sub h)).2.1 (oldp p h)
  refine ⟨∏ p ∈ S, f p, ?_, ?_⟩
  · rw [← Finset.prod_pow]
    have div : (∏ p ∈ S, f p ^ 2) ∣ ∏ p ∈ S, p ^ a.factorization p := by
      apply Finset.prod_dvd_prod_of_dvd
      intro p _
      unfold f
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    exact div.trans ((Finset.prod_dvd_prod_of_subset _ _ _ sub).trans
      (dvd_of_eq (Nat.prod_primeFactors_pow_factorization ha.ne').symm))
  · calc
      _ ≤ ∏ p ∈ S, p * f p ^ 2 := by
        apply Finset.prod_le_prod'
        intro p hp
        unfold f
        rw [← pow_mul,← pow_succ']
        exact Nat.pow_le_pow_right (prime p hp).pos (by omega)
      _ = (∏ p ∈ S, p) * (∏ p ∈ S, f p)^2 := by rw [Finset.prod_mul_distrib, Finset.prod_pow]
      _ ≤ _ := Nat.mul_le_mul_right _ rad

/-- This also gives the companion small-prime estimate, since there is
no restriction on the size of the primes in S. -/
lemma all_repeats (bound : H1) (square : H2) (n : ℕ) (hn : 4 < n)
    (S : Finset ℕ) (sub : S ⊆ (bernoulli (2*n)).num.natAbs.primeFactors)
    (oldp : ∀ p ∈ S, p ∣ ∏ k ∈ Ico 1 n, (bernoulli (2*k)).num.natAbs) :
    (∏ p ∈ S, p ^ (bernoulli (2*n)).num.natAbs.factorization p)^2 <
      (bernoulli (2*n)).num.natAbs := by
  obtain ⟨d,dvd,le⟩ := old_part _ _ (BernoulliFresh.A_pos (by omega : 0 < n)) S sub oldp
  have cap := le.trans (Nat.mul_le_mul (bound n hn) (square n hn d dvd))
  refine lt_of_le_of_lt (Nat.pow_le_pow_left cap 2) ?_
  rw [← mul_pow,← pow_mul, Nat.mul_comm (n-11) 2, pow_mul]
  exact numerator_growth n hn

lemma companion : H1 → H2 → OMA.R_oeis_a242193_R1.H1 := by
  intro bound square n hn a old repeated
  exact all_repeats bound square n hn _
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)

theorem main : H1 → H2 → OMA.R_oeis_a242193_R1.H2 := by
  intro bound square n hn a old repeated
  exact all_repeats bound square n hn _
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).1)
    (fun _ hp => (mem_filter.mp (mem_filter.mp hp).1).2)

end OMA.R_oeis_a242193_R1_H2_R1
