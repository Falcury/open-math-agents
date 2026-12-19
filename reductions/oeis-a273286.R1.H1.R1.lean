import OMAReductions.R_oeis_a273286_R1

-- Reduction oeis-a273286.R1.H1.R1 of step oeis-a273286.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a273286_R1_H1_R1

/-!
Use the subfamily n = m*r where r is a prime larger than the even factor m.
First drop primality of r. A crossing requires two primes p ≤ q with
p+q = m*r and π(p)π(q) = σ(m)(r+1). Count r only once, regardless of
the multiplicity of crossing witnesses.

The Möbius-log divisor sum detects prime powers in this set. H1 asks
for a sign on arbitrarily late blocks, H2 bounds the exceptional
values r that are higher powers of primes. These are open
estimates. Neither primality of r nor σ(m*r) appears in the crossing test.
-/

open ArithmeticFunction
open scoped Classical
open OMA.S_oeis_a273286

private lemma sigma_large_prime {m r : ℕ} (hm : 2 ≤ m) (h : m < r) (hr : r.Prime) :
    ∑ d ∈ (m*r).divisors, d = (∑ d ∈ m.divisors, d) * (r+1) := by
  have hc : Nat.Coprime m r := (Nat.coprime_of_lt_prime (by omega) h hr).symm
  have hs : ArithmeticFunction.sigma 1 r = r + 1 := by
    simpa [Finset.sum_range_succ, Nat.add_comm] using
      (sigma_one_apply_prime_pow (i := 1) hr)
  rw [← sigma_one_apply, ← sigma_one_apply, isMultiplicative_sigma.map_mul_of_coprime hc, hs]

private lemma detect_power (S : Finset ℕ)
    (h : (∑ r ∈ S, ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) < 0) :
    ∃ r ∈ S, IsPrimePow r := by
  by_contra! hnone
  have hz : (∑ r ∈ S, ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) = 0 := by
    apply Finset.sum_eq_zero
    intro r hr
    change (∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) * ArithmeticFunction.log d) = 0
    rw [sum_moebius_mul_log_eq, vonMangoldt_eq_zero_iff.mpr (hnone r hr), neg_zero]
  exact h.ne hz

/-- Negative divisor correlation in arbitrarily late dyadic blocks. -/
def H1 : Prop := ∀ N : ℕ, ∃ X : ℕ, N ≤ X ∧
    (∑ r ∈ (Finset.Ioc X (2*X)).filter (fun r =>
      ∃ m p q : ℕ, 2 ≤ m ∧ Even m ∧ m < r ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧
      p+q = m*r ∧ Nat.primeCounting p * Nat.primeCounting q = (∑ d ∈ m.divisors, d)*(r+1)),
      ∑ d ∈ r.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log (d : ℝ)) < 0

/-- Only finitely many proper prime powers among the crossings. -/
def H2 : Prop := Set.Finite {r : ℕ | (∃ t k : ℕ, t.Prime ∧ 2 ≤ k ∧ t^k = r) ∧
    ∃ m p q : ℕ, 2 ≤ m ∧ Even m ∧ m < r ∧ p.Prime ∧ q.Prime ∧ p ≤ q ∧
      p+q = m*r ∧ Nat.primeCounting p * Nat.primeCounting q = (∑ d ∈ m.divisors, d)*(r+1)}

theorem main : H1 → H2 → OMA.R_oeis_a273286_R1.H1 := by
  intro hneg hpow hfin
  unfold H2 at hpow
  obtain ⟨B,hB⟩ := hpow.bddAbove
  obtain ⟨C,hC⟩ := hfin.bddAbove
  obtain ⟨X,hX,hsum⟩ := hneg (max B C)
  obtain ⟨r,hr,hpp⟩ := detect_power _ hsum
  obtain ⟨hi,hcross⟩ := Finset.mem_filter.mp hr
  have hx := (Finset.mem_Ioc.mp hi).1
  have hprime : r.Prime := by
    obtain ⟨t,k,ht,hk,he⟩ := (isPrimePow_nat_iff r).mp hpp
    by_cases h : k = 1
    · rwa [← he,h,pow_one]
    have hle : r ≤ B := hB ⟨⟨t,k,ht,by omega,he⟩,hcross⟩
    omega
  obtain ⟨m,p,q,hm,_,hmr,hp,hq,hpq,he,hpi⟩ := hcross
  have hbound : m*r ≤ C :=
    hC ⟨p,q,hp,hq,hpq,he,hpi.trans (sigma_large_prime hm hmr hprime).symm⟩
  have hle : r ≤ m*r := Nat.le_mul_of_pos_left r (by omega)
  omega

end OMA.R_oeis_a273286_R1_H1_R1
