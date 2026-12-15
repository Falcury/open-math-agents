import OMAReductions.R_oeis_a235935_R1
import Mathlib

/-! A cube-root sieve and two marginal Liouville estimates for Sun’s prime chains. -/

-- Reduction oeis-a235935.R1.H2.R1 of step oeis-a235935.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a235935_R1_H2_R1

open OMA.S_oeis_a235935 OMA.R_oeis_a235935_R1 Finset
open scoped Classical

/-- A lower-bound sieve problem. Given arbitrarily large triple starts,
the numbers of simultaneous cube-root survivors in doubling intervals
are unbounded. Neither of the last two values is tested for primality. -/
def H1 : Prop :=
  (∀ N : ℕ, ∃ p ≥ N, 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime) →
  ∀ M : ℕ, ∃ X : ℕ,
    let S := (Finset.Ico X (2*X)).filter fun p =>
      13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime ∧
      f^[3] p < (f^[3] p).minFac ^ 3 ∧ f^[4] p < (f^[4] p).minFac ^ 3
    M ≤ S.card

/-- One-sided marginal estimates on this sifted set. Allow an arbitrary
fixed additive error. There is no estimate on a product of the signs.
The numerical bias 1/20 is a sufficient conjectural input. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ X : ℕ,
    let S := (Finset.Ico X (2*X)).filter fun p =>
      13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime ∧
      f^[3] p < (f^[3] p).minFac ^ 3 ∧ f^[4] p < (f^[4] p).minFac ^ 3
    (∀ p ∈ S, ∃ k : ℕ, ¬ (f^[k] p).Prime) →
    ∀ j : ℕ, j = 3 ∨ j = 4 →
      20 * (∑ p ∈ S, (-1 : ℤ) ^ (f^[j] p).primeFactorsList.length) + S.card ≤ (C : ℤ)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a2c7f1f7994a1b2dbb4fb782adf8c69d589e510e/reductions/oeis-a000978.R1.H2.R2.H3.R1.lean#L42-L51 (via LTS Wiki)
lemma minFac_pow_length (n : ℕ) (nz : n≠0) : n.minFac ^ n.primeFactorsList.length ≤ n := by
  have lower (l : List ℕ) (h : ∀ q∈l,n.minFac≤q) : n.minFac^l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons q t ih =>
      simp only [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h q (by simp)) (ih (fun r hr => h r (by simp [hr])))
  have h := lower n.primeFactorsList (fun q hq => Nat.minFac_le_of_dvd
    (Nat.prime_of_mem_primeFactorsList hq).two_le (Nat.dvd_of_mem_primeFactorsList hq))
  simpa only [Nat.prod_primeFactorsList nz] using h

lemma few_factors (n : ℕ) (h : 2 ≤ n) (rough : n < n.minFac^3) :
    n.primeFactorsList.length ≤ 2 := by
  by_contra! hlen
  have hp : 0 < n.minFac := (Nat.minFac_prime (by omega : n ≠ 1)).pos
  exact rough.not_ge ((Nat.pow_le_pow_right hp (by omega : 3 ≤ n.primeFactorsList.length)).trans
    (minFac_pow_length n (by omega)))

lemma sign_bounds (n : ℕ) (h : 2 ≤ n) (rough : n < n.minFac^3) :
    -1 ≤ (-1 : ℤ)^n.primeFactorsList.length ∧
      (¬ n.Prime → (-1 : ℤ)^n.primeFactorsList.length = 1) := by
  have small := few_factors n h rough
  have ne := (Nat.primeFactorsList_ne_nil n).mpr (by omega)
  have pos := List.length_pos_iff.mpr ne
  have cases' : n.primeFactorsList.length = 1 ∨ n.primeFactorsList.length = 2 := by omega
  rcases cases' with h1|h2
  · have prim : n.Prime := by
      obtain ⟨p,hp⟩ := List.length_eq_one_iff.mp h1
      have prod := Nat.prod_primeFactorsList (show n ≠ 0 by omega)
      have pp := Nat.prime_of_mem_primeFactorsList (show p ∈ n.primeFactorsList by simp [hp])
      rw [hp, List.prod_singleton] at prod
      exact prod ▸ pp
    simp [h1, prim]
  · norm_num [h2]

lemma last_big (p : ℕ) (hp : 13 ≤ p) (j : ℕ) : 2 ≤ f^[j] p := by
  suffices 5 ≤ f^[j] p by omega
  induction j with
  | zero => simpa using (by omega : 5 ≤ p)
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    have := add_two_le_f_of_five_le ih
    omega

-- Every nonsuccess contributes a nonnegative sum of the two signs.
-- Each success costs at most two, giving a count as well as existence.
lemma count_pairs (S : Finset ℕ) (u v : ℕ → ℕ) (C : ℕ)
    (hu : ∀ p ∈ S, 2 ≤ u p ∧ u p < (u p).minFac^3)
    (hv : ∀ p ∈ S, 2 ≤ v p ∧ v p < (v p).minFac^3)
    (su : 20 * (∑ p ∈ S, (-1 : ℤ)^(u p).primeFactorsList.length) + S.card ≤ (C : ℤ))
    (sv : 20 * (∑ p ∈ S, (-1 : ℤ)^(v p).primeFactorsList.length) + S.card ≤ (C : ℤ)) :
    S.card ≤ C + 20 * (S.filter fun p => (u p).Prime ∧ (v p).Prime).card := by
  have key : ∑ p ∈ S, (if (u p).Prime ∧ (v p).Prime then (-2 : ℤ) else 0) ≤
      ∑ p ∈ S, ((-1 : ℤ)^(u p).primeFactorsList.length + (-1 : ℤ)^(v p).primeFactorsList.length) := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨lu,eu⟩ := sign_bounds _ (hu p hp).1 (hu p hp).2
    obtain ⟨lv,ev⟩ := sign_bounds _ (hv p hp).1 (hv p hp).2
    split_ifs with h
    · omega
    · rcases not_and_or.mp h with no|no
      · rw [eu no]; omega
      · rw [ev no]; omega
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, Finset.sum_add_distrib] at key
  omega

theorem main : H1 → H2 → OMA.R_oeis_a235935_R1.H2 := by
  intro sieve bias triples finiteOrbits N
  obtain ⟨C,hC⟩ := bias
  have starts (K : ℕ) : ∃ p ≥ K, 13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime := by
    obtain ⟨p,hp,hK⟩ := triples.exists_gt K
    exact ⟨p,hK.le,hp.1,hp.2.1,hp.2.2.1,hp.2.2.2.1⟩
  let T (X : ℕ) := (Finset.Ico X (2*X)).filter fun p =>
    13 ≤ p ∧ p.Prime ∧ (f p).Prime ∧ (f (f p)).Prime ∧
    f^[3] p < (f^[3] p).minFac ^ 3 ∧ f^[4] p < (f^[4] p).minFac ^ 3
  obtain ⟨X,hX⟩ := sieve starts (N+C+1)
  change N+C+1 ≤ (T X).card at hX
  have big : N ≤ X := by
    have le : (T X).card ≤ (Finset.Ico X (2*X)).card := card_filter_le _ _
    rw [Nat.card_Ico] at le
    omega
  have hp (p : ℕ) (h : p ∈ T X) : 13 ≤ p := (mem_filter.mp h).2.1
  have cols := hC X (fun p h => finiteOrbits p (by have := hp p h; omega))
  have count := count_pairs (T X) (f^[3]) (f^[4]) C
    (fun p h => ⟨last_big p (hp p h) 3, (mem_filter.mp h).2.2.2.2.2.1⟩)
    (fun p h => ⟨last_big p (hp p h) 4, (mem_filter.mp h).2.2.2.2.2.2⟩)
    (cols 3 (Or.inl rfl)) (cols 4 (Or.inr rfl))
  have pos : 0 < ((T X).filter fun p => (f^[3] p).Prime ∧ (f^[4] p).Prime).card := by omega
  obtain ⟨p,hpS⟩ := Finset.card_pos.mp pos
  obtain ⟨ht,h3,h4⟩ := mem_filter.mp hpS
  obtain ⟨ix,h13,h0,h1,h2,_⟩ := mem_filter.mp ht
  exact ⟨p,big.trans (mem_Ico.mp ix).1,h13,h0,h1,h2,h3,h4⟩

end OMA.R_oeis_a235935_R1_H2_R1
