import OMAReductions.R_OeisA238568_conjecture_5_R1
import Mathlib

/-
# Two proper-divisor estimates for Sun's translated prime counts

We work with distinct sample values, so no injectivity of primeCounting is assumed.
The sum of the two deficits is exactly the von Mangoldt weight of the samples.
For any subset of [M,2M) without primes, where M = π(n²), we prove this weight
is less than 49n/100. Each prime base occurs at most once in this interval.
For squares the base divides a central binomial coefficient, and for higher
powers it divides a small primorial. Thus even a total weight n/2 suffices,
and in fact gives more than n/(200 log n) distinct prime values.

The open hypotheses concern only divisor sums. Their constants are motivated by
numerical tests, which do not enter the proof.
-/

-- Reduction OeisA238568.conjecture_5.R1.H2.R1 of step OeisA238568.conjecture_5.R1.H2
-- Credit: @Falcury

namespace OMA.R_OeisA238568_conjecture_5_R1_H2_R1

open Finset
open scoped ArithmeticFunction.vonMangoldt

namespace PrimeSamples


lemma ceiling (n : ℕ) (hn : 5000 < n) :
    40 ≤ Nat.primeCounting (n^2) ∧ 40 * Nat.primeCounting (n^2) ≤ 7 * n^2 := by
  have h : (8.2 : ℝ) ≤ Real.log (n : ℝ) := by
    have le : (2 : ℝ)^12 ≤ (n : ℝ) := by norm_num; exact_mod_cast (show 4096 ≤ n by omega)
    have t := Real.log_le_log (by norm_num) le
    rw [Real.log_pow] at t
    norm_num at t
    linarith [Real.log_two_gt_d9]
  have z : (5000 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have h4 : Real.log 4 < 1.4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  constructor
  · have l : 40 ≤ Nat.primeCounting 200 := by decide +kernel
    exact l.trans (Nat.monotone_primeCounting (by nlinarith only [hn] : 200 ≤ n^2))
  have p := Chebyshev.pi_le_log4_mul_div (x:=((n^2:ℕ) : ℝ)) (by push_cast; nlinarith)
  rw [Nat.floor_natCast,Nat.cast_pow,Real.sqrt_sq (by positivity)] at p
  have q : Real.log 4 * (n:ℝ)^2 / Real.log n ≤ (174/1000:ℝ) * n^2 := by
    apply (div_le_iff₀ (by linarith : 0 < Real.log n)).mpr
    nlinarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (n:ℝ)),
      mul_le_mul_of_nonneg_right h4.le (sq_nonneg (n:ℝ)),sq_nonneg (n:ℝ)]
  have l : 40 * (Nat.primeCounting (n^2):ℝ) ≤ 7 * (n:ℝ)^2 := by nlinarith
  exact_mod_cast l

lemma halves (n M : ℕ) (hn : 5000 < n) (lo : 40 ≤ M) (hi : 40*M ≤ 7*n^2) :
    let m := (2*M).sqrt / 2 + 1
    m^2 < M ∧ 2*M < (m+m+1)^2 ∧ 10*m ≤ 3*n := by
  intro m
  have l := Nat.sqrt_le' (2*M)
  have u := Nat.lt_succ_sqrt (2*M)
  have low : 2*m ≤ (2*M).sqrt+2 := by dsimp [m]; omega
  have high : (2*M).sqrt+1 ≤ m+m := by dsimp [m]; omega
  have b : 4*m^2 ≤ 2*M+8*m := by
    nlinarith [Nat.mul_le_mul_left ((2*M).sqrt + 2*m) low]
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    have t : 5 ≤ m := by nlinarith
    nlinarith
  · nlinarith
  by_contra! z
  have b' : m ≤ n := by nlinarith
  nlinarith [Nat.mul_le_mul (show 3*n ≤ 10*m by omega) (show 3*n ≤ 10*m by omega)]


lemma rigid {p k l M : ℕ} (hp : 2 ≤ p) (lo : M ≤ p^k) (hi : p^l < 2*M) : l ≤ k := by
  by_contra! h
  have t := Nat.pow_le_pow_right (by omega : 0 < p) (show k+1 ≤ l by omega)
  rw [pow_succ] at t
  nlinarith [Nat.mul_le_mul lo hp]

lemma cover (n M m p k : ℕ) (hn : 5000 < n) (hb : 40*M ≤ 7*n^2)
    (l : m^2 < M) (u : 2*M < (m+m+1)^2) (hp : Nat.Prime p) (hk : 2 ≤ k)
    (lo : M ≤ p^k) (hi : p^k < 2*M) :
    p ∣ primorial (n/20) * Nat.choose (m+m) m := by
  by_cases eq : k = 2
  · subst k
    have mp : m < p := by nlinarith
    have pm : p ≤ m+m := by
      by_contra! z
      have := Nat.pow_le_pow_left (show m+m+1 ≤ p by omega) 2
      omega
    exact dvd_mul_of_dvd_right (hp.dvd_choose_add mp mp pm) _
  have small : p ≤ n/20 := by
    by_contra! z
    have t := Nat.pow_le_pow_left (show n ≤ 20*p by omega) 3
    have w := Nat.pow_le_pow_right hp.pos (show 3 ≤ k by omega)
    nlinarith only [t,w,hi,hb,Nat.mul_le_mul_right (n^2) hn.le,show 0 < n^2 by positivity]
  exact dvd_mul_of_dvd_left (hp.dvd_primorial_iff.mpr small) _

lemma cost (n m : ℕ) (hn : 0 < n) (hm : 10*m ≤ 3*n) :
    Real.log ((primorial (n/20) * Nat.choose (m+m) m : ℕ) : ℝ) < 49*(n:ℝ)/100 := by
  have up : primorial (n/20) * Nat.choose (m+m) m ≤ 2^(2*(n/20)+(m+m)) := by
    rw [pow_add,pow_mul]
    exact Nat.mul_le_mul (primorial_le_four_pow _) (Nat.choose_le_two_pow _ _)
  have pos := Nat.mul_pos (primorial_pos (n/20)) (Nat.choose_pos (show m ≤ m+m by omega))
  have g := Real.log_le_log (by exact_mod_cast pos) (Nat.cast_le (α:=ℝ) |>.mpr up)
  rw [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at g
  have b : 10 * (↑(2*(n/20)+(m+m)) : ℝ) ≤ 7*n := by exact_mod_cast (show 10*(2*(n/20)+(m+m)) ≤ 7*n by omega)
  have h : (0:ℝ) < n := by exact_mod_cast hn
  nlinarith only [g,b,h,mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
    (show (0:ℝ) ≤ ↑(2*(n/20)+(m+m)) by positivity)]


/-- The nonprime weight in any subset of this interval is strictly less than 49n/100. -/
lemma higher (n M : ℕ) (hn : 5000 < n) (lo : 40 ≤ M) (hi : 40*M ≤ 7*n^2)
    (S : Finset ℕ) (box : ∀ v ∈ S, M ≤ v ∧ v < 2*M) (none : ∀ v ∈ S, ¬ Nat.Prime v) :
    ∑ v ∈ S, Λ v < 49*(n:ℝ)/100 := by
  let m := (2*M).sqrt / 2 + 1
  obtain ⟨l,u,b⟩ := halves n M hn lo hi
  let T := S.filter IsPrimePow
  let P := T.image Nat.minFac
  have data : ∀ v ∈ T, v.minFac.Prime ∧ ∃ k : ℕ, 2 ≤ k ∧ v = v.minFac^k := by
    intro v hv
    obtain ⟨h,hp⟩ := mem_filter.mp hv
    obtain ⟨k,_,pos,e⟩ := (isPrimePow_nat_iff_bounded_log_minFac v).mp hp
    have pr := Nat.minFac_prime (show v ≠ 1 by have := box v h; omega)
    refine ⟨pr,k,?_,e⟩
    by_contra! hsmall
    rw [show k = 1 by omega,pow_one] at e
    exact none v h (e.symm ▸ pr)
  have inject : Set.InjOn Nat.minFac ↑T := by
    intro x hx y hy e
    obtain ⟨px,i,_,ex⟩ := data x hx
    obtain ⟨py,j,_,ey⟩ := data y hy
    have xx := box x (mem_filter.mp hx).1
    have yy := box y (mem_filter.mp hy).1
    rw [← e] at ey
    have a := rigid (M:=M) (k:=i) (l:=j) px.two_le (by omega) (by omega)
    have b' := rigid (M:=M) (k:=j) (l:=i) px.two_le (by omega) (by omega)
    exact ex.trans ((congrArg (x.minFac ^ ·) (le_antisymm b' a)).trans ey.symm)
  have pp : ∀ p ∈ P, Nat.Prime p := by
    intro p hp
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
    exact (data x hx).1
  have div : (∏ p ∈ P, p) ∣ primorial (n/20) * Nat.choose (m+m) m := by
    apply prod_primes_dvd _ (fun p h => (pp p h).prime)
    intro p hp
    obtain ⟨v,hv,rfl⟩ := mem_image.mp hp
    obtain ⟨pr,k,hk,e⟩ := data v hv
    have := box v (mem_filter.mp hv).1
    exact cover n M m v.minFac k hn hi l u pr hk (by omega) (by omega)
  have pos := Nat.mul_pos (primorial_pos (n/20)) (Nat.choose_pos (show m ≤ m+m by omega))
  have pos' : 0 < ∏ p ∈ P, p := prod_pos fun p hp => (pp p hp).pos
  calc
    ∑ v ∈ S, Λ v = ∑ v ∈ T, Real.log (v.minFac : ℝ) := by
      simp only [ArithmeticFunction.vonMangoldt_apply,T,Finset.sum_filter]
    _ = ∑ p ∈ P, Real.log (p : ℝ) := by unfold P; rw [Finset.sum_image inject]
    _ = Real.log ((∏ p ∈ P, p : ℕ) : ℝ) := by
      rw [Nat.cast_prod,Real.log_prod]
      exact fun p hp => by exact_mod_cast (pp p hp).ne_zero
    _ ≤ _ := Real.log_le_log (by exact_mod_cast pos') (Nat.cast_le.mpr (Nat.le_of_dvd pos div))
    _ < _ := cost n m (by omega) b


lemma decompose (v d : ℕ) (hv : v ≠ 0) :
    (Real.log d - ∑ r ∈ v.properDivisors with r ≤ d, Λ r) +
    (Real.log v - Real.log d - ∑ r ∈ v.properDivisors with d < r, Λ r) = Λ v := by
  have h := ArithmeticFunction.vonMangoldt_sum (n:=v)
  rw [← Nat.cons_self_properDivisors hv, Finset.sum_cons] at h
  have e := Finset.sum_filter_add_sum_filter_not v.properDivisors (fun r => r ≤ d)
    (fun r => Λ r)
  simp only [not_le] at e
  linarith

lemma lower (S : Finset ℕ) (d n : ℕ) (pos : ∀ v ∈ S, v ≠ 0)
    (hs : 3*(n:ℝ)/10 ≤ ∑ v ∈ S,
      (Real.log d - ∑ r ∈ v.properDivisors with r ≤ d, Λ r))
    (hl : (n:ℝ)/5 ≤ ∑ v ∈ S,
      (Real.log v - Real.log d - ∑ r ∈ v.properDivisors with d < r, Λ r)) :
    (n:ℝ)/2 ≤ ∑ v ∈ S, Λ v := by
  have e := add_le_add hs hl
  rw [← Finset.sum_add_distrib] at e
  calc
    (n:ℝ)/2 = 3*(n:ℝ)/10 + n/5 := by ring
    _ ≤ _ := e
    _ = _ := Finset.sum_congr rfl fun v h => decompose v d (pos v h)


/-- A quantitative criterion, with no hypothesis about gaps between samples. -/
theorem many (n M : ℕ) (hn : 5000 < n) (lo : 40 ≤ M) (hi : 40*M ≤ 7*n^2)
    (S : Finset ℕ) (box : ∀ v ∈ S, M ≤ v ∧ v < 2*M)
    (weight : (n:ℝ)/2 ≤ ∑ v ∈ S, Λ v) :
    (n:ℝ) < 200 * Real.log n * (S.filter Nat.Prime).card := by
  have loss := higher n M hn lo hi (S.filter fun v => ¬ Nat.Prime v)
    (fun v h => box v (mem_filter.mp h).1) (fun _ h => (mem_filter.mp h).2)
  have e := Finset.sum_filter_add_sum_filter_not S Nat.Prime (fun v => Λ v)
  have b : ∑ v ∈ S.filter Nat.Prime, Λ v ≤
      ((S.filter Nat.Prime).card:ℝ) * (2 * Real.log n) := by
    calc
      _ ≤ ∑ _v ∈ S.filter Nat.Prime, 2 * Real.log n := by
        apply Finset.sum_le_sum
        intro v hv
        obtain ⟨mem,pr⟩ := mem_filter.mp hv
        have vv : v ≤ n^2 := by have := box v mem; omega
        have h := Real.log_le_log (by exact_mod_cast pr.pos) (Nat.cast_le (α:=ℝ) |>.mpr vv)
        rw [Nat.cast_pow,Real.log_pow] at h
        rw [ArithmeticFunction.vonMangoldt_apply_prime pr]
        simpa using h
      _ = _ := by rw [Finset.sum_const,nsmul_eq_mul]
  linarith only [e,loss,b,weight]

lemma sample_box (n v : ℕ) (hn : 5000 < n)
    (hv : v ∈ (Ioo 0 n).image (fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1)) :
    Nat.primeCounting (n^2) ≤ v ∧ v < 2 * Nat.primeCounting (n^2) := by
  obtain ⟨k,hk,rfl⟩ := mem_image.mp hv
  obtain ⟨kp,kn⟩ := mem_Ioo.mp hk
  have a : Nat.primeCounting (k*n) ≠ 0 :=
    Nat.primeCounting_eq_zero_iff.not.mpr (by nlinarith)
  have b := Nat.monotone_primeCounting (show k*n ≤ n^2 by nlinarith)
  omega


theorem sample_bound (n : ℕ) (hn : 5000 < n)
    (hs : 3*(n:ℝ)/10 ≤ ∑ v ∈ ((Ioo 0 n).image fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1),
        (Real.log n.sqrt - ∑ r ∈ v.properDivisors with r ≤ n.sqrt, Λ r))
    (hl : (n:ℝ)/5 ≤ ∑ v ∈ ((Ioo 0 n).image fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1),
        (Real.log v - Real.log n.sqrt - ∑ r ∈ v.properDivisors with n.sqrt < r, Λ r)) :
    (n:ℝ) < 200 * Real.log n * (((Ioo 0 n).image fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1).filter Nat.Prime).card := by
  obtain ⟨lo,hi⟩ := ceiling n hn
  apply many n _ hn lo hi _ (fun v => sample_box n v hn)
  apply lower _ n.sqrt n _ hs hl
  intro v hv
  have := (sample_box n v hn hv).1
  omega

end PrimeSamples


/-- Small prime powers among divisors, with the cutoff at the integer square root of n. -/
def H1 : Prop :=
  ∀ n : ℕ, 5000 < n →
    3*(n:ℝ)/10 ≤ ∑ v ∈ ((Ioo 0 n).image fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1),
      (Real.log n.sqrt - ∑ r ∈ v.properDivisors with r ≤ n.sqrt, Λ r)

/-- Large prime powers among proper divisors. -/
def H2 : Prop :=
  ∀ n : ℕ, 5000 < n →
    (n:ℝ)/5 ≤ ∑ v ∈ ((Ioo 0 n).image fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1),
      (Real.log v - Real.log n.sqrt - ∑ r ∈ v.properDivisors with n.sqrt < r, Λ r)

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_5_R1.H2 := by
  intro h1 h2 n hn
  let S := ((Ioo 0 n).image fun k => Nat.primeCounting (n^2) + Nat.primeCounting (k*n) - 1)
  have b := PrimeSamples.sample_bound n hn (h1 n hn) (h2 n hn)
  have ex : (S.filter Nat.Prime).Nonempty := by
    by_contra h
    have z := Finset.not_nonempty_iff_eq_empty.mp h
    change (n:ℝ) < 200 * Real.log n * (S.filter Nat.Prime).card at b
    simp [z] at b
    exact (not_lt_of_ge (Nat.cast_nonneg n)) b
  obtain ⟨v,hv⟩ := ex
  obtain ⟨mem,pr⟩ := mem_filter.mp hv
  obtain ⟨k,hk,rfl⟩ := mem_image.mp mem
  exact ⟨k,(mem_Ioo.mp hk).1,(mem_Ioo.mp hk).2,pr⟩

end OMA.R_OeisA238568_conjecture_5_R1_H2_R1
