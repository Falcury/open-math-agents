import OMAReductions.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1
import Mathlib

-- Reduction LegendreConjecture.legendre_conjecture.R1.H2.R1.H2.R1.H2.R2 of step LegendreConjecture.legendre_conjecture.R1.H2.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1_H2_R2

/-!
On the open square gap every factorization has exactly one factor ≤ n.
Pair divisors in the identity log m = ∑_{d ∣ m} Λ(d) and sum over m.
The complementary contribution with small factor one is the target.
All the other Mangoldt values are evaluated strictly below the gap.
The small-divisor term is bounded unconditionally using a finite
cover by parity bits. For the other terms, isolate the half-scale
interval from the aggregate over all smaller scales. Both upper
estimates remain hypotheses.
-/

open Finset ArithmeticFunction
open scoped Classical

private lemma splitOne (n m : ℕ) (hm : n ^ 2 < m) (hm' : m ≤ n ^ 2 + 2*n) :
    Real.log m = ∑ d ∈ (Icc 1 n).filter (· ∣ m),
      (vonMangoldt d + vonMangoldt (m / d)) := by
  have hm0 : m ≠ 0 := by omega
  have he : m.divisors.filter (· ≤ n) = (Icc 1 n).filter (· ∣ m) := by
    ext d
    simp only [mem_filter, mem_Icc, Nat.mem_divisors]
    exact ⟨fun ⟨⟨h, _⟩, h'⟩ => ⟨⟨Nat.pos_of_dvd_of_pos h (by omega), h'⟩, h⟩,
      fun ⟨⟨_, h⟩, h'⟩ => ⟨⟨h', hm0⟩, h⟩⟩
  rw [← vonMangoldt_sum, ← sum_filter_add_sum_filter_not m.divisors (· ≤ n), he,
    sum_add_distrib]
  congr 1
  symm
  apply sum_bij (fun d _ => m / d)
  · intro d hd
    obtain ⟨h, hdvd⟩ := mem_filter.mp hd
    obtain ⟨hpos, hn⟩ := mem_Icc.mp h
    refine mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0⟩, ?_⟩
    intro hle
    have := Nat.mul_le_mul hle hn
    rw [Nat.div_mul_cancel hdvd] at this
    nlinarith
  · intro d hd e he' h
    have hdv := (mem_filter.mp hd).2
    have hev := (mem_filter.mp he').2
    simpa [Nat.div_div_self hdv hm0, Nat.div_div_self hev hm0] using congrArg (m / ·) h
  · intro e he'
    obtain ⟨he', hne⟩ := mem_filter.mp he'
    have hev := Nat.dvd_of_mem_divisors he'
    have hepos := Nat.pos_of_mem_divisors he'
    refine ⟨m / e, mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (by omega) hev)
      hepos, ?_⟩, Nat.div_dvd_of_dvd hev⟩, Nat.div_div_self hev hm0⟩
    by_contra! h
    have := Nat.mul_le_mul (show n+1 ≤ m/e by omega) (show n+1 ≤ e by omega)
    rw [Nat.div_mul_cancel hev] at this
    nlinarith
  · intros
    rfl

private lemma swapStrip (a b d : ℕ) (hd : 0 < d) (f : ℕ → ℝ) :
    (∑ k ∈ Ioc (a / d) (b / d), f k) =
    ∑ m ∈ (Icc (a + 1) b).filter (d ∣ ·), f (m / d) := by
  have hmem (k : ℕ) : k ∈ Ioc (a / d) (b / d) ↔ k * d ∈ Icc (a+1) b := by
    rw [mem_Ioc, mem_Icc, Nat.div_lt_iff_lt_mul hd, Nat.le_div_iff_mul_le hd]
    omega
  apply sum_bij (fun k _ => k * d)
  · exact fun k hk => mem_filter.mpr ⟨(hmem k).mp hk, dvd_mul_left _ _⟩
  · exact fun _ _ _ _ h => Nat.eq_of_mul_eq_mul_right hd h
  · intro m hm
    obtain ⟨h, hdvd⟩ := mem_filter.mp hm
    exact ⟨m/d, (hmem _).mpr (by rwa [Nat.div_mul_cancel hdvd]), Nat.div_mul_cancel hdvd⟩
  · intro k _
    rw [Nat.mul_div_cancel _ hd]

private lemma switchSum (n : ℕ) :
    (∑ m ∈ Icc (n^2 + 1) (n^2 + 2*n), Real.log (m : ℕ)) =
    ∑ d ∈ Icc 1 n, ∑ k ∈ Ioc (n^2/d) ((n^2 + 2*n)/d),
      (vonMangoldt d + vonMangoldt k) := by
  calc
    _ = ∑ m ∈ Icc (n^2+1) (n^2+2*n), ∑ d ∈ Icc 1 n,
        if d ∣ m then vonMangoldt d + vonMangoldt (m/d) else 0 := by
      apply sum_congr rfl
      intro m hm
      obtain ⟨hl,hu⟩ := mem_Icc.mp hm
      rw [← sum_filter]
      exact splitOne n m hl hu
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      exact (swapStrip _ _ _ (mem_Icc.mp hd).1 (fun k => vonMangoldt d + vonMangoldt k)).symm
open Nat Real
open scoped Chebyshev

-- Adapted from @NOELOO6, proofs/oeis-a185007.lean, DyadicAP.
private theorem lcm_half {n : ℕ} (hn : 2 ≤ n) :
    n.lcmUpto ∣ n.choose (n/2) * ((n+1)/2).lcmUpto := by
  let h := (n+1)/2
  let k := n/2
  have hsum : k + h = n := by dsimp [h,k]; omega
  have hk : k ≤ h := by dsimp [k,h]; omega
  have hk' : k ≤ n := by omega
  have hcn := Nat.choose_ne_zero hk'
  apply (Nat.factorization_prime_le_iff_dvd (Nat.lcmUpto_ne_zero _) (Nat.mul_ne_zero hcn (Nat.lcmUpto_ne_zero _))).mp
  intro p hp
  rw [Nat.factorization_mul hcn (Nat.lcmUpto_ne_zero _), Finsupp.add_apply,
    Nat.factorization_lcmUpto _ hp, Nat.factorization_lcmUpto _ hp]
  change p.log n ≤ (n.choose k).factorization p + p.log h
  by_cases le : p.log n ≤ p.log h
  · omega
  have hpow : p^(p.log h+1) > h := Nat.lt_pow_succ_log_self hp.one_lt _
  have two := hp.two_le
  have hbound : n < p^(p.log h+1+1) := by
    rw [pow_succ]; nlinarith [Nat.mul_le_mul (show 2≤p by omega) (show h+1≤p^(p.log h+1) by omega)]
  have hlog := Nat.log_lt_of_lt_pow (show n≠0 by omega) hbound
  have hc : 0 < (n.choose k).factorization p := by
    rw [Nat.factorization_choose hp hk' (Nat.lt_succ_self _), Finset.card_pos]
    use p.log n
    have hl : h < p^(p.log n) := by
      by_contra! hh; exact le (Nat.le_log_of_pow_le hp.one_lt hh)
    have hpN := Nat.pow_log_le_self p (show n≠0 by omega)
    have hnk : n-k = h := by omega
    simp only [mem_filter,mem_Ico,hnk,Nat.mod_eq_of_lt (hk.trans_lt hl),Nat.mod_eq_of_lt hl]
    exact ⟨⟨by omega,by omega⟩,by omega⟩
  omega

private theorem lcmUpto_le_four (n : ℕ) : n.lcmUpto ≤ 4^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases small : n<2
    · have hsmall : n=0 ∨ n=1 := by omega
      rcases hsmall with rfl|rfl <;> decide
    have hh : (n+1)/2<n := by omega
    have hc : n.choose (n/2) ≤ 2^(n-1) := by
      simpa only [show n-1+1=n by omega] using Nat.choose_succ_le_two_pow (n-1) (n/2)
    have hr := Nat.le_of_dvd (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.lcmUpto_pos _))
      (lcm_half (show 2≤n by omega))
    apply le_trans hr; apply le_trans (Nat.mul_le_mul hc (ih _ hh))
    rw [show (4:ℕ)=2^2 by decide, ← pow_mul, ← pow_mul, ← pow_add]
    apply Nat.pow_le_pow_right (by decide); omega

private theorem psi_sharp {x : ℝ} (hx : 0≤x) : ψ x ≤ (7/5:ℝ)*x := by
  rw [Chebyshev.psi_eq_psi_coe_floor, Chebyshev.psi_eq_log_lcmUpto]
  have hb : (⌊x⌋₊.lcmUpto : ℝ) ≤ 4^⌊x⌋₊ := by exact_mod_cast lcmUpto_le_four ⌊x⌋₊
  have hl := Real.log_le_log (show (0:ℝ)<⌊x⌋₊.lcmUpto by exact_mod_cast Nat.lcmUpto_pos _) hb
  rw [Real.log_pow] at hl
  have h4 : Real.log 4 ≤ (7/5:ℝ) := by
    have hn : (4:ℝ) ≤ (1007/1000:ℝ)^200 := by norm_num
    have hh := Real.log_le_log (by norm_num : (0:ℝ)<4) hn
    rw [Real.log_pow] at hh
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1007/1000)]
  nlinarith only [hl, mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg ⌊x⌋₊),Nat.floor_le hx]

private lemma fac_log_sum (m : ℕ) :
    Real.log (m.factorial : ℝ) = ∑ j ∈ Icc 1 m, Real.log (j : ℕ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_ne_zero m)), ih, sum_Icc_succ_top (by omega), add_comm]

private lemma fac_upper (m : ℕ) (hm : 1 ≤ m) :
    Real.log (m.factorial : ℝ) ≤ ((m:ℝ)+1) * Real.log m - m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    have hp : (0 : ℝ) < m := by exact_mod_cast hm
    have hg := Real.log_le_sub_one_of_pos (show 0 < (m:ℝ)/(m+1) by positivity)
    rw [Real.log_div (by positivity) (by positivity), le_sub_iff_add_le,
        le_div_iff₀ (by positivity)] at hg
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_ne_zero m)), Nat.cast_succ]
    nlinarith

private lemma fac_double (m : ℕ) :
    Real.log ((2*m).factorial : ℝ) ≤ 2 * Real.log (m.factorial : ℝ) +
    (2:ℝ)*m*Real.log 2 := by
  have hc : (2*m).choose m * m.factorial * m.factorial = (2*m).factorial := by
    simpa [show 2*m-m=m by omega] using Nat.choose_mul_factorial_mul_factorial
      (show m ≤ 2*m by omega)
  have he : (0:ℝ) < ((2*m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega)
  have hf : (0:ℝ) < m.factorial := by exact_mod_cast Nat.factorial_pos m
  have h := Real.log_le_log he (show ((2*m).choose m : ℝ) ≤ 2^(2*m) by
    exact_mod_cast Nat.choose_le_two_pow (2*m) m)
  rw [Real.log_pow, Nat.cast_mul, Nat.cast_ofNat] at h
  rw [← hc, Nat.cast_mul, Nat.cast_mul, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity)]
  linarith

private lemma fac_ratio (n r : ℕ) (_hn : 1000 < n) (hr : 2 ≤ r) :
    Real.log (((2*n/r).factorial : ℕ) : ℝ) - 2*Real.log (((n/r).factorial : ℕ) : ℝ) ≤
    2 * ((n:ℝ) / r) * Real.log 2 + Real.log n := by
  have hq : ((n/r:ℕ) : ℝ) ≤ (n:ℝ) / r := by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast Nat.div_mul_le_self n r
  have hk : 2*n/r ≤ n := by nlinarith [Nat.div_mul_le_self (2*n) r]
  have hlo : 2*(n/r) ≤ 2*n/r := by
    rw [Nat.le_div_iff_mul_le (by omega : 0 < r)]
    nlinarith [Nat.div_mul_le_self n r]
  have hhi : 2*n/r < 2*(n/r)+2 := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < r)]
    nlinarith [Nat.div_add_mod n r, Nat.mod_lt n (by omega : 0 < r)]
  have he := mul_le_mul_of_nonneg_right hq (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
  have hd := fac_double (n/r)
  rcases (show 2*n/r=2*(n/r) ∨ 2*n/r=2*(n/r)+1 by omega) with h|h
  · rw [h]
    linarith [Real.log_natCast_nonneg n]
  · have hl := Real.log_le_log (by positivity : 0 < ((2*(n/r)+1 : ℕ):ℝ))
      (show ((2*(n/r)+1 : ℕ):ℝ) ≤ n by exact_mod_cast (show 2*(n/r)+1 ≤ n by omega))
    rw [h, Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity)
      (by exact_mod_cast Nat.factorial_ne_zero _)]
    linarith
private lemma fac_switch (m N : ℕ) (hm : m ≤ N) :
    (∑ d ∈ Icc 1 N, (↑(m / d : ℕ) : ℝ) * vonMangoldt d) =
      Real.log (m.factorial : ℝ) := by
  rw [fac_log_sum]
  symm
  calc
    _ = ∑ j ∈ Icc 1 m, ∑ d ∈ Icc 1 N, if d ∣ j then vonMangoldt d else 0 := by
      apply sum_congr rfl
      intro j hj
      obtain ⟨hl,hu⟩ := mem_Icc.mp hj
      have he : j.divisors = (Icc 1 N).filter (· ∣ j) := by
        ext d
        rw [Nat.mem_divisors, mem_filter, mem_Icc]
        exact ⟨fun ⟨hd,h0⟩ => ⟨⟨Nat.pos_of_dvd_of_pos hd hl,
          (Nat.le_of_dvd hl hd).trans (hu.trans hm)⟩,hd⟩, fun h => ⟨h.2, by omega⟩⟩
      rw [← vonMangoldt_sum, he, sum_filter]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [← sum_filter]
      have h := swapStrip 0 m d (mem_Icc.mp hd).1 (fun _ => vonMangoldt d)
      simp only [Nat.zero_div, sum_const, Nat.card_Ioc, Nat.sub_zero, nsmul_eq_mul] at h
      simpa only [sum_const, nsmul_eq_mul] using h.symm

private lemma fac_weight (n r : ℕ) (hr : 2 ≤ r) :
    (∑ d ∈ Icc 1 n, ((↑((2*n/d)/r : ℕ) : ℝ) - 2*↑((n/d)/r : ℕ)) * vonMangoldt d) =
    Real.log ((2*n/r).factorial : ℝ) - 2*Real.log ((n/r).factorial : ℝ) := by
  have he (m d : ℕ) : m/d/r = m/r/d := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.mul_comm d r]
  have hk : 2*n/r ≤ n := by
    have := Nat.div_mul_le_self (2*n) r
    nlinarith
  simp_rw [he (2*n) _, he n _, sub_mul, mul_assoc]
  rw [sum_sub_distrib, ← mul_sum, fac_switch _ _ hk, fac_switch _ _ (Nat.div_le_self _ _)]
/-- With t = ⌊2n/d⌋, the multiplicity is at most t+1. For 2 ≤ t < 12,
the first term 2⌊t/2⌋ plus the three parity bits of ⌊t/r⌋ for r = 2,3,5
already cover t+1. The residual cost of two for t ≥ 12 is confined to d ≤ n/6.
Each parity bit sums against Λ to a difference of logarithms of factorials. -/
private lemma count_bound (n d : ℕ) (hd : d ∈ Icc 1 n) :
    (↑((n^2 + 2*n)/d - n^2/d : ℕ) : ℝ) ≤
    2 * ↑(n/d : ℕ) +
      ((↑((2*n/d)/2 : ℕ) : ℝ) - 2*↑((n/d)/2 : ℕ)) +
      ((↑((2*n/d)/3 : ℕ) : ℝ) - 2*↑((n/d)/3 : ℕ)) +
      ((↑((2*n/d)/5 : ℕ) : ℝ) - 2*↑((n/d)/5 : ℕ)) +
      (if d ≤ n/6 then (2:ℝ) else 0) := by
  obtain ⟨hd,hdn⟩ := mem_Icc.mp hd
  let t := 2*n/d
  have ht : 2 ≤ t := (Nat.le_div_iff_mul_le hd).2 (by omega)
  have he : n/d = t/2 := by
    dsimp [t]
    rw [Nat.div_div_eq_div_mul, Nat.mul_comm d 2, Nat.mul_div_mul_left _ _ (by decide : 0 < 2)]
  have heq : d ≤ n/6 ↔ 12 ≤ t := by
    dsimp [t]
    rw [Nat.le_div_iff_mul_le (by decide : 0 < 6), Nat.le_div_iff_mul_le hd]
    omega
  have hcnt : (n^2 + 2*n)/d - n^2/d ≤ t+1 := by
    have hu : (n^2 + 2*n)/d < n^2/d + t + 2 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      have h₁ : n^2 < (n^2/d+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (by omega)
      have h₂ : 2*n < (t+1)*d := (Nat.div_lt_iff_lt_mul hd).1 (Nat.lt_succ_self _)
      nlinarith
    omega
  refine le_trans (Nat.cast_le.mpr hcnt) ?_
  simp only [he, heq]
  change ((t+1 : ℕ) : ℝ) ≤ 2 * ↑(t/2 : ℕ) +
      ((↑(t/2 : ℕ) : ℝ) - 2*↑(t/2/2 : ℕ)) +
      ((↑(t/3 : ℕ) : ℝ) - 2*↑(t/2/3 : ℕ)) +
      ((↑(t/5 : ℕ) : ℝ) - 2*↑(t/2/5 : ℕ)) + _
  by_cases h : 12 ≤ t
  · rw [if_pos h]
    have h₁ : ((t+1 : ℕ) : ℝ) ≤ 2 * ↑(t/2 : ℕ) + 2 := by
      exact_mod_cast (show t+1 ≤ 2*(t/2)+2 by omega)
    have h₂ : 2 * (↑(t/2/2 : ℕ) : ℝ) ≤ (↑(t/2 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*(t/2/2) ≤ t/2 by omega)
    have h₃ : 2 * (↑(t/2/3 : ℕ) : ℝ) ≤ (↑(t/3 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*(t/2/3) ≤ t/3 by omega)
    have h₅ : 2 * (↑(t/2/5 : ℕ) : ℝ) ≤ (↑(t/5 : ℕ) : ℝ) := by
      exact_mod_cast (show 2*(t/2/5) ≤ t/5 by omega)
    linarith only [h₁,h₂,h₃,h₅]
  · rw [if_neg h]
    have h' : t ≤ 11 := by omega
    interval_cases t <;> norm_num
private lemma short_tail (n : ℕ) :
    (∑ d ∈ Icc 1 n, (if d ≤ n/6 then (2:ℝ) else 0)*vonMangoldt d)
      ≤ (7/15:ℝ) * n := by
  have he : (Icc 1 n).filter (· ≤ n/6) = Ioc 0 (n/6) := by
    ext d
    simp only [mem_filter, mem_Icc, mem_Ioc]
    omega
  have h := psi_sharp (Nat.cast_nonneg (α := ℝ) (n/6))
  rw [Chebyshev.psi, Nat.floor_natCast] at h
  simp_rw [ite_mul, zero_mul]
  rw [← sum_filter, he, ← mul_sum]
  have h' : (↑(n / 6 : ℕ) : ℝ) * 6 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 6
  linarith

/-- Unconditional upper bound on the contribution from all small divisors.
The linear savings from n! absorb the three factorial ratios and 2ψ(n/6). -/
private lemma small_bound (n : ℕ) (hn : 1000 < n) :
    (∑ d ∈ Icc 1 n, (↑((n^2 + 2*n)/d - n^2/d : ℕ) : ℝ) * vonMangoldt d)
    ≤ 2 * (n : ℝ) * Real.log n := by
  have hs := sum_le_sum (s := Icc 1 n) fun d hd =>
    mul_le_mul_of_nonneg_right (count_bound n d hd) (vonMangoldt_nonneg (n := d))
  simp only [add_mul, sum_add_distrib] at hs
  rw [show (∑ d ∈ Icc 1 n, 2 * (↑(n/d : ℕ) : ℝ) * vonMangoldt d) =
      2 * Real.log (n.factorial : ℝ) by
        simp_rw [mul_assoc]
        rw [← mul_sum, fac_switch _ _ le_rfl],
      fac_weight _ 2 (by decide), fac_weight _ 3 (by decide), fac_weight _ 5 (by decide)] at hs
  have hn' : 1000 < (n:ℝ) := by exact_mod_cast hn
  have hg := Real.log_le_sub_one_of_pos (show 0 < (n:ℝ)/1024 by positivity)
  rw [Real.log_div (by positivity) (by norm_num), show (1024:ℝ) = 2^10 by norm_num,
      Real.log_pow, Nat.cast_ofNat] at hg
  have h2 : (n:ℝ) * Real.log 2 ≤ n * (7/10:ℝ) :=
    mul_le_mul_of_nonneg_left (by linarith [Real.log_two_lt_d9]) (by positivity)
  linarith only [hs, hn', hg, h2, Real.log_two_lt_d9, short_tail n,
    fac_upper n (by omega), fac_ratio n 2 hn (by decide), fac_ratio n 3 hn (by decide),
    fac_ratio n 5 hn (by decide)]

private lemma logCost (n : ℕ) (hn : 1000 < n) :
    (Nat.log 2 ((n + 1) ^ 2) : ℝ) * Real.log (↑(n+1 : ℕ)) < (n : ℝ) / 6 := by
  let x : ℝ := ↑(n+1 : ℕ)
  have he : x = (n : ℝ) + 1 := by simp [x]
  have hn' : 1000 < (n : ℝ) := by exact_mod_cast hn
  have hx : 900 ≤ x := by linarith
  have hp : 0 < x := by linarith
  have hs : 30 ≤ Real.sqrt x := Real.le_sqrt_of_sq_le (by linarith)
  have ha := Real.log_le_sub_one_of_pos (show 0 < Real.sqrt x / 30 by linarith)
  rw [Real.log_div (by linarith) (by norm_num), Real.log_sqrt hp.le] at ha
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 30) (by norm_num : (30:ℝ) ≤ 2 ^ 5)
  rw [Real.log_pow] at ht
  norm_num at ht
  have hu : Real.log x ≤ 7 * Real.sqrt x / 30 := by
    linarith [Real.log_two_lt_d9]
  have hz : 0 ≤ Real.log x := Real.log_nonneg (by linarith)
  have hk : (Nat.log 2 ((n+1)^2) : ℝ) ≤ 3 * Real.log x := by
    refine le_trans (Real.natLog_le_logb _ _) ?_
    rw [Real.logb, Nat.cast_ofNat, Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    change 2 * Real.log x / Real.log 2 ≤ 3 * Real.log x
    rw [div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)]
    nlinarith [Real.log_two_gt_d9]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk hz) ?_
  change 3 * Real.log x * Real.log x < (n : ℝ) / 6
  have hu2 := pow_le_pow_left₀ hz hu 2
  nlinarith [Real.sq_sqrt hp.le]

private lemma total_log (n : ℕ) (hn : 1000 < n) :
    4 * (n : ℝ) * Real.log n ≤ ∑ m ∈ Icc (n^2 + 1) (n^2 + 2*n), Real.log (m : ℕ) := by
  calc
    _ = ∑ _m ∈ Icc (n^2+1) (n^2+2*n), Real.log ((n:ℝ)^2) := by
      have hc : (Icc (n^2+1) (n^2+2*n)).card = 2*n := by rw [Nat.card_Icc]; omega
      rw [sum_const, hc, nsmul_eq_mul, Real.log_pow]
      push_cast
      ring
    _ ≤ _ := by
      apply sum_le_sum
      intro m hm
      have h := (mem_Icc.mp hm).1
      exact Real.log_le_log (by positivity) (by exact_mod_cast (show n^2 ≤ m by omega))

/-- An upper bound for the half-scale interval of length n. -/
def H1 : Prop := ∀ n : ℕ, 1000 < n →
  (∑ k ∈ Ioc (n^2/2) ((n^2 + 2*n)/2), vonMangoldt k)
    ≤ 5 * (n : ℝ) / 4

/-- An aggregate upper bound for the intervals scaled by 1/d with 3 ≤ d ≤ n. -/
def H2 : Prop := ∀ n : ℕ, 1000 < n →
  (∑ d ∈ Ioc 2 n, ∑ k ∈ Ioc (n^2/d) ((n^2 + 2*n)/d), vonMangoldt k)
    ≤ 2 * (n : ℝ) * Real.log n - 17 * (n : ℝ) / 12

theorem main : H1 → H2 → OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1.H2 := by
  intro h₁ h₂ n hn
  have ht := total_log n hn
  rw [switchSum] at ht
  simp_rw [sum_add_distrib, sum_const, Nat.card_Ioc, nsmul_eq_mul] at ht
  have hc : Ioc (n^2) (n^2+2*n) = Icc (n^2+1) (n^2+2*n) := by
    ext k
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [← add_sum_Ioc_eq_sum_Icc (f := fun d : ℕ =>
    ∑ k ∈ Ioc (n^2/d) ((n^2+2*n)/d), vonMangoldt k) (by omega : 1 ≤ n),
    Nat.div_one, Nat.div_one, hc] at ht
  have hI : Ioc 1 n = Icc 2 n := by
    ext d
    simp only [mem_Ioc, mem_Icc]
    omega
  rw [hI, ← add_sum_Ioc_eq_sum_Icc (f := fun d : ℕ =>
    ∑ k ∈ Ioc (n^2/d) ((n^2+2*n)/d), vonMangoldt k) (by omega : 2 ≤ n)] at ht
  linarith only [ht, small_bound n hn, logCost n hn, h₁ n hn, h₂ n hn]

end OMA.R_LegendreConjecture_legendre_conjecture_R1_H2_R1_H2_R1_H2_R2
