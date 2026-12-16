import OMAReductions.R_oeis_a350340_R2
import Mathlib

/-!
# A350340. The least prime factor tends to infinity

Each fixed progression 1 modulo m occurs among the prime divisors of
all sufficiently late terms. In particular with m = B!, no prime at most
B can divide these terms. No monotonicity assumption enters this proof.

Take x with π(x) = n. Omitting all primes 1 modulo m below x/2 costs at
least log(2) per prime relative to the product of the first n primes.
Fix K large and put t = floor(x/(2K)), Y = 128Kt. For a finite set of
auxiliary primes above 128K, keep primes in (t,Y] whose two neighbors
both have an auxiliary prime divisor. Once t exceeds the auxiliary primes,
none of the retained primes divides another's square minus one. The
relative PNT in progressions and divergence of prime reciprocals make the
rejected proportion arbitrarily small. The loss from the small primes is
controlled by π(t) log t - θ(t). The total log cost is at most
(C + 5 log(128K)) t / log t, less than the cost of omitting the progression.

Main results in AbelianSupport
* cheap_support, progression, escape, finite_threshold
* good_all and two_blockers, an exchange criterion for every smaller prime

The remaining questions concern last occurrences below a threshold
and the arithmetic obstruction to an intervening decrease.
-/

-- Arithmetic progression theorem by @Air-crypto, reused under Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75ecbdaf8efe5e82e54675126eab2b7f567a8e43/proofs/oeis-a300399.lean#L4-L996

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/-! ### a Tauberian theorem for bounded coefficients -/

section taub
variable (c : ℕ → ℂ) (hc1 : ∀ n, ‖c n‖ ≤ 1) (g : ℂ → ℂ) (hg : ∀ s : ℂ, 1 ≤ s.re → ContinuousAt g s)
  (hL : ∀ s : ℂ, 1 < s.re → LSeries c s = g s)

private noncomputable def Gz (p : ℝ × ℝ) : ℂ := g (1 + |p.1| + 2 * π * Complex.I * p.2) / (1 + |p.1| + 2 * π * Complex.I * p.2)

lemma re_ge (p : ℝ × ℝ) : (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ).re = 1 + |p.1| := by
  simp

include hg in
lemma Gz_cont : Continuous (Gz g) := by
  unfold Gz
  have hc : Continuous fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ) := by fun_prop
  refine Continuous.div ?_ hc fun p h => ?_
  · rw [continuous_iff_continuousAt]
    intro p
    refine ContinuousAt.comp (f := fun p : ℝ × ℝ => (1 + |p.1| + 2 * π * Complex.I * p.2 : ℂ)) (hg _ ?_) hc.continuousAt
    rw [re_ge]; have := abs_nonneg p.1; linarith
  · have := re_ge p
    rw [h] at this
    have h2 := abs_nonneg p.1
    simp at this
    linarith

private noncomputable def Mx (x : ℝ) : ℂ := ∑ k ∈ Icc 1 ⌊x⌋₊, c k

include hc1 in
lemma Mx_abs (x : ℝ) (hx : 0 ≤ x) : ‖Mx c x‖ ≤ x := by
  unfold Mx
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
  exact Nat.floor_le hx

include hc1 in
lemma Mx_diff (x y : ℝ) (hx : 0 ≤ x) (hxy : x ≤ y) : ‖Mx c y - Mx c x‖ ≤ y - x + 1 := by
  have hf : ⌊x⌋₊ ≤ ⌊y⌋₊ := Nat.floor_le_floor hxy
  have e : Mx c y - Mx c x = ∑ k ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, c k := by
    unfold Mx
    rw [sub_eq_iff_eq_add, add_comm]
    have : Icc 1 ⌊y⌋₊ = Icc 1 ⌊x⌋₊ ∪ Ioc ⌊x⌋₊ ⌊y⌋₊ := by
      ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  rw [e]
  refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => hc1 k).trans ?_)
  rw [sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one, Nat.cast_sub hf]
  have := Nat.floor_le (hx.trans hxy)
  have := Nat.lt_floor_add_one x
  linarith

private noncomputable def hh (u : ℝ) : ℂ := Mx c (Real.exp u) * (Real.exp (-u) : ℝ)

include hc1 in
lemma hh_abs (u : ℝ) : ‖hh c u‖ ≤ 1 := by
  unfold hh
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
  have := mul_le_mul_of_nonneg_right (Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le) (Real.exp_pos (-u)).le
  rwa [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this

lemma hh_neg (u : ℝ) (hu : u < 0) : hh c u = 0 := by
  unfold hh Mx
  have : ⌊Real.exp u⌋₊ = 0 := Nat.floor_eq_zero.2 (Real.exp_lt_one_iff.2 hu)
  rw [this]; simp

include hc1 in
lemma hh_osc1 (u t : ℝ) (h : u ≤ t) : ‖hh c t - hh c u‖ ≤ 2 * (t - u) + Real.exp (-t) := by
  have e : hh c t - hh c u = (Mx c (Real.exp t) - Mx c (Real.exp u)) * (Real.exp (-t) : ℝ) - Mx c (Real.exp u) * ((Real.exp (-u) - Real.exp (-t) : ℝ) : ℂ) := by
    unfold hh; push_cast; ring
  have hE : 0 < Real.exp (-t) := Real.exp_pos _
  have h1 := Mx_diff c hc1 (Real.exp u) (Real.exp t) (Real.exp_pos u).le (Real.exp_le_exp.2 h)
  have h2 := Mx_abs c hc1 (Real.exp u) (Real.exp_pos u).le
  have h3 : 0 ≤ Real.exp (-u) - Real.exp (-t) := sub_nonneg.2 (Real.exp_le_exp.2 (by linarith))
  have e1 : Real.exp t * Real.exp (-t) = 1 := by rw [← Real.exp_add]; simp
  have e2 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  have e3 : Real.exp u * Real.exp (-t) = Real.exp (u - t) := by rw [← Real.exp_add]; congr 1
  have h4 := Real.add_one_le_exp (u - t)
  rw [e]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_of_nonneg hE.le, Real.norm_of_nonneg h3]
  have a1 := mul_le_mul_of_nonneg_right h1 hE.le
  have a2 := mul_le_mul_of_nonneg_right h2 h3
  have b1 : (Real.exp t - Real.exp u + 1) * Real.exp (-t) = 1 - Real.exp (u - t) + Real.exp (-t) := by
    rw [add_mul, sub_mul, e1, e3, one_mul]
  have b2 : Real.exp u * (Real.exp (-u) - Real.exp (-t)) = 1 - Real.exp (u - t) := by rw [mul_sub, e2, e3]
  linarith

include hc1 in
lemma hh_osc (u t : ℝ) : ‖hh c t - hh c u‖ ≤ 2 * |t - u| + Real.exp (-t) := by
  rcases le_total u t with h | h
  · rw [abs_of_nonneg (by linarith : 0 ≤ t - u)]; exact hh_osc1 c hc1 u t h
  · have := hh_osc1 c hc1 t u h
    rw [norm_sub_rev, abs_of_nonpos (by linarith : t - u ≤ 0)]
    have h2 : Real.exp (-u) ≤ Real.exp (-t) := Real.exp_le_exp.2 (by linarith)
    linarith

lemma hh_meas : Measurable (hh c) := by
  unfold hh Mx
  refine Measurable.mul ?_ (by fun_prop)
  exact (measurable_from_top (f := fun n : ℕ => ∑ k ∈ Icc 1 n, c k)).comp (Nat.measurable_floor.comp Real.measurable_exp)

include hc1 hL in
lemma laplace (σ w : ℝ) (hσ : 0 < σ) : 𝓕 (fun u : ℝ => hh c u * (Real.exp (-(σ * u)) : ℝ)) w = Gz g (σ, w) := by
  set s : ℂ := 1 + σ + 2 * π * Complex.I * w with hs
  have hre : s.re = 1 + σ := by rw [hs]; simp
  have hs1 : 1 < s.re := by rw [hre]; linarith
  have hs0 : s ≠ 0 := fun h => by rw [h] at hs1; simp at hs1; linarith
  have hO : (fun n : ℕ => ∑ k ∈ Icc 1 n, ‖c k‖) =O[atTop] fun n : ℕ => (n : ℝ) ^ (1:ℝ) := by
    refine Asymptotics.isBigO_of_le _ fun n => ?_
    rw [Real.rpow_one, Real.norm_of_nonneg (sum_nonneg fun _ _ => norm_nonneg _), Real.norm_of_nonneg (by positivity)]
    refine (sum_le_sum (g := fun _ => (1:ℝ)) fun k _ => hc1 k).trans ?_
    rw [sum_const, Nat.card_Icc]; simp
  have h1 := LSeries_eq_mul_integral' c zero_le_one hs1 hO
  rw [hL s hs1] at h1
  have h2 := integral_comp_exp_Ioi (fun t : ℝ => (∑ k ∈ Icc 1 ⌊t⌋₊, c k) * (t:ℂ) ^ (-(s + 1))) 0
  rw [Real.exp_zero] at h2
  rw [← h2] at h1
  rw [Real.fourier_real_eq_integral_exp_smul]
  have h3 : ∫ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      ∫ v in Set.Ioi (0:ℝ), Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) := by
    rw [← integral_Ici_eq_integral_Ioi]
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun v hv => ?_).symm
    rw [hh_neg c v (by simpa using hv)]; simp
  rw [h3]
  have h4 : ∀ v : ℝ, Complex.exp (((-2 * π * v * w : ℝ) : ℂ) * Complex.I) • (hh c v * (Real.exp (-(σ * v)) : ℝ)) =
      Real.exp v • ((∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) * ((Real.exp v : ℝ) : ℂ) ^ (-(s + 1))) := by
    intro v
    have hM : (∑ k ∈ Icc 1 ⌊Real.exp v⌋₊, c k) = Mx c (Real.exp v) := rfl
    have hne : ((Real.exp v : ℝ) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos v).ne'
    rw [hM, Complex.cpow_def_of_ne_zero hne, ← Complex.ofReal_log (Real.exp_pos v).le, Real.log_exp]
    unfold hh
    rw [smul_eq_mul, Complex.real_smul]
    push_cast
    have : Complex.exp (-2 * π * v * w * Complex.I) * (Mx c (Real.exp v) * Complex.exp (-v) * Complex.exp (-(σ * v))) =
        Mx c (Real.exp v) * Complex.exp (-2 * π * v * w * Complex.I + -v + -(σ * v)) := by
      rw [Complex.exp_add, Complex.exp_add]; ring
    rw [this]
    have : Complex.exp (v:ℂ) * (Mx c (Real.exp v) * Complex.exp (v * (-(s + 1)))) = Mx c (Real.exp v) * Complex.exp (v + v * (-(s + 1))) := by
      rw [Complex.exp_add]; ring
    rw [this, hs]
    congr 2; ring
  rw [setIntegral_congr_fun measurableSet_Ioi fun v _ => h4 v]
  unfold Gz
  simp only
  rw [abs_of_pos hσ, ← hs, h1]
  field_simp

include hc1 hg hL in
lemma smooth (ψ : ℝ → ℂ) (hψ : Continuous ψ) (hc : HasCompactSupport ψ) (hK : Integrable (𝓕 ψ)) :
    Tendsto (fun t : ℝ => ∫ u : ℝ, hh c u * 𝓕 ψ (u - t)) atTop (𝓝 0) := by
  have hψi : Integrable ψ := hψ.integrable_of_hasCompactSupport hc
  have key : ∀ t : ℝ, ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = 𝓕 (fun w : ℝ => ψ w * Gz g (0, w)) (-t) := by
    intro t
    set ψt : ℝ → ℂ := fun w => Complex.exp (2 * π * Complex.I * t * w) * ψ w with hψt
    have hψtc : Continuous ψt := by fun_prop
    have hψti : Integrable ψt := hψtc.integrable_of_hasCompactSupport (hc.mul_left)
    have hF : ∀ u : ℝ, 𝓕 ψt u = 𝓕 ψ (u - t) := by
      intro u
      rw [Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      congr 1; funext w
      simp only [hψt, smul_eq_mul]
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring
    have hpos : ∀ σ : ℝ, 0 < σ → ∫ u : ℝ, (hh c u * (Real.exp (-(σ * u)) : ℝ)) * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (σ, w) := by
      intro σ hσ
      have hg : Integrable (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) := by
        have hi : IntegrableOn (fun u : ℝ => Real.exp (-(σ * u))) (Set.Ici 0) := by
          rw [integrableOn_Ici_iff_integrableOn_Ioi]
          have := integrableOn_exp_mul_Ioi (neg_neg_of_pos hσ) 0
          exact this.congr_fun (fun u _ => by simp) measurableSet_Ioi
        have hi2 := hi.integrable_indicator measurableSet_Ici
        refine hi2.mono' ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable (Eventually.of_forall fun u => ?_)
        by_cases hu : 0 ≤ u
        · rw [Set.indicator_of_mem (Set.mem_Ici.2 hu), norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (Real.exp_pos _).le (hh_abs c hc1 u)
        · rw [hh_neg c u (not_le.1 hu), zero_mul, norm_zero]
          exact Set.indicator_nonneg (fun _ _ => (Real.exp_pos _).le) _
      have hflip : ∫ u : ℝ, 𝓕 ψt u • (hh c u * (Real.exp (-(σ * u)) : ℝ)) = ∫ w : ℝ, ψt w • 𝓕 (fun u : ℝ => (hh c u * (Real.exp (-(σ * u)) : ℝ))) w := by
        simpa using! (VectorFourier.integral_fourierIntegral_smul_eq_flip (L := innerₗ ℝ) (μ := volume) (ν := volume)
          Real.continuous_fourierChar continuous_inner hψti hg)
      simp only [hF, smul_eq_mul, laplace c hc1 g hL σ _ hσ] at hflip
      rw [← hflip]
      congr 1; funext u; ring
    have hKt : Integrable (fun u => 𝓕 ψ (u - t)) := hK.comp_sub_right t
    have hKm : AEStronglyMeasurable (fun u => 𝓕 ψ (u - t)) volume := hKt.aestronglyMeasurable
    -- limit along σ = 1/(n+1)
    set sg : ℕ → ℝ := fun n => 1 / ((n:ℝ) + 1) with hsg
    have hsg0 : Tendsto sg atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
    have hsgp : ∀ n, 0 < sg n := fun n => by simp only [hsg]; positivity
    have hsg1 : ∀ n, sg n ≤ 1 := fun n => by
      simp only [hsg]; rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ n := by positivity
      linarith
    have L1 : Tendsto (fun n => ∫ u : ℝ, (hh c u * (Real.exp (-(sg n * u)) : ℝ)) * 𝓕 ψ (u - t)) atTop (𝓝 (∫ u : ℝ, hh c u * 𝓕 ψ (u - t))) := by
      refine tendsto_integral_of_dominated_convergence (fun u => ‖𝓕 ψ (u - t)‖) (fun n => ?_) hKt.norm (fun n => ?_) (Eventually.of_forall fun u => ?_)
      · exact ((hh_meas c).mul (by fun_prop)).aestronglyMeasurable.mul hKm
      · refine Eventually.of_forall fun u => ?_
        rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        refine mul_le_of_le_one_left (norm_nonneg _) ?_
        by_cases hu : 0 ≤ u
        · have : Real.exp (-(sg n * u)) ≤ 1 := Real.exp_le_one_iff.2 (by have := mul_nonneg (hsgp n).le hu; linarith)
          exact mul_le_one₀ (hh_abs c hc1 u) (Real.exp_pos _).le this
        · rw [hh_neg c u (not_le.1 hu)]; simp
      · refine Tendsto.mul_const _ ?_
        have h9 : Tendsto (fun n => Real.exp (-(sg n * u))) atTop (𝓝 (Real.exp (-(0 * u)))) := (hsg0.mul_const u).neg.rexp
        rw [zero_mul, neg_zero, Real.exp_zero] at h9
        have := ((Complex.continuous_ofReal.tendsto _).comp h9).const_mul (hh c u)
        rw [Complex.ofReal_one, mul_one] at this
        exact this
    have L2 : Tendsto (fun n => ∫ w : ℝ, ψt w * Gz g (sg n, w)) atTop (𝓝 (∫ w : ℝ, ψt w * Gz g (0, w))) := by
      obtain ⟨R, hR⟩ := hc.isCompact.isBounded.subset_closedBall 0
      obtain ⟨C, hC⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).prod (isCompact_closedBall (0:ℝ) R) |>.exists_bound_of_continuousOn (Gz_cont g hg).continuousOn
      refine tendsto_integral_of_dominated_convergence (fun w => ‖ψt w‖ * C) (fun n => ?_) (hψti.norm.mul_const C) (fun n => ?_) (Eventually.of_forall fun w => ?_)
      · exact (hψtc.mul ((Gz_cont g hg).comp (by fun_prop))).aestronglyMeasurable
      · refine Eventually.of_forall fun w => ?_
        rw [norm_mul]
        by_cases hw : w ∈ tsupport ψ
        · exact mul_le_mul_of_nonneg_left (hC (sg n, w) ⟨⟨(hsgp n).le, hsg1 n⟩, hR hw⟩) (norm_nonneg _)
        · have : ψt w = 0 := by simp only [hψt]; rw [image_eq_zero_of_notMem_tsupport hw, mul_zero]
          rw [this]; simp
      · refine Tendsto.const_mul _ ?_
        exact ((Gz_cont g hg).tendsto (0, w)).comp (hsg0.prodMk_nhds tendsto_const_nhds)
    have heq : ∫ u : ℝ, hh c u * 𝓕 ψ (u - t) = ∫ w : ℝ, ψt w * Gz g (0, w) := by
      refine tendsto_nhds_unique L1 (L2.congr fun n => ?_)
      rw [hpos _ (hsgp n)]
    rw [heq, Real.fourier_real_eq_integral_exp_smul]
    congr 1; funext w
    simp only [hψt, smul_eq_mul]
    rw [mul_assoc]
    congr 2; push_cast; ring
  simp only [key]
  have h0 := Real.zero_at_infty_fourier (fun w : ℝ => ψ w * Gz g (0, w))
  exact h0.comp (tendsto_neg_atTop_atBot.mono_right atBot_le_cocompact)

include hc1 hg hL in
theorem hh_lim : Tendsto (hh c) atTop (𝓝 0) := by
  set φ : ContDiffBump (0:ℝ) := ⟨1, 2, one_pos, one_lt_two⟩ with hφ
  have hφc : HasCompactSupport (fun x : ℝ => ((φ x : ℝ) : ℂ)) := φ.hasCompactSupport.comp_left (g := fun r : ℝ => (r:ℂ)) Complex.ofReal_zero
  have hφd : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (fun x : ℝ => ((φ x : ℝ) : ℂ)) := Complex.ofRealCLM.contDiff.comp (φ.contDiff (n := ⊤))
  set F : SchwartzMap ℝ ℂ := hφc.toSchwartzMap hφd with hF
  set ψ : ℝ → ℂ := fun x => ((φ x : ℝ) : ℂ) with hψ
  have hFψ : (F : ℝ → ℂ) = ψ := rfl
  have hψ0 : ψ 0 = 1 := by
    simp only [hψ]
    rw [φ.one_of_mem_closedBall (Metric.mem_closedBall_self φ.rIn_pos.le)]; simp
  set K : ℝ → ℂ := 𝓕 ψ with hK
  have hKS : K = ((𝓕 F : SchwartzMap ℝ ℂ) : ℝ → ℂ) := by
    rw [hK, ← hFψ, SchwartzMap.fourier_coe]
  have hKi : Integrable K := by rw [hKS]; exact (𝓕 F : SchwartzMap ℝ ℂ).integrable
  have hK1 : Integrable (fun v : ℝ => |v| * ‖K v‖) := by
    have := (𝓕 F : SchwartzMap ℝ ℂ).integrable_pow_mul volume 1
    rw [hKS]
    simpa using this
  have hψc : Continuous ψ := hφd.continuous
  have hKint : ∫ v, K v = 1 := by
    have h := congrFun (hψc.fourierInv_fourier_eq (hψc.integrable_of_hasCompactSupport hφc) hKi) 0
    rw [Real.fourierInv_eq] at h
    simp only [inner_zero_right, AddChar.map_zero_eq_one, one_smul] at h
    rw [← hψ0]; exact h
  set B0 := ∫ v, ‖K v‖ with hB0
  set B1 := ∫ v, |v| * ‖K v‖ with hB1
  have hB1n : 0 ≤ B1 := integral_nonneg fun v => by positivity
  -- for every scale
  have hscale : ∀ L : ℝ, 0 < L → Tendsto (fun t : ℝ => ∫ v : ℝ, hh c (t + v / L) * K v) atTop (𝓝 0) := by
    intro L hLp
    set ψL : ℝ → ℂ := fun w => ψ (w / L) with hψL
    have hFL : ∀ u, 𝓕 ψL u = L * K (L * u) := by
      intro u
      rw [hK, Real.fourier_real_eq_integral_exp_smul, Real.fourier_real_eq_integral_exp_smul]
      have := Measure.integral_comp_div (fun w : ℝ => Complex.exp (((-2 * π * w * (L * u) : ℝ) : ℂ) * Complex.I) • ψ w) L
      rw [abs_of_pos hLp, Complex.real_smul] at this
      rw [← this]
      congr 1; funext w
      simp only [hψL]
      congr 3; push_cast
      have : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
      field_simp
    have hLc : Continuous ψL := hψc.comp (by fun_prop)
    have hLs : HasCompactSupport ψL := by
      have := hφc.comp_homeomorph (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne'))
      have e : ψL = ψ ∘ (Homeomorph.mulRight₀ L⁻¹ (inv_ne_zero hLp.ne')) := by
        funext w; simp [hψL, div_eq_mul_inv]
      rw [e]; exact this
    have hLi : Integrable (𝓕 ψL) := by
      have e : 𝓕 ψL = fun u => (L:ℂ) * K (L * u) := funext hFL
      rw [e]
      exact (hKi.comp_mul_left' hLp.ne').const_mul _
    have h := smooth c hc1 g hg hL ψL hLc hLs hLi
    refine h.congr fun t => ?_
    simp only [hFL]
    have e := Measure.integral_comp_div (fun v : ℝ => hh c (t + v) * (L * K (L * v))) L
    have e2 : ∫ u : ℝ, hh c u * (L * K (L * (u - t))) = ∫ v : ℝ, hh c (t + v) * (L * K (L * v)) := by
      rw [← integral_sub_right_eq_self (fun v : ℝ => hh c (t + v) * (L * K (L * v))) t]
      congr 1; funext u; congr 3; ring
    rw [e2]
    rw [abs_of_pos hLp, Complex.real_smul] at e
    have hLne : (L:ℂ) ≠ 0 := by exact_mod_cast hLp.ne'
    have e3 : ∫ x : ℝ, hh c (t + x / L) * (L * K (L * (x / L))) = L * ∫ x : ℝ, hh c (t + x / L) * K x := by
      rw [← integral_const_mul]
      congr 1; funext x
      rw [mul_div_cancel₀ _ hLp.ne']; ring
    rw [e3] at e
    exact (mul_left_cancel₀ hLne e).symm
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨L, hLp, hL2⟩ : ∃ L : ℝ, 0 < L ∧ 2 * B1 / L < ε / 4 := by
    refine ⟨8 * (B1 + 1) / ε + 1, by positivity, ?_⟩
    rw [div_lt_iff₀ (by positivity)]
    have : ε / 4 * (8 * (B1 + 1) / ε + 1) = 2 * (B1 + 1) + ε / 4 := by field_simp; ring
    rw [this]; linarith
  have h1 := (hscale L hLp).norm
  rw [norm_zero] at h1
  have h2 : Tendsto (fun t : ℝ => Real.exp (-t) * B0) atTop (𝓝 0) := by
    have := Real.tendsto_exp_neg_atTop_nhds_zero.mul_const B0
    rwa [zero_mul] at this
  obtain ⟨T, hT⟩ := ((h1.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity))).and (h2.eventually (gt_mem_nhds (show 0 < ε / 4 by positivity)))).exists_forall_of_atTop
  refine ⟨T, fun t ht => ?_⟩
  obtain ⟨a1, a2⟩ := hT t ht.le
  rw [dist_zero_right]
  have hhi : Integrable (fun v : ℝ => hh c (t + v / L) * K v) := by
    refine hKi.bdd_mul (c := 1) ?_ (Eventually.of_forall fun v => ?_)
    · exact ((hh_meas c).comp (by fun_prop)).aestronglyMeasurable
    · exact hh_abs c hc1 _
  have e : hh c t = ∫ v : ℝ, hh c t * K v := by rw [integral_const_mul, hKint, mul_one]
  have hdiff : ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ ≤ 2 * B1 / L + Real.exp (-t) * B0 := by
    rw [e, ← integral_sub (hKi.const_mul _) hhi]
    have hbd : 2 * B1 / L + Real.exp (-t) * B0 = ∫ v : ℝ, (2 / L * (|v| * ‖K v‖) + Real.exp (-t) * ‖K v‖) := by
      rw [integral_add (hK1.const_mul _) (hKi.norm.const_mul _), integral_const_mul, integral_const_mul]; ring
    rw [hbd]
    refine norm_integral_le_of_norm_le ((hK1.const_mul _).add (hKi.norm.const_mul _)) (Eventually.of_forall fun v => ?_)
    rw [← sub_mul, norm_mul]
    have := hh_osc c hc1 (t + v / L) t
    have e2 : |t - (t + v / L)| = |v| / L := by rw [show t - (t + v / L) = -(v / L) by ring, abs_neg, abs_div, abs_of_pos hLp]
    rw [e2] at this
    have := mul_le_mul_of_nonneg_right this (norm_nonneg (K v))
    refine this.trans (le_of_eq ?_)
    ring
  have h3 : ‖hh c t‖ ≤ ‖hh c t - ∫ v : ℝ, hh c (t + v / L) * K v‖ + ‖∫ v : ℝ, hh c (t + v / L) * K v‖ := by
    have := norm_add_le (hh c t - ∫ v : ℝ, hh c (t + v / L) * K v) (∫ v : ℝ, hh c (t + v / L) * K v)
    rwa [sub_add_cancel] at this
  linarith

include hc1 hg hL in
theorem Mx_lim : Tendsto (fun x : ℝ => Mx c x / x) atTop (𝓝 0) := by
  have h := (hh_lim c hc1 g hg hL).comp Real.tendsto_log_atTop
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with x hx
  simp only [Function.comp]
  unfold hh
  rw [Real.exp_neg, Real.exp_log hx, Complex.ofReal_inv]; rfl

include hc1 hg hL in
theorem A_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, c k‖ / N) atTop (𝓝 0) := by
  have h := ((Mx_lim c hc1 g hg hL).comp tendsto_natCast_atTop_atTop (α := ℕ)).norm
  rw [norm_zero] at h
  refine h.congr fun N => ?_
  simp only [Function.comp]
  rw [norm_div, Complex.norm_real, Real.norm_natCast]
  unfold Mx
  rw [Nat.floor_natCast]

end taub
end PNTg

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real ArithmeticFunction.Moebius ArithmeticFunction.vonMangoldt

/-! ### Abel summation -/

lemma abelC (a : ℕ → ℂ) (g : ℕ → ℂ) (D : ℝ) (x : ℕ) : ∀ b, x < b → (∀ n, n ≤ b → ‖∑ k ∈ Icc 1 n, a k‖ ≤ D) →
    ‖∑ n ∈ Ioc x b, a n * g n‖ ≤ D * (‖g (x+1)‖ + ‖g b‖ + ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖) := by
  intro b hb hA
  set A : ℕ → ℂ := fun n => ∑ k ∈ Icc 1 n, a k with hAd
  have key : ∀ b, x < b → ∑ n ∈ Ioc x b, a n * g n = A b * g b - A x * g (x+1) - ∑ n ∈ Ioo x b, A n * (g (n+1) - g n) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo x (x+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty, Nat.Ioc_succ_singleton, sum_singleton]
      simp only [hAd]
      rw [sum_Icc_succ_top (by omega)]; ring
    | succ b hb ih =>
      have h1 : Ioc x (b+1) = insert (b+1) (Ioc x b) := by ext y; simp only [mem_Ioc, mem_insert]; omega
      have h2 : Ioo x (b+1) = insert b (Ioo x b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h1, sum_insert (by simp), h2, sum_insert (by simp), ih]
      have : A (b+1) = A b + a (b+1) := by simp only [hAd]; rw [sum_Icc_succ_top (by omega)]
      rw [this]; ring
  rw [key b hb]
  have t1 : ‖A b * g b‖ ≤ D * ‖g b‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA b le_rfl) (norm_nonneg _)
  have t2 : ‖A x * g (x+1)‖ ≤ D * ‖g (x+1)‖ := by rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hA x hb.le) (norm_nonneg _)
  have t3 : ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ ≤ D * ∑ n ∈ Ioo x b, ‖g (n+1) - g n‖ := by
    rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun n hn => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hA n (mem_Ioo.1 hn).2.le) (norm_nonneg _)
  calc _ ≤ ‖A b * g b‖ + ‖A x * g (x+1)‖ + ‖∑ n ∈ Ioo x b, A n * (g (n+1) - g n)‖ := (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ ≤ _ := by linarith

lemma inner_sumC (h : ℕ → ℂ) (N c : ℕ) (hc : 1 ≤ c) : ∑ n ∈ (Icc 1 N).filter (fun n => c ∣ n), h (n / c) = ∑ j ∈ Icc 1 (N / c), h j := by
  refine sum_nbij' (fun n => n / c) (fun j => c * j) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    obtain ⟨h1, h2⟩ := mem_filter.1 hn
    obtain ⟨h3, h4⟩ := mem_Icc.1 h1
    exact mem_Icc.2 ⟨Nat.div_pos (Nat.le_of_dvd h3 h2) hc, Nat.div_le_div_right h4⟩
  · intro j hj
    obtain ⟨h3, h4⟩ := mem_Icc.1 hj
    refine mem_filter.2 ⟨mem_Icc.2 ⟨Nat.mul_pos hc h3, ?_⟩, dvd_mul_right c j⟩
    rw [mul_comm]; exact (Nat.le_div_iff_mul_le hc).1 h4
  · intro n hn; exact Nat.mul_div_cancel' (mem_filter.1 hn).2
  · intro j _; exact Nat.mul_div_cancel_left j hc
  · intro n _; rfl

lemma inv_sqrt_sum (a : ℕ) : ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ 2 * Real.sqrt a := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [sum_Icc_succ_top (by omega)]
    have h0 : 0 ≤ Real.sqrt a := Real.sqrt_nonneg _
    have h1 : 0 < Real.sqrt ((a+1 : ℕ):ℝ) := Real.sqrt_pos.2 (by positivity)
    have e0 : Real.sqrt a ^ 2 = a := Real.sq_sqrt (by positivity)
    have e1 : Real.sqrt ((a+1 : ℕ):ℝ) ^ 2 = a + 1 := by rw [Real.sq_sqrt (by positivity)]; push_cast; ring
    have : 1 / Real.sqrt ((a+1 : ℕ):ℝ) ≤ 2 * Real.sqrt ((a+1 : ℕ):ℝ) - 2 * Real.sqrt a := by
      rw [div_le_iff₀ h1]
      nlinarith [sq_nonneg (Real.sqrt ((a+1 : ℕ):ℝ) - Real.sqrt a)]
    linarith

lemma log_le_sqrt (x : ℝ) (hx : 0 < x) : Real.log x ≤ 2 * Real.sqrt x := by
  have h := Real.log_le_sub_one_of_pos (Real.sqrt_pos.2 hx)
  have e : Real.log x = 2 * Real.log (Real.sqrt x) := by rw [Real.log_sqrt hx.le]; ring
  rw [e]; linarith

section chars
variable {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1)

private noncomputable def cχ (n : ℕ) : ℂ := χ n * (ArithmeticFunction.moebius n : ℂ)

omit [NeZero q] in
lemma chi_norm (n : ℕ) : ‖χ (n : ZMod q)‖ ≤ 1 := χ.norm_le_one _

lemma c_norm (n : ℕ) : ‖cχ χ n‖ ≤ 1 := by
  unfold cχ
  rw [norm_mul, Complex.norm_intCast]
  refine mul_le_one₀ (chi_norm χ n) (abs_nonneg _) ?_
  exact_mod_cast ArithmeticFunction.abs_moebius_le_one

include hχ in
lemma c_lim : Tendsto (fun N : ℕ => ‖∑ k ∈ Icc 1 N, cχ χ k‖ / N) atTop (𝓝 0) := by
  refine A_lim (cχ χ) (c_norm χ) (fun s => (DirichletCharacter.LFunction χ s)⁻¹) (fun s hs => ?_) (fun s hs => ?_)
  · exact ((DirichletCharacter.differentiable_LFunction hχ) s).continuousAt.inv₀ (DirichletCharacter.LFunction_ne_zero_of_one_le_re χ (Or.inl hχ) hs)
  · have h := DirichletCharacter.LSeries.mul_mu_eq_one χ hs
    show LSeries (cχ χ) s = (DirichletCharacter.LFunction χ s)⁻¹
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs]
    exact eq_inv_of_mul_eq_one_right h

include hχ in
lemma c_unif (ε : ℝ) (hε : 0 < ε) : ∀ᶠ N : ℕ in atTop, ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ ε * N := by
  obtain ⟨K, hK⟩ := ((c_lim χ hχ).eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  have h1 : Tendsto (fun N : ℕ => ε * (N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.const_mul_atTop hε
  filter_upwards [h1.eventually_ge_atTop (K:ℝ)] with N hN n hn
  have hnN : (n:ℝ) ≤ N := by exact_mod_cast hn
  by_cases h : n ≤ K
  · have h2 : (n:ℝ) ≤ K := by exact_mod_cast h
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => c_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Icc]; simp; linarith
  · have hn0 : (0:ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h2 := hK n (by omega)
    rw [div_lt_iff₀ hn0] at h2
    nlinarith

/-! ### character sums -/

lemma range_chi : ∑ m ∈ range q, χ (m : ZMod q) = ∑ x : ZMod q, χ x := by
  refine sum_nbij' (fun m => (m : ZMod q)) (fun x => x.val) ?_ ?_ ?_ ?_ ?_
  · intro m _; exact mem_univ _
  · intro x _; exact mem_range.2 (ZMod.val_lt x)
  · intro m hm; exact ZMod.val_cast_of_lt (mem_range.1 hm)
  · intro x _; exact ZMod.natCast_zmod_val x
  · intro m _; rfl

include hχ in
lemma period (a : ℕ) : ∑ m ∈ range (q * a), χ (m : ZMod q) = 0 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.mul_succ, sum_range_add, ih, zero_add]
    have : ∀ m ∈ range q, χ ((q * a + m : ℕ) : ZMod q) = χ (m : ZMod q) := by
      intro m _; push_cast; simp
    rw [sum_congr rfl this, range_chi, MulChar.sum_eq_zero_of_ne_one hχ]

include hχ in
lemma char_sum (K : ℕ) : ‖∑ m ∈ Icc 1 K, χ (m : ZMod q)‖ ≤ q + 1 := by
  have h1 : ∑ m ∈ range (K+1), χ (m : ZMod q) = ∑ m ∈ Icc 1 K, χ (m : ZMod q) + χ ((0:ℕ) : ZMod q) := by
    rw [sum_range_succ', range_eq_Ico, sum_Ico_add' (fun m : ℕ => χ (m : ZMod q)) 0 K 1]
    congr 1
  have h2 : ‖∑ m ∈ range (K+1), χ (m : ZMod q)‖ ≤ q := by
    have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
    have hle : q * ((K+1) / q) ≤ K + 1 := Nat.mul_div_le _ _
    rw [← sum_range_add_sum_Ico _ hle, period χ hχ, zero_add]
    refine (norm_sum_le _ _).trans ((sum_le_sum fun k _ => chi_norm χ k).trans ?_)
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, mul_one]
    have := Nat.mod_lt (K+1) hq
    have h3 := Nat.div_add_mod (K+1) q
    exact_mod_cast (by omega : K + 1 - q * ((K+1) / q) ≤ q)
  have h3 : ∑ m ∈ Icc 1 K, χ (m : ZMod q) = ∑ m ∈ range (K+1), χ (m : ZMod q) - χ ((0:ℕ) : ZMod q) := by rw [h1]; ring
  rw [h3]
  refine (norm_sub_le _ _).trans ?_
  have := chi_norm χ 0
  linarith

private noncomputable def Bc (K : ℕ) : ℂ := ∑ m ∈ Icc 1 K, χ (m : ZMod q) * (Real.log m : ℂ)
private noncomputable def Wl (K : ℕ) : ℝ := ∑ m ∈ Icc 1 K, Real.log m

lemma Wl_mono : Monotone Wl := by
  intro a b hab
  exact sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hab) fun m _ _ => Real.log_natCast_nonneg m

lemma Wl_le (K : ℕ) : Wl K ≤ (K:ℝ) ^ 2 := by
  unfold Wl
  have : ∀ m ∈ Icc 1 K, Real.log m ≤ K := by
    intro m hm
    obtain ⟨h1, h2⟩ := mem_Icc.1 hm
    have h3 : (m:ℝ) ≤ K := by exact_mod_cast h2
    have := Real.log_le_sub_one_of_pos (show (0:ℝ) < m by exact_mod_cast h1)
    linarith
  refine (sum_le_sum this).trans ?_
  rw [sum_const, Nat.card_Icc, nsmul_eq_mul, Nat.add_sub_cancel]; nlinarith

lemma Bc_le_W (K : ℕ) : ‖Bc χ K‖ ≤ Wl K := by
  unfold Bc Wl
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

lemma Bc_diff (u v : ℕ) (huv : u ≤ v) : ‖Bc χ u - Bc χ v‖ ≤ Wl v - Wl u := by
  have hs : Icc 1 v = Icc 1 u ∪ Ioc u v := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
  have hd : Disjoint (Icc 1 u) (Ioc u v) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have e1 : Bc χ v = Bc χ u + ∑ m ∈ Ioc u v, χ (m : ZMod q) * (Real.log m : ℂ) := by unfold Bc; rw [hs, sum_union hd]
  have e2 : Wl v = Wl u + ∑ m ∈ Ioc u v, Real.log m := by unfold Wl; rw [hs, sum_union hd]
  rw [e1, e2, sub_add_cancel_left, norm_neg, add_sub_cancel_left]
  refine (norm_sum_le _ _).trans (sum_le_sum fun m _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg m)]
  exact mul_le_of_le_one_left (Real.log_natCast_nonneg m) (chi_norm χ m)

include hχ in
lemma Bc_log (K : ℕ) (hK : 1 ≤ K) : ‖Bc χ K‖ ≤ (q + 1) * (2 * Real.log K) := by
  have h := abelC (fun m => χ (m : ZMod q)) (fun m => (Real.log m : ℂ)) (q+1) 0 K hK (fun n _ => char_sum χ hχ n)
  have e : Ioc 0 K = Icc 1 K := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e] at h
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have hv : ∀ b, 0 < b → ∑ n ∈ Ioo 0 b, ‖((Real.log ((n+1 : ℕ):ℝ) : ℝ) : ℂ) - ((Real.log (n:ℝ) : ℝ) : ℂ)‖ ≤ Real.log b := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo 0 1 = (∅ : Finset ℕ) := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo 0 (b+1) = insert b (Ioo 0 b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have hb0 : (0:ℝ) < b := by exact_mod_cast hb
      have hm : Real.log b ≤ Real.log ((b+1 : ℕ):ℝ) := Real.log_le_log hb0 (by push_cast; linarith)
      rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
      linarith
  have h3 := hv K hK
  have h4 : ‖((Real.log ((0 + 1 : ℕ):ℝ) : ℝ) : ℂ)‖ = 0 := by simp
  have h5 : ‖((Real.log (K:ℝ) : ℝ) : ℂ)‖ = Real.log K := by rw [Complex.norm_real, Real.norm_of_nonneg (Real.log_natCast_nonneg K)]
  rw [h4, h5]
  linarith

/-! ### `ψ(x, χ) = o(x)` -/

private noncomputable def Ps (N : ℕ) : ℂ := ∑ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)

omit [NeZero q] in
lemma Ps_eq (N : ℕ) : Ps χ N = ∑ d ∈ Icc 1 N, cχ χ d * Bc χ (N / d) := by
  have h1 : ∀ n ∈ Icc 1 N, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ∑ d ∈ Icc 1 N, if d ∣ n then cχ χ d * (χ ((n / d : ℕ) : ZMod q) * (Real.log ((n / d : ℕ):ℝ) : ℂ)) else 0 := by
    intro n hn
    obtain ⟨n1, n2⟩ := mem_Icc.1 hn
    have h : (ArithmeticFunction.vonMangoldt n : ℝ) = (((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) * ArithmeticFunction.log) n := by
      rw [ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun a b => ((ArithmeticFunction.moebius : ArithmeticFunction ℤ) : ArithmeticFunction ℝ) a * ArithmeticFunction.log b)] at h
    have hset : (Icc 1 N).filter (fun d => d ∣ n) = n.divisors := by
      ext d
      simp only [mem_filter, mem_Icc, Nat.mem_divisors]
      constructor
      · rintro ⟨_, h⟩; exact ⟨h, by omega⟩
      · rintro ⟨h, _⟩
        exact ⟨⟨Nat.pos_of_dvd_of_pos h n1, (Nat.le_of_dvd n1 h).trans n2⟩, h⟩
    rw [← sum_filter, hset, h]
    push_cast
    rw [mul_sum]
    refine sum_congr rfl fun d hd => ?_
    have hdn := (Nat.mem_divisors.1 hd).1
    have e : χ (n : ZMod q) = χ (d : ZMod q) * χ ((n / d : ℕ) : ZMod q) := by
      rw [← map_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hdn]
    rw [e]
    unfold cχ
    rw [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply]
    push_cast
    ring
  unfold Ps
  rw [sum_congr rfl h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  have h2 := inner_sumC (fun k => cχ χ d * (χ (k : ZMod q) * (Real.log (k:ℝ) : ℂ))) N d (mem_Icc.1 hd).1
  rw [sum_filter] at h2
  rw [h2, ← mul_sum]; rfl

lemma tail_bd (N a : ℕ) (ha : 1 ≤ a) (haN : a < N) (D : ℝ) (hD : 0 ≤ D) (hA : ∀ n, n ≤ N → ‖∑ k ∈ Icc 1 n, cχ χ k‖ ≤ D) :
    ‖∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d)‖ ≤ D * (3 * Wl (N / a)) := by
  refine (abelC (cχ χ) (fun d => Bc χ (N / d)) D a N haN hA).trans (mul_le_mul_of_nonneg_left ?_ hD)
  have m1 : N / (a+1) ≤ N / a := Nat.div_le_div_left (by omega) (by omega)
  have m2 : N / N ≤ N / a := Nat.div_le_div_left haN.le (by omega)
  have e1 := (Bc_le_W χ (N / (a+1))).trans (Wl_mono m1)
  have e2 := (Bc_le_W χ (N / N)).trans (Wl_mono m2)
  have hv : ∀ b, a < b → ∑ d ∈ Ioo a b, ‖Bc χ (N / (d+1)) - Bc χ (N / d)‖ ≤ Wl (N / (a+1)) - Wl (N / b) := by
    intro b hb
    induction b, hb using Nat.le_induction with
    | base =>
      have : Ioo a (a+1) = ∅ := by ext y; simp only [mem_Ioo, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ b hb ih =>
      have h2 : Ioo a (b+1) = insert b (Ioo a b) := by ext y; simp only [mem_Ioo, mem_insert]; omega
      rw [h2, sum_insert (by simp)]
      have := Bc_diff χ (N / (b+1)) (N / b) (Nat.div_le_div_left (by omega) (by omega))
      linarith
  have e3 := hv N haN
  have e4 : 0 ≤ Wl (N / N) := sum_nonneg fun m _ => Real.log_natCast_nonneg m
  have e5 := Wl_mono m1
  linarith

include hχ in
lemma head_bd (N a : ℕ) (haN : a ≤ N) : ‖∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (8 * (Real.sqrt N * Real.sqrt a)) := by
  have hterm : ∀ d ∈ Icc 1 a, ‖cχ χ d * Bc χ (N / d)‖ ≤ (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) := by
    intro d hd
    obtain ⟨d1, d2⟩ := mem_Icc.1 hd
    have hd0 : (0:ℝ) < d := by exact_mod_cast d1
    have hN0 : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    have hk : 1 ≤ N / d := Nat.div_pos (by omega) d1
    have hk0 : (0:ℝ) < ((N / d : ℕ):ℝ) := by exact_mod_cast hk
    rw [norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (c_norm χ d)).trans ((Bc_log χ hχ _ hk).trans ?_)
    have h1 : Real.log ((N / d : ℕ):ℝ) ≤ Real.log ((N:ℝ) / d) := Real.log_le_log hk0 Nat.cast_div_le
    have h2 := log_le_sqrt ((N:ℝ) / d) (by positivity)
    rw [Real.sqrt_div hN0.le] at h2
    have h3 : (q+1) * (4 * Real.sqrt N) * (1 / Real.sqrt d) = ((q:ℝ)+1) * (2 * (2 * (Real.sqrt N / Real.sqrt d))) := by ring
    rw [h3]
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  refine (norm_sum_le _ _).trans ((sum_le_sum hterm).trans ?_)
  rw [← mul_sum]
  calc (q+1) * (4 * Real.sqrt N) * ∑ d ∈ Icc 1 a, 1 / Real.sqrt d ≤ (q+1) * (4 * Real.sqrt N) * (2 * Real.sqrt a) := mul_le_mul_of_nonneg_left (inv_sqrt_sum a) (by positivity)
    _ = _ := by ring

include hχ in
lemma Ps_lim : Tendsto (fun N : ℕ => ‖Ps χ N‖ / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  -- choose K with 8(q+1)/√K < ε/4
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((32 * ((q:ℝ)+1) / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hK2 : 2 < K := by exact_mod_cast hK2r
  have hKr : (0:ℝ) < K := by linarith
  have hKs : 32 * ((q:ℝ)+1) / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  set η : ℝ := ε / (4 * (3 * (2 * K) ^ 2)) with hη
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := ((c_unif χ hχ η hη0).and (eventually_ge_atTop (2 * K + 2))).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  set a := N / K with ha
  have ha1 : 1 ≤ a := Nat.div_pos (by omega) (by omega)
  have haN : a < N := Nat.div_lt_self (by omega) (by omega)
  have ha2 : (a:ℝ) ≤ N / K := Nat.cast_div_le
  have hdiv : N / a ≤ 2 * K := by
    have h := Nat.lt_div_mul_add (a := N) (b := K) (by omega)
    rw [← ha] at h
    refine Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by omega)).2 ?_)
    nlinarith
  have hsplit : Ps χ N = ∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d) + ∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d) := by
    rw [Ps_eq]
    have : Icc 1 N = Icc 1 a ∪ Ioc a N := by ext k; simp only [mem_Icc, mem_union, mem_Ioc]; omega
    rw [this, sum_union]
    rw [Finset.disjoint_left]
    intro k h1 h2
    have := mem_Icc.1 h1
    have := mem_Ioc.1 h2
    omega
  have hh := head_bd χ hχ N a haN.le
  have ht := tail_bd χ N a ha1 haN (η * N) (by positivity) h1
  have b1 : ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ε / 4 * N := by
    have h3 : Real.sqrt a ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt a ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt a ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc ((q:ℝ)+1) * (8 * (Real.sqrt N * Real.sqrt a)) ≤ ((q:ℝ)+1) * (8 * (N / Real.sqrt K)) := by gcongr
      _ = 32 * ((q:ℝ)+1) * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : η * N * (3 * Wl (N / a)) ≤ ε / 4 * N := by
    have h3 : Wl (N / a) ≤ (2 * (K:ℝ)) ^ 2 := by
      refine (Wl_mono hdiv).trans ((Wl_le _).trans (le_of_eq ?_))
      push_cast; ring
    calc η * N * (3 * Wl (N / a)) ≤ η * N * (3 * (2 * (K:ℝ)) ^ 2) := by gcongr
      _ = ε / 4 * N := by rw [hη]; field_simp
  rw [dist_zero_right, norm_div, norm_norm, Real.norm_natCast, div_lt_iff₀ hNr, hsplit]
  have := norm_add_le (∑ d ∈ Icc 1 a, cχ χ d * Bc χ (N / d)) (∑ d ∈ Ioc a N, cχ χ d * Bc χ (N / d))
  have : 0 < ε * N := by positivity
  linarith

/-! ### primes -/

private noncomputable def Tp (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ)
private noncomputable def Np (N : ℕ) : ℂ := ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q)

lemma Ps_Tp (N : ℕ) : ‖Ps χ N - Tp χ N‖ ≤ Chebyshev.psi N - Chebyshev.theta N := by
  rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
  have e : Ps χ N - Tp χ N = ∑ n ∈ (Icc 1 N).filter (fun n => ¬ n.Prime), χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    unfold Ps Tp
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime]
    have : ∑ n ∈ (Icc 1 N).filter Nat.Prime, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * (Real.log p : ℂ) :=
      sum_congr rfl fun p hp => by rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.1 hp).2]
    rw [this]; ring
  have hs : Ioc 0 N = Icc 1 N := by ext k; simp only [mem_Icc, mem_Ioc]; omega
  rw [e, hs]
  refine (norm_sum_le _ _).trans (sum_le_sum fun n _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
  exact mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg (chi_norm χ n)

include hχ in
lemma Tp_lim : Tendsto (fun N : ℕ => ‖Tp χ N‖ / N) atTop (𝓝 0) := by
  obtain ⟨C, hC⟩ := Chebyshev.psi_sub_theta_le_mul_sqrt
  have hb : Tendsto (fun N : ℕ => C * (1 / Real.sqrt N)) atTop (𝓝 (C * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)).const_mul C
  have h := (Ps_lim χ hχ).add hb
  rw [mul_zero, add_zero] at h
  refine squeeze_zero' (Eventually.of_forall fun N => by positivity) ?_ h
  filter_upwards [eventually_gt_atTop 0] with N hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  have hs : 0 < Real.sqrt N := Real.sqrt_pos.2 hN0
  have h1 := (Ps_Tp χ N).trans (hC N)
  have h2 : ‖Tp χ N‖ ≤ ‖Ps χ N‖ + C * Real.sqrt N := by
    have := norm_sub_norm_le (Tp χ N) (Ps χ N)
    rw [norm_sub_rev] at this
    linarith
  have e : C * (1 / Real.sqrt N) = C * Real.sqrt N / N := by
    have := Real.mul_self_sqrt hN0.le
    rw [mul_one_div, div_eq_div_iff hs.ne' hN0.ne']
    rw [mul_assoc, this]
  rw [e, ← add_div]
  exact div_le_div_of_nonneg_right h2 hN0.le

end chars

private noncomputable def pc (N : ℕ) : ℝ := (((Icc 1 N).filter Nat.Prime).card : ℝ)

lemma pc_eq (N : ℕ) : pc N = Nat.primeCounting N := by
  unfold pc
  rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 2
  ext p
  simp only [mem_filter, mem_Icc, mem_range]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨by omega, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨⟨h2.one_lt.le, by omega⟩, h2⟩

lemma pc_small : Tendsto (fun N : ℕ => pc N / N) atTop (𝓝 0) := by
  have h1 := (Chebyshev.eventually_primeCounting_le one_pos)
  have h2 : Tendsto (fun N : ℕ => (Real.log 4 + 1) * (1 / Real.log N)) atTop (𝓝 ((Real.log 4 + 1) * 0)) :=
    (tendsto_const_nhds.div_atTop (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)).const_mul _
  rw [mul_zero] at h2
  refine squeeze_zero' (Eventually.of_forall fun N => by unfold pc; positivity) ?_ h2
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually h1, eventually_gt_atTop 0] with N h3 hN
  have hN0 : (0:ℝ) < N := by exact_mod_cast hN
  rw [Nat.floor_natCast] at h3
  rw [pc_eq, div_le_iff₀ hN0]
  refine h3.trans (le_of_eq (by ring))

lemma pc_big : ∀ᶠ N : ℕ in atTop, (N:ℝ) / 2 ≤ pc N * Real.log N := by
  have h1 : Tendsto (fun N : ℕ => Real.log ((N:ℝ) + 1) / ((N:ℝ) + 1)) atTop (𝓝 0) := by
    have := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    exact this.comp (tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  filter_upwards [h1.eventually (gt_mem_nhds (show (0:ℝ) < 1/20 by norm_num)), eventually_ge_atTop 1] with N h2 hN
  have hN1 : (1:ℝ) ≤ N := by exact_mod_cast hN
  rw [div_lt_iff₀ (by linarith)] at h2
  have h3 := (Chebyshev.psi_ge N).trans (Chebyshev.psi_le_primeCounting_mul_log N)
  rw [← pc_eq] at h3
  have := Real.log_two_gt_d9
  nlinarith

lemma Q_lim : Tendsto (fun N : ℕ => (∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p)) / N) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop']
  intro ε hε
  obtain ⟨K, hK'⟩ := exists_nat_gt (max ((16 / ε) ^ 2) 2)
  have hK := lt_of_le_of_lt (le_max_left _ _) hK'
  have hK2r := lt_of_le_of_lt (le_max_right _ _) hK'
  have hKr : (0:ℝ) < K := by linarith
  have hK0 : 0 < K := by exact_mod_cast hKr
  have hKs : 16 / ε < Real.sqrt K := Real.lt_sqrt_of_sq_lt hK
  have hsK : 0 < Real.sqrt K := Real.sqrt_pos.2 hKr
  have hlK : 0 < Real.log K := Real.log_pos (by linarith)
  obtain ⟨N0, hN0⟩ := ((pc_small.eventually (gt_mem_nhds (show 0 < ε / (4 * Real.log K) by positivity))).and (eventually_ge_atTop 1)).exists_forall_of_atTop
  refine ⟨N0 + 1, fun N hN => ?_⟩
  obtain ⟨h1, h2⟩ := hN0 N (by omega)
  have hNr : (0:ℝ) < N := by exact_mod_cast (by omega : 0 < N)
  rw [div_lt_iff₀ hNr] at h1
  have hterm0 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, 0 ≤ Real.log N - Real.log p := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    exact sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
  have hterm : ∀ p ∈ (Icc 1 N).filter Nat.Prime, Real.log N - Real.log p ≤ (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) + Real.log K := by
    intro p hp
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have hp0 : (0:ℝ) < p := by exact_mod_cast p1
    rw [← Real.log_div hNr.ne' hp0.ne']
    split_ifs with h
    · have := log_le_sqrt ((N:ℝ) / p) (by positivity)
      rw [Real.sqrt_div hNr.le] at this
      have e : 2 * Real.sqrt N * (1 / Real.sqrt p) = 2 * (Real.sqrt N / Real.sqrt p) := by ring
      rw [e]; linarith
    · rw [zero_add]
      refine Real.log_le_log (by positivity) ?_
      rw [div_le_iff₀ hp0]
      have h3 : N < K * p := by
        have := Nat.lt_of_not_le h
        rw [Nat.div_lt_iff_lt_mul hK0] at this
        rw [mul_comm]; exact this
      exact_mod_cast h3.le
  have hsum : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) ≤ 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) + pc N * Real.log K := by
    refine (sum_le_sum hterm).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul]
    refine add_le_add ?_ le_rfl
    have hsub : ∑ p ∈ (Icc 1 N).filter Nat.Prime, (if p ≤ N / K then 2 * Real.sqrt N * (1 / Real.sqrt p) else 0) ≤ ∑ p ∈ Icc 1 (N / K), 2 * Real.sqrt N * (1 / Real.sqrt p) := by
      rw [← sum_filter]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro p hp
      obtain ⟨h3, h4⟩ := mem_filter.1 hp
      exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h3).1).1, h4⟩
    refine hsub.trans ?_
    rw [← mul_sum]
    calc 2 * Real.sqrt N * ∑ d ∈ Icc 1 (N / K), 1 / Real.sqrt d ≤ 2 * Real.sqrt N * (2 * Real.sqrt ((N / K : ℕ):ℝ)) := mul_le_mul_of_nonneg_left (inv_sqrt_sum _) (by positivity)
      _ = _ := by ring
  have b1 : 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ ε / 4 * N := by
    have ha2 : ((N / K : ℕ):ℝ) ≤ N / K := Nat.cast_div_le
    have h3 : Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N / Real.sqrt K := by rw [← Real.sqrt_div hNr.le]; exact Real.sqrt_le_sqrt ha2
    have h4 : Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ N / Real.sqrt K := by
      calc Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ) ≤ Real.sqrt N * (Real.sqrt N / Real.sqrt K) := mul_le_mul_of_nonneg_left h3 (Real.sqrt_nonneg _)
        _ = N / Real.sqrt K := by rw [← mul_div_assoc, Real.mul_self_sqrt hNr.le]
    rw [div_lt_iff₀ hε] at hKs
    calc 4 * (Real.sqrt N * Real.sqrt ((N / K : ℕ):ℝ)) ≤ 4 * (N / Real.sqrt K) := by gcongr
      _ = 16 * N / (4 * Real.sqrt K) := by field_simp; norm_num
      _ ≤ (Real.sqrt K * ε) * N / (4 * Real.sqrt K) := by gcongr
      _ = ε / 4 * N := by field_simp
  have b2 : pc N * Real.log K ≤ ε / 4 * N := by
    have := mul_le_mul_of_nonneg_right h1.le hlK.le
    refine this.trans (le_of_eq ?_)
    field_simp
  rw [dist_zero_right, norm_div, Real.norm_natCast, Real.norm_of_nonneg (sum_nonneg hterm0), div_lt_iff₀ hNr]
  have : 0 < ε * N := by positivity
  linarith

lemma Np_lim {q : ℕ} [NeZero q] (χ : DirichletCharacter ℂ q) (hχ : χ ≠ 1) : Tendsto (fun N : ℕ => Np χ N / pc N) atTop (𝓝 0) := by
  have h := ((Tp_lim χ hχ).add Q_lim).const_mul 2
  rw [add_zero, mul_zero] at h
  refine squeeze_zero_norm' ?_ h
  filter_upwards [pc_big, eventually_ge_atTop 2] with N h1 hN
  have hN2 : (2:ℝ) ≤ N := by exact_mod_cast hN
  have hNr : (0:ℝ) < N := by linarith
  have hl : 0 < Real.log N := Real.log_pos (by linarith)
  have hpc : 0 < pc N := by
    by_contra hc
    have := mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hc) hl.le
    linarith
  have e : (Real.log N : ℂ) * Np χ N = Tp χ N + ∑ p ∈ (Icc 1 N).filter Nat.Prime, χ (p : ZMod q) * ((Real.log N - Real.log p : ℝ) : ℂ) := by
    unfold Np Tp
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun p _ => ?_
    push_cast; ring
  have h2 : Real.log N * ‖Np χ N‖ ≤ ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) := by
    have e2 : Real.log N * ‖Np χ N‖ = ‖(Real.log N : ℂ) * Np χ N‖ := by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hl.le]
    rw [e2, e]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ((norm_sum_le _ _).trans (sum_le_sum fun p hp => ?_)))
    obtain ⟨p1, p2⟩ := mem_Icc.1 (mem_filter.1 hp).1
    have h3 : 0 ≤ Real.log N - Real.log p := sub_nonneg.2 (Real.log_le_log (by exact_mod_cast p1) (by exact_mod_cast p2))
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h3]
    exact mul_le_of_le_one_left h3 (chi_norm χ p)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hpc.le, div_le_iff₀ hpc, ← add_div]
  set R := ‖Tp χ N‖ + ∑ p ∈ (Icc 1 N).filter Nat.Prime, (Real.log N - Real.log p) with hR
  have hR0 : 0 ≤ R := le_trans (mul_nonneg hl.le (norm_nonneg _)) h2
  have h4 : R ≤ 2 * (R / N) * (pc N * Real.log N) := by
    calc R = 2 * (R / N) * (N / 2) := by field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left h1 (by positivity)
  have h5 : Real.log N * ‖Np χ N‖ ≤ Real.log N * (2 * (R / N) * pc N) := by
    refine h2.trans (h4.trans (le_of_eq (by ring)))
  exact le_of_mul_le_mul_left h5 hl

/-- the prime number theorem in arithmetic progressions, relative form -/
theorem pnt_ap (q a : ℕ) [NeZero q] (ha : Nat.Coprime a q) :
    Tendsto (fun N : ℕ => (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℝ) / pc N) atTop (𝓝 (1 / (q.totient : ℝ))) := by
  classical
  have hu : IsUnit (a : ZMod q) := (ZMod.isUnit_iff_coprime a q).2 ha
  have hphi : (0:ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (Nat.pos_of_ne_zero (NeZero.ne q))
  have hphiC : (q.totient : ℂ) ≠ 0 := by exact_mod_cast hphi.ne'
  have e : ∀ N : ℕ, (((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card : ℂ) = (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * Np χ N := by
    intro N
    unfold Np
    simp only [mul_sum]
    rw [sum_comm]
    have h1 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ∑ χ : DirichletCharacter ℂ q, 1 / (q.totient : ℂ) * (χ (a : ZMod q)⁻¹ * χ (p : ZMod q)) = if (p : ZMod q) = a then 1 else 0 := by
      intro p _
      rw [← mul_sum, DirichletCharacter.sum_char_inv_mul_char_eq ℂ hu]
      by_cases h : (p : ZMod q) = a
      · rw [if_pos h.symm, if_pos h]; field_simp
      · rw [if_neg (fun h' => h h'.symm), if_neg h, mul_zero]
    rw [sum_congr rfl h1, sum_boole, filter_filter]
  have hone : Tendsto (fun N : ℕ => Np (1 : DirichletCharacter ℂ q) N / pc N) atTop (𝓝 1) := by
    have hpctop : Tendsto pc atTop atTop := by
      have h2 := Nat.tendsto_primeCounting
      refine (tendsto_natCast_atTop_atTop (R := ℝ) |>.comp h2).congr fun N => (pc_eq N).symm
    have hb : Tendsto (fun N : ℕ => ((q:ℝ) + 1) / pc N) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hpctop
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hb
    filter_upwards [hpctop.eventually_gt_atTop 0] with N hN
    have hNC : (pc N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    rw [div_sub_one hNC, norm_div, Complex.norm_real, Real.norm_of_nonneg hN.le]
    refine div_le_div_of_nonneg_right ?_ hN.le
    have e2 : Np (1 : DirichletCharacter ℂ q) N - (pc N : ℂ) = ∑ p ∈ (Icc 1 N).filter Nat.Prime, ((1 : DirichletCharacter ℂ q) (p : ZMod q) - 1) := by
      unfold Np pc
      rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one]; push_cast; rfl
    rw [e2]
    have h3 : ∀ p ∈ (Icc 1 N).filter Nat.Prime, ‖(1 : DirichletCharacter ℂ q) (p : ZMod q) - 1‖ ≤ if p ≤ q then 1 else 0 := by
      intro p hp
      have hpp := (mem_filter.1 hp).2
      by_cases hc : Nat.Coprime p q
      · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime p q).2 hc), sub_self, norm_zero]
        split_ifs <;> norm_num
      · have hdvd : p ∣ q := by
          by_contra h
          exact hc ((Nat.Prime.coprime_iff_not_dvd hpp).2 h)
        rw [if_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne q)) hdvd), MulChar.map_nonunit _ (fun h => hc ((ZMod.isUnit_iff_coprime p q).1 h))]
        norm_num
    refine (norm_sum_le _ _).trans ((sum_le_sum h3).trans ?_)
    rw [sum_boole]
    have : (((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card ≤ q := by
      have hsub : ((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q) ⊆ Icc 1 q := by
        intro p hp
        obtain ⟨h1, h2⟩ := mem_filter.1 hp
        exact mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 h1).1).1, h2⟩
      have := card_le_card hsub
      rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
    have : ((((Icc 1 N).filter Nat.Prime).filter (fun p => p ≤ q)).card : ℝ) ≤ q := by exact_mod_cast this
    linarith
  have hall : Tendsto (fun N : ℕ => (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N)) atTop
      (𝓝 ((1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0))) := by
    refine Tendsto.const_mul _ (tendsto_finsetSum _ fun χ _ => Tendsto.const_mul _ ?_)
    by_cases h : χ = 1
    · rw [if_pos h, h]; exact hone
    · rw [if_neg h]; exact Np_lim χ h
  have hval : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (if χ = 1 then 1 else 0) = ((1 / (q.totient : ℝ) : ℝ) : ℂ) := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [sum_ite_eq', if_pos (mem_univ _)]
    have hu' : IsUnit (a : ZMod q)⁻¹ := by
      rw [isUnit_iff_exists_inv]
      exact ⟨(a : ZMod q), ZMod.inv_mul_of_unit _ hu⟩
    rw [MulChar.one_apply hu']
    push_cast; ring
  rw [hval] at hall
  have hre := (Complex.continuous_re.tendsto _).comp hall
  rw [Complex.ofReal_re] at hre
  refine hre.congr fun N => ?_
  simp only [Function.comp]
  have e3 : (1 / (q.totient : ℂ)) * ∑ χ : DirichletCharacter ℂ q, χ (a : ZMod q)⁻¹ * (Np χ N / pc N) =
      ((((Icc 1 N).filter (fun p : ℕ => p.Prime ∧ (p : ZMod q) = a)).card / pc N : ℝ) : ℂ) := by
    rw [Complex.ofReal_div, Complex.ofReal_natCast, e N, mul_div_assoc, sum_div]
    congr 1
    exact sum_congr rfl fun χ _ => by rw [mul_div_assoc]
  rw [e3, Complex.ofReal_re]

end PNTg

namespace AbelianSupport
open Finset Filter PNTg
open scoped Topology
noncomputable section

private def primes (x : ℕ) := (Icc 1 x).filter Nat.Prime
lemma mem {p x : ℕ} : p ∈ primes x ↔ p.Prime ∧ p ≤ x := by
  simp only [primes, mem_filter, mem_Icc]
  exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.one_lt.le,h.2⟩,h.1⟩⟩

private def shift (b : Bool) (p : ℕ) := if b then p-1 else p+1
open Classical in
private def screened (b : Bool) (m : ℕ) (s : Finset ℕ) (x : ℕ) :=
  (primes x).filter fun p => m ∣ shift b p ∧ ∀ r ∈ s, ¬r ∣ shift b p

lemma screen_zero (m : ℕ) (hm : 0 < m) (b : Bool) :
    Tendsto (fun x => ((screened b m ∅ x).card : ℝ) / pc x) atTop
      (𝓝 (1 / (m.totient : ℝ))) := by
  have : NeZero m := ⟨hm.ne'⟩
  let a := if b then 1 else m-1
  have he : (a : ZMod m) = if b then 1 else -1 := by
    cases b <;> simp [a, Nat.cast_sub hm]
  have ha : a.Coprime m := by
    rw [← ZMod.isUnit_iff_coprime, he]
    cases b <;> simp
  refine (pnt_ap m a ha).congr fun x => ?_
  have hset : screened b m ∅ x =
      (Icc 1 x).filter (fun p : ℕ => p.Prime ∧ (p : ZMod m) = a) := by
    ext p
    simp only [screened, primes, mem_filter, mem_Icc, notMem_empty, false_implies,
      implies_true, and_true, and_assoc, he]
    refine and_congr_right fun hp => and_congr_right fun _ => and_congr_right fun _ => ?_
    rw [← ZMod.natCast_eq_zero_iff]
    cases b <;> simp [shift, Nat.cast_sub hp, sub_eq_zero, eq_neg_iff_add_eq_zero]
  rw [hset]

private def loss (s : Finset ℕ) : ℝ := ∏ r ∈ s, (1 - 1 / (r.totient : ℝ))

lemma screen_density (s : Finset ℕ) (b : Bool) (hs : ∀ r ∈ s, Nat.Prime r)
    (m : ℕ) (hm : 0 < m) (hc : ∀ r ∈ s, ¬ r ∣ m) :
    Tendsto (fun x => ((screened b m s x).card : ℝ) / pc x) atTop
      (𝓝 (loss s / m.totient)) := by
  classical
  induction s using Finset.induction_on generalizing m with
  | empty => simpa [loss] using screen_zero m hm b
  | @insert r s hr ih =>
    rw [forall_mem_insert] at hs hc
    have cp := hs.1.coprime_iff_not_dvd.mpr hc.1
    have cm : ∀ t ∈ s, ¬ t ∣ r*m := by
      intro t ht
      rw [(hs.2 t ht).dvd_mul]
      exact not_or.mpr ⟨fun d => hr (((hs.1.dvd_iff_eq (hs.2 t ht).ne_one).mp d).symm ▸ ht), hc.2 t ht⟩
    have h := (ih hs.2 m hm hc.2).sub (ih hs.2 (r*m) (Nat.mul_pos hs.1.pos hm) cm)
    rw [Nat.totient_mul cp, Nat.cast_mul, ← div_div] at h
    have hval : loss s / (m.totient : ℝ) - loss s / (r.totient : ℝ) / m.totient =
        loss (insert r s) / m.totient := by
      unfold loss
      rw [← sub_div, prod_insert hr]
      ring
    rw [hval] at h
    refine h.congr fun x => ?_
    have fact (u : ℕ) : r*m ∣ u ↔ r ∣ u ∧ m ∣ u :=
      ⟨fun h => ⟨dvd_of_mul_right_dvd h,dvd_of_mul_left_dvd h⟩,
        fun h => cp.mul_dvd_of_dvd_of_dvd h.1 h.2⟩
    have hset : screened b m (insert r s) x = screened b m s x \ screened b (r*m) s x := by
      ext p
      rw [Finset.mem_sdiff]
      simp only [screened, mem_filter, forall_mem_insert, fact]
      tauto
    have hsub : screened b (r*m) s x ⊆ screened b m s x := by
      intro p hp
      simp only [screened, mem_filter, fact] at hp ⊢
      exact ⟨hp.1,hp.2.1.2,hp.2.2⟩
    rw [hset, card_sdiff_of_subset hsub, Nat.cast_sub (card_le_card hsub), sub_div]

lemma tiny_loss (K : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r ∧ K < r) ∧ loss s < δ := by
  let f := Set.indicator {p : ℕ | p.Prime} (fun p => (1:ℝ)/p)
  have hn (p : ℕ) : 0 ≤ f p := Set.indicator_nonneg (fun _ _ => by positivity) _
  have ht := (not_summable_iff_tendsto_nat_atTop_of_nonneg hn).mp not_summable_one_div_on_primes
  obtain ⟨n, hb, hkn⟩ := ((ht.eventually_gt_atTop (1/δ + ∑ p ∈ range (K+1), f p)).and
    (eventually_ge_atTop (K+1))).exists
  let t := range n \ range (K+1)
  let s := t.filter Nat.Prime
  have hs : ∀ r ∈ s, Nat.Prime r ∧ K < r := by
    intro r hr
    obtain ⟨ht, hp⟩ := Finset.mem_filter.mp hr
    have hu := Finset.mem_sdiff.mp ht
    exact ⟨hp, Nat.lt_of_not_ge (fun h => hu.2 (Finset.mem_range.mpr (by omega)))⟩
  have hmass : 1/δ < ∑ r ∈ s, (1:ℝ)/r := by
    rw [show (∑ r ∈ s, (1:ℝ)/r) = ∑ r ∈ t, f r by
      simp [s, sum_filter, f, Set.indicator]
      refine sum_congr rfl fun r _ => ?_
      by_cases h : r.Prime <;> simp [h]]
    unfold t
    rw [sum_sdiff_eq_sub (range_mono hkn)]
    linarith
  refine ⟨s, hs, ?_⟩
  suffices hh : loss s * (1 + ∑ r ∈ s, (1:ℝ)/r) ≤ 1 by
    have hh' : 1 < (∑ r ∈ s, (1:ℝ)/r) * δ := (div_lt_iff₀ hd).mp hmass
    by_contra! h
    have hv : 0 < ∑ r ∈ s, (1:ℝ)/r := (by positivity : 0 < 1 / δ).trans hmass
    nlinarith [mul_le_mul_of_nonneg_right h hv.le]
  clear hmass
  clear_value s
  induction s using Finset.induction_on with
  | empty => simp [loss]
  | @insert p u hp ih =>
    rw [forall_mem_insert] at hs
    have hprime := hs.1.1
    have hpos : (1:ℝ) ≤ p.totient := by exact_mod_cast Nat.totient_pos.mpr hprime.pos
    have hi : 1 / (p:ℝ) ≤ 1 / p.totient :=
      one_div_le_one_div_of_le (by linarith) (by exact_mod_cast Nat.totient_le p)
    have h0 : 0 ≤ loss u := by
      apply prod_nonneg
      intro r hr
      have hh : (1:ℝ) ≤ r.totient := by exact_mod_cast Nat.totient_pos.mpr (hs.2 r hr).1.pos
      exact sub_nonneg.mpr (div_le_self (by norm_num) hh)
    have hn' : 0 ≤ ∑ r ∈ u, (1:ℝ)/r := by positivity
    rw [show loss (insert p u) = (1-1/(p.totient:ℝ))*loss u by
      simp [loss, prod_insert hp], sum_insert hp, mul_comm _ (loss u), mul_assoc]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ h0) (ih hs.2)
    nlinarith [mul_nonneg (show 0 ≤ 1/(p.totient:ℝ) by positivity)
      (add_nonneg (show 0 ≤ 1/(p:ℝ) by positivity) hn')]

private def rejected (s : Finset ℕ) (x : ℕ) :=
  screened true 1 s x ∪ screened false 1 s x

lemma few_rejected (K : ℕ) {δ : ℝ} (hd : 0 < δ) :
    ∃ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r ∧ K < r) ∧
      ∀ᶠ x in atTop, ((rejected s x).card : ℝ) ≤ δ * pc x := by
  obtain ⟨s,hs,hh⟩ := tiny_loss K (half_pos hd)
  refine ⟨s,hs,?_⟩
  have aux (b : Bool) := screen_density s b (fun r hr => (hs r hr).1) 1
    (by decide) (fun r hr => (hs r hr).1.not_dvd_one)
  have hc := (aux true).add (aux false)
  simp only [Nat.totient_one, Nat.cast_one, div_one] at hc
  have ht : Tendsto pc atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).congr fun x => (pc_eq x).symm
  filter_upwards [ht.eventually_gt_atTop 0, hc.eventually (gt_mem_nhds (show loss s + loss s < δ by linarith))] with x hx h
  rw [← add_div, div_lt_iff₀ hx] at h
  exact le_trans (by exact_mod_cast card_union_le _ _) h.le

lemma protects {K t p q : ℕ} {s : Finset ℕ} (hs : ∀ r ∈ s, Nat.Prime r ∧ K < r)
    (ht : ∀ r ∈ s, r ≤ t) (hp : p.Prime) (hpt : t < p) (hq : q ∈ primes (K*t))
    (ok : q ∉ rejected s (K*t)) : ¬ p ∣ q^2-1 := by
  have aux (b : Bool) : ¬p ∣ shift b q := by
    intro h
    obtain ⟨r, hr, hd⟩ : ∃ r ∈ s, r ∣ shift b q := by
      by_contra! hno
      have hh : q ∈ screened b 1 s (K*t) := mem_filter.mpr ⟨hq,one_dvd _,hno⟩
      cases b
      · exact ok (mem_union_right _ hh)
      · exact ok (mem_union_left _ hh)
    have hne : p ≠ r := by have := ht r hr; omega
    have hu := ((Nat.coprime_primes hp (hs r hr).1).mpr hne).mul_dvd_of_dvd_of_dvd h hd
    have hlo := (mem.mp hq).1.two_le
    have hhi := (mem.mp hq).2
    have hpos : 0 < shift b q := by cases b <;> simp [shift]; omega
    have hub : shift b q ≤ K*t+1 := by cases b <;> simp [shift] <;> omega
    have hv := Nat.le_of_dvd hpos hu
    have hw := Nat.mul_le_mul (show t+1 ≤ p by omega) (show K+1 ≤ r from (hs r hr).2)
    have hpp := hp.two_le
    nlinarith
  have hq' := (mem.mp hq).1.one_lt
  rw [show q^2-1 = (q-1)*(q+1) by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hq'.le
    rw [Nat.add_sub_cancel_left]
    exact Nat.sub_eq_of_eq_add (by ring), hp.dvd_mul]
  exact not_or.mpr ⟨aux true,aux false⟩

open Real

private def wt (x p : ℕ) := log (x:ℝ) - log (p:ℝ)

lemma wt_nonneg {p x : ℕ} (h : p ∈ primes x) : 0 ≤ wt x p :=
  sub_nonneg.mpr (log_le_log (by exact_mod_cast (mem.mp h).1.pos) (by exact_mod_cast (mem.mp h).2))

lemma weight_bound : ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℕ in atTop,
    (∑ p ∈ primes t, wt t p) * log t ≤ C * t := by
  obtain ⟨C,hC,h⟩ := Chebyshev.primeCounting_sub_theta_div_log_isBigO.exists_pos
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_gt_atTop 1,
    tendsto_natCast_atTop_atTop.eventually h.bound] with t ht hb
  have hl := log_pos (show (1:ℝ) < t by exact_mod_cast ht)
  rw [Nat.floor_natCast, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ (t:ℝ) / log t ^ 2 by positivity)] at hb
  have hh := (le_abs_self ((t.primeCounting:ℝ) - Chebyshev.theta t / log t)).trans hb
  have he : (∑ p ∈ primes t, wt t p) = pc t * log t - Chebyshev.theta t := by
    unfold wt Chebyshev.theta
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.floor_natCast]
    have hi : Ioc 0 t = Icc 1 t := by ext i; simp; omega
    rw [hi]
    rfl
  rw [he, pc_eq]
  field_simp at hh
  nlinarith

lemma scaled (c : ℕ) (hc : 0 < c) : ∀ᶠ t : ℕ in atTop,
    (c:ℝ)*t / 4 ≤ pc (c*t) * log t ∧ pc (c*t) * log t ≤ 4*c*t := by
  have htop : Tendsto (fun t : ℕ => c*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t hc) tendsto_id
  have hu := (tendsto_natCast_atTop_atTop.comp htop).eventually
    (Chebyshev.eventually_primeCounting_le one_pos)
  filter_upwards [hu, htop.eventually pc_big, eventually_ge_atTop c, eventually_gt_atTop 1]
    with t h1 h2 h3 h4
  have ht : 1 < (t:ℝ) := by exact_mod_cast h4
  have hc' : 1 ≤ (c:ℝ) := by exact_mod_cast hc
  have hl : 0 ≤ log c := log_nonneg hc'
  have hl' : log c ≤ log t := log_le_log (by linarith) (by exact_mod_cast h3)
  have hc0 : (0:ℝ) < c := by linarith
  have hpos : 0 < log ((c*t:ℕ):ℝ) := log_pos (by push_cast; nlinarith)
  have hp : 0 ≤ pc (c*t) := by unfold pc; positivity
  simp only [Function.comp_apply, Nat.floor_natCast] at h1
  rw [← pc_eq, le_div_iff₀ hpos] at h1
  rw [Nat.cast_mul, log_mul hc0.ne' (by linarith : (t:ℝ) ≠ 0)] at h1 h2
  constructor
  · nlinarith [mul_le_mul_of_nonneg_left hl' hp]
  · have hh := log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 4)
    nlinarith [mul_nonneg hp hl, mul_le_mul_of_nonneg_right hh (show 0 ≤ (c:ℝ)*t by positivity)]

private def pool (t Y : ℕ) (s : Finset ℕ) := (primes Y \ primes t) \ rejected s Y
lemma pool_ok {Y t : ℕ} {s : Finset ℕ} {p : ℕ} (h : p ∈ pool t Y s) :
    p ∈ primes Y ∧ t < p ∧ p ∉ rejected s Y := by
  obtain ⟨hp,ho⟩ := mem_sdiff.mp h
  obtain ⟨hi,hj⟩ := mem_sdiff.mp hp
  exact ⟨hi,lt_of_not_ge (fun hh => hj (mem.mpr ⟨(mem.mp hi).1,hh⟩)),ho⟩

lemma pool_card (Y t : ℕ) (s : Finset ℕ) :
    pc Y ≤ ((pool t Y s).card : ℝ) + pc t + (rejected s Y).card := by
  have hh : primes Y ⊆ pool t Y s ∪ primes t ∪ rejected s Y := by
    intro p hp
    by_cases hr : p ∈ rejected s Y
    · exact mem_union_right _ hr
    apply mem_union_left
    by_cases ht : p ∈ primes t
    · exact mem_union_right _ ht
    exact mem_union_left _ (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hp,ht⟩,hr⟩)
  have h := (card_le_card hh).trans (card_union_le _ _)
  have he := h.trans (Nat.add_le_add_right (card_union_le _ _) _)
  change (((primes Y).card : ℝ)) ≤ _ + ((primes t).card : ℝ) + _
  exact_mod_cast he

lemma sum_charge {x Y t : ℕ} {s D : Finset ℕ}
    (ht : 0 < t) (hx : x ≤ Y) (hty : t ≤ Y)
    (hd : D ⊆ primes x) (hD : Disjoint D (pool t Y s)) :
    ∑ p ∈ D, wt Y p ≤ (∑ p ∈ primes t, wt Y p) +
      (rejected s Y).card * (log Y - log t) := by
  rw [← sum_filter_add_sum_filter_not D (fun p => p ≤ t)]
  refine add_le_add (sum_le_sum_of_subset_of_nonneg ?_ ?_) ?_
  · intro p hp
    obtain ⟨hp,hp'⟩ := mem_filter.mp hp
    exact mem.mpr ⟨(mem.mp (hd hp)).1,hp'⟩
  · intro p hp _
    exact wt_nonneg (mem.mpr ⟨(mem.mp hp).1,(mem.mp hp).2.trans hty⟩)
  · have hh : D.filter (fun p => ¬ p ≤ t) ⊆ rejected s Y := by
      intro p hp
      obtain ⟨hp,hp'⟩ := mem_filter.mp hp
      refine by_contra fun hn => disjoint_left.mp hD hp ?_
      exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem.mpr
        ⟨(mem.mp (hd hp)).1,(mem.mp (hd hp)).2.trans hx⟩,fun h => hp' (mem.mp h).2⟩,hn⟩
    refine (sum_le_card_nsmul _ _ (log Y - log t) ?_).trans ?_
    · intro p hp
      have h := lt_of_not_ge (mem_filter.mp hp).2
      exact sub_le_sub_left (log_le_log (by exact_mod_cast ht) (by exact_mod_cast h.le)) _
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_le_card hh)
        (sub_nonneg.mpr (log_le_log (by exact_mod_cast ht) (by exact_mod_cast hty)))

lemma swap_cost {U V : Finset ℕ} (x : ℕ) (hc : U.card = V.card)
    (hu : ∀ p ∈ U, Nat.Prime p) (hv : ∀ p ∈ V, Nat.Prime p)
    (hle : (∏ p ∈ U, p) ≤ ∏ p ∈ V, p) :
    ∑ p ∈ V, wt x p ≤ ∑ p ∈ U, wt x p := by
  have hh : log ((∏ p ∈ U, p : ℕ) : ℝ) ≤ log ((∏ p ∈ V, p : ℕ) : ℝ) :=
    log_le_log (by exact_mod_cast prod_pos fun p hp => (hu p hp).pos) (by exact_mod_cast hle)
  rw [Nat.cast_prod, Nat.cast_prod, log_prod (fun p hp => by exact_mod_cast (hu p hp).ne_zero),
    log_prod (fun p hp => by exact_mod_cast (hv p hp).ne_zero)] at hh
  unfold wt
  rw [sum_sub_distrib, sum_sub_distrib, sum_const, sum_const, hc]
  exact sub_le_sub_left hh _

lemma missing {x y : ℕ} {S A : Finset ℕ} (hs : ∀ p ∈ S, Nat.Prime p)
    (ha : A ⊆ primes y) (hd : Disjoint A S) (hy : 0 < y) (hxy : 2*y ≤ x) :
    ∑ p ∈ S, wt x p + A.card * log 2 ≤ ∑ p ∈ primes x, wt x p := by
  have hb : ∑ p ∈ S, wt x p ≤ ∑ p ∈ S ∩ primes x, wt x p := by
    rw [← sum_inter_add_sum_sdiff S (primes x) (wt x)]
    refine add_le_of_nonpos_right (sum_nonpos fun p hp => ?_)
    obtain ⟨hp,hp'⟩ := mem_sdiff.mp hp
    have hxp : x < p := lt_of_not_ge (fun h => hp' (mem.mpr ⟨hs p hp,h⟩))
    exact sub_nonpos.mpr (log_le_log (by exact_mod_cast (by omega : 0 < x)) (by exact_mod_cast hxp.le))
  have hl : A.card * log 2 ≤ ∑ p ∈ A, wt x p := by
    rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    have hh := mem.mp (ha hp)
    rw [wt, le_sub_iff_add_le, ← log_mul (by norm_num) (by exact_mod_cast hh.1.ne_zero)]
    exact log_le_log (by have := hh.1.pos; positivity) (by exact_mod_cast (by omega : 2*p ≤ x))
  refine (add_le_add hb hl).trans ?_
  rw [← sum_union (Disjoint.mono_left inter_subset_left hd.symm)]
  refine sum_le_sum_of_subset_of_nonneg (union_subset inter_subset_right ?_) (fun _ hp _ => wt_nonneg hp)
  intro p hp
  have hh := mem.mp (ha hp)
  exact mem.mpr ⟨hh.1,by omega⟩

lemma fill {x Y t : ℕ} {s : Finset ℕ}
    (ht : 0 < t) (hx : x ≤ Y) (hty : t ≤ Y)
    (hc : (primes x).card ≤ (pool t Y s).card) :
    ∃ V ⊆ pool t Y s, V.card = (primes x).card ∧
      ∑ p ∈ primes x, wt x p ≤ ∑ p ∈ V, wt x p +
        ((∑ p ∈ primes t, wt Y p) + (rejected s Y).card * (log Y - log t)) := by
  obtain ⟨V,hsub,hv,hcard⟩ := exists_subsuperset_card_eq
    (inter_subset_right (s₁ := primes x) (s₂ := pool t Y s)) (card_le_card inter_subset_left) hc
  refine ⟨V,hv,hcard,?_⟩
  have he := sum_charge (s := s) ht hx hty (sdiff_subset (s := primes x) (t := V)) (by
    rw [disjoint_left]
    intro p hp hp'
    exact (mem_sdiff.mp hp).2 (hsub (mem_inter.mpr ⟨(mem_sdiff.mp hp).1,hp'⟩)))
  have hb : ∑ p ∈ primes x, wt Y p ≤ ∑ p ∈ V, wt Y p +
      ((∑ p ∈ primes t, wt Y p) + (rejected s Y).card * (log Y - log t)) := by
    rw [← sum_inter_add_sum_sdiff (primes x) V (wt Y)]
    exact add_le_add (sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun p hp _ => wt_nonneg (pool_ok (hv hp)).1)) he
  unfold wt at hb ⊢
  simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, hcard] at hb ⊢
  linarith

lemma choose_scale {C d : ℝ} (hC : 0 < C) (hd : 0 < d) :
    ∃ K : ℕ, 1 ≤ K ∧ C + 5 * log (128*K) < d * K := by
  obtain ⟨k,hk⟩ := exists_nat_gt (max 1 ((C + 660)/d))
  have hk1 := lt_of_le_of_lt (le_max_left _ _) hk
  have hk2 := (div_lt_iff₀ hd).mp (lt_of_le_of_lt (le_max_right _ _) hk)
  have hk0 : 0 < k := by exact_mod_cast (show (0:ℝ) < k by linarith)
  refine ⟨k*k, Nat.mul_pos hk0 hk0,?_⟩
  have h0 : (0:ℝ) < k := by linarith
  rw [Nat.cast_mul, log_mul (by norm_num) (by positivity), log_mul h0.ne' h0.ne']
  nlinarith [log_le_sub_one_of_pos (show (0:ℝ) < 128 by norm_num), log_le_sub_one_of_pos h0,
    mul_lt_mul_of_pos_right hk2 h0]

lemma big_class {m : ℕ} (hm : 0 < m) (K : ℕ) (hk : 0 < K) :
    ∀ᶠ t : ℕ in atTop, (1/(2*(m.totient : ℝ))) * ((K:ℝ)*t / 4) ≤
      ((screened true m ∅ (K*t)).card : ℝ) * log t := by
  have hm' : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have ht : Tendsto pc atTop atTop :=
    (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).congr fun x => (pc_eq x).symm
  have htop : Tendsto (fun t : ℕ => K*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t hk) tendsto_id
  have hh : 1/(2*(m.totient:ℝ)) < 1 / m.totient := by
    exact one_div_lt_one_div_of_lt hm' (by linarith)
  filter_upwards [htop.eventually (ht.eventually_gt_atTop 0),
    htop.eventually ((screen_zero m hm true).eventually (lt_mem_nhds hh)),
    scaled K hk, eventually_gt_atTop 1] with t hp h hscale ht'
  have hl := log_pos (show (1:ℝ) < t by exact_mod_cast ht')
  have hv := (lt_div_iff₀ hp).mp h
  exact (mul_le_mul_of_nonneg_left hscale.1 (by positivity : 0 ≤ 1/(2*(m.totient:ℝ)))).trans
    (by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hv.le hl.le)

lemma charge_limit {C : ℝ} {K t : ℕ} {s : Finset ℕ}
    (ht : 1 < t) (hk : 0 < K)
    (hw : (∑ p ∈ primes t, wt t p) * log t ≤ C * t)
    (hp : pc t * log t ≤ 4*t)
    (hr : ((rejected s (K*t)).card : ℝ) * log t ≤ t) :
    ((∑ p ∈ primes t, wt (K*t) p) +
      (rejected s (K*t)).card * (log (K*t : ℕ) - log t)) * log t ≤
      (C + 5 * log K) * t := by
  have hl := log_nonneg (show (1:ℝ) ≤ K by exact_mod_cast hk)
  have he : log (K*t : ℕ) = log K + log t := by
    rw [Nat.cast_mul, log_mul (by positivity) (by positivity)]
  have he' : (∑ p ∈ primes t, wt (K*t) p) = pc t * log K + ∑ p ∈ primes t, wt t p := by
    rw [show pc t = ((primes t).card : ℝ) from rfl, ← nsmul_eq_mul, ← sum_const, ← sum_add_distrib]
    apply sum_congr rfl
    intro p _
    unfold wt
    rw [he, add_sub_assoc]
  rw [he', he, add_sub_cancel_right]
  linarith only [hw, mul_le_mul_of_nonneg_right hp hl, mul_le_mul_of_nonneg_right hr hl]

lemma supplies (K : ℕ) (hk : 0 < K) :
    ∃ s : Finset ℕ, (∀ r ∈ s, Nat.Prime r ∧ 128*K < r) ∧
      ∀ᶠ t : ℕ in atTop, (∀ r ∈ s, r ≤ t) ∧
        ((rejected s (128*K*t)).card : ℝ) * log t ≤ t ∧
        (primes (4*K*t)).card ≤ (pool t (128*K*t) s).card ∧ pc t * log t ≤ 4*t := by
  let L := 128*K
  have hL : 0 < L := by unfold L; positivity
  have hlr : (0:ℝ) < L := by exact_mod_cast hL
  obtain ⟨s,hs,hh⟩ := few_rejected L (by positivity : 0 < 1 / (4*(L:ℝ)))
  refine ⟨s,hs,?_⟩
  have htop : Tendsto (fun t : ℕ => L*t) atTop atTop :=
    tendsto_atTop_mono (fun t => Nat.le_mul_of_pos_left t hL) tendsto_id
  filter_upwards [htop.eventually hh, scaled L hL, scaled (4*K) (by positivity),
    scaled 1 one_pos, eventually_ge_atTop (s.sup id), eventually_gt_atTop 1]
    with t hr h1 h2 h3 ht ht'
  have hl := log_pos (show (1:ℝ) < t by exact_mod_cast ht')
  have hp : pc t * log t ≤ 4*t := by simpa using h3.2
  have hv : ((rejected s (L*t)).card : ℝ) * log t ≤ t := by
    refine (mul_le_mul_of_nonneg_right hr hl.le).trans ?_
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1.2 (by positivity : 0 ≤ 1 / (4*(L:ℝ)))).trans
      (le_of_eq (by field_simp))
  refine ⟨fun r hr => (le_sup (f := id) hr).trans ht, hv, ?_, hp⟩
  have hc : pc (4*K*t) ≤ ((pool t (L*t) s).card : ℝ) := by
    apply le_of_mul_le_mul_right _ hl
    have hu := mul_le_mul_of_nonneg_right (pool_card (L*t) t s) hl.le
    have hlow := h1.1
    have hhi := h2.2
    rw [show (L:ℝ) = 128*(K:ℝ) by simp [L]] at hlow
    rw [Nat.cast_mul, Nat.cast_ofNat] at hhi
    have hk' : (1:ℝ) ≤ K := by exact_mod_cast hk
    nlinarith [mul_le_mul_of_nonneg_right hk' (show (0:ℝ) ≤ t by positivity)]
  change ((primes (4*K*t)).card : ℝ) ≤ _ at hc
  exact_mod_cast hc

/-- At every large cutoff x one can replace the primes through x by the same
number of compatible primes at a smaller cost than omitting a whole residue
class below half the cutoff. -/
theorem cheap_support (m : ℕ) (hm : 0 < m) :
    ∀ᶠ x : ℕ in atTop, ∃ V : Finset ℕ, V.card = (primes x).card ∧
      (∀ p ∈ V, Nat.Prime p) ∧ (∀ p ∈ V, ∀ q ∈ V, ¬p ∣ q^2-1) ∧
      ∀ S : Finset ℕ, S.card = V.card → (∀ p ∈ S, Nat.Prime p) →
        (∏ p ∈ S, p) ≤ (∏ p ∈ V, p) → ∃ p ∈ S, m ∣ p-1 := by
  obtain ⟨C,hC,hw⟩ := weight_bound
  have hm' : (0:ℝ) < m.totient := by exact_mod_cast Nat.totient_pos.mpr hm
  have hl2 : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨K,hk,hK⟩ := choose_scale hC (by positivity : 0 < log 2 / (8*m.totient))
  obtain ⟨s,hs,hs'⟩ := supplies K hk
  let t (x : ℕ) := x / (2*K)
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [eventually_ge_atTop (b*(2*K))] with x hx
    exact (Nat.le_div_iff_mul_le (by positivity : 0 < 2*K)).mpr hx
  filter_upwards [ht.eventually hw, ht.eventually hs', ht.eventually (big_class hm K hk),
    ht.eventually (eventually_gt_atTop 1)] with x hw' hv hc ht'
  obtain ⟨hr, hrej, hpool,hpc⟩ := hv
  have hlow : 2*(K*t x) ≤ x := by rw [← mul_assoc]; exact Nat.mul_div_le _ _
  have hhigh : x ≤ 4*K*t x := by
    have hh := Nat.mod_add_div x (2*K)
    have hmod := Nat.mod_lt x (show 0 < 2*K by positivity)
    change x % (2*K) + 2*K*t x = x at hh
    nlinarith
  have hxy : x ≤ 128*K*t x := hhigh.trans (by gcongr; norm_num)
  have hty : t x ≤ 128*K*t x := Nat.le_mul_of_pos_left _ (by positivity)
  have hsub : primes x ⊆ primes (4*K*t x) := fun p hp =>
    mem.mpr ⟨(mem.mp hp).1,(mem.mp hp).2.trans hhigh⟩
  obtain ⟨V,hv,hv',hcost⟩ := fill (by omega : 0 < t x) hxy hty ((card_le_card hsub).trans hpool)
  have hp (p : ℕ) (h : p ∈ V) := (mem.mp (pool_ok (hv h)).1).1
  refine ⟨V,hv',hp,?_,?_⟩
  · intro p h q hq
    exact protects hs hr (hp p h) (pool_ok (hv h)).2.1 (pool_ok (hv hq)).1 (pool_ok (hv hq)).2.2
  intro S he hpr hle
  by_contra! hno
  let A := screened true m ∅ (K*t x)
  have hA : A ⊆ primes (K*t x) := filter_subset _ _
  have hd : Disjoint A S := by
    rw [disjoint_left]
    exact fun p h h' => hno p h' (mem_filter.mp h).2.1
  have hmiss := missing hpr hA hd (by positivity) hlow
  have hlt := swap_cost x he hpr hp hle
  have hwt := charge_limit ht' (by positivity : 0 < 128*K) hw' hpc hrej
  have hlog := log_pos (show (1:ℝ) < t x by exact_mod_cast ht')
  have haux : A.card * log 2 * log (t x) ≤ (C+5*log (128*K : ℕ))* t x := by
    refine le_trans (mul_le_mul_of_nonneg_right ?_ hlog.le) hwt
    linarith only [hmiss,hlt,hcost]
  rw [Nat.cast_mul, Nat.cast_ofNat] at haux
  have hh : (log 2 / (8*m.totient)) * K * t x ≤ A.card * log 2 * log (t x) := by
    calc
      _ = 1/(2*(m.totient:ℝ)) * ((K:ℝ)*t x/4) * log 2 := by ring
      _ ≤ _ := (mul_le_mul_of_nonneg_right hc hl2.le).trans (le_of_eq (by unfold A; ring))
  exact (not_lt.mpr (hh.trans haux)) (mul_lt_mul_of_pos_right hK (by positivity))

open OMA.S_oeis_a350340

/-- Each fixed progression 1 mod m is eventually represented among the prime
factors of every minimum product. -/
theorem progression (m : ℕ) (hm : 0 < m) :
    ∀ᶠ n in atTop, Good n (a n) ∧ ∃ q ∈ (a n).primeFactors, m ∣ q-1 := by
  have hi : (Set.ofPred Nat.Prime).Infinite := Nat.infinite_setOfPred_prime
  have ht : Tendsto (Nat.nth Nat.Prime) atTop atTop := (Nat.nth_strictMono hi).tendsto_atTop
  obtain ⟨N,hN⟩ := (ht.eventually (cheap_support m hm)).exists_forall_of_atTop
  filter_upwards [eventually_ge_atTop (N+1)] with n hn
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
  obtain ⟨V,hcard,hp,hc,hv⟩ := hN i (by omega)
  have he : (primes (Nat.nth Nat.Prime i)).card = i+1 := by
    have hh := pc_eq (Nat.nth Nat.Prime i)
    unfold Nat.primeCounting Nat.primeCounting' at hh
    rw [Nat.count_nth_succ_of_infinite hi] at hh
    unfold pc at hh
    exact_mod_cast hh
  rw [he] at hcard
  have good := A350340Cert.good_of_set hp hc
  rw [hcard] at good
  have ha : Good (i+1) (a (i+1)) :=
    Nat.sInf_mem (s := {k | Good (i+1) k}) ⟨_,good⟩
  refine ⟨ha,hv _ (ha.2.1.trans hcard.symm) (fun _ h => (Nat.mem_primeFactors.mp h).1) ?_⟩
  rw [Nat.prod_primeFactors_of_squarefree ha.1]
  exact Nat.sInf_le (s := {k | Good (i+1) k}) good

/-- The least prime factor tends to infinity without any monotonicity assumption. -/
theorem escape : Tendsto (fun n => (a n).minFac) atTop atTop := by
  refine tendsto_atTop.2 fun B => ?_
  filter_upwards [progression B.factorial (Nat.factorial_pos B)] with n h
  obtain ⟨ha,q,hq,hd⟩ := h
  have hn : a n ≠ 1 := by
    intro he
    rw [he] at hq
    simp at hq
  have hp := Nat.minFac_prime hn
  have hm := hp.mem_primeFactors (Nat.minFac_dvd (a n)) (Nat.mem_primeFactors.mp hq).2.2
  by_contra! hsmall
  have hh := (Nat.dvd_factorial hp.pos hsmall.le).trans hd
  apply ha.2.2 _ hm _ hq
  have hq' := (Nat.mem_primeFactors.mp hq).1.one_lt
  rw [show q^2-1 = (q-1)*(q+1) by
    obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hq'.le
    rw [Nat.add_sub_cancel_left]
    exact Nat.sub_eq_of_eq_add (by ring)]
  exact dvd_mul_of_dvd_left hh _

theorem finite_threshold (B : ℕ) : {n : ℕ | (a n).minFac ≤ B}.Finite := by
  obtain ⟨N,hN⟩ := (escape.eventually_gt_atTop B).exists_forall_of_atTop
  exact (Set.finite_Iio N).subset (fun n hn => lt_of_not_ge fun h => (hN n h).not_ge hn)

lemma good_all (n : ℕ) : Good n (a n) := by
  obtain ⟨k,⟨ha,_⟩,hle⟩ := ((progression 1 one_pos).and (eventually_ge_atTop n)).exists
  obtain ⟨S,hs,hcard⟩ := Finset.exists_subset_card_eq (s := (a k).primeFactors)
    (show n ≤ (a k).primeFactors.card by rw [ha.2.1]; exact hle)
  have hg := A350340Cert.good_of_set (s := S) (fun _ h => (Nat.mem_primeFactors.mp (hs h)).1)
    (fun p h q h' => ha.2.2 p (hs h) q (hs h'))
  rw [hcard] at hg
  exact Nat.sInf_mem (s := {k | Good n k}) ⟨_,hg⟩

lemma min_mem {n : ℕ} (hn : 0 < n) : (a n).minFac ∈ (a n).primeFactors := by
  obtain ⟨p,hp⟩ := card_pos.mp (show 0 < (a n).primeFactors.card by rw [(good_all n).2.1]; exact hn)
  have he : a n ≠ 1 := by intro h; rw [h] at hp; simp at hp
  exact (Nat.minFac_prime he).mem_primeFactors (Nat.minFac_dvd _) (Nat.mem_primeFactors.mp hp).2.2

lemma diff_sq {p : ℕ} (hp : p.Prime) : p^2-1 = (p-1)*(p+1) := by
  obtain ⟨u, rfl⟩ := Nat.exists_eq_add_of_le hp.one_lt.le
  rw [Nat.add_sub_cancel_left]
  exact Nat.sub_eq_of_eq_add (by ring)

lemma backwards {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p < q)
    (hd : q ∣ p^2-1) : p ∣ q^2-1 := by
  rw [diff_sq hp, hq.dvd_mul] at hd
  rcases hd with hd|hd
  · have := hp.two_le
    have := Nat.le_of_dvd (show 0 < p-1 by omega) hd
    omega
  · have he : q = p+1 := le_antisymm (Nat.le_of_dvd (by omega) hd) h
    rw [diff_sq hq, he, Nat.add_sub_cancel]
    exact dvd_mul_right _ _

/-- Every smaller prime must be blocked by at least two distinct factors. -/
theorem two_blockers {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (hlt : p < (a n).minFac) :
    ∃ r ∈ (a n).primeFactors, ∃ q ∈ (a n).primeFactors, r ≠ q ∧ p ∣ r^2-1 ∧ p ∣ q^2-1 := by
  have ha := good_all n
  let S := (a n).primeFactors
  have prime (q : ℕ) (h : q ∈ S) := (Nat.mem_primeFactors.mp h).1
  have low (q : ℕ) (h : q ∈ S) : p < q :=
    hlt.trans_le (Nat.minFac_le_of_dvd (prime q h).two_le (Nat.mem_primeFactors.mp h).2.1)
  have aux (r : ℕ) (hr : r ∈ S) : ∃ q ∈ S.erase r, p ∣ q^2-1 := by
    by_contra! h
    have hg : p ∉ S.erase r := fun hv => (low p (mem_of_mem_erase hv)).false
    have hprime : ∀ q ∈ insert p (S.erase r), Nat.Prime q := by
      intro q hq
      rcases mem_insert.mp hq with he|hq
      · exact he.symm ▸ hp
      · exact prime q (mem_of_mem_erase hq)
    have hc : ∀ q ∈ insert p (S.erase r), ∀ u ∈ insert p (S.erase r), ¬ q ∣ u^2-1 := by
      intro q hq u hu
      rcases mem_insert.mp hq with he|hq <;> rcases mem_insert.mp hu with he'|hu
      · subst q; subst u
        intro hd
        have hh := Nat.dvd_sub (dvd_pow_self p (by decide : 2 ≠ 0)) hd
        rw [Nat.sub_sub_self (by have := hp.two_le; nlinarith)] at hh
        exact hp.not_dvd_one hh
      · subst q; exact h u hu
      · subst u
        exact fun hd => h q hq (backwards hp (prime q (mem_of_mem_erase hq))
          (low q (mem_of_mem_erase hq)) hd)
      · exact ha.2.2 q (mem_of_mem_erase hq) u (mem_of_mem_erase hu)
    have hw := A350340Cert.good_of_set hprime hc
    rw [card_insert_of_notMem hg,card_erase_add_one hr,show S.card = n from ha.2.1] at hw
    have hle := Nat.sInf_le (s := {k | Good n k}) hw
    change a n ≤ ∏ i ∈ insert p (S.erase r), i at hle
    rw [prod_insert hg] at hle
    have he : r * ∏ i ∈ S.erase r, i = a n :=
      (mul_prod_erase S (fun i => i) hr).trans (Nat.prod_primeFactors_of_squarefree ha.1)
    have hpos : 0 < ∏ i ∈ S.erase r, i := prod_pos fun i hi => (prime i (mem_of_mem_erase hi)).pos
    exact (not_lt.mpr hle) ((Nat.mul_lt_mul_of_pos_right (low r hr) hpos).trans_eq he)
  obtain ⟨r, hr, hd⟩ := aux _ (min_mem hn)
  obtain ⟨q,hq,he⟩ := aux r (mem_of_mem_erase hr)
  exact ⟨r,mem_of_mem_erase hr,q,mem_of_mem_erase hq,(mem_erase.mp hq).1.symm,hd,he⟩

end
end AbelianSupport

namespace OMA.R_oeis_a350340_R2_H1_R1
open OMA.S_oeis_a350340

/-- At each threshold, the last odd term below or at the threshold
has an even companion at least as late as its predecessor. -/
def H1 : Prop :=
  ∀ B n : ℕ, 38 ≤ n → Even n → (a (n+1)).minFac ≤ B →
    (∀ k : ℕ, n < k → Even k → B < (a (k+1)).minFac) →
      ∃ j : ℕ, n ≤ j ∧ Even j ∧ (a j).minFac ≤ B

/-- If the even sequence later returns to or below the prime p, that
prime cannot enter at the intervening odd index as its least factor
while two distinct old factors are both ±1 modulo p. -/
def H2 : Prop :=
  ∀ n j p : ℕ, 38 ≤ n → Even n → n < j → Even j →
    p = (a (n+1)).minFac → p ≤ (a n).minFac → (a j).minFac ≤ p →
    ∀ r ∈ (a n).primeFactors, ∀ q ∈ (a n).primeFactors,
      p ∣ r^2-1 → p ∣ q^2-1 → r = q

theorem main : H1 → H2 → OMA.R_oeis_a350340_R2.H1 := by
  intro last gap n hn he
  let p := (a (n+1)).minFac
  let T := {k : ℕ | Even k ∧ (a (k+1)).minFac ≤ p}
  have hfin : T.Finite := by
    refine ((AbelianSupport.finite_threshold p).preimage
      (f := fun k : ℕ => k + 1) (Set.injOn_of_injective (fun a b h => by omega))).subset ?_
    exact fun k h => h.2
  have hnT : n ∈ T := ⟨he,le_rfl⟩
  obtain ⟨k,hk,hmax⟩ := hfin.exists_maximal ⟨n,hnT⟩
  have hb (i : ℕ) (hi : i ∈ T) : i ≤ k := le_of_not_gt fun h => h.not_ge (hmax hi h.le)
  have hnk := hb n hnT
  obtain ⟨j,hj,hje,hjp⟩ := last p k (hn.trans hnk) hk.1 hk.2 (by
    intro i hi hie
    exact lt_of_not_ge fun h => hi.not_ge (hb i ⟨hie,h⟩))
  by_contra! h
  have hh : p < (a n).minFac := h
  have hnj : n < j := lt_of_le_of_ne (hnk.trans hj) (by rintro rfl; exact hh.not_ge hjp)
  have hprime : p.Prime := (Nat.mem_primeFactors.mp (AbelianSupport.min_mem (Nat.succ_pos n))).1
  obtain ⟨r,hr,q,hq,hne,hd,hf⟩ := AbelianSupport.two_blockers (by omega : 0 < n) hprime hh
  exact hne (gap n j p hn he hnj hje rfl hh.le hjp r hr q hq hd hf)

end OMA.R_oeis_a350340_R2_H1_R1
