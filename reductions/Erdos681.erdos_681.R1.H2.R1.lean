import OMAReductions.R_Erdos681_erdos_681_R1
import Mathlib

/-!
# Rough composite shifts of primes, Erdős 681

For any fixed K and d,e ≥ 1, all but o(π(X)) primes p ≤ X have an even h ≥ K
with p+h composite and (h+1)^d < minFac(p+h) ≤ (p+h)^(1/e).
See Shift.exceptional and Shift.sparse. The latter uses d=2 and e=3.
On the exceptional set the only possible witnesses are products qr of primes
with q ≤ r < q². See Shift.residual. The pointwise conclusion remains open.
Shift.erdos681_almost_all counts exceptions to the original question for 3 ≤ n < X.

Use B! times the integers from 1 to B^10. A finite sieve forces roughness,
a second one forces a proper divisor. For any two different indices i < j,
only primes dividing ij(j-i) can increase their joint survival probability.
Above B there are at most 30 of these. Take the prime-counting limit with
all moduli fixed before letting B grow. No uniformity in the modulus is used.

For related second-moment ideas see Przemek Chojecki's discussion at
https://www.erdosproblems.com/forum/thread/681#post-4563.
-/

namespace OMA.R_Erdos681_erdos_681_R1_H2_R1
-- Arithmetic progression theorem by @Air-crypto, reused under Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75ecbdaf8efe5e82e54675126eab2b7f567a8e43/proofs/oeis-a300399.lean#L4-L996

namespace PNTg
open Finset Filter MeasureTheory
open scoped Topology Real FourierTransform

/- ### a Tauberian theorem for bounded coefficients -/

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

/- ### Abel summation -/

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

/- ### character sums -/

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

/- ### `ψ(x, χ) = o(x)` -/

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

/- ### primes -/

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

namespace Shift
open Finset Real Filter
open scoped Topology

lemma div_hyperbola (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X/d), f d (d*m)) =
    ∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, f d n := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,m⟩ h
    obtain ⟨hd,hm⟩ := mem_sigma.mp h
    obtain ⟨dp,_⟩ := mem_Ioc.mp hd
    obtain ⟨mp,ml⟩ := mem_Ioc.mp hm
    have pos := Nat.mul_pos dp mp
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨pos, (mul_comm d m).trans_le ((Nat.le_div_iff_mul_le dp).mp ml)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,pos.ne'⟩⟩
  · rintro ⟨d,m⟩ hm ⟨e,n⟩ hn eq
    have dp : 0 < d := (mem_Ioc.mp (mem_sigma.mp hm).1).1
    have en : d*m = e*n := congrArg Sigma.fst eq
    have ds : d = e := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq
    subst e
    rw [Nat.eq_of_mul_eq_mul_left dp en]
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    change d ∈ n.divisors at hd
    change n ∈ Ioc 0 X at hn
    obtain ⟨np,nx⟩ := mem_Ioc.mp hn
    obtain ⟨⟨m,rfl⟩,_⟩ := Nat.mem_divisors.mp hd
    have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at np)
    have mp : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at np)
    refine ⟨⟨d,m⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨dp,(Nat.le_mul_of_pos_right d mp).trans nx⟩,
      mem_Ioc.mpr ⟨mp,(Nat.le_div_iff_mul_le dp).mpr ((mul_comm m d).trans_le nx)⟩⟩,rfl⟩
  · intros; rfl

lemma log_mass (s : Finset ℕ) (R : ℕ) (rp : 1 < R)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ R) : ∑ p ∈ s, log p / (p:ℝ) ≤ 2*log R := by
  have pos : (0:ℝ) < R := by positivity
  have all : (∑ p ∈ Ioc 0 R, ∑ _m ∈ Ioc 0 (R/p), ArithmeticFunction.vonMangoldt p) ≤
      R*log (R:ℝ) := by
    rw [div_hyperbola R (fun d _ => ArithmeticFunction.vonMangoldt d)]
    simp_rw [ArithmeticFunction.vonMangoldt_sum]
    apply le_trans (sum_le_sum (g:=fun _ => log R) ?_)
    · simp
    intro n hn
    obtain ⟨a,b⟩ := mem_Ioc.mp hn
    exact log_le_log (by positivity) (by exact_mod_cast b)
  rw [← mul_le_mul_iff_right₀ pos,mul_sum]
  apply le_trans (b := 2 * ∑ p ∈ Ioc 0 R, ∑ _m ∈ Ioc 0 (R/p), ArithmeticFunction.vonMangoldt p)
  · rw [mul_sum]
    have sub : s ⊆ Ioc 0 R := fun p hp => mem_Ioc.mpr ⟨(hs p hp).1.pos,(hs p hp).2⟩
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub
      (fun p _ _ => mul_nonneg (by norm_num) (sum_nonneg fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)))
    intro p hp
    obtain ⟨pr,le⟩ := hs p hp
    simp only [ArithmeticFunction.vonMangoldt_apply_prime pr,sum_const,Nat.card_Ioc,
      Nat.sub_zero,nsmul_eq_mul]
    have pp := pr.pos
    have d : R < (R/p+1)*p := (Nat.div_lt_iff_lt_mul pp).mp (by omega)
    have one : 1 ≤ R/p := (Nat.le_div_iff_mul_le pp).mpr (by simpa)
    have d' : (R:ℝ) ≤ 2*↑(R/p)*(p:ℝ) := by
      exact_mod_cast d.le.trans (Nat.mul_le_mul_right _ (show R/p+1 ≤ 2*(R/p) by omega))
    have l := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast pr.one_le)
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_right d' l]
  nlinarith

lemma log_subsets (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    (∑ t ∈ s.powerset, log (↑(∏ p ∈ t, p):ℝ) / ↑(∏ p ∈ t, p)) ≤
      (∏ p ∈ s, (1+(p:ℝ)⁻¹)) * ∑ p ∈ s, log p / (p:ℝ) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert p s np ih =>
    rw [forall_mem_insert] at hs
    have pp := hs.1.pos
    have lp := log_nonneg (show (1:ℝ) ≤ p by exact_mod_cast hs.1.one_le)
    have sum : (∑ t ∈ s.powerset, (↑(∏ p ∈ t, p):ℝ)⁻¹) = ∏ p ∈ s, (1+(p:ℝ)⁻¹) := by
      simp only [prod_one_add,Nat.cast_prod,prod_inv_distrib]
    rw [sum_powerset_insert np,prod_insert np,sum_insert np]
    have e (t : Finset ℕ) (ht : t ∈ s.powerset) :
        log (↑(∏ q ∈ insert p t, q):ℝ) / ↑(∏ q ∈ insert p t, q) =
          (log p / (p:ℝ)) * (↑(∏ q ∈ t, q):ℝ)⁻¹ +
          (p:ℝ)⁻¹ * (log (↑(∏ q ∈ t, q):ℝ) / ↑(∏ q ∈ t, q)) := by
      have sub := mem_powerset.mp ht
      have pos : 0 < ∏ q ∈ t, q := prod_pos fun q h => (hs.2 q (sub h)).pos
      rw [prod_insert (fun h => np (sub h)),Nat.cast_mul,log_mul (by positivity) (by positivity)]
      ring
    rw [sum_congr rfl e,sum_add_distrib,← mul_sum,← mul_sum,sum]
    have a := ih hs.2
    have b := mul_le_mul_of_nonneg_left a (show 0 ≤ (p:ℝ)⁻¹ by positivity)
    have c := mul_nonneg (show 0 ≤ (p:ℝ)⁻¹ * (∏ q ∈ s, (1+(q:ℝ)⁻¹)) by positivity)
      (div_nonneg lp (Nat.cast_nonneg (α:=ℝ) p))
    nlinarith only [a,b,c]

set_option maxHeartbeats 1300000 in
lemma finite_euler (s : Finset ℕ) (R : ℕ) (rp : 1 < R)
    (hs : ∀ p ∈ s, p.Prime ∧ p ≤ R) :
    (∏ p ∈ s, (1+(p:ℝ)⁻¹)) ≤ 2*(1+4*log R) := by
  let d (t : Finset ℕ) := ∏ p ∈ t, p
  let u := s.powerset.filter fun t => d t ≤ R^4
  let P := ∏ p ∈ s, (1+(p:ℝ)⁻¹)
  have pr (t : Finset ℕ) (ht : t ∈ s.powerset) (p) (hp : p ∈ t) :=
    (hs p (mem_powerset.mp ht hp)).1
  have pos (t : Finset ℕ) (ht : t ∈ s.powerset) : 0 < d t :=
    prod_pos fun p hp => (pr t ht p hp).pos
  have sub : u.image d ⊆ Icc 1 (R^4) := by
    intro n hn
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hn
    exact mem_Icc.mpr ⟨pos t (mem_filter.mp ht).1,(mem_filter.mp ht).2⟩
  have inj : Set.InjOn d (↑u) := by
    intro a ha b hb eq
    have e := congrArg Nat.primeFactors eq
    unfold d at e
    rwa [Nat.primeFactors_prod (pr _ (mem_filter.mp ha).1),
      Nat.primeFactors_prod (pr _ (mem_filter.mp hb).1)] at e
  have small : (∑ t ∈ u, (d t : ℝ)⁻¹) ≤ 1+4*log R := by
    rw [← sum_image (f:=fun n : ℕ => (n:ℝ)⁻¹) inj]
    apply le_trans (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => by positivity))
    have h := harmonic_le_one_add_log (R^4)
    rw [harmonic_eq_sum_Icc] at h
    push_cast at h
    rw [log_pow] at h
    norm_num at h
    exact h
  have lp : 0 < log R := log_pos (by exact_mod_cast rp)
  have l : (∑ t ∈ s.powerset, log (d t) / (d t:ℝ)) ≤ P * (2*log R) :=
    (log_subsets s (fun p h => (hs p h).1)).trans
      (mul_le_mul_of_nonneg_left (log_mass s R rp hs) (by positivity))
  have hi : 4*log R*(∑ t ∈ s.powerset \ u, (d t:ℝ)⁻¹) ≤
      ∑ t ∈ s.powerset, log (d t) / (d t:ℝ) := by
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sdiff_subset ?_)
    · intro t ht
      obtain ⟨a,b⟩ := mem_sdiff.mp ht
      have g : R^4 ≤ d t := le_of_not_gt fun h => b (mem_filter.mpr ⟨a,h.le⟩)
      have e := log_le_log (show (0:ℝ) < ↑(R^4 : ℕ) by positivity)
        (show (↑(R^4 : ℕ):ℝ) ≤ d t by exact_mod_cast g)
      rw [Nat.cast_pow,log_pow] at e
      norm_num at e
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right e (by positivity)
    · intro t ht _
      exact div_nonneg (log_nonneg (by exact_mod_cast pos t ht)) (by positivity)
  have val : (∑ t ∈ s.powerset \ u, (d t:ℝ)⁻¹) + (∑ t ∈ u, (d t:ℝ)⁻¹) = P := by
    rw [sum_sdiff (show u ⊆ s.powerset from filter_subset _ _)]
    simp only [P,d,prod_one_add,Nat.cast_prod,prod_inv_distrib]
  change P ≤ _
  apply le_of_mul_le_mul_left _ lp
  nlinarith only [l,hi,congrArg (log R * ·) val,mul_le_mul_of_nonneg_left small lp.le]

open PNTg

lemma base_limit (m a : ℕ) (hm : 0 < m) (ha : a.Coprime m) :
    Tendsto (fun N => (∑ p ∈ (Icc 1 N).filter Nat.Prime,
      if m ∣ p+a then (1:ℝ) else 0) / pc N) atTop (𝓝 (1 / (m.totient : ℝ))) := by
  let : NeZero m := ⟨hm.ne'⟩
  let z := -(a : ZMod m)
  have e : (z.val : ZMod m) = z := ZMod.natCast_zmod_val z
  have cop : z.val.Coprime m := by
    rw [← ZMod.isUnit_iff_coprime,e]
    exact ((ZMod.isUnit_iff_coprime a m).mpr ha).neg
  apply (pnt_ap m z.val cop).congr
  intro N
  rw [← sum_filter,filter_filter,sum_const,nsmul_eq_mul,mul_one]
  congr 3
  ext p
  simp only [mem_filter,e,← ZMod.natCast_eq_zero_iff, Nat.cast_add,z,eq_neg_iff_add_eq_zero]

lemma crt_shift {r m a h : ℕ} (cp : r.Coprime m) (ha : a.Coprime m) (hh : h.Coprime r) :
    ∃ c : ℕ, c.Coprime (r*m) ∧ ∀ p : ℕ, (r*m ∣ p+c ↔ m ∣ p+a ∧ r ∣ p+h) := by
  obtain ⟨c,cr,cm⟩ := Nat.chineseRemainder cp h a
  refine ⟨c,Nat.coprime_mul_iff_right.mpr ⟨?_,?_⟩,?_⟩
  · rw [Nat.coprime_iff_gcd_eq_one,cr.gcd_eq]; exact hh
  · rw [Nat.coprime_iff_gcd_eq_one,cm.gcd_eq]; exact ha
  intro p
  have u : m ∣ p+c ↔ m ∣ p+a := by rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]; exact ⟨(cm.add_left p).symm.trans,(cm.add_left p).trans⟩
  have v : r ∣ p+c ↔ r ∣ p+h := by rw [← Nat.modEq_zero_iff_dvd,← Nat.modEq_zero_iff_dvd]; exact ⟨(cr.add_left p).symm.trans,(cr.add_left p).trans⟩
  rw [← u,← v]
  exact ⟨fun d => ⟨dvd_of_mul_left_dvd d,dvd_of_mul_right_dvd d⟩,fun d => cp.mul_dvd_of_dvd_of_dvd d.2 d.1⟩

private noncomputable def pass (s H : Finset ℕ) (p : ℕ) : ℝ :=
  if ∀ q ∈ s, ∀ h ∈ H, ¬q ∣ p+h then 1 else 0

private noncomputable def avg (f : ℕ → ℝ) (N : ℕ) : ℝ :=
  (∑ p ∈ (Icc 1 N).filter Nat.Prime, f p) / pc N

lemma add_prime (s H : Finset ℕ) (p r : ℕ)
    (diff : ∀ i ∈ H, ∀ j ∈ H, i ≡ j [MOD r] → i = j) :
    pass (insert r s) H p =
      pass s H p - ∑ h ∈ H, if r ∣ p+h then pass s H p else 0 := by
  by_cases hit : ∃ h ∈ H, r ∣ p+h
  · obtain ⟨h,hh,d⟩ := hit
    rw [sum_eq_single_of_mem h hh,if_pos d,sub_self]
    · exact if_neg (fun hp => hp _ (mem_insert_self _ _) h hh d)
    intro i hi ne
    apply if_neg
    intro g
    apply ne
    apply diff i hi h hh
    exact Nat.ModEq.add_left_cancel' p ((Nat.modEq_zero_iff_dvd.mpr g).trans
      (Nat.modEq_zero_iff_dvd.mpr d).symm)
  push Not at hit
  rw [sum_eq_zero (fun i hi => if_neg (hit i hi)),sub_zero]
  simp only [pass,forall_mem_insert,and_iff_right hit]

set_option maxHeartbeats 1500000 in
lemma sieve_aux (H s : Finset ℕ)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ (∀ h ∈ H, h.Coprime r) ∧
        ∀ i ∈ H, ∀ j ∈ H, i ≡ j [MOD r] → i = j)
    (m a : ℕ) (hm : 0 < m) (ha : a.Coprime m) (hc : ∀ r ∈ s, ¬r ∣ m) :
    Tendsto (avg (fun p => if m ∣ p+a then pass s H p else 0)) atTop
      (𝓝 ((∏ r ∈ s, (1 - (H.card : ℝ) / r.totient)) / m.totient)) := by
  classical
  induction s using Finset.induction_on generalizing m a with
  | empty => unfold avg; simpa [pass] using base_limit m a hm ha
  | @insert r s hr ih =>
    rw [forall_mem_insert] at hs hc
    have cp := hs.1.1.coprime_iff_not_dvd.mpr hc.1
    have cm : ∀ t ∈ s, ¬ t ∣ r*m := by
      intro t ht
      rw [(hs.2 t ht).1.dvd_mul]
      exact not_or.mpr ⟨fun d => hr (((hs.1.1.dvd_iff_eq (hs.2 t ht).1.ne_one).mp d).symm ▸ ht), hc.2 t ht⟩
    let P := ∏ t ∈ s, (1 - (H.card : ℝ) / t.totient)
    let w (h p : ℕ) := if m ∣ p+a ∧ r ∣ p+h then pass s H p else 0
    have each (h : ℕ) (hh : h ∈ H) : Tendsto (avg (w h)) atTop
        (𝓝 (P / (↑(r*m).totient : ℝ))) := by
      obtain ⟨c,cc,eq⟩ := crt_shift cp ha (hs.1.2.1 h hh)
      simpa only [w,eq,P] using ih hs.2 (r*m) c (Nat.mul_pos hs.1.1.pos hm) cc cm
    have lim := (ih hs.2 m a hm ha hc.2).sub (tendsto_finsetSum H each)
    rw [sum_const,nsmul_eq_mul,Nat.totient_mul cp,Nat.cast_mul] at lim
    rw [prod_insert hr]
    change Tendsto _ _ (𝓝 ((1 - (H.card : ℝ) / r.totient)*P / m.totient))
    rw [show (1 - (H.card : ℝ) / r.totient)*P / m.totient =
      P / m.totient - H.card * (P / (↑r.totient * ↑m.totient)) by ring]
    apply lim.congr
    intro N
    simp only [avg,← sum_div,← sub_div]
    rw [sum_comm (s:=H),← sum_sub_distrib]
    congr 1
    apply sum_congr rfl
    intro p _
    rw [add_prime s H p r hs.1.2.2]
    by_cases h : m ∣ p+a <;> simp [h,w]

lemma sieve (H s : Finset ℕ)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ (∀ h ∈ H, h.Coprime r) ∧
        ∀ i ∈ H, ∀ j ∈ H, i ≡ j [MOD r] → i = j) :
    Tendsto (avg (pass s H)) atTop (𝓝 (∏ r ∈ s, (1 - (H.card : ℝ) / r.totient))) := by
  simpa using sieve_aux H s hs 1 1 (by decide) (by decide)
    (fun r hr => (hs r hr).1.not_dvd_one)

private noncomputable def loss (s : Finset ℕ) : ℝ := ∏ r ∈ s, (1 - 1 / (r.totient : ℝ))

lemma one_limit (s : Finset ℕ) (h : ℕ)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ ¬r ∣ h) :
    Tendsto (avg (pass s {h})) atTop (𝓝 (loss s)) := by
  have H := sieve {h} s (by
    intro q hq
    obtain ⟨pr,nd⟩ := hs q hq
    exact ⟨pr,by simpa using (pr.coprime_iff_not_dvd.mpr nd).symm,by simp⟩)
  simpa [loss] using H

lemma two_limit (s : Finset ℕ) (a b : ℕ) (ab : a ≠ b)
    (hs : ∀ r ∈ s, Nat.Prime r ∧ ¬r ∣ a ∧ ¬r ∣ b ∧ ¬a ≡ b [MOD r]) :
    Tendsto (avg (pass s {a,b})) atTop (𝓝 (∏ r ∈ s, (1 - 2 / (r.totient : ℝ)))) := by
  have H := sieve {a,b} s (by
    intro q hq
    obtain ⟨pr,na,nb,diff⟩ := hs q hq
    refine ⟨pr,?_,?_⟩
    · intro i hi
      simp only [mem_insert,mem_singleton] at hi
      rcases hi with rfl|rfl
      · exact (pr.coprime_iff_not_dvd.mpr na).symm
      exact (pr.coprime_iff_not_dvd.mpr nb).symm
    intro i hi j hj e
    simp only [mem_insert,mem_singleton] at hi hj
    rcases hi with rfl|rfl <;> rcases hj with rfl|rfl
    · rfl
    · exact False.elim (diff e)
    · exact False.elim (diff e.symm)
    · rfl)
  simpa [ab] using H

lemma one_lb {p B : ℕ} (pb : B < p) (pr : p.Prime) (hb : 5 ≤ B) :
    1 - 1 / (B:ℝ) ≤ 1 - 1 / (p.totient:ℝ) := by
  have b : B ≤ p.totient := by rw [Nat.totient_prime pr]; omega
  exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast b)) 1

lemma one_compare {p : ℕ} (pr : p.Prime) (h : 5 ≤ p) :
    1 ≤ (1 - 1 / (p.totient:ℝ)) * (1+(p:ℝ)⁻¹)^2 := by
  rw [Nat.totient_prime pr,Nat.cast_sub (by omega),Nat.cast_one]
  have hp : (5:ℝ) ≤ p := by exact_mod_cast h
  have : 0 < (p:ℝ)-1 := by linarith
  field_simp
  nlinarith

lemma loss_lower (s : Finset ℕ) {R : ℕ} (rp : 1 < R)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p ∧ p ≤ R) :
    1 ≤ loss s * (2*(1+4*log R))^2 := by
  have lp (p) (hp : p ∈ s) : 0 ≤ 1-1/(p.totient:ℝ) := by
    have l := Nat.totient_pos.mpr (hs p hp).1.pos
    exact sub_nonneg.mpr (one_div_le_one_div_of_le (by norm_num : (0:ℝ)<1)
      (by exact_mod_cast l : (1:ℝ) ≤ p.totient) |>.trans (by norm_num))
  apply le_trans (b:=loss s * (∏ p ∈ s, (1+(p:ℝ)⁻¹))^2)
  · unfold loss
    rw [← prod_pow,← prod_mul_distrib]
    exact one_le_prod (fun p h => one_compare (hs p h).1 (hs p h).2.1)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
    (finite_euler s R rp (fun p h => ⟨(hs p h).1,(hs p h).2.2⟩)) _) (prod_nonneg lp)

lemma loss_pos {B : ℕ} {s : Finset ℕ} (hb : 5 ≤ B)
    (hs : ∀ q ∈ s, Nat.Prime q ∧ B < q) : 0 < loss s := by
  apply prod_pos
  intro q hq
  have b : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  exact lt_of_lt_of_le (sub_pos.mpr ((div_lt_one (by linarith : 0 < (B:ℝ))).mpr b)) (one_lb (hs q hq).2 (hs q hq).1 hb)

set_option maxHeartbeats 1300000 in
lemma many (B d : ℕ) (hb : 5 ≤ B) (hd : 1 ≤ d) (big : 100000000*d^4 ≤ B)
    (s : Finset ℕ) (hs : ∀ q ∈ s, q.Prime ∧ B < q ∧ q ≤ (B.factorial*B^10+1)^d) :
    (B:ℝ) ≤ (B:ℝ)^10 * (loss s)^2 := by
  let R := (B.factorial*B^10+1)^d
  have fp := Nat.factorial_pos B
  have rp : 1 < R := Nat.one_lt_pow (by omega) (by have := Nat.mul_pos fp (pow_pos (show 0 < B by omega) 10); omega)
  have b : 5 ≤ (B:ℝ) := by exact_mod_cast hb
  have a : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have bound : 2*(1+4*log R) ≤ 100*d*(B:ℝ)^2 := by
    have ch : (B.factorial:ℝ)*B^10+1 ≤ 2*((B:ℝ)^B*(B:ℝ)^10) := by
      have up : (B.factorial:ℝ) ≤ (B:ℝ)^B := by exact_mod_cast B.factorial_le_pow
      have pos : 1 ≤ (B.factorial:ℝ)*(B:ℝ)^10 := by exact_mod_cast (show 1 ≤ B.factorial * B^10 from Nat.mul_pos fp (pow_pos (show 0 < B by omega) 10))
      nlinarith only [pos,mul_le_mul_of_nonneg_right up (show (0:ℝ) ≤ (B:ℝ)^10 by positivity)]
    have e : log ((B.factorial:ℝ)*B^10+1) ≤ 12*(B:ℝ)^2 := by
      apply le_trans (log_le_log (by positivity) ch)
      rw [log_mul (by norm_num) (by positivity),log_mul (by positivity) (by positivity),log_pow,log_pow]
      push_cast
      nlinarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < B by positivity),Real.log_two_lt_d9]
    unfold R
    push_cast
    rw [log_pow]
    nlinarith only [mul_le_mul_of_nonneg_left e (Nat.cast_nonneg (α:=ℝ) d),
      one_le_mul_of_one_le_of_one_le a (show 1 ≤ (B:ℝ)^2 by nlinarith)]
  have l := loss_pos hb (s:=s) (fun q h => ⟨(hs q h).1,(hs q h).2.1⟩)
  have low := loss_lower s rp (fun q h => ⟨(hs q h).1,by have := (hs q h).2.1; omega,(hs q h).2.2⟩)
  have m : 1 ≤ loss s * (100*d*(B:ℝ)^2)^2 :=
    low.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀
      (by have := log_pos (show (1:ℝ) < R by exact_mod_cast rp); positivity) bound _) l.le)
  have m2 := pow_le_pow_left₀ (by norm_num) m 2
  have eb : 100000000*(d:ℝ)^4 ≤ B := by exact_mod_cast big
  calc
    (B:ℝ) ≤ B*(loss s * (100*d*(B:ℝ)^2)^2)^2 := by
      simpa using mul_le_mul_of_nonneg_left m2 (Nat.cast_nonneg (α:=ℝ) B)
    _ = (100000000*(d:ℝ)^4)*((B:ℝ)^9*(loss s)^2) := by ring
    _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right eb (show 0 ≤ (B:ℝ)^9*(loss s)^2 by positivity)]

lemma exceptions (s : Finset ℕ) {B n : ℕ} (hb : 5 ≤ B)
    (hs : ∀ q ∈ s, q.Prime ∧ B < q) (np : 0 < n) (size : n ≤ B^30) :
    (s.filter (· ∣ n)).card ≤ 30 := by
  let t := s.filter (· ∣ n)
  have st : t ⊆ n.primeFactors := by
    intro q hq
    obtain ⟨mem,d⟩ := mem_filter.mp hq
    exact Nat.mem_primeFactors.mpr ⟨(hs q mem).1,d,np.ne'⟩
  have div : (∏ q ∈ t, q) ∣ n :=
    dvd_trans (prod_dvd_prod_of_subset _ _ _ st) (Nat.prod_primeFactors_dvd n)
  have ge : B^t.card ≤ ∏ q ∈ t, q := by
    rw [← prod_const]
    apply Finset.prod_le_prod (fun _ _ => Nat.zero_le _)
    intro q hq
    exact (hs q (mem_filter.mp hq).1).2.le
  exact (Nat.pow_le_pow_iff_right (by omega : 1 < B)).mp
    ((ge.trans (Nat.le_of_dvd np div)).trans size)

set_option maxHeartbeats 1500000 in
lemma pair_ub {s : Finset ℕ} {B n : ℕ} (hb : 120 ≤ B)
    (hs : ∀ q ∈ s, q.Prime ∧ B < q) (np : 0 < n) (size : n ≤ B^30) :
    (∏ q ∈ s.filter (fun r => ¬r ∣ n), (1-2/(q.totient:ℝ))) ≤
      (1+120/(B:ℝ))*loss s ^ 2 := by
  let t := s.filter (· ∣ n)
  let u := s.filter fun r => ¬r ∣ n
  have b : 120 ≤ (B:ℝ) := by exact_mod_cast hb
  have ct : t.card ≤ 30 := exceptions s (by omega) hs np size
  have l : (1-1/(B:ℝ))^t.card ≤ loss t := by
    rw [← prod_const]
    apply Finset.prod_le_prod
    · intro q _
      exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr (by linarith))
    intro q hq
    have := hs q (mem_filter.mp hq).1
    exact one_lb this.2 this.1 (by omega)
  have a : (1-1/(B:ℝ))^t.card ≥ 0 := by
    apply pow_nonneg
    exact sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < (B:ℝ))).mpr (by linarith))
  have g : 1-60/(B:ℝ) ≤ loss t^2 := by
    apply le_trans _ (pow_le_pow_left₀ a l 2)
    rw [← pow_mul,sub_eq_add_neg]
    apply le_trans _ (one_add_mul_le_pow (by
      have : 1/(B:ℝ) ≤ 1 := (div_le_iff₀ (by positivity)).mpr (by linarith)
      linarith) _)
    have c : (t.card:ℝ) ≤ 30 := by exact_mod_cast ct
    push_cast; field_simp; linarith
  have h : 1 ≤ (1+120/(B:ℝ))*loss t^2 := by
    apply le_trans _ (mul_le_mul_of_nonneg_left g (show 0 ≤ 1+120/(B:ℝ) by positivity))
    field_simp; nlinarith
  have eq : loss s = loss t * loss u := (prod_filter_mul_prod_filter_not s (· ∣ n) _).symm
  rw [eq,mul_pow,← mul_assoc]
  apply le_trans _ (le_mul_of_one_le_left (sq_nonneg (loss u)) h)
  unfold loss u
  rw [← prod_pow]
  apply Finset.prod_le_prod
  · intro q hq
    obtain ⟨pr,gt⟩ := hs q (mem_filter.mp hq).1
    have t : 2 ≤ q.totient := by rw [Nat.totient_prime pr]; omega
    exact sub_nonneg.mpr ((div_le_one (by positivity : 0 < (q.totient:ℝ))).mpr (by exact_mod_cast t))
  intro q hq
  simp only [div_eq_mul_inv,one_mul]
  nlinarith [sq_nonneg ((q.totient:ℝ)⁻¹)]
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

private noncomputable def hit (s T : Finset ℕ) (h p : ℕ) : ℝ :=
  let u := s.filter (fun r => ¬r ∣ h)
  pass u {h} p - pass (u ∪ T) {h} p

open scoped Classical in
lemma hit_eq (s T : Finset ℕ) (h p : ℕ) :
    hit s T h p = if (∀ q ∈ s, ¬q ∣ h → ¬ q ∣ p+h) ∧ (∃ q ∈ T, q ∣ p+h)
      then 1 else 0 := by
  simp only [hit,pass,forall_mem_union,Finset.mem_filter,and_imp,Finset.mem_singleton,forall_eq]
  by_cases a : ∀ q ∈ s, ¬q ∣ h → ¬ q ∣ p+h
  · by_cases b : ∀ q ∈ T, ¬q ∣ p+h
    · simp_all
    push Not at b
    simp [b,show ¬(∀ q ∈ T, ¬q ∣ p+h) by simpa using b]
  simp [a]

lemma hit01 (s T : Finset ℕ) (h p : ℕ) :
    hit s T h p = 0 ∨ hit s T h p = 1 := by rw [hit_eq]; split <;> simp

lemma hit_avg {B : ℕ} (hb : 5 ≤ B) (s T : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ B < q) (dis : Disjoint s T)
    (h : ℕ) (ht : ∀ q ∈ T, q.Prime ∧ ¬q ∣ h) (tiny : loss T < 1 / B) :
    ∀ᶠ N in atTop, loss s * (1-1/(B:ℝ)) ≤ avg (hit s T h) N := by
  let u := s.filter (fun r => ¬r ∣ h)
  have su : u ⊆ s := filter_subset _ _
  have ok : ∀ q ∈ u, q.Prime ∧ ¬q ∣ h :=
    fun q hq => ⟨(hs q (su hq)).1,(mem_filter.mp hq).2⟩
  have lim : Tendsto (avg (hit s T h)) atTop (𝓝 (loss u - loss (u ∪ T))) := by
    apply ((one_limit u h ok).sub (one_limit (u ∪ T) h (by
      intro q hq
      exact (mem_union.mp hq).elim (ok q) (ht q)))).congr
    intro N
    simp only [avg,hit,u,sum_sub_distrib,sub_div]
  have low : loss s ≤ loss u := by
    apply prod_le_prod_of_subset_of_le_one su
    · intro q hq
      have := Nat.totient_pos.mpr (hs q hq).1.pos
      exact sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast this))
    intro q _ _
    exact sub_le_self _ (by positivity)
  have up : loss (u ∪ T) = loss u * loss T :=
    prod_union (Disjoint.mono_left su dis)
  apply (lim.eventually (lt_mem_nhds ?_)).mono
  · intro N hN; exact le_of_lt hN
  rw [up,← mul_one_sub]
  exact mul_lt_mul_of_le_of_lt_of_nonneg_of_pos low (by linarith)
    (sub_nonneg.mpr ((div_le_one (by positivity)).mpr (by exact_mod_cast (show 1 ≤ B by omega))))
    (loss_pos hb (fun r g => hs r (su g)))

lemma avg_mono {f g : ℕ → ℝ} (le : ∀ p, f p ≤ g p) (N : ℕ) : avg f N ≤ avg g N := by
  apply div_le_div_of_nonneg_right (sum_le_sum (fun p _ => le p))
  unfold pc; positivity

set_option maxHeartbeats 1300000 in
lemma joint {B : ℕ} (hb : 120 ≤ B) (s T : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ B < q)
    (i j : ℕ) (ip : 1 ≤ i) (jl : j ≤ B^10) (ij : i < j) :
    ∀ᶠ N in atTop, avg (fun p => hit s T (B.factorial*i) p * hit s T (B.factorial*j) p) N
      ≤ (1+121/(B:ℝ))*loss s^2 := by
  let n := i*j*(j-i)
  have np : 0 < n := Nat.mul_pos (Nat.mul_pos ip (by omega)) (by omega)
  have size : n ≤ B^30 := by
    rw [show B^30 = B^10*B^10*B^10 by ring]
    exact Nat.mul_le_mul (Nat.mul_le_mul (by omega) jl) (by omega)
  let u := s.filter (fun r => ¬r ∣ n)
  let a := B.factorial*i
  let b := B.factorial*j
  have ab : a ≠ b := (Nat.mul_lt_mul_of_pos_left ij (Nat.factorial_pos B)).ne
  have ok (r) (hr : r ∈ u) : r.Prime ∧ ¬r ∣ a ∧ ¬r ∣ b ∧ ¬a ≡ b [MOD r] := by
    obtain ⟨mem,nd⟩ := mem_filter.mp hr
    obtain ⟨pr,gt⟩ := hs r mem
    have nf := pr.coprime_factorial_of_lt gt
    unfold n at nd
    rw [pr.dvd_mul,pr.dvd_mul,not_or,not_or] at nd
    refine ⟨pr,fun h => nd.1.1 (nf.dvd_of_dvd_mul_left h),
      fun h => nd.1.2 (nf.dvd_of_dvd_mul_left h),fun e => nd.2 ?_⟩
    exact (Nat.modEq_iff_dvd' ij.le).mp (Nat.ModEq.cancel_left_of_coprime nf e)
  have l := two_limit u a b ab ok
  have lim : (∏ q ∈ u, (1-2/(q.totient:ℝ))) < (1+121/(B:ℝ))*loss s^2 := by
    apply lt_of_le_of_lt (pair_ub hb hs np size)
    have h := loss_pos (by omega : 5 ≤ B) hs
    exact mul_lt_mul_of_pos_right (add_lt_add_right (div_lt_div_of_pos_right
      (by norm_num : (120:ℝ)<121) (by positivity : 0 < (B:ℝ))) _) (by positivity)
  filter_upwards [l.eventually (gt_mem_nhds lim)] with N hN
  apply le_trans _ (le_of_lt hN)
  apply avg_mono
  intro p
  change hit s T a p * hit s T b p ≤ pass u {a,b} p
  have nn : 0 ≤ pass u {a,b} p := by unfold pass; split <;> norm_num
  rw [hit_eq,hit_eq]
  split_ifs with ha hboth
  · rw [one_mul]
    apply le_of_eq
    symm
    apply if_pos
    intro q hq h hh
    obtain ⟨_,na,nb,_⟩ := ok q hq
    have mem := (mem_filter.mp hq).1
    simp only [mem_insert,mem_singleton] at hh
    rcases hh with rfl|rfl
    · exact ha.1 q mem na
    exact hboth.1 q mem nb
  all_goals simpa

lemma avg_sum (I : Finset ℕ) (f : ℕ → ℕ → ℝ) (N : ℕ) :
    avg (fun p => ∑ i ∈ I, f i p) N = ∑ i ∈ I, avg (f i) N := by
  simp only [avg,← sum_div]
  rw [sum_comm]

lemma avg_const (N : ℕ) (h : 0 < pc N) (c : ℝ) : avg (fun _ => c) N = c := by
  rw [avg,sum_const,nsmul_eq_mul]
  change pc N*c / pc N = c
  field_simp

lemma second (I : Finset ℕ) (f : ℕ → ℕ → ℝ) (N : ℕ) (pos : 0 < pc N)
    (diag : ∀ i ∈ I, ∀ p, f i p = 0 ∨ f i p = 1)
    (c : ℝ) (ch : 0 ≤ c)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i < j → avg (fun p => f i p * f j p) N ≤ c) :
    avg (fun p => (∑ i ∈ I, f i p)^2) N ≤ I.card*(1+I.card*c) := by
  have g (i) (hi : i ∈ I) (j) (hj : j ∈ I) :
      avg (fun p => f i p * f j p) N ≤ (if i = j then 1 else 0)+c := by
    rcases lt_trichotomy i j with ij|rfl|ji
    · simpa [ij.ne] using cross i hi j hj ij
    · rw [if_pos rfl]
      apply le_trans _ (le_add_of_nonneg_right ch)
      rw [← avg_const N pos 1]
      apply avg_mono
      intro p
      rcases diag i hi p with h|h <;> simp [h]
    · simp only [if_neg ji.ne',zero_add]
      simpa only [mul_comm] using cross j hj i hi ji
  have h (p : ℕ) : (∑ i ∈ I, f i p)^2 = ∑ i ∈ I, ∑ j ∈ I, f i p * f j p := by
    rw [sq,sum_mul]; simp_rw [mul_sum]
  simp_rw [h]
  rw [avg_sum I (fun i p => ∑ j ∈ I, f i p * f j p)]
  rw [← nsmul_eq_mul,← sum_const]
  apply sum_le_sum
  intro i hi
  rw [avg_sum I (fun j p => f i p * f j p)]
  exact (sum_le_sum (g i hi)).trans_eq (by simp [sum_add_distrib,hi])

open scoped Classical
set_option maxHeartbeats 1500000 in
lemma variance (I : Finset ℕ) (f : ℕ → ℕ → ℝ) (N : ℕ) (pos : 0 < pc N)
    (diag : ∀ i ∈ I, ∀ p, f i p = 0 ∨ f i p = 1) (a b : ℝ)
    (ap : 0 < a) (bp : 0 < b) (mass : b ≤ I.card*a^2)
    (first : ∀ i ∈ I, a*(1-1/b) ≤ avg (f i) N)
    (cross : ∀ i ∈ I, ∀ j ∈ I, i < j → avg (fun p => f i p * f j p) N ≤ (1+121/b)*a^2) :
    avg (fun p => if ∀ i ∈ I, f i p = 0 then 1 else 0) N ≤ 124 / b := by
  classical
  let L : ℝ := I.card
  let X (p : ℕ) := ∑ i ∈ I, f i p
  let w (p : ℕ) : ℝ := if ∀ i ∈ I, f i p = 0 then 1 else 0
  have lp : 0 < L := pos_of_mul_pos_left (bp.trans_le mass) (sq_nonneg _)
  have f1 : L*(a*(1-1/b)) ≤ avg X N := by
    unfold X
    rw [avg_sum]
    simpa [L] using sum_le_sum first
  have f2 : avg (fun p => X p^2) N ≤ L*(1+L*((1+121/b)*a^2)) :=
    second I f N pos diag _ (by positivity) cross
  have lo : (L*a)^2 * avg w N ≤ avg (fun p => X p^2 - 2*(L*a)*X p + (L*a)^2) N := by
    rw [show (L*a)^2 * avg w N = avg (fun p => (L*a)^2*w p) N by
      simp only [avg,← mul_sum,mul_div_assoc]]
    apply avg_mono
    intro p
    unfold w
    split_ifs with h
    · have eq : X p = 0 := sum_eq_zero h
      simp [eq]
    · nlinarith [sq_nonneg (X p - L*a)]
  have eq : avg (fun p => X p^2 - 2*(L*a)*X p + (L*a)^2) N =
      avg (fun p => X p^2) N - 2*(L*a)*avg X N + (L*a)^2 := by
    conv_rhs => rhs; rw [← avg_const N pos ((L*a)^2)]
    simp only [avg,sum_add_distrib,sum_sub_distrib,← mul_sum,add_div,sub_div,mul_div_assoc]
  rw [eq] at lo
  change avg w N ≤ _
  apply le_of_mul_le_mul_left _ (show 0 < (L*a)^2 by positivity)
  have rem : L ≤ L^2*a^2/b := by
    rw [le_div_iff₀ bp]
    nlinarith only [mul_le_mul_of_nonneg_left mass lp.le]
  simp only [div_eq_mul_inv] at rem f1 f2 ⊢
  nlinarith only [lo,rem,f2,mul_le_mul_of_nonneg_left f1 (mul_pos lp ap).le]

lemma pc_inf : Tendsto pc atTop atTop :=
  (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting).congr fun x => (pc_eq x).symm

lemma miss {B : ℕ} (hb : 120 ≤ B) (s T : Finset ℕ)
    (hs : ∀ q ∈ s, q.Prime ∧ B < q) (dis : Disjoint s T)
    (ht : ∀ i ∈ Icc 1 (B^10), ∀ q ∈ T, q.Prime ∧ ¬q ∣ B.factorial*i)
    (tiny : loss T < 1 / B) (mass : (B:ℝ) ≤ (B:ℝ)^10 * loss s^2) :
    ∀ᶠ N in atTop, avg (fun p => if ∀ i ∈ Icc 1 (B^10), hit s T (B.factorial*i) p = 0
      then 1 else 0) N ≤ 124 / (B:ℝ) := by
  let I := Icc 1 (B^10)
  let f (i) := hit s T (B.factorial*i)
  have small : 5 ≤ B := by omega
  have one : ∀ᶠ N in atTop, ∀ i ∈ I, loss s*(1-1/(B:ℝ)) ≤ avg (f i) N :=
    (eventually_all_finset I).mpr fun i hi => hit_avg small s T hs dis _ (ht i hi) tiny
  have two : ∀ᶠ N in atTop, ∀ i ∈ I, ∀ j ∈ I, i < j →
      avg (fun p => f i p * f j p) N ≤ (1+121/(B:ℝ))*loss s^2 := by
    refine (eventually_all_finset I).mpr fun i hi => (eventually_all_finset I).mpr fun j hj => ?_
    by_cases h : i < j
    · exact (joint hb s T hs i j (mem_Icc.mp hi).1 (mem_Icc.mp hj).2 h).mono fun _ e _ => e
    exact Eventually.of_forall fun _ h' => (h h').elim
  filter_upwards [one,two,pc_inf.eventually_gt_atTop 0] with N first cross pos
  convert variance I f N pos (fun _ _ _ => hit01 ..) _ _ (loss_pos small hs)
    (by positivity) (by simpa [I,Nat.card_Icc] using mass) first cross using 1
  congr 2
  funext p
  exact ite_congr rfl (fun _ => rfl) (fun _ => rfl)

lemma good {B R d p h e : ℕ} (bound : (h+1)^d ≤ R)
    (fac : B.factorial ∣ h) (T : Finset ℕ) (ht : ∀ q ∈ T, q.Prime ∧ R < q)
    (pr : p.Prime) (large : R + T.sup id + (T.sup id)^e + 4 < p)
    (ok : hit ((Ioc B R).filter Nat.Prime) T h p ≠ 0) :
    4 ≤ p+h ∧ ¬(p+h).Prime ∧ (p+h).minFac^e ≤ p+h ∧ (h+1)^d < (p+h).minFac := by
  rw [hit_eq] at ok
  split_ifs at ok with y
  · obtain ⟨avoid,q,hq,dv⟩ := y
    have le : q ≤ T.sup id := le_sup (f:=id) hq
    refine ⟨by omega,fun he => ?_,?_,?_⟩
    · rcases he.eq_one_or_self_of_dvd q dv with e|e
      · exact (ht q hq).1.ne_one e
      omega
    · have hq' := (Nat.minFac_le_of_dvd (ht q hq).1.two_le dv).trans le
      exact (Nat.pow_le_pow_left hq' e).trans (by omega)
    by_contra! hsmall
    let r := (p+h).minFac
    have rp : r.Prime := Nat.minFac_prime (by omega)
    have rd : r ∣ p+h := Nat.minFac_dvd _
    have rl : r ≤ R := hsmall.trans bound
    have nd : ¬r ∣ h := by
      intro dr
      have u := pr.eq_one_or_self_of_dvd r ((Nat.dvd_add_left dr).mp rd)
      rcases u with e|e
      · exact rp.ne_one e
      omega
    have lt : B < r := lt_of_not_ge fun hr => nd ((Nat.dvd_factorial rp.pos hr).trans fac)
    exact avoid r (mem_filter.mpr ⟨mem_Ioc.mpr ⟨lt,rl⟩,rp⟩) nd rd
  exact (ok rfl).elim

lemma exception_bound {U : ℕ} {f : ℕ → ℝ} (P : ℕ → Prop) [DecidablePred P]
    (nn : ∀ p, 0 ≤ f p) (cover : ∀ p, p.Prime → U < p → P p → 1 ≤ f p)
    (N : ℕ) :
    (↑(((Icc 1 N).filter Nat.Prime).filter P).card : ℝ) / pc N ≤ U / pc N + avg f N := by
  rw [avg,← add_div]
  apply div_le_div_of_nonneg_right _ (by unfold pc; positivity)
  let A := (Icc 1 N).filter Nat.Prime
  let g (p : ℕ) : ℝ := if p ≤ U then 1 else 0
  have sm : ∑ p ∈ A, g p ≤ U := by
    have sb : A.filter (· ≤ U) ⊆ Icc 1 U := by
      intro p hp
      obtain ⟨m,l⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp m).1).1,l⟩
    simp only [g,← sum_filter,sum_const,nsmul_eq_mul,mul_one]
    exact_mod_cast (card_le_card sb).trans (by simp [Nat.card_Icc])
  apply le_trans _ (add_le_add_left sm _)
  rw [← sum_add_distrib]
  have count : (↑(A.filter P).card : ℝ) = ∑ p ∈ A, if P p then (1:ℝ) else 0 := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,mul_one]
  rw [count]
  apply sum_le_sum
  intro p hp
  have := nn p
  unfold g
  split_ifs with a b <;> first | linarith | exact le_trans (cover p (mem_filter.mp hp).2 (by omega) a) (by linarith)

/- For fixed powers d and e and any fixed lower cutoff on even shifts, the exceptional
primes have relative density zero. There is no congruence condition on the primes. -/
set_option maxHeartbeats 2000000 in
theorem exceptional (K d e : ℕ) (hd : 1 ≤ d) (P : ℕ → Prop) [DecidablePred P]
    (bad : ∀ p, p.Prime → P p → ∀ h : ℕ, K ≤ h → h % 2 = 0 →
      4 ≤ p+h → ¬(p+h).Prime → (p+h).minFac^e ≤ p+h → (p+h).minFac ≤ (h+1)^d) :
    Tendsto (fun N => (↑(((Icc 1 N).filter Nat.Prime).filter P).card : ℝ) / Nat.primeCounting N)
      atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨B,hb,hk,big,be⟩ := ((eventually_ge_atTop (120:ℕ)).and
    ((eventually_ge_atTop K).and ((eventually_ge_atTop (100000000*d^4)).and
      ((tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop (248/ε))))).exists
  let R := (B.factorial*B^10+1)^d
  let s := (Ioc B R).filter Nat.Prime
  let I := Icc 1 (B^10)
  have bp : 0 < (B:ℝ) := by positivity
  obtain ⟨T,ht,tiny⟩ := tiny_loss R (show 0 < 1 / (B:ℝ) by positivity)
  have hs (q) (hq : q ∈ s) : q.Prime ∧ B < q ∧ q ≤ R :=
    ⟨(mem_filter.mp hq).2,mem_Ioc.mp (mem_filter.mp hq).1⟩
  have dis : Disjoint s T := Finset.disjoint_left.mpr fun q hq hq' =>
    (not_lt.mpr (hs q hq).2.2) (ht q hq').2
  have bounds (i) (hi : i ∈ I) :
      K ≤ B.factorial*i ∧ B.factorial*i < R ∧ (B.factorial*i+1)^d ≤ R := by
    obtain ⟨l,r⟩ := mem_Icc.mp hi
    have le : B.factorial*i+1 ≤ B.factorial*B^10+1 :=
      Nat.add_le_add_right (Nat.mul_le_mul_left _ r) _
    have hl := (hk.trans (Nat.self_le_factorial B)).trans (Nat.le_mul_of_pos_right _ l)
    exact ⟨hl,le.trans (Nat.le_self_pow (by omega) _),Nat.pow_le_pow_left le d⟩
  have ok (i) (hi : i ∈ I) (q) (hq : q ∈ T) : q.Prime ∧ ¬q ∣ B.factorial*i := by
    have m := Nat.mul_pos (Nat.factorial_pos B) (mem_Icc.mp hi).1
    exact ⟨(ht q hq).1,fun v =>
      (not_le.mpr ((bounds i hi).2.1.trans (ht q hq).2)) (Nat.le_of_dvd m v)⟩
  have negligible := miss hb s T (fun q hq => ⟨(hs q hq).1,(hs q hq).2.1⟩) dis ok tiny
    (many B d (by omega) hd big s hs)
  let U := R + T.sup id + (T.sup id)^e + 4
  have lim : Tendsto (fun N => (U:ℝ) / pc N) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop pc_inf
  filter_upwards [negligible,lim.eventually (gt_mem_nhds (half_pos ep))] with N hn un
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (by positivity),← pc_eq]
  have lt : 124/(B:ℝ) < ε/2 := by rw [div_lt_iff₀ ep] at be; rw [div_lt_iff₀ bp]; nlinarith
  refine lt_of_le_of_lt ?_ (show U / pc N + 124/(B:ℝ) < ε by linarith)
  refine le_trans ?_ (add_le_add_right hn ((U:ℝ)/pc N))
  apply exception_bound (U:=U) P
  · intro p; split <;> norm_num
  intro p pr large badp
  apply le_of_eq
  symm
  apply if_pos
  intro i hi
  by_contra v
  obtain ⟨a,_,b⟩ := bounds i hi
  obtain ⟨g,npr,ub,rough⟩ := good (e:=e) b (dvd_mul_right _ i) T ht pr large v
  exact (not_le.mpr rough) (bad p pr badp _ a
    (Nat.mod_eq_zero_of_dvd ((Nat.dvd_factorial (by decide : 0 < 2) (by omega : 2 ≤ B)).trans
      (dvd_mul_right _ i))) g npr ub)

lemma two_primes {n : ℕ} (hn : 4 ≤ n) (np : ¬n.Prime) (big : n < n.minFac^3) :
    ∃ r : ℕ, r.Prime ∧ n.minFac ≤ r ∧ r < n.minFac^2 ∧ n = n.minFac*r := by
  let r := n / n.minFac
  have eq : n.minFac*r = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have le : n.minFac ≤ r := Nat.minFac_le_div (by omega) np
  have sm : r < n.minFac^2 := by
    apply lt_of_mul_lt_mul_left' (a:=n.minFac)
    rw [eq,← pow_succ']
    exact big
  refine ⟨r,?_,le,sm,eq.symm⟩
  have rp := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  by_contra nr
  have dr : r ∣ n := ⟨n.minFac,by rw [mul_comm,eq]⟩
  have h := Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
    ((Nat.minFac_dvd r).trans dr)
  exact sm.not_ge ((Nat.pow_le_pow_left h 2).trans (Nat.minFac_sq_le_self (by omega) nr))

lemma product_min {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (le : q ≤ r) :
    (q*r).minFac = q := by
  have l := Nat.mul_le_mul hq.two_le hr.two_le
  have pr := Nat.minFac_prime (by omega : q*r ≠ 1)
  apply le_antisymm (Nat.minFac_le_of_dvd hq.two_le (dvd_mul_right _ _))
  rcases pr.dvd_mul.mp (Nat.minFac_dvd _) with h|h
  · exact le_of_eq ((hq.eq_one_or_self_of_dvd _ h).resolve_left pr.ne_one).symm
  exact le.trans_eq ((hr.eq_one_or_self_of_dvd _ h).resolve_left pr.ne_one).symm

lemma small_obstruction {p : ℕ} (hp : p.Prime) (big : 10 < p) (res : p % 3 = 2)
    (small : (p+2).minFac ≤ 9) : 5 ∣ p+2 ∨ 7 ∣ p+2 := by
  have pr := Nat.minFac_prime (by omega : p+2 ≠ 1)
  have dv := Nat.minFac_dvd (p+2)
  have odd : ¬2 ∣ p := fun d => by have := hp.eq_one_or_self_of_dvd _ d; omega
  have l := pr.two_le
  generalize (p+2).minFac = q at pr dv small l
  interval_cases q <;> omega

/-- The actual exceptions to finding a shift with a small enough least factor.
The size bound is additional to the lower bound required by the problem. -/
theorem sparse (E : ℕ → Prop) [DecidablePred E]
    (he : ∀ p, E p → ∀ h : ℕ, 2 ≤ h → h % 2 = 0 →
      (p+h).minFac^3 ≤ p+h → (p+h).minFac ≤ (h+1)^2) :
    Tendsto (fun N => (↑(((Icc 1 N).filter Nat.Prime).filter E).card : ℝ) / Nat.primeCounting N)
      atTop (𝓝 0) :=
  exceptional 2 2 3 (by decide) E fun p _ ep h l ev _ _ => he p ep h l ev

/-- On the sparse set, a witness is exactly a balanced product of two primes. -/
theorem residual {p h : ℕ} (big : 10 < p) (l : 2 ≤ h)
    (missed : (p+h).minFac^3 ≤ p+h → (p+h).minFac ≤ (h+1)^2) :
    (¬(p+h).Prime ∧ (h+1)^2 < (p+h).minFac) ↔
      ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ (h+1)^2 < q ∧ q ≤ r ∧ r < q^2 ∧ p+h = q*r := by
  constructor
  · rintro ⟨np,hi⟩
    obtain ⟨r,pr,le,lt,e⟩ := two_primes (by omega) np
      (lt_of_not_ge fun z => hi.not_ge (missed z))
    exact ⟨_,r,Nat.minFac_prime (by omega),pr,hi,le,lt,e⟩
  rintro ⟨q,r,hq,hr,g,le,_,e⟩
  rw [e,product_min hq hr le]
  exact ⟨Nat.not_prime_mul hq.ne_one hr.ne_one,g⟩

end Shift

namespace Shift
open Finset Filter
open scoped Topology Classical

/-- Count failures of the original question for 3 ≤ n < X, compared with π(X). -/
theorem erdos681_almost_all :
    Tendsto (fun X => (↑((Ico 3 X).filter (fun n =>
      ¬∃ k : ℕ, 0 < k ∧ 4 ≤ n+k ∧ ¬(n+k).Prime ∧ k^2 < (n+k).minFac)).card : ℝ)
        / Nat.primeCounting X) atTop (𝓝 0) := by
  let P (n : ℕ) := ¬∃ k : ℕ, 0 < k ∧ 4 ≤ n+k ∧ ¬(n+k).Prime ∧ k^2 < (n+k).minFac
  let E (p : ℕ) := 4 ≤ p ∧ P (p-1)
  have ex := exceptional 2 2 3 (by decide) E (by
    intro p _ ep h _ _ bound np _
    by_contra! hi
    have e : p-1+(h+1) = p+h := by have := ep.1; omega
    exact ep.2 ⟨h+1,by omega,by rw [e]; exact ⟨bound,np,hi⟩⟩)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ex
  · intro X; dsimp; positivity
  intro X
  apply div_le_div_of_nonneg_right _ (by positivity)
  have le : ((Ico 3 X).filter P).card ≤ (((Icc 1 X).filter Nat.Prime).filter E).card := by
    refine card_le_card_of_injOn (fun n => n+1) ?_ (fun _ _ _ _ he => Nat.add_right_cancel he)
    intro n hn
    obtain ⟨mem,fail⟩ := mem_filter.mp hn
    obtain ⟨ln,un⟩ := mem_Ico.mp mem
    have pr : (n+1).Prime := by
      by_contra np
      have l := (Nat.minFac_prime (by omega : n+1 ≠ 1)).two_le
      exact fail ⟨1,by decide,by omega,np,by norm_num; omega⟩
    dsimp only
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,by omega⟩,pr⟩,
      by omega,by simpa using fail⟩
  apply Nat.cast_le.mpr
  refine le_trans (le_of_eq (congrArg Finset.card ?_)) le
  ext n
  simp [P]
end Shift
open Finset Filter
open scoped Topology Classical

def H1 : Prop :=
  ∀ E : ℕ → Prop,
    (∀ p, E p → ∀ h : ℕ, 2 ≤ h → h % 2 = 0 →
      (p+h).minFac^3 ≤ p+h → (p+h).minFac ≤ (h+1)^2) →
    Tendsto (fun N => (↑(((Icc 1 N).filter Nat.Prime).filter E).card : ℝ) / Nat.primeCounting N)
      atTop (𝓝 0) →
    ∃ P : ℕ, ∀ p : ℕ, P < p → p.Prime → p % 3 = 2 → E p → (p+2).Prime →
      ∃ h q r : ℕ, 6 ≤ h ∧ h % 2 = 0 ∧ q.Prime ∧ r.Prime ∧
        (h+1)^2 < q ∧ q ≤ r ∧ r < q^2 ∧ p+h = q*r

def H2 : Prop :=
  ∀ E : ℕ → Prop,
    (∀ p, E p → ∀ h : ℕ, 2 ≤ h → h % 2 = 0 →
      (p+h).minFac^3 ≤ p+h → (p+h).minFac ≤ (h+1)^2) →
    Tendsto (fun N => (↑(((Icc 1 N).filter Nat.Prime).filter E).card : ℝ) / Nat.primeCounting N)
      atTop (𝓝 0) →
    ∃ P : ℕ, ∀ p : ℕ, P < p → p.Prime → p % 3 = 2 → E p → (5 ∣ p+2 ∨ 7 ∣ p+2) →
      ∃ h q r : ℕ, 6 ≤ h ∧ h % 2 = 0 ∧ q.Prime ∧ r.Prime ∧
        (h+1)^2 < q ∧ q ≤ r ∧ r < q^2 ∧ p+h = q*r

theorem main : H1 → H2 → OMA.R_Erdos681_erdos_681_R1.H2 := by
  intro twins blocked
  let E (p : ℕ) := ∀ h : ℕ, 2 ≤ h → h % 2 = 0 →
    (p+h).minFac^3 ≤ p+h → (p+h).minFac ≤ (h+1)^2
  have thin := Shift.sparse E (fun _ z => z)
  obtain ⟨P,hP⟩ := twins E (fun _ z => z) thin
  obtain ⟨Q,hQ⟩ := blocked E (fun _ z => z) thin
  refine ⟨max 10 (max P Q),?_⟩
  intro p large hp res
  have big : 10 < p := by omega
  suffices w : ∃ h : ℕ, 2 ≤ h ∧ h % 2 = 0 ∧ ¬(p+h).Prime ∧ (h+1)^2 < (p+h).minFac by
    obtain ⟨h,l,ev,npr,rough⟩ := w
    have hc : (p+h).Composite := ⟨by omega,npr⟩
    exact ⟨h,l,ev,OMA.R_Erdos681_erdos_681_R1.fourth_root hc rough,hc,rough⟩
  by_cases ep : E p
  · by_cases early : (p+2).minFac ≤ 9 ∨ (p+2).Prime
    · have pair : ∃ h q r : ℕ, 6 ≤ h ∧ h % 2 = 0 ∧ q.Prime ∧ r.Prime ∧
            (h+1)^2 < q ∧ q ≤ r ∧ r < q^2 ∧ p+h = q*r := by
        by_cases prime : (p+2).Prime
        · exact hP p (by omega) hp res ep prime
        exact hQ p (by omega) hp res ep (Shift.small_obstruction hp big res (early.resolve_right prime))
      obtain ⟨h,q,r,l,ev,t⟩ := pair
      exact ⟨h,by omega,ev,(Shift.residual big (by omega : 2 ≤ h) (ep h (by omega) ev)).mpr ⟨q,r,t⟩⟩
    push Not at early
    exact ⟨2,by decide,by decide,early.2,early.1⟩
  unfold E at ep
  push Not at ep
  obtain ⟨h,l,ev,small,rough⟩ := ep
  refine ⟨h,l,ev,?_,rough⟩
  intro pr
  rw [pr.minFac_eq] at small
  have a : 1 < p+h := by omega
  exact small.not_gt (by simpa using Nat.pow_lt_pow_right a (show 1 < 3 by decide))

end OMA.R_Erdos681_erdos_681_R1_H2_R1
