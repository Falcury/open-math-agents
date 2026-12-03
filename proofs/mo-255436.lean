import OMAStatements.S_mo_255436
import Mathlib

/-! The two Gaussian marginals determine their individual mean-square clipping
errors. Cauchy–Schwarz then bounds the change in covariance for any coupling.
The statement and its RMS formula are due to @DanielSiwecki (PR #150533). -/

noncomputable section
namespace ClippedGaussian

open Set MeasureTheory ProbabilityTheory OMA.S_mo_255436
open scoped NNReal ENNReal

private abbrev phi := gaussianPDFReal 0 1
private abbrev G := gaussianReal 0 1

private lemma phi_eq (x : ℝ) :
    phi x = (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ)*x^2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  congr 2
  ring

private lemma phi_deriv (x : ℝ) : HasDerivAt phi (-x*phi x) x := by
  rw [show phi = fun z : ℝ => (Real.sqrt (2*Real.pi))⁻¹ * Real.exp (-(1/2 : ℝ)*z^2)
      from funext phi_eq]
  have h := (((hasDerivAt_id x).pow 2).const_mul (-(1/2 : ℝ))).exp.const_mul
    (Real.sqrt (2*Real.pi))⁻¹
  apply h.congr_deriv
  dsimp
  ring

private lemma int_moment (k : ℕ) : Integrable (fun x : ℝ => x^k*phi x) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := (1/2 : ℝ)) (by norm_num)
    (s := (k : ℝ)) (by have := Nat.cast_nonneg (α:=ℝ) k; linarith)
  have hc := h.const_mul (Real.sqrt (2*Real.pi))⁻¹
  convert hc using 1
  ext x
  rw [phi_eq, Real.rpow_natCast]
  ring

private lemma tail_integral (z : ℝ) : (∫ x in Ioi z, phi x) = tail z := by
  rw [tail, gaussianReal_apply_eq_integral 0 (one_ne_zero : (1:ℝ≥0) ≠ 0),
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg _ _))]

private lemma tail_residual (z : ℝ) :
    (∫ x in Ioi z, (x-z)^2*phi x) = (1+z^2)*tail z-z*phi z := by
  let F := fun x : ℝ => (x-2*z)*phi x
  let D := fun x : ℝ => phi x-x^2*phi x+(2*z)*(x*phi x)
  have h0 := integrable_gaussianPDFReal 0 1
  have h1 : Integrable (fun x : ℝ => x*phi x) := by simpa using int_moment 1
  have h2 := int_moment 2
  have hF : Integrable F := by
    convert h1.sub (h0.const_mul (2*z)) using 1
    ext x
    dsimp [F]
    ring
  have hD : Integrable D := (h0.sub h2).add (h1.const_mul (2*z))
  have hd (x : ℝ) : HasDerivAt F (D x) x := by
    apply (((hasDerivAt_id x).sub_const (2*z)).mul (phi_deriv x)).congr_deriv
    dsimp [D]
    ring
  have hi := integral_Ioi_of_hasDerivAt_of_tendsto' (a:=z) (fun x _ => hd x)
    hD.integrableOn (tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
      (a:=z) (fun x _ => hd x) hD.integrableOn hF.integrableOn)
  calc
    _ = ∫ x in Ioi z, ((1+z^2)*phi x-D x) := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro x _
      dsimp [D]
      ring
    _ = _ := by
      rw [integral_sub ((h0.const_mul _).integrableOn) hD.integrableOn,
        integral_const_mul, tail_integral, hi]
      dsimp [F]
      ring

private lemma std_L2 : MemLp (fun x : ℝ => x) 2 G := by
  change MemLp id 2 (gaussianReal 0 1)
  simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2

private lemma standard_error (z : ℝ) (hz : 0 ≤ z) :
    (∫ x, (x-clip x z)^2 ∂G) = 2*((1+z^2)*tail z-z*phi z) := by
  let W := fun x : ℝ => (max 0 (x-z))^2
  have hw : Integrable W G := by
    apply std_L2.integrable_sq.mono' (by dsimp [W]; fun_prop)
    apply ae_of_all
    intro x
    dsimp [W]
    rw [abs_of_nonneg (sq_nonneg _)]
    rcases le_total x z with h | h
    · simp [max_eq_left (sub_nonpos.mpr h),sq_nonneg]
    · rw [max_eq_right (sub_nonneg.mpr h)]
      nlinarith
  have negG : G.map (fun x : ℝ => -x)=G := by simpa using gaussianReal_map_neg (μ:=0) (v:=1)
  have neg_pres : MeasurePreserving (fun x : ℝ => -x) G G := ⟨by fun_prop,negG⟩
  have hin : (∫ x, W (-x) ∂G) = ∫ x, W x ∂G := by
    have := integral_map (μ:=G) (φ:=fun x : ℝ => -x) (f:=W) (by fun_prop) (by dsimp [W]; fun_prop)
    simpa only [negG] using this.symm
  have hpos : (∫ x, W x ∂G) = (1+z^2)*tail z-z*phi z := by
    rw [integral_gaussianReal_eq_integral_smul (one_ne_zero : (1:ℝ≥0) ≠ 0)]
    calc
      _ = ∫ x : ℝ, (Ioi z).indicator (fun u => (u-z)^2*phi u) x := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        by_cases hx : z<x
        · simp [W, hx, Set.indicator_of_mem, max_eq_right (sub_nonneg.mpr hx.le),mul_comm]
        · simp [W,hx,max_eq_left (sub_nonpos.mpr (le_of_not_gt hx))]
      _ = _ := by rw [integral_indicator measurableSet_Ioi,tail_residual]
  calc
    _ = ∫ x, (W x+W (-x)) ∂G := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      simp only [W,clip]
      rcases le_total x (-z) with h | h
      · rw [min_eq_left (by linarith),max_eq_left h,max_eq_left (by linarith),max_eq_right (by linarith)]
        ring
      · rcases le_total x z with h' | h'
        · rw [min_eq_left h',max_eq_right h,max_eq_left (by linarith),max_eq_left (by linarith)]
          ring
        · rw [min_eq_right h',max_eq_right (by linarith),max_eq_right (by linarith),max_eq_left (by linarith)]
          ring
    _ = _ := by
      have hwneg : Integrable (fun x : ℝ => W (-x)) G := neg_pres.integrable_comp_of_integrable hw
      rw [integral_add hw hwneg,hin,hpos]
      ring

private lemma clip_scale (s x z : ℝ) (hs : 0 < s) :
    clip (s*x) (s*z) = s*clip x z := by
  simp only [clip, mul_max_of_nonneg _ _ hs.le, mul_min_of_nonneg _ _ hs.le, mul_neg]

private lemma variance_error (v : ℝ≥0) (t : ℝ) (ht : 0 ≤ t) :
    (∫ x, (x-clip x t)^2 ∂gaussianReal 0 v) = (clippingRMS (Real.sqrt v) t)^2 := by
  by_cases hv : v=0
  · subst v
    simp [clippingRMS,clip,min_eq_left ht,max_eq_right (neg_nonpos.mpr ht)]
  let s := Real.sqrt (v : ℝ)
  have hsp : 0<s := Real.sqrt_pos.mpr (by exact_mod_cast (pos_iff_ne_zero.mpr hv))
  have hs2 : s^2=(v:ℝ) := Real.sq_sqrt v.coe_nonneg
  let z := t/s
  have hz : 0≤z := div_nonneg ht hsp.le
  have htz : s*z=t := by dsimp [z]; field_simp
  have hmap : G.map (fun x : ℝ => s*x)=gaussianReal 0 v := by
    rw [gaussianReal_map_const_mul, mul_zero, mul_one]
    congr 1
    exact NNReal.eq hs2
  have eqn : (∫ x, (x-clip x t)^2 ∂gaussianReal 0 v) =
      2*((s^2+t^2)*tail z-s*t*phi z) := by
    rw [← hmap, integral_map (by fun_prop) (by unfold clip; fun_prop)]
    calc
      _ = ∫ x, s^2*(x-clip x z)^2 ∂G := by
        apply integral_congr_ae
        apply ae_of_all
        intro x
        change (s*x-clip (s*x) t)^2=s^2*(x-clip x z)^2
        rw [← htz, clip_scale _ _ _ hsp]
        ring
      _ = _ := by rw [integral_const_mul,standard_error z hz,← htz]; ring
  have hnon : 0 ≤ ∫ x, (x-clip x t)^2 ∂gaussianReal 0 v := integral_nonneg (fun _ => sq_nonneg _)
  rw [eqn] at hnon
  change _ = (clippingRMS s t)^2
  rw [clippingRMS,if_neg hsp.ne', Real.sq_sqrt hnon, eqn]

private lemma abs_clip (x t : ℝ) (ht : 0 ≤ t) :
    |clip x t| ≤ t ∧ |clip x t| ≤ |x| := by
  unfold clip
  rcases le_total x (-t) with hx | hx
  · rw [min_eq_left (by linarith),max_eq_left hx, abs_neg,abs_of_nonneg ht,
        abs_of_nonpos (by linarith : x ≤ 0)]
    exact ⟨le_rfl,by linarith⟩
  · rcases le_total x t with hx' | hx'
    · rw [min_eq_left hx',max_eq_right hx]
      exact ⟨abs_le.mpr ⟨hx,hx'⟩,le_rfl⟩
    · rw [min_eq_right hx',max_eq_right (by linarith),abs_of_nonneg ht,abs_of_nonneg (ht.trans hx')]
      exact ⟨le_rfl,hx'⟩

private lemma cauchy {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    |∫ o, X o * Y o ∂μ| ≤ Real.sqrt (∫ o, X o ^ 2 ∂μ) * Real.sqrt (∫ o, Y o ^ 2 ∂μ) := by
  have H := integral_mul_norm_le_Lp_mul_Lq (μ:=μ) (f:=X) (g:=Y)
    Real.HolderConjugate.two_two (by simpa using hX) (by simpa using hY)
  calc
    _ ≤ ∫ o, ‖X o‖*‖Y o‖ ∂μ := by
      simpa only [Real.norm_eq_abs,abs_mul] using norm_integral_le_integral_norm (μ:=μ) (fun o => X o*Y o)
    _ ≤ _ := by
      simpa only [Real.sqrt_eq_rpow,Real.rpow_two,Real.norm_eq_abs,sq_abs] using H

private lemma rms_nonneg (s t : ℝ) : 0 ≤ clippingRMS s t := by
  unfold clippingRMS
  split <;> positivity

private lemma marginal {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (X : Ω → ℝ) (hX : Measurable X) (v : ℝ≥0) (hmap : μ.map X = gaussianReal 0 v)
    (t : ℝ) (ht : 0 ≤ t) :
    MemLp X 2 μ ∧ MemLp (fun o => clip (X o) t) 2 μ ∧
    Real.sqrt (∫ o, (X o)^2 ∂μ) = Real.sqrt v ∧
    Real.sqrt (∫ o, (X o-clip (X o) t)^2 ∂μ) = clippingRMS (Real.sqrt v) t ∧
    Real.sqrt (∫ o, (clip (X o) t)^2 ∂μ) ≤ Real.sqrt v := by
  have hp : MeasurePreserving X μ (gaussianReal 0 v) := ⟨hX,hmap⟩
  have hid : MemLp id 2 (gaussianReal 0 v) := by simpa using memLp_id_gaussianReal (μ:=0) (v:=v) 2
  have hL : MemLp X 2 μ := hid.comp_measurePreserving hp
  have hC : MemLp (fun o => clip (X o) t) 2 μ :=
    hL.of_le (by unfold clip; fun_prop) (ae_of_all _ (fun o => (abs_clip (X o) t ht).2))
  have hi : (∫ o, (X o)^2 ∂μ) = v := by
    have H := variance_fun_id_gaussianReal (μ:=0) (v:=v)
    rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at H
    simpa only [sub_zero] using
      (calc (∫ o, (X o)^2 ∂μ) = ∫ x : ℝ, x^2 ∂gaussianReal 0 v := by
              rw [← hmap, integral_map hX.aemeasurable (by fun_prop)]
            _ = _ := by simpa only [sub_zero] using H)
  refine ⟨hL,hC,congrArg Real.sqrt hi,?_,?_⟩
  · have eqn : (∫ o, (X o-clip (X o) t)^2 ∂μ) = ∫ x, (x-clip x t)^2 ∂gaussianReal 0 v := by
      rw [← hmap,integral_map hX.aemeasurable (by unfold clip; fun_prop)]
    rw [eqn,variance_error v t ht,Real.sqrt_sq (rms_nonneg _ _)]
  · apply Real.sqrt_le_sqrt
    rw [← hi]
    apply integral_mono hC.integrable_sq hL.integrable_sq
    intro o
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_clip (X o) t ht).2 2

end ClippedGaussian

open ClippedGaussian OMA.S_mo_255436 MeasureTheory ProbabilityTheory

theorem OMA.solution : type_of% @OMA.S_mo_255436.main := by
  intro μ v₁ v₂ α t hμ ht h₁ h₂ hα
  let : IsProbabilityMeasure μ := hμ
  let C₁ := fun o : ℝ × ℝ => clip o.1 t
  let C₂ := fun o : ℝ × ℝ => clip o.2 t
  obtain ⟨hX,hC₁,hv₁,he₁,hb₁⟩ := marginal Prod.fst measurable_fst v₁ h₁ t ht
  obtain ⟨hY,hC₂,hv₂,he₂,_⟩ := marginal Prod.snd measurable_snd v₂ h₂ t ht
  change |∫ o, C₁ o*C₂ o ∂μ| ≤ t^2 ∧
    |(∫ o, C₁ o*C₂ o ∂μ)-α| ≤ Real.sqrt v₂ * clippingRMS (Real.sqrt v₁) t +
      Real.sqrt v₁ * clippingRMS (Real.sqrt v₂) t
  constructor
  · have hh : ∀ᵐ o ∂μ, ‖C₁ o*C₂ o‖ ≤ t^2 := by
      apply ae_of_all
      intro o
      rw [Real.norm_eq_abs,abs_mul,pow_two]
      exact mul_le_mul (abs_clip _ _ ht).1 (abs_clip _ _ ht).1 (abs_nonneg _) ht
    simpa only [Real.norm_eq_abs,probReal_univ,mul_one] using norm_integral_le_of_norm_le_const hh
  · have i₁ : Integrable (fun o => (o.1-C₁ o)*o.2) μ := (hX.sub hC₁).integrable_mul hY
    have i₂ : Integrable (fun o => C₁ o*(o.2-C₂ o)) μ := hC₁.integrable_mul (hY.sub hC₂)
    have ixy : Integrable (fun o => o.1*o.2) μ := hX.integrable_mul hY
    have icc : Integrable (fun o => C₁ o*C₂ o) μ := hC₁.integrable_mul hC₂
    have hdiff : α-(∫ o, C₁ o*C₂ o ∂μ) =
        (∫ o, (o.1-C₁ o)*o.2 ∂μ)+(∫ o, C₁ o*(o.2-C₂ o) ∂μ) := by
      rw [← hα, ← integral_sub ixy icc, ← integral_add i₁ i₂]
      apply integral_congr_ae
      exact ae_of_all _ (fun o => by dsimp only; ring)
    rw [abs_sub_comm,hdiff]
    apply (abs_add_le _ _).trans
    have H₁ := cauchy (hX.sub hC₁) hY
    have H₂ := cauchy hC₁ (hY.sub hC₂)
    change |∫ o, (o.1-C₁ o)*o.2 ∂μ| ≤ _ at H₁
    change |∫ o, C₁ o*(o.2-C₂ o) ∂μ| ≤ _ at H₂
    simp only [Pi.sub_apply] at H₁ H₂
    rw [he₁,hv₂] at H₁
    rw [he₂] at H₂
    exact add_le_add (by simpa only [mul_comm] using H₁)
      (H₂.trans (mul_le_mul_of_nonneg_right hb₁ (rms_nonneg _ _)))
