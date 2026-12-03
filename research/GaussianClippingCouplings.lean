import OMAStatements.S_mo_255436
import Mathlib

/-! An explicit obstruction to recovering clipped covariance from the original
covariance and marginal variances, even for equal standard Gaussian marginals. -/

noncomputable section
namespace GaussianClippingCouplings

open MeasureTheory ProbabilityTheory Set OMA.S_mo_255436
open scoped ENNReal NNReal

private abbrev G := gaussianReal 0 1
private def inside (t : ℝ) : Set ℝ := {x | |x| ≤ t}
private lemma measurable_inside (t : ℝ) : MeasurableSet (inside t) :=
  measurable_abs measurableSet_Iic

private def flip (t x : ℝ) : ℝ := if |x| ≤ t then x else -x
private lemma measurable_flip (t : ℝ) : Measurable (flip t) :=
  measurable_id.ite (measurable_inside t) measurable_neg

private lemma neg_law : G.map (fun x : ℝ => -x)=G := by
  simpa using gaussianReal_map_neg (μ:=0) (v:=1)

private lemma flip_law (t : ℝ) : G.map (flip t)=G := by
  let S := inside t
  have hm : MeasurableSet S := measurable_inside t
  ext s hs
  rw [Measure.map_apply (measurable_flip t) hs]
  have dec : flip t ⁻¹' s = (s ∩ S) ∪ ((fun x : ℝ => -x) ⁻¹' (s \ S)) := by
    ext x
    simp only [Set.mem_preimage,Set.mem_union,Set.mem_inter_iff,Set.mem_sdiff,flip,S,inside,
      Set.mem_ofPred_eq,abs_neg]
    split <;> tauto
  have dis : Disjoint (s ∩ S) ((fun x : ℝ => -x) ⁻¹' (s \ S)) := by
    apply Set.disjoint_left.mpr
    intro x hx hn
    exact hn.2 (by simpa only [S,inside,Set.mem_ofPred_eq,abs_neg] using hx.2)
  rw [dec,measure_union dis (measurable_neg (hs.diff hm)),
      ← Measure.map_apply measurable_neg (hs.diff hm),neg_law,measure_inter_add_sdiff _ hm]

private def graphLaw (f : ℝ → ℝ) : Measure (ℝ × ℝ) := G.map (fun x => (x,f x))

private lemma graph_marginals {f : ℝ → ℝ} (hf : Measurable f) (hl : G.map f=G) :
    (graphLaw f).map Prod.fst=G ∧ (graphLaw f).map Prod.snd=G := by
  have hm : Measurable (fun x : ℝ => (x,f x)) := measurable_id.prodMk hf
  constructor
  · rw [graphLaw,Measure.map_map measurable_fst hm]
    exact Measure.map_id
  · rw [graphLaw,Measure.map_map measurable_snd hm]
    exact hl

private def mix (p q r : ℝ≥0) (P Q R : Measure (ℝ × ℝ)) :=
  (p : ℝ≥0∞) • P + (q : ℝ≥0∞) • Q + (r : ℝ≥0∞) • R

private lemma mix_map (p q r : ℝ≥0) (hw : p+q+r=1) (P Q R : Measure (ℝ × ℝ))
    {f : ℝ × ℝ → ℝ} (hf : Measurable f) (hP : P.map f=G) (hQ : Q.map f=G)
    (hR : R.map f=G) : (mix p q r P Q R).map f=G := by
  simp only [mix,Measure.map_add _ _ hf, Measure.map_smul,hP,hQ,hR,← add_smul,
    ← ENNReal.coe_add,hw,ENNReal.coe_one,one_smul]

private lemma mix_integral (p q r : ℝ≥0) (P Q R : Measure (ℝ × ℝ)) (F : ℝ × ℝ → ℝ)
    (hP : Integrable F P) (hQ : Integrable F Q) (hR : Integrable F R) :
    (∫ x, F x ∂mix p q r P Q R) =
      p*(∫ x, F x ∂P) + q*(∫ x, F x ∂Q) + r*(∫ x, F x ∂ R) := by
  have hp := hP.smul_measure (c:=(p:ℝ≥0∞)) ENNReal.coe_ne_top
  have hq := hQ.smul_measure (c:=(q:ℝ≥0∞)) ENNReal.coe_ne_top
  have hr := hR.smul_measure (c:=(r:ℝ≥0∞)) ENNReal.coe_ne_top
  simp only [mix,integral_add_measure (hp.add_measure hq) hr,integral_add_measure hp hq,
    integral_smul_measure, ENNReal.coe_toReal,smul_eq_mul]

private lemma second_moment : (∫ x : ℝ, x^2 ∂G)=1 := by
  have h := variance_fun_id_gaussianReal (μ:=0) (v:=1)
  rw [variance_eq_integral (by fun_prop),integral_id_gaussianReal] at h
  simpa using h

private lemma int_sq : Integrable (fun x : ℝ => x^2) G := by
  have h : MemLp id 2 (gaussianReal 0 1) := by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  exact h.integrable_sq

private lemma clip_neg (x t : ℝ) (ht : 0 ≤ t) : clip (-x) t = -clip x t := by
  unfold clip
  rcases le_total x (-t) with hx | hx
  · rw [min_eq_left (by linarith : x ≤ t), max_eq_left hx,
      min_eq_right (by linarith : t ≤ -x), max_eq_right (by linarith)]
    ring
  · rcases le_total x t with hx' | hx'
    · rw [min_eq_left hx',max_eq_right hx,min_eq_left (by linarith),max_eq_right (by linarith)]
    · simp [min_eq_right hx',min_eq_left (show -x≤t by linarith),max_eq_right (show -t≤t by linarith),max_eq_left (show -x≤ -t by linarith)]

private lemma gaussian_interval_pos (a b : ℝ) (hab : a<b) : 0<G (Ioo a b) := by
  apply pos_iff_ne_zero.mpr
  intro hn
  have hv := gaussianReal_absolutelyContinuous' 0 (one_ne_zero : (1:ℝ≥0)≠0) hn
  rw [Real.volume_Ioo] at hv
  exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne' hv

private lemma graph_statistics (t : ℝ) (g : ℝ → ℝ) (hg : Measurable g)
    (hodd : ∀ x, g (-x) = -g x) (hL : MemLp g 2 G) (p q r : ℝ≥0) :
    let S := inside t
    let A := ∫ x in S, g x ^ 2 ∂G
    let B := ∫ x in Sᶜ, g x ^ 2 ∂G
    let P := mix p q r (graphLaw (flip t)) (graphLaw id) (graphLaw Neg.neg)
    (∫ z, g z.1 * g z.2 ∂P) = p*(A-B) + q*(A+B) - r*(A+B) := by
  classical
  dsimp only
  let S := inside t
  let W := fun x => g x ^ 2
  let F := fun z : ℝ × ℝ => g z.1*g z.2
  have hm : MeasurableSet S := measurable_inside t
  have hw : Integrable W G := hL.integrable_sq
  have hF : Measurable F := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
  have project (f : ℝ → ℝ) (hf : Measurable f) :
      (∫ z, F z ∂graphLaw f) = ∫ x, g x*g (f x) ∂G :=
    integral_map (measurable_id.prodMk hf).aemeasurable hF.aestronglyMeasurable
  have mkint (f : ℝ → ℝ) (hf : Measurable f) (hl : G.map f=G) :
      Integrable F (graphLaw f) := by
    have mp : MeasurePreserving f G G := ⟨hf,hl⟩
    exact (integrable_map_measure hF.aestronglyMeasurable (measurable_id.prodMk hf).aemeasurable).mpr
      (hL.integrable_mul (hL.comp_measurePreserving mp))
  have partition := integral_add_compl hm hw
  change _ + _ = ∫ x, W x ∂G at partition
  have hi : (∫ x, g x*g (flip t x) ∂G) =
      (∫ x in S, W x ∂G) - ∫ x in Sᶜ, W x ∂G := by
    have eqn : (fun x => g x*g (flip t x)) = S.piecewise W (fun x => -W x) := by
      ext x
      by_cases h : x ∈ S
      · have hh : |x|≤t := h
        simp [Set.piecewise,h,flip,hh,W,pow_two]
      · have hh : ¬|x|≤t := h
        simp [Set.piecewise,h,flip,hh,hodd,W,pow_two]
    have hn : IntegrableOn (fun x => -W x) Sᶜ G := hw.neg.integrableOn
    rw [eqn,integral_piecewise hm hw.integrableOn hn,integral_neg,sub_eq_add_neg]
  change (∫ z, F z ∂mix p q r (graphLaw _) (graphLaw _) (graphLaw _)) = _
  rw [mix_integral _ _ _ _ _ _ F (mkint _ (measurable_flip t) (flip_law t))
    (mkint id measurable_id Measure.map_id) (mkint _ measurable_neg neg_law),
    project _ (measurable_flip t),project id measurable_id,project _ measurable_neg,hi]
  simp only [id_eq,hodd,mul_neg,← sq,integral_neg]
  change _ + _*(∫ x, W x ∂G) + -(_*(∫ x, W x ∂G)) = _
  rw [← partition]
  ring

private lemma abs_clip_le (t x : ℝ) (ht : 0 ≤ t) : |clip x t| ≤ |x| := by
  unfold clip
  rcases le_total x (-t) with hx | hx
  · rw [min_eq_left (by linarith),max_eq_left hx,abs_neg,abs_of_nonneg ht,abs_of_nonpos (by linarith)]
    linarith
  · rcases le_total x t with hx' | hx'
    · simp [min_eq_left hx',max_eq_right hx]
    · rw [min_eq_right hx',max_eq_right (by linarith),abs_of_nonneg ht,abs_of_nonneg (ht.trans hx')]
      exact hx'

private lemma positive_parts (t : ℝ) (ht : 0<t) :
    0 < (∫ x in inside t, x^2 ∂G) ∧
    (∫ x in (inside t)ᶜ, (clip x t)^2 ∂G) < ∫ x in (inside t)ᶜ, x^2 ∂G := by
  have hL : MemLp id 2 (gaussianReal 0 1) := by simpa using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have hc : MemLp (fun x => clip x t) 2 G :=
    hL.of_le (by unfold clip; fun_prop) (ae_of_all _ (fun x => abs_clip_le t x ht.le))
  constructor
  · apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ (fun x : ℝ => sq_nonneg x))
      int_sq.integrableOn).mpr
    apply lt_of_lt_of_le (gaussian_interval_pos (t/2) t (by linarith)) (measure_mono ?_)
    intro x hx
    have hx0 : 0<x := by have := hx.1; linarith
    have hxt : x<t := hx.2
    simp [inside,Function.mem_support,abs_of_pos hx0,hx0.ne',hxt.le]
  · have hpos : 0 < ∫ x in (inside t)ᶜ, (x^2-(clip x t)^2) ∂G := by
      have hnon : ∀ x : ℝ, 0 ≤ x^2-(clip x t)^2 := by
        intro x
        apply sub_nonneg.mpr
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (abs_clip_le t x ht.le) 2
      apply (setIntegral_pos_iff_support_of_nonneg_ae (ae_of_all _ hnon)
        (int_sq.sub hc.integrable_sq).integrableOn).mpr
      apply lt_of_lt_of_le (gaussian_interval_pos (t+1) (t+2) (by linarith)) (measure_mono ?_)
      intro x hx
      have hx0 : t<x := by have := hx.1; linarith
      have hxt : x^2-t^2≠0 := by nlinarith
      simp [inside,Function.mem_support,clip,min_eq_right hx0.le,max_eq_right (by linarith : -t≤t),
        abs_of_pos (ht.trans hx0),hx0.not_ge,hxt]
    rw [integral_sub int_sq.integrableOn hc.integrable_sq.integrableOn] at hpos
    linarith

/-- For every positive clipping level there is a coupling of two standard
Gaussians with covariance zero and positive clipped covariance. Its clipped
covariance is the product of two explicit one-dimensional Gaussian integrals. -/
theorem zero_covariance_positive_clipped (t : ℝ) (ht : 0 < t) :
    ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
      μ.map Prod.fst=gaussianReal 0 1 ∧ μ.map Prod.snd=gaussianReal 0 1 ∧
      (∫ z, z.1*z.2 ∂μ)=0 ∧ 0 < (∫ z, clip z.1 t*clip z.2 t ∂μ) ∧
      (∫ z, clip z.1 t*clip z.2 t ∂μ) =
        (∫ x in {x : ℝ | |x| ≤ t}, x^2 ∂gaussianReal 0 1) *
          ((∫ x in ({x : ℝ | |x| ≤ t})ᶜ, x^2 ∂gaussianReal 0 1)-(∫ x in ({x : ℝ | |x| ≤ t})ᶜ, (clip x t)^2 ∂gaussianReal 0 1)) := by
  let S := inside t
  let A : ℝ≥0 := ⟨∫ x in S, x^2 ∂G, integral_nonneg (fun _ => sq_nonneg _)⟩
  let B : ℝ≥0 := ⟨∫ x in Sᶜ, x^2 ∂G, integral_nonneg (fun _ => sq_nonneg _)⟩
  let C := ∫ x in Sᶜ, (clip x t)^2 ∂G
  have hsum : (A:ℝ)+(B:ℝ)=1 := (integral_add_compl (measurable_inside _) int_sq).trans second_moment
  have hw : (1/2:ℝ≥0)+B/2+A/2=1 := by
    apply NNReal.eq
    push_cast
    linarith
  let μ := mix (1/2) (B/2) (A/2) (graphLaw (flip t)) (graphLaw id) (graphLaw Neg.neg)
  have f := graph_marginals (measurable_flip t) (flip_law t)
  have i := graph_marginals measurable_id (Measure.map_id (μ:=G))
  have n := graph_marginals measurable_neg neg_law
  have fst : μ.map Prod.fst=G := mix_map _ _ _ hw _ _ _ measurable_fst f.1 i.1 n.1
  have snd : μ.map Prod.snd=G := mix_map _ _ _ hw _ _ _ measurable_snd f.2 i.2 n.2
  have hP : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (μ.map Prod.fst) := fst ▸ inferInstanceAs (IsProbabilityMeasure G)
    exact Measure.isProbabilityMeasure_of_map Prod.fst
  have hL : MemLp id 2 G := by simpa [G] using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have hc : MemLp (fun x => clip x t) 2 G :=
    hL.of_le (by unfold clip; fun_prop) (ae_of_all _ (fun x => abs_clip_le t x ht.le))
  have H := graph_statistics t id measurable_id (by simp) hL (1/2) (B/2) (A/2)
  change (∫ z, z.1*z.2 ∂μ) = _ at H
  have hI : (∫ x in S, (clip x t)^2 ∂G)=(A:ℝ) := by
    apply setIntegral_congr_fun (measurable_inside t)
    intro x hx
    have h : |x|≤t := hx
    change (clip x t)^2=x^2
    rw [clip,min_eq_left (abs_le.mp h).2,max_eq_right (abs_le.mp h).1]
  have K := graph_statistics t (fun x => clip x t) (by unfold clip; fun_prop)
    (fun x => clip_neg x t ht.le) hc (1/2) (B/2) (A/2)
  change (∫ z, clip z.1 t*clip z.2 t ∂μ) = _ at K
  rw [hI] at K
  have T : (∫ z, clip z.1 t*clip z.2 t ∂μ)=(A:ℝ)*((B:ℝ)-C) := by
    rw [K]
    change ((1/2:ℝ≥0):ℝ)*((A:ℝ)-C)+((B/2:ℝ≥0):ℝ)*((A:ℝ)+C)-((A/2:ℝ≥0):ℝ)*((A:ℝ)+C) = _
    push_cast
    linear_combination ((C-(A:ℝ))/2) * hsum
  obtain ⟨ha,hb⟩ := positive_parts t ht
  refine ⟨μ,hP,fst,snd,?_,T.symm ▸ mul_pos ha (sub_pos.mpr hb),T⟩
  rw [H]
  change ((1/2:ℝ≥0):ℝ)*((A:ℝ)-(B:ℝ))+((B/2:ℝ≥0):ℝ)*((A:ℝ)+(B:ℝ))-((A/2:ℝ≥0):ℝ)*((A:ℝ)+(B:ℝ))=0
  push_cast
  rw [hsum]
  ring

/-- For fixed standard Gaussian marginals and ordinary covariance zero,
the attainable clipped covariances contain an interval around zero. -/
theorem clipped_covariances_contain_interval (t : ℝ) (ht : 0 < t) :
    ∃ D : ℝ, 0 < D ∧ ∀ c : ℝ, |c| ≤ D →
      ∃ μ : Measure (ℝ × ℝ), IsProbabilityMeasure μ ∧
        μ.map Prod.fst=gaussianReal 0 1 ∧ μ.map Prod.snd=gaussianReal 0 1 ∧
        (∫ z, z.1*z.2 ∂μ)=0 ∧ (∫ z, clip z.1 t*clip z.2 t ∂μ)=c := by
  obtain ⟨P,_,h₁,h₂,hzero,hpos,_⟩ := zero_covariance_positive_clipped t ht
  let D := ∫ z, clip z.1 t*clip z.2 t ∂P
  let R := fun z : ℝ × ℝ => (z.1,-z.2)
  have hR : Measurable R := measurable_fst.prodMk measurable_snd.neg
  let N := P.map R
  have n₁ : N.map Prod.fst=G := by
    rw [show N=P.map R from rfl, Measure.map_map measurable_fst hR]
    exact h₁
  have n₂ : N.map Prod.snd=G := by
    rw [show N=P.map R from rfl, Measure.map_map measurable_snd hR]
    change P.map ((fun x : ℝ => -x) ∘ Prod.snd)=G
    rw [← Measure.map_map measurable_neg measurable_snd,h₂,neg_law]
  have hD : 0 < D := hpos
  refine ⟨D,hD,?_⟩
  intro c hc
  let w := (1+c/D)/2
  have hw0 : 0≤w := by dsimp [w]; have := (le_div_iff₀ hD).mpr (show -1*D≤c by linarith [(abs_le.mp hc).1]); linarith
  have hw1 : w≤1 := by dsimp [w]; have := (div_le_iff₀ hD).mpr (show c≤1*D by linarith [(abs_le.mp hc).2]); linarith
  let p : ℝ≥0 := ⟨w,hw0⟩
  let q : ℝ≥0 := ⟨1-w,by linarith⟩
  have hw : p+q+0=1 := by apply NNReal.eq; change w+(1-w)+0=1; ring
  let μ := mix p q 0 P N P
  have fst : μ.map Prod.fst=G := mix_map _ _ _ hw _ _ _ measurable_fst h₁ n₁ h₁
  have snd : μ.map Prod.snd=G := mix_map _ _ _ hw _ _ _ measurable_snd h₂ n₂ h₂
  have prob : IsProbabilityMeasure μ := by
    have : IsProbabilityMeasure (μ.map Prod.fst) := fst ▸ inferInstanceAs (IsProbabilityMeasure G)
    exact Measure.isProbabilityMeasure_of_map Prod.fst
  have funint (g : ℝ → ℝ) (hg : Measurable g) (ho : ∀ x, g (-x) = -g x) (hL : MemLp g 2 G) :
      (∫ z, g z.1*g z.2 ∂μ)=(2*w-1)*(∫ z, g z.1*g z.2 ∂P) := by
    let F := fun z : ℝ × ℝ => g z.1*g z.2
    have hm : Measurable F := (hg.comp measurable_fst).mul (hg.comp measurable_snd)
    have integr (M : Measure (ℝ × ℝ)) (mf : M.map Prod.fst=G) (ms : M.map Prod.snd=G) :
        Integrable F M :=
      (hL.comp_measurePreserving (show MeasurePreserving Prod.fst M G from ⟨measurable_fst,mf⟩)).integrable_mul
        (hL.comp_measurePreserving (show MeasurePreserving Prod.snd M G from ⟨measurable_snd,ms⟩))
    have reflected_integral : (∫ z, F z ∂N)= -(∫ z, F z ∂P) := by
      rw [show N=P.map R from rfl,integral_map hR.aemeasurable hm.aestronglyMeasurable]
      simp only [F,R,ho,mul_neg,integral_neg]
    change (∫ z, F z ∂mix p q 0 P N P)=(2*w-1)*(∫ z, F z ∂P)
    rw [mix_integral _ _ _ _ _ _ F (integr P h₁ h₂) (integr N n₁ n₂) (integr P h₁ h₂),reflected_integral]
    change w*_+(1-w)*(-_)+0*_ = _
    ring
  have hid : MemLp id 2 G := by simpa [G] using memLp_id_gaussianReal (μ:=0) (v:=1) 2
  have hclip : MemLp (fun x => clip x t) 2 G :=
    hid.of_le (by unfold clip; fun_prop) (ae_of_all _ (fun x => abs_clip_le t x ht.le))
  refine ⟨μ,prob,fst,snd,?_,?_⟩
  · have H := funint id measurable_id (by simp) hid
    simpa only [id_eq,hzero,mul_zero] using H
  · rw [funint _ (by unfold clip; fun_prop) (fun x => clip_neg x t ht.le) hclip]
    change (2*((1+c/D)/2)-1)*D=c
    field_simp
    ring

end GaussianClippingCouplings
