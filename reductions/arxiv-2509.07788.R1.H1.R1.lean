import OMAReductions.R_arxiv_2509_07788_R1
import Mathlib

-- Reduction arxiv-2509.07788.R1.H1.R1 of step arxiv-2509.07788.R1.H1
-- Credit: @Falcury
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/188912
-- The diagonal profile and its elementary expression are from @ordinarybob.
-- We use the public profile theorems below and prove pole avoidance using RH.

namespace OMA.R_arxiv_2509_07788_R1_H1_R1

open OMA.S_arxiv_2509_07788 Filter Metric Set
open scoped Topology BigOperators

-- Only the positive part of the real discrepancy is needed on the outer circle.
lemma upper_inside {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2))
    {w : ℂ} (hw : w ∈ ball (0:ℂ) (5/4)) :
    (f w).re ≤ 11 * Real.circleAverage (fun z => max (f z).re 0) 0 (3/2) := by
  let k := fun z : ℂ => (‖z‖^2 - ‖w‖^2) / ‖z-w‖^2
  have hw' : ‖w‖ < 5/4 := mem_ball_zero_iff.mp hw
  have hn {z : ℂ} (hz : z ∈ sphere (0:ℂ) |(3/2:ℝ)|) : ‖z‖ = 3/2 := by
    simpa [mem_sphere, abs_of_pos (by norm_num : (0:ℝ) < 3/2)] using hz
  have hdist {z : ℂ} (hz : z ∈ sphere (0:ℂ) |(3/2:ℝ)|) : 0 < ‖z-w‖ :=
    by linarith [hn hz, norm_sub_norm_le z w]
  have hc : ContinuousOn f (sphere (0:ℂ) |(3/2:ℝ)|) :=
    hf.continuousOn.mono (sphere_subset_ball (by norm_num))
  have hk : ContinuousOn k (sphere (0:ℂ) |(3/2:ℝ)|) := by
    apply ContinuousOn.div (by fun_prop) (by fun_prop)
    exact fun z hz => pow_ne_zero _ (hdist hz).ne'
  have hg : ContinuousOn (fun z => k z • f z) (sphere (0:ℂ) |(3/2:ℝ)|) := hk.smul hc
  have hd : DiffContOnCl ℂ f (ball 0 (3/2)) :=
    hf.diffContOnCl_ball (closedBall_subset_ball (by norm_num))
  have hmean : Real.circleAverage (fun z => k z • f z) 0 (3/2) = f w := by
    simpa only [sub_zero, k] using hd.circleAverage_poissonKernel_smul'
      (show w ∈ ball (0:ℂ) (3/2) from mem_ball_zero_iff.mpr (by linarith))
  have ha : ContinuousOn (fun z => max (f z).re 0) (sphere (0:ℂ) |(3/2:ℝ)|) :=
    (Complex.continuous_re.comp_continuousOn hc).sup continuousOn_const
  change Complex.reCLM (f w) ≤ (11:ℝ) • _
  rw [← hmean, ← Complex.reCLM.circleAverage_comp_comm hg.circleIntegrable',
    ← Real.circleAverage_fun_smul]
  apply Real.circleAverage_mono (Complex.continuous_re.comp_continuousOn hg).circleIntegrable'
    ((continuousOn_const (c := (11:ℝ))).smul ha).circleIntegrable'
  intro z hz
  change (k z • f z).re ≤ 11 * max (f z).re 0
  rw [Complex.smul_re, smul_eq_mul]
  have hpos : 0 ≤ k z := by
    apply div_nonneg _ (sq_nonneg _)
    nlinarith [hn hz, norm_nonneg w]
  have hle : k z ≤ 11 := by
    apply (div_le_iff₀ (pow_pos (hdist hz) 2)).mpr
    rw [hn hz]
    have h1 : 3/2 - ‖w‖ ≤ ‖z-w‖ := by linarith [hn hz, norm_sub_norm_le z w]
    have h2 := pow_le_pow_left₀ (by linarith : 0 ≤ 3/2 - ‖w‖) h1 2
    nlinarith [mul_nonneg (show 0 ≤ 3/2 - ‖w‖ by linarith)
      (show 0 ≤ 5/4 - ‖w‖ by linarith)]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hpos).trans
    (mul_le_mul_of_nonneg_right hle (le_max_right _ _))

-- The value at zero fixes the imaginary constant left undetermined by real parts.
lemma unit_bound {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2)) (h0 : f 0 = 0)
    {δ : ℝ} (hd : 0 < δ)
    (hu : Real.circleAverage (fun z => max (f z).re 0) 0 (3/2) ≤ δ) :
    Real.circleAverage (fun z => ‖f z‖) 0 1 ≤ 88 * δ := by
  have hc : ContinuousOn f (sphere (0:ℂ) |(1:ℝ)|) :=
    hf.continuousOn.mono (sphere_subset_ball (by norm_num))
  apply Real.circleAverage_mono_on_of_le_circle hc.norm.circleIntegrable'
  intro w hw
  have hn : ‖w‖ = 1 := by simpa [mem_sphere] using hw
  have hmap : MapsTo f (ball 0 (5/4)) {z | z.re ≤ 11 * δ} := by
    intro z hz
    exact (upper_inside hf hz).trans (mul_le_mul_of_nonneg_left hu (by norm_num))
  have hb := Complex.borelCaratheodory_zero (show 0 < 11*δ by positivity)
    (hf.mono (ball_subset_ball (by norm_num : (5:ℝ)/4 ≤ 2))) hmap (by norm_num)
    (show w ∈ ball (0:ℂ) (5/4) from mem_ball_zero_iff.mpr (by rw [hn]; norm_num)) h0
  rw [hn] at hb
  exact hb.trans_eq (by ring)

lemma clip (x K : ℝ) (hK : 1 ≤ K) :
    max x 0 ≤ K * min (max x 0) 1 + max (x-K) 0 := by
  rcases le_total (max x 0) 1 with h|h
  · rw [min_eq_left h]
    nlinarith [le_max_right x 0, le_max_right (x-K) 0]
  · rw [min_eq_right h, mul_one]
    exact max_le (by linarith [le_max_left (x-K) 0]) (by linarith [le_max_right (x-K) 0])

lemma combine {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball 0 2)) {K : ℝ} (hK : 1 ≤ K) :
    Real.circleAverage (fun z => max (f z).re 0) 0 (3/2) ≤
      K * Real.circleAverage (fun z => min (max (f z).re 0) 1) 0 (3/2) +
      Real.circleAverage (fun z => max ((f z).re - K) 0) 0 (3/2) := by
  have hc : ContinuousOn (fun z => (f z).re) (sphere (0:ℂ) |(3/2:ℝ)|) :=
    Complex.continuous_re.comp_continuousOn (hf.continuousOn.mono (sphere_subset_ball (by norm_num)))
  have hb := hc.sup (continuousOn_const (c := (0:ℝ)))
  have h1 : ContinuousOn (fun z => K • min (max (f z).re 0) 1) (sphere (0:ℂ) |(3/2:ℝ)|) :=
    (continuousOn_const (c := K)).smul (hb.inf (continuousOn_const (c := (1:ℝ))))
  have h2 : ContinuousOn (fun z => max ((f z).re - K) 0) (sphere (0:ℂ) |(3/2:ℝ)|) :=
    (hc.sub (continuousOn_const (c := K))).sup (continuousOn_const (c := (0:ℝ)))
  rw [← smul_eq_mul (a := K), ← Real.circleAverage_fun_smul,
    ← Real.circleAverage_fun_add h1.circleIntegrable' h2.circleIntegrable']
  exact Real.circleAverage_mono hb.circleIntegrable' (h1.add h2).circleIntegrable'
    (fun z _ => clip (f z).re K hK)

lemma transfer {F : ℝ → ℂ → ℂ}
    (hreg : ∀ᶠ T in atTop, DifferentiableOn ℂ (F T) (ball 0 2) ∧ F T 0 = 0)
    (hlow : Tendsto (fun T => Real.circleAverage
      (fun z => min (max (F T z).re 0) 1) 0 (3/2)) atTop (𝓝 0))
    (hhigh : ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T in atTop,
      Real.circleAverage (fun z => max ((F T z).re - K) 0) 0 (3/2) ≤ ε) :
    Tendsto (fun T => Real.circleAverage (fun z => ‖F T z‖) 0 1) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨K,hK,hhi⟩ := hhigh (ε/200) (by positivity)
  have hlo := (hlow.const_mul K).eventually (gt_mem_nhds
    (show K * 0 < ε/200 by rw [mul_zero]; positivity))
  filter_upwards [hreg,hlo,hhi] with T ht h1 h2
  have h3 := combine ht.1 hK
  have h4 := unit_bound ht.1 ht.2 (show 0 < ε/100 by positivity)
    (h3.trans (by linarith))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg
    (Real.circleAverage_nonneg_of_nonneg (fun z _ => norm_nonneg (F T z)))]
  linarith

/-- Bounded test for one-sided convergence in measure on the outer circle. -/
def H1 : Prop :=
  RiemannHypothesis → ∀ n : ℕ,
    let S := fun (T : ℝ) (w : ℂ) =>
      (∑ᶠ z ∈ criticalZeros T, (multiplicity z : ℂ) *
        riemannZeta (z + w / (Real.log (T / (2 * Real.pi)) : ℂ)) ^ (n+1)) /
        (totalMultiplicity T : ℂ)
    let P := fun w : ℂ => ∑' m : ℕ, (-w) ^ m / (m.factorial : ℂ) / (n.factorial : ℂ) /
      (↑(n+m+1) : ℂ) / (↑(n+m+2) : ℂ)
    let F := fun T w => S T w - w ^ (n+1) * P w
    Tendsto (fun T => Real.circleAverage
      (fun z => min (max (F T z).re 0) 1) 0 (3/2)) atTop (𝓝 0)

/-- Only positive real excursions require tail control. -/
def H2 : Prop :=
  RiemannHypothesis → ∀ n : ℕ,
    let S := fun (T : ℝ) (w : ℂ) =>
      (∑ᶠ z ∈ criticalZeros T, (multiplicity z : ℂ) *
        riemannZeta (z + w / (Real.log (T / (2 * Real.pi)) : ℂ)) ^ (n+1)) /
        (totalMultiplicity T : ℂ)
    let P := fun w : ℂ => ∑' m : ℕ, (-w) ^ m / (m.factorial : ℂ) / (n.factorial : ℂ) /
      (↑(n+m+1) : ℂ) / (↑(n+m+2) : ℂ)
    let F := fun T w => S T w - w ^ (n+1) * P w
    ∀ ε : ℝ, 0 < ε → ∃ K : ℝ, 1 ≤ K ∧ ∀ᶠ T in atTop,
      Real.circleAverage (fun z => max ((F T z).re - K) 0) 0 (3/2) ≤ ε

lemma finite_strip (T : ℝ) : (criticalZeros T).Finite := by
  refine ((isCompact_closedBall (0 : ℂ) (1 + |T|)).inter_riemannZetaZeros_finite).subset ?_
  rintro z ⟨hz,ha,hb,hc,hd⟩
  refine ⟨?_,hz⟩
  rw [mem_closedBall, dist_zero_right]
  have e := Complex.norm_le_abs_re_add_abs_im z
  rw [abs_of_pos ha, abs_of_pos hc] at e
  linarith [le_abs_self T]

lemma shift_regular (rh : RiemannHypothesis) (n : ℕ) :
    let S := fun (T : ℝ) (w : ℂ) =>
      (∑ᶠ z ∈ criticalZeros T, (multiplicity z : ℂ) *
        riemannZeta (z + w / (Real.log (T / (2 * Real.pi)) : ℂ)) ^ (n+1)) /
        (totalMultiplicity T : ℂ)
    let P := fun w : ℂ => ∑' m : ℕ, (-w) ^ m / (m.factorial : ℂ) / (n.factorial : ℂ) /
      (↑(n+m+1) : ℂ) / (↑(n+m+2) : ℂ)
    let F := fun T w => S T w - w ^ (n+1) * P w
    ∀ᶠ T in atTop, DifferentiableOn ℂ (F T) (ball 0 2) ∧ F T 0 = 0 := by
  intro S P F
  have hp : DifferentiableOn ℂ P (ball 0 2) :=
    (OMA.R_arxiv_2509_07788_R1.profile_checked n).1
  have hscale : Tendsto (fun T : ℝ => Real.log (T / (2 * Real.pi))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Filter.tendsto_id.atTop_div_const (by positivity : 0 < 2 * Real.pi))
  filter_upwards [hscale.eventually_gt_atTop 4] with T ht
  let L := Real.log (T / (2 * Real.pi))
  have hl : 4 < L := ht
  have pole (z : ℂ) (hz : z ∈ criticalZeros T) (w : ℂ) (hw : w ∈ ball (0:ℂ) 2) :
      z + w / (L:ℂ) ≠ 1 := by
    obtain ⟨h0,_,_,hi,_⟩ := hz
    have hr : z.re = 1/2 := by
      apply rh z h0
      · rintro ⟨k,rfl⟩
        simp at hi
      · rintro rfl
        simp at hi
    have hsmall : ‖w / (L:ℂ)‖ < 1/2 := by
      rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < L)]
      exact (div_lt_iff₀ (by linarith : 0 < L)).mpr (by linarith [mem_ball_zero_iff.mp hw])
    intro e
    have er := congrArg Complex.re e
    rw [Complex.add_re, Complex.one_re] at er
    linarith [Complex.re_le_norm (w / (L:ℂ))]
  have hs : DifferentiableOn ℂ (S T) (ball 0 2) := by
    unfold S
    simp_rw [finsum_mem_eq_finite_toFinset_sum _ (finite_strip T)]
    apply DifferentiableOn.div_const
    apply DifferentiableOn.fun_sum
    intro z hz
    apply DifferentiableOn.const_mul
    apply DifferentiableOn.pow
    intro w hw
    have hz' : z ∈ criticalZeros T := by simpa using hz
    exact (differentiableAt_riemannZeta (pole z hz' w hw)).comp_differentiableWithinAt w (by fun_prop)
  have hzero : S T 0 = 0 := by
    unfold S
    rw [finsum_mem_eq_finite_toFinset_sum _ (finite_strip T)]
    rw [Finset.sum_eq_zero, zero_div]
    intro z hz
    have hz' : z ∈ criticalZeros T := by simpa using hz
    simp [hz'.1]
  exact ⟨hs.sub ((differentiableOn_id.pow _).mul hp), by simp [F, hzero]⟩

theorem main : H1 → H2 → OMA.R_arxiv_2509_07788_R1.H1 := by
  intro h₁ h₂ rh n
  left
  let S := fun (T : ℝ) (w : ℂ) =>
      (∑ᶠ z ∈ criticalZeros T, (multiplicity z : ℂ) *
        riemannZeta (z + w / (Real.log (T / (2 * Real.pi)) : ℂ)) ^ (n+1)) /
        (totalMultiplicity T : ℂ)
  let P := fun w : ℂ => ∑' m : ℕ, (-w) ^ m / (m.factorial : ℂ) / (n.factorial : ℂ) /
      (↑(n+m+1) : ℂ) / (↑(n+m+2) : ℂ)
  let F := fun T w => S T w - w ^ (n+1) * P w
  have ht := transfer (F := F) (shift_regular rh n) (h₁ rh n) (h₂ rh n)
  apply ht.congr'
  filter_upwards with T
  apply Real.circleAverage_congr_sphere
  intro w hw
  have hn : ‖w‖ = 1 := by simpa [mem_sphere] using hw
  have hw0 : w ≠ 0 := norm_ne_zero_iff.mp (by rw [hn]; norm_num)
  let E := fun k : ℕ => ∑ j ∈ Finset.range (k+1), w^j / (j.factorial : ℂ)
  have he : w ^ (n+1) * P w = (w - (↑(n+1) : ℂ) + Complex.exp (-w) *
      ((↑(n+1) : ℂ) * E (n+1) - w * E n)) / w := by
    apply (eq_div_iff hw0).mpr
    rw [mul_right_comm, ← pow_succ]
    exact OMA.R_arxiv_2509_07788_R1.profile_elementary n w
  dsimp only [F, S]
  rw [he, finsum_mem_eq_finite_toFinset_sum _ (finite_strip T)]
  rfl

end OMA.R_arxiv_2509_07788_R1_H1_R1
