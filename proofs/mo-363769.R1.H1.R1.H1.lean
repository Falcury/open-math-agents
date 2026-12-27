import OMAReductions.R_mo_363769_R1_H1_R1

-- Credit: @Falcury
/-!
Pointwise closedness of analytic families in several variables.

Use Schwarz's lemma n times, spending a radius δ at each step. After division by n!,
the jets lie in a product of compact balls. On a smaller ball their sums depend
continuously on the coefficients in the product topology. Analytic uniqueness
identifies these sums with the original functions, so the compact image also
contains the restrictions of all pointwise limits.

The domain can be any finite-dimensional complex normed space. Local upper
bounds on the envelope suffice, with no regularity needed outside the open set.
-/

namespace Envelope
open Set Filter Metric Topology
open scoped ContDiff ENNReal NNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
variable {x : E} {f : E → ℂ} {M R : ℝ} {r : ℝ≥0}

/-- Spend a width δ of the domain at each application of Schwarz. -/
lemma stairs (hf : AnalyticOnNhd ℂ f (ball x R))
    (hb : ∀ z ∈ ball x R, ‖f z‖ ≤ M) {δ : ℝ} (hd : 0 < δ)
    (n : ℕ) (y : E) (hy : dist y x + n * δ < R) :
    ‖iteratedFDeriv ℂ n f y‖ ≤ M * (2 / δ)^n := by
  induction n generalizing y with
  | zero =>
    rw [norm_iteratedFDeriv_zero,pow_zero,mul_one]
    exact hb y (by simpa using hy)
  | succ n ih =>
    push_cast at hy
    have inner (z : E) (hz : z ∈ ball y δ) : dist z x + n * δ < R := by
      rw [mem_ball] at hz
      linarith [dist_triangle z y x]
    have sub : ball y δ ⊆ ball x R := fun z hz => mem_ball.mpr (by
      linarith [inner z hz,show 0 ≤ (n:ℝ) * δ by positivity])
    have hdif := ((hf.iteratedFDeriv n).differentiableOn).mono sub
    rw [← norm_fderiv_iteratedFDeriv]
    have maps : MapsTo (iteratedFDeriv ℂ n f) (ball y δ)
        (closedBall (iteratedFDeriv ℂ n f y) (2 * (M * (2/δ)^n))) := by
      intro z hz
      rw [mem_closedBall,dist_eq_norm_sub]
      exact (norm_sub_le _ _).trans (by
        linarith [ih z (inner z hz),ih y (inner y (mem_ball_self hd))])
    exact (Complex.norm_fderiv_le_div_of_mapsTo_ball hdif maps hd).trans_eq (by
      rw [pow_succ];ring)

noncomputable def jets (f : E → ℂ) (x : E) : FormalMultilinearSeries ℂ E ℂ :=
  fun n => ((n.factorial : ℂ)⁻¹) • iteratedFDeriv ℂ n f x

lemma bound (hf : AnalyticOnNhd ℂ f (ball x R)) (hM : 0 ≤ M)
    (hb : ∀ z ∈ ball x R, ‖f z‖ ≤ M) (hr : 0 < (r:ℝ))
    (small : 2 * Real.exp 1 * r < R) (n : ℕ) : ‖jets f x n‖ ≤ M / (r:ℝ)^n := by
  have he := Real.exp_pos 1
  unfold jets
  rw [norm_smul,norm_inv,Complex.norm_natCast]
  rcases n.eq_zero_or_pos with e|hn
  · subst n
    simpa using hb x (mem_ball_self (show 0 < R by exact lt_trans (by positivity) small))
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  let δ := 2 * Real.exp 1 * r / n
  have hd : 0 < δ := by unfold δ;positivity
  have h := stairs hf hb hd n x (by
    rw [dist_self,zero_add];unfold δ; rw [mul_div_cancel₀ _ hn'.ne'];exact small)
  have ex := Real.pow_div_factorial_le_exp n hn'.le n
  rw [show Real.exp n = Real.exp 1 ^ n by rw [← Real.exp_nat_mul,mul_one]] at ex
  have eq : 2 / δ = n / (Real.exp 1 * r) := by unfold δ;field_simp
  calc
    _ ≤ (n.factorial : ℝ)⁻¹ * (M * (2 / δ)^n) := by gcongr
    _ = M / (r:ℝ)^n * (((n:ℝ)^n / n.factorial) / (Real.exp 1)^n) := by
      rw [eq,div_pow,mul_pow]
      ring
    _ ≤ M / (r:ℝ)^n := mul_le_of_le_one_right (by positivity)
      ((div_le_one (by positivity)).mpr ex)


abbrev Coeff (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (n : ℕ) :=
  ContinuousMultilinearMap ℂ (fun _ : Fin n => E) ℂ

lemma coeff_fin [FiniteDimensional ℂ E] (n : ℕ) : FiniteDimensional ℂ (Coeff E n) := by
  induction n with
  | zero =>
    let e := continuousMultilinearCurryFin0 ℂ E ℂ
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective
  | succ n ih =>
    let : FiniteDimensional ℂ (Coeff E n) := ih
    let e := continuousMultilinearCurryLeftEquiv ℂ (fun _ : Fin (n+1) => E) ℂ
    have : FiniteDimensional ℂ (E →L[ℂ] Coeff E n) := by infer_instance
    exact FiniteDimensional.of_injective e.toLinearEquiv.toLinearMap e.injective

def box (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] (M : ℝ) (r : ℝ≥0) :
    Set (∀ n, Coeff E n) := {p | ∀ n : ℕ, ‖p n‖ ≤ M / (r:ℝ)^n}

lemma compact [FiniteDimensional ℂ E] : IsCompact (box E M r) := by
  let D := fun n : ℕ => closedBall (0 : Coeff E n) (M / (r:ℝ)^n)
  have hc : ∀ n, IsCompact (D n) := by
    intro n
    let := coeff_fin (E := E) n
    let := FiniteDimensional.proper ℂ (Coeff E n)
    exact isCompact_closedBall _ _
  simpa only [D,mem_closedBall,dist_zero_right,box] using isCompact_pi_infinite hc

lemma rad {p : FormalMultilinearSeries ℂ E ℂ} (hr : 0 < (r:ℝ)) (hp : p ∈ box E M r) :
    (r:ℝ≥0∞) ≤ p.radius :=
  p.le_radius_of_bound M fun n => (le_div_iff₀ (by positivity)).mp (hp n)

noncomputable def evaluate (p : ∀ n, Coeff E n) (z : ball (0:E) (r:ℝ)) := (show FormalMultilinearSeries ℂ E ℂ from p).sum z

lemma evaluate_on (hr : 0 < (r:ℝ)) :
    ContinuousOn (evaluate (E := E) (r := r)) (box E M r) := by
  rw [continuousOn_pi]
  intro z
  have lt : ‖(z:E)‖ < (r:ℝ) := by simpa only [mem_ball,dist_zero_right] using z.property
  have sm := (summable_geometric_of_lt_one (show 0 ≤ ‖(z:E)‖ / (r:ℝ) by positivity)
    ((div_lt_one hr).mpr lt)).mul_left M
  refine continuousOn_tsum (f := fun n (p : ∀ n, Coeff E n) =>
    p n (fun _ => (z:E))) (fun n => ?_) sm ?_
  · exact ((continuous_apply n).eval continuous_const).continuousOn
  · intro n p hp
    apply ((p n).le_opNorm _).trans
    simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    calc
      _ ≤ M / (r:ℝ)^n * ‖(z:E)‖^n := mul_le_mul_of_nonneg_right (hp n) (by positivity)
      _ = M * (‖(z:E)‖ / (r:ℝ))^n := by rw [div_pow];ring


lemma agrees (hf : AnalyticAt ℂ f x) :
    (fun z => f (x + z)) =ᶠ[𝓝 0] (jets f x).sum := by
  obtain ⟨p,r,hp⟩ := hf
  filter_upwards [hp.eventually_hasSum] with y hy
  have eq (n : ℕ) : jets f x n (fun _ => y) = p n (fun _ => y) := by
    rw [jets,smul_apply,hp.iteratedFDeriv_eq_sum_of_completeSpace]
    simp only [Finset.sum_const,Finset.card_univ,Fintype.card_perm,Fintype.card_fin,
      nsmul_eq_mul,smul_eq_mul]
    exact inv_mul_cancel_left₀ (by exact_mod_cast n.factorial_ne_zero) _
  exact hy.tsum_eq.symm.trans (tsum_congr fun n => (eq n).symm)

lemma expansion (hf : AnalyticOnNhd ℂ f (ball x R)) (hr : 0 < (r:ℝ))
    (sub : (r:ℝ) ≤ R) (h : jets f x ∈ box E M r) :
    evaluate (jets f x) = fun z : ball (0:E) (r:ℝ) => f (x + z) := by
  have ha : AnalyticOnNhd ℂ (fun z => f (x + z)) (ball (0:E) (r:ℝ)) := by
    intro z hz
    have mem : x + z ∈ ball x R := by
      simpa [mem_ball,dist_eq_norm_sub] using ball_subset_ball sub hz
    exact (hf (x + z) mem).comp (f := fun z => x + z) (analyticAt_const.add analyticAt_id)
  have incl : ball (0:E) (r:ℝ) ⊆ eball (0:E) (jets f x).radius := by
    rw [← Metric.eball_coe]
    exact Metric.eball_subset_eball (rad hr h)
  have he := ha.eqOn_of_preconnected_of_eventuallyEq
    (FormalMultilinearSeries.analyticOnNhd.mono incl)
    (convex_ball (0:E) (r:ℝ)).isPreconnected (mem_ball_self hr)
    (agrees (hf x (mem_ball_self (hr.trans_le sub))))
  funext z
  exact (he z.property).symm

lemma localClosed [FiniteDimensional ℂ E] (S : Set (E → ℂ)) (hg : f ∈ closure S)
    (hR : 0 < R) (hM : 0 ≤ M) (hS : ∀ g ∈ S, AnalyticOnNhd ℂ g (ball x R) ∧
      ∀ z ∈ ball x R, ‖g z‖ ≤ M) : AnalyticAt ℂ f x := by
  obtain ⟨u,hu,hu'⟩ := exists_between (show 0 < R / (2 * Real.exp 1 + 1) by positivity)
  have lt := (lt_div_iff₀ (by positivity)).mp hu'
  let r : ℝ≥0 := ⟨u,hu.le⟩
  have hr : 0 < (r:ℝ) := hu
  have small : 2 * Real.exp 1 * r < R := by change 2 * Real.exp 1 * u < R; nlinarith
  have sub : (r:ℝ) ≤ R := by
    change u ≤ R
    nlinarith [mul_pos (Real.exp_pos 1) hu]
  let T := fun (g : E → ℂ) (z : ball (0:E) (r:ℝ)) => g (x + z)
  have cont : Continuous T := continuous_pi fun z => continuous_apply _
  have K : IsCompact (evaluate (r := r) '' box E M r) :=
    compact.image_of_continuousOn (evaluate_on hr)
  have incl : S ⊆ T ⁻¹' (evaluate '' box E M r) := by
    intro g h
    obtain ⟨ha,hb⟩ := hS g h
    have hj : jets g x ∈ box E M r := bound ha hM hb hr small
    exact ⟨_,hj,expansion ha hr sub hj⟩
  obtain ⟨p,hp,eq⟩ := closure_minimal incl (K.isClosed.preimage cont) hg
  change FormalMultilinearSeries ℂ E ℂ at p
  refine ⟨p,r,rad hr hp,by exact_mod_cast (show 0 < r from hr),?_⟩
  intro y hy
  have he : p.sum y = f (x + y) := congrFun eq ⟨y,by rwa [← Metric.eball_coe]⟩
  rw [← he]
  exact p.hasSum (Metric.eball_subset_eball (rad hr hp) hy)

/-- Local upper bounds on B inside U suffice. Outside U we keep only pointwise constraints. -/
theorem closed_envelope [FiniteDimensional ℂ E] {U : Set E} (ho : IsOpen U) (B : E → ℝ)
    (boundB : ∀ x ∈ U, ∃ M : ℝ, ∀ᶠ z in 𝓝 x, B z ≤ M) :
    IsClosed {g : E → ℂ | ContDiffOn ℂ ω g U ∧ ∀ z, ‖g z‖ ≤ B z} := by
  let S := {g : E → ℂ | ContDiffOn ℂ ω g U ∧ ∀ z, ‖g z‖ ≤ B z}
  apply isClosed_of_closure_subset
  intro f hf
  have ha : AnalyticOnNhd ℂ f U := by
    intro x hx
    obtain ⟨M,hm⟩ := boundB x hx
    obtain ⟨R,hR,sub⟩ := Metric.mem_nhds_iff.mp (inter_mem (ho.mem_nhds hx) hm)
    apply localClosed S hf hR (le_max_left 0 M)
    intro g hg
    constructor
    · exact fun z hz => ((hg.1 z (sub hz).1).contDiffAt (ho.mem_nhds (sub hz).1)).analyticAt
    · exact fun z hz => (hg.2 z).trans (le_trans (sub hz).2 (le_max_right _ _))
  refine ⟨ha.contDiffOn ho.uniqueDiffOn,fun z => ?_⟩
  have hs : IsClosed {g : E → ℂ | ‖g z‖ ≤ B z} :=
    isClosed_le (continuous_apply z).norm continuous_const
  exact closure_minimal (s := S) (fun _ hg => hg.2 z) hs hf

theorem continuous_envelope [FiniteDimensional ℂ E] {U : Set E} (ho : IsOpen U)
    (B : E → ℝ) (hb : ContinuousOn B U) :
    IsClosed {g : E → ℂ | ContDiffOn ℂ ω g U ∧ ∀ z, ‖g z‖ ≤ B z} := by
  apply closed_envelope ho
  intro x hx
  refine ⟨B x + 1,?_⟩
  exact ((hb.continuousAt (ho.mem_nhds hx)).eventually
    (gt_mem_nhds (show B x < B x + 1 by linarith))).mono fun _ hz => le_of_lt hz

end Envelope

theorem OMA.solution : OMA.R_mo_363769_R1_H1_R1.H1 := by
  intro n U ho B hb
  exact Envelope.continuous_envelope ho B hb
