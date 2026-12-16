import OMAReductions.R_wpc_exponential_closedness_R2

/-!
# Polynomial images of the graph of complex exponentiation

A scalar polynomial takes exactly the same values on the graph of exp as on
the ambient additive space times the torus. This holds simultaneously for
any family with disjoint coordinate blocks. Thus a possible obstruction to
the assigned step cannot even be cut out set-theoretically by such a family.
-/

-- Reduction wpc-exponential-closedness.R2.H2.R2 of step wpc-exponential-closedness.R2.H2
-- Credit: @Falcury

namespace OMA.R_wpc_exponential_closedness_R2_H2_R2

open OMA.S_wpc_exponential_closedness MvPolynomial


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8bd1827654f44508a16604eb5808ea6fa76503ff/proofs/wpc-exponential-closedness.R1.H1.lean#L444-L626 (via LTS Wiki)
private lemma exists_entire_log {h : ℂ → ℂ} (hh : Differentiable ℂ h) (hne : ∀ z, h z ≠ 0) :
    ∃ g : ℂ → ℂ, Differentiable ℂ g ∧ ∀ z : ℂ, Complex.exp (g z) = h z := by
  have hsc : IsSimplyConnected (Set.univ : Set ℂ) := by
    rw [IsSimplyConnected]
    exact (Homeomorph.Set.univ ℂ).toHomotopyEquiv.simplyConnectedSpace
  have hnot0 : (0 : ℂ) ∉ h '' Set.univ := by
    rintro ⟨z, _, hz⟩
    exact hne z hz
  obtain ⟨g, hg_cont, hcomp⟩ :=
    Complex.exists_continuousOn_eqOn_exp_comp hsc isOpen_univ hh.continuous.continuousOn hnot0
  have hg_all : ∀ z : ℂ, Complex.exp (g z) = h z := fun z => hcomp (Set.mem_univ z)
  have hg_diff : Differentiable ℂ g := fun z => by
    have hcont_at : ContinuousAt g z := hg_cont.continuousAt Filter.univ_mem
    have hderiv := (Complex.hasDerivAt_exp (g z)).of_comp_left hcont_at (hh z).hasDerivAt
      (Complex.exp_ne_zero (g z)) (Filter.Eventually.of_forall hg_all)
    exact hderiv.differentiableAt
  exact ⟨g, hg_diff, hg_all⟩

private lemma norm_le_of_re_le {w : ℂ} {M : ℝ} (hM : 0 < M) (hre : w.re ≤ M) :
    ‖w‖ ≤ ‖(2 * (M : ℂ)) - w‖ := by
  have hsq : ‖w‖ ^ 2 ≤ ‖(2 * (M : ℂ)) - w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat]
    nlinarith
  nlinarith [norm_nonneg w, norm_nonneg ((2 * (M : ℂ)) - w)]

private lemma borel_caratheodory_linear {g : ℂ → ℂ} (hg : Differentiable ℂ g)
    {A D : ℝ} (hD : 0 ≤ D) (hre : ∀ z : ℂ, (g z).re ≤ A + D * ‖z‖) :
    ∀ z : ℂ, g z = g 0 + deriv g 0 * z := by
  let g₁ : ℂ → ℂ := fun z => g z - g 0
  have hg₁ : Differentiable ℂ g₁ := hg.sub_const (g 0)
  have hg₁0 : g₁ 0 = 0 := sub_self (g 0)
  let A₁ : ℝ := max 1 (A - (g 0).re)
  have hA₁_pos : 0 < A₁ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hg₁_re : ∀ z : ℂ, (g₁ z).re ≤ A₁ + D * ‖z‖ := fun z => by
    have := hre z
    simp only [g₁, Complex.sub_re]
    linarith [le_max_right 1 (A - (g 0).re)]
  -- Linear norm bound on `g₁` via the Cayley transform + Schwarz lemma
  have hbound : ∀ z : ℂ, ‖g₁ z‖ ≤ 2 * A₁ + 2 * D * (2 * ‖z‖ + 1) := by
    intro z
    let R : ℝ := 2 * ‖z‖ + 1
    have hR : 0 < R := by positivity
    let M : ℝ := A₁ + D * R
    have hM : 0 < M := by positivity
    let φ : ℂ → ℂ := fun w => g₁ w / ((2 * (M : ℂ)) - g₁ w)
    have hden_ne : ∀ w ∈ Metric.ball (0 : ℂ) R, (2 * (M : ℂ)) - g₁ w ≠ 0 := by
      intro w hw
      have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hw)
      have hre_w : (g₁ w).re ≤ M := le_trans (hg₁_re w) (by dsimp only [M]; nlinarith)
      intro h0
      have hre0 := congrArg Complex.re h0
      simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
        Complex.ofReal_re, Complex.ofReal_im, Complex.zero_re] at hre0
      linarith
    have hφ_diff : DifferentiableOn ℂ φ (Metric.ball 0 R) := fun w hw =>
      ((hg₁ w).div (differentiableAt_const _ |>.sub (hg₁ w)) (hden_ne w hw)).differentiableWithinAt
    have hφ0 : φ 0 = 0 := by simp [φ, hg₁0]
    have hmaps : Set.MapsTo φ (Metric.ball 0 R) (Metric.closedBall (φ 0) 1) := by
      intro w hw
      rw [hφ0, Metric.mem_closedBall, dist_zero_right]
      have hwR : ‖w‖ ≤ R := le_of_lt (by simpa [Metric.mem_ball] using hw)
      have hre_w : (g₁ w).re ≤ M := le_trans (hg₁_re w) (by dsimp only [M]; nlinarith)
      dsimp only [φ]
      rw [norm_div, div_le_one (norm_pos_iff.mpr (hden_ne w hw))]
      exact norm_le_of_re_le hM hre_w
    have hz_ball : z ∈ Metric.ball (0 : ℂ) R := by
      rw [Metric.mem_ball, dist_zero_right]
      dsimp only [R]; linarith [norm_nonneg z]
    have hschwarz := Complex.dist_le_div_mul_dist_of_mapsTo_ball hφ_diff hmaps hz_ball
    rw [hφ0, dist_zero_right, dist_zero_right] at hschwarz
    have hφz_le : ‖φ z‖ ≤ 1 / 2 := by
      refine le_trans hschwarz ?_
      dsimp only [R]
      rw [div_mul_eq_mul_div, one_mul, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [norm_nonneg z]
    have h1_add_ne : 1 + φ z ≠ 0 := by
      intro h0
      have hφ_neg : φ z = -1 := by linear_combination h0
      rw [hφ_neg, norm_neg, norm_one] at hφz_le
      linarith
    have h1_add_ge : (1 : ℝ) / 2 ≤ ‖1 + φ z‖ := by
      have htri : ‖(1 : ℂ)‖ - ‖φ z‖ ≤ ‖(1 : ℂ) + φ z‖ := by
        have := norm_sub_norm_le (1 : ℂ) (-φ z)
        simpa [sub_neg_eq_add, norm_neg] using this
      rw [norm_one] at htri
      linarith
    have hg₁_eq : g₁ z = (2 * (M : ℂ)) * φ z / (1 + φ z) := by
      have hden := hden_ne z hz_ball
      have hmul : φ z * ((2 * (M : ℂ)) - g₁ z) = g₁ z := div_mul_cancel₀ _ hden
      rw [eq_div_iff h1_add_ne]
      linear_combination -hmul
    rw [hg₁_eq, norm_div, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_real,
      Real.norm_of_nonneg (le_of_lt hM)]
    have hnum : 2 * M * ‖φ z‖ ≤ 2 * M * (1 / 2) :=
      mul_le_mul_of_nonneg_left hφz_le (by positivity)
    have hdiv : 2 * M * ‖φ z‖ / ‖1 + φ z‖ ≤ (2 * M * (1 / 2)) / (1 / 2) :=
      div_le_div₀ (by positivity) hnum (by norm_num) h1_add_ge
    have hsimp : (2 * M * (1 / 2)) / (1 / 2) = 2 * M := by ring
    rw [hsimp] at hdiv
    dsimp only [M, R] at hdiv
    linarith
  -- Apply Liouville's theorem to `q = dslope (dslope g₁ 0) 0`
  let q₁ : ℂ → ℂ := dslope g₁ 0
  have hq₁ : Differentiable ℂ q₁ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hg₁.differentiableOn)
  let q₂ : ℂ → ℂ := dslope q₁ 0
  have hq₂ : Differentiable ℂ q₂ :=
    differentiableOn_univ.mp ((Complex.differentiableOn_dslope Filter.univ_mem).mpr hq₁.differentiableOn)
  have hq₂_bound_far : ∀ z : ℂ, 1 ≤ ‖z‖ →
      ‖q₂ z‖ ≤ (2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖) / ‖z‖ := by
    intro z hz1
    have hz0 : z ≠ 0 := fun h => by rw [h, norm_zero] at hz1; linarith
    have hq₁_z : q₁ z = g₁ z / z := by
      simp only [q₁, dslope_of_ne _ hz0, slope_def_field, hg₁0, sub_zero]
    have hq₁_0 : q₁ 0 = deriv g₁ 0 := dslope_same g₁ 0
    have hq₂_z : q₂ z = (g₁ z / z - deriv g₁ 0) / z := by
      simp only [q₂, dslope_of_ne _ hz0, slope_def_field, hq₁_z, hq₁_0, sub_zero]
    rw [hq₂_z, norm_div]
    refine div_le_div_of_nonneg_right ?_ (norm_nonneg z)
    calc ‖g₁ z / z - deriv g₁ 0‖
        ≤ ‖g₁ z / z‖ + ‖deriv g₁ 0‖ := norm_sub_le _ _
      _ = ‖g₁ z‖ / ‖z‖ + ‖deriv g₁ 0‖ := by rw [norm_div]
      _ ≤ (2 * A₁ + 2 * D * (2 * ‖z‖ + 1)) / ‖z‖ + ‖deriv g₁ 0‖ := by
          gcongr; exact hbound z
      _ ≤ (2 * A₁ + 2 * D + 4 * D) + ‖deriv g₁ 0‖ := by
          have h1 : (2 * A₁ + 2 * D * (2 * ‖z‖ + 1)) / ‖z‖ ≤ 2 * A₁ + 2 * D + 4 * D := by
            rw [div_le_iff₀ (by linarith)]
            nlinarith
          linarith
  have hq₂_bdd : Bornology.IsBounded (Set.range q₂) := by
    obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
      hq₂.continuous.continuousOn
    let B : ℝ := max (max M₀ 0) (2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖)
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨B, ?_⟩
    rintro _ ⟨z, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    by_cases hz : ‖z‖ ≤ 1
    · exact le_trans (hM₀ z (by simpa [Metric.mem_closedBall] using hz))
        (le_trans (le_max_left _ _) (le_max_left _ _))
    · have hz1 : 1 ≤ ‖z‖ := le_of_not_ge hz
      have hle := hq₂_bound_far z hz1
      have hdiv : (2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖) / ‖z‖ ≤
          2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖ :=
        div_le_self (by positivity) hz1
      exact le_trans (le_trans hle hdiv) (le_max_right _ _)
  have hq₂_const : ∀ z : ℂ, q₂ z = q₂ 0 := fun z =>
    hq₂.apply_eq_apply_of_bounded hq₂_bdd z 0
  have hq₂_zero : q₂ 0 = 0 := by
    by_contra hne
    have hpos : 0 < ‖q₂ 0‖ := norm_pos_iff.mpr hne
    let K : ℝ := 2 * A₁ + 2 * D + 4 * D + ‖deriv g₁ 0‖
    let R : ℝ := max 1 (K / ‖q₂ 0‖ + 1)
    have hR1 : 1 ≤ R := le_max_left _ _
    have hRpos : 0 < R := lt_of_lt_of_le zero_lt_one hR1
    have hle := hq₂_bound_far (R : ℂ) (by simpa [Real.norm_of_nonneg (le_of_lt hRpos)] using hR1)
    rw [hq₂_const (R : ℂ), Complex.norm_real, Real.norm_of_nonneg (le_of_lt hRpos)] at hle
    have hlt : K / R < ‖q₂ 0‖ := by
      rw [div_lt_iff₀ hRpos]
      have hR2 : K / ‖q₂ 0‖ + 1 ≤ R := le_max_right _ _
      have := mul_le_mul_of_nonneg_right hR2 (le_of_lt hpos)
      rw [add_mul, div_mul_cancel₀ K (ne_of_gt hpos)] at this
      linarith
    linarith
  intro z
  have hq₂z : q₂ z = 0 := (hq₂_const z).trans hq₂_zero
  have hq₁z : q₁ z = deriv g₁ 0 := by
    have hq10 : q₁ 0 = deriv g₁ 0 := dslope_same g₁ 0
    have := sub_smul_dslope q₁ 0 z
    change (z - 0) • q₂ z = q₁ z - q₁ 0 at this
    rw [hq₂z, smul_zero, hq10] at this
    exact (sub_eq_zero.mp this.symm)
  have hg₁z : g₁ z = deriv g₁ 0 * z := by
    have := sub_smul_dslope g₁ 0 z
    change (z - 0) • q₁ z = g₁ z - g₁ 0 at this
    rw [hq₁z, hg₁0, sub_zero, sub_zero, smul_eq_mul, mul_comm] at this
    exact this.symm
  have hd_eq : deriv g₁ 0 = deriv g 0 := deriv_sub_const (g 0)
  rw [hd_eq] at hg₁z
  dsimp only [g₁] at hg₁z
  linear_combination hg₁z

lemma eval_growth {σ : Type} (u : σ → ℂ → ℂ)
    (hu : ∀ i, Differentiable ℂ (u i) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℂ, ‖u i t‖ ≤ Real.exp (D*(1+‖t‖)))
    (p : MvPolynomial σ ℂ) :
    Differentiable ℂ (fun t => eval (fun i => u i t) p) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℂ,
        ‖eval (fun i => u i t) p‖ ≤ Real.exp (D*(1+‖t‖)) := by
  induction p using MvPolynomial.induction_on with
  | C a =>
    simp only [eval_C]
    refine ⟨differentiable_const _,‖a‖,norm_nonneg _,fun t => ?_⟩
    exact le_trans (by nlinarith [norm_nonneg a,norm_nonneg t] :
      ‖a‖ ≤ ‖a‖*(1+‖t‖)+1) (Real.add_one_le_exp _)
  | add p q hp hq =>
    obtain ⟨fp,A,ha,pa⟩ := hp
    obtain ⟨fq,B,hb,pb⟩ := hq
    simp only [map_add]
    refine ⟨fp.add fq,A+B+1,by positivity,fun t => ?_⟩
    let x := (A+B)*(1+‖t‖)
    have h1 : A*(1+‖t‖) ≤ x := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    have h2 : B*(1+‖t‖) ≤ x := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    calc
      _ ≤ _ := norm_add_le _ _
      _ ≤ Real.exp x + Real.exp x := add_le_add ((pa t).trans (Real.exp_le_exp.mpr h1))
        ((pb t).trans (Real.exp_le_exp.mpr h2))
      _ ≤ Real.exp x * Real.exp 1 := by
        rw [←mul_two]
        exact mul_le_mul_of_nonneg_left (by linarith [Real.add_one_le_exp 1]) (by positivity)
      _ ≤ _ := by
        rw [←Real.exp_add]
        exact Real.exp_le_exp.mpr (by unfold x; linarith [norm_nonneg t])
  | mul_X p i hp =>
    obtain ⟨fp,A,ha,pa⟩ := hp
    obtain ⟨fi,B,hb,pb⟩ := hu i
    simp only [map_mul,eval_X]
    refine ⟨fp.mul fi,A+B,by positivity,fun t => ?_⟩
    rw [norm_mul,add_mul,Real.exp_add]
    exact mul_le_mul (pa t) (pb t) (norm_nonneg _) (by positivity)

lemma line_growth {n : ℕ} (p : PolyRing n) (x d : Fin n → ℂ) :
    let f := fun t : ℂ =>
      eval (Sum.elim (fun i => x i + t*d i) (fun i => Complex.exp (x i + t*d i))) p
    Differentiable ℂ f ∧ ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℂ, ‖f t‖ ≤ Real.exp (D*(1+‖t‖)) := by
  let u : Fin n ⊕ Fin n → ℂ → ℂ := Sum.elim (fun i t => x i + t*d i)
    (fun i t => Complex.exp (x i + t*d i))
  have b (i : Fin n) (t : ℂ) : ‖x i + t*d i‖ ≤ (‖x i‖+‖d i‖)*(1+‖t‖) := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
    nlinarith [norm_nonneg (x i),norm_nonneg (d i),norm_nonneg t]
  have ok (i) : Differentiable ℂ (u i) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ t : ℂ, ‖u i t‖ ≤ Real.exp (D*(1+‖t‖)) := by
    rcases i with i|i
    · refine ⟨by simp only [u,Sum.elim_inl]; fun_prop,‖x i‖+‖d i‖,?_,?_⟩
      · exact add_nonneg (norm_nonneg (x i)) (norm_nonneg (d i))
      intro t
      exact (b i t).trans ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _))
    · refine ⟨by simp only [u,Sum.elim_inr]; fun_prop,‖x i‖+‖d i‖,by positivity,fun t => ?_⟩
      simp only [u,Sum.elim_inr,Complex.norm_exp]
      exact Real.exp_le_exp.mpr ((Complex.re_le_norm _).trans (b i t))
  have e : (fun t : ℂ => fun i => u i t) =
      fun t : ℂ => Sum.elim (fun i => x i + t*d i) (fun i => Complex.exp (x i + t*d i)) := by
    funext t i; cases i <;> rfl
  have hh := eval_growth u ok p
  have hh' (t : ℂ) := congrFun e t
  simp only [hh'] at hh
  exact hh


/-- Translation preserves the leading term. A polynomial with geometric
values at the natural numbers therefore has ratio one or vanishes. -/
lemma polynomial_ratio (p : Polynomial ℂ) (r : ℂ) (hne : p.eval 0 ≠ 0)
    (h : ∀ n : ℕ, p.eval ((n:ℂ)+1) = r * p.eval (n:ℂ)) : r = 1 := by
  have eq : Polynomial.taylor 1 p = Polynomial.C r * p := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R:=ℂ))).mono ?_
    rintro z ⟨n,rfl⟩
    change (Polynomial.taylor 1 p).eval (n:ℂ) = (Polynomial.C r * p).eval (n:ℂ)
    rw [Polynomial.taylor_eval,Polynomial.eval_mul,Polynomial.eval_C,h]
  have np : p ≠ 0 := fun h => hne (by simp [h])
  have c := congrArg Polynomial.leadingCoeff eq
  rw [Polynomial.leadingCoeff_taylor,Polynomial.leadingCoeff_mul,Polynomial.leadingCoeff_C] at c
  exact mul_right_cancel₀ (Polynomial.leadingCoeff_ne_zero.mpr np) (c.symm.trans (one_mul _).symm)

lemma affine_specialize {σ : Type} (x d : σ → ℂ) (p : MvPolynomial σ ℂ) :
    ∃ q : Polynomial ℂ, ∀ t : ℂ, q.eval t = eval (fun i => x i+t*d i) p := by
  induction p using MvPolynomial.induction_on with
  | C c => exact ⟨Polynomial.C c,by simp⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun t => by rw [Polynomial.eval_add,hP,hQ,map_add]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    exact ⟨P*(Polynomial.C (x i)+Polynomial.X*Polynomial.C (d i)),
      fun t => by rw [Polynomial.eval_mul,Polynomial.eval_add,Polynomial.eval_mul,
        Polynomial.eval_X,Polynomial.eval_C,Polynomial.eval_C,hP,map_mul,eval_X]⟩

lemma all_logs {y : ℂ} (hy : y ≠ 0) : Set.Infinite {t : ℂ | Complex.exp t = y} := by
  let f (m : ℤ) := Complex.log y + (m:ℂ) * (2 * Real.pi * Complex.I)
  have inj : Function.Injective f := by
    intro m n e
    have ne : (2 * (Real.pi:ℂ) * Complex.I) ≠ 0 := by
      exact mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero
    exact Int.cast_injective (α:=ℂ) (mul_right_cancel₀ ne (add_left_cancel e))
  refine (Set.infinite_range_of_injective inj).mono ?_
  rintro t ⟨m,rfl⟩
  change Complex.exp (f m) = y
  unfold f
  rw [Complex.exp_add,Complex.exp_log hy,Complex.exp_int_mul_two_pi_mul_I,mul_one]


/-- A zero-free restriction to the exponential graph takes equal values
at all logarithms of each fixed torus point. -/
theorem equal_on_logs {n : ℕ} (p : PolyRing n)
    (ne : ∀ z : Fin n → ℂ, eval (Sum.elim z (fun i => Complex.exp (z i))) p ≠ 0)
    (x y : Fin n → ℂ) (e : ∀ i, Complex.exp (y i) = Complex.exp (x i)) :
    eval (Sum.elim y (fun i => Complex.exp (x i))) p =
      eval (Sum.elim x (fun i => Complex.exp (x i))) p := by
  let d := y-x
  let line (t : ℂ) (i : Fin n) := x i + t*d i
  let f (t : ℂ) := eval (Sum.elim (line t) (fun i => Complex.exp (line t i))) p
  have non (t : ℂ) : f t ≠ 0 := ne (line t)
  obtain ⟨diff,D,D0,growth⟩ := line_growth p x d
  obtain ⟨g,dg,hg⟩ := exists_entire_log diff non
  have eq (z : ℂ) : Complex.exp (g z) = f z := hg z
  have bound (z : ℂ) : (g z).re ≤ D + D*‖z‖ := by
    rw [←Real.exp_le_exp,←Complex.norm_exp,eq]
    simpa [mul_add] using growth z
  have aff := borel_caratheodory_linear dg D0 bound
  let r := Complex.exp (deriv g 0)
  have step (z : ℂ) : f (z+1) = r*f z := by
    rw [←eq,←eq,aff (z+1),aff z,show g 0 + deriv g 0 * (z+1) =
      deriv g 0 + (g 0 + deriv g 0 * z) by ring,Complex.exp_add]
  let w := fun i => Complex.exp (x i)
  obtain ⟨q,hq⟩ := affine_specialize (Sum.elim x w) (Sum.elim d (fun _ => 0)) p
  have hval (k : ℕ) : q.eval (k:ℂ) = f (k:ℂ) := by
    rw [hq]
    unfold f
    congr 2
    funext j
    rcases j with i|i
    · rfl
    simp only [Sum.elim_inr, mul_zero,add_zero,line,w,Complex.exp_add,Complex.exp_nat_mul]
    have per : Complex.exp (d i) = 1 := Complex.exp_eq_exp_iff_exp_sub_eq_one.mp (e i)
    rw [per,one_pow,mul_one]
  have z0 : q.eval 0 = f 0 := by simpa using hval 0
  have r1 : r=1 := polynomial_ratio q r (fun h => non 0 (z0.symm.trans h)) (by
    intro k
    rw [← Nat.cast_succ,hval,hval,Nat.cast_succ,step])
  have same := step 0
  rw [zero_add,r1,one_mul] at same
  have xx : line 0 = x := by funext i; simp [line]
  have yy : line 1 = y := by funext i; simp [line,d]
  unfold f at same
  rw [xx,yy] at same
  simpa only [e] using same


lemma fix_torus {n : ℕ} (p : PolyRing n) (y : Fin n → ℂ) :
    ∃ q : MvPolynomial (Fin n) ℂ, ∀ x : Fin n → ℂ, eval x q = eval (Sum.elim x y) p := by
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨C a,by simp⟩
  | add p q hp hq =>
    obtain ⟨P,hP⟩ := hp
    obtain ⟨Q,hQ⟩ := hq
    exact ⟨P+Q,fun x => by rw [map_add,map_add,hP,hQ]⟩
  | mul_X p i hp =>
    obtain ⟨P,hP⟩ := hp
    rcases i with i|i
    · exact ⟨P*X i,fun x => by simp [hP]⟩
    exact ⟨P*C (y i),fun x => by simp [hP]⟩

/-- Scalar image theorem. No freeness, irreducibility or dimension hypothesis
is needed. The value need not be zero. -/
theorem scalar_image {n : ℕ} (p : PolyRing n) (x y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0) :
    ∃ z : Fin n → ℂ, eval (Sum.elim z (fun i => Complex.exp (z i))) p = eval (Sum.elim x y) p := by
  let F := p - C (eval (Sum.elim x y) p)
  by_contra! h
  have nz (z : Fin n → ℂ) : eval (Sum.elim z (fun i => Complex.exp (z i))) F ≠ 0 := by
    unfold F
    rw [map_sub,eval_C]
    exact sub_ne_zero.mpr (h z)
  let a := fun i => Complex.log (y i)
  have ex (i) : Complex.exp (a i) = y i := Complex.exp_log (hy i)
  obtain ⟨q,hq⟩ := fix_torus F y
  have constant : q = C (eval a q) := by
    apply MvPolynomial.funext_set (fun i => {z : ℂ | Complex.exp z = y i}) (fun i => all_logs (hy i))
    intro z hz
    rw [eval_C,hq,hq]
    have same := equal_on_logs F nz a z
      (fun i => (show Complex.exp (z i) = y i from hz i (Set.mem_univ _)).trans (ex i).symm)
    simpa only [ex] using same
  have zero : eval x q = 0 := by rw [hq]; simp [F]
  rw [constant,eval_C] at zero
  apply nz a
  rw [hq] at zero
  simpa only [ex] using zero


/-- The same simultaneous image statement holds if every additive coordinate
and its exponential belong to at most one block. The index type is arbitrary. -/
theorem simultaneous_image {n : ℕ} {ι : Type} (b : Fin n → ι) (p : ι → PolyRing n)
    (sep : ∀ i, ∀ j ∈ (p i).vars, b (Sum.elim id id j) = i)
    (x y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0) :
    ∃ z : Fin n → ℂ, ∀ i, eval (Sum.elim z (fun j => Complex.exp (z j))) (p i) =
      eval (Sum.elim x y) (p i) := by
  choose w hw using fun i => scalar_image (p i) x y hy
  let z := fun j => w (b j) j
  refine ⟨z,fun i => ?_⟩
  rw [← hw i]
  unfold eval
  apply eval₂Hom_congr' rfl _ rfl
  intro j hj _
  have e := sep i j hj
  cases j <;> simp only [Sum.elim_inl,Sum.elim_inr,id_eq] at e ⊢ <;> simp [z,e]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/proofs/wpc-exponential-closedness.R2.H1.lean#L7-L24 (via LTS Wiki)
-- Nullstellensatz argument of @bigdegenenergy, here in the ambient coordinates.
lemma torus_point {n : ℕ} (I : Ideal (PolyRing n)) (hp : I.IsPrime)
    (ho : (∏ i : Fin n, X (Sum.inr i)) ∉ I) :
    ∃ x y : Fin n → ℂ, (∀ i, y i ≠ 0) ∧ ∀ q ∈ I, eval (Sum.elim x y) q = 0 := by
  have hn : (∏ i : Fin n, X (Sum.inr i)) ∉ I.radical := by rwa [hp.radical]
  rw [← vanishingIdeal_zeroLocus_eq_radical (K:=ℂ) I,mem_vanishingIdeal_iff] at hn
  push Not at hn
  obtain ⟨a,ha,prod⟩ := hn
  let x := fun i => a (Sum.inl i)
  let y := fun i => a (Sum.inr i)
  have he : Sum.elim x y = a := by funext i; cases i <;> rfl
  refine ⟨x,y,?_,?_⟩
  · simpa [map_prod,Finset.prod_ne_zero_iff,y] using prod
  · intro q hq
    rw [he]
    exact (mem_zeroLocus_iff.mp ha) q hq

/-- It suffices that a single fiber of such a map on the torus lies in V(I).
This includes the case of one equation per block up to equality of zero sets. -/
theorem fiber_suffices {n : ℕ} {ι : Type} (I : Ideal (PolyRing n))
    (b : Fin n → ι) (p : ι → PolyRing n)
    (sep : ∀ i, ∀ j ∈ (p i).vars, b (Sum.elim id id j) = i)
    (x y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0)
    (inc : ∀ u v : Fin n → ℂ, (∀ j, v j ≠ 0) →
      (∀ i, eval (Sum.elim u v) (p i) = eval (Sum.elim x y) (p i)) →
      ∀ q ∈ I, eval (Sum.elim u v) q = 0) :
    ∃ z : Fin n → ℂ, ∀ p ∈ I, eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0 := by
  obtain ⟨z,hz⟩ := simultaneous_image b p sep x y hy
  exact ⟨z,inc z _ (fun j => Complex.exp_ne_zero (z j)) hz⟩

theorem principal_case {n : ℕ} (I : Ideal (PolyRing n)) (hp : I.IsPrime)
    (ho : (∏ i : Fin n, X (Sum.inr i)) ∉ I) (p : PolyRing n) (eq : I = Ideal.span {p}) :
    ∃ z : Fin n → ℂ, ∀ q ∈ I, eval (Sum.elim z (fun i => Complex.exp (z i))) q = 0 := by
  obtain ⟨x,y,hy,van⟩ := torus_point I hp ho
  obtain ⟨z,hz⟩ := scalar_image p x y hy
  rw [eq] at van ⊢
  rw [van p (Ideal.subset_span (by simp))] at hz
  refine ⟨z,?_⟩
  intro q hq
  obtain ⟨r,rfl⟩ := Ideal.mem_span_singleton.mp hq
  rw [map_mul,hz,zero_mul]


/-- Dominant additive projection, after removing every variety containing
a fiber of a polynomial map with disjoint coordinate blocks. -/
def H1 : Prop :=
  ∀ (n : ℕ) (I : Ideal (PolyRing n)), I.IsPrime →
    (∏ i : Fin n, X (Sum.inr i)) ∉ I →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (∀ s : Finset (Fin n),
      let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) ≠ I) →
    (∀ p : PolyRing n, I ≠ Ideal.span {p}) →
    (∀ (k : ℕ) (b : Fin n → Fin k) (p : Fin k → PolyRing n),
      (∀ i, ∀ j ∈ (p i).vars, b (Sum.elim id id j) = i) →
      ∀ x y : Fin n → ℂ, (∀ i, y i ≠ 0) →
      (∀ q ∈ I, eval (Sum.elim x y) q = 0) →
      ∃ u v : Fin n → ℂ, (∀ i, v i ≠ 0) ∧
        (∀ i, eval (Sum.elim u v) (p i) = eval (Sum.elim x y) (p i)) ∧
        ∃ q ∈ I, eval (Sum.elim u v) q ≠ 0) →
    (I.comap (rename (Sum.inl : Fin n → Fin n ⊕ Fin n))) = ⊥ →
    ∃ z : Fin n → ℂ, ∀ p ∈ I, eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

/-- Nondominant additive projection, with the same fiber obstruction. -/
def H2 : Prop :=
  ∀ (n : ℕ) (I : Ideal (PolyRing n)), I.IsPrime →
    (∏ i : Fin n, X (Sum.inr i)) ∉ I →
    IsAdditivelyFree I → IsMultiplicativelyFree I → IsRotund I →
    (∀ s : Finset (Fin n),
      let f : Fin n → Fin n ⊕ Fin n := fun i => if i ∈ s then Sum.inr i else Sum.inl i
      (I.comap (rename f)).map (rename f) ≠ I) →
    (∀ p : PolyRing n, I ≠ Ideal.span {p}) →
    (∀ (k : ℕ) (b : Fin n → Fin k) (p : Fin k → PolyRing n),
      (∀ i, ∀ j ∈ (p i).vars, b (Sum.elim id id j) = i) →
      ∀ x y : Fin n → ℂ, (∀ i, y i ≠ 0) →
      (∀ q ∈ I, eval (Sum.elim x y) q = 0) →
      ∃ u v : Fin n → ℂ, (∀ i, v i ≠ 0) ∧
        (∀ i, eval (Sum.elim u v) (p i) = eval (Sum.elim x y) (p i)) ∧
        ∃ q ∈ I, eval (Sum.elim u v) q ≠ 0) →
    (∃ f : MvPolynomial (Fin n) ℂ, f ≠ 0 ∧ rename Sum.inl f ∈ I) →
    ∃ z : Fin n → ℂ, ∀ p ∈ I, eval (Sum.elim z (fun i => Complex.exp (z i))) p = 0

theorem main : H1 → H2 → OMA.R_wpc_exponential_closedness_R2.H2 := by
  intro h₁ h₂ n I hp ho af mf rot ns
  by_contra no
  have np (p : PolyRing n) (eq : I = Ideal.span {p}) := no (principal_case I hp ho p eq)
  have esc (k : ℕ) (b : Fin n → Fin k) (p : Fin k → PolyRing n)
      (sep : ∀ i, ∀ j ∈ (p i).vars, b (Sum.elim id id j) = i)
      (x y : Fin n → ℂ) (hy : ∀ i, y i ≠ 0)
      (_van : ∀ q ∈ I, eval (Sum.elim x y) q = 0) :
      ∃ u v : Fin n → ℂ, (∀ i, v i ≠ 0) ∧
        (∀ i, eval (Sum.elim u v) (p i) = eval (Sum.elim x y) (p i)) ∧
        ∃ q ∈ I, eval (Sum.elim u v) q ≠ 0 := by
    by_contra! h
    exact no (fiber_suffices I b p sep x y hy h)
  by_cases e : ∃ f : MvPolynomial (Fin n) ℂ, f ≠ 0 ∧ rename Sum.inl f ∈ I
  · exact no (h₂ n I hp ho af mf rot ns np esc e)
  apply no
  apply h₁ n I hp ho af mf rot ns np esc
  apply le_bot_iff.mp
  intro f hf
  exact Ideal.mem_bot.mpr (Classical.byContradiction fun ne => e ⟨f,ne,hf⟩)

end OMA.R_wpc_exponential_closedness_R2_H2_R2
