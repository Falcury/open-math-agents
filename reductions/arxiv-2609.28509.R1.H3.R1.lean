import OMAReductions.R_arxiv_2609_28509_R1

-- Reduction arxiv-2609.28509.R1.H3.R1 of step arxiv-2609.28509.R1.H3
-- Credit: @Falcury

namespace OMA.R_arxiv_2609_28509_R1_H3_R1

/-!
Finite polynomial reduction through the discriminant −31 forms of
Hakimoglu-Brown, arXiv:2609.28509, Proposition 3.1.
Only the sum of the two discrepancies is taken to the limit.
The Euler and bilateral summability arguments follow the approach of
@longvvy's H1 proof. Nahm term summability comes from the parent reduction.
-/
open OMA.S_arxiv_2609_28509 OMA.R_arxiv_2609_28509_R1
open Filter Finset Polynomial
open scoped Topology

lemma shrink {P : ℤ[X]} {N : ℕ} (dv : X^N ∣ P) {ρ C : ℝ} (pos : 0 < ρ)
    (bound : ∀ w : ℂ, ‖w‖ = ρ → ‖aeval w P‖ ≤ C)
    {z : ℂ} (hz : ‖z‖ < ρ) : ‖aeval z P‖ ≤ C * (‖z‖ / ρ)^N := by
  obtain ⟨Q, rfl⟩ := dv
  have b : ‖aeval z Q‖ ≤ C / ρ^N := by
    refine Complex.norm_le_of_forall_mem_frontier_norm_le Metric.isBounded_ball
      (Differentiable.diffContOnCl Q.differentiable_aeval) ?_
      (subset_closure (Metric.mem_ball.mpr (by simpa using hz) : z ∈ Metric.ball 0 ρ))
    intro w hw
    rw [frontier_ball 0 (ne_of_gt pos), Metric.mem_sphere, dist_zero_right] at hw
    rw [le_div_iff₀ (by positivity), mul_comm]
    simpa only [map_mul, map_pow, aeval_X, norm_mul, norm_pow, hw] using bound w hw
  rw [map_mul, map_pow, aeval_X, norm_mul, norm_pow]
  exact (mul_le_mul_of_nonneg_left b (pow_nonneg (norm_nonneg z) N)).trans_eq (by rw [div_pow]; ring)

lemma vanish (P : ℕ → ℤ[X]) (dv : ∀ N, X^N ∣ P N) {z : ℂ} (hz : ‖z‖ < 1)
    (ub : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N →
      ∀ w : ℂ, ‖w‖ = ρ → ‖aeval w (P N)‖ ≤ C * N^2) :
    Tendsto (fun N => aeval z (P N)) atTop (𝓝 0) := by
  let ρ := (1 + ‖z‖)/2
  have pos : 0 < ρ := by unfold ρ; positivity
  have lt : ρ < 1 := by unfold ρ; linarith
  have sub : ‖z‖ < ρ := by unfold ρ; linarith
  obtain ⟨C, hC⟩ := ub ρ pos lt
  have h := (tendsto_pow_const_mul_const_pow_of_lt_one 2
    (div_nonneg (norm_nonneg z) pos.le) ((div_lt_one pos).mpr sub)).const_mul C
  rw [mul_zero] at h
  apply squeeze_zero_norm' _ h
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [← mul_assoc]
  exact shrink (dv N) pos (hC N hn) sub

lemma euler_limit {z : ℂ} (hz : ‖z‖ < 1) :
    Tendsto (fun N => ∏ i ∈ range N, (1 - z^(i+1))) atTop
      (𝓝 (∏' i : ℕ, (1 - z^(i+1)))) := by
  apply Multipliable.tendsto_prod_tprod_nat
  simp only [sub_eq_add_neg]
  apply multipliable_one_add_of_summable
  simpa only [norm_neg, norm_pow] using (summable_nat_add_iff 1).mpr
    (summable_geometric_of_lt_one (norm_nonneg z) hz)

lemma theta_limit {z : ℂ} (hz : ‖z‖ < 1) {j : ℤ} (j1 : 1 ≤ j) (j3 : j ≤ 3) :
    Tendsto (fun N : ℕ => ∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat) atTop
      (𝓝 (∑' i : ℤ, (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat)) := by
  have geo := summable_geometric_of_lt_one (norm_nonneg z) hz
  have gi : Summable (fun i : ℤ => ‖z‖^i.natAbs) := by
    rw [summable_int_iff_summable_nat_and_neg]
    exact ⟨by simpa using geo, by simpa using geo⟩
  have su : Summable (fun i : ℤ => (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat) := by
    apply Summable.of_norm_bounded gi
    intro i
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    apply pow_le_pow_of_le_one (norm_nonneg z) hz.le
    rcases lt_trichotomy i 0 with hi | rfl | hi
    · have h : 2*(-i) ≤ i*(5*i-j) := by nlinarith
      omega
    · simp
    · have h : 2*i ≤ i*(5*i-j) := by nlinarith
      omega
  exact su.hasSum.comp tendsto_Icc_neg

lemma tail_cancel {z : ℂ} (hz : ‖z‖ < 1) {r N : ℕ} (hr : r ≤ N) :
    (∏ i ∈ Ico r N, (1-z^(i+1))) =
      (∏ i ∈ range N, (1-z^(i+1))) / qPochhammer z 1 r := by
  apply (eq_div_iff (qPochhammer_ne_zero le_rfl hz one_pos r)).mpr
  rw [mul_comm]
  simpa [qPochhammer] using prod_range_mul_prod_Ico (fun i => 1-z^(i+1)) hr

set_option maxHeartbeats 800000 in
lemma tail_limit {z : ℂ} (hz : ‖z‖ < 1) (a b : ℕ) :
    Tendsto (fun N => ∑ t ∈ range N ×ˢ range N,
      z ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - z^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (z^31)^(i+1)))) atTop
      (𝓝 ((∏' i : ℕ, (1 - z^(i+1))) * (∏' i : ℕ, (1 - (z^31)^(i+1))) * nahm z a b)) := by
  have hz' : ‖z^31‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have rows : Tendsto (fun N : ℕ => range N ×ˢ range N) atTop atTop :=
    tendsto_finsetProd_atTop.comp (by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_finset_range.prodMk tendsto_finset_range)
  rw [nahm_eq]
  have h := ((euler_limit hz).mul (euler_limit hz')).mul
    ((summable_nahm_term hz a b).hasSum.comp rows)
  refine h.congr' (Eventually.of_forall fun N => ?_)
  simp only [Function.comp_apply, mul_sum]
  apply sum_congr rfl
  intro t ht
  obtain ⟨hr, hs⟩ := mem_product.mp ht
  rw [tail_cancel hz (mem_range.mp hr).le, tail_cancel hz' (mem_range.mp hs).le]
  have eq : qPochhammer (z^31) 1 t.2 = qPochhammer z 31 t.2 := by
    simp only [qPochhammer, one_mul, pow_mul]
  rw [eq]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

lemma tail_bound {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1)
    {z : ℂ} (hz : ‖z‖ ≤ ρ) (r N : ℕ) :
    ‖∏ i ∈ Ico r N, (1-z^(i+1))‖ ≤ Real.exp (∑' i : ℕ, ρ^i) := by
  have geo := summable_geometric_of_lt_one h0.le h1
  rw [norm_prod]
  refine le_trans ?_ ((Real.prod_one_add_le_exp_sum (Ico r N)
    (fun i => pow_nonneg h0.le i)).trans (Real.exp_le_exp.mpr
      (geo.sum_le_tsum _ (fun i _ => pow_nonneg h0.le i))))
  apply prod_le_prod (fun _ _ => norm_nonneg _)
  intro i _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  exact add_le_add le_rfl ((pow_le_pow_left₀ (norm_nonneg z) hz _).trans
    (pow_le_pow_of_le_one h0.le h1.le (Nat.le_succ i)))

lemma F_bound {ρ : ℝ} (h0 : 0 < ρ) (h1 : ρ < 1) {z : ℂ} (hz : ‖z‖ = ρ)
    (N a b : ℕ) :
    ‖∑ t ∈ range N ×ˢ range N,
      z ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - z^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (z^31)^(i+1)))‖ ≤
      (N:ℝ)^2 * (Real.exp (∑' i : ℕ, ρ^i))^2 := by
  let E := Real.exp (∑' i : ℕ, ρ^i)
  have he : 0 ≤ E := (Real.exp_pos _).le
  have hz' : ‖z^31‖ ≤ ρ := by
    rw [norm_pow, hz]
    exact pow_le_of_le_one h0.le h1.le (by decide)
  refine (norm_sum_le_of_le _ (n := fun _ => E^2) ?_).trans ?_
  · intro t _
    rw [norm_mul, norm_mul, norm_pow, hz]
    have hl := tail_bound h0 h1 hz.le t.1 N
    have hr := tail_bound h0 h1 hz' t.2 N
    rw [sq E]
    exact mul_le_mul ((mul_le_mul (pow_le_one₀ h0.le h1.le) hl (norm_nonneg _) zero_le_one).trans_eq
      (one_mul E)) hr (norm_nonneg _) he
  · simp [card_product, sq, E, mul_assoc]

lemma T_bound {z : ℂ} (hz : ‖z‖ ≤ 1) {N : ℕ} (hn : 1 ≤ N) (j : ℤ) :
    ‖∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat‖ ≤ 3 * (N:ℝ) := by
  refine (norm_sum_le_of_le _ (n := fun _ => (1:ℝ)) ?_).trans ?_
  · intro i _
    simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul]
    exact pow_le_one₀ (norm_nonneg _) hz
  · simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Icc]
    exact_mod_cast (show ((N:ℤ)+1 - (-(N:ℤ))).toNat ≤ 3*N by omega)

set_option maxHeartbeats 800000 in
lemma total_bound
    (F : ℕ → ℂ → ℕ → ℕ → ℂ) (T : ℕ → ℂ → ℤ → ℂ)
    (ef : ∀ N z a b, F N z a b = ∑ t ∈ range N ×ˢ range N,
      z ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - z^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (z^31)^(i+1))))
    (et : ∀ N z j, T N z j = ∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat)
    (P : ℕ → ℤ[X])
    (ev : ∀ N z, aeval z (P N) = 2*z*((F N z 0 0 + z^2 * F N z 5 31 + z^8 * F N z 9 62 + z^9 * F N z 11 62) -
      (T N z 3 * T N (z^31) 1 - z^6 * T N z 1 * T N (z^31) 3)))
    (ρ : ℝ) (h0 : 0 < ρ) (h1 : ρ < 1) :
    ∃ C : ℝ, ∀ N : ℕ, 1 ≤ N → ∀ z : ℂ, ‖z‖ = ρ → ‖aeval z (P N)‖ ≤ C * N^2 := by
  let E := Real.exp (∑' i : ℕ, ρ^i)
  refine ⟨2*(4*E^2 + 18), ?_⟩
  intro N hn z hz
  have le : ‖z‖ ≤ 1 := hz.le.trans h1.le
  have lc (r : ℕ) (u : ℂ) : ‖z^r*u‖ ≤ ‖u‖ := by
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_left (norm_nonneg _) (pow_le_one₀ (norm_nonneg z) le)
  have f (a b : ℕ) : ‖F N z a b‖ ≤ (N:ℝ)^2*E^2 := by
    rw [ef]
    exact F_bound h0 h1 hz N a b
  have t {w : ℂ} (hw : ‖w‖ ≤ 1) (j : ℤ) : ‖T N w j‖ ≤ 3*(N:ℝ) := by
    rw [et]
    exact T_bound hw hn j
  have le31 : ‖z^31‖ ≤ 1 := by rw [norm_pow]; exact pow_le_one₀ (norm_nonneg z) le
  have left : ‖F N z 0 0 + z^2 * F N z 5 31 + z^8 * F N z 9 62 + z^9 * F N z 11 62‖ ≤
      (N:ℝ)^2*E^2 + (N:ℝ)^2*E^2 + (N:ℝ)^2*E^2 + (N:ℝ)^2*E^2 := by
    exact (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add
        ((norm_add_le _ _).trans (add_le_add (f 0 0) ((lc 2 _).trans (f 5 31))))
        ((lc 8 _).trans (f 9 62)))) ((lc 9 _).trans (f 11 62)))
  have right : ‖T N z 3 * T N (z^31) 1 - z^6 * T N z 1 * T N (z^31) 3‖ ≤
      3*(N:ℝ)*(3*N) + 3*(N:ℝ)*(3*N) := by
    apply (norm_sub_le _ _).trans
    rw [norm_mul, norm_mul]
    exact add_le_add (mul_le_mul (t le 3) (t le31 1) (norm_nonneg _) (by positivity))
      (mul_le_mul ((lc 6 _).trans (t le 1)) (t le31 3) (norm_nonneg _) (by positivity))
  rw [ev, norm_mul]
  have two : ‖(2:ℂ)*z‖ ≤ 2 := by
    rw [norm_mul]
    simpa using mul_le_of_le_one_right (norm_nonneg (2:ℂ)) le
  exact (mul_le_mul two ((norm_sub_le _ _).trans (add_le_add left right))
    (norm_nonneg _) (by norm_num)).trans_eq (by ring)

set_option maxHeartbeats 1000000 in
lemma finish
    (F : ℕ → ℂ → ℕ → ℕ → ℂ) (T : ℕ → ℂ → ℤ → ℂ)
    (ef : ∀ N z a b, F N z a b = ∑ t ∈ range N ×ˢ range N,
      z ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - z^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (z^31)^(i+1))))
    (et : ∀ N z j, T N z j = ∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat)
    (P : ℕ → ℤ[X])
    (dv : ∀ N, X^N ∣ P N)
    (ev : ∀ N z, aeval z (P N) = 2*z*((F N z 0 0 + z^2 * F N z 5 31 + z^8 * F N z 9 62 + z^9 * F N z 11 62) -
      (T N z 3 * T N (z^31) 1 - z^6 * T N z 1 * T N (z^31) 3))) :
    OMA.R_arxiv_2609_28509_R1.H3 := by
  intro x hx0 hx1
  let z : ℂ := x
  have hz : ‖z‖ < 1 := by simpa [z, Real.norm_of_nonneg hx0.le] using hx1
  have hz' : ‖z^31‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) hz (by decide)
  have f (a b : ℕ) : Tendsto (fun N => F N z a b) atTop
      (𝓝 ((∏' i : ℕ, (1 - z^(i+1))) * (∏' i : ℕ, (1 - (z^31)^(i+1))) * nahm z a b)) := by
    simp only [ef]
    exact tail_limit hz a b
  have t {w : ℂ} (hw : ‖w‖ < 1) (j : ℤ) (j1 : 1 ≤ j) (j3 : j ≤ 3) :
      Tendsto (fun N => T N w j) atTop
        (𝓝 (∑' i : ℤ, (-1:ℂ)^i.natAbs * w^(i*(5*i-j)/2).toNat)) := by
    simp only [et]
    exact theta_limit hw j1 j3
  have left := (((f 0 0).add ((f 5 31).const_mul (z^2))).add
    ((f 9 62).const_mul (z^8))).add ((f 11 62).const_mul (z^9))
  have right := ((t hz 3 (by decide) (by decide)).mul
    (t hz' 1 (by decide) (by decide))).sub
    (((t hz 1 (by decide) (by decide)).const_mul (z^6)).mul (t hz' 3 (by decide) (by decide)))
  have lim := (left.sub right).const_mul (2*z)
  have zero := vanish P dv hz (total_bound F T ef et P ev)
  simp only [ev] at zero
  have same := tendsto_nhds_unique lim zero
  have nz : 2*z ≠ 0 := mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr hx0.ne')
  have eq := sub_eq_zero.mp ((mul_eq_zero.mp same).resolve_left nz)
  rw [← eq]
  ring

/-- Finite mixed-base congruence after cancelling both factorials.
The coefficient comparison only extends up to degree N−1. -/
def H1 : Prop :=
  ∀ N : ℕ,
    let F : ℕ → ℕ → ℤ[X] := fun a b => ∑ t ∈ range N ×ˢ range N,
      X ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - X^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (X^31)^(i+1)))
    let B : ℤ → ℤ → ℤ[X] := fun a c =>
      ∑ t ∈ Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ),
        X^(a*t.1^2 + t.1*t.2 + c*t.2^2).toNat
    X^N ∣ 2*X*(F 0 0 + X^2 * F 5 31 + X^8 * F 9 62 + X^9 * F 11 62) -
      (B 1 8 - B 2 4)

/-- Finite dissection of the two discriminant −31 forms. -/
def H2 : Prop :=
  ∀ N : ℕ,
    let B : ℤ → ℤ → ℤ[X] := fun a c =>
      ∑ t ∈ Icc (-(N:ℤ)) (N:ℤ) ×ˢ Icc (-(N:ℤ)) (N:ℤ),
        X^(a*t.1^2 + t.1*t.2 + c*t.2^2).toNat
    let T : ℤ[X] → ℤ → ℤ[X] := fun z j =>
      ∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℤ[X])^i.natAbs * z^(i*(5*i-j)/2).toNat
    X^N ∣ (B 1 8 - B 2 4) -
      2*X*(T X 3 * T (X^31) 1 - X^6 * T X 1 * T (X^31) 3)

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_arxiv_2609_28509_R1.H3 := by
  intro mixed dissect
  let F : ℕ → ℂ → ℕ → ℕ → ℂ := fun N z a b =>
    ∑ t ∈ range N ×ˢ range N,
      z ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - z^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (z^31)^(i+1)))
  let T : ℕ → ℂ → ℤ → ℂ := fun N z j =>
    ∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℂ)^i.natAbs * z^(i*(5*i-j)/2).toNat
  let P : ℕ → ℤ[X] := fun N =>
    let F : ℕ → ℕ → ℤ[X] := fun a b => ∑ t ∈ range N ×ˢ range N,
      X ^ (3*t.1^2 + 31*t.1*t.2 + 93*t.2^2 + a*t.1 + b*t.2) *
        (∏ i ∈ Ico t.1 N, (1 - X^(i+1))) *
        (∏ i ∈ Ico t.2 N, (1 - (X^31)^(i+1)))
    let T : ℤ[X] → ℤ → ℤ[X] := fun z j =>
      ∑ i ∈ Icc (-(N:ℤ)) (N:ℤ), (-1:ℤ[X])^i.natAbs * z^(i*(5*i-j)/2).toNat
    2*X*((F 0 0 + X^2 * F 5 31 + X^8 * F 9 62 + X^9 * F 11 62) -
      (T X 3 * T (X^31) 1 - X^6 * T X 1 * T (X^31) 3))
  refine finish F T (by intros; rfl) (by intros; rfl) P ?_ ?_
  · intro N
    have d := dvd_add (mixed N) (dissect N)
    dsimp only at d
    rw [sub_add_sub_cancel] at d
    dsimp only [P]
    rw [mul_sub]
    exact d
  · intro N z
    simp only [P, F, T, map_mul, map_add, map_sub, map_pow, map_sum,
      map_prod, map_one, map_neg, map_ofNat, aeval_X]

end OMA.R_arxiv_2609_28509_R1_H3_R1

