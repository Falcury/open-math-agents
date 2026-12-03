import Mathlib
import OMAStatements.S_oeis_a269043

/-! Growth of the multiplicities of reflected prime sums in A269043.
DavidS416's project note of 2026-11-30 gives a single collision at every
center using explicit bounds of Dusart. Here shrinking disjoint ranges of
shifts yield arbitrarily many distinct values with prescribed multiplicity.
The analytic input is the classical expansion for the nth prime through o(n).
See Christian Axler, New Estimates for the nth Prime Number (2019),
https://arxiv.org/abs/1706.03651, for a stronger expansion and references. -/
namespace ReflectedPrimeMultiplicity
open Filter Set Real OMA.S_oeis_a269043

noncomputable def model (x : ℝ) := x*(log x + log (log x)-1)
private noncomputable def slope (x : ℝ) := log x + log (log x) + (log x)⁻¹
private noncomputable def curvature (x : ℝ) := (1+(log x)⁻¹-((log x)⁻¹)^2)/x

private lemma derivatives {x : ℝ} (hx : 1 < x) :
    HasDerivAt model (slope x) x ∧ HasDerivAt slope (curvature x) x := by
  have x0 : x ≠ 0 := by positivity
  have l0 : log x ≠ 0 := (Real.log_pos hx).ne'
  have d := Real.hasDerivAt_log x0
  have dd := (Real.hasDerivAt_log l0).comp x d
  constructor
  · convert (hasDerivAt_id x).mul ((d.add dd).sub_const 1) using 1
    all_goals first | rfl | (simp [model,slope,Function.comp_def] <;> field_simp <;> ring)
  · convert (d.add dd).add (d.inv l0) using 1
    all_goals first | rfl | (simp [slope,curvature,Function.comp_def] <;> field_simp <;> ring)

private lemma midpoint {n k : ℝ} (hk : 0 ≤ k) (f g : ℝ → ℝ)
    (df : ∀ x∈Icc (n-k) (n+k), HasDerivAt f (g x) x)
    (dg : ∀ x∈Icc (n-k) (n+k), ∃ z ≥ 0, HasDerivAt g z x) :
    2*f n ≤ f (n-k)+f (n+k) := by
  let I := Icc (n-k) (n+k)
  have diff : DifferentiableOn ℝ g I := fun x hx =>
    (dg x hx).choose_spec.2.differentiableAt.differentiableWithinAt
  have mono : MonotoneOn g I := monotoneOn_of_deriv_nonneg (convex_Icc ..)
    diff.continuousOn (diff.mono interior_subset) fun x hx => by
      obtain ⟨z,hz,d⟩ := dg x (interior_subset hx)
      rwa [d.deriv]
  have fd : DifferentiableOn ℝ f I := fun x hx => (df x hx).differentiableAt.differentiableWithinAt
  have cv : ConvexOn ℝ I f := MonotoneOn.convexOn_of_deriv (convex_Icc ..)
      fd.continuousOn (fd.mono interior_subset) (fun x hx y hy hxy => by
        rw [(df x (interior_subset hx)).deriv,(df y (interior_subset hy)).deriv]
        exact mono (interior_subset hx) (interior_subset hy) hxy)
  have h := cv.2 (show n-k ∈ I from ⟨le_rfl,by linarith⟩)
    (show n+k ∈ I from ⟨by linarith,le_rfl⟩)
    (show (0:ℝ)≤1/2 by norm_num) (show (0:ℝ)≤1/2 by norm_num) (by norm_num)
  simp only [smul_eq_mul,show 1/2*(n-k)+1/2*(n+k)=n by ring] at h
  linarith

private lemma qder (c x : ℝ) : HasDerivAt (fun y : ℝ => c*y^2) (2*c*x) x := by
  convert (hasDerivAt_pow 2 x).const_mul c using 1 <;> first | rfl | ring

private lemma lder (c x : ℝ) : HasDerivAt (fun y : ℝ => 2*c*y) (2*c) x := by
  simpa using (hasDerivAt_id x).const_mul (2*c)

/-- On the central half of the indices the reflected smooth main term has
a two-sided quadratic increment. -/
theorem model_spread {n k : ℝ} (hn : 10 ≤ n) (hk : 0 ≤ k) (hk' : 2*k ≤ n) :
    k^2/(2*n) ≤ model (n-k)+model (n+k)-2*model n ∧
    model (n-k)+model (n+k)-2*model n ≤ 4*k^2/n := by
  have n0 : 0 < n := by linarith
  have d (x : ℝ) (hx : x∈Icc (n-k) (n+k)) :
      HasDerivAt model (slope x) x ∧ HasDerivAt slope (curvature x) x ∧
      1/(2*n) ≤ curvature x ∧ curvature x ≤ 4/n := by
    obtain ⟨hx1,hx2⟩ := hx
    have xpos : 0 < x := by linarith
    have lx : 1 ≤ log x := by
      apply (Real.le_log_iff_exp_le xpos).mpr
      linarith [Real.exp_one_lt_three]
    have ip : 0 ≤ (log x)⁻¹ := by positivity
    have il : (log x)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ lx
    have ds := derivatives (show 1<x by linarith)
    refine ⟨ds.1,ds.2,?_,?_⟩
    · unfold curvature
      apply (div_le_div_iff₀ (by positivity) xpos).mpr
      have h : 0 ≤ (log x)⁻¹ - ((log x)⁻¹)^2 := by nlinarith [mul_nonneg ip (sub_nonneg.mpr il)]
      nlinarith [mul_nonneg n0.le h]
    · unfold curvature
      apply (div_le_div_iff₀ xpos n0).mpr
      nlinarith [mul_nonneg n0.le (sq_nonneg ((log x)⁻¹)),
        mul_nonneg n0.le (sub_nonneg.mpr il)]
  let lo := 1/(4*n)
  let hi := 2/n
  have low := midpoint hk (fun x => model x-lo*x^2) (fun x => slope x-2*lo*x)
    (fun x hx => (d x hx).1.sub (qder lo x))
    (fun x hx => ⟨_,by rw [show 2*lo=1/(2*n) by dsimp [lo]; ring]; exact sub_nonneg.mpr (d x hx).2.2.1,(d x hx).2.1.sub (lder lo x)⟩)
  have high := midpoint hk (fun x => hi*x^2-model x) (fun x => 2*hi*x-slope x)
    (fun x hx => (qder hi x).sub (d x hx).1)
    (fun x hx => ⟨_,by rw [show 2*hi=4/n by dsimp [hi]; ring]; exact sub_nonneg.mpr (d x hx).2.2.2,(lder hi x).sub (d x hx).2.1⟩)
  dsimp [lo,hi] at low high
  constructor
  · linarith only [show k^2/(2*n) = 1/(4*n)*(n-k)^2+1/(4*n)*(n+k)^2-2*(1/(4*n)*n^2) by ring,low]
  · linarith only [show 4*k^2/n = 2/n*(n-k)^2+2/n*(n+k)^2-2*(2/n*n^2) by ring,high]

/-- Standard nth-prime expansion, with an explicit sublinear error convention. -/
def PrimeExpansion : Prop := ∀ ε : ℝ, 0<ε → ∃ M : ℕ, ∀ j≥M,
  |(prime j:ℝ)-model j| ≤ ε*j

noncomputable def reflected (n k : ℕ) := prime (n+k)+prime (n-k)

private theorem uniform (hp : PrimeExpansion) {ε : ℝ} (he : 0<ε) :
    ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, 2*k ≤ n →
      (k:ℝ)^2/(2*n)-ε*n ≤ (reflected n k:ℝ)-2*model n ∧
      (reflected n k:ℝ)-2*model n ≤ 4*(k:ℝ)^2/n+ε*n := by
  obtain ⟨M,hM⟩ := hp (ε/2) (by positivity)
  filter_upwards [eventually_ge_atTop (2*M+10)] with n hn
  intro k hk
  have ha := abs_le.mp (hM (n+k) (by omega))
  have hb := abs_le.mp (hM (n-k) (by omega))
  push_cast [Nat.cast_sub (show k≤n by omega)] at ha hb
  have h := model_spread (n:=(n:ℝ)) (k:=(k:ℝ)) (by exact_mod_cast (show 10≤n by omega))
    (by positivity) (by exact_mod_cast hk)
  simp only [reflected,Nat.cast_add]
  constructor <;> linarith [ha.1,ha.2,hb.1,hb.2,h.1,h.2]

private lemma card_of_band (T : Finset ℕ) (hT : T.Nonempty) (a b : ℝ)
    (bounds : ∀ t∈T, a ≤ t ∧ (t:ℝ) ≤ b) : (T.card : ℝ) ≤ b-a+1 := by
  let l := T.min' hT
  let u := T.max' hT
  have hlu : l≤u := T.min'_le_max' hT
  have c := Finset.card_le_card (show T ⊆ Finset.Icc l u from
    fun t ht => Finset.mem_Icc.mpr ⟨T.min'_le t ht,T.le_max' t ht⟩)
  rw [Nat.card_Icc] at c
  have cc : (T.card:ℝ) ≤ (u:ℝ)+1-l := by
    exact_mod_cast (show (T.card:ℤ) ≤ (u:ℤ)+1-l by omega)
  linarith [(bounds l (T.min'_mem hT)).1,(bounds u (T.max'_mem hT)).2]

private lemma band (hp : PrimeExpansion) (m : ℕ) {t : ℝ}
    (ht : 0<t) (ht4 : t ≤ 1/4) (hm : 40*(m:ℝ)*t ≤ 1) :
    ∀ᶠ n : ℕ in atTop, ∃ v : ℕ,
      2*model n+t^2*n/4 ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*model n+17*t^2*n ∧
      m < ((Finset.Ico 1 n).filter (fun k => reflected n k=v)).card := by
  have large : ∀ᶠ n : ℕ in atTop, 2*((m:ℝ)+2)/t < (n:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually_gt_atTop _
  filter_upwards [large, uniform hp (show 0<t^2/4 by positivity)] with n hn h
  have n0 : 0<(n:ℝ) := lt_trans (by positivity) hn
  have big := (div_lt_iff₀ ht).mp hn
  let K := ⌊t*n⌋₊
  let A := Finset.Icc (K+1) (2*K)
  have kl : (K:ℝ) ≤ t*n := Nat.floor_le (by positivity)
  have ku : t*n < (K:ℝ)+1 := Nat.lt_floor_add_one _
  have Kpos : 0<K := by
    by_contra! hz
    have hz' : K=0 := by omega
    rw [hz'] at ku
    norm_num at ku
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have size : A.card=K := by simp [A,Nat.card_Icc]; omega
  have ne : A.Nonempty := Finset.card_pos.mp (by omega)
  let T := A.image (reflected n)
  have Tne : T.Nonempty := ne.image _
  have posk (k : ℕ) (hk : k∈A) :
      1 ≤ k ∧ k < n ∧ 2*k ≤ n ∧ t*n ≤ (k:ℝ) ∧ (k:ℝ) ≤ 2*t*n := by
    obtain ⟨low,up⟩ := Finset.mem_Icc.mp hk
    have low' : (K:ℝ)+1 ≤ k := by exact_mod_cast low
    have up' : (k:ℝ) ≤ 2*K := by exact_mod_cast up
    have half : 2*(k:ℝ) ≤ n := by nlinarith [mul_nonneg n0.le (sub_nonneg.mpr ht4)]
    have half' : 2*k≤n := by exact_mod_cast half
    exact ⟨by omega,by omega,half',by linarith,by linarith⟩
  have bounds (v : ℕ) (hv : v∈T) :
      2*model n+t^2*n/4 ≤ (v:ℝ) ∧ (v:ℝ) ≤ 2*model n+17*t^2*n := by
    obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨_,_,half,low,up⟩ := posk k hk
    obtain ⟨a,b⟩ := h k half
    have klow := sq_le_sq' (show -(k:ℝ) ≤ t*n by nlinarith [mul_pos ht n0, Nat.cast_nonneg (α:=ℝ) k]) low
    have kup := sq_le_sq' (show -(2*t*n) ≤ (k:ℝ) by nlinarith [mul_pos ht n0, Nat.cast_nonneg (α:=ℝ) k]) up
    have a' : t^2*n/2 ≤ (k:ℝ)^2/(2*n) := (le_div_iff₀ (by positivity)).mpr (by nlinarith)
    have b' : 4*(k:ℝ)^2/n ≤ 16*t^2*n := (div_le_iff₀ n0).mpr (by nlinarith)
    constructor <;> linarith
  have cnt := card_of_band T Tne _ _ bounds
  have gap : T.card*m < A.card := by
    rw [size]
    have w : (T.card:ℝ) ≤ 17*t^2*n+1 := by nlinarith [mul_nonneg (sq_nonneg t) n0.le]
    have e := mul_le_mul_of_nonneg_right w (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
    have z := mul_nonneg (mul_nonneg ht.le n0.le) (sub_nonneg.mpr hm)
    have zz := mul_nonneg (mul_nonneg (sq_nonneg t) n0.le) (Nat.cast_nonneg m : 0 ≤ (m:ℝ))
    exact_mod_cast (show (T.card:ℝ)*m < K by nlinarith)
  obtain ⟨v,hv,hcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (f:=reflected n) (fun k hk => Finset.mem_image_of_mem _ hk) gap
  refine ⟨v,(bounds v hv).1,(bounds v hv).2,hcard.trans_le (Finset.card_le_card ?_)⟩
  intro k hk
  obtain ⟨ha,hv'⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_Ico.mpr ⟨(posk k ha).1,(posk k ha).2.1⟩,hv'⟩

/-- For every requested number of values and representations, all sufficiently
large centers have that many distinct sums with at least that multiplicity.
They can even all lie within any prescribed positive multiple of n above the
reflected smooth main term. -/
theorem many (hp : PrimeExpansion) (m R : ℕ) (cap : ℝ) (hc : 0<cap) :
    ∀ᶠ n : ℕ in atTop, ∃ V : Finset ℕ, V.card=R ∧ ∀ v∈V,
      2*model n < (v:ℝ) ∧ (v:ℝ) < 2*model n+cap*n ∧
      m < ((Finset.Ico 1 n).filter (fun k => reflected n k=v)).card := by
  induction R generalizing cap with
  | zero => exact Filter.Eventually.of_forall fun _ => ⟨∅,by simp,by simp⟩
  | succ R ih =>
    let t := min (1/(100*((m:ℝ)+1))) (min 1 (cap/100))
    have ht : 0<t := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
    have t1 : t ≤ 1/(100*((m:ℝ)+1)) := min_le_left ..
    have t2 : t ≤ cap/100 := (min_le_right ..).trans (min_le_right ..)
    have t3 : t ≤ 1 := (min_le_right ..).trans (min_le_left ..)
    have mt := (le_div_iff₀ (by positivity)).mp t1
    have hm : 40*(m:ℝ)*t ≤ 1 := by nlinarith [mul_nonneg (Nat.cast_nonneg m : 0≤(m:ℝ)) ht.le]
    have ht4 : t ≤ 1/4 := by nlinarith [mul_nonneg (Nat.cast_nonneg m : 0≤(m:ℝ)) ht.le]
    have upper : 17*t^2 < cap := by nlinarith [mul_nonneg ht.le (sub_nonneg.mpr t3)]
    have tpos : 0<t^2/8 := by positivity
    filter_upwards [ih (t^2/8) tpos,band hp m ht ht4 hm,eventually_ge_atTop 1] with n prior add hn
    obtain ⟨V,hcard,previous⟩ := prior
    obtain ⟨v,hv1,hv2,hvm⟩ := add
    have npos : 0<(n:ℝ) := by exact_mod_cast (show 0<n by omega)
    have gap : t^2/8*(n:ℝ) < t^2*n/4 := by nlinarith [mul_pos (sq_pos_of_pos ht) npos]
    have high : 17*t^2*n < cap*n := mul_lt_mul_of_pos_right upper npos
    have ext : v∉V := fun h => by linarith [(previous v h).2.1]
    refine ⟨insert v V,by rw [Finset.card_insert_of_notMem ext,hcard],?_⟩
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | old
    · exact ⟨by linarith [mul_pos tpos npos],by linarith,hvm⟩
    · obtain ⟨lo,hi,mul⟩ := previous w old
      exact ⟨lo,by nlinarith [mul_pos (sq_pos_of_pos ht) npos],mul⟩

/-- Values achieved by at least r proper shifts at center n. For r=2 the
cardinality is exactly the OEIS sequence A269043. -/
noncomputable def repeatedValues (n r : ℕ) : Finset ℕ :=
  ((Finset.Ico 1 n).image (reflected n)).filter fun v =>
       r ≤ ((Finset.Ico 1 n).filter (fun k => reflected n k=v)).card

theorem multiplicity_counts_tendsto (hp : PrimeExpansion) (r : ℕ) :
    Tendsto (fun n => (repeatedValues n r).card) atTop atTop := by
  apply tendsto_atTop.2
  intro R
  filter_upwards [many hp r R 1 (by norm_num)] with n h
  obtain ⟨V,hcard,h⟩ := h
  rw [← hcard]
  apply Finset.card_le_card
  intro v hv
  have hm := (h v hv).2.2
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (Nat.zero_lt_of_lt hm)
  obtain ⟨hk,heq⟩ := Finset.mem_filter.mp hk
  exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,hk,heq⟩,hm.le⟩

end ReflectedPrimeMultiplicity
