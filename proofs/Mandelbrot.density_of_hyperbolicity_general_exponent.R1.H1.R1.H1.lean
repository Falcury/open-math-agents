import OMAReductions.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1
import Mathlib

/-!
## Every sufficiently late critical iterate has a root near a boundary point
Credit: @Falcury. This strengthens the boundary statement recalled by Buff,
Epstein and Koch, Eigenvalues of the Thurston operator, p. 22.
We obtain a threshold uniform over the boundary for each radius.
At prime times the first return is exact, whereas for general times
the period may be a proper divisor of the return time.

The Harnack and escape estimates build on our project PR 299850
(Mandelbrot.MLC_general_exponent.R2.H1). Instead of a block of iterates,
we control a single late iterate. Two unusually small nonzero returns
at one parameter must have comparable sizes, by considering their common
multiple. This bounds the normalized logarithms from below pointwise.
On a disk without roots, Harnack upgrades this to uniform control.
-/

open InnerProductSpace Metric Set Function Filter Bornology Mandelbrot
namespace LateCenters

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L119-L125 (via LTS Wiki)
lemma orbit_parameter_continuous (n k : ℕ) :
    Continuous (fun c : ℂ => (fun z => z^n + c)^[k] 0) := by
  induction k with
  | zero => exact continuous_const
  | succ k ih =>
    simp only [Function.iterate_succ_apply']
    exact (ih.pow n).add continuous_id
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L195-L201 (via LTS Wiki)
lemma orbit_bound {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : c ∈ multibrotSet n) (k : ℕ) :
    ‖(fun z : ℂ => z ^ n + c)^[k] 0‖ ≤ 2 := by
  rw [multibrotSet_eq hn] at hc
  have hreal : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hr : ((n : ℝ) - 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  exact (hc k).trans ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hr).trans_eq
    (Real.rpow_one _))
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/121509022149bc1c0a65b8a47ece6de353cf11ae/reductions/Mandelbrot.MLC_general_exponent.R2.lean#L203-L209 (via LTS Wiki)
lemma multibrot_compact {n : ℕ} (hn : 2 ≤ n) : IsCompact (multibrotSet n) := by
  have hb : multibrotSet n ⊆ closedBall (0 : ℂ) 2 := by
    intro c hc
    simpa [Metric.mem_closedBall, zero_pow (show n ≠ 0 by omega)] using orbit_bound hn hc 1
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset _ hb
  rw [multibrotSet_eq hn, ofPred_forall]
  exact isClosed_iInter fun i => isClosed_le (orbit_parameter_continuous n i).norm continuous_const

noncomputable def orb (n k : ℕ) (c : ℂ) := (fun z : ℂ => z ^ n + c)^[k] 0
noncomputable def u (n k : ℕ) (c : ℂ) := Real.log ‖orb n k c‖ / (n : ℝ)^k

lemma orb_succ (n k : ℕ) (c : ℂ) : orb n (k+1) c = (orb n k c)^n + c :=
  iterate_succ_apply' _ _ _

lemma harmonic_u {n k : ℕ} {S : Set ℂ} (nz : ∀ c ∈ S, orb n k c ≠ 0) :
    HarmonicOnNhd (u n k) S := by
  intro c hc
  have ha (j : ℕ) : AnalyticAt ℂ (orb n j) c := by
    induction j with
    | zero => exact analyticAt_const
    | succ j ih =>
      rw [show orb n (j+1) = fun v => (orb n j v)^n + v from funext (orb_succ n j)]
      exact (ih.pow _).add analyticAt_id
  unfold u
  simpa only [div_eq_inv_mul, Pi.smul_def, smul_eq_mul] using
    ((ha k).harmonicAt_log_norm (nz c hc)).const_smul (c := ((n : ℝ)^k)⁻¹)

lemma upper {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : ‖c‖ ≤ 4) (k : ℕ)
    (nz : orb n k c ≠ 0) : u n k c ≤ Real.log 4 := by
  have bound (j : ℕ) : ‖orb n j c‖ + 4 ≤ (4 : ℝ)^(n^j) := by
    induction j with
    | zero => simp [orb]
    | succ j ih =>
      rw [orb_succ, pow_succ, pow_mul]
      have h4 : 8 ≤ (4 : ℝ)^n := by
        exact le_trans (by norm_num : (8 : ℝ) ≤ 4^2) (pow_le_pow_right₀ (by norm_num) hn)
      calc
        _ ≤ ‖orb n j c‖ ^ n + ‖c‖ + 4 := by
          simpa only [norm_pow] using add_le_add_left (norm_add_le ((orb n j c)^n) c) (4 : ℝ)
        _ ≤ ‖orb n j c‖ ^ n + 4^n := by linarith
        _ ≤ (‖orb n j c‖ + 4)^n := pow_add_pow_le (norm_nonneg _) (by norm_num) (by omega)
        _ ≤ _ := pow_le_pow_left₀ (by positivity) ih _
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  apply (div_le_iff₀ (pow_pos hn' k)).mpr
  have h := Real.log_le_log (norm_pos_iff.mpr nz) (show ‖orb n k c‖ ≤ 4^(n^k) by
    linarith [bound k])
  rw [Real.log_pow, Nat.cast_pow, mul_comm] at h
  exact h

lemma escape {n : ℕ} (hn : 2 ≤ n) {y : ℂ} (hy : ‖y‖ ≤ 4) (out : y ∉ multibrotSet n) :
    ∃ a : ℝ, 0 < a ∧ ∃ N : ℕ, ∀ k ≥ N, a ≤ u n k y := by
  have tends : Tendsto (fun k => ‖orb n k y‖) atTop atTop :=
    tendsto_norm_atTop_iff_cobounded.mpr (not_not.mp out)
  obtain ⟨N, hN⟩ := (tends.eventually (eventually_ge_atTop 8)).exists
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  refine ⟨Real.log 4 / (n : ℝ)^N, div_pos (Real.log_pos (by norm_num)) (by positivity), N, ?_⟩
  have grow (j : ℕ) : 2 * (4 : ℝ)^(n^j) ≤ ‖orb n (N+j) y‖ := by
    induction j with
    | zero => norm_num; exact hN
    | succ j ih =>
      rw [← Nat.add_assoc, orb_succ, pow_succ, pow_mul]
      have h2 : (4 : ℝ) ≤ 2^n :=
        le_trans (by norm_num : (4 : ℝ) ≤ 2^2) (pow_le_pow_right₀ (by norm_num) hn)
      have lo : (4 : ℝ) ≤ (4^(n^j))^n := by
        rw [← pow_mul]
        exact le_self_pow₀ (by norm_num) (Nat.mul_ne_zero (pow_ne_zero _ (by omega)) (by omega))
      have h := pow_le_pow_left₀ (by positivity) ih n
      rw [mul_pow] at h
      have rev := norm_sub_le_norm_add (orb n (N+j) y ^ n) y
      rw [norm_pow] at rev
      nlinarith
  intro k hk
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hk
  have hp : (0 : ℝ) < 4^(n^j) := by positivity
  have h := Real.log_le_log hp (show (4 : ℝ)^(n^j) ≤ ‖orb n (N+j) y‖ by linarith [grow j])
  rw [Real.log_pow, Nat.cast_pow] at h
  unfold u
  rw [pow_add, ← div_div, div_right_comm]
  exact div_le_div_of_nonneg_right ((le_div_iff₀ (by positivity : 0 < (n : ℝ)^j)).mpr
    (by rwa [mul_comm])) (by positivity)

-- Two tiny terms with a short gap would yield a center by compactness.

-- Use a generous exponential bound to simplify the induction.
lemma distortion (x y : ℂ) (hx : ‖x‖ ≤ 3) (hy : ‖y‖ ≤ 3) (n : ℕ) :
    ‖x^n-y^n‖ ≤ 6^n * ‖x-y‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show x^(n+1)-y^(n+1) = x*(x^n-y^n) + y^n*(x-y) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_mul,norm_pow]
    have h := pow_le_pow_left₀ (norm_nonneg y) (show ‖y‖ ≤ 6 by linarith) n
    have a := mul_le_mul hx ih (norm_nonneg _) (by norm_num : (0:ℝ) ≤ 3)
    have b := mul_le_mul_of_nonneg_right h (norm_nonneg (x-y))
    rw [pow_succ]
    linarith [show (0:ℝ) ≤ 6^n * ‖x-y‖ by positivity]

-- At a very small return k, the k-th iterate maps the ball of radius
-- 2d around zero into the ball of radius d/2 around the return value.
lemma trap {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) {c : ℂ} (hc : c ∈ multibrotSet n)
    (d : ℝ) (hd : 0 ≤ d) (tiny : 8*(6^n:ℝ)^k*d ≤ 1) (w : ℂ) (hw : ‖w‖ ≤ 2*d) :
    ‖(fun z : ℂ => z^n+c)^[k] w - orb n k c‖ ≤ d/2 := by
  let f := fun z : ℂ => z^n+c
  let L : ℝ := 6^n
  have one : 1 ≤ L := one_le_pow₀ (by norm_num)
  have size : d ≤ 1/8 := by
    have := mul_le_mul_of_nonneg_right (one_le_pow₀ one (n := k)) hd
    change 8*L^k*d ≤ 1 at tiny
    linarith
  have small (i : ℕ) (hi : i ≤ k) : L^i * (2*d)^2 ≤ d/2 := by
    have le := mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one hi) (sq_nonneg d)
    change 8*L^k*d ≤ 1 at tiny
    linarith [mul_le_mul_of_nonneg_right tiny hd]
  have estimate (i : ℕ) (hi : i+1 ≤ k) :
      ‖f^[i+1] w - orb n (i+1) c‖ ≤ L^i * (2*d)^2 := by
    induction i with
    | zero =>
      simp only [iterate_one,orb,f,zero_pow (show n ≠ 0 by omega),zero_add,add_sub_cancel_right,
        norm_pow,pow_zero,one_mul]
      exact (pow_le_pow_left₀ (norm_nonneg w) hw n).trans
        (pow_le_pow_of_le_one (by positivity) (by linarith) hn)
    | succ i ih =>
      have e := ih (by omega)
      have bound : ‖orb n (i+1) c‖ ≤ 2 := orbit_bound hn hc _
      have close := e.trans (small i (by omega))
      have near : ‖f^[i+1] w‖ ≤ 3 := by linarith [norm_sub_norm_le (f^[i+1] w) (orb n (i+1) c)]
      rw [iterate_succ_apply',orb_succ]
      change ‖(f^[i+1] w)^n+c - ((orb n (i+1) c)^n+c)‖ ≤ _
      rw [add_sub_add_right_eq_sub,pow_succ',mul_assoc]
      exact (distortion _ _ near (by linarith : ‖orb n (i+1) c‖ ≤ 3) n).trans
        (mul_le_mul_of_nonneg_left e (by linarith))
  obtain ⟨i,eq⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have e := (estimate i (by omega)).trans (small i (by omega))
  rw [eq]
  exact e

lemma multiples {n k : ℕ} (hn : 2 ≤ n) (hk : 0 < k) {c : ℂ} (hc : c ∈ multibrotSet n)
    (tiny : 8*(6^n:ℝ)^k*‖orb n k c‖ ≤ 1) (m : ℕ) (hm : 0 < m) :
    ‖orb n k c‖/2 ≤ ‖orb n (k*m) c‖ ∧ ‖orb n (k*m) c‖ ≤ 2*‖orb n k c‖ := by
  induction m with
  | zero => omega
  | succ m ih =>
    have prev : ‖orb n (k*m) c‖ ≤ 2*‖orb n k c‖ := by
      by_cases h : m = 0
      · simp [h,orb]
      exact (ih (by omega)).2
    have e := trap hn hk hc _ (norm_nonneg _) tiny _ prev
    have close : ‖orb n (k*(m+1)) c - orb n k c‖ ≤ ‖orb n k c‖/2 := by
      rw [Nat.mul_succ,add_comm]
      unfold orb
      rw [iterate_add_apply]
      exact e
    have lower := norm_sub_norm_le (orb n k c) (orb n (k*(m+1)) c)
    rw [norm_sub_rev] at lower
    constructor <;> linarith [norm_sub_norm_le (orb n (k*(m+1)) c) (orb n k c),
      norm_nonneg (orb n k c)]

-- Compare a fixed small return at j with any other small return at k
-- by looking at the same orbit at time j*k = k*j.
lemma exponential_floor {n : ℕ} (hn : 2 ≤ n) {c : ℂ} (hc : c ∈ multibrotSet n) :
    ∃ D : ℝ, 0 < D ∧ ∀ k : ℕ, 0 < k → orb n k c ≠ 0 →
      D ≤ (6^n:ℝ)^k * ‖orb n k c‖ := by
  by_cases h : ∃ j : ℕ, 0 < j ∧ orb n j c ≠ 0 ∧ 8*(6^n:ℝ)^j*‖orb n j c‖ ≤ 1
  · obtain ⟨j,hj,nz,tj⟩ := h
    have pos := norm_pos_iff.mpr nz
    refine ⟨min (1/8) (‖orb n j c‖/4),by positivity,?_⟩
    intro k hk _
    by_cases tk : 8*(6^n:ℝ)^k*‖orb n k c‖ ≤ 1
    · have lo := (multiples hn hj hc tj k hk).1
      have hi := (multiples hn hk hc tk j hj).2
      rw [mul_comm k j] at hi
      apply (min_le_right _ _).trans
      have one : 1 ≤ (6^n:ℝ)^k := one_le_pow₀ (one_le_pow₀ (by norm_num))
      linarith [mul_le_mul_of_nonneg_right one (norm_nonneg (orb n k c))]
    · exact (min_le_left _ _).trans (by linarith)
  · refine ⟨1/8,by norm_num,?_⟩
    intro k hk nz
    have : ¬ 8*(6^n:ℝ)^k*‖orb n k c‖ ≤ 1 := fun e => h ⟨k,hk,nz,e⟩
    linarith

lemma pointwise {n : ℕ} (hn : 2 ≤ n) (c : ℂ) (hc : ‖c‖ ≤ 4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, orb n k c ≠ 0 → -ε ≤ u n k c := by
  by_cases mem : c ∈ multibrotSet n
  · obtain ⟨D,hD,lower⟩ := exponential_floor hn mem
    have big : 1 < (n:ℝ) := by exact_mod_cast (show 1 < n by omega)
    have tends : Tendsto (fun k : ℕ => (Real.log D - (k:ℝ)*Real.log (6^n)) / (n:ℝ)^k)
        atTop (nhds 0) := by
      have a := (tendsto_pow_const_div_const_pow_of_one_lt 0 big).mul_const (Real.log D)
      have b := (tendsto_pow_const_div_const_pow_of_one_lt 1 big).mul_const (Real.log (6^n))
      simpa only [pow_zero,pow_one,zero_mul,sub_zero,sub_div,div_mul_eq_mul_div,one_mul] using a.sub b
    filter_upwards [eventually_gt_atTop 0,tends.eventually (lt_mem_nhds (neg_neg_of_pos he))]
      with k hk lt nz
    have logle := Real.log_le_log hD (lower k hk nz)
    rw [Real.log_mul (by positivity) (norm_ne_zero_iff.mpr nz),Real.log_pow] at logle
    apply le_trans (le_of_lt (show -ε < (Real.log D - (k:ℝ)*Real.log (6^n)) / (n:ℝ)^k from lt))
    exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  · obtain ⟨a,ha,N,hN⟩ := escape hn hc mem
    filter_upwards [eventually_ge_atTop N] with k hk _
    linarith [hN k hk]

lemma harnack {f : ℂ → ℝ} {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y x < r)
    (hf : HarmonicOnNhd f (closedBall x r)) (hp : ∀ z ∈ sphere x r, 0 ≤ f z) :
    f y ≤ ((r + dist y x)/(r - dist y x)) * f x := by
  have inside : y ∈ ball x r := mem_ball.mpr (by linarith)
  have hc : ContinuousOn f (sphere x r) := hf.continuousOn.mono sphere_subset_closedBall
  have hK : ContinuousOn (poissonKernel x y) (sphere x r) := by
    have ne (z : ℂ) (hz : z ∈ sphere x r) : z - x - (y - x) ≠ 0 := by
      rw [sub_sub_sub_cancel_right, sub_ne_zero]
      exact fun he => (mem_sphere.mp hz).not_lt (he.symm ▸ mem_ball.mp inside)
    unfold poissonKernel
    fun_prop (disch := intros; simp_all [norm_eq_zero])
  have hav : Real.circleAverage f x r = f x :=
    InnerProductSpace.HarmonicOnNhd.circleAverage_eq (by rwa [abs_of_pos hr])
  rw [← hf.circleAverage_poissonKernel_smul inside, ← hav, ← smul_eq_mul,
    ← Real.circleAverage_smul]
  apply Real.circleAverage_mono (ContinuousOn.circleIntegrable hr.le (hK.smul hc))
    (ContinuousOn.circleIntegrable hr.le (continuousOn_const.smul hc))
  intro z hz
  rw [abs_of_pos hr] at hz
  simp only [smul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ (hp z hz)
  rw [poissonKernel_def, sub_sub_sub_cancel_right, ← dist_eq_norm, ← dist_eq_norm,
    ← dist_eq_norm, mem_sphere.mp hz]
  have low : r-dist y x ≤ dist z y := by linarith [dist_triangle z y x, mem_sphere.mp hz]
  have pos : 0 < r-dist y x := by linarith
  apply (div_le_div_iff₀ (sq_pos_of_pos (pos.trans_le low)) pos).mpr
  calc _ = (r+dist y x)*(r-dist y x)^2 := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ pos.le low 2) (by positivity)

lemma uniform {n : ℕ} (hn : 2 ≤ n) {x : ℂ} {r : ℝ} (hr : 0 < r)
    (size : ∀ c ∈ closedBall x (2*r), ‖c‖ ≤ 4) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, (∀ c ∈ closedBall x (2*r), orb n k c ≠ 0) →
      ∀ w ∈ sphere x r, -ε ≤ u n k w := by
  let U := Real.log 4
  have hU : 0 < U := Real.log_pos (by norm_num)
  let δ := r*ε/(4*U+3*ε)
  have hd : 0 < δ := by unfold δ; positivity
  let S := sphere x r
  let V := fun z : S => ball z.val δ
  obtain ⟨t,cover⟩ := (isCompact_sphere x r).elim_finite_subcover V
    (fun z => isOpen_ball) (by
      intro z hz
      exact mem_iUnion.mpr ⟨⟨z,hz⟩,mem_ball_self hd⟩)
  have sub (z : S) : closedBall z.val r ⊆ closedBall x (2*r) := by
    intro w hw
    exact mem_closedBall.mpr (by linarith [dist_triangle w z.val x,mem_sphere.mp z.property,mem_closedBall.mp hw])
  have all : ∀ᶠ k : ℕ in atTop, ∀ z ∈ t, orb n k z.val ≠ 0 → -(ε/2) ≤ u n k z.val := by
    apply (eventually_all_finite t.finite_toSet).mpr
    intro z _
    exact pointwise hn _ (size _ (sub z (mem_closedBall_self hr.le))) (by linarith)
  filter_upwards [all] with k hk nz w hw
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cover hw)
  obtain ⟨zt,hzw⟩ := mem_iUnion.mp hz
  have close : dist w z.val < r*ε/(4*U+3*ε) := mem_ball.mp hzw
  have cl := (lt_div_iff₀ (by positivity : 0 < 4*U+3*ε)).mp close
  have near : dist w z.val < r := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (by positivity : 0 ≤ 4*U+3*ε)]
  have pos : 0 < r - dist w z.val := by linarith
  have harm := (harmonicOnNhd_const (s := closedBall z.val r) U).sub
    (harmonic_u (n := n) (k := k) (fun c h => nz c (sub z h)))
  have cmp := harnack hr near harm (fun c h => sub_nonneg.mpr
    (upper hn (size c (sub z (sphere_subset_closedBall h))) k
      (nz c (sub z (sphere_subset_closedBall h)))))
  change U-u n k w ≤ (r + dist w z.val)/(r - dist w z.val) * (U-u n k z.val) at cmp
  have bound := hk z zt (nz z.val (sub z (mem_closedBall_self hr.le)))
  have res : U-u n k w ≤ U+ε := by
    apply cmp.trans
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ pos).mpr
    linarith [mul_le_mul_of_nonneg_left bound (show 0 ≤ r+dist w z.val by positivity)]
  linarith

/-- Every sufficiently late critical iterate has a zero in a prescribed
neighborhood of a boundary point. This does not specify minimal period. -/
theorem late {n : ℕ} (hn : 2 ≤ n) {x : ℂ} (hx : x ∈ frontier (multibrotSet n))
    {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, ∃ c : ℂ, orb n k c = 0 ∧ dist c x < t := by
  let r := min (t/4) (1/2)
  have hr : 0 < r := by unfold r; positivity
  have rt : r ≤ t/4 := min_le_left _ _
  have ru : r ≤ 1/2 := min_le_right _ _
  have hM : x ∈ multibrotSet n := (multibrot_compact hn).isClosed.frontier_subset hx
  have hx2 : ‖x‖ ≤ 2 := by
    simpa [zero_pow (show n ≠ 0 by omega)] using orbit_bound hn hM 1
  have size (c : ℂ) (hc : c ∈ closedBall x (2*r)) : ‖c‖ ≤ 4 := by
    have d := mem_closedBall.mp hc
    rw [dist_eq_norm] at d
    linarith [norm_sub_norm_le c x]
  rw [frontier_eq_closure_inter_closure] at hx
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx.2 (r/2) (by linarith)
  have near : dist y x < r/2 := by rw [dist_comm]; exact hxy
  have hy4 := size y (mem_closedBall.mpr (by linarith))
  obtain ⟨a,ha,N,large⟩ := escape hn hy4 hy
  let ε := a/10
  have he : 0 < ε := by unfold ε; positivity
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (Real.log 2 / ε) hn'
  filter_upwards [uniform hn hr size he,eventually_ge_atTop K,eventually_ge_atTop N] with k low hKk hNk
  by_contra no
  have nz (c : ℂ) (hc : c ∈ closedBall x (2*r)) : orb n k c ≠ 0 :=
    fun e => no ⟨c,e,(mem_closedBall.mp hc).trans_lt (by linarith)⟩
  have sub : closedBall x r ⊆ closedBall x (2*r) := closedBall_subset_closedBall (by linarith)
  have atX : u n k x ≤ ε := by
    apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)^k)).mpr
    have b := Real.log_le_log (norm_pos_iff.mpr (nz x (mem_closedBall_self (by linarith))))
      (show ‖orb n k x‖ ≤ 2 from orbit_bound hn hM k)
    have j := hK.trans_le (pow_le_pow_right₀ hn'.le hKk)
    linarith [(div_lt_iff₀ he).mp j]
  have harm := (harmonic_u (n := n) (k := k) (S := closedBall x r)
    (fun c h => nz c (sub h))).add (harmonicOnNhd_const (s := closedBall x r) ε)
  have cmp := harnack hr (show dist y x < r by linarith) harm
    (fun c h => by change 0 ≤ u n k c + ε; linarith [low nz c h])
  change u n k y + ε ≤ (r + dist y x)/(r - dist y x) * (u n k x + ε) at cmp
  have le : u n k y + ε ≤ 3*(2*ε) := by
    apply cmp.trans
    have pos : 0 < r-dist y x := by linarith
    have h : (r+dist y x)/(r-dist y x) ≤ 3 := (div_le_iff₀ pos).mpr (by linarith)
    exact (mul_le_mul_of_nonneg_left (show u n k x + ε ≤ 2*ε by linarith)
      (by positivity : 0 ≤ (r+dist y x)/(r-dist y x))).trans
      (mul_le_mul_of_nonneg_right h (by positivity))
  unfold ε at le
  linarith [large k hNk]

lemma away {n : ℕ} (hn : 2 ≤ n) {x : ℂ} (hx : x ∈ frontier (multibrotSet n)) :
    1/4 ≤ ‖x‖ := by
  by_contra! h
  apply hx.2
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset
    (Metric.isOpen_ball.mem_nhds (show x ∈ ball (0:ℂ) (1/4) by simpa using h)) ?_)
  intro c hc
  have sm : ‖c‖ < 1/4 := by simpa using hc
  have bound (k : ℕ) : ‖orb n k c‖ ≤ 1/2 := by
    induction k with
    | zero => norm_num [orb]
    | succ k ih =>
      rw [orb_succ]
      apply (norm_add_le _ _).trans
      rw [norm_pow]
      have hpow := (pow_le_pow_left₀ (norm_nonneg _) ih n).trans
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hn)
      linarith
  rw [multibrotSet_eq hn]
  intro k
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 ≤ ((n:ℝ)-1)⁻¹ := inv_nonneg.mpr (by linarith)
  exact (bound k).trans (le_trans (by norm_num : (1:ℝ)/2 ≤ 1)
    (Real.one_le_rpow (by norm_num) pos))

/-- The threshold can be chosen uniformly over the entire boundary.
At prime times the period is necessarily exact. -/
theorem uniform_late {n : ℕ} (hn : 2 ≤ n) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ k : ℕ in atTop, ∀ x ∈ frontier (multibrotSet n),
      ∃ c : ℂ, orb n k c = 0 ∧ dist c x < t ∧
        (k.Prime → minimalPeriod (fun z : ℂ => z^n+c) 0 = k) := by
  let r := min (t/2) (1/8)
  have hr : 0 < r := by unfold r; positivity
  let S := frontier (multibrotSet n)
  have compact : IsCompact S := (multibrot_compact hn).of_isClosed_subset
    isClosed_frontier (multibrot_compact hn).isClosed.frontier_subset
  obtain ⟨s,cover⟩ := compact.elim_finite_subcover
    (fun z : S => ball z.val r) (fun _ => isOpen_ball) (by
      intro x hx
      exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self hr⟩)
  have all : ∀ᶠ k : ℕ in atTop, ∀ z ∈ s, ∃ c : ℂ, orb n k c = 0 ∧ dist c z.val < r := by
    apply (eventually_all_finite s.finite_toSet).mpr
    exact fun z _ => late hn z.property hr
  filter_upwards [all] with k hk x hx
  obtain ⟨z,hz⟩ := mem_iUnion.mp (cover hx)
  obtain ⟨hzm,hzx⟩ := mem_iUnion.mp hz
  obtain ⟨c,eq,hc⟩ := hk z hzm
  have dx : dist x z.val < r := mem_ball.mp hzx
  have hr1 : r ≤ t/2 := min_le_left _ _
  have hr2 : r ≤ 1/8 := min_le_right _ _
  refine ⟨c,eq,by linarith [dist_triangle c z.val x,dist_comm x z.val],?_⟩
  intro hp
  let f := fun w : ℂ => w^n+c
  have ret : IsPeriodicPt f k 0 := eq
  rcases (Nat.dvd_prime hp).mp ret.minimalPeriod_dvd with h|h
  · have one := isPeriodicPt_minimalPeriod f 0
    rw [h] at one
    have zero : c = 0 := by
      change (0:ℂ)^n+c = 0 at one
      simpa [zero_pow (show n ≠ 0 by omega)] using one
    rw [zero,dist_zero_left] at hc
    linarith [away hn z.property]
  · exact h

end LateCenters

theorem OMA.solution : OMA.R_Mandelbrot_density_of_hyperbolicity_general_exponent_R1_H1_R1.H1 := by
  intro n hn x hx t ht
  obtain ⟨k,hk,h⟩ := ((eventually_gt_atTop 0).and (LateCenters.uniform_late hn ht)).exists
  obtain ⟨c,eq,near,_⟩ := h x hx
  exact ⟨c,k,hk,eq,near⟩
