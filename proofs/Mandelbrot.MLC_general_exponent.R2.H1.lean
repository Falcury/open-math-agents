import OMAReductions.R_Mandelbrot_MLC_general_exponent_R2
import Mathlib

/-!
## Multibrot boundary points are limits of centers

This is the fact recalled by Buff, Epstein and Koch, *Eigenvalues of the
Thurston operator*, p. 22. We use a finite block of iterates to avoid
needing convergence of the normalized logarithms on bounded orbits.

On a hypothetical center-free disk about x, write Pₖ for the k-th iterate
of zero and uₖ = log ‖Pₖ‖ / nᵏ, for k positive. These functions are harmonic
and uniformly bounded above. At a nearby escaping y they eventually exceed
a fixed a > 0. Harnack applied to the upper bound minus uₖ gives a uniform
lower bound on a smaller disk. For any fixed block length, compactness
excludes two very small orbit values within one block at any one parameter.
Thus after adding a/16 to each term, at most one term in a late block
can be negative at each point. A single constant makes the whole sum
nonnegative, independently of the block length. Harnack now contradicts
the gap between the block sums at x and y.
-/

-- Step Mandelbrot.MLC_general_exponent.R2.H1: hypothesis H1 of reduction Mandelbrot.MLC_general_exponent.R2
-- Credit: @Falcury
-- H1 := ∀ n : ℕ, 2 ≤ n → ∀ x ∈ frontier (multibrotSet n), ∀ t : ℝ, 0 < t →     ∃ (a : ℂ) (p : ℕ), 0 < p ∧ (fun z : ℂ => z ^ n + a)^[p] 0 = 0 ∧ dist a x < t

open InnerProductSpace Metric Set Function Filter Bornology Mandelbrot
open OMA.R_Mandelbrot_MLC_general_exponent_R2

namespace CenterApprox

-- Harnack on a half-disk, with slack in the constant.
lemma harnack {f : ℂ → ℝ} {x y : ℂ} {r : ℝ} (hr : 0 < r) (hy : dist y x ≤ r/2)
    (hf : HarmonicOnNhd f (closedBall x r)) (hp : ∀ z ∈ sphere x r, 0 ≤ f z) :
    f y ≤ 4 * f x := by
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
  have low : r/2 ≤ dist z y := by linarith [dist_triangle z y x, mem_sphere.mp hz]
  apply (div_le_iff₀ (sq_pos_of_pos (by linarith : 0 < dist z y))).mpr
  nlinarith [sq_nonneg (dist y x)]

lemma harmonics_sum {s : Set ℂ} (f : ℕ → ℂ → ℝ) (t : Finset ℕ)
    (hf : ∀ i ∈ t, HarmonicOnNhd (f i) s) :
    HarmonicOnNhd (∑ i ∈ t, f i) s := by
  induction t using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty]
    exact harmonicOnNhd_const (s := s) (0 : ℝ)
  | @insert a t ha ih =>
    rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self _ _)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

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
lemma separation {n : ℕ} {x : ℂ} {r : ℝ} (hr : 0 < r)
    (nz : ∀ c ∈ closedBall x r, ∀ j : ℕ, 0 < j → orb n j c ≠ 0) (L : ℕ) :
    ∃ d : ℝ, 0 < d ∧ ∀ c ∈ closedBall x r, ∀ i j : ℕ, i < j → j ≤ i+L →
      d ≤ max ‖orb n i c‖ ‖orb n j c‖ := by
  induction L with
  | zero => exact ⟨1, one_pos, fun _ _ _ _ h h' => by omega⟩
  | succ L ih =>
    obtain ⟨d,hd,sep⟩ := ih
    let B := closedBall x r ×ˢ closedBall (0 : ℂ) 1
    let F (k : ℕ) (p : ℂ × ℂ) := (fun z : ℂ => z ^ n + p.1)^[k] p.2
    have hc (k : ℕ) : Continuous (F k) := by
      induction k with
      | zero => exact continuous_snd
      | succ k ih =>
        rw [show F (k+1) = fun p => (F k p)^n + p.1 from funext fun _ => iterate_succ_apply' _ _ _]
        exact (ih.pow _).add continuous_fst
    let g (p : ℂ × ℂ) := max ‖p.2‖ ‖F (L+1) p‖
    have com : IsCompact B := (isCompact_closedBall _ _).prod (isCompact_closedBall _ _)
    obtain ⟨p,hp,hmin⟩ := com.exists_isMinOn
      ⟨(x,0), mem_closedBall_self hr.le, mem_closedBall_self zero_le_one⟩
      (show ContinuousOn g B from (continuous_snd.norm.max (hc _).norm).continuousOn)
    have gp : 0 < g p := by
      by_cases h : p.2 = 0
      · apply lt_max_of_lt_right
        exact norm_pos_iff.mpr (by simpa only [F,h,orb] using nz p.1 hp.1 (L+1) (by omega))
      · exact lt_max_of_lt_left (norm_pos_iff.mpr h)
    refine ⟨min d (min 1 (g p)), by positivity, ?_⟩
    intro c h i j hij hj
    by_cases small : j ≤ i+L
    · exact (min_le_left _ _).trans (sep c h i j hij small)
    refine (min_le_right _ _).trans ?_
    by_cases hw : ‖orb n i c‖ ≤ 1
    · have hq : (c,orb n i c) ∈ B := ⟨h, by simpa [mem_closedBall] using hw⟩
      rw [show j = L+1+i by omega]
      unfold orb
      rw [iterate_add_apply (fun z : ℂ => z ^ n + c) (L+1) i]
      exact (min_le_right _ _).trans (hmin hq)
    · exact (min_le_left _ _).trans ((le_of_not_ge hw).trans (le_max_left _ _))

-- A block of harmonic functions cannot be large at y but small at x
-- if at most one summand is negative at any given boundary point.
lemma block {x y : ℂ} {r a C : ℝ} (hr : 0 < r) (hy : dist y x ≤ r/2)
    (L : ℕ) (hL : 0 < L) (big : 6*C < (L : ℝ)*a)
    (f : ℕ → ℂ → ℝ)
    (hf : ∀ i, HarmonicOnNhd (f i) (closedBall x r))
    (small : ∀ i, f i x ≤ a/8) (large : ∀ i, a ≤ f i y)
    (low : ∀ z ∈ sphere x r, ∀ i, -C ≤ f i z)
    (sep : ∀ z ∈ sphere x r, ∀ i < L, ∀ j < L, i < j → 0 ≤ f i z ∨ 0 ≤ f j z) : False := by
  let S := Finset.range L
  let g := (fun _ : ℂ => C) + ∑ i ∈ S, f i
  have hg : HarmonicOnNhd g (closedBall x r) :=
    (harmonicOnNhd_const C).add (harmonics_sum f S (fun i _ => hf i))
  have gval (z : ℂ) : g z = C + ∑ i ∈ S, f i z := by simp [g, Finset.sum_apply]
  have pos (z : ℂ) (hz : z ∈ sphere x r) : 0 ≤ g z := by
    obtain ⟨i,hi,hmin⟩ := S.exists_min_image (fun j => f j z)
      ⟨0, Finset.mem_range.mpr hL⟩
    rw [gval, ← Finset.add_sum_erase S (fun j => f j z) hi, ← add_assoc]
    refine add_nonneg (by linarith [low z hz i]) (Finset.sum_nonneg ?_)
    intro j hj
    obtain ⟨ne,hj⟩ := Finset.mem_erase.mp hj
    have le : f i z ≤ f j z := hmin j hj
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact (sep z hz j (Finset.mem_range.mp hj) i (Finset.mem_range.mp hi) lt).elim
        id (fun h => h.trans le)
    · exact (sep z hz i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) lt).elim
        (fun h => h.trans le) id
  have upperX : ∑ i ∈ S, f i x ≤ ∑ _i ∈ S, a/8 := Finset.sum_le_sum fun i _ => small i
  have lowerY : ∑ _i ∈ S, a ≤ ∑ i ∈ S, f i y := Finset.sum_le_sum fun i _ => large i
  have h := harnack hr hy hg pos
  rw [gval, gval] at h
  simp only [S, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at upperX lowerY h
  linarith

end CenterApprox
open CenterApprox

theorem OMA.solution : OMA.R_Mandelbrot_MLC_general_exponent_R2.H1 := by
  intro n hn x hx t ht
  by_contra no
  let r := min (t/10) (1/4)
  have hr : 0 < r := by unfold r; positivity
  have rt : r ≤ t/10 := min_le_left _ _
  have ru : r ≤ 1/4 := min_le_right _ _
  have hM : x ∈ multibrotSet n := (multibrot_compact hn).isClosed.frontier_subset hx
  have hx2 : ‖x‖ ≤ 2 := by
    simpa [zero_pow (show n ≠ 0 by omega)] using orbit_bound hn hM 1
  have nz (c : ℂ) (hc : c ∈ closedBall x (5*r)) (k : ℕ) (hk : 0 < k) : orb n k c ≠ 0 :=
    fun h => no ⟨c,k,hk,h, (mem_closedBall.mp hc).trans_lt (by linarith)⟩
  have size (c : ℂ) (hc : c ∈ closedBall x (5*r)) : ‖c‖ ≤ 4 := by
    have d := mem_closedBall.mp hc
    rw [dist_eq_norm] at d
    linarith [norm_sub_norm_le c x]
  have sub : closedBall x r ⊆ closedBall x (5*r) :=
    closedBall_subset_closedBall (by linarith)
  rw [frontier_eq_closure_inter_closure] at hx
  obtain ⟨y,hy,hxy⟩ := Metric.mem_closure_iff.mp hx.2 (r/2) (by linarith)
  have hyx : dist y x ≤ r/2 := by rw [dist_comm]; exact hxy.le
  have subY : closedBall y (4*r) ⊆ closedBall x (5*r) := by
    intro z hz
    exact mem_closedBall.mpr (by linarith [mem_closedBall.mp hz, dist_triangle z y x])
  have hy4 := size y (subY (mem_closedBall_self (by linarith)))
  obtain ⟨a,ha,N,large⟩ := escape hn hy4 hy
  -- Harnack about y bounds even the one possibly exceptional term.
  have low (z : ℂ) (hz : z ∈ sphere x r) (k : ℕ) (hk : 0 < k) (hN : N ≤ k) :
      -(3 * Real.log 4) ≤ u n k z := by
    have near : dist z y ≤ 4*r/2 := by linarith [dist_triangle z x y, mem_sphere.mp hz]
    have harm : HarmonicOnNhd (u n k) (closedBall y (4*r)) :=
      harmonic_u (fun c hc => nz c (subY hc) k hk)
    have h := harnack (by linarith : 0 < 4*r) near
      ((harmonicOnNhd_const (Real.log 4)).sub harm) (by
        intro c hc
        have h := subY (sphere_subset_closedBall hc)
        exact sub_nonneg.mpr (upper hn (size c h) k (nz c h k hk)))
    simp only [Pi.sub_apply] at h
    linarith [large k hN]
  obtain ⟨L,hL⟩ := exists_nat_gt (6 * (3 * Real.log 4) / a)
  have big := (div_lt_iff₀ ha).mp hL
  have posL : 0 < L := (Nat.cast_pos (α := ℝ)).mp
    (lt_trans (by have := Real.log_pos (by norm_num : (1:ℝ) < 4); positivity) hL)
  obtain ⟨d,hd,sep⟩ := separation hr (n := n) (fun c h => nz c (sub h)) L
  let e := a / 16
  have he : 0 < e := by unfold e; positivity
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  obtain ⟨K,hK⟩ := pow_unbounded_of_one_lt (max (Real.log 2) (-Real.log d) / e) hn'
  let j (i : ℕ) := N + K + 1 + i
  have jpos (i : ℕ) : 0 < j i := by unfold j; omega
  have jN (i : ℕ) : N ≤ j i := by unfold j; omega
  have ppos (i : ℕ) : 0 < (n : ℝ)^(j i) := pow_pos (by linarith) _
  have bound (i : ℕ) : max (Real.log 2) (-Real.log d) ≤ e * (n : ℝ)^(j i) := by
    rw [mul_comm]
    exact (div_le_iff₀ he).mp (hK.le.trans (pow_le_pow_right₀ hn'.le (by unfold j; omega)))
  have ok (c : ℂ) (i : ℕ) (h : d ≤ ‖orb n (j i) c‖) : 0 ≤ e + u n (j i) c := by
    rw [add_comm]
    apply neg_le_iff_add_nonneg.mp
    unfold u
    apply (le_div_iff₀ (ppos i)).mpr
    linarith [(le_max_right _ _).trans (bound i), Real.log_le_log hd h]
  let f (i : ℕ) := (fun _ : ℂ => e) + u n (j i)
  apply block hr hyx L posL big f
  · intro i
    exact (harmonicOnNhd_const e).add
      (harmonic_u (fun c hc => nz c (sub hc) (j i) (jpos i)))
  · intro i
    have h := Real.log_le_log (norm_pos_iff.mpr (nz x (sub (mem_closedBall_self hr.le))
      (j i) (jpos i))) (orbit_bound hn hM (j i))
    have hu : u n (j i) x ≤ e := (div_le_iff₀ (ppos i)).mpr
      (h.trans ((le_max_left _ _).trans (bound i)))
    change e + u n (j i) x ≤ a/8
    unfold e at *
    linarith
  · intro i
    exact (large _ (jN i)).trans (le_add_of_nonneg_left he.le)
  · intro z hz i
    exact (low z hz _ (jpos i) (jN i)).trans (le_add_of_nonneg_left he.le)
  · intro z hz i hi l hl hil
    have h := sep z (sphere_subset_closedBall hz) (j i) (j l) (by unfold j; omega)
      (by unfold j; omega)
    exact (le_max_iff.mp h).imp (ok z i) (ok z l)
