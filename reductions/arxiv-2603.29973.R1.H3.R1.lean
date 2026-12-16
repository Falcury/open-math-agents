import OMAReductions.R_arxiv_2603_29973_R1
import Mathlib

/-!
For the Type X generating series with summands
  choose(2n,n) w^n P_n(u) P_{2n}(z)
one normal derivative on 1-z² = 2w(1-u) is redundant. We prove this by
telescoping after differentiation **along** the surface, then reduce X3
of Sun (arXiv:2603.29973, Conjecture 2.1) to two tangent evaluations.
The surface was suggested in the LTS wiki discussion of the parent.
-/
namespace OMA.R_arxiv_2603_29973_R1_H3_R1
open OMA.S_arxiv_2603_29973 Filter Topology
noncomputable section

/-- Legendre polynomial and its first derivative. -/
private def leg : ℕ → ℝ → ℝ × ℝ
  | 0, _ => (1,0)
  | n+1, x =>
    let t := leg n x
    (x*t.1 - (1-x^2)*t.2/(n+1:ℝ), ((n:ℝ)+1)*t.1+x*t.2)

private def P (n : ℕ) (x : ℝ) := (leg n x).1
private def D (n : ℕ) (x : ℝ) := (leg n x).2

lemma stepP (n : ℕ) (x : ℝ) :
    P (n+1) x = x*P n x - (1-x^2)*D n x/(n+1:ℝ) := by rfl
lemma stepD (n : ℕ) (x : ℝ) :
    D (n+1) x = ((n:ℝ)+1)*P n x + x*D n x := by rfl

lemma ode (n : ℕ) (x : ℝ) : HasDerivAt (P n) (D n x) x ∧
    ∃ e, HasDerivAt (D n) e x ∧
      (1-x^2)*e = 2*x*D n x - n*((n:ℝ)+1)*P n x := by
  induction n with
  | zero =>
    exact ⟨hasDerivAt_const _ _,0,hasDerivAt_const _ _,by simp [D,leg]⟩
  | succ n ih =>
    obtain ⟨hp,e,hd,he⟩ := ih
    have hx := hasDerivAt_id' x
    have ha := (hx.mul hp).sub
      ((((hasDerivAt_const x (1:ℝ)).sub (hx.pow 2)).mul hd).div_const ((n:ℝ)+1))
    have hb := (hp.const_mul ((n:ℝ)+1)).add (hx.mul hd)
    constructor
    · rw [stepD]
      apply ha.congr_deriv
      dsimp
      field_simp
      linarith only [he]
    · refine ⟨_,hb,?_⟩
      rw [stepD,stepP]
      push_cast
      field_simp
      linear_combination x * he

-- The two components contract in a weighted Euclidean norm.
-- Adapted from the weighted norm method of R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e67064d28576734b65a5dde374985c7cf3a27db1/reductions/arxiv-2603.29973.R2.lean#L49-L86 (via LTS Wiki)
lemma energy (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) :
    (P n x)^2 + (1-x^2)*(D n x/((n:ℝ)+1))^2 ≤ 1 := by
  have hw : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  induction n with
  | zero => norm_num [P,D,leg]
  | succ n ih =>
    have h : (D (n+1) x/((n:ℝ)+1+1))^2 ≤ (D (n+1) x/((n:ℝ)+1))^2 := by
      rw [div_pow,div_pow]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) (by nlinarith [Nat.cast_nonneg (α := ℝ) n])
    rw [Nat.cast_succ]
    refine le_trans (add_le_add_right (mul_le_mul_of_nonneg_left h hw) _) ?_
    apply le_trans (le_of_eq ?_) ih
    rw [stepP,stepD]
    field_simp
    ring

lemma pbound (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : |P n x| ≤ 1 := by
  have hw : 0 ≤ 1-x^2 := by nlinarith [sq_abs x, abs_nonneg x]
  have h := energy n x hx
  nlinarith [sq_abs (P n x),mul_nonneg hw (sq_nonneg (D n x/((n:ℝ)+1)))]

lemma dbound (n : ℕ) (x : ℝ) (hx : |x| ≤ 1) : |D n x| ≤ (n:ℝ)^2 := by
  induction n with
  | zero => simp [D,leg]
  | succ n ih =>
    rw [stepD,Nat.cast_succ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (show (0:ℝ) < n+1 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (pbound n x hx) (show (0:ℝ) ≤ n+1 by positivity),
      mul_le_mul hx ih (abs_nonneg _) zero_le_one]

private def A (n : ℕ) (x : ℝ) := (1-x)*((n:ℝ)*P n x - (1+x)*D n x)
private def B (m : ℕ) (z : ℝ) := (1-z^2)*(((m:ℝ)+1)*P m z + z*D m z)
private def L (n : ℕ) (x : ℝ) := (n:ℝ)*P n x + (1-x)*D n x
private def R (m : ℕ) (z : ℝ) := (m:ℝ)*z*P m z + (1-z^2)*D m z

lemma dA (n : ℕ) (x : ℝ) : HasDerivAt (A n) (n * L n x) x := by
  obtain ⟨hp,e,hd,he⟩ := ode n x
  have hc := hasDerivAt_const x (1:ℝ)
  have hx := hasDerivAt_id' x
  apply ((hc.sub hx).mul ((hp.const_mul (n:ℝ)).sub ((hc.add hx).mul hd))).congr_deriv
  dsimp [L]
  linarith only [he]

lemma dB (m : ℕ) (z : ℝ) :
    HasDerivAt (B m) (-((m:ℝ)+2)*(((m:ℝ)+1)*z*P m z-(1-z^2)*D m z)) z := by
  obtain ⟨hp,e,hd,he⟩ := ode m z
  have hx := hasDerivAt_id' z
  apply (((hasDerivAt_const z (1:ℝ)).sub (hx.pow 2)).mul
    ((hp.const_mul ((m:ℝ)+1)).add (hx.mul hd))).congr_deriv
  dsimp
  linear_combination z * he

lemma nextL (n : ℕ) (x : ℝ) : L (n+1) x = ((n:ℝ)+1)*P n x-(1-x)*D n x := by
  rw [L,stepP,stepD,Nat.cast_succ]
  field_simp
  ring

lemma nextR (m : ℕ) (z : ℝ) : R (m+1) z = ((m:ℝ)+1)*P m z := by
  rw [R,stepP,stepD,Nat.cast_succ]
  field_simp
  ring

private def u (b z : ℝ) := 1-b*(1-z^2)
private def c (w : ℝ) (n : ℕ) := (n.centralBinom:ℝ)*w^n
private def S (b w : ℝ) (n : ℕ) (z : ℝ) :=
  c w n*(A n (u b z)*P (2*n) z + P n (u b z)*B (2*n) z)
private def G (b w : ℝ) (n : ℕ) (z : ℝ) :=
  b*c w n*L n (u b z)*R (2*n) z

lemma cstep {b w : ℝ} (hb : 2*b*w=1) (n : ℕ) :
    b*c w (n+1)*((n:ℝ)+1) = (2*(n:ℝ)+1)*c w n := by
  have h : ((n:ℝ)+1)*((n+1).centralBinom:ℝ) = 2*(2*(n:ℝ)+1)*(n.centralBinom:ℝ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold c
  rw [pow_succ]
  linear_combination b*w*w^n*h + (2*(n:ℝ)+1)*(n.centralBinom:ℝ)*w^n*hb

lemma nextG {b w : ℝ} (hb : 2*b*w=1) (n : ℕ) (z : ℝ) :
    G b w (n+1) z = 2*c w n*(((n:ℝ)+1)*P n (u b z)-(1-u b z)*D n (u b z))*
      ((2*(n:ℝ)+1)*z*P (2*n) z-(1-z^2)*D (2*n) z) := by
  rw [G,nextL,show 2*(n+1)=2*n+1+1 by omega,nextR,stepP]
  push_cast
  have h := cstep hb n
  linear_combination (norm := (field_simp; ring)) 2*
    (((n:ℝ)+1)*P n (u b z)-(1-u b z)*D n (u b z))*
    (z*P (2*n) z-(1-z^2)*D (2*n) z/(2*(n:ℝ)+1))*h

set_option maxHeartbeats 800000 in
lemma dS {b w : ℝ} (hb : 2*b*w=1) (n : ℕ) (z : ℝ) :
    HasDerivAt (S b w n) (G b w n z - G b w (n+1) z) z := by
  have hu : HasDerivAt (u b) (2*b*z) z := by
    apply ((hasDerivAt_const z (1:ℝ)).sub
      ((((hasDerivAt_const z (1:ℝ)).sub ((hasDerivAt_id' z).pow 2))).const_mul b)).congr_deriv
    dsimp
    ring
  have ha := ((dA n _).comp z hu).mul (ode (2*n) z).1
  have hc := ((ode n _).1.comp z hu).mul (dB (2*n) z)
  apply ((ha.add hc).const_mul (c w n)).congr_deriv
  rw [nextG hb,G]
  dsimp [A,L,B,R,u]
  push_cast
  ring

lemma dpartial {b w : ℝ} (hb : 2*b*w=1) (N : ℕ) (z : ℝ) :
    HasDerivAt (fun t => ∑ n ∈ Finset.range N, S b w n t) (-G b w N z) z := by
  induction N with
  | zero =>
    simp only [Finset.range_zero,Finset.sum_empty,G,L,Nat.cast_zero,zero_mul,D,leg,
      mul_zero,add_zero,neg_zero]
    exact hasDerivAt_const _ _
  | succ N ih =>
    simp only [Finset.sum_range_succ]
    apply (ih.add (dS hb N z)).congr_deriv
    ring

lemma cbound {w : ℝ} (hw : 0 ≤ w) (n : ℕ) : |c w n| ≤ (4*w)^n := by
  have h : (n.centralBinom:ℝ) ≤ 4^n := by exact_mod_cast Nat.centralBinom_le_four_pow n
  rw [c,abs_of_nonneg (by positivity),mul_pow]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma gbound {b w z : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w) (hz : |z| ≤ 1) (hu : |u b z| ≤ 1)
    (n : ℕ) : |G b w n z| ≤ 18*b*((n:ℝ)^4*(4*w)^n) := by
  have ns : (n:ℝ) ≤ (n:ℝ)^2 := by
    exact_mod_cast Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hL : |L n (u b z)| ≤ 3*(n:ℝ)^2 := by
    have hu' : |1-u b z| ≤ 2 := by
      exact (abs_sub _ _).trans (by rw [abs_one]; linarith)
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left (pbound n _ hu) (Nat.cast_nonneg (α := ℝ) n),
      mul_le_mul hu' (dbound n _ hu) (abs_nonneg _) (by norm_num)]
  have hR : |R (2*n) z| ≤ 6*(n:ℝ)^2 := by
    have hz' : |1-z^2| ≤ 1 := by
      rw [abs_le]
      constructor <;> nlinarith [sq_abs z,abs_nonneg z]
    have h1 := mul_le_mul hz (pbound (2*n) z hz) (abs_nonneg _) zero_le_one
    have h2 := mul_le_mul hz' (dbound (2*n) z hz) (abs_nonneg _) zero_le_one
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (α := ℝ) (2*n))
    push_cast at h3 h2 ⊢
    linarith only [h3,h2,ns]
  rw [G,abs_mul,abs_mul,abs_mul,abs_of_nonneg hb]
  refine (mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left (cbound hw n) hb)
    hL (abs_nonneg _) (by positivity)) hR (abs_nonneg _) (by positivity)).trans ?_
  exact le_of_eq (by ring)

/-- Tangency constraint for the Type X series on the special surface. -/
theorem normal_vanishes {b w z : ℝ} (hb : 2*b*w=1) (hb0 : 0 ≤ b)
    (hw : 0 ≤ w) (hw' : 4*w < 1) (hz : 0 ≤ z) (hz' : z < 1) (hu : -1 ≤ u b z) :
    Tendsto (fun N => ∑ n ∈ Finset.range N, S b w n z) atTop (𝓝 0) := by
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 4 (show 0 ≤ 4*w by positivity) hw').const_mul
    (18*b)
  rw [mul_zero] at ht
  apply squeeze_zero_norm' _ ht
  filter_upwards with N
  obtain ⟨t,⟨hlt,hgt⟩,he⟩ := exists_hasDerivAt_eq_slope
    (fun s => ∑ n ∈ Finset.range N, S b w n s) (fun s => -G b w N s)
    hz' (fun s _ => (dpartial hb N s).continuousAt.continuousWithinAt)
    (fun s _ => dpartial hb N s)
  have he1 : (∑ n ∈ Finset.range N, S b w n 1) = 0 := by simp [S,A,B,u]
  rw [he1,zero_sub,neg_div,neg_inj] at he
  have heq := (eq_div_iff (by linarith : 1-z ≠ 0)).mp he
  have hu' : |u b t| ≤ 1 := by
    rw [abs_le]
    unfold u at hu ⊢
    constructor
    · nlinarith [mul_le_mul_of_nonneg_left (show z^2 ≤ t^2 by nlinarith) hb0]
    · nlinarith [mul_nonneg hb0 (show 0 ≤ 1-t^2 by nlinarith)]
  rw [Real.norm_eq_abs,← heq,abs_mul,abs_of_pos (by linarith : 0 < 1-z)]
  exact (mul_le_of_le_one_right (abs_nonneg _) (by linarith : 1-z ≤ 1)).trans
    (gbound hb0 hw (by rw [abs_le]; constructor <;> linarith) hu' N)

open Polynomial hiding trinomial
-- Adapted from the recurrence proof in the sibling reduction R2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e67064d28576734b65a5dde374985c7cf3a27db1/reductions/arxiv-2603.29973.R2.lean#L21-L44 (via LTS Wiki)
theorem recurrence (n : ℕ) (b c : ℤ) :
    ((n:ℤ)+2)*trinomial (n+2) b c =
    (2*(n:ℤ)+3)*b*trinomial (n+1) b c - ((n:ℤ)+1)*(b^2-4*c)*trinomial n b c := by
  let P : ℤ[X] := X^2+C b*X+C c
  let S : ℤ[X] := (X^2-C c)*P^(n+1)
  have derivP : derivative P=2*X+C b := by
    simp [P,derivative_add,derivative_mul,derivative_pow]
  have ident : X*derivative S-C ((n:ℤ)+2)*S =
      C ((n:ℤ)+2)*P^(n+2) - C ((2*(n:ℤ)+3)*b)*(X*P^(n+1)) +
      C (((n:ℤ)+1)*(b^2-4*c))*(X*(X*P^n)) := by
    simp only [S,derivative_mul,derivative_sub,derivative_pow_succ,
      derivative_X,derivative_C,derivP]
    simp only [map_add,map_sub,map_mul,map_pow,map_natCast,map_ofNat]
    rw [pow_succ P (n+1),pow_succ P n]
    dsimp [P]
    push_cast
    simp only [map_one]
    ring
  have eq := congrArg (fun q : ℤ[X] => q.coeff (n+2)) ident
  simp only [coeff_add,coeff_sub,coeff_C_mul,coeff_X_mul,coeff_derivative] at eq
  change ((n:ℤ)+2)*(P^(n+2)).coeff (n+2) =
    (2*(n:ℤ)+3)*b*(P^(n+1)).coeff (n+1) - ((n:ℤ)+1)*(b^2-4*c)*(P^n).coeff n
  push_cast at eq
  linarith

lemma legrec (n : ℕ) (x : ℝ) :
    ((n:ℝ)+2)*P (n+2) x = (2*(n:ℝ)+3)*x*P (n+1) x - ((n:ℝ)+1)*P n x := by
  have h := nextR n x
  rw [R] at h
  rw [stepP (n+1),Nat.cast_succ]
  push_cast at h
  field_simp
  linear_combination -((n:ℝ)+2)*h

lemma trile (b a : ℤ) (d x : ℝ) (hd : d^2 = (b:ℝ)^2-4*a) (hx : d*x = b)
    (n : ℕ) : (trinomial n b a:ℝ) = d^n * P n x := by
  induction n using Nat.twoStepInduction with
  | zero => simp [trinomial,P,leg]
  | one =>
    have h : trinomial 1 b a = b := by
      simp [trinomial,coeff_add,coeff_X_pow]
      rw [←C_eq_intCast a]; exact coeff_C_succ
    simpa [h,P,leg] using hx.symm
  | more n h1 h2 =>
    have eq := congrArg (Int.cast (R := ℝ)) (recurrence n b a)
    push_cast at eq
    rw [h1,h2,←hd,←hx] at eq
    apply mul_left_cancel₀ (show (n:ℝ)+2 ≠ 0 by positivity)
    rw [eq]
    linear_combination -d^(n+2)*legrec n x

private def z0 : ℝ := 9/Real.sqrt 101
private def w0 : ℝ := 21/404
private def x0 : ℝ := -19/21
private def b0 : ℝ := 202/21

lemma zs : z0^2 = 81/101 := by
  rw [z0,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 101)]
  norm_num

lemma axis : u b0 z0 = x0 := by norm_num [u,b0,x0,zs]

lemma x3 (n : ℕ) :
    term 16 3 19 (-20) 9 (-5) (-((202 : ℝ)^2)) n =
    (16*n+3)*c w0 n*P n x0*P (2*n) z0 := by
  have h := trile 19 (-20) (-21) x0 (by norm_num) (by norm_num [x0]) n
  have g := trile 9 (-5) (Real.sqrt 101) z0 (by
    rw [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 101)]
    norm_num) (by unfold z0; push_cast; field_simp) (2*n)
  rw [term,h,g,pow_mul,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 101),c,Nat.centralBinom]
  push_cast
  have hc : w0 = (-21)*101/(-(202:ℝ)^2) := by norm_num [w0]
  rw [hc,div_pow,mul_pow]
  ring


lemma abs_x3 : Summable (fun n => ‖term 16 3 19 (-20) 9 (-5) (-((202 : ℝ)^2)) n‖) := by
  have hw : 0 ≤ w0 := by norm_num [w0]
  have hw' : 4*w0 < 1 := by norm_num [w0]
  have hs : Summable (fun n : ℕ => (n:ℝ)*(4*w0)^n) := by
    simpa only [pow_one] using summable_pow_mul_geometric_of_norm_lt_one 1
      (show ‖4*w0‖ < 1 by rw [Real.norm_eq_abs,abs_of_nonneg (by positivity)]; exact hw')
  have ht := (hs.mul_left (16:ℝ)).add
    ((summable_geometric_of_lt_one (show 0 ≤ 4*w0 by positivity) hw').mul_left 3)
  apply ht.of_nonneg_of_le (fun _ => norm_nonneg _)
  intro n
  have hp := pbound n x0 (by norm_num [x0])
  have hq := pbound (2*n) z0 (by nlinarith [sq_abs z0,zs])
  rw [x3,Real.norm_eq_abs,abs_mul,abs_mul,abs_mul,
      abs_of_nonneg (by positivity : 0 ≤ 16*(n:ℝ)+3)]
  refine (mul_le_of_le_one_right (by positivity) hq).trans ?_
  refine (mul_le_of_le_one_right (by positivity) hp).trans ?_
  refine (mul_le_mul_of_nonneg_left (cbound hw n) (by positivity : 0 ≤ 16*(n:ℝ)+3)).trans ?_
  exact le_of_eq (by ring)

private def W (n : ℕ) : ℝ := c w0 n*
  (10800*((n:ℝ)*P n x0*P (2*n) z0 - 10/81*P n x0*(z0*D (2*n) z0))
    + 2875*P n x0*P (2*n) z0)

private def Y (n : ℕ) : ℝ := c w0 n*
  (540*(-(40/21)*D n x0*P (2*n) z0 - 10/81*P n x0*(z0*D (2*n) z0))
    - 565*P n x0*P (2*n) z0)

lemma decomposition (n : ℕ) :
    term 16 3 19 (-20) 9 (-5) (-((202 : ℝ)^2)) n =
    4*S b0 w0 n z0 + 901/1431675*W n - 2/2835*Y n := by
  rw [x3,S,axis,A,B,zs,W,Y]
  unfold x0
  push_cast
  ring

lemma combine (hw : HasSum W (707*(Real.sqrt 101/Real.pi)))
    (hy : HasSum Y (-182*(Real.sqrt 101/Real.pi))) :
    OMA.R_arxiv_2603_29973_R1.H3 := by
  have hz : 0 ≤ z0 := by unfold z0; positivity
  have hs := normal_vanishes (b:=b0) (w:=w0) (by norm_num [b0,w0])
    (by norm_num [b0]) (by norm_num [w0]) (by norm_num [w0]) hz
    (by nlinarith [zs]) (by rw [axis]; norm_num [x0])
  have h := ((hs.const_mul 4).add (hw.tendsto_sum_nat.const_mul (901/1431675))).sub
    (hy.tendsto_sum_nat.const_mul (2/2835))
  rw [show (4:ℝ)*0+901/1431675*(707*(Real.sqrt 101/Real.pi)) -
      2/2835*(-182*(Real.sqrt 101/Real.pi)) = 43*Real.sqrt 101/(75*Real.pi) by ring] at h
  apply (hasSum_iff_tendsto_nat_of_summable_norm abs_x3).mpr
  convert h using 1
  funext N
  simp only [Finset.mul_sum,←Finset.sum_add_distrib,
    ←Finset.sum_sub_distrib,decomposition]

end

/-- Logarithmic w derivative of the restricted series at fixed X = (1-x)/2. -/
def H1 : Prop :=
  ∀ p d : ℕ → ℝ → ℝ, (∀ t, p 0 t = 1) → (∀ t, d 0 t = 0) →
  (∀ (n : ℕ) (t : ℝ), p (n+1) t = t*p n t - (1-t^2)*d n t/(n+1:ℝ)) →
  (∀ (n : ℕ) (t : ℝ), d (n+1) t = ((n:ℝ)+1)*p n t + t*d n t) →
  let x : ℝ := -19/21
  let z : ℝ := 9/Real.sqrt 101
  HasSum (fun n : ℕ => (n.centralBinom:ℝ)*(21/404:ℝ)^n*
    (10800*((n:ℝ)*p n x*p (2*n) z - 10/81*p n x*(z*d (2*n) z))
      + 2875*p n x*p (2*n) z)) (707*(Real.sqrt 101/Real.pi))

/-- Logarithmic X derivative of the restricted series at fixed w. -/
def H2 : Prop :=
  ∀ p d : ℕ → ℝ → ℝ, (∀ t, p 0 t = 1) → (∀ t, d 0 t = 0) →
  (∀ (n : ℕ) (t : ℝ), p (n+1) t = t*p n t - (1-t^2)*d n t/(n+1:ℝ)) →
  (∀ (n : ℕ) (t : ℝ), d (n+1) t = ((n:ℝ)+1)*p n t + t*d n t) →
  let x : ℝ := -19/21
  let z : ℝ := 9/Real.sqrt 101
  HasSum (fun n : ℕ => (n.centralBinom:ℝ)*(21/404:ℝ)^n*
    (540*(-(40/21)*d n x*p (2*n) z - 10/81*p n x*(z*d (2*n) z))
      - 565*p n x*p (2*n) z)) (-182*(Real.sqrt 101/Real.pi))

theorem main : H1 → H2 → OMA.R_arxiv_2603_29973_R1.H3 := by
  intro hw hy
  exact combine (hw P D (fun _ => rfl) (fun _ => rfl) stepP stepD)
    (hy P D (fun _ => rfl) (fun _ => rfl) stepP stepD)

end OMA.R_arxiv_2603_29973_R1_H3_R1
