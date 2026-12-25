import OMAReductions.R_mo_490214_R1_H1_R1
import Mathlib

-- Reduction mo-490214.R1.H1.R1.H3.R2 of step mo-490214.R1.H1.R1.H3
-- Credit: @Falcury

namespace OMA.R_mo_490214_R1_H1_R1_H3_R2

open Polynomial

/-!
If Q is a common factor away from 0,1 then the determinant obtained
by evaluating at X and X+1 contains Q(X)Q(X+1). The shift identity
for Bernoulli polynomials removes a large power of X, leaving degree
at most N. Three double zeros are still forced. For an irreducible
not fixed by reflection we may also use its reflected factor.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c89e022f396be9d0ba248a86df11574fa167be25/reductions/mo-490214.R1.H1.R1.lean (via LTS Wiki)
private theorem coeff0_rationalP (n : ℕ) : (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 0 = 0 := by
  simp [Polynomial.coeff_bernoulli]

private theorem coeff1_rationalP_even (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 1 = 0 := by
  rcases he with ⟨k,hk⟩
  have hodd : Odd (n-1) := ⟨k-1, by omega⟩
  have hb := _root_.bernoulli_eq_zero_of_odd hodd (by omega : 1<n-1)
  simp [Polynomial.coeff_bernoulli, show 1≤n by omega, hb]

private theorem coeff2_rationalP_even_ne (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).coeff 2 ≠ 0 := by
  rcases he with ⟨k,hk⟩
  have hForm : n-2 = 2*(k-1) := by omega
  have hb : _root_.bernoulli (n-2) ≠ 0 := by
    rw [hForm]
    exact OMA.R_mo_490214_R1.bernoulli_two_mul_ne_zero (by omega)
  have hc : (n.choose 2 : ℚ) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (by omega : 2≤n)).ne'
  simpa [Polynomial.coeff_bernoulli, show 2≤n by omega] using mul_ne_zero hb hc

private theorem rationalP_even_ne_zero (n : ℕ) (hn : 4≤n) (he : Even n) : (Polynomial.bernoulli n - C (_root_.bernoulli n)) ≠ 0 := by
  intro h
  exact coeff2_rationalP_even_ne n hn he (by simp [h])

private theorem rootMultiplicity_rationalP_zero (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 = 2 := by
  have hp := rationalP_even_ne_zero n hn he
  have hd2 : X^2 ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
    rw [X_pow_dvd_iff]
    intro i hi
    interval_cases i
    · exact coeff0_rationalP n
    · exact coeff1_rationalP_even n hn he
  have lower : 2 ≤ (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 :=
    (le_rootMultiplicity_iff hp).2 (by simpa using hd2)
  have upper : ¬ 3 ≤ (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 0 := by
    intro h
    have hd3 : X^3 ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
      simpa using (le_rootMultiplicity_iff hp).1 h
    exact coeff2_rationalP_even_ne n hn he ((X_pow_dvd_iff.mp hd3) 2 (by decide))
  omega

private theorem rationalP_even_reflect (n : ℕ) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).comp (1-X) = (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
  have hsgn : (-1 : ℚ[X])^n = 1 := he.neg_one_pow
  simp [sub_comp, Polynomial.bernoulli_comp_one_sub_X, hsgn]

private theorem rootMultiplicity_rationalP_one (n : ℕ) (hn : 4≤n) (he : Even n) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).rootMultiplicity 1 = 2 := by
  have hArg : C (-1 : ℚ) * (X : ℚ[X]) + C 1 = 1-X := by
    norm_num
    ring
  have h := rootMultiplicity_comp_C_mul_X_add_C (Polynomial.bernoulli n - C (_root_.bernoulli n))
    (-1 : ℚ) 1 0 (by exact isUnit_one.neg)
  rw [hArg, rationalP_even_reflect n he] at h
  simpa using h.symm.trans (rootMultiplicity_rationalP_zero n hn he)

private theorem standardFactor_dvd_rationalP (n : ℕ) (hn : 4≤n) (he : Even n) :
    (X^2 * (X-1)^2 : ℚ[X]) ∣ (Polynomial.bernoulli n - C (_root_.bernoulli n)) := by
  have hp := rationalP_even_ne_zero n hn he
  have h0 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_zero n hn he])
  have h1 := (le_rootMultiplicity_iff hp).1 (by rw [rootMultiplicity_rationalP_one n hn he])
  have hc : IsCoprime (X : ℚ[X]) (X-1) := ⟨1,-1, by ring⟩
  exact (hc.pow (m:=2) (n:=2)).mul_dvd (by simpa using h0) (by simpa using h1)

lemma cop_eval {q : ℚ[X]} {a : ℚ} (h : q.eval a ≠ 0) : IsCoprime (X-C a) q :=
  (irreducible_X_sub_C a).coprime_iff_not_dvd.mpr fun d => h (dvd_iff_isRoot.mp d)

lemma endpoint_mul {q : ℚ[X]} (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 ≠ 0)
    (n : ℕ) (hn : 4 ≤ n) (he : Even n)
    (hd : q ∣ Polynomial.bernoulli n - C (_root_.bernoulli n)) :
    X^2*(X-1)^2*q ∣ Polynomial.bernoulli n - C (_root_.bernoulli n) := by
  have cop : IsCoprime (X^2*(X-1)^2) q := by
    have e : IsCoprime (X-(1 : ℚ[X])) q := by simpa using cop_eval h1
    have f : IsCoprime X q := by simpa using cop_eval h0
    exact f.pow_left.mul_left e.pow_left
  exact cop.mul_dvd (standardFactor_dvd_rationalP n hn he) hd

lemma det_mul {p r g : ℚ[X]} (h : g ∣ p) (j : g ∣ r) :
    g * g.comp (1+X) ∣ p * r.comp (1+X) - r * p.comp (1+X) := by
  obtain ⟨a,rfl⟩ := h
  obtain ⟨b,rfl⟩ := j
  refine ⟨a*b.comp (1+X)-b*a.comp (1+X),?_⟩
  rw [mul_comp,mul_comp]
  ring

lemma p_deg (n : ℕ) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).natDegree ≤ n := by
  apply natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  simp [coeff_C, coeff_bernoulli, hi.not_ge, show i ≠ 0 by omega]

lemma diff_shift (n : ℕ) :
    (Polynomial.bernoulli n - C (_root_.bernoulli n)).comp (1+X) =
      Polynomial.bernoulli n - C (_root_.bernoulli n) + C (n:ℚ)*X^(n-1) := by
  rw [sub_comp,C_comp,bernoulli_comp_one_add_X,nsmul_eq_mul, map_natCast]
  ring

lemma diff_deg (m n : ℕ) (hm : 4 ≤ m) (gap : m+2 ≤ n) (hem : Even m) (hen : Even n) :
    let p := Polynomial.bernoulli m - C (_root_.bernoulli m)
    let r := Polynomial.bernoulli n - C (_root_.bernoulli n)
    let f := C (n:ℚ) * (X^(n-m)*p) - C (m:ℚ)*r
    f ≠ 0 ∧ f.natDegree ≤ n := by
  intro p r f
  constructor
  · have x2 : X^2 ∣ p := by
      apply X_pow_dvd_iff.mpr
      intro i hi
      interval_cases i
      · exact coeff0_rationalP _
      · exact coeff1_rationalP_even _ hm hem
    have x3 : X^3 ∣ X^(n-m)*p :=
      (pow_dvd_pow X (show 3 ≤ n-m+2 by omega)).trans (by rw [pow_add]; exact mul_dvd_mul_left _ x2)
    have hz := X_pow_dvd_iff.mp x3 2 (by decide)
    intro bad
    have h := congrArg (fun q : ℚ[X] => q.coeff 2) bad
    simp only [f,coeff_sub,coeff_C_mul,hz, mul_zero,zero_sub,coeff_zero,neg_eq_zero] at h
    exact (mul_ne_zero (show (m:ℚ) ≠ 0 by positivity)
      (coeff2_rationalP_even_ne n (by omega) hen)) h
  · apply (natDegree_sub_le _ _).trans
    apply max_le
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add]
      refine natDegree_mul_le.trans ?_
      rw [natDegree_X_pow]
      have hp : p.natDegree ≤ m := p_deg _
      omega
    · refine natDegree_mul_le.trans ?_
      rw [natDegree_C,zero_add]
      exact p_deg _

lemma common_bound (m n : ℕ) (hm : 4 ≤ m) (gap : m+2 ≤ n) (hem : Even m) (hen : Even n)
    (q : ℚ[X]) (h0 : q.eval 0 ≠ 0) (h1 : q.eval 1 ≠ 0)
    (hp : q ∣ Polynomial.bernoulli m - C (_root_.bernoulli m))
    (hr : q ∣ Polynomial.bernoulli n - C (_root_.bernoulli n)) :
    2*q.natDegree + 6 ≤ n ∧
    X^2 * ((X-1)^2*q * ((X+1)^2*q.comp (1+X))) ∣
      C (n:ℚ)*(X^(n-m)*(Polynomial.bernoulli m-C (_root_.bernoulli m))) -
        C (m:ℚ)*(Polynomial.bernoulli n-C (_root_.bernoulli n)) := by
  let p := Polynomial.bernoulli m - C (_root_.bernoulli m)
  let r := Polynomial.bernoulli n - C (_root_.bernoulli n)
  let f := C (n:ℚ) * (X^(n-m)*p) - C (m:ℚ)*r
  let g := X^2*(X-1)^2*q
  let D := (X-1)^2*q * ((X+1)^2*q.comp (1+X))
  have gp : g ∣ p := endpoint_mul h0 h1 _ hm hem hp
  have gr : g ∣ r := endpoint_mul h0 h1 _ (by omega) hen hr
  have det : p * r.comp (1+X) - r * p.comp (1+X) = X^(m-1)*f := by
    have ep : p.comp (1+X) = p + C (m:ℚ)*X^(m-1) := diff_shift m
    have er : r.comp (1+X) = r + C (n:ℚ)*X^(n-1) := diff_shift n
    rw [ep,er,show n-1 = (m-1)+(n-m) by omega,pow_add]
    unfold f
    ring
  have left : g * g.comp (1+X) = X^4 * D := by
    simp only [g,D,mul_comp,pow_comp,sub_comp,one_comp,X_comp]
    ring
  have cop : IsCoprime X D := by
    have nz : D.eval 0 ≠ 0 := by simp [D,eval_comp,h0,h1]
    simpa using cop_eval nz
  have df : D ∣ f := by
    have h := det_mul gp gr
    rw [det,left] at h
    exact cop.symm.pow_right.dvd_of_dvd_mul_left ((dvd_mul_left D _).trans h)
  have x2 : X^2 ∣ f := by
    have ep : X^2 ∣ p := (dvd_mul_right _ _).trans (standardFactor_dvd_rationalP m hm hem)
    have er : X^2 ∣ r := (dvd_mul_right _ _).trans (standardFactor_dvd_rationalP n (by omega) hen)
    exact dvd_sub (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right ep _) _) (dvd_mul_of_dvd_right er _)
  have fact : X^2*D ∣ f := cop.pow_left.mul_dvd x2 df
  refine ⟨?_,fact⟩
  obtain ⟨nz,le⟩ := diff_deg m n hm gap hem hen
  have deg : (X^2*D).natDegree ≤ n := (natDegree_le_of_dvd fact nz).trans le
  have qz : q ≠ 0 := by intro e; simp [e] at h0
  have qtz : q.comp (1+X) ≠ 0 := by
    intro e
    have z := congrArg (fun p : ℚ[X] => p.eval 0) e
    simp [eval_comp,h1] at z
  have tp : (1+X : ℚ[X]).natDegree = 1 := by rw [add_comm,← C_1,natDegree_X_add_C]
  have dp : (X+1 : ℚ[X]).natDegree = 1 := by rw [← C_1,natDegree_X_add_C]
  have dm : (X-1 : ℚ[X]).natDegree = 1 := by rw [← C_1,natDegree_X_sub_C]
  have up : (X+1 : ℚ[X]) ≠ 0 := by intro e; simp [e] at dp
  have um : (X-1 : ℚ[X]) ≠ 0 := by intro e; simp [e] at dm
  unfold D at deg
  rw [natDegree_mul (by simp) (mul_ne_zero (mul_ne_zero (pow_ne_zero _ um) qz)
        (mul_ne_zero (pow_ne_zero _ up) qtz)),
      natDegree_mul (mul_ne_zero (pow_ne_zero _ um) qz) (mul_ne_zero (pow_ne_zero _ up) qtz),
      natDegree_mul (pow_ne_zero _ um) qz, natDegree_mul (pow_ne_zero _ up) qtz,
      natDegree_X_pow,natDegree_pow,natDegree_pow,dm,dp,natDegree_comp,tp] at deg
  omega

lemma reflect_dvd (n : ℕ) (he : Even n) (q : ℚ[X])
    (h : q ∣ Polynomial.bernoulli n - C (_root_.bernoulli n)) :
    q.comp (1-X) ∣ Polynomial.bernoulli n - C (_root_.bernoulli n) := by
  obtain ⟨r,hr⟩ := h
  refine ⟨r.comp (1-X),?_⟩
  rw [← mul_comp,← hr,rationalP_even_reflect n he]

lemma endpoint_free {K : Type*} [Field K] [Algebra ℚ K] {z : K}
    {q : ℚ[X]} (hq : Irreducible q) (hz : aeval z q = 0)
    (a : ℚ) (ne : z ≠ algebraMap ℚ K a) : q.eval a ≠ 0 := by
  intro h
  have hd : X-C a ∣ q := dvd_iff_isRoot.mpr h
  obtain ⟨p,hp⟩ := (irreducible_X_sub_C a).dvd_symm hq hd
  apply ne
  apply sub_eq_zero.mp
  simpa [hz] using congrArg (aeval z) hp

/-- Rule out self-reflecting irreducibles in the adjacent translates
of a single difference polynomial. -/
def H1 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → N < 12*M →
    padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    ∀ q : ℚ[X], Irreducible q → q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
      q ∣ q.comp (1-X) → 2*q.natDegree + 6 ≤ N →
      ¬ X^2 * ((X-1)^2*q * ((X+1)^2*q.comp (1+X))) ∣
        C (N:ℚ)*(X^(N-M)*(Polynomial.bernoulli M-C (_root_.bernoulli M))) -
          C (M:ℚ)*(Polynomial.bernoulli N-C (_root_.bernoulli N))

/-- If reflection produces a second irreducible, both it and its
translate must occur too, giving a four-factor test. -/
def H2 : Prop :=
  ∀ M N : ℕ, 4 ≤ M → M < N → Even M → Even N → N < 12*M →
    padicValNat 2 M = 1 → padicValNat 2 N = 1 →
    ∀ q : ℚ[X], Irreducible q → q.eval 0 ≠ 0 → q.eval 1 ≠ 0 →
      IsCoprime q (q.comp (1-X)) → 4*q.natDegree + 6 ≤ N →
      let r := q * q.comp (1-X)
      ¬ X^2 * ((X-1)^2*r * ((X+1)^2*r.comp (1+X))) ∣
        C (N:ℚ)*(X^(N-M)*(Polynomial.bernoulli M-C (_root_.bernoulli M))) -
          C (M:ℚ)*(Polynomial.bernoulli N-C (_root_.bernoulli N))

theorem main : H1 → H2 → OMA.R_mo_490214_R1_H1_R1.H3 := by
  intro self paired M N hm mn em en small vm vn z hz hz' pm pn
  have gap : M+2 ≤ N := by
    obtain ⟨i,hi⟩ := em
    obtain ⟨j,hj⟩ := en
    omega
  have alg : IsAlgebraic ℚ z := ⟨_, rationalP_even_ne_zero M hm em, pm⟩
  let q := minpoly ℚ z
  have iq : Irreducible q := minpoly.irreducible alg.isIntegral
  have root : aeval z q = 0 := minpoly.aeval ℚ z
  have h0 : q.eval 0 ≠ 0 := by
    apply endpoint_free iq root
    rw [map_zero]
    intro h
    rw [h] at hz
    simp at hz
  have h1 : q.eval 1 ≠ 0 := by
    apply endpoint_free iq root
    rw [map_one]
    intro h
    rw [h,sub_self] at hz'
    simp at hz'
  have dp : q ∣ Polynomial.bernoulli M-C (_root_.bernoulli M) := minpoly.dvd ℚ z pm
  have dr : q ∣ Polynomial.bernoulli N-C (_root_.bernoulli N) := minpoly.dvd ℚ z pn
  by_cases same : q ∣ q.comp (1-X)
  · obtain ⟨dim,fac⟩ := common_bound M N hm gap em en q h0 h1 dp dr
    exact self M N hm mn em en small vm vn q iq h0 h1 same dim fac
  · have cop := iq.coprime_iff_not_dvd.mpr same
    have r0 : (q.comp (1-X)).eval 0 ≠ 0 := by simp [eval_comp,h1]
    have r1 : (q.comp (1-X)).eval 1 ≠ 0 := by simp [eval_comp,h0]
    have rn : q.comp (1-X) ≠ 0 := by intro h; simp [h] at r0
    obtain ⟨dim,fac⟩ := common_bound M N hm gap em en (q*q.comp (1-X))
      (by rw [eval_mul]; exact mul_ne_zero h0 r0) (by rw [eval_mul]; exact mul_ne_zero h1 r1)
      (cop.mul_dvd dp (reflect_dvd M em q dp)) (cop.mul_dvd dr (reflect_dvd N en q dr))
    have nd : (1-X : ℚ[X]).natDegree = 1 := by rw [natDegree_sub,← C_1,natDegree_X_sub_C]
    rw [natDegree_mul iq.ne_zero rn,natDegree_comp,nd] at dim
    exact paired M N hm mn em en small vm vn q iq h0 h1 cop (by omega) fac

end OMA.R_mo_490214_R1_H1_R1_H3_R2
