import OMAReductions.R_arxiv_2603_17434_R3_H2_R1
import Mathlib

-- Reduction arxiv-2603.17434.R3.H2.R1.H2.R2 of step arxiv-2603.17434.R3.H2.R1.H2
-- Credit: @Falcury

/-!
# Large prime powers and the remaining factor pairs

Source: https://arxiv.org/abs/2603.17434, Conjecture 3.3.
Theorem large_power proves the bound whenever some prime power dividing n
exceeds the complementary factor. No squarefreeness or coprimality assumption
is needed. The remaining three steps concern incomparable divisors only.

We use the Vieta descent from R1.H1 and Chebyshev identities from
R1.H2.R1.H2.R1, with source links at the relevant lemmas. Write U_r = S_{r-1}
and V_r = C_r evaluated at x ≥ 3. In a nontrivial representation n = U_t,
t ≥ 3, either t = 2r+1 and n = (U_{r+1}-U_r)(U_{r+1}+U_r), or t = 2r
and n = U_r V_r. The ratios in these two cases straddle √5.

If n = P*m with P an odd prime power greater than m, the first pair must
be m,P. For the second pair P divides V_r. If r is odd, composition at
a prime index l dividing r contradicts the linear coefficient ±l of C_l.
Thus r is even and V_{r/2} is a square root of 2 modulo P below P/2.
This fixes V_r and then x. The mixed case is excluded by small_system.
For P a power of two take m odd. The unordered pair must be P/2,2m.

Finally not_nested shows that for different x the two smaller factors cannot
divide one another, even in the absence of a large prime power.
-/

namespace OMA.R_arxiv_2603_17434_R3_H2_R1_H2_R2

open Polynomial.Chebyshev

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L43-L46 (via LTS Wiki)
private theorem second_next (x i : ℤ) :
    ((S ℤ (i + 1)).eval x) = x * ((S ℤ i).eval x) - ((S ℤ (i - 1)).eval x) := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    using congrArg (Polynomial.eval x) (S_add_one ℤ i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L48-L51 (via LTS Wiki)
private theorem second_plus_two (x i : ℤ) :
    ((S ℤ (i + 2)).eval x) = x * ((S ℤ (i + 1)).eval x) - ((S ℤ i).eval x) := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X]
    using congrArg (Polynomial.eval x) (S_add_two ℤ i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L62-L80 (via LTS Wiki)
private theorem second_add (x i : ℤ) (j : ℕ) :
    ((S ℤ (i + j)).eval x) = ((S ℤ i).eval x) * ((S ℤ j).eval x) - ((S ℤ (i - 1)).eval x) * ((S ℤ ((j : ℤ) - 1)).eval x) ∧
    ((S ℤ (i + j - 1)).eval x) = ((S ℤ i).eval x) * ((S ℤ ((j : ℤ) - 1)).eval x) -
      ((S ℤ (i - 1)).eval x) * ((S ℤ ((j : ℤ) - 2)).eval x) := by
  induction j with
  | zero => norm_num
  | succ j ih =>
    simp only [Nat.cast_succ]
    rcases ih with ⟨h, hp⟩
    have h₀ : (j : ℤ) + 1 - 1 = j := by omega
    have h₁ : (j : ℤ) + 1 - 2 = (j : ℤ) - 1 := by omega
    rw [h₀, h₁, show i + ((j : ℤ) + 1) - 1 = i + j by ring]
    refine ⟨?_, h⟩
    rw [show i + ((j : ℤ) + 1) = (i + j) + 1 by ring,
      second_next x (i + j), h, hp, second_next x j]
    have recurrence := second_next x ((j : ℤ) - 1)
    rw [show (j : ℤ) - 1 + 1 = j by omega,
      show (j : ℤ) - 1 - 1 = (j : ℤ) - 2 by omega] at recurrence
    linear_combination ((S ℤ (i - 1)).eval x) * recurrence

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L82-L87 (via LTS Wiki)
private theorem second_invariant (x i : ℤ) :
    ((S ℤ (i - 1)).eval x) ^ 2 + ((S ℤ i).eval x) ^ 2 - x * ((S ℤ (i - 1)).eval x) * ((S ℤ i).eval x) = 1 := by
  have h := congrArg (Polynomial.eval x) (S_sq_add_S_sq ℤ (i - 1))
  rw [show i - 1 + 1 = i by ring] at h
  simpa only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
    Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one] using h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L94-L97 (via LTS Wiki)
private theorem first_eq (x i : ℤ) :
    ((C ℤ i).eval x) = 2 * ((S ℤ i).eval x) - x * ((S ℤ (i - 1)).eval x) := by
  simpa only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
    Polynomial.eval_ofNat] using congrArg (Polynomial.eval x) (C_eq_S_sub_X_mul_S ℤ i)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L104-L109 (via LTS Wiki)
private theorem first_double (x i : ℤ) : ((C ℤ (i + i)).eval x) = ((C ℤ i).eval x) ^ 2 - 2 := by
  have h := congrArg (Polynomial.eval x) (C_mul_C ℤ i i)
  simp only [Polynomial.eval_mul, Polynomial.eval_add, sub_self, C_zero,
    Polynomial.eval_ofNat] at h
  linear_combination -h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/arxiv-2603.17434.R1.H2.R1.H2.R1.lean#L111-L121 (via LTS Wiki)
private theorem second_positive (x : ℤ) (hx : 2 ≤ x) (i : ℕ) :
    0 < ((S ℤ i).eval x) ∧ ((S ℤ i).eval x) ≤ ((S ℤ ((i : ℤ) + 1)).eval x) := by
  induction i with
  | zero => simpa  using (show (0 : ℤ) < 1 ∧ 1 ≤ x by omega)
  | succ i ih =>
    simp only [Nat.cast_succ]
    have hp : 0 < ((S ℤ ((i : ℤ) + 1)).eval x) := ih.1.trans_le ih.2
    refine ⟨hp, ?_⟩
    rw [second_next x ((i : ℤ) + 1), show (i : ℤ) + 1 - 1 = i by omega]
    have hm := mul_nonneg (show 0 ≤ x - 2 by omega) hp.le
    linarith [ih.2]

private theorem trace_step (x i : ℤ) :
    (C ℤ (i+2)).eval x = x*(C ℤ (i+1)).eval x - (C ℤ i).eval x := by
  rw [C_add_two]
  simp

private theorem trace_growth {x : ℤ} (hx : 3 ≤ x) (j : ℕ) :
    0 < (C ℤ j).eval x ∧ (C ℤ j).eval x < (C ℤ ((j:ℤ)+1)).eval x := by
  induction j with
  | zero => norm_num; omega
  | succ j ih =>
    rw [Nat.cast_succ, show (j:ℤ)+1+1 = j+2 by ring, trace_step]
    have h := ih.1.trans ih.2
    exact ⟨h, by nlinarith [ih.2]⟩

private theorem trace_mono {x : ℤ} (hx : 3 ≤ x) {i j : ℕ} (h : i ≤ j) :
    (C ℤ i).eval x ≤ (C ℤ j).eval x := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih =>
    rw [Nat.cast_succ]
    exact ih.trans (trace_growth hx j).2.le

private theorem trace_ge {x : ℤ} (hx : 3 ≤ x) {j : ℕ} (h : 1 ≤ j) :
    x ≤ (C ℤ j).eval x := by simpa using trace_mono hx h

private theorem odd_expansion (x : ℤ) (i : ℕ) :
    ∃ s a b : ℤ, (s = 1 ∨ s = -1) ∧
      (C ℤ (2*i)).eval x = 2*s + x^2*a ∧
      (C ℤ (2*i+1)).eval x = x*(s*(2*i+1) + x^2*b) := by
  induction i with
  | zero => exact ⟨1,0,0, by norm_num⟩
  | succ i ih =>
    obtain ⟨s,a,b,hs,he,ho⟩ := ih
    let u := s*(2*(i:ℤ)+1)+x^2*b-a
    have hu : (C ℤ (2*i+2)).eval x = 2*(-s)+x^2*u := by
      rw [trace_step, he, ho]
      dsimp [u]
      ring
    refine ⟨-s,u,u-b,by omega,?_,?_⟩
    · rw [Nat.cast_succ, mul_add, mul_one]
      exact hu
    · rw [Nat.cast_succ, mul_add, mul_one, show 2*(i:ℤ)+2+1 = 2*i+1+2 by ring,
        trace_step, show 2*(i:ℤ)+1+1 = 2*i+2 by ring, hu, ho]
      ring

private theorem trace_odd_prime {x : ℤ} (hx : 3 ≤ x) {l : ℕ} (hl : l.Prime) (hodd : l ≠ 2) :
    ∃ w s b : ℤ, (s = 1 ∨ s = -1) ∧ (C ℤ l).eval x = x*w ∧
      w = s*l+x^2*b ∧ x^2-3 ≤ w := by
  obtain ⟨i, hi⟩ := hl.odd_of_ne_two hodd
  obtain ⟨s,a,b,hs,_,ho⟩ := odd_expansion x i
  have eq : (l:ℤ) = 2*i+1 := by omega
  rw [← eq] at ho
  refine ⟨s*l+x^2*b,s,b,hs,ho,rfl,?_⟩
  have h3 := trace_mono hx (show 3 ≤ l by have := hl.two_le; omega)
  have he : (C ℤ 3).eval x = x*(x^2-3) := by
    rw [show (3:ℤ) = 1+2 by decide, trace_step]
    norm_num [C_two]
    ring
  rw [ho] at h3
  norm_num only [Nat.cast_ofNat] at h3
  rw [he] at h3
  exact le_of_mul_le_mul_left h3 (by omega)

private theorem small_factor {p v w y : ℤ} {e : ℕ} (hp : Prime p) (hpos : 2 ≤ p)
    (hy : 0 < y) (hv : y^2 < v) (hv3 : 3 ≤ v) (hw : v^2-3 ≤ w)
    (heq : p^e*y = v*w) : p ∣ v ∧ p^2 ∣ w := by
  have hy2 : y+2 ≤ v := by by_cases h : y = 1 <;> nlinarith
  have hv0 : 0 < v := by omega
  have hw0 : 0 < w := by nlinarith
  have hvp : p ∣ v := by
    by_contra hn
    obtain ⟨a, ha⟩ := hp.pow_dvd_of_dvd_mul_left e hn (show p^e ∣ v*w from ⟨y,heq.symm⟩)
    have hh : y = v*a := by
      apply mul_left_cancel₀ (show p^e ≠ 0 by positivity)
      rw [heq, ha]; ring
    have := Int.le_of_dvd hy (show v ∣ y from ⟨a,hh⟩)
    omega
  refine ⟨hvp, ?_⟩
  have hpv := Int.le_of_dvd hv0 hvp
  have lt : p*y < w := by nlinarith [mul_le_mul_of_nonneg_right hpv hy.le]
  by_contra hn
  have hwpy : w ∣ p*y := by
    by_cases h : p ∣ w
    · obtain ⟨b,hb⟩ := h
      have nb : ¬ p ∣ b := by
        intro hd
        exact hn (by rw [hb, sq]; exact mul_dvd_mul_left _ hd)
      have hd : p^e ∣ v*p*b := ⟨y, by rw [heq,hb]; ring⟩
      obtain ⟨a,ha⟩ := hp.pow_dvd_of_dvd_mul_right e nb hd
      have hh : y = a*b := by
        apply mul_left_cancel₀ (show p^e ≠ 0 by positivity)
        rw [heq,hb,← mul_assoc,ha]; ring
      exact ⟨a, by rw [hh,hb]; ring⟩
    · obtain ⟨a,ha⟩ := hp.pow_dvd_of_dvd_mul_right e h (show p^e ∣ v*w from ⟨y,heq.symm⟩)
      have hh : y = a*w := by
        apply mul_left_cancel₀ (show p^e ≠ 0 by positivity)
        rw [heq,ha]; ring
      exact ⟨p*a, by rw [hh]; ring⟩
  exact (not_le_of_gt lt) (Int.le_of_dvd (by positivity) hwpy)

private theorem trace_even {p : ℕ} (hp : p.Prime) (hp3 : 2 ≤ p) {e r : ℕ}
    {x y : ℤ} (hy : 0 < y) (hx : y^2 < x) (hx3 : 3 ≤ x) (hr : 2 ≤ r)
    (he : (C ℤ r).eval x = (p:ℤ)^e*y) : 2 ∣ r := by
  by_contra hn
  obtain ⟨l,hl,hd⟩ := Nat.exists_prime_and_dvd (show r ≠ 1 by omega)
  have ho : l ≠ 2 := by rintro rfl; contradiction
  obtain ⟨j,rfl⟩ := hd
  have hj : 1 ≤ j := Nat.pos_of_ne_zero (by intro h; rw [h,mul_zero] at hr; omega)
  let v := (C ℤ j).eval x
  have hv : x ≤ v := trace_ge hx3 hj
  obtain ⟨w,s,b,hs,hw,hb,hlo⟩ := trace_odd_prime (hx3.trans hv) hl ho
  rw [Nat.cast_mul, C_mul, Polynomial.eval_comp, hw] at he
  have hpZ := Nat.prime_iff_prime_int.mp hp
  obtain ⟨hv',hw'⟩ := small_factor hpZ (by omega) hy (hx.trans_le hv) (hx3.trans hv) hlo he.symm
  have hd : (p:ℤ)^2 ∣ s*l := by
    rw [show s*(l:ℤ) = w-v^2*b by linear_combination -hb]
    exact dvd_sub hw' (dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hv' 2) _)
  have hd' : (p:ℤ)^2 ∣ (l:ℤ) := by
    rcases hs with hs|hs <;> simpa [hs] using hd
  have hdN : p^2 ∣ l := by exact_mod_cast hd'
  have eq := (Nat.prime_dvd_prime_iff_eq hp hl).mp
    ((dvd_pow_self p (by decide : 2 ≠ 0)).trans hdN)
  have := Nat.le_of_dvd hl.pos hdN
  nlinarith

private theorem no_four {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) : ¬ (p:ℤ) ∣ 4 := by
  intro hd
  have h : p ∣ 2^2 := by norm_num; exact_mod_cast hd
  have := Nat.le_of_dvd (by decide : 0 < 2) (hp.dvd_of_dvd_pow h)
  omega

private theorem product_split {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {e : ℕ}
    {a b m x y : ℤ} (he : a*b = (p:ℤ)^e*m) (hc : a*x+b*y = 4) :
    (p:ℤ)^e ∣ a ∨ (p:ℤ)^e ∣ b := by
  have h : (p:ℤ)^e ∣ a*b := ⟨m,he⟩
  have hpZ := Nat.prime_iff_prime_int.mp hp
  by_cases ha : (p:ℤ) ∣ a
  · have hb : ¬ (p:ℤ) ∣ b := by
      intro hb
      exact no_four hp hp3 (hc ▸ dvd_add (dvd_mul_of_dvd_left ha x) (dvd_mul_of_dvd_left hb y))
    exact Or.inl (hpZ.pow_dvd_of_dvd_mul_right e hb h)
  exact Or.inr (hpZ.pow_dvd_of_dvd_mul_left e ha h)

private theorem next_bounds {x : ℤ} (hx : 3 ≤ x) {r : ℕ} (hr : 1 ≤ r) :
    0 < (S ℤ ((r:ℤ)-1)).eval x ∧
    2*(S ℤ ((r:ℤ)-1)).eval x ≤ (S ℤ r).eval x ∧
    (S ℤ r).eval x ≤ x*(S ℤ ((r:ℤ)-1)).eval x := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show r ≠ 0 by omega)
  rw [Nat.cast_succ, add_sub_cancel_right, second_next]
  have hi := (second_positive x (by omega) i).1
  have ht : 0 ≤ (S ℤ ((i:ℤ)-1)).eval x ∧
      (S ℤ ((i:ℤ)-1)).eval x ≤ (S ℤ i).eval x := by
    cases i with
    | zero => norm_num
    | succ i =>
      rw [Nat.cast_succ, add_sub_cancel_right]
      exact ⟨(second_positive x (by omega) i).1.le, (second_positive x (by omega) i).2⟩
  exact ⟨hi, by nlinarith [ht.2], by linarith [ht.1]⟩

private theorem short_factors {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {e : ℕ}
    {x m : ℤ} (hx : 3 ≤ x) (hm : 0 < m) (hlarge : m < (p:ℤ)^e)
    {r : ℕ} (hr : 1 ≤ r) (he : (S ℤ ((r:ℤ)+r)).eval x = (p:ℤ)^e*m) :
    (x-2)*((p:ℤ)^e)^2 + 4 = (x+2)*m^2 := by
  let a := (S ℤ r).eval x
  let b := (S ℤ ((r:ℤ)-1)).eval x
  obtain ⟨hb,hba,_⟩ := next_bounds hx hr
  change 0 < b at hb
  change 2*b ≤ a at hba
  have hv : b^2 + a^2 - x*b*a = 1 := second_invariant x r
  have hf : (a-b)*(a+b) = (p:ℤ)^e*m := by
    rw [← he, (second_add x r r).1]
    dsimp [a,b]
    ring
  have h4 : (a-b)*((2+x)*(a-b))+(a+b)*((2-x)*(a+b)) = 4 := by
    linear_combination 4*hv
  have hd : (p:ℤ)^e ∣ a+b := by
    rcases product_split hp hp3 hf h4 with h|h
    · have h' := Int.le_of_dvd (by omega : 0 < a-b) h
      have := mul_le_mul_of_nonneg_right h' (show 0 ≤ a+b by omega)
      nlinarith
    · exact h
  obtain ⟨u,hu⟩ := hd
  have hP : (0:ℤ) < (p:ℤ)^e := by omega
  have hmu : m = (a-b)*u := by
    apply mul_left_cancel₀ hP.ne'
    rw [← hf,hu]; ring
  have hu0 : 0 < u := pos_of_mul_pos_right (by rw [← hu]; omega) hP.le
  have huo : u = 1 := by
    by_contra hn
    have := mul_le_mul_of_nonneg_left (show 2 ≤ u by omega) (by omega : 0 ≤ a-b)
    have := mul_le_mul_of_nonneg_left (show 2 ≤ u by omega) hP.le
    omega
  rw [huo,mul_one] at hu hmu
  rw [hmu, ← hu]
  linear_combination -4*hv

private theorem half_double (x : ℤ) (r : ℕ) :
    (S ℤ ((r:ℤ)+r-1)).eval x = (S ℤ ((r:ℤ)-1)).eval x * (C ℤ r).eval x := by
  rw [(second_add x r r).2, first_eq]
  have h := second_next x ((r:ℤ)-1)
  rw [sub_add_cancel, show (r:ℤ)-1-1 = r-2 by ring] at h
  linear_combination -((S ℤ ((r:ℤ)-1)).eval x)*h

private theorem pell_trace {x : ℤ} {r : ℕ} (hx : 3 ≤ x) (hr : 1 ≤ r) :
    let a := (S ℤ ((r:ℤ)-1)).eval x
    let b := (C ℤ r).eval x
    0 < a ∧ a ≤ b ∧ b ≤ x*a ∧ b^2-(x^2-4)*a^2 = 4 := by
  obtain ⟨ha,hab,hba⟩ := next_bounds hx hr
  have inv := second_invariant x r
  let a := (S ℤ ((r:ℤ)-1)).eval x
  let b := (C ℤ r).eval x
  have h4 : b^2-(x^2-4)*a^2 = 4 := by
    dsimp [a,b]
    rw [first_eq]
    linear_combination 4*inv
  have hb : x ≤ b := trace_ge hx hr
  have hab' : a ≤ b := by
    have := mul_nonneg (show 0 ≤ x^2-5 by nlinarith) (sq_nonneg a)
    nlinarith
  refine ⟨ha, hab', ?_, h4⟩
  rw [first_eq]
  linarith

private theorem force_trace {p : ℕ} (hp : p.Prime) (hp3 : 2 ≤ p) {e : ℕ}
    {x m : ℤ} (hx : 3 ≤ x) (hm : 0 < m) (hlarge : m < (p:ℤ)^e)
    {r : ℕ} (hr : 2 ≤ r) (he : (S ℤ ((r:ℤ)+r-1)).eval x = (p:ℤ)^e*m) :
    ((p:ℤ)^e ∣ (C ℤ r).eval x) →
    ∃ a z : ℤ, x ≤ a ∧ 0 < z ∧ 2*z < (p:ℤ)^e ∧ (p:ℤ)^e ∣ z^2-2 ∧
      a*(z^2-2) = (p:ℤ)^e*m ∧ (z^2-2)^2-(x^2-4)*a^2 = 4 ∧
      ∃ y : ℤ, 0 < y ∧ y^2 < x ∧ m = y*a ∧ z^2-2 = (p:ℤ)^e*y := by
  let a := (S ℤ ((r:ℤ)-1)).eval x
  let b := (C ℤ r).eval x
  have hP : (0:ℤ) < (p:ℤ)^e := by omega
  have ab : a*b = (p:ℤ)^e*m := (half_double x r).symm.trans he
  have hpell : 0 < a ∧ a ≤ b ∧ b ≤ x*a ∧ b^2-(x^2-4)*a^2 = 4 :=
    pell_trace hx (by omega : 1 ≤ r)
  obtain ⟨ha,hab,hba,h4⟩ := hpell
  have hb : 0 < b := by omega
  intro hbP
  change (p:ℤ)^e ∣ b at hbP
  obtain ⟨y,hy⟩ := hbP
  have hy0 : 0 < y := pos_of_mul_pos_right (hy ▸ hb) hP.le
  have hm' : m = y*a := by
    apply mul_left_cancel₀ hP.ne'
    rw [← ab, hy]; ring
  have hxy : y^2 < x := by
    rw [hm'] at hlarge
    apply lt_of_mul_lt_mul_right _ ha.le
    rw [hy] at hba
    linarith only [mul_lt_mul_of_pos_right hlarge hy0,hba]
  have ham : a ≤ m := Int.le_of_dvd hm ⟨_,hm'.trans (mul_comm _ _)⟩
  obtain ⟨j,hj⟩ := trace_even hp hp3 hy0 hxy hx hr (show (C ℤ r).eval x = _ from hy)
  let z := (C ℤ j).eval x
  have hv : b = z^2-2 := by
    unfold b z
    rw [hj, two_mul, Nat.cast_add, first_double]
  have hz : 0 < z := (trace_growth hx j).1
  have hza : z ≤ a := by
    have hprod : a = (S ℤ ((j:ℤ)-1)).eval x * z := by
      unfold a z
      rw [hj,two_mul,Nat.cast_add,half_double]
    have hpos := (next_bounds hx (show 1 ≤ j by omega)).1
    exact Int.le_of_dvd ha ⟨_, hprod.trans (mul_comm _ _)⟩
  rw [hv] at ab h4 hy
  have hxa : x ≤ a := (trace_ge hx (by omega : 1 ≤ j)).trans hza
  have hsmall : 2*z < (p:ℤ)^e := by
    by_cases h : y = 1
    · rw [h, mul_one] at hy
      have hxz : x ≤ z := trace_ge hx (by omega : 1 ≤ j)
      nlinarith only [hy,hxz,hx]
    · have hya := mul_le_mul_of_nonneg_right (show 2 ≤ y by omega) ha.le
      omega
  exact ⟨a,z,hxa,hz,hsmall,⟨y,hy⟩,ab,h4,y,hy0,hxy,hm',hy⟩

set_option maxHeartbeats 1500000 in
private theorem small_system {x y k l : ℤ} (hx : 3 ≤ x) (hy : 0 < y)
    (hyx : y^2 < x) (hk : 0 < k) (hl : 0 < l)
    (he : k*(x^2-4-y^4)+l = 4*y^4) (hle : l*x^2 ≤ 4*(k+y^2)) : False := by
  have hh : y^2 ≤ x^2-4-y^4 := by
    by_cases h : y = 1
    · subst y; nlinarith
    · have h2 : 2 ≤ y := by omega
      nlinarith [mul_self_le_mul_self (show 0 ≤ y^2+1 by positivity) hyx]
  have hk4 : k < 4*y^2 := by
    have := mul_le_mul_of_nonneg_left hh hk.le
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right h (sq_nonneg y)]
  have hx4 : x^2 < 20*y^2 := by nlinarith
  have hy4 : y ≤ 4 := by
    by_contra! h
    have hy5 : 5*y ≤ y^2 := by nlinarith
    nlinarith
  have hx4' : x < 5*y := by nlinarith
  clear hh hx4
  interval_cases y <;> norm_num at hyx hx4' he hle hk4 <;>
    interval_cases x <;> norm_num at he hle <;> omega

private theorem mixed_impossible {x y k P a m : ℤ} (hx : 3 ≤ x) (ha : x ≤ a)
    (hy : 0 < y) (hyx : y^2 < x) (hk : 0 < k) (hma : m = y*a)
    (he : k*P^2+4 = (k+4)*m^2) (hpell : (P*y)^2-(x^2-4)*a^2 = 4) : False := by
  let l := 4*y^4-k*(x^2-4-y^4)
  have heq : l*a^2 = 4*(k+y^2) := by
    rw [hma] at he
    unfold l
    linear_combination k*hpell - y^2*he
  have hl : 0 < l := pos_of_mul_pos_left (by rw [heq]; positivity) (sq_nonneg a)
  have hle : l*x^2 ≤ 4*(k+y^2) := by
    rw [← heq]
    exact mul_le_mul_of_nonneg_left (by nlinarith) hl.le
  exact small_system hx hy hyx hk hl (by dsimp [l]; ring) hle

-- The small-root argument adapts the following square comparison to residue 2.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/reductions/wp-uniqueness-conjecture-for-markov-numbers.R1.H3.R1.lean#L84-L118 (via LTS Wiki)
private theorem same_root {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {z w : ℤ}
    (hz : 0 < z) (hw : 0 < w) (hzp : 2*z < (p:ℤ)^e) (hwp : 2*w < (p:ℤ)^e)
    (hd : (p:ℤ)^e ∣ z^2-2) (hf : (p:ℤ)^e ∣ w^2-2) : z = w := by
  have he : e ≠ 0 := by intro h; rw [h,pow_zero] at hzp; omega
  have hdiv : (p:ℤ)^e ∣ (z-w)*(z+w) := by
    rw [show (z-w)*(z+w) = (z^2-2)-(w^2-2) by ring]
    exact dvd_sub hd hf
  have hpZ := Nat.prime_iff_prime_int.mp hp
  have hneg : ¬ (p:ℤ) ∣ z+w := by
    intro h
    by_cases h' : (p:ℤ) ∣ z-w
    · have h2 : (p:ℤ) ∣ 2*z := by
        rw [show 2*z = z-w+(z+w) by ring]; exact dvd_add h' h
      have hh := (hpZ.dvd_or_dvd h2).resolve_left (fun ht =>
        no_four hp hp3 (ht.trans (by decide : (2:ℤ) ∣ 4)))
      have ht : (p:ℤ) ∣ 2 := by
        rw [show (2:ℤ) = z*z-(z^2-2) by ring]
        exact dvd_sub (dvd_mul_of_dvd_left hh _) ((dvd_pow_self _ he).trans hd)
      exact no_four hp hp3 (ht.trans (by decide))
    · have := Int.le_of_dvd (by omega : 0 < z+w) (hpZ.pow_dvd_of_dvd_mul_left e h' hdiv)
      omega
  have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
    (hpZ.pow_dvd_of_dvd_mul_right e hneg hdiv) (by omega)
  omega

private theorem possibilities {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {e : ℕ}
    {x m : ℤ} (hx : 3 ≤ x) (hm : 0 < m) (hlarge : m < (p:ℤ)^e)
    {i : ℕ} (hi : 2 ≤ i) (he : (S ℤ i).eval x = (p:ℤ)^e*m) :
    (x-2)*((p:ℤ)^e)^2 + 4 = (x+2)*m^2 ∨
    ∃ a z : ℤ, x ≤ a ∧ 0 < z ∧ 2*z < (p:ℤ)^e ∧ (p:ℤ)^e ∣ z^2-2 ∧
      a*(z^2-2) = (p:ℤ)^e*m ∧ (z^2-2)^2-(x^2-4)*a^2 = 4 ∧
      ∃ y : ℤ, 0 < y ∧ y^2 < x ∧ m = y*a ∧ z^2-2 = (p:ℤ)^e*y := by
  by_cases h : i%2 = 0
  · left
    apply short_factors hp hp3 hx hm hlarge (by omega : 1 ≤ i/2)
    rwa [show ((i/2:ℕ):ℤ)+(i/2:ℕ) = i by omega]
  · right
    let r := (i+1)/2
    have hr : 2 ≤ r := by dsimp [r]; omega
    have he' : (S ℤ ((r:ℤ)+r-1)).eval x = (p:ℤ)^e*m := by
      rwa [show (r:ℤ)+r-1 = i by dsimp [r]; omega]
    apply force_trace hp (by omega) hx hm hlarge hr he'
    let a := (S ℤ ((r:ℤ)-1)).eval x
    let b := (C ℤ r).eval x
    have hP : (0:ℤ) < (p:ℤ)^e := by omega
    have ab : a*b = (p:ℤ)^e*m := (half_double x r).symm.trans he'
    have hpell : 0 < a ∧ a ≤ b ∧ b ≤ x*a ∧ b^2-(x^2-4)*a^2 = 4 :=
      pell_trace hx (by omega : 1 ≤ r)
    obtain ⟨ha,hab,hba,h4⟩ := hpell
    have hb : 0 < b := by omega
    have h : a*(-(x^2-4)*a)+b*b = 4 := by linear_combination h4
    rcases product_split hp hp3 ab h with hd|hd
    · have hlea := Int.le_of_dvd ha hd
      have := mul_le_mul_of_nonneg_right hlea hb.le
      exfalso
      linarith only [ab, this, mul_lt_mul_of_pos_left (show m < b by omega) hP]
    · exact hd

theorem unique_track {p : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) {e : ℕ}
    {m : ℤ} (hm : 0 < m) (hlarge : m < (p:ℤ)^e)
    {x u : ℤ} (hx : 3 ≤ x) (hu : 3 ≤ u) {i j : ℕ} (hi : 2 ≤ i) (hj : 2 ≤ j)
    (he : (S ℤ i).eval x = (p:ℤ)^e*m) (hf : (S ℤ j).eval u = (p:ℤ)^e*m) : x = u := by
  rcases possibilities hp hp3 hx hm hlarge hi he with h|⟨a,z,ha,hz,hzp,hd,hab,hpe,y,hy,hyx,hma,hzy⟩ <;>
    rcases possibilities hp hp3 hu hm hlarge hj hf with g|⟨b,w,hb,hw,hwp,hn,hbw,hpf,t,ht,htu,hmb,hwt⟩
  · apply mul_right_cancel₀ (show ((p:ℤ)^e)^2-m^2 ≠ 0 by nlinarith)
    linear_combination h-g
  · rw [hwt] at hpf
    exact (mixed_impossible hu hb ht htu (by omega : 0 < x-2) hmb (by rw [show x-2+4 = x+2 by ring]; exact h) hpf).elim
  · rw [hzy] at hpe
    exact (mixed_impossible hx ha hy hyx (by omega : 0 < u-2) hma (by rw [show u-2+4 = u+2 by ring]; exact g) hpe).elim
  · have eq := same_root hp hp3 hz hw hzp hwp hd hn
    subst w
    have hpos : 0 < z^2-2 := by rw [hzy]; positivity
    have eq' : a = b := mul_right_cancel₀ hpos.ne' (hab.trans hbw.symm)
    subst b
    have hs : x^2 = u^2 := by
      apply mul_right_cancel₀ (show a^2 ≠ 0 by exact pow_ne_zero 2 (by omega))
      linear_combination hpf-hpe
    nlinarith

open Polynomial

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/proofs/arxiv-2603.17434.R1.H1.lean#L27-L63 (via LTS Wiki)
lemma descent (k : ℤ) : ∀ y : ℕ, ∀ x : ℤ, 0 ≤ x → x < y → x ^ 2 + (y : ℤ) ^ 2 - 1 = k * x * y →
    ∃ j : ℕ, (S ℤ (j : ℤ)).eval k = y ∧ (S ℤ ((j : ℤ) - 1)).eval k = x := by
  intro y
  induction y using Nat.strong_induction_on with
  | _ y ih =>
  intro x hx hxy h
  rcases eq_or_lt_of_le hx with h0 | hpos
  · have hy2 : (y : ℤ) ^ 2 = 1 := by rw [← h0] at h; linarith
    have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
    have hy1 : (y : ℤ) = 1 := by nlinarith
    refine ⟨0, ?_, ?_⟩
    · simp [S_zero, hy1]
    · simp [S_neg_one, ← h0]
  · have hy0 : (0 : ℤ) < y := lt_trans hpos hxy
    have hyy : (y : ℤ) * (k * x - y) = x ^ 2 - 1 := by linear_combination (-1 : ℤ) * h
    have hy'0 : 0 ≤ k * x - y := by
      by_contra hneg
      push Not at hneg
      nlinarith
    have hy'x : k * x - y < x := by
      by_contra hge
      push Not at hge
      nlinarith
    have hxn : x.toNat < y := by omega
    have hxc : ((x.toNat : ℕ) : ℤ) = x := Int.toNat_of_nonneg hx
    obtain ⟨j, hj1, hj2⟩ := ih x.toNat hxn (k * x - y) hy'0 (by rw [hxc]; exact hy'x)
      (by rw [hxc]; linear_combination h)
    rw [hxc] at hj1
    refine ⟨j + 1, ?_, ?_⟩
    · push_cast
      rw [S_add_one]
      simp only [eval_sub, eval_mul, eval_X]
      rw [hj1, hj2]
      ring
    · push_cast
      rw [add_sub_cancel_right]
      exact hj1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/proofs/arxiv-2603.17434.R1.H1.lean#L66-L82 (via LTS Wiki)
lemma grow (k : ℤ) (hk : 2 ≤ k) : ∀ j : ℕ,
    1 ≤ (S ℤ ((j : ℤ) + 1)).eval k - (S ℤ (j : ℤ)).eval k ∧ k ≤ (S ℤ ((j : ℤ) + 1)).eval k := by
  intro j
  induction j with
  | zero =>
    simp only [Nat.cast_zero, zero_add, S_one, S_zero, eval_X, eval_one]
    constructor <;> linarith
  | succ j ih =>
    have h2 : (S ℤ ((j : ℤ) + 2)).eval k =
        k * (S ℤ ((j : ℤ) + 1)).eval k - (S ℤ (j : ℤ)).eval k := by
      rw [S_add_two]
      simp
    have e1 : ((j + 1 : ℕ) : ℤ) + 1 = (j : ℤ) + 2 := by push_cast; ring
    have e2 : ((j + 1 : ℕ) : ℤ) = (j : ℤ) + 1 := by push_cast; ring
    rw [e1, e2, h2]
    obtain ⟨i1, i2⟩ := ih
    constructor <;> nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/proofs/arxiv-2603.17434.R1.H1.lean#L86-L184 (via LTS Wiki)
private theorem track_bound :
    ∀ n : ℕ, 1 < n → (OMA.S_arxiv_2603_17434.setA n).card ≤
    Set.ncard {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ, (S ℤ j).eval (k : ℤ) = (n : ℤ)} := by
  intro n hn
  set T : Set ℕ := {k : ℕ | 2 ≤ k ∧ ∃ j : ℕ,
      (Polynomial.Chebyshev.S ℤ (j : ℤ)).eval (k : ℤ) = (n : ℤ)} with hT
  have hTfin : T.Finite := by
    refine (Set.finite_Iic n).subset fun k hk => ?_
    obtain ⟨hk2, j, hj⟩ := hk
    show k ≤ n
    cases j with
    | zero =>
      simp only [Nat.cast_zero, S_zero, eval_one] at hj
      omega
    | succ j =>
      have := (grow (k : ℤ) (by exact_mod_cast hk2) j).2
      push_cast at hj
      rw [hj] at this
      exact_mod_cast this
  let f : ℕ → ℕ := fun a => (a ^ 2 + n ^ 2 - 1) / (a * n)
  have key : ∀ a ∈ OMA.S_arxiv_2603_17434.setA n,
      ((f a : ℕ) : ℤ) * a * n = (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 ∧ 1 ≤ a ∧ a < n := by
    intro a ha
    simp only [OMA.S_arxiv_2603_17434.setA, Finset.mem_filter, Finset.mem_Ico] at ha
    obtain ⟨⟨h1, h2⟩, hd1, hd2⟩ := ha
    have ha2 : 1 ≤ a ^ 2 := Nat.one_le_pow _ _ h1
    have hn2 : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hd1' : (n : ℤ) ∣ (a : ℤ) ^ 2 - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd1
      push_cast [Nat.cast_sub ha2] at this
      exact this
    have hd2' : (a : ℤ) ∣ (n : ℤ) ^ 2 - 1 := by
      have := Int.natCast_dvd_natCast.mpr hd2
      push_cast [Nat.cast_sub hn2] at this
      exact this
    have hcop : IsCoprime (a : ℤ) (n : ℤ) := by
      obtain ⟨t, ht⟩ := hd1'
      exact ⟨a, -t, by linear_combination ht⟩
    have hdvdZ : (a : ℤ) * n ∣ (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 := by
      apply hcop.mul_dvd
      · have : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 = a * a + ((n : ℤ) ^ 2 - 1) := by ring
        rw [this]
        exact dvd_add (dvd_mul_right _ _) hd2'
      · have : (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 = ((a : ℤ) ^ 2 - 1) + n * n := by ring
        rw [this]
        exact dvd_add hd1' (dvd_mul_right _ _)
    have hcast : ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) = (a : ℤ) ^ 2 + (n : ℤ) ^ 2 - 1 := by
      push_cast [Nat.cast_sub (show 1 ≤ a ^ 2 + n ^ 2 by omega)]
      ring
    have hdvdN : a * n ∣ a ^ 2 + n ^ 2 - 1 := by
      have : ((a * n : ℕ) : ℤ) ∣ ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) := by
        rw [hcast]; push_cast; exact hdvdZ
      exact Int.natCast_dvd_natCast.mp this
    refine ⟨?_, h1, h2⟩
    have hm : f a * (a * n) = a ^ 2 + n ^ 2 - 1 := Nat.div_mul_cancel hdvdN
    have hmZ : ((f a * (a * n) : ℕ) : ℤ) = ((a ^ 2 + n ^ 2 - 1 : ℕ) : ℤ) := by rw [hm]
    rw [hcast] at hmZ
    push_cast at hmZ
    linear_combination hmZ
  have hk2 : ∀ a ∈ OMA.S_arxiv_2603_17434.setA n, (2 : ℤ) ≤ (f a : ℤ) := by
    intro a ha
    obtain ⟨hk, h1, h2⟩ := key a ha
    have ha0 : (0 : ℤ) < a := by exact_mod_cast h1
    have hlt : (a : ℤ) + 1 ≤ n := by exact_mod_cast h2
    have hpos : (0 : ℤ) < (a : ℤ) * n := by positivity
    have : (2 : ℤ) * ((a : ℤ) * n) ≤ (f a : ℤ) * ((a : ℤ) * n) := by nlinarith
    exact le_of_mul_le_mul_right this hpos
  have hmaps : ∀ a ∈ OMA.S_arxiv_2603_17434.setA n, f a ∈ T := by
    intro a ha
    obtain ⟨hk, h1, h2⟩ := key a ha
    refine ⟨by exact_mod_cast hk2 a ha, ?_⟩
    obtain ⟨j, hj, -⟩ := descent (f a : ℤ) n (a : ℤ) (by positivity) (by exact_mod_cast h2)
      (by linear_combination (-1 : ℤ) * hk)
    exact ⟨j, hj⟩
  have hinj : Set.InjOn f (OMA.S_arxiv_2603_17434.setA n : Set ℕ) := by
    intro a ha b hb hf
    obtain ⟨hk, h1, h2⟩ := key a ha
    obtain ⟨hk', h1', h2'⟩ := key b hb
    have k2 := hk2 a ha
    rw [← hf] at hk'
    have hprod : ((a : ℤ) - b) * (a + b - (f a : ℤ) * n) = 0 := by
      linear_combination hk' - hk
    rcases mul_eq_zero.1 hprod with h | h
    · exact_mod_cast (by linarith : (a : ℤ) = b)
    · exfalso
      have ha3 : (a : ℤ) < n := by exact_mod_cast h2
      have hb3 : (b : ℤ) < n := by exact_mod_cast h2'
      have hn0 : (0 : ℤ) ≤ n := Nat.cast_nonneg n
      nlinarith
  calc (OMA.S_arxiv_2603_17434.setA n).card
      = ((OMA.S_arxiv_2603_17434.setA n).image f).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ = (((OMA.S_arxiv_2603_17434.setA n).image f : Finset ℕ) : Set ℕ).ncard :=
        (Set.ncard_coe_finset _).symm
    _ ≤ T.ncard := by
        apply Set.ncard_le_ncard _ hTfin
        intro k hk
        simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at hk
        obtain ⟨a, ha, rfl⟩ := hk
        exact hmaps a ha

private theorem suffices_unique (n : ℕ) (hn : 1 < n)
    (hu : ∀ x y : ℕ, 3 ≤ x → 3 ≤ y → ∀ i j : ℕ, 2 ≤ i → 2 ≤ j →
      (S ℤ i).eval (x:ℤ) = (n:ℤ) → (S ℤ j).eval (y:ℤ) = (n:ℤ) → x = y) :
    (OMA.S_arxiv_2603_17434.setA n).card ≤ 3 := by
  let T : Set ℕ := {x | 3 ≤ x ∧ ∃ i : ℕ, 2 ≤ i ∧ (S ℤ i).eval (x:ℤ) = (n:ℤ)}
  have sub : T.Subsingleton := by
    rintro x ⟨hx,i,hi,he⟩ y ⟨hy,j,hj,hf⟩
    exact hu x y hx hy i j hi hj he hf
  have ht := sub.finite
  have hc : T.ncard ≤ 1 := (Set.ncard_le_one ht).mpr (fun _ hx _ hy => sub hx hy)
  refine (track_bound n hn).trans ((Set.ncard_le_ncard (t := insert 2 (insert n T))
    ?_ ((ht.insert n).insert 2)).trans ?_)
  · rintro x ⟨hx,i,hi⟩
    by_cases h : x = 2
    · exact Or.inl h
    right
    by_cases h2 : 2 ≤ i
    · exact Or.inr ⟨by omega, i, h2, hi⟩
    left
    interval_cases i <;> norm_num at hi <;> omega
  · have := Set.ncard_insert_le 2 (insert n T)
    have := Set.ncard_insert_le n T
    omega

/-- An odd prime power larger than the complementary factor suffices,
    with no restriction on the factorization of that complement. -/
theorem large_odd_power (n : ℕ) (hn : 1 < n) (p e m : ℕ)
    (hp : p.Prime) (hp3 : 3 ≤ p) (h : n = p^e*m) (hl : m < p^e) :
    (OMA.S_arxiv_2603_17434.setA n).card ≤ 3 := by
  apply suffices_unique n hn
  intro x y hx hy i j hi hj he hf
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
  rw [h, Nat.cast_mul, Nat.cast_pow] at he hf
  exact_mod_cast unique_track hp hp3 (show (0:ℤ) < m by omega)
    (by exact_mod_cast hl : (m:ℤ) < (p:ℤ)^e) (by omega : (3:ℤ) ≤ x)
    (by omega : (3:ℤ) ≤ y) hi hj he hf

private theorem two_Z : Prime (2:ℤ) := by exact_mod_cast Nat.prime_iff_prime_int.mp Nat.prime_two

private theorem peel_two {a b m : ℤ} {e : ℕ}
    (h : a*b = 2^(e+1)*m) (ha : ¬ (4:ℤ) ∣ a) : (2:ℤ)^e ∣ b := by
  by_cases hd : (2:ℤ) ∣ a
  · obtain ⟨u,hu⟩ := hd
    have hn : ¬ (2:ℤ) ∣ u := by
      rintro ⟨z,hz⟩
      exact ha ⟨z,by rw [hu,hz]; ring⟩
    rw [hu, pow_succ] at h
    exact two_Z.pow_dvd_of_dvd_mul_left e hn ⟨m, by linarith⟩
  · exact (pow_dvd_pow _ (Nat.le_succ e)).trans
      (two_Z.pow_dvd_of_dvd_mul_left (e+1) hd ⟨m,h⟩)

private theorem extract_two {a b m : ℤ} {e : ℕ}
    (h : a*b = 2^(e+1)*m) (ha : 0 < a) (hb : 0 < b)
    (hmb : m < 2^(e+1)) (hodd : ¬ (2:ℤ) ∣ m) (heven : (2:ℤ) ∣ b)
    (hd : (2:ℤ)^e ∣ a) (hnear : 4*a ≤ 9*b) : a = 2^e ∧ b = 2*m := by
  obtain ⟨t,ht⟩ := hd
  have hp : (0:ℤ) < 2^e := by positivity
  have ht0 : 0 < t := pos_of_mul_pos_right (ht ▸ ha) hp.le
  rw [pow_succ] at h hmb
  have htm : t*b = 2*m := by
    apply mul_left_cancel₀ hp.ne'
    rw [← mul_assoc, ← ht, h, mul_assoc]
  have hnt : ¬ (2:ℤ) ∣ t := by
    rintro ⟨u,hu⟩
    obtain ⟨v,hv⟩ := heven
    apply hodd
    rw [hu,hv] at htm
    exact ⟨u*v, by linarith⟩
  have ho : t = 1 := by
    by_contra hn
    have ht3 : 3 ≤ t := by omega
    have := mul_le_mul_of_nonneg_left ht3 hp.le
    have := mul_le_mul_of_nonneg_right ht3 hb.le
    omega
  rw [ho,mul_one] at ht
  rw [ho,one_mul] at htm
  exact ⟨ht,htm⟩

private theorem square_mod_four (a : ℤ) : 4 ∣ a^2 ∨ 4 ∣ a^2-1 := by
  rcases Int.even_or_odd a with ⟨k,hk⟩|⟨k,hk⟩
  · exact Or.inl ⟨k^2,by rw [hk]; ring⟩
  · exact Or.inr ⟨k^2+k,by rw [hk]; ring⟩

private theorem short_size {a b x : ℤ} (ha : 0 < a) (hab : a < b) (hx : 3 ≤ x)
    (he : (x-2)*b^2+4 = (x+2)*a^2) : 4*b ≤ 9*a := by
  have ht := mul_nonneg (show 0 ≤ x-3 by omega) (show 0 ≤ b^2-a^2 by nlinarith)
  have hh : b^2 ≤ 5*a^2 := by linarith
  by_contra! h
  nlinarith [mul_self_lt_mul_self (by omega : 0 ≤ 9*a) h]

private theorem factor_pair {x : ℤ} (hx : 3 ≤ x) {i : ℕ} (hi : 2 ≤ i) :
    ∃ a b : ℤ, 0 < a ∧ a < b ∧ a*b = (S ℤ i).eval x ∧
      (((x-2)*b^2+4 = (x+2)*a^2 ∧ 2 ∣ b-a) ∨
       (b^2-(x^2-4)*a^2 = 4 ∧
        x ≤ a ∧ ∃ r : ℕ, 2 ≤ r ∧ (i:ℤ) = r+(r:ℤ)-1 ∧ b = (C ℤ r).eval x)) := by
  by_cases h : i%2 = 0
  · let r := i/2
    have hr : 1 ≤ r := by dsimp [r]; omega
    let u := (S ℤ r).eval x
    let v := (S ℤ ((r:ℤ)-1)).eval x
    have hu : 0 < v ∧ 2*v ≤ u := ⟨(next_bounds hx hr).1,(next_bounds hx hr).2.1⟩
    refine ⟨u-v,u+v,by omega,by omega,?_,Or.inl ⟨?_,⟨v,by ring⟩⟩⟩
    · rw [show (i:ℤ) = (r:ℤ)+r by dsimp [r]; omega, (second_add x r r).1]
      dsimp [u,v]; ring
    · have hq : v^2+u^2-x*v*u = 1 := second_invariant x r
      linear_combination -4*hq
  · let r := (i+1)/2
    have hr : 2 ≤ r := by dsimp [r]; omega
    have hi' : (i:ℤ) = (r:ℤ)+r-1 := by dsimp [r]; omega
    let a := (S ℤ ((r:ℤ)-1)).eval x
    let b := (C ℤ r).eval x
    have hpell : 0 < a ∧ a ≤ b ∧ b ≤ x*a ∧ b^2-(x^2-4)*a^2 = 4 :=
      pell_trace hx (by omega : 1 ≤ r)
    obtain ⟨ha,hab,_,h4⟩ := hpell
    refine ⟨a,b,ha,?_,?_,Or.inr ⟨h4,?_,r,hr,hi',rfl⟩⟩
    · nlinarith [mul_nonneg (show 0 ≤ x^2-5 by nlinarith) (sq_nonneg a)]
    · rw [hi']; exact (half_double x r).symm
    · obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le hr
      unfold a
      rw [show (r:ℤ)-1 = k+1 by omega]
      exact (grow x (by omega) k).2

private theorem fixed_two {e : ℕ} {m x : ℤ} (hx : 3 ≤ x)
    (hm : 0 < m) (hodd : ¬ (2:ℤ) ∣ m) (hl : m < 2^(e+1))
    {i : ℕ} (hi : 2 ≤ i) (he : (S ℤ i).eval x = 2^(e+1)*m) :
    ∃ a b : ℤ, 0 < a ∧ a < b ∧ ((a = 2^e ∧ b = 2*m) ∨ (b = 2^e ∧ a = 2*m)) ∧
      ((x-2)*b^2+4 = (x+2)*a^2 ∨ b^2-(x^2-4)*a^2 = 4) := by
  obtain ⟨a,b,ha,hab,hab',hs⟩ := factor_pair hx hi
  rw [he] at hab'
  have hb : 0 < b := by omega
  have hba := (mul_comm b a).trans hab'
  have h2 : (2:ℤ) ∣ a*b := hab'.symm ▸ (dvd_mul_of_dvd_left
    (dvd_pow_self 2 (Nat.succ_ne_zero e)) m)
  refine ⟨a,b,ha,hab,?_,hs.imp And.left And.left⟩
  rcases hs with ⟨h,hpar⟩|⟨h,_,r,hr,hr',hbr⟩
  · have hh := two_Z.dvd_or_dvd h2
    have hna : ¬ (4:ℤ) ∣ a ∨ ¬ (4:ℤ) ∣ b := by
      by_contra! hboth
      obtain ⟨⟨c,hc⟩,⟨d,hd⟩⟩ := hboth
      rw [hc,hd] at h
      have hh : (4:ℤ) ∣ 1 := ⟨(x+2)*c^2-(x-2)*d^2,by linarith⟩
      omega
    rcases hna with hna|hnb
    · exact Or.inr (extract_two hba hb ha hl hodd (by omega)
        (peel_two hab' hna) (short_size ha hab hx h))
    · exact Or.inl (extract_two hab' ha hb hl hodd (by omega)
        (peel_two hba hnb) (by omega))
  · have ha2 : (2:ℤ) ∣ a := by
      by_contra hn
      have hbP := two_Z.pow_dvd_of_dvd_mul_left (e+1) hn (show (2:ℤ)^(e+1) ∣ a*b from ⟨m,hab'⟩)
      rw [hr'] at he
      rw [hbr] at hbP
      obtain ⟨_,z,_,hz,hzp,hd,_⟩ := force_trace Nat.prime_two (by decide)
        hx hm (by norm_num; exact hl : m < ((2:ℕ):ℤ)^(e+1)) hr he hbP
      norm_num only [Nat.cast_ofNat] at hzp hd
      have he1 : 2 ≤ e+1 := by
        by_contra! he1
        rw [show e = 0 by omega] at hzp
        norm_num at hzp
        omega
      have h4 : (4:ℤ) ∣ z^2-2 :=
        (show (4:ℤ) ∣ 2^(e+1) by exact pow_dvd_pow (2:ℤ) he1).trans hd
      rcases square_mod_four z with h|h <;> omega
    have hb4 : ¬ (4:ℤ) ∣ b := by
      obtain ⟨c,hc⟩ := ha2
      rintro ⟨d,hd⟩
      rw [hc,hd] at h
      have hh : (4:ℤ) ∣ (x*c)^2+1 := ⟨d^2+c^2, by linarith⟩
      rcases square_mod_four (x*c) with h|h <;> omega
    have hb2 : (2:ℤ) ∣ b := by
      by_contra hn
      have := Int.le_of_dvd ha (two_Z.pow_dvd_of_dvd_mul_right (e+1) hn
        (show (2:ℤ)^(e+1) ∣ a*b from ⟨m,hab'⟩))
      nlinarith
    exact Or.inl (extract_two hab' ha hb hl hodd hb2 (peel_two hba hb4) (by omega))

private theorem same_factors {x u a b : ℤ} (hx : 3 ≤ x) (hu : 3 ≤ u)
    (ha : 0 < a) (hab : a < b)
    (h : (x-2)*b^2+4 = (x+2)*a^2 ∨ b^2-(x^2-4)*a^2 = 4)
    (g : (u-2)*b^2+4 = (u+2)*a^2 ∨ b^2-(u^2-4)*a^2 = 4) : x = u := by
  have hs : ∀ t : ℤ, 3 ≤ t → (t-2)*b^2+4 = (t+2)*a^2 → b^2 < 5*a^2 := by
    intro t ht he
    linarith [mul_nonneg (show 0 ≤ t-3 by omega) (show 0 ≤ b^2-a^2 by nlinarith)]
  have hl : ∀ t : ℤ, 3 ≤ t → b^2-(t^2-4)*a^2 = 4 → 5*a^2 < b^2 := by
    intro t ht he
    linarith [mul_nonneg (show 0 ≤ t^2-9 by nlinarith) (sq_nonneg a)]
  rcases h with h|h <;> rcases g with g|g
  · apply mul_right_cancel₀ (show b^2-a^2 ≠ 0 by nlinarith)
    linear_combination h-g
  · exact (lt_asymm (hs _ hx h) (hl _ hu g)).elim
  · exact (lt_asymm (hs _ hu g) (hl _ hx h)).elim
  · have eq : x^2 = u^2 := by
      apply mul_right_cancel₀ (show a^2 ≠ 0 from pow_ne_zero 2 ha.ne')
      linear_combination g-h
    nlinarith

theorem large_two_power (n : ℕ) (hn : 1 < n) (m e : ℕ)
    (h : n = 2^e*m) (hl : m < 2^e) : (OMA.S_arxiv_2603_17434.setA n).card ≤ 3 := by
  induction m using Nat.strong_induction_on generalizing e with
  | _ m ih =>
  have hm : 0 < m := Nat.pos_of_ne_zero (by intro h0; rw [h0,mul_zero] at h; omega)
  by_cases hd : 2 ∣ m
  · obtain ⟨k,hk⟩ := hd
    apply ih k (by omega) (e+1)
    · rw [h,hk,pow_succ]; ring
    · rw [pow_succ]; omega
  cases e with
  | zero => norm_num at hl; omega
  | succ e =>
    have hlZ : (m:ℤ) < 2^(e+1) := by exact_mod_cast hl
    have hmZ : ¬ (2:ℤ) ∣ (m:ℤ) := by exact_mod_cast hd
    apply suffices_unique n hn
    intro x u hx hu i j hi hj he hf
    rw [h,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat] at he hf
    obtain ⟨a,b,ha,hab,hf₁,h₁⟩ := fixed_two (by omega : (3:ℤ) ≤ x)
      (by omega) hmZ hlZ hi he
    obtain ⟨c,d,hc,hcd,hf₂,h₂⟩ := fixed_two (by omega : (3:ℤ) ≤ u)
      (by omega) hmZ hlZ hj hf
    have eq : a = c ∧ b = d := by omega
    rw [← eq.1, ← eq.2] at h₂
    exact_mod_cast same_factors (by omega) (by omega) ha hab h₁ h₂

/-- All prime powers larger than the cofactor. -/
theorem large_power {n : ℕ} (hn : 1 < n) {p e m : ℕ} (hp : p.Prime)
    (h : n = p^e*m) (hl : m < p^e) : (OMA.S_arxiv_2603_17434.setA n).card ≤ 3 := by
  rcases hp.eq_two_or_odd with h2|ho
  · subst p
    exact large_two_power n hn m e h hl
  exact large_odd_power n hn p e m hp (by have := hp.two_le; omega) h hl

/-- Two distinct smaller factors in a collision cannot divide one another. -/
private theorem not_nested {x u a b c d : ℤ} (hx : 3 ≤ x) (hu : 3 ≤ u)
    (ha : 0 < a) (hab : a < b) (hcd : c < d) (hac : a < c)
    (hprod : a*b = c*d)
    (h : (x-2)*b^2+4 = (x+2)*a^2 ∨ b^2-(x^2-4)*a^2 = 4 ∧ x ≤ a)
    (g : (u-2)*d^2+4 = (u+2)*c^2 ∨ d^2-(u^2-4)*c^2 = 4 ∧ u ≤ c) :
    ¬ a ∣ c := by
  rintro ⟨y,hy⟩
  have hy2 : 2 ≤ y := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show y ≤ 1 by omega) ha.le
    nlinarith
  have hby : b = d*y := by
    apply mul_left_cancel₀ ha.ne'
    rw [hprod,hy]; ring
  have hca : 2*a ≤ c := by nlinarith
  have hbd : 2*d ≤ b := by nlinarith
  rcases h with h|⟨h,hxa⟩
  · have := short_size ha hab hx h
    omega
  have hbx : b ≤ x*a := by
    by_contra! hh
    have hh' := mul_self_lt_mul_self (show 0 ≤ x*a by positivity) hh
    nlinarith
  have hyx : y^2 < x := by
    apply lt_of_mul_lt_mul_right _ ha.le
    linarith only [mul_lt_mul_of_pos_right hcd (show 0 < y by omega),hbx,hby,
      congrArg (· * y) hy]
  rcases g with g|⟨g,_⟩
  · rw [hby] at h
    exact mixed_impossible hx hxa (by omega) hyx (by omega : 0 < u-2)
      (by rw [mul_comm]; exact hy : c = y*a) (by rw [show u-2+4 = u+2 by ring]; exact g) h
  · have hdiv : a^2 ∣ 4*(y^2-1) := by
      refine ⟨x^2-4-y^4*(u^2-4), ?_⟩
      rw [hby] at h
      rw [hy] at g
      linear_combination h - y^2*g
    have := Int.le_of_dvd (show 0 < 4*(y^2-1) by nlinarith) hdiv
    nlinarith [sq_nonneg (y^2-2),mul_self_lt_mul_self (sq_nonneg y) (show y^2 < a by omega)]

/-- Two pairs with both ratios below √5. -/
def H1 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p e m : ℕ, p.Prime → n = p^e*m → p^e ≤ m) →
    ∀ a b c d x u : ℤ, 0 < a → a < b → 0 < c → c < d →
      a*b = (n:ℤ) → c*d = (n:ℤ) → ¬ a ∣ c → ¬ c ∣ a → 3 ≤ x → 3 ≤ u →
      ((x-2)*b^2+4 = (x+2)*a^2 ∧ 2 ∣ b-a) →
      ((u-2)*d^2+4 = (u+2)*c^2 ∧ 2 ∣ d-c) → False

/-- Two pairs with both ratios above √5. -/
def H2 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p e m : ℕ, p.Prime → n = p^e*m → p^e ≤ m) →
    ∀ a b c d x u : ℤ, 0 < a → a < b → 0 < c → c < d →
      a*b = (n:ℤ) → c*d = (n:ℤ) → ¬ a ∣ c → ¬ c ∣ a → 3 ≤ x → 3 ≤ u →
      (b^2-(x^2-4)*a^2 = 4 ∧ x ≤ a) →
      (d^2-(u^2-4)*c^2 = 4 ∧ u ≤ c) → False

/-- One pair on each side of √5. -/
def H3 : Prop :=
  ∀ n : ℕ, 1 < n → (∀ p e m : ℕ, p.Prime → n = p^e*m → p^e ≤ m) →
    ∀ a b c d x u : ℤ, 0 < a → a < b → 0 < c → c < d →
      a*b = (n:ℤ) → c*d = (n:ℤ) → ¬ a ∣ c → ¬ c ∣ a → 3 ≤ x → 3 ≤ u →
      ((x-2)*b^2+4 = (x+2)*a^2 ∧ 2 ∣ b-a) →
      (d^2-(u^2-4)*c^2 = 4 ∧ u ≤ c) → False

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2603_17434_R3_H2_R1.H2 := by
  intro h₁ h₂ h₃ n hn _
  by_cases hs : ∀ p e m : ℕ, p.Prime → n = p^e*m → p^e ≤ m
  swap
  · push Not at hs
    obtain ⟨p,e,m,hp,he,hl⟩ := hs
    exact large_power hn hp he hl
  apply suffices_unique n hn
  intro x u hx hu i j hi hj he hf
  have hx' : (3:ℤ) ≤ x := by omega
  have hu' : (3:ℤ) ≤ u := by omega
  obtain ⟨a,b,ha,hab,hf₁,h⟩ := factor_pair hx' hi
  obtain ⟨c,d,hc,hcd,hf₂,g⟩ := factor_pair hu' hj
  rw [he] at hf₁
  rw [hf] at hf₂
  have eq := hf₁.trans hf₂.symm
  have h' := h.imp And.left (fun h => And.intro h.1 h.2.1)
  have g' := g.imp And.left (fun g => And.intro g.1 g.2.1)
  by_cases heq : a = c
  · subst c
    have ebd := mul_left_cancel₀ ha.ne' eq
    subst d
    exact_mod_cast same_factors hx' hu' ha hab (h'.imp_right And.left) (g'.imp_right And.left)
  have hnc : ¬ a ∣ c := by
    intro hd
    have hlt := lt_of_le_of_ne (Int.le_of_dvd hc hd) heq
    exact not_nested hx' hu' ha hab hcd hlt eq h' g' hd
  have hna : ¬ c ∣ a := by
    intro hd
    have hlt := lt_of_le_of_ne (Int.le_of_dvd ha hd) (Ne.symm heq)
    exact not_nested hu' hx' hc hcd hab hlt eq.symm g' h' hd
  exfalso
  rcases h with h|⟨h,hxa,_⟩ <;> rcases g with g|⟨g,guc,_⟩
  · exact h₁ n hn hs a b c d x u ha hab hc hcd hf₁ hf₂ hnc hna hx' hu' h g
  · exact h₃ n hn hs a b c d x u ha hab hc hcd hf₁ hf₂ hnc hna hx' hu' h ⟨g,guc⟩
  · exact h₃ n hn hs c d a b u x hc hcd ha hab hf₂ hf₁ hna hnc hu' hx' g ⟨h,hxa⟩
  · exact h₂ n hn hs a b c d x u ha hab hc hcd hf₁ hf₂ hnc hna hx' hu' ⟨h,hxa⟩ ⟨g,guc⟩

end OMA.R_arxiv_2603_17434_R3_H2_R1_H2_R2
