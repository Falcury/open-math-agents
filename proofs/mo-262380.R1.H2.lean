import OMAReductions.R_mo_262380_R1

-- Step mo-262380.R1.H2: hypothesis H2 of reduction mo-262380.R1
-- Credit: @Falcury

/-!
# Odd-order roots of unity and mock-theta truncations

For odd m, no positive truncation through m is divisible by Φₘ.
For arbitrary positive truncations, Φₘ² never divides. This gives
the odd-order step of https://mathoverflow.net/questions/262380.
Noncyclotomic repeated factors are a separate question.

* The small orders use explicit finite-field certificates.
* For m ≥ 512 take q = exp(2πi/m). A two-parameter telescoping
  identity converts the complete block to a weighted quadratic sum.
  Fourier expansion and the direction of the coefficients give
  3 < ‖S q m‖ ≤ 3m/2. Frequencies divisible by three need special
  treatment when three divides m.
* Reflecting rows around the midpoint bounds the omitted tail by 3
  for every truncation from the midpoint on. A two-sided summation
  by parts estimate handles shorter prefixes, adapting the even-order
  argument from https://github.com/lefttosolve2/open-math-agents/pull/307146.
* For later complete periods use @IbnouT's characteristic-two endpoint
  theorem. The parent evaluation and divisibility lemmas are due to
  @masmt555. The polynomial map lemma is from @wesleyfei1.
-/

-- Characteristic-two endpoint proof by @IbnouT, reused unchanged.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6208c08ab4d0ee3d7164588d75f0f020c719a728/proofs/mo-262380.R1.H1.R1.H2.lean#L15-L1002 (via LTS Wiki)
namespace MockThetaEndpoint
open Finset

variable {R : Type*} [CommRing R]

/-- Products in an individual row. -/
def poch (q a : R) : ℕ → R
  | 0 => 1
  | n+1 => poch q a n * (1 - a * q^(n+1))

def gen (N : ℕ) (q a y : R) : R :=
  ∑ n ∈ range N, poch q a n * y^n

private theorem poch_first (q a : R) (n : ℕ) :
    poch q a (n+1) = (1-a*q)*poch q (a*q) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    change poch q a (n+1) * (1-a*q^(n+1+1)) =
      (1-a*q)*(poch q (a*q) n * (1-a*q*q^(n+1)))
    rw [ih, pow_succ q (n+1)]
    ring

private theorem remove_first (q a y : R) (N : ℕ) :
    ∑ n ∈ range N, poch q a (n+1)*y^(n+1) = y*(1-a*q)*gen N q (a*q) y := by
  unfold gen
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [poch_first, pow_succ]
  ring

private theorem shift_sum (f : ℕ → R) (N : ℕ) :
    (∑ n ∈ range N, f (n+1)) + f 0 = (∑ n ∈ range N, f n) + f N := by
  induction N with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, Finset.sum_range_succ f]; linear_combination ih

theorem gen_first {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
    gen N q a y = 1+y*(1-a*q)*gen N q (a*q) y := by
  have h := shift_sum (fun n => poch q a n*y^n) N
  rw [remove_first, hz] at h
  simpa [gen, poch, add_comm] using h.symm

theorem gen_difference {N : ℕ} {q a y : R} (hz : poch q a N = 0) :
    (1-y)*gen N q a y = 1-a*q*y*gen N q a (q*y) := by
  have h := shift_sum (fun n => poch q a n*y^n) N
  have hsum : (∑ n ∈ range N, poch q a (n+1)*y^(n+1)) =
      y*gen N q a y - a*q*y*gen N q a (q*y) := by
    simp only [gen, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro n _
    simp only [poch, pow_succ, mul_pow]
    ring
  rw [hsum, hz] at h
  simp only [poch, pow_zero, one_mul, zero_mul, add_zero] at h
  change (1-y)*(∑ n ∈ range N, poch q a n*y^n) = _
  unfold gen at h ⊢
  linear_combination -h

def theta (N : ℕ) (q x : R) := (1-x)*gen N q x x

theorem theta_step {N : ℕ} {q x : R} (hz : poch q x N = 0) :
    theta N q x = 1-q*x^2-q^2*x^3*theta N q (q*x) := by
  rw [theta, gen_difference hz, gen_first (y := q*x) hz]
  unfold theta
  rw [mul_comm x q]
  ring


/-- The polynomial basis used by the finite root-of-unity duality. -/
def basis (z y : R) : ℕ → R
  | 0 => 1
  | n+1 => basis z y n * (y-z^(n+1))

def dual (N : ℕ) (z y : R) := ∑ n ∈ range N, basis z y n

private theorem basis_shift (z y : R) (n : ℕ) :
    basis z (z*y) (n+1) = (y-1) * z^(n+1) * basis z y n := by
  induction n with
  | zero => simp [basis]; ring
  | succ n ih =>
    change basis z (z*y) (n+1) * (z*y-z^(n+1+1)) =
      (y-1)*z^(n+1+1)*(basis z y n*(y-z^(n+1)))
    rw [ih, pow_succ z (n+1)]
    ring

theorem dual_difference (z y : R) (n : ℕ) :
    dual (n+1) z (z*y) = (y-1)^2*dual (n+1) z y + y-y*(y-1)*basis z y n := by
  have h : (∑ j ∈ range n, basis z (z*y) (j+1)) =
      (y-1)*(y * dual n z y - (∑ j ∈ range n, basis z y (j+1))) := by
    simp only [dual, mul_sum, ← sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    rw [basis_shift, basis]
    ring
  have htel := shift_sum (basis z y) n
  rw [show basis z y 0 = 1 from rfl] at htel
  unfold dual at h ⊢
  rw [Finset.sum_range_succ' (basis z (z*y)), h, Finset.sum_range_succ]
  change _ + 1 = _
  linear_combination (1-y)*htel

private theorem basis_eq_zero_at {n j : ℕ} (z : R) (hj : 0 < j) (hjn : j ≤ n) :
    basis z (z^j) n = 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases Nat.eq_or_lt_of_le hjn with h | h
    · simp [h, basis]
    · simp [basis, ih (by omega)]

theorem dual_at_power {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1)
    (hqz : z*q=1) (i : ℕ) (hi : i < u) :
    dual u z (q^i) = q^(i+1) + (1-q^(i+1))^2 * dual u z (q^(i+1)) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  have hzq : z*q^(i+1)=q^i := by rw [pow_succ']; calc
    z*(q*q^i) = (z*q)*q^i := by ring
    _ = _ := by rw [hqz, one_mul]
  have hv : q^(i+1)=z^(n-i) := by
    calc
      q^(i+1) = (z*q)^(n-i)*q^(i+1) := by simp [hqz]
      _ = z^(n-i)*q^(n-i+(i+1)) := by rw [mul_pow,pow_add]; ring
      _ = _ := by rw [show n-i+(i+1)=n+1 by omega,hq,mul_one]
  have h := dual_difference z (q^(i+1)) n
  rw [hzq] at h
  by_cases he : n = i
  · subst i; simpa [hq] using h
  · have hzero : basis z (q^(i+1)) n = 0 := by
      rw [hv]; exact basis_eq_zero_at z (by omega) (by omega)
    rw [hzero] at h
    linear_combination h

private theorem iterated_dual (q : R) (f : ℕ → R) (k : ℕ)
    (hf : ∀ j < k, f j = q^(j+1)+(1-q^(j+1))^2*f (j+1)) :
    f 0 = (∑ j ∈ range k, q^(j+1)*(poch q 1 j)^2) + (poch q 1 k)^2 * f k := by
  induction k with
  | zero => simp [poch]
  | succ k ih =>
    have h := ih (fun j hj => hf j (by omega))
    rw [hf k (by omega)] at h
    rw [Finset.sum_range_succ, poch, one_mul]
    linear_combination h

theorem duality {q z : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) (hqz : z*q=1) :
    dual u z 1 = ∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2 := by
  have h := iterated_dual q (fun i => dual u z (q^i)) u (dual_at_power hu hq hqz)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hu.ne'
  simpa [poch, hq] using h

/-- The triangular exponent in the finite pentagonal expansion. -/
def pent (a : ℕ) := a*(3*a+1)/2

private theorem pent_add (a : ℕ) : pent (a+1) = pent a + 3*a+2 := by
  unfold pent
  have h : (a+1)*(3*(a+1)+1) = a*(3*a+1) + 2*(3*a+2) := by ring
  rw [h]
  omega

/-- Finite iteration before specializing the root or the coefficient ring. -/
theorem theta_iterate (q x : R) (N k : ℕ)
    (hz : ∀ j < k, poch q (q^j*x) N = 0) :
    theta N q x =
      (∑ a ∈ range k, (-1:R)^a*x^(3*a)*q^(pent a)*(1-q^(2*a+1)*x^2))
      + (-1:R)^k*x^(3*k)*q^(pent k)*theta N q (q^k*x) := by
  induction k with
  | zero => simp [pent]
  | succ k ih =>
    have h := ih (fun j hj => hz j (by omega))
    have eqn := theta_step (hz k (by omega))
    rw [eqn] at h
    rw [Finset.sum_range_succ, pent_add]
    rw [show 3*(k+1) = 3*k+3 by omega, pow_add x,
      show pent k + 3*k + 2 = pent k + (3*k+2) by omega, pow_add q]
    rw [pow_succ (-1:R), pow_succ q k]
    have hq : q * (q^k*x) = (q^k*q)*x := by ring
    rw [hq] at h
    rw [h]
    simp only [mul_pow, ← pow_mul]
    rw [show k*2=2*k by omega,show k*3=3*k by omega]
    simp only [pow_add]
    ring

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset
variable {R : Type*} [CommRing R]

theorem poch_blocks (q a : R) (n m : ℕ) :
    poch q a (n+m) = poch q a n * poch q (a*q^n) m := by
  induction m with
  | zero => simp [poch]
  | succ m ih =>
    change poch q a (n+m) * (1-a*q^(n+m+1)) =
      poch q a n * (poch q (a*q^n) m * (1-(a*q^n)*q^(m+1)))
    rw [ih,show n+m+1=n+(m+1) by omega, pow_add]
    ring

theorem poch_factor {l n : ℕ} (hl : 0 < l) (hn : l ≤ n) (q a : R) :
    1-a*q^l ∣ poch q a n := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [poch]
    rcases Nat.eq_or_lt_of_le hn with h | h
    · rw [h]; exact dvd_mul_left _ _
    · exact dvd_mul_of_dvd_left (ih (by omega)) _

theorem poch_zero_three_blocks {u : ℕ} (q e : R) (hq : q^u=1) (he : e^3=0)
    (j : ℕ) (hj : j < u) : poch q (q^j*(1+e)) (3*u) = 0 := by
  have hd := poch_factor (l := u-j) (n := u) (by omega) (by omega) q (q^j*(1+e))
  have hz : 1-(q^j*(1+e))*q^(u-j) = -e := by
    have hh : q^j * q^(u-j) = 1 := by rw [← pow_add,show j+(u-j)=u by omega,hq]
    calc
      _ = 1-(q^j*q^(u-j))*(1+e) := by ring
      _ = -e := by rw [hh]; ring
  rw [hz] at hd
  obtain ⟨b,hb⟩ := hd
  rw [show 3*u=u+(u+u) by omega, poch_blocks, hq, mul_one,
    poch_blocks q _ u u, hq, mul_one, hb]
  linear_combination -b^3*he

theorem power_two_terms (e : R) (he : e^3=0) (n : ℕ) :
    (1+e)^n = 1+(n:R)*e+(n.choose 2:R)*e^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,ih]
    simp only [Nat.choose_succ_succ,Nat.choose_one_right,Nat.cast_add,Nat.cast_succ]
    linear_combination (n.choose 2:R)*he

private theorem vanish_gen_tail {q : R} {u n : ℕ} (hu : 0 < u) (hq : q^u=1)
    (hn : u ≤ n) : poch q 1 n = 0 := by
  have h := poch_factor (l := u) (n := n) hu hn q 1
  simpa [hq] using h

theorem stable_gen {q : R} {u : ℕ} (hu : 0 < u) (hq : q^u=1) :
    gen (3*u) q 1 1 = gen u q 1 1 := by
  simp only [gen,one_pow,mul_one]
  rw [show 3*u = u + (2*u) by omega, sum_range_add]
  have h : (∑ j ∈ range (2*u), poch q 1 (u+j))=0 :=
    sum_eq_zero (fun j _ => vanish_gen_tail hu hq (by omega))
  rw [h,add_zero]

private theorem sq_poch (q e : R) (he : e^3=0) (n : ℕ) :
    e^2 * poch q (1+e) n = e^2 * poch q 1 n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [poch, one_mul]
    linear_combination (1-q^(n+1))*ih - (poch q (1+e) n * q^(n+1))*he

private theorem sq_power (e : R) (he : e^3=0) (n : ℕ) :
    e^2*(1+e)^n = e^2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ]
    linear_combination (1+e)*ih + he

theorem sq_gen (q e : R) (he : e^3=0) (n : ℕ) :
    e^2 * gen n q (1+e) (1+e) = e^2 * gen n q 1 1 := by
  simp only [gen,mul_sum,one_pow,mul_one]
  apply sum_congr rfl
  intro j _
  calc
    _ = (e^2*(1+e)^j)*poch q (1+e) j := by ring
    _ = _ := by rw [sq_power e he, sq_poch q e he]

theorem odd_left {u : ℕ} {q e : R} (hu : Odd u) (hq : q^u=1) (he : e^3=0) [CharP R 2] :
    (1+(1+e)^(3*u))*theta (3*u) q (1+e) = e^2 * gen u q 1 1 := by
  obtain ⟨v,rfl⟩ := hu
  have hone : (↑(3*(2*v+1)):R)=1 := by
    push_cast
    have h2 := CharP.cast_eq_zero R 2
    norm_num at h2 ⊢
    rw [h2]
    ring_nf
    linear_combination h2
  rw [theta,power_two_terms e he,hone]
  have h := CharP.cast_eq_zero R 2
  have hneg : (-1:R)=1 := by linear_combination -h
  have h' : (1+(1+(1:R)*e+(↑((3*(2*v+1)).choose 2):R)*e^2))*(1-(1+e)) = e^2 := by
    linear_combination -(↑((3*(2*v+1)).choose 2):R)*he - (e+e^2)*h
  rw [← mul_assoc,h',sq_gen q e he,stable_gen (by omega) hq]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset
variable {R : Type*} [CommRing R]

theorem pent_double (a : ℕ) : 2 * pent a = a*(3*a+1) := by
  induction a with
  | zero => rfl
  | succ a ih =>
    have h : pent (a+1) = pent a+3*a+2 := by
      unfold pent
      rw [show (a+1)*(3*(a+1)+1)=a*(3*a+1)+2*(3*a+2) by ring]
      omega
    rw [h]
    nlinarith only [ih]

private theorem power_mod {q : R} {u : ℕ} (hq : q^u=1) (n : ℕ) :
    q^(n%u) = q^n := by
  conv_rhs => rw [← Nat.mod_add_div n u, pow_add, pow_mul, hq, one_pow, mul_one]

private theorem reflected_power {u a : ℕ} {q : R} (hu : Odd u) (hq : q^u=1)
    (ha : a<u) : q^(pent (u-1-a)+2*(u-1-a)+1) = q^(pent a) := by
  obtain ⟨m,rfl⟩ := hu
  let b := 2*m+1-1-a
  have H : a+b=2*m := by dsimp [b]; omega
  have E : pent b+2*b+1+(2*m+1)*(3*a) = pent a+(2*m+1)*(3*m+1) := by
    have h₁ := pent_double a
    have h₂ := pent_double b
    zify at H h₁ h₂ ⊢
    apply (mul_right_inj' (by decide : (2:ℤ) ≠ 0)).mp
    linear_combination h₂-h₁+(3*(b:ℤ)-3*(a:ℤ)+6*(m:ℤ)+5)*H
  have Z := congrArg (fun n : ℕ => q^n) E
  simpa only [pow_add q (pent b+2*b+1),pow_add q (pent a),pow_mul q (2*m+1),
    hq,one_pow,mul_one] using Z

private theorem paired_power {u a : ℕ} {e : R} [CharP R 2] (hu : Odd u)
    (he : e^3=0) (ha : a<u) :
    (1+e)^(3*a)+(1+e)^(3*(u-1-a)+2) =
      if a%2=(u-1)/2%2 then e^2 else 0 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  have h4 : (1+e)^4=1 := by
    linear_combination (e+4)*he + (2*e+3*e^2)*h2
  have hl := power_mod h4 (3*a)
  have hr := power_mod h4 (3*(u-1-a)+2)
  rw [←hl,←hr]
  obtain ⟨m,rfl⟩ := hu
  have ham : a ≤ 2*m := by omega
  have H : ((3*(2*m+1-1-a)+2)%4 + (3*a)%4)%4 = (6*(m%2)+2)%4 := by
    rw [← Nat.add_mod, show 3*(2*m+1-1-a)+2+3*a=6*m+2 by omega]
    have hh := Nat.mod_add_div m 2
    omega
  have par : (3*a)%4%2=a%2 := by
    rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4),Nat.mul_mod]
    simp
  by_cases A : a%2=m%2
  · rw [if_pos (by omega)]
    have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
    interval_cases h : (3*a)%4 <;>
      first
      | rw [show (3*(2*m+1-1-a)+2)%4=2 by omega]; linear_combination h2*(1+e)
      | rw [show (3*(2*m+1-1-a)+2)%4=3 by omega]; linear_combination he+h2*(1+2*e+e^2)
      | rw [show (3*(2*m+1-1-a)+2)%4=0 by omega]; linear_combination h2*(1+e)
      | rw [show (3*(2*m+1-1-a)+2)%4=1 by omega]; linear_combination he+h2*(1+2*e+e^2)
  · have hx : (3*a)%4<4 := Nat.mod_lt _ (by decide)
    have hh : (3*(2*m+1-1-a)+2)%4=(3*a)%4 := by
      interval_cases h : (3*a)%4 <;> omega
    rw [if_neg (by omega),hh]
    linear_combination (1+e)^((3*a)%4)*h2

/-- In a ring with a cube-zero element, the recurrence detects a pentagonal sum. -/
theorem weighted_pentagonal {u : ℕ} {q e : R} [CharP R 2]
    (hu : Odd u) (hq : q^u=1) (he : e^3=0) :
    e^2 * gen u q 1 1 =
      e^2 * ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
  let x := 1+e
  let T := theta (3*u) q x
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  have hm : (-1:R)=1 := by linear_combination -h2
  have hsub (c d : R) : c-d=c+d := by linear_combination -d*h2
  have hp : q^(pent u)=1 := by
    obtain ⟨m,rfl⟩ := hu
    have hp₁ := pent_double (2*m+1)
    have hp₂ : pent (2*m+1)=(2*m+1)*(3*m+2) := by nlinarith only [hp₁]
    rw [hp₂,pow_mul,hq,one_pow]
  have h := theta_iterate q x (3*u) u (poch_zero_three_blocks q e hq he)
  simp only [hm,one_pow,one_mul,hp,mul_one,hq,hsub] at h
  change T = _ + x^(3*u)*T at h
  let f := fun a : ℕ => q^(pent a)*x^(3*a)
  let g := fun a : ℕ => q^(pent a+2*a+1)*x^(3*a+2)
  have splitTerm (a : ℕ) :
      x^(3*a)*q^(pent a)*(1+q^(2*a+1)*x^2) = f a+g a := by
    simp only [f,g,pow_add]; ring
  simp_rw [splitTerm] at h
  rw [sum_add_distrib,←sum_range_reflect g u,←sum_add_distrib] at h
  have hsum : (1+x^(3*u))*T = ∑ a ∈ range u, (f a+g (u-1-a)) := by
    linear_combination h + (x^(3*u)*T)*h2
  calc
    _ = (1+x^(3*u))*T := (odd_left hu hq he).symm
    _ = _ := hsum
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro a ha
      have ha' := mem_range.mp ha
      simp only [f,g,reflected_power hu hq ha',←mul_add]
      rw [show x^(3*a)+x^(3*(u-1-a)+2) = _ from paired_power hu he ha']
      split_ifs <;> ring

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

private theorem map_poch {K A : Type*} [CommRing K] [CommRing A] (i : K →+* A)
    (q y : K) (n : ℕ) : i (poch q y n) = poch (i q) (i y) n := by
  induction n with
  | zero => simp [poch]
  | succ n ih => simp [poch,ih]

private theorem map_gen {K A : Type*} [CommRing K] [CommRing A] (i : K →+* A)
    (q : K) (n : ℕ) : i (gen n q 1 1) = gen n (i q) 1 1 := by
  simp [gen,map_poch]

/-- The product sum at any odd-order root in a characteristic-two commutative ring. -/
theorem pentagonal_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q : K}
    (hu : Odd u) (hq : q^u=1) :
    gen u q 1 1 = ∑ a ∈ range u, if a%2=(u-1)/2%2 then q^(pent a) else 0 := by
  classical
  let f : K[X] := X^3
  let i := AdjoinRoot.of f
  let e := AdjoinRoot.root f
  have cancel (v w : K) (H : e^2*i v=e^2*i w) : v=w := by
    have Z : AdjoinRoot.mk f (X^2*C v) = AdjoinRoot.mk f (X^2*C w) := by
      simpa only [map_mul,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] using H
    have hcoeff := (Polynomial.X_pow_dvd_iff.mp (AdjoinRoot.mk_eq_mk.mp Z)) 2 (by decide)
    apply sub_eq_zero.mp
    simpa [coeff_mul_C,coeff_X_pow] using hcoeff
  have hinj : Function.Injective i := fun v w h => cancel v w (congrArg (e^2 * ·) h)
  let : CharP (AdjoinRoot f) 2 := charP_of_injective_ringHom hinj 2
  have he : e^3=0 := by
    calc
      _ = AdjoinRoot.mk f f := by simp [f,e,map_pow]
      _ = 0 := AdjoinRoot.mk_self
  have hiq : (i q)^u=1 := by rw [←map_pow,hq,map_one]
  have h := weighted_pentagonal hu hiq he
  apply cancel
  rw [map_gen,map_sum]
  simpa only [apply_ite,map_zero,map_pow] using h

private theorem basis_one {K : Type*} [CommRing K] (z : K) (n : ℕ) :
    basis z 1 n = poch z 1 n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [basis,poch,ih]

/-- The original squared product sum at a root, expressed at its inverse. -/
theorem endpoint_identity {K : Type*} [CommRing K] [CharP K 2] {u : ℕ} {q z : K}
    (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) :
    (∑ j ∈ range u, q^(j+1)*(poch q 1 j)^2) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0 := by
  have hu' : 0<u := by obtain ⟨m,rfl⟩ := hu; omega
  have hz : z^u=1 := by
    have h := congrArg (fun x : K => x^u) hzq
    simpa only [mul_pow,hq,mul_one,one_pow] using h
  rw [←duality hu' hq hzq,←pentagonal_identity hu hz]
  simp [dual,gen,basis_one]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

/-- This is the literal product-sum in the registered binary endpoint. -/
noncomputable def sitePoly (u : ℕ) : (ZMod 2)[X] :=
  ∑ n ∈ range u, ∏ j ∈ Icc 1 n, (X : (ZMod 2)[X])*(1+X^j)^2

private theorem site_row {R : Type*} [CommRing R] [CharP R 2] (q : R) (n : ℕ) :
    ∏ j ∈ Icc 1 n, q*(1+q^j)^2 = q^n*(poch q 1 n)^2 := by
  induction n with
  | zero => simp [poch]
  | succ n ih =>
    have step : Icc 1 (n+1) = insert (n+1) (Icc 1 n) :=
      (insert_Icc_right_eq_Icc_succ (a := 1) (b := n) (by simp)).symm
    rw [step,
      prod_insert (by simp),ih,pow_succ,poch,one_mul,CharTwo.sub_eq_add]
    ring

theorem site_eval {R : Type*} [CommRing R] [CharP R 2] (i : ZMod 2 →+* R)
    {u : ℕ} {q z : R} (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) :
    q * eval₂RingHom i q (sitePoly u) =
      ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0 := by
  rw [←endpoint_identity hu hq hzq]
  simp only [sitePoly,map_sum,map_prod,map_mul,map_pow,map_add,map_one,
    coe_eval₂RingHom,eval₂_X,mul_sum]
  simp_rw [site_row]
  apply sum_congr rfl
  intro n _
  rw [pow_succ]
  ring

private theorem proper_cofactor {u d : ℕ} (hu : 0<u) (hd : d ∈ u.divisors.erase u) :
    ∃ p ∈ u.primeFactors, d ∣ u/p := by
  obtain ⟨hneq,hm⟩ := mem_erase.mp hd
  obtain ⟨k,hk⟩ := (Nat.mem_divisors.mp hm).1
  have hk1 : k≠1 := by rintro rfl; simp_all
  obtain ⟨p,hp,c,hc⟩ := Nat.exists_prime_and_dvd hk1
  have hz : u = p*(d*c) := by rw [hk,hc]; ring
  exact ⟨p, Nat.mem_primeFactors.mpr ⟨hp,⟨_,hz⟩,hu.ne'⟩,
    Nat.dvd_div_of_mul_dvd ⟨c,by rw [hz]; ring⟩⟩

private theorem prod_dvd_all {M : Type*} [CommMonoid M] {s : Finset ℕ} {f g : ℕ → M}
    (h : ∀ p ∈ s, f p ∣ g p) : (∏ p ∈ s, f p) ∣ ∏ p ∈ s, g p := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert p s hp ih =>
    simp only [prod_insert hp]
    exact mul_dvd_mul (h p (mem_insert_self _ _)) (ih fun j hj => h j (mem_insert_of_mem hj))

/-- Shifts by multiples of u/p annihilate every proper cyclotomic component. -/
theorem cyclotomic_filter {A : Type*} [CommRing A] {u : ℕ} (hu : 0<u)
    (c : ℕ → ℕ) {Q : A[X]} (H : cyclotomic u A ∣ Q) :
    (X^u-1 : A[X]) ∣ Q * ∏ p ∈ u.primeFactors, (X^((u/p)*c p)-1) := by
  classical
  let s := u.divisors.erase u
  let g (d : ℕ) := if h : d ∈ s then (proper_cofactor hu h).choose else 1
  have hg {d : ℕ} (hd : d ∈ s) : g d ∈ u.primeFactors ∧ d ∣ u / g d := by
    simpa only [g,dif_pos hd] using (proper_cofactor hu hd).choose_spec
  have hx := mul_prod_erase u.divisors (fun j => cyclotomic j A)
    (Nat.mem_divisors.mpr ⟨dvd_rfl,hu.ne'⟩ : u ∈ u.divisors)
  rw [←prod_cyclotomic_eq_X_pow_sub_one hu A,←hx]
  apply mul_dvd_mul H
  change (∏ d ∈ s, cyclotomic d A) ∣ _
  rw [←prod_fiberwise_of_maps_to (g := g) (fun d hd => (hg hd).1) (fun d => cyclotomic d A)]
  apply prod_dvd_all
  intro p hp
  have hh := Nat.mem_primeFactors.mp hp
  have hu' : 0<u/p := Nat.div_pos (Nat.le_of_dvd hu hh.2.1) hh.1.pos
  have hsub : {d ∈ s | g d = p} ⊆ (u/p).divisors := by
    intro d hd
    obtain ⟨hd,he⟩ := mem_filter.mp hd
    exact Nat.mem_divisors.mpr ⟨he ▸ (hg hd).2,hu'.ne'⟩
  have hv := prod_dvd_prod_of_subset _ _ (fun d => cyclotomic d A) hsub
  rw [prod_cyclotomic_eq_X_pow_sub_one hu' A] at hv
  exact hv.trans (by simpa only [pow_mul] using sub_one_dvd_pow_sub_one ((X : A[X])^(u/p)) (c p))

/-- A nonzero filtered pentagonal sum excludes even a single cyclotomic factor. -/
theorem endpoint_of_certificate {A : Type*} [CommRing A] [CharP A 2] (i : ZMod 2 →+* A)
    {u : ℕ} {q z : A} (hu : Odd u) (hq : q^u=1) (hzq : z*q=1) (c : ℕ → ℕ)
    (cert : (∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0) *
      ∏ p ∈ u.primeFactors, (q^((u/p)*c p)-1) ≠ 0) :
    ¬cyclotomic u (ZMod 2) ∣ sitePoly u := by
  intro H
  have hu' : 0<u := by obtain ⟨m,rfl⟩ := hu; omega
  obtain ⟨k,hk⟩ := cyclotomic_filter hu' c H
  let f := eval₂RingHom i q
  have hX : f X = q := eval₂_X i q
  have ev := congrArg f hk
  simp only [map_mul,map_prod,map_sub,map_pow,map_one,hX,hq,sub_self,zero_mul] at ev
  apply cert
  rw [←site_eval i hu hq hzq, mul_assoc]
  change q*(f (sitePoly u)*_) = 0
  rw [ev,mul_zero]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

/-- The binary coefficient of the parity-restricted pentagonal sum in residue h. -/
def hits (u : ℕ) (h : ZMod u) : ZMod 2 :=
  ∑ a ∈ range u, if a%2=(u-1)/2%2 ∧ (pent a : ZMod u)=h then 1 else 0

/-- The exact registered divisor is excluded by the following arithmetic certificate. -/
theorem endpoint_of_hits {u : ℕ} (hu : Odd u) (c : ℕ → ℕ) (h : ZMod u)
    (hh : hits u h=1)
    (hz : ∀ t ⊆ u.primeFactors, t.Nonempty →
      hits u (h + ∑ p ∈ t, (((u/p)*c p : ℕ) : ZMod u))=0) :
    ¬(cyclotomic u (ZMod 2))^2 ∣ sitePoly u := by
  classical
  let i : ZMod 2 →+* (AddMonoidAlgebra (ZMod 2) (ZMod u)) := AddMonoidAlgebra.singleZeroRingHom
  let : CharP (AddMonoidAlgebra (ZMod 2) (ZMod u)) 2 := charP_of_injective_ringHom i.injective 2
  let q : (AddMonoidAlgebra (ZMod 2) (ZMod u)) := AddMonoidAlgebra.single (-1) 1
  let z : (AddMonoidAlgebra (ZMod 2) (ZMod u)) := AddMonoidAlgebra.single 1 1
  have qpow (n : ℕ) : q^n=AddMonoidAlgebra.single (-(n : ZMod u)) 1 := by
    simp [q,AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  have zpow (n : ℕ) : z^n=AddMonoidAlgebra.single (n : ZMod u) 1 := by
    simp [z,AddMonoidAlgebra.single_pow,nsmul_eq_mul]
  have hq : q^u=1 := by rw [qpow,ZMod.natCast_self,neg_zero,←AddMonoidAlgebra.one_def]
  have hzq : z*q=1 := by simp [z,q,AddMonoidAlgebra.single_mul_single,AddMonoidAlgebra.one_def]
  let B : (AddMonoidAlgebra (ZMod 2) (ZMod u)) := ∑ a ∈ range u, if a%2=(u-1)/2%2 then z^(pent a) else 0
  have bh (r : ZMod u) : B.coeff r = hits u r := by
    rw [show B = _ from rfl,AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply]
    unfold hits
    apply sum_congr rfl
    intro a _
    rw [zpow]
    by_cases ha : a%2=(u-1)/2%2 <;> simp [ha,AddMonoidAlgebra.coeff_single,Finsupp.single_apply]
  have nofac := endpoint_of_certificate i hu hq hzq c
  apply mt (dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)))
  apply nofac
  change B * _ ≠ 0
  intro H
  simp_rw [CharTwo.sub_eq_add] at H
  rw [prod_add_one,mul_sum] at H
  have hc := congrArg (fun y : (AddMonoidAlgebra (ZMod 2) (ZMod u)) => y.coeff h) H
  rw [AddMonoidAlgebra.coeff_sum,Finsupp.finsetSum_apply] at hc
  let delta (p : ℕ) : ZMod u := ((u/p)*c p : ℕ)
  have value (t : Finset ℕ) :
      (B * ∏ p ∈ t, q^((u/p)*c p)).coeff h = hits u (h+∑ p ∈ t, delta p) := by
    simp only [qpow,AddMonoidAlgebra.prod_single,prod_const_one,sum_neg_distrib,
      AddMonoidAlgebra.coeff_mul_single_apply,neg_neg,mul_one,bh,delta]
  simp_rw [value] at hc
  rw [sum_eq_single ∅ (fun t ht hn => hz t (mem_powerset.mp ht) (nonempty_iff_ne_empty.mpr hn))
    (by simp),sum_empty,add_zero,hh] at hc
  exact one_ne_zero hc

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset

private theorem consecutive_pairs (b L h n : ℕ) (hL : Odd L) :
    (∑ j ∈ range (2*n), if (b+j*L)%2=h%2 then (1:ZMod 2) else 0) = n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 2*(n+1)=2*n+1+1 by omega,sum_range_succ,sum_range_succ,ih]
    have step : (b+(2*n+1)*L)%2=((b+(2*n)*L)%2+1)%2 := by
      obtain ⟨l,rfl⟩ := hL
      rw [show b+(2*n+1)*(2*l+1)=b+2*n*(2*l+1)+2*l+1 by ring]
      omega
    rw [step,Nat.cast_succ]
    split_ifs <;> first | omega | ring

/-- In the singular residue classes of the pentagonal sum, parity of the count
is determined by the central representative of an odd arithmetic progression. -/
theorem singular_parity (b L M : ℕ) (hL : Odd L) (hM : Odd M) :
    (∑ j ∈ range M, if (b+j*L)%2=(M*L-1)/2%2 then (1:ZMod 2) else 0) =
      if b%2=(L-1)/2%2 then 1 else 0 := by
  obtain ⟨n,rfl⟩ := hM
  rw [sum_range_succ,consecutive_pairs _ _ _ _ hL]
  obtain ⟨l,rfl⟩ := hL
  have mid : ((2*n+1)*(2*l+1)-1)/2 = 2*(n*l)+n+l := by
    rw [show (2*n+1)*(2*l+1)=2*(2*(n*l)+n+l)+1 by ring]
    omega
  rw [mid,show b+2*n*(2*l+1)=b+2*(n*(2*l+1)) by ring,
    show (2*l+1-1)/2=l by omega,←ZMod.natCast_mod n 2]
  rw [show (b+2*(n*(2*l+1)))%2=b%2 by omega,
    show (2*(n*l)+n+l)%2=(n+l)%2 by omega,Nat.add_mod n l]
  have hb : b%2=0 ∨ b%2=1 := by omega
  have hn : n%2=0 ∨ n%2=1 := by omega
  have hl : l%2=0 ∨ l%2=1 := by omega
  rcases hb with hb|hb <;> rcases hn with hn|hn <;> rcases hl with hl|hl <;>
    rw [hb,hn,hl] <;> decide

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset

/-- The least positive integer whose square is divisible by v generates all
the integers with that property. -/
theorem square_divisor_kernel (v : ℕ) (hv : 0<v) :
    ∃ w, 0<w ∧ w ∣ v ∧ ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x := by
  classical
  have ex : ∃ x : ℕ, 0<x ∧ v ∣ x^2 := ⟨v,hv,dvd_pow_self _ (by decide)⟩
  let w := Nat.find ex
  have hw : 0<w ∧ v ∣ w^2 := Nat.find_spec ex
  have charac (x : ℕ) : v ∣ x^2 ↔ w ∣ x := by
    refine ⟨fun h => ?_,fun hx => hw.2.trans (pow_dvd_pow_of_dvd hx 2)⟩
    by_cases hx : x=0
    · simp [hx]
    have hg := Nat.gcd_pos_of_pos_left x hw.1
    have hd : v ∣ (w.gcd x)^2 := by
      apply (Nat.factorization_le_iff_dvd hv.ne' (pow_ne_zero _ hg.ne')).mp
      intro p
      have hw' := (Nat.factorization_le_iff_dvd hv.ne' (pow_ne_zero 2 hw.1.ne')).mpr hw.2 p
      have hx' := (Nat.factorization_le_iff_dvd hv.ne' (pow_ne_zero 2 hx)).mpr h p
      simp only [Nat.factorization_pow,Finsupp.smul_apply,smul_eq_mul,
        Nat.factorization_gcd hw.1.ne' hx,Finsupp.inf_apply] at hw' hx' ⊢
      omega
    have hmin : w ≤ w.gcd x := Nat.find_min' ex ⟨hg,hd⟩
    have eq := le_antisymm (Nat.gcd_le_left x hw.1) hmin
    exact eq ▸ Nat.gcd_dvd_right w x
  exact ⟨w,hw.1,(charac v).mp (dvd_pow_self _ (by decide)),charac⟩

private theorem sum_one_residue (M L b : ℕ) (hb : b<L) (f : ℕ → ZMod 2) :
    (∑ a ∈ range (M*L), if a%L=b then f a else 0) = ∑ j ∈ range M, f (b+j*L) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [Nat.succ_mul,sum_range_add,ih,sum_range_succ]
    congr 1
    rw [sum_eq_single b]
    · simp [Nat.mod_eq_of_lt hb,add_comm]
    · intro a ha hab
      rw [if_neg]
      simpa [Nat.mul_add_mod,Nat.mod_eq_of_lt (mem_range.mp ha)] using hab
    · simp [hb]

/-- The residue condition needed for the coefficient count can be supplied
independently of the parity computation. -/
theorem hits_fibre {u M L b : ℕ} (hu : u=M*L) (hL : Odd L) (hM : Odd M)
    (hb : b<L) (h : ZMod u)
    (hf : ∀ a : ℕ, (pent a : ZMod u)=h ↔ a%L=b) :
    hits u h = if b%2=(L-1)/2%2 then 1 else 0 := by
  subst u
  rw [←singular_parity b L M hL hM,←sum_one_residue M L b hb (fun a => if a%2=(M*L-1)/2%2 then 1 else 0)]
  unfold hits
  apply sum_congr rfl
  intro a _
  simp only [hf a]
  split_ifs <;> simp_all

end MockThetaEndpoint

namespace MockThetaEndpoint

theorem pent_discriminant (a : ℕ) : 24*pent a+1=(6*a+1)^2 := by
  nlinarith only [pent_double a]

theorem pent_respects {n a b : ℕ} (hn : Odd n) (h : a ≡ b [MOD n]) :
    pent a ≡ pent b [MOD n] := by
  apply Nat.ModEq.cancel_left_of_coprime (Nat.coprime_two_right.mpr hn)
  rw [pent_double,pent_double]
  exact h.mul ((h.mul_left 3).add_right 1)

theorem pent_three_iff {k a b : ℕ} :
    pent a ≡ pent b [MOD 3^k] ↔ a ≡ b [MOD 3^k] := by
  refine ⟨fun H => ?_,pent_respects ((by decide : Odd 3).pow)⟩
  let u := 3^k
  have cast (j : ℕ) : (2:ZMod u)*(pent j)=j*(3*j+1) := by
    exact_mod_cast congrArg (fun x : ℕ => (x : ZMod u)) (pent_double j)
  have cop : Nat.Coprime (3*a+3*b+1) (3^k) := by
    apply Nat.Coprime.pow_right
    exact (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)).symm
  have unit : IsUnit ((3:ZMod u)*a+3*b+1) := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      (ZMod.isUnit_iff_coprime _ _).mpr cop
  have eqn := (ZMod.natCast_eq_natCast_iff _ _ u).mpr H
  apply (ZMod.natCast_eq_natCast_iff _ _ u).mp
  apply sub_eq_zero.mp
  apply unit.mul_left_eq_zero.mp
  linear_combination cast b - cast a + 2*eqn

/-- Over the part prime to six, the central square fibre is one congruence class. -/
theorem singular_v {v w a b : ℕ} (hv2 : v.Coprime 2) (hv3 : v.Coprime 3)
    (hw : w ∣ v) (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x) (hb : w ∣ 6*b+1) :
    pent a ≡ pent b [MOD v] ↔ a ≡ b [MOD w] := by
  have c6 : v.Coprime 6 := hv2.mul_right hv3
  have c24 : v.Coprime 24 := (hv2.pow_right 2).mul_right c6
  have Hb := Nat.modEq_zero_iff_dvd.mpr ((kernel _).mpr hb)
  have zb := Nat.modEq_zero_iff_dvd.mpr hb
  constructor
  · intro H
    have D := (H.mul_left 24).add_right 1
    rw [pent_discriminant,pent_discriminant] at D
    have za := Nat.modEq_zero_iff_dvd.mpr ((kernel _).mp (Nat.modEq_zero_iff_dvd.mp (D.trans Hb)))
    exact Nat.ModEq.cancel_left_of_coprime (Nat.Coprime.coprime_dvd_left hw c6)
      (Nat.ModEq.add_right_cancel' 1 (za.trans zb.symm))
  · intro H
    have ha := Nat.modEq_zero_iff_dvd.mp (((H.mul_left 6).add_right 1).trans zb)
    have D := (Nat.modEq_zero_iff_dvd.mpr ((kernel _).mpr ha)).trans Hb.symm
    rw [←pent_discriminant,←pent_discriminant] at D
    exact Nat.ModEq.cancel_left_of_coprime c24 (Nat.ModEq.add_right_cancel' 1 D)

/-- The complete singular fibre, including the three-primary part. -/
theorem singular_class {u s v w a b : ℕ} (hu : u=3^s*v) (hv2 : v.Coprime 2)
    (hv3 : v.Coprime 3) (hw : w ∣ v) (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x)
    (hb : w ∣ 6*b+1) :
    pent a ≡ pent b [MOD u] ↔ a ≡ b [MOD 3^s*w] := by
  have hcv : (3^s).Coprime v := hv3.symm.pow_left s
  rw [hu,←Nat.modEq_and_modEq_iff_modEq_mul hcv,
    ←Nat.modEq_and_modEq_iff_modEq_mul (Nat.Coprime.coprime_dvd_right hw hcv),
    pent_three_iff,singular_v hv2 hv3 hw kernel hb]

theorem central_hits {u s v w b : ℕ} (hu : u=3^s*v) (huodd : Odd u)
    (hv2 : v.Coprime 2) (hv3 : v.Coprime 3) (hw : w ∣ v)
    (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x) (hb : w ∣ 6*b+1) (hbl : b<3^s*w) :
    hits u (pent b) = if b%2=(3^s*w-1)/2%2 then 1 else 0 := by
  obtain ⟨M,hm⟩ := hw
  have hUL : u=M*(3^s*w) := by rw [hu,hm]; ring
  apply hits_fibre hUL (huodd.of_dvd_nat (hUL ▸ dvd_mul_left _ _))
    (huodd.of_dvd_nat (hUL ▸ dvd_mul_right _ _)) hbl
  intro a
  rw [ZMod.natCast_eq_natCast_iff,singular_class hu hv2 hv3 ⟨_,hm⟩ kernel hb]
  simp only [Nat.ModEq,Nat.mod_eq_of_lt hbl]

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset

private theorem bad_digit {p : ℕ} (hp : p.Prime) (hodd : 2<p) (k : ℕ) :
    ∃ d : ℕ, ∀ x : ℕ, ¬ x^2 ≡ p^k*d [MOD p^(k+1)] := by
  let : Fact p.Prime := ⟨hp⟩
  induction k using Nat.twoStepInduction with
  | zero =>
    have ns : ∃ b : ZMod p, ∀ x : ZMod p, x^2≠b := by
      by_contra! H
      have hinj := (Finite.injective_iff_surjective (f := fun x : ZMod p => x^2)).mpr H
      have he := hinj (show (-1:ZMod p)^2=1^2 by ring)
      have hz : ((2:ℕ):ZMod p)=0 := by linear_combination -he
      exact (by omega : ¬p≤2) (Nat.le_of_dvd (by decide) ((ZMod.natCast_eq_zero_iff 2 p).mp hz))
    obtain ⟨b,hb⟩ := ns
    refine ⟨b.val,fun x hx => hb x ?_⟩
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr (by simpa using hx : x^2 ≡ b.val [MOD p])
  | one =>
    refine ⟨1,fun x hx => ?_⟩
    have H : x^2 ≡ p [MOD p^2] := by simpa using hx
    have hp2 : p ∣ p^2 := dvd_pow_self _ (by decide)
    have hpx := hp.dvd_of_dvd_pow ((H.dvd_iff hp2).mpr dvd_rfl)
    have wrong := (H.dvd_iff dvd_rfl).mp (pow_dvd_pow_of_dvd hpx 2)
    have hle := Nat.le_of_dvd hp.pos wrong
    nlinarith
  | more k ih _ =>
    obtain ⟨d,hd⟩ := ih
    refine ⟨d,fun x hx => ?_⟩
    have hpx := hp.dvd_of_dvd_pow ((hx.dvd_iff (dvd_pow_self _ (by omega))).mpr
      (dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _))
    obtain ⟨y,rfl⟩ := hpx
    have H : p^2*y^2 ≡ p^2*(p^k*d) [MOD p^2*p^(k+1)] := by
      convert! hx using 1 <;> ring
    exact hd y (Nat.ModEq.mul_left_cancel' (pow_ne_zero _ hp.ne_zero) H)

/-- At the highest p-adic digit, some shift by u/p is incompatible with every square. -/
theorem local_shift {u p : ℕ} (hu : u≠0) (hp : p.Prime) (large : 3<p) (hpu : p ∣ u) :
    ∃ c : ℕ, ∀ x : ℕ, ¬x^2 ≡ 24*((u/p)*c) [MOD p^(u.factorization p)] := by
  let : Fact p.Prime := ⟨hp⟩
  have ep := hp.factorization_pos_of_dvd hu hpu
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero ep.ne'
  change u.factorization p=k+1 at hk
  let v := u / p^u.factorization p
  have fact : p^(k+1)*v=u := by rw [←hk]; exact Nat.ordProj_mul_ordCompl_eq_self u p
  have hdiv : u/p=p^k*v := by
    apply Nat.div_eq_of_eq_mul_left hp.pos
    rw [←fact,pow_succ]; ring
  have cpn := Nat.not_dvd_ordCompl hp hu
  have nzv : (v : ZMod p) ≠ 0 := fun h => cpn ((ZMod.natCast_eq_zero_iff _ _).mp h)
  have small (n : ℕ) (hn : 0<n) (hlt : n<p) : (n : ZMod p)≠0 :=
    fun h => hlt.not_ge (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n p).mp h))
  have nz24 : (24 : ZMod p)≠0 := by
    have h2 : (2 : ZMod p) ≠ 0 := small 2 (by decide) (by omega)
    have h3 : (3 : ZMod p) ≠ 0 := small 3 (by decide) large
    convert! mul_ne_zero (pow_ne_zero 3 h2) h3 using 1; norm_num
  obtain ⟨d,hd⟩ := bad_digit hp (by omega) k
  let c : ZMod p := (d:ZMod p)/(24*v)
  have hc : 24*v*c=d := by dsimp [c]; field_simp
  have eqn : 24*v*c.val ≡ d [MOD p] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ p).mp
    simpa using hc
  have H := eqn.mul_left' (p^k)
  refine ⟨c.val,fun x hx => hd x ?_⟩
  rw [hk,hdiv] at hx
  apply hx.trans
  convert! H using 1; ring

/-- Other prime shifts preserve the local obstruction at p. -/
theorem shift_zero {u b p : ℕ} {c : ℕ → ℕ} {t : Finset ℕ} (ht : t ⊆ u.primeFactors)
    (hp : p ∈ t) (base : p^u.factorization p ∣ (6*b+1)^2)
    (bad : ∀ x : ℕ, ¬x^2 ≡ 24*((u/p)*c p) [MOD p^u.factorization p]) :
    hits u ((pent b : ZMod u)+ ∑ r ∈ t, (((u/r)*c r : ℕ) : ZMod u))=0 := by
  let n := p^u.factorization p
  have pm := Nat.mem_primeFactors.mp (ht hp)
  let D (r : ℕ) := (u/r)*c r
  have hnu : n ∣ u := Nat.ordProj_dvd u p
  have hd : n ∣ ∑ r ∈ t.erase p, D r := by
    apply dvd_sum
    intro r hr
    have hr' := mem_erase.mp hr
    have rm := Nat.mem_primeFactors.mp (ht hr'.2)
    have cop : r.Coprime p := (Nat.coprime_primes rm.1 pm.1).mpr hr'.1
    exact dvd_mul_of_dvd_left (Nat.dvd_div_of_mul_dvd
      ((cop.pow_right _).mul_dvd_of_dvd_of_dvd rm.2.1 hnu)) _
  have sum_eq : (∑ r ∈ t, D r) ≡ D p [MOD n] := by
    rw [←add_sum_erase t D hp]
    simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_left (D p)
  apply sum_eq_zero
  intro a _
  apply if_neg
  rintro ⟨_,H⟩
  change (pent a : ZMod u)=(pent b : ZMod u)+ ∑ r ∈ t, (D r : ZMod u) at H
  rw [←Nat.cast_sum,←Nat.cast_add,ZMod.natCast_eq_natCast_iff] at H
  have E := (((H.of_dvd hnu).trans (sum_eq.add_left (pent b))).mul_left 24).add_right 1
  rw [pent_discriminant,show 24*(pent b+D p)+1=(24*pent b+1)+24*D p by ring,
    pent_discriminant] at E
  apply bad (6*a+1)
  exact E.trans (by simpa only [Nat.zero_add] using (Nat.modEq_zero_iff_dvd.mpr base).add_right (24*D p))

end MockThetaEndpoint

namespace MockThetaEndpoint
open Finset Polynomial

private theorem basic_center {w : ℕ} (hw : Odd w) (hn : ¬3 ∣ w) :
    ∃ a<w, a%2=(w-1)/2%2 ∧ w ∣ 6*a+1 := by
  obtain ⟨j,hj⟩ := hw
  have h6 : w%6=1 ∨ w%6=5 := by omega
  rcases h6 with h|h
  · exact ⟨w/6,by omega,by omega,1,by omega⟩
  · exact ⟨5*(w/6)+4,by omega,by omega,5,by omega⟩

private theorem center_pair {u v w k : ℕ} (hu : u=3^(k+1)*v)
    (hodd : Odd u) (hv2 : v.Coprime 2) (hv3 : v.Coprime 3) (hw : w ∣ v)
    (kernel : ∀ x : ℕ, v ∣ x^2 ↔ w ∣ x) (a : ℕ) (ha : a<w) (had : w ∣ 6*a+1) :
    ∃ b c, w ∣ 6*b+1 ∧ hits u (pent b)=1 ∧
      hits u ((pent b : ZMod u)+(((u/3)*c : ℕ) : ZMod u))=0 := by
  let T := 3^k*w
  let L := 3^(k+1)*w
  have hLT : L=3*T := by dsimp [L,T]; rw [pow_succ]; ring
  have wT : w ∣ T := dvd_mul_left _ _
  have wpos : 0<w := by omega
  have Tp : 0<T := Nat.mul_pos (by positivity) wpos
  have hoddW := (Nat.coprime_two_right.mp hv2).of_dvd_nat hw
  have Tod : Odd T := ((by decide : Odd 3).pow).mul hoddW
  have hwa : a<T := ha.trans_le (Nat.le_of_dvd Tp wT)
  have shift (x : ℕ) (hx : w ∣ 6*x+1) : w ∣ 6*(x+T)+1 := by
    rw [show 6*(x+T)+1=(6*x+1)+6*T by ring]
    exact dvd_add hx (dvd_mul_of_dvd_right wT 6)
  have flip (x : ℕ) : (x+T)%2≠x%2 := by obtain ⟨j,hj⟩ := Tod; omega
  have choose_b : ∃ b, b+T<L ∧ w ∣ 6*b+1 ∧ b%2=(L-1)/2%2 := by
    by_cases h : a%2=(L-1)/2%2
    · exact ⟨a,by omega,had,h⟩
    · exact ⟨a+T,by omega,shift a had,by have := flip a; omega⟩
  obtain ⟨b,bl,hd,bp⟩ := choose_b
  have hud : u/3=3^k*v := by
    apply Nat.div_eq_of_eq_mul_left (by decide)
    rw [hu,pow_succ]; ring
  have modeq : pent (b+T) ≡ pent b [MOD u/3] :=
    (singular_class hud hv2 hv3 hw kernel hd).mpr (by simp [Nat.ModEq,T])
  have mono : pent b≤pent (b+T) := by
    unfold pent
    apply Nat.div_le_div_right
    gcongr <;> omega
  obtain ⟨c,hc⟩ := (Nat.modEq_iff_dvd' mono).mp modeq.symm
  have e : (pent b : ZMod u)+(((u/3)*c : ℕ) : ZMod u) = pent (b+T) := by
    rw [←Nat.cast_add]
    exact congrArg (fun j : ℕ => (j : ZMod u)) (by omega)
  refine ⟨b,c,hd,?_,?_⟩
  · rw [central_hits hu hodd hv2 hv3 hw kernel hd (by change b<L; omega),if_pos bp]
  · rw [e,central_hits hu hodd hv2 hv3 hw kernel (shift b hd) bl,if_neg]
    exact bp ▸ flip b

/-- The universal odd endpoint, in the exact binary square-divisor formulation. -/
theorem endpoint_all {u : ℕ} (hu : Odd u) :
    ¬(cyclotomic u (ZMod 2))^2 ∣ sitePoly u := by
  have hupos : 0<u := by obtain ⟨j,rfl⟩ := hu; omega
  let s := u.factorization 3
  let v := u / 3^s
  have huv : u=3^s*v := (Nat.ordProj_mul_ordCompl_eq_self u 3).symm
  have hvu : v ∣ u := huv ▸ dvd_mul_left _ _
  have hvpos : 0<v := Nat.pos_of_dvd_of_pos hvu hupos
  have hv2 := Nat.coprime_two_right.mpr (hu.of_dvd_nat hvu)
  have hv3 : v.Coprime 3 := (Nat.prime_three.coprime_iff_not_dvd.mpr
    (Nat.not_dvd_ordCompl Nat.prime_three hupos.ne')).symm
  obtain ⟨w,_,hw,kernel⟩ := square_divisor_kernel v hvpos
  have hwodd := (hu.of_dvd_nat hvu).of_dvd_nat hw
  have wn3 : ¬3 ∣ w := fun h => (Nat.prime_three.coprime_iff_not_dvd.mp hv3.symm) (h.trans hw)
  obtain ⟨a,ha,hpar,had⟩ := basic_center hwodd wn3
  have choice : ∃ b c3, w ∣ 6*b+1 ∧ hits u (pent b)=1 ∧
      (3 ∣ u → hits u ((pent b : ZMod u)+(((u/3)*c3 : ℕ) : ZMod u))=0) := by
    cases hs : s with
    | zero =>
      refine ⟨a,0,had,?_,?_⟩
      · apply (central_hits huv hu hv2 hv3 hw kernel had (by simpa [hs] using ha)).trans
        simp [hs,hpar]
      · have eu : u=v := by simpa [hs] using huv
        exact fun h => ((Nat.prime_three.coprime_iff_not_dvd.mp hv3.symm) (eu ▸ h)).elim
    | succ k =>
      obtain ⟨b,c,hd,hh,hz⟩ := center_pair (hs ▸ huv) hu hv2 hv3 hw kernel a ha had
      exact ⟨b,c,hd,hh,fun _ => hz⟩
  obtain ⟨b,c3,hd,hh,hthree⟩ := choice
  have shifted (p : ℕ) (hp : p ∈ u.primeFactors ∧ p≠3) :
      ∃ c : ℕ, ∀ x : ℕ, ¬x^2 ≡ 24*((u/p)*c) [MOD p^u.factorization p] := by
    have pm := Nat.mem_primeFactors.mp hp.1
    have oddp := hu.of_dvd_nat pm.2.1
    have p2 := pm.1.two_le
    obtain ⟨j,hj⟩ := oddp
    exact local_shift hupos.ne' pm.1 (by omega) pm.2.1
  classical
  let c (p : ℕ) := if hp : p ∈ u.primeFactors ∧ p≠3 then (shifted p hp).choose else c3
  apply endpoint_of_hits hu c (pent b) hh
  intro t ht hne
  by_cases h : ∃ p ∈ t, p≠3
  · obtain ⟨p,pt,p3⟩ := h
    have pp := (Nat.mem_primeFactors.mp (ht pt)).1
    have cp : (p^u.factorization p).Coprime (3^s) :=
      ((Nat.coprime_primes pp Nat.prime_three).mpr p3).pow_left _ |>.pow_right _
    have dv : p^u.factorization p ∣ v := cp.dvd_mul_left.mp
      (huv ▸ Nat.ordProj_dvd u p)
    apply shift_zero ht pt (dv.trans ((kernel _).mpr hd))
    simp only [c,dif_pos (show p ∈ u.primeFactors ∧ p≠3 from ⟨ht pt,p3⟩)]
    exact (shifted p ⟨ht pt,p3⟩).choose_spec
  · have only3 : t ⊆ ({3} : Finset ℕ) := by
      intro p hp; simpa using (by_contra fun h3 => h ⟨p,hp,h3⟩ : p=3)
    rcases subset_singleton_iff.mp only3 with he|rfl
    · exact (hne.ne_empty he).elim
    simpa [c] using hthree ((Nat.mem_primeFactors.mp (ht (mem_singleton_self _))).2.1)

end MockThetaEndpoint

namespace ThetaOdd
open Finset Polynomial
noncomputable section

/-- Two parameters make it possible to move along the antidiagonal ab=1. -/
def row (q a b : ℂ) (n : ℕ) :=
  ∏ j ∈ Icc 1 n, (1+a*q^j)*(1+b*q^j)

def F (m : ℕ) (q a b : ℂ) := ∑ n ∈ range m, q^n * row q a b n

lemma F_symm (m : ℕ) (q a b : ℂ) : F m q a b = F m q b a := by
  unfold F row
  apply sum_congr rfl
  intro n _
  congr 1
  apply prod_congr rfl
  intro j _
  exact mul_comm _ _

lemma shift_row (q a b : ℂ) (n : ℕ) :
    (1+a*q)*row q (a*q) b n = (1+a*q^(n+1))*row q a b n := by
  induction n with
  | zero => simp [row]
  | succ n ih =>
    have step (x : ℂ) : row q x b (n+1) = row q x b n *
        ((1+x*q^(n+1))*(1+b*q^(n+1))) := by
      unfold row
      rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]
    rw [step, ← mul_assoc, ih, step, pow_succ q (n+1)]
    ring

lemma F_step {c : ℂ} {m : ℕ} {q a b : ℂ} (h : row q a b m = c) :
    q*(a*F m q a b + b*(1+a*q)*F m q (a*q) b) = c-1 := by
  have ht (i : ℕ) : q*(a*(q^i * row q a b i) + b*(1+a*q)*(q^i * row q (a*q) b i)) =
      row q a b (i+1)-row q a b i := by
    have hr : row q a b (i+1) = row q a b i *
        ((1+a*q^(i+1))*(1+b*q^(i+1))) := by
      unfold row
      rw [prod_Icc_succ_top (by omega : 1 ≤ i+1)]
    rw [hr]
    linear_combination (norm := (simp only [pow_succ]; ring))
      q*b*q^i * shift_row q a b i
  unfold F
  simp only [mul_sum, ← sum_add_distrib]
  rw [sum_congr rfl (fun i _ => ht i),sum_range_sub,h]
  simp [row]

def a (q : ℂ) (i : ℕ) := q*(1+q^i)^2
def w (q : ℂ) (n : ℕ) := ∏ j ∈ Icc 1 n, a q j
def S (q : ℂ) (n : ℕ) := ∑ j ∈ range n, w q j

lemma w_zero (q : ℂ) : w q 0 = 1 := by simp [w]

lemma w_step (q : ℂ) (n : ℕ) : w q (n+1) = w q n * a q (n+1) := by
  unfold w
  rw [prod_Icc_succ_top (by omega : 1 ≤ n+1)]

lemma S_step (q : ℂ) (n : ℕ) : S q (n+1) = S q n + w q n := sum_range_succ _ _

lemma F_eq (m : ℕ) (q : ℂ) : F m q 1 1 = S q m := by
  unfold F S
  apply sum_congr rfl
  intro i _
  simp [row,w,a,prod_mul_distrib,Nat.card_Icc, sq]


-- Parameter version of the parent product identity by @masmt555.
lemma plus_product {m : ℕ} (hm : Odd m) {q : ℂ} (hq : IsPrimitiveRoot q m) (x : ℂ) :
    (∏ j ∈ Icc 1 m, (1+x*q^j))=1+x^m := by
  have mp : 0 < m := hm.pos
  have fac := congrArg (Polynomial.eval (-1:ℂ)) (X_pow_sub_C_eq_prod hq mp (rfl : x^m=x^m))
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_prod,hm.neg_one_pow] at fac
  have neg (j : ℕ) : (-1:ℂ)-q^j*x=(-1)*(1+x*q^j) := by ring
  simp only [neg,prod_mul_distrib,prod_const,card_range,hm.neg_one_pow] at fac
  have hR : (∏ j ∈ range m,(1+x*q^j))=1+x^m := by linear_combination fac
  have shift (n : ℕ) : (∏ j ∈ Icc 1 n, (1+x*q^j))=∏ j ∈ range n, (1+x*q^(j+1)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega),prod_range_succ,ih]
  rw [shift]
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero mp.ne'
  rw [prod_range_succ (f:=fun j=>1+x*q^(j+1))]
  rw [prod_range_succ' (f:=fun j=>1+x*q^j)] at hR
  simpa only [hq.pow_eq_one,pow_zero] using hR

def D (m : ℕ) (q x : ℂ) := (1+x)*F m q x x⁻¹
def Cb (m : ℕ) (x : ℂ) := 1+x^m+(x^m)⁻¹

theorem D_step {m : ℕ} {q x : ℂ} (hm : Odd m) (hq : IsPrimitiveRoot q m)
    (hx : x ≠ 0) (i : ℕ) :
    D m q (x*q^(i+1)) = Cb m x*(x*q^i)*(1-(x*q^i)^2*q)+(x*q^i)^3*q^2*D m q (x*q^i) := by
  have hn := hq.ne_zero hm.pos.ne'
  let a := x*q^i
  let b := (a*q)⁻¹
  have ha : a ≠ 0 := mul_ne_zero hx (pow_ne_zero i hn)
  have hab : b*(a*q) = 1 := inv_mul_cancel₀ (mul_ne_zero ha hn)
  have hz : row q a b m = Cb m x + 1 := by
    unfold row
    rw [prod_mul_distrib,plus_product hm hq,plus_product hm hq]
    have he : a^m = x^m := by simp [a,mul_pow,pow_right_comm q i m,hq.pow_eq_one]
    rw [show b^m = (x^m)⁻¹ by rw [show b = (a*q)⁻¹ from rfl,inv_pow,mul_pow,he,hq.pow_eq_one,mul_one]]
    rw [he]
    unfold Cb
    linear_combination mul_inv_cancel₀ (pow_ne_zero m hx)
  have hz' : row q b a m = Cb m x + 1 := by
    unfold row
    simp_rw [mul_comm (1+b*_)]
    exact hz
  have h1 := F_step hz
  have h2 := F_step hz'
  rw [F_symm m q b a, F_symm m q (b*q) a] at h2
  have e1 : D m q (x*q^(i+1)) = Cb m x*a - a^2*q*F m q a b := by
    unfold D
    rw [pow_succ, ← mul_assoc x]
    change (1+a*q)*F m q (a*q) b = _
    linear_combination a * h1 - ((1+a*q)*F m q (a*q) b) * hab
  have e2 : F m q a b = Cb m x*a-a*q*D m q a := by
    have e : b*q = a⁻¹ := by apply mul_right_cancel₀ ha; rw [inv_mul_cancel₀ ha]; convert hab using 1; ring
    rw [e] at h2
    unfold D
    have h3 : a*a⁻¹ = 1 := mul_inv_cancel₀ ha
    linear_combination a * h2 - F m q a b * hab - q*a*F m q a a⁻¹ * h3
  rw [e1,e2,show x*q^i = a from rfl]
  ring

structure Block (m : ℕ) (q : ℂ) : Prop where
  odd : Odd m
  prim : IsPrimitiveRoot q m
  big : 512 ≤ m

def v (q : ℂ) : ℕ → ℂ
  | 0 => 1
  | i+1 => v q i / ((q^i)^3*q^2)

namespace Block
variable {m : ℕ} {q : ℂ} (H : Block m q)
include H

lemma nz : q ≠ 0 := H.prim.ne_zero H.odd.pos.ne'
lemma unit : ‖q‖ = 1 := H.prim.norm'_eq_one H.odd.pos.ne'

lemma v_step (i : ℕ) : v q (i+1)*(q^i)^3*q^2 = v q i := by
  rw [v, mul_assoc]
  exact div_mul_cancel₀ _ (by have := H.nz; positivity)

lemma v_unit (i : ℕ) : ‖v q i‖ = 1 := by
  induction i with
  | zero => simp [v]
  | succ i ih => rw [v,norm_div,norm_mul,norm_pow,norm_pow,norm_pow,ih,H.unit]; norm_num

lemma v_last : v q m = 1 := by
  obtain ⟨k,hk⟩ := H.odd
  let b := q^k
  have hb : b^2*q=1 := by
    rw [show b=q^k from rfl,← pow_mul,← pow_succ,mul_comm k,← hk,H.prim.pow_eq_one]
  have e (i : ℕ) : v q i = b^(i*(3*i+1)) := by
    induction i with
    | zero => simp [v]
    | succ i ih =>
      rw [v,ih,div_eq_iff (by have := H.nz; positivity),
        show (i+1)*(3*(i+1)+1) = i*(3*i+1)+2*(3*i+2) by ring,pow_add,pow_mul b 2,
        mul_assoc,show (q^i)^3*q^2=q^(3*i+2) by rw [pow_add,mul_comm 3 i,pow_mul],
        ← mul_pow,hb,one_pow,mul_one]
  rw [e,pow_mul,show b^m = 1 by rw [show b=q^k from rfl,pow_right_comm,H.prim.pow_eq_one,one_pow],one_pow]

lemma reflect {i : ℕ} (hi : i ≤ m) : v q (m-i) = v q i*q^i := by
  induction i with
  | zero => simp [v,H.v_last]
  | succ i ih =>
    let j := m-(i+1)
    have h : q^j*q^i*q=1 := by rw [← pow_add,← pow_succ, show j+i+1=m by unfold j; omega,H.prim.pow_eq_one]
    have e : v q (j+1) = v q i*q^i := by rw [show j+1=m-i by unfold j; omega, ih (by omega)]
    change v q j = _
    rw [← H.v_step j,e,← H.v_step i,pow_succ]
    linear_combination v q (i+1)*q^i*q*( (q^j*q^i*q)^2+(q^j*q^i*q)+1 ) * h
end Block

open Filter Topology
def gs (n : ℕ) (x : ℂ) := ∑ j ∈ range n, x^j
def A (m : ℕ) (q x : ℂ) (i : ℕ) := q*v q i*x^(3*(m-i))*D m q (x*q^i)
namespace Block
variable {m : ℕ} {q : ℂ} (H : Block m q)
include H

lemma full_tel {x : ℂ} (hx : x ≠ 0) :
    (1-x^(3*m))*q*D m q x =
      Cb m x * ∑ i ∈ range m, v q i * (x^(3*i+1)-x^(3*(m-i))) := by
  let f (i : ℕ) := v q i*x^(3*i+1)
  have he (i : ℕ) (hi : i ∈ range m) :
      A m q x (i+1)-A m q x i = Cb m x * (f (m-1-i)-v q i*x^(3*(m-i))) := by
    have lt := mem_range.mp hi
    have hv := H.reflect (show i+1 ≤ m by omega)
    simp only [A, f]
    rw [D_step H.odd H.prim hx,show m-1-i=m-(i+1) by omega,hv,
      show 3*(m-i)=3*(m-(i+1))+3 by omega,pow_add _ _ 3,pow_succ x,
      pow_succ q i,← H.v_step i]
    ring
  have hh := sum_congr rfl he
  rw [sum_range_sub,← mul_sum,sum_sub_distrib,sum_range_reflect] at hh
  simp only [A,H.prim.pow_eq_one,H.v_last,Nat.sub_self,mul_zero,pow_zero,mul_one,
    Nat.sub_zero,v] at hh
  simp only [mul_sub,sum_sub_distrib, f] at hh ⊢
  linear_combination hh

lemma divided {x : ℂ} (hx : x ≠ 0) (hne : x ≠ 1) :
    gs (3*m) x*q*D m q x =
      Cb m x * ∑ i ∈ range m, v q i * (gs (3*(m-i)) x - gs (3*i+1) x) := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [mul_right_comm _ (D m q x),mul_right_comm _ q,gs,geom_sum_mul,mul_assoc (Cb m x),sum_mul]
  simp only [mul_assoc,sub_mul,gs,geom_sum_mul,sub_sub_sub_cancel_right]
  have h := H.full_tel hx
  simp only [mul_sub,sum_sub_distrib] at h ⊢
  linear_combination -h

lemma weighted :
    2*m*q*S q m = ∑ i ∈ range m, v q i * (3*m-1-6*i) := by
  let f (x : ℂ) := gs (3*m) x*q*D m q x
  let g (x : ℂ) := Cb m x * ∑ i ∈ range m, v q i * (gs (3*(m-i)) x - gs (3*i+1) x)
  have hf : ContinuousAt f 1 := by unfold f D F row gs; fun_prop (disch := norm_num)
  have hg : ContinuousAt g 1 := by unfold g Cb gs; fun_prop (disch := norm_num)
  have e : f 1 = g 1 := by
    apply tendsto_nhds_unique_of_eventuallyEq
      (hf.continuousWithinAt (s:=({1}:Set ℂ)ᶜ)).tendsto hg.continuousWithinAt.tendsto
    have hn : ∀ᶠ x : ℂ in 𝓝[≠] (1:ℂ), x ≠ 0 :=
      (eventually_ne_nhds (one_ne_zero : (1:ℂ) ≠ 0)).filter_mono nhdsWithin_le_nhds
    filter_upwards [hn,self_mem_nhdsWithin] with x hx h1
    exact H.divided hx h1
  have hgs (k : ℕ) : gs k 1 = k := by simp [gs]
  have h1 (i : ℕ) (hi : i ∈ range m) : gs (3*(m-i)) 1 - gs (3*i+1) 1 = 3*m-1-6*(i:ℂ) := by
    rw [hgs,hgs,Nat.cast_mul,Nat.cast_sub (mem_range.mp hi).le]
    push_cast
    ring
  unfold f g at e
  rw [sum_congr rfl (fun i hi => congrArg (v q i * ·) (h1 i hi)), hgs,D,inv_one,F_eq] at e
  simp only [Cb,one_pow,inv_one] at e
  push_cast at e
  linear_combination e / 3
end Block

open scoped ComplexConjugate
def G (m : ℕ) (q : ℂ) (l : ℕ) := ∑ i ∈ range m, v q i * (q^i)^l
namespace Block
variable {m : ℕ} {q : ℂ} (H : Block m q)
include H

lemma g_period (l : ℕ) : G m q (m+l) = G m q l := by
  simp [G,pow_add,pow_right_comm q _ m,H.prim.pow_eq_one]

lemma g_step (l : ℕ) : G m q (l+3) = q^(l+1)*G m q l := by
  let f (i : ℕ) := v q i*(q^i)^(l+3)
  have he (i : ℕ) : f (i+1) = q^(l+1)*(v q i*(q^i)^l) := by
    unfold f
    rw [← H.v_step i,pow_succ q i,mul_pow,pow_add (q^i),pow_add q l 3,pow_succ q l]
    ring
  have hh := sum_range_succ f m
  rw [sum_range_succ',show f m = f 0 by simp [f,H.v_last,H.prim.pow_eq_one,v]] at hh
  unfold G
  rw [mul_sum,← sum_congr rfl (fun i (_ : i ∈ range m) => he i)]
  exact (add_right_cancel hh).symm

lemma g_first : G m q 1 = G m q 0 := by
  have he := sum_range_reflect (v q) (m+1)
  simp only [Nat.add_sub_cancel] at he
  rw [sum_range_succ,sum_range_succ (v q),Nat.sub_self,H.v_last,v] at he
  have hh := sum_congr rfl (fun i (hi : i ∈ range m) => H.reflect (mem_range.mp hi).le)
  simp only [G,pow_one,pow_zero,mul_one,← hh]
  exact add_right_cancel he

lemma g_two : G m q (m-1) = G m q 2 := by
  have hm := H.big
  have h := H.g_step (m-1)
  rw [show m-1+3=m+2 by omega,H.g_period,show m-1+1=m by omega,H.prim.pow_eq_one,one_mul] at h
  exact h.symm

omit H in
lemma orth {x : ℂ} (hx : x^m = 1) (hne : x ≠ 1) :
    ∑ i ∈ range m, x^i = 0 := by
  apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
  rw [geom_sum_mul,hx,sub_self,zero_mul]

lemma conj_q : conj q*q = 1 := by
  rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,H.unit]
  norm_num

lemma pair {i j : ℕ} (hi : i < m) (hj : j < m) :
    ∑ l ∈ range m, (conj (q^i)*q^j)^l = if i=j then (m:ℂ) else 0 := by
  split
  · subst j
    rw [map_pow,← mul_pow,H.conj_q]
    simp
  · rename_i h
    apply orth
    · rw [mul_pow,← map_pow,pow_right_comm q i m,pow_right_comm q j m,H.prim.pow_eq_one]
      simp
    intro he
    have hu : conj (q^i)*q^i=1 := by rw [map_pow,← mul_pow,H.conj_q,one_pow]
    apply h
    apply H.prim.pow_inj hi hj
    exact mul_left_cancel₀ (left_ne_zero_of_mul_eq_one hu) (hu.trans he.symm)

lemma energy : ∑ l ∈ range m, ‖G m q l‖^2 = (m:ℝ)^2 := by
  apply Complex.ofReal_injective
  simp only [Complex.ofReal_sum,← Complex.normSq_eq_norm_sq,Complex.normSq_eq_conj_mul_self,
    G,map_sum,map_mul,map_pow,sum_mul,mul_sum]
  rw [sum_comm]
  have ht (i j : ℕ) (hi : i < m) (hj : j < m) :
      ∑ l ∈ range m, conj (v q i)*conj (q^i)^l*(v q j*(q^j)^l) =
        if i=j then (m:ℂ) else 0 := by
    have eq (l : ℕ) : conj (v q i)*conj (q^i)^l*(v q j*(q^j)^l) =
        (conj (v q i)*v q j)*(conj (q^i)*q^j)^l := by rw [mul_pow]; ring
    simp_rw [eq]
    rw [← mul_sum,H.pair hi hj]
    split
    · subst j
      rw [← Complex.normSq_eq_conj_mul_self,Complex.normSq_eq_norm_sq,H.v_unit]
      norm_num
    · simp
  have he (j : ℕ) (hj : j ∈ range m) :
      ∑ l ∈ range m, ∑ i ∈ range m, conj (v q i)*conj (q^i)^l*(v q j*(q^j)^l) = (m:ℂ) := by
    rw [sum_comm,sum_congr rfl (fun i hi => ht i j (mem_range.mp hi) (mem_range.mp hj))]
    simp [hj]
  simp only [map_pow] at he
  rw [sum_congr rfl he]
  simp [sq]
end Block

def R (q : ℂ) (l : ℕ) := q^l/(q^l-1)
def L (m : ℕ) (q : ℂ) (i : ℕ) := ∑ l ∈ Ico 1 m, R q l * (q^i)^l
def Z (m : ℕ) (q : ℂ) (l : ℕ) := G m q l-G m q 0
def c (q : ℂ) (l : ℕ) := R q l-R q (l-1)
namespace Block
variable {m : ℕ} {q : ℂ} (H : Block m q)
include H

lemma saw {i : ℕ} (hi : i < m) : L m q i = L m q 0-i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h : L m q (i+1)-L m q i = -1 := by
      unfold L
      rw [← sum_sub_distrib]
      have he (l : ℕ) (hl : l ∈ Ico 1 m) :
          R q l*(q^(i+1))^l-R q l*(q^i)^l = (q^(i+1))^l := by
        have hn := H.prim.pow_ne_one_of_pos_of_lt
          (Nat.ne_of_gt (mem_Ico.mp hl).1) (mem_Ico.mp hl).2
        rw [R,pow_succ,mul_pow]
        field_simp [sub_ne_zero.mpr hn]
      rw [sum_congr rfl he,sum_Ico_eq_sub _ H.odd.pos,
        orth (by rw [pow_right_comm,H.prim.pow_eq_one,one_pow])
          (H.prim.pow_ne_one_of_pos_of_lt (by omega) hi)]
      simp
    rw [ih (by omega)] at h
    push_cast
    linear_combination h

lemma w_reflect :
    ∑ i ∈ range m, v q i*(q^i)*(i:ℂ) =
    (m:ℂ)*(G m q 0-1)-∑ i ∈ range m, v q i*(i:ℂ) := by
  let f (i : ℕ) := v q i*((m:ℂ)-i)
  have he := sum_range_reflect f (m+1)
  simp only [Nat.add_sub_cancel] at he
  rw [sum_range_succ,sum_range_succ f,Nat.sub_self] at he
  have hh (i : ℕ) (hi : i ∈ range m) : f (m-i) = v q i*q^i*(i:ℂ) := by
    unfold f
    rw [H.reflect (mem_range.mp hi).le,Nat.cast_sub (mem_range.mp hi).le]
    ring
  rw [sum_congr rfl hh] at he
  simp only [G,f,v,Nat.cast_zero,sub_zero,one_mul,sub_self,mul_zero,add_zero,
    mul_sub,sum_sub_distrib,← sum_mul,pow_zero,mul_one] at he ⊢
  linear_combination he

lemma w_fourier :
    ∑ i ∈ range m, v q i*(q^i)*(i:ℂ) - ∑ i ∈ range m, v q i*(i:ℂ) =
    ∑ l ∈ Ico 1 m, R q l * (G m q l-G m q (l+1)) := by
  have e (i : ℕ) (hi : i ∈ range m) :
      ∑ l ∈ Ico 1 m, R q l * (v q i*(q^i)^l-v q i*(q^i)^(l+1)) =
      (L m q 0-i)*(v q i-v q i*q^i) := by
    rw [← H.saw (mem_range.mp hi),L,sum_mul]
    apply sum_congr rfl
    intro l _
    rw [pow_succ]
    ring
  have h := H.g_first
  simp only [G,pow_one,pow_zero,mul_one] at h
  simp only [G,← sum_sub_distrib,mul_sum]
  rw [sum_comm (s:=Ico 1 m),sum_congr rfl e]
  simp only [sub_mul,mul_sub,sum_sub_distrib,← mul_sum,h]
  simp only [mul_comm (↑_ : ℂ) (v q _),mul_comm (↑_ : ℂ) (v q _ * q^_)]
  ring

lemma fourier :
    2*m*q*S q m = 3*m-G m q 0 + 3*∑ l ∈ Ico 2 m, c q l*Z m q l := by
  let f (l : ℕ) := R q (l-1)*Z m q l
  have hm := H.big
  have e (l : ℕ) : R q l*(G m q l-G m q (l+1)) =
      c q l*Z m q l - (f (l+1)-f l) := by
    simp only [f,Z,c,Nat.add_sub_cancel]
    ring
  have hf : f m = 0 := by
    have hh := H.g_period 0
    simp only [Nat.add_zero] at hh
    simp [f,Z,hh]
  have hw := H.w_fourier
  simp_rw [e] at hw
  rw [sum_sub_distrib,sum_Ico_sub _ H.odd.pos,hf,
    sum_eq_sum_Ico_succ_bot (by omega : 1 < m),show Z m q 1=0 by rw [Z,H.g_first,sub_self],
    show f 1=0 by simp [f,Z,H.g_first],H.w_reflect] at hw
  have ht := H.weighted
  simp only [G,pow_zero,mul_one,mul_sub,sum_sub_distrib, mul_left_comm (v q _) (6:ℂ),← mul_sum,← sum_mul] at hw ht ⊢
  linear_combination ht + 3*hw
end Block

namespace Block
variable {m : ℕ} {q : ℂ} (H : Block m q)
include H

lemma g_six (a k : ℕ) :
    G m q (6*k+a) = q^(k*(6*k+2*a)-k)*G m q a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show 6*(k+1)+a=6*k+a+3+3 by omega,H.g_step,H.g_step,ih,
      ← mul_assoc,← mul_assoc,← pow_add,← pow_add]
    congr 2
    have hh : k ≤ k*(6*k+2*a) := by
      by_cases h : k=0
      · simp [h]
      · exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.sub_eq_iff_eq_add (by nlinarith : k+1 ≤ (k+1)*(6*(k+1)+2*a)) |>.mpr
      (show (k+1)*(6*(k+1)+2*a)=
          (6*k+a+3+1+(6*k+a+1)+(k*(6*k+2*a)-k))+(k+1) by
        have := Nat.sub_add_cancel hh; nlinarith)]

lemma g3 (k : ℕ) : G m q (6*k+3) = q^(k*(6*k+3)+2*k+1)*G m q 0 := by
  rw [H.g_six,show G m q 3=q^(0+1)*G m q 0 from H.g_step 0,← mul_assoc,← pow_add]
  rw [show k*(6*k+2*3)-k=k*(6*k+3)+2*k by
    exact Nat.sub_eq_of_eq_add (by ring)]

lemma g1 (k : ℕ) : G m q (6*k+1) = q^(k*(6*k+1))*G m q 0 := by
  rw [H.g_six,H.g_first,show k*(6*k+2*1)-k=k*(6*k+1) by
    exact Nat.sub_eq_of_eq_add (by ring)]

lemma shape :
    (G m q 0 = 0 ∧ 3 ∣ m) ∨
    ∃ j : ℕ, m ≤ 4*j ∧ 4*j ≤ 3*m ∧ G m q 2 = q^j*G m q 0 := by
  have hm := H.big
  have ho := H.odd
  obtain ⟨k,hk⟩ : ∃ k, m=6*k+1 ∨ m=6*k+3 ∨ m=6*k+5 := by
    obtain ⟨r,hr⟩ := ho
    exact ⟨m/6,by omega⟩
  have reduce (a b : ℕ) : q^(a*m+b)=q^b := by
    rw [pow_add,mul_comm a m,pow_mul,H.prim.pow_eq_one,one_pow,one_mul]
  rcases hk with h|h|h
  · right
    refine ⟨4*k+1,by omega,by omega,?_⟩
    rw [← H.g_period 2,show m+2=6*k+3 by omega,H.g3,
      show k*(6*k+3)+2*k+1=k*m+(4*k+1) by rw [h];ring, reduce]
  · left
    refine ⟨?_,⟨2*k+1,by omega⟩⟩
    have hh := H.g_period 0
    rw [show m+0=6*k+3 by omega,H.g3,← h,add_assoc,reduce] at hh
    apply (mul_eq_zero.mp (show (q^(2*k+1)-1)*G m q 0=0 by rw [sub_mul,hh,one_mul,sub_self])).resolve_left
    exact sub_ne_zero.mpr (H.prim.pow_ne_one_of_pos_of_lt (by omega) (by omega))
  · right
    refine ⟨2*k+2,by omega,by omega,?_⟩
    rw [← H.g_period 2,show m+2=6*(k+1)+1 by omega,H.g1,
      show (k+1)*(6*(k+1)+1)=(k+1)*m+(2*k+2) by rw [h];ring,reduce]

lemma g_norm_step (l : ℕ) : ‖G m q (l+3)‖ = ‖G m q l‖ := by
  rw [H.g_step,norm_mul,norm_pow,H.unit,one_pow,one_mul]

lemma g_le (l : ℕ) : ‖G m q l‖ ≤ ‖G m q 2‖ := by
  have h : ‖G m q 0‖ ≤ ‖G m q 2‖ := by
    rcases H.shape with ⟨he,_⟩|⟨j,_,_,he⟩
    · rw [he,norm_zero]; exact norm_nonneg _
    · rw [he,norm_mul,norm_pow,H.unit,one_pow,one_mul]
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases hl : l < 3
    · interval_cases l
      · exact h
      · rw [H.g_first]; exact h
      · exact le_rfl
    rw [← Nat.sub_add_cancel (by omega : 3 ≤ l),H.g_norm_step]
    exact ih _ (by omega)

lemma g_size (he : ‖G m q 0‖ = ‖G m q 2‖) : ‖G m q 2‖^2 = (m:ℝ) := by
  have hn (l : ℕ) : ‖G m q l‖ = ‖G m q 2‖ := by
    induction l using Nat.strong_induction_on with
    | h l ih =>
      by_cases hl : l < 3
      · interval_cases l
        · exact he
        · rw [H.g_first]; exact he
        · rfl
      rw [← Nat.sub_add_cancel (by omega : 3 ≤ l),H.g_norm_step]
      exact ih _ (by omega)
  have hh := H.energy
  simp_rw [hn] at hh
  rw [sum_const,card_range,nsmul_eq_mul,sq (m:ℝ)] at hh
  exact mul_left_cancel₀ (by exact_mod_cast H.odd.pos.ne' : (m:ℝ) ≠ 0) hh

lemma g_large (he : G m q 0=0) (hd : 3 ∣ m) : ‖G m q 2‖^2 = 3*(m:ℝ) := by
  have hh (n : ℕ) : ∑ l ∈ range (3*n), ‖G m q l‖^2 = n*‖G m q 2‖^2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [show 3*(n+1)=3+3*n by omega,sum_range_add]
      simp_rw [add_comm 3 _,H.g_norm_step]
      rw [ih]
      norm_num [sum_range_succ,H.g_first,he]
      ring
  obtain ⟨n,hn⟩ := hd
  have h := hh n
  rw [← hn,H.energy] at h
  have hmn : (m:ℝ) = 3*n := by exact_mod_cast hn
  apply mul_left_cancel₀ (by exact_mod_cast H.odd.pos.ne' : (m:ℝ) ≠ 0)
  rw [hmn] at h ⊢
  linear_combination -3*h
end Block

open Real
def ang (m : ℕ) := Real.pi/m
structure MainRoot (m : ℕ) (q : ℂ) : Prop extends Block m q where
  exp : ∀ i : ℕ, q^i = Complex.exp (↑(2*(ang m*i))*Complex.I)
def delta (q : ℂ) := ‖q-1‖
def W (q : ℂ) (l : ℕ) := delta q * ‖c q l‖
namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma pos : 0 < ang m := div_pos Real.pi_pos (by exact_mod_cast H.odd.pos)
lemma end_ang : ang m*m = Real.pi := div_mul_cancel₀ _ (by exact_mod_cast H.odd.pos.ne')
lemma delta_pos : 0 < delta q := by
  apply norm_pos_iff.mpr
  apply sub_ne_zero.mpr
  simpa using H.prim.pow_ne_one_of_pos_of_lt (one_ne_zero : (1:ℕ) ≠ 0) (by have := H.big; omega)

lemma delta_upper : delta q*m ≤ 63/10 := by
  unfold delta
  have hh := H.exp 1
  rw [pow_one,Nat.cast_one,mul_one,mul_comm _ Complex.I] at hh
  rw [hh]
  have h : ‖Complex.exp (Complex.I * ↑(2*ang m)) - 1‖ ≤ ‖2*ang m‖ := Real.norm_exp_I_mul_ofReal_sub_one_le
  rw [Real.norm_eq_abs,abs_of_nonneg (by linarith [H.pos] : 0 ≤ 2*ang m)] at h
  have h' := mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) m)
  linarith [Real.pi_lt_d2,H.end_ang]

lemma sin_pos {i : ℕ} (hi : 0 < i) (him : i < m) : 0 < Real.sin (ang m*i) := by
  have := H.pos
  exact Real.sin_pos_of_pos_of_lt_pi (by positivity)
    (by rw [← H.end_ang]; gcongr)

lemma R_eval {i : ℕ} (hi : 0 < i) (him : i < m) :
    R q i = 1/2 - Complex.I * ↑(Real.cos (ang m*i)/(2*Real.sin (ang m*i))) := by
  have hs := H.sin_pos hi him
  have hn := sub_ne_zero.mpr (H.prim.pow_ne_one_of_pos_of_lt hi.ne' him)
  rw [R,div_eq_iff hn,H.exp,Complex.ofReal_mul,Complex.ofReal_ofNat,mul_assoc,
    two_mul,Complex.exp_add,← sq,Complex.exp_ofReal_mul_I]
  set y := ang m*i
  have h : (Real.cos y:ℂ)^2+(Real.sin y:ℂ)^2=1 := by exact_mod_cast Real.cos_sq_add_sin_sq y
  have eq : ((Real.cos y:ℂ)+Real.sin y*Complex.I)^2-1 =
      2*↑(Real.sin y)*Complex.I*(↑(Real.cos y)+↑(Real.sin y)*Complex.I) := by
    linear_combination h - (Real.sin y:ℂ)^2 * Complex.I_sq
  rw [eq,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_ofNat,sq,← mul_assoc]
  congr 1
  have hn' : (Real.sin y:ℂ) ≠ 0 := by exact_mod_cast hs.ne'
  field_simp
  linear_combination (Real.cos y:ℂ) * Complex.I_sq

lemma c_dir {i : ℕ} (hi : 2 ≤ i) (him : i < m) :
    c q i = Complex.I * ↑‖c q i‖ := by
  let a := ang m*(i:ℝ)
  let b := ang m*((i-1:ℕ):ℝ)
  have ha : 0 < Real.sin a := H.sin_pos (by omega) him
  have hb : 0 < Real.sin b := H.sin_pos (by omega) (by omega)
  have ht : a-b=ang m := by unfold a b; rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one]; ring
  have hs : 0 < Real.sin (a-b) := by
    rw [ht]
    simpa using H.sin_pos (i:=1) (by omega) (by omega)
  rw [Real.sin_sub] at hs
  let d := Real.cos b/(2*Real.sin b)-Real.cos a/(2*Real.sin a)
  have hd : 0 < d := by
    apply sub_pos.mpr
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    linarith
  have he : c q i = Complex.I*d := by
    rw [c,H.R_eval (by omega) him,H.R_eval (by omega) (by omega)]
    unfold d a b
    rw [Complex.ofReal_sub]
    ring
  rw [he,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hd]

lemma total : ∑ l ∈ Ico 2 m, W q l ≤ 2 := by
  have hm := H.big
  have hh := sum_Ico_sub (fun l => R q (l-1)) (by omega : 2 ≤ m)
  simp only [Nat.add_sub_cancel] at hh
  have he : ∑ l ∈ Ico 2 m, c q l = Complex.I * ↑(∑ l ∈ Ico 2 m, ‖c q l‖) := by
    rw [Complex.ofReal_sum,mul_sum]
    exact sum_congr rfl fun l hl => H.c_dir (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
  unfold c at he
  rw [hh] at he
  have hu := congrArg (‖·‖) he
  rw [norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hu
  have hn : ‖q^(m-1)-1‖ = delta q := by
    rw [← mul_one ‖_‖,← H.toBlock.unit,← norm_mul,sub_mul,one_mul,← pow_succ,
      Nat.sub_add_cancel H.odd.pos,H.prim.pow_eq_one,norm_sub_rev,delta]
  simp only [W,c,← mul_sum,← hu]
  apply le_trans (mul_le_mul_of_nonneg_left (norm_sub_le _ _) H.delta_pos.le)
  change delta q * (‖R q (m-1)‖+‖R q 1‖) ≤ 2
  rw [R,R,norm_div,norm_div,hn,pow_one,norm_pow,H.toBlock.unit,one_pow]
  change delta q*(1/delta q+1/delta q) ≤ 2
  have := H.delta_pos
  field_simp
  all_goals linarith
end MainRoot

namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma chord (i : ℕ) : ‖q^i-1‖ ≤ delta q*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    rw [show q^(i+1)-1=q^i*(q-1)+(q^i-1) by ring]
    apply (norm_add_le _ _).trans
    rw [norm_mul,norm_pow,H.toBlock.unit,one_pow,one_mul,Nat.cast_succ,mul_add,mul_one]
    unfold delta at *
    linarith

lemma reverse_chord {i : ℕ} (hi : i ≤ m) : ‖q^(m-i)-1‖ = ‖q^i-1‖ := by
  calc
    _ = ‖(q^(m-i)-1)*q^i‖ := by rw [norm_mul,norm_pow,H.toBlock.unit,one_pow,mul_one]
    _ = _ := by rw [sub_mul,one_mul,← pow_add,Nat.sub_add_cancel hi,H.prim.pow_eq_one,norm_sub_rev]

lemma weight_eq {i : ℕ} (hi : 2 ≤ i) (him : i < m) :
    W q i = delta q ^ 2 / (‖q^i-1‖*‖q^(i-1)-1‖) := by
  have he : c q i = q^(i-1)*(1-q)/((q^i-1)*(q^(i-1)-1)) := by
    have h1 := sub_ne_zero.mpr (H.prim.pow_ne_one_of_pos_of_lt (by omega) him)
    have h2 := sub_ne_zero.mpr (H.prim.pow_ne_one_of_pos_of_lt (by omega : i-1 ≠ 0) (by omega))
    rw [c,R,R]
    field_simp
    rw [show q^i = q^(i-1)*q by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ i)]]
    ring
  rw [W,he,norm_div,norm_mul,norm_mul,norm_pow,H.toBlock.unit,one_pow,one_mul,
    norm_sub_rev (1:ℂ) q,← mul_div_assoc,sq,delta]

lemma weight_lo {i : ℕ} (hi : 2 ≤ i) (him : i < m) :
    1 / ((i:ℝ)*(i-1)) ≤ W q i := by
  rw [H.weight_eq hi him]
  have h1 := norm_pos_iff.mpr (sub_ne_zero.mpr (H.prim.pow_ne_one_of_pos_of_lt (by omega) him))
  have h2 := norm_pos_iff.mpr (sub_ne_zero.mpr
    (H.prim.pow_ne_one_of_pos_of_lt (by omega : i-1 ≠ 0) (by omega)))
  have hh : (2:ℝ) ≤ i := by exact_mod_cast hi
  have hp : 0 < (i:ℝ)-1 := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  have he := mul_le_mul (H.chord i) (H.chord (i-1)) h2.le (h1.le.trans (H.chord i))
  rw [Nat.cast_sub (by omega : 1 ≤ i),Nat.cast_one] at he
  linarith

lemma weight_symm {i : ℕ} (hi : 2 ≤ i) (him : i < m) :
    W q (m+1-i) = W q i := by
  rw [H.weight_eq (by omega) (by omega : m+1-i < m),H.weight_eq hi him,
    show m+1-i-1=m-i by omega,show m+1-i=m-(i-1) by omega,H.reverse_chord (by omega),
    H.reverse_chord him.le,mul_comm ‖q^(i-1)-1‖]

lemma wpos (i : ℕ) : 0 ≤ W q i := mul_nonneg H.delta_pos.le (norm_nonneg _)
end MainRoot

def B (m l : ℕ) : ℝ := (if l=2 then 1/2 else 0)+(if l=m-1 then 1/2 else 0)
def loss (m : ℕ) (q : ℂ) (l : ℕ) := W q l*(‖G m q 2‖ - ‖G m q l‖)
def T (m : ℕ) (q : ℂ) := ∑ l ∈ Ico 2 m, (↑(W q l):ℂ)*Z m q l
namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma lob (l : ℕ) : 0 ≤ loss m q l := mul_nonneg (H.wpos _) (sub_nonneg.mpr (H.toBlock.g_le _))

lemma b_sum : ∑ l ∈ Ico 2 m, B m l = 1 := by
  have hm := H.big
  simp [B,sum_add_distrib,show 2 ≤ m-1 by omega,show 2 < m by omega,show m-1 < m by omega]
  all_goals norm_num

lemma b_le (l : ℕ) : B m l ≤ W q l ∧ (B m l:ℂ)*G m q l = (B m l:ℂ)*G m q 2 := by
  have hm := H.big
  have h := H.weight_lo (le_refl 2) (by omega)
  norm_num at h
  rw [one_div] at h
  by_cases hl : l=2
  · subst l
    simp [B,show 2 ≠ m-1 by omega,h]
  by_cases hl' : l=m-1
  · have hh := H.weight_symm (le_refl 2) (by omega)
    rw [show m+1-2=m-1 by omega] at hh
    subst l
    simp [B,hl,H.toBlock.g_two,hh,h]
  simp [B,hl,hl',H.wpos]

lemma mass :
    ‖G m q 2-2*G m q 0‖ + ∑ l ∈ Ico 2 m, loss m q l ≤ ‖T m q‖+‖G m q 2‖ := by
  let f (l : ℕ) : ℂ := ↑(W q l-B m l)*G m q l
  let r := ∑ l ∈ Ico 2 m, W q l
  have hr : r ≤ 2 := H.total
  have h : ‖∑ l ∈ Ico 2 m, f l‖ ≤ (r-1)*‖G m q 2‖ - ∑ l ∈ Ico 2 m, loss m q l := by
    have hu := norm_sum_le (Ico 2 m) f
    have eq (l : ℕ) : ‖f l‖ = (W q l-B m l)*‖G m q 2‖-loss m q l := by
      rw [show f l=↑(W q l-B m l)*G m q l from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (H.b_le l).1),loss]
      have h' := congrArg (‖·‖) (H.b_le l).2
      rw [norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
        abs_of_nonneg (by unfold B; split_ifs <;> norm_num)] at h'
      linarith
    simp_rw [eq] at hu
    rw [sum_sub_distrib,← sum_mul,sum_sub_distrib,H.b_sum] at hu
    exact hu
  have hh : G m q 2-2*G m q 0 = T m q - (∑ l ∈ Ico 2 m, f l) - ↑(2-r)*G m q 0 := by
    have eq (l : ℕ) : f l = (↑(W q l):ℂ)*G m q l - ↑(B m l)*G m q 2 := by
      unfold f
      rw [Complex.ofReal_sub,sub_mul,(H.b_le l).2]
    simp only [eq,T,Z,mul_sub,sum_sub_distrib,← sum_mul,← Complex.ofReal_sum,H.b_sum,
      Complex.ofReal_one,r,Complex.ofReal_sub,Complex.ofReal_ofNat]
    ring
  rw [hh]
  have h1 := norm_sub_le (T m q) (∑ l ∈ Ico 2 m, f l)
  have h2 := norm_sub_le (T m q - (∑ l ∈ Ico 2 m, f l)) ((↑(2-r):ℂ)*G m q 0)
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hr)] at h2
  linarith [mul_le_mul_of_nonneg_left (H.toBlock.g_le 0) (sub_nonneg.mpr hr)]

lemma saving (hz : G m q 0 = 0) :
    ‖G m q 2‖/2 ≤ ∑ l ∈ Ico 2 m, loss m q l := by
  have hm := H.big
  have h3 := H.weight_lo (i:=3) (by omega) (by omega)
  have h4 := H.weight_lo (i:=4) (by omega) (by omega)
  have e3 := H.weight_symm (i:=3) (by omega) (by omega)
  have e4 := H.weight_symm (i:=4) (by omega) (by omega)
  norm_num at h3 h4
  have a : G m q 3=0 := by simpa [hz] using H.toBlock.g_step 0
  have b : G m q 4=0 := by simpa [H.toBlock.g_first,hz] using H.toBlock.g_step 1
  have d : G m q (m+1-3)=0 := by
    have hh := H.toBlock.g_norm_step (m+1-3)
    rw [show m+1-3+3=m+1 by omega,H.toBlock.g_period,H.toBlock.g_first,hz,norm_zero] at hh
    exact norm_eq_zero.mp hh.symm
  have e : G m q (m+1-4)=0 := by
    have hh := H.toBlock.g_norm_step (m+1-4)
    rw [show m+1-4+3=m+0 by omega,H.toBlock.g_period,hz,norm_zero] at hh
    exact norm_eq_zero.mp hh.symm
  have hs : ({3,4,m+1-3,m+1-4} : Finset ℕ) ⊆ Ico 2 m := by
    intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rw [mem_Ico]; omega
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg hs (fun l _ _ => H.lob l))
  rw [sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_insert,mem_singleton]; omega),
      sum_insert (by simp only [mem_singleton]; omega),sum_singleton]
  simp only [loss,a,b,d,e,e3,e4,norm_zero,sub_zero]
  linarith [mul_le_mul_of_nonneg_right h3 (norm_nonneg (G m q 2)),
    mul_le_mul_of_nonneg_right h4 (norm_nonneg (G m q 2))]
end MainRoot

namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma full_upper : 2*‖S q m‖ ≤ 3*m := by
  have hh := congrArg (‖·‖) H.toBlock.weighted
  rw [norm_mul,norm_mul,norm_mul,Complex.norm_ofNat,Complex.norm_natCast,H.toBlock.unit,mul_one] at hh
  have h (i : ℕ) (hi : i ∈ range m) : ‖v q i*(3*(m:ℂ)-1-6*i)‖ ≤ 3*(m:ℝ) := by
    rw [norm_mul,H.toBlock.v_unit,one_mul,
      show 3*(m:ℂ)-1-6*i = ↑(3*(m:ℝ)-1-6*i) by push_cast; rfl,
      Complex.norm_real,Real.norm_eq_abs,abs_le]
    have hl : (i:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hi
    constructor <;> linarith [Nat.cast_nonneg (α:=ℝ) i]
  have hb := (norm_sum_le _ _).trans (sum_le_sum h)
  rw [sum_const,card_range,nsmul_eq_mul] at hb
  apply le_of_mul_le_mul_left _ (by exact_mod_cast H.odd.pos : 0 < (m:ℝ))
  linarith

lemma abs_T :
    ‖T m q‖ = delta q * ‖∑ l ∈ Ico 2 m, c q l*Z m q l‖ := by
  have he : Complex.I*T m q = ↑(delta q)*(∑ l ∈ Ico 2 m, c q l*Z m q l) := by
    rw [T,mul_sum,mul_sum]
    apply sum_congr rfl
    intro l hl
    have hc := H.c_dir (mem_Ico.mp hl).1 (mem_Ico.mp hl).2
    rw [W,Complex.ofReal_mul]
    conv_rhs => rw [hc]
    ring
  have hh := congrArg (‖·‖) he
  rw [norm_mul,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos H.delta_pos] at hh
  exact hh

lemma upper_T (hs : ‖S q m‖ ≤ 3) : 3*‖T m q‖ ≤ 63 := by
  have hh := H.toBlock.fourier
  let f := ∑ l ∈ Ico 2 m, c q l * Z m q l
  have he : 3*f = 2*m*q*S q m - (3*m - G m q 0) := by
    unfold f
    linear_combination -hh
  have hb := (norm_sub_le (2*m*q*S q m) (3*m-G m q 0))
  rw [← he,norm_mul,Complex.norm_ofNat,norm_mul,norm_mul,norm_mul,
    Complex.norm_ofNat,Complex.norm_natCast,H.toBlock.unit,mul_one] at hb
  have hc := norm_sub_le (3*m:ℂ) (G m q 0)
  rw [norm_mul,Complex.norm_ofNat,Complex.norm_natCast] at hc
  have hd : ‖G m q 0‖ ≤ (m:ℝ) := by
    unfold G
    apply (norm_sum_le _ _).trans
    simp [H.toBlock.v_unit]
  have he' : 3*‖f‖ ≤ 10*m := by nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  rw [H.abs_T]
  change 3*(delta q*‖f‖) ≤ 63
  linarith [mul_le_mul_of_nonneg_left he' H.delta_pos.le,H.delta_upper]

theorem full_lower : 3 < ‖S q m‖ := by
  by_contra! h
  have ht := H.upper_T h
  have hm : (512:ℝ) ≤ m := by exact_mod_cast H.big
  have hh := H.mass
  rcases H.toBlock.shape with ⟨hz,hd⟩|⟨j,hj,hj',he⟩
  · rw [hz,mul_zero,sub_zero] at hh
    have hl : 3*‖T m q‖ ≤ 567/10 := by
      have ha := H.toBlock.fourier
      rw [hz,sub_zero] at ha
      let f := ∑ l ∈ Ico 2 m, c q l * Z m q l
      have he : 3*f = 2*m*q*S q m - 3*m := by unfold f; linear_combination -ha
      have hb := norm_sub_le (2*m*q*S q m) (3*m:ℂ)
      rw [← he,norm_mul,Complex.norm_ofNat,norm_mul,norm_mul,norm_mul,
        Complex.norm_ofNat,Complex.norm_natCast,H.toBlock.unit,mul_one,norm_mul,
        Complex.norm_ofNat,Complex.norm_natCast] at hb
      have hc : 3*‖f‖ ≤ 9*m := by nlinarith
      rw [H.abs_T]
      change 3*(delta q*‖f‖) ≤ 567/10
      linarith [mul_le_mul_of_nonneg_left hc H.delta_pos.le,H.delta_upper]
    have hn : ‖G m q 2‖ ≤ 38 := by linarith [H.saving hz]
    nlinarith [H.toBlock.g_large hz hd,norm_nonneg (G m q 2)]
  · have re : (q^j).re ≤ 0 := by
      rw [H.exp,Complex.exp_ofReal_mul_I_re]
      have h1 : (m:ℝ) ≤ 4*j := by exact_mod_cast hj
      have h2 : 4*(j:ℝ) ≤ 3*m := by exact_mod_cast hj'
      apply Real.cos_nonpos_of_pi_div_two_le_of_le
      · linarith [mul_le_mul_of_nonneg_left h1 H.pos.le,H.end_ang]
      · linarith [mul_le_mul_of_nonneg_left h2 H.pos.le,H.end_ang]
    have hp : 2 ≤ ‖q^j-2‖ := by
      have ha := Complex.abs_re_le_norm (q^j-2)
      rw [Complex.sub_re,Complex.re_ofNat,abs_le] at ha
      linarith
    have hg : ‖G m q 0‖=‖G m q 2‖ := by rw [he,norm_mul,norm_pow,H.toBlock.unit,one_pow,one_mul]
    have h2 : 2*‖G m q 2‖ ≤ ‖G m q 2-2*G m q 0‖ := by
      conv_rhs => rw [he,← sub_mul,norm_mul,hg]
      exact mul_le_mul_of_nonneg_right hp (norm_nonneg _)
    have hl : 0 ≤ ∑ l ∈ Ico 2 m, loss m q l := sum_nonneg fun l _ => H.lob l
    have hn : ‖G m q 2‖ ≤ 21 := by linarith
    nlinarith [H.toBlock.g_size hg,norm_nonneg (G m q 2)]
end MainRoot

def r (q : ℂ) (i : ℕ) := ‖a q i‖
def d (q : ℂ) (i : ℕ) := (1-a q i)⁻¹

structure Arc (q : ℂ) (m : ℕ) : Prop where
  pos : 1 < m
  unit : ‖q‖ = 1
  close : ‖q-1‖ ≤ 1/40
  upper : ∀ i ≤ m, 0 ≤ (q^i).im
  mono : ∀ i ≤ m, (q^(i+1)).re ≤ (q^i).re

namespace Arc
variable {q : ℂ} {m : ℕ} (H : Arc q m)
include H

lemma r_eq (i : ℕ) : r q i = 2 + 2*(q^i).re := by
  unfold r a
  rw [norm_mul,H.unit,one_mul,norm_pow,← Complex.normSq_eq_norm_sq,
    Complex.normSq_add,Complex.normSq_one,Complex.normSq_eq_norm_sq,norm_pow,H.unit]
  rw [one_mul,Complex.conj_re]
  ring

lemma r_bounds (i : ℕ) : 0 ≤ r q i ∧ r q i ≤ 4 := by
  have hh := Complex.abs_re_le_norm (q^i)
  rw [norm_pow,H.unit,one_pow,abs_le] at hh
  rw [H.r_eq]
  constructor <;> linarith

lemma r_drop {i : ℕ} (hi : i < m) :
    r q (i+1) ≤ r q i ∧ r q i ≤ r q (i+1)+2*‖q-1‖ := by
  have hh := Complex.abs_re_le_norm (q^(i+1)-q^i)
  rw [show q^(i+1)-q^i=q^i*(q-1) by ring,norm_mul,norm_pow,H.unit,one_pow,one_mul,
      show q^i*(q-1)=q^(i+1)-q^i by ring,Complex.sub_re,abs_le] at hh
  rw [H.r_eq,H.r_eq]
  constructor <;> linarith [H.mono i hi.le]

lemma r_steep {i : ℕ} (hi : i < m) (hl : 4/5 ≤ r q i) (hu : r q i ≤ 6/5) :
    r q (i+1) + ‖q-1‖ ≤ r q i := by
  have hq : ‖q-1‖^2 = 2-2*q.re := by
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,H.unit]
    simp
    ring
  have hj : 0 ≤ q.im := by simpa using H.upper 1 H.pos.le
  have hj' : 9/10*‖q-1‖ ≤ q.im := by
    have hh := Complex.sq_norm q
    rw [H.unit,Complex.normSq_apply] at hh
    have hr : 99/100 ≤ q.re := by nlinarith [H.close,norm_nonneg (q-1)]
    have hr' : q.re ≤ 1 := by nlinarith
    nlinarith [mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr'),norm_nonneg (q-1)]
  rw [H.r_eq] at hl hu
  have hk : 7/10 ≤ (q^i).im := by
    have hh := Complex.sq_norm (q^i)
    rw [norm_pow,H.unit,one_pow,Complex.normSq_apply] at hh
    have hx : -(3/5) ≤ (q^i).re := by linarith
    have hy : (q^i).re ≤ 0 := by linarith
    nlinarith [H.upper i hi.le]
  have hh := mul_le_mul hk hj' (by positivity) (by positivity)
  have hm' : 0 ≤ 1-q.re := by nlinarith
  have hz : -1 ≤ (q^i).re := by linarith
  rw [H.r_eq,H.r_eq,pow_succ,Complex.mul_re]
  nlinarith [mul_le_mul_of_nonneg_right hz hm',H.close,norm_nonneg (q-1)]

lemma a_eq (i : ℕ) : a q i = (r q i : ℂ) * q^(i+1) := by
  have h : q^i * (starRingEnd ℂ) (q^i) = 1 := by
    rw [Complex.mul_conj,Complex.normSq_eq_norm_sq,norm_pow,H.unit]; simp
  rw [H.r_eq]
  unfold a
  push_cast
  have hx := Complex.add_conj (q^i)
  push_cast at hx
  rw [pow_succ]
  linear_combination q*(q^i)*hx - q*h

lemma denom {i : ℕ} (hi : i ≤ m) : 1 + 2*r q i ≤ ‖1-a q i‖^2 := by
  have h : (a q i).re ≤ r q i * (q^i).re := by
    conv_lhs => rw [H.a_eq,Complex.re_ofReal_mul]
    exact mul_le_mul_of_nonneg_left (H.mono i (by omega)) (H.r_bounds i).1
  rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_one,one_mul,
    Complex.conj_re,Complex.normSq_eq_norm_sq]
  change 1 + 2*r q i ≤ 1 + (r q i)^2 - 2*(a q i).re
  have hh := congrArg (fun x => r q i*x) (H.r_eq i)
  linarith

lemma den_ne {i : ℕ} (hi : i ≤ m) : 1-a q i ≠ 0 := by
  intro he
  have hh := H.denom hi
  rw [he,norm_zero] at hh
  linarith [(H.r_bounds i).1]

lemma d_lower {i : ℕ} (hi : i ≤ m) : 1 ≤ ‖d q i‖ * (1+r q i) := by
  have h : ‖1-a q i‖ ≤ 1+r q i := by simpa [r] using norm_sub_le (1:ℂ) (a q i)
  unfold d
  rw [norm_inv,le_inv_mul_iff₀ (norm_pos_iff.mpr (H.den_ne hi))]
  simpa using h

lemma d_diff {i : ℕ} (hi : i < m) : ‖d q (i+1)-d q i‖ ≤ ‖q-1‖ := by
  have e (k : ℕ) : ‖1+q^k‖^2 = r q k := by simp [r,a,H.unit]
  have h : ‖1+q^i‖+‖1+q^(i+1)‖ ≤ ‖1-a q (i+1)‖ * ‖1-a q i‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    have h₀ := H.denom hi.le
    have h₁ := H.denom (show i+1 ≤ m by omega)
    have h₂ := mul_le_mul h₁ h₀ (by linarith [(H.r_bounds i).1]) (by positivity)
    nlinarith [sq_nonneg (‖1+q^i‖-‖1+q^(i+1)‖),e i,e (i+1),
      mul_nonneg (H.r_bounds i).1 (H.r_bounds (i+1)).1]
  unfold d
  rw [inv_sub_inv (H.den_ne (show i+1 ≤ m by omega)) (H.den_ne hi.le), norm_div,norm_mul,
    div_le_iff₀ (mul_pos (norm_pos_iff.mpr (H.den_ne hi)) (norm_pos_iff.mpr (H.den_ne hi.le)))]
  have he : 1-a q i - (1-a q (i+1)) =
      q * (q^i * (q-1)) * ((1+q^i)+(1+q^(i+1))) := by unfold a; ring
  rw [he,norm_mul,norm_mul,norm_mul,norm_pow,H.unit,one_pow,one_mul,one_mul]
  exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans h) (norm_nonneg _)
end Arc


def E (q : ℂ) (i : ℕ) := S q i + d q i*w q i
def U (x : ℝ) := 1/5 + max 0 (6/5-x)
def V (x : ℝ) := 1/5 + max 0 (x-4/5)

namespace Arc
variable {q : ℂ} {m : ℕ} (H : Arc q m)
include H

lemma E_succ {i : ℕ} (hi : i < m) : E q (i+1) = S q i + d q (i+1)*w q i := by
  unfold E d
  rw [S_step,w_step]
  field_simp [H.den_ne hi]
  ring

lemma E_diff {i : ℕ} (hi : i < m) :
    ‖E q (i+1)-E q i‖ ≤ ‖q-1‖ * ‖w q i‖ := by
  rw [H.E_succ hi,E,add_sub_add_left_eq_sub, ← sub_mul,norm_mul]
  exact mul_le_mul_of_nonneg_right (H.d_diff hi) (norm_nonneg _)

lemma front_step {i : ℕ} (hi : i < m) (hr : 1 ≤ r q (i+1)) :
    U (r q i) + ‖q-1‖ ≤ U (r q (i+1))*r q (i+1) := by
  obtain ⟨hl,hu⟩ := H.r_drop hi
  have hh : U (r q i) ≤ U (r q (i+1)) := by unfold U; gcongr
  have hp : 1/5 ≤ U (r q (i+1)) := le_add_of_nonneg_right (le_max_left _ _)
  have hc := H.close
  by_cases hx : 23/20 ≤ r q (i+1)
  · nlinarith
  · have hs := H.r_steep hi (by linarith) (by linarith)
    have h0 := mul_le_mul_of_nonneg_left hr (show 0 ≤ U (r q (i+1)) by linarith)
    apply le_trans _ (show U (r q (i+1)) ≤ _ by simpa using h0)
    unfold U
    rw [max_eq_right (by linarith : 0 ≤ 6/5-r q i),
      max_eq_right (by linarith : 0 ≤ 6/5-r q (i+1))]
    linarith

lemma front {i : ℕ} (hi : i < m) (hp : 0 < i) (hr : 1 ≤ r q i) :
    ‖E q i‖ < U (r q i)*‖w q i‖ := by
  change 1 ≤ i at hp
  induction i, hp using Nat.le_induction with
  | base =>
    have h0 : r q 0 = 4 := by rw [H.r_eq]; norm_num
    have h1 : 3 ≤ r q 1 := by linarith [H.close,(H.r_drop (show 0 < m by omega)).2]
    have hd : ‖d q 1‖ < 3/5 := by
      have hh := H.denom (show 1 ≤ m by omega)
      have h : 2 ≤ ‖1-a q 1‖ := by nlinarith [norm_nonneg (1-a q 1)]
      rw [d,norm_inv,inv_lt_iff_one_lt_mul₀ (by linarith)]
      linarith
    have he : E q 1 = d q 1 := by simpa [S,w_zero] using H.E_succ (show 0 < m by omega)
    rw [he,show w q 1 = a q 1 by simpa [w_zero] using w_step q 0]
    change _ < U (r q 1)*r q 1
    unfold U
    rw [max_eq_left (by linarith : 6/5-r q 1 ≤ 0)]
    linarith
  | succ i hp ih =>
    have h := ih (by omega) (hr.trans (H.r_drop (by omega : i < m)).1)
    have h' := H.E_diff (by omega : i < m)
    have h'' := mul_le_mul_of_nonneg_right (H.front_step (by omega : i < m) hr)
      (norm_nonneg (w q i))
    rw [w_step,norm_mul,mul_comm ‖w q i‖]
    change _ < U (r q (i+1))*(r q (i+1)*‖w q i‖)
    linarith [norm_sub_norm_le (E q (i+1)) (E q i)]
end Arc


namespace Arc
variable {q : ℂ} {m : ℕ} (H : Arc q m)
include H

lemma backward_step {i : ℕ} (hi : i < m) (hr : r q i ≤ 1) :
    (V (r q (i+1)) + ‖q-1‖) * r q i ≤ V (r q i) := by
  obtain ⟨hl,hu⟩ := H.r_drop hi
  have hc := H.close
  have hx := (H.r_bounds i).1
  have hp : 1/5 ≤ V (r q i) := le_add_of_nonneg_right (le_max_left _ _)
  · have hh : V (r q (i+1)) ≤ V (r q i) := by unfold V; gcongr
    have hv : 1/5 ≤ V (r q (i+1)) := le_add_of_nonneg_right (le_max_left _ _)
    by_cases h : r q i ≤ 17/20
    · nlinarith [mul_le_mul_of_nonneg_right hc hx]
    · have h' := H.r_steep hi (by linarith) (by linarith)
      have hh' : V (r q (i+1))+‖q-1‖ ≤ V (r q i) := by
        unfold V
        rw [max_eq_right (by linarith : 0 ≤ r q (i+1)-4/5),
          max_eq_right (by linarith : 0 ≤ r q i-4/5)]
        linarith
      nlinarith [norm_nonneg (q-1)]

lemma backward (hbase : ‖E q m‖ < 1/5*‖w q (m-1)‖) {i : ℕ} (hi : i ≤ m) (hp : 0 < i) (hr : r q i ≤ 1) :
    ‖E q i‖ < V (r q i)*‖w q (i-1)‖ := by
  induction hi using Nat.decreasingInduction with
  | self =>
    exact hbase.trans_le (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (le_max_left _ _)) (norm_nonneg _))
  | of_succ i hi ih =>
    have hh := ih (by omega) ((H.r_drop hi).1.trans hr)
    rw [Nat.add_sub_cancel] at hh
    have he := H.E_diff hi
    have h1 := norm_sub_norm_le (E q i) (E q (i+1))
    rw [norm_sub_rev] at h1
    have h2 := mul_le_mul_of_nonneg_right (H.backward_step hi hr) (norm_nonneg (w q (i-1)))
    have hw : ‖w q i‖ = ‖w q (i-1)‖ * r q i := by
      have h := w_step q (i-1)
      rw [Nat.sub_add_cancel hp] at h
      rw [h,norm_mul,r]
    rw [hw] at hh he
    linarith

theorem nonzero (hbase : ‖E q m‖ < 1/5*‖w q (m-1)‖) {t : ℕ} (ht : 0 < t) (htm : t < m) : S q t ≠ 0 := by
  intro hz
  by_cases h : 1 ≤ r q t
  · have hh := H.front htm ht h
    rw [E,hz,zero_add,norm_mul] at hh
    have hlt := lt_of_mul_lt_mul_right hh (norm_nonneg _)
    have hl := H.d_lower htm.le
    have h4 := (H.r_bounds t).2
    have hb : U (r q t) * (1+r q t) ≤ 1 := by
      unfold U
      rcases le_total (6/5-r q t) 0 with he|he
      · rw [max_eq_left he]; linarith
      · rw [max_eq_right he]; nlinarith
    exact (not_lt_of_ge hb) (hl.trans_lt
      (mul_lt_mul_of_pos_right hlt (by linarith)))
  · have hr := (H.r_drop htm).1.trans (le_of_not_ge h)
    have hh := H.backward hbase (show t+1 ≤ m by omega) (by omega) hr
    rw [H.E_succ htm,hz,zero_add,norm_mul,Nat.add_sub_cancel] at hh
    have hlt := lt_of_mul_lt_mul_right hh (norm_nonneg _)
    have hl := H.d_lower (show t+1 ≤ m by omega)
    have hv : V (r q (t+1)) ≤ 2/5 := by
        unfold V
        have := max_le (by norm_num : (0:ℝ) ≤ 1/5)
          (by linarith : r q (t+1)-4/5 ≤ 1/5)
        linarith
    nlinarith [norm_nonneg (d q (t+1))]
end Arc

lemma main_root {m : ℕ} (hm : Odd m) (hb : 512 ≤ m) : ∃ q, MainRoot m q := by
  let q := Complex.exp (↑(2*ang m)*Complex.I)
  refine ⟨q,⟨hm,?_,hb⟩,?_⟩
  · have he : (↑(2*ang m)*Complex.I) = 2*↑Real.pi*Complex.I/(m:ℂ) := by
      unfold ang
      push_cast
      field_simp
    unfold q
    rw [he]
    exact Complex.isPrimitiveRoot_exp _ hm.pos.ne'
  · intro i
    unfold q
    rw [← Complex.exp_nat_mul]
    push_cast
    congr 1
    ring

namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma mirror {j : ℕ} (hj : j ≤ m) : (q^(m-j)).re = (q^j).re := by
  have he : q^(m-j) = (starRingEnd ℂ) (q^j) := by
    apply mul_right_cancel₀ (pow_ne_zero j H.toBlock.nz)
    rw [← pow_add,Nat.sub_add_cancel hj,H.prim.pow_eq_one,← Complex.normSq_eq_conj_mul_self,
      Complex.normSq_eq_norm_sq,norm_pow,H.toBlock.unit,one_pow]
    simp
  rw [he,Complex.conj_re]

lemma arc {h : ℕ} (hm : m = 2*h+1) : Arc q h := by
  have hb := H.big
  have ht := H.pos
  have ang_le (i : ℕ) (hi : i ≤ h) : 2*(ang m*i) ≤ Real.pi := by
    have hu : 2*(i:ℝ) ≤ m := by exact_mod_cast (show 2*i ≤ m by omega)
    linarith [H.end_ang,mul_le_mul_of_nonneg_left hu ht.le]
  refine ⟨by omega,H.toBlock.unit,?_,?_,?_⟩
  · change delta q ≤ 1/40
    nlinarith [H.delta_upper,show (512:ℝ) ≤ m by exact_mod_cast hb,H.delta_pos]
  · intro i hi
    rw [H.exp,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (ang_le i hi)
  · intro i hi
    by_cases he : i=h
    · simpa only [show m-i=i+1 by omega] using (H.mirror (show i ≤ m by omega)).le
    rw [H.exp,H.exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (ang_le _ (by omega)) (by gcongr;omega)

lemma w_last : ‖w q (m-1)‖ = 1 := by
  have hm := H.odd.pos
  have hw : w q m = 4 := by
    unfold w a
    rw [prod_mul_distrib,prod_const,Nat.card_Icc,show m+1-1=m by omega,
      H.prim.pow_eq_one,one_mul,prod_pow]
    have h := plus_product H.odd H.prim 1
    simp only [one_mul,one_pow] at h
    rw [h]; norm_num
  have h := w_step q (m-1)
  rw [Nat.sub_add_cancel hm,hw,a,H.prim.pow_eq_one] at h
  have he := congrArg (‖·‖) h
  rw [norm_mul,norm_mul,H.toBlock.unit] at he
  norm_num at he
  linarith

lemma w_mirror {i : ℕ} (hi : i < m) : ‖w q (m-1-i)‖*‖w q i‖ = 1 := by
  obtain ⟨h,hh⟩ := H.odd
  have hc := H.arc hh
  induction i with
  | zero => simp [w_zero,H.w_last]
  | succ i ih =>
    have he := ih (by omega)
    rw [show m-1-i=m-1-(i+1)+1 by omega,w_step,norm_mul] at he
    have h1 : ‖a q (m-1-(i+1)+1)‖ = ‖a q (i+1)‖ := by
      change r _ _ = r _ _
      rw [hc.r_eq,hc.r_eq,show m-1-(i+1)+1=m-(i+1) by omega,H.mirror hi.le]
    rw [w_step q i,norm_mul]
    rw [h1] at he
    linear_combination he

lemma w_mid {h : ℕ} (hm : m = 2*h+1) : ‖w q h‖ = 1 := by
  have hh := H.w_mirror (show h < m by omega)
  rw [show m-1-h=h by omega] at hh
  nlinarith [norm_nonneg (w q h)]

lemma near_mid {h : ℕ} (hm : m = 2*h+1) : r q h * (m:ℝ)^2 ≤ 10 := by
  let u := Complex.exp (↑(ang m)*Complex.I)
  have he : 2*(ang m*h)=Real.pi-ang m := by
    have hv : (m:ℝ) = 2*h+1 := by exact_mod_cast hm
    have hh := H.end_ang
    rw [hv] at hh
    linarith
  have hu : ‖u-1‖ ≤ ang m := by
    unfold u
    rw [mul_comm]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs,abs_of_pos H.pos]
  have hs : r q h = ‖u-1‖^2 := by
    have h1 : ‖u‖=1 := Complex.norm_exp_ofReal_mul_I _
    rw [(H.arc hm).r_eq,H.exp,Complex.exp_ofReal_mul_I_re,he,Real.cos_pi_sub,
      ← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,h1]
    simp [u,Complex.exp_ofReal_mul_I_re]
    ring
  rw [hs,← mul_pow]
  have hh := mul_le_mul_of_nonneg_right hu (Nat.cast_nonneg (α:=ℝ) m)
  rw [H.end_ang] at hh
  nlinarith [Real.pi_lt_d2,show 0 ≤ ‖u-1‖*(m:ℝ) by positivity]

lemma penultimate {h : ℕ} (hm : m = 2*h+1) : 50*m ≤ ‖w q (h-1)‖ := by
  have hb := H.big
  have hw := w_step q (h-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ h)] at hw
  have he : 1 = ‖w q (h-1)‖*r q h := by rw [← H.w_mid hm,hw,norm_mul,r]
  have hb' := mul_le_mul_of_nonneg_left (H.near_mid hm) (norm_nonneg (w q (h-1)))
  rw [← mul_assoc,← he,one_mul] at hb'
  nlinarith [show (512:ℝ) ≤ m by exact_mod_cast hb]
end MainRoot

namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma front_rows {h i : ℕ} (hm : m = 2*h+1) (hi : 1 ≤ i) (hit : i ≤ h)
    (hr : 1 ≤ r q i) :
    min (3/2*(i:ℝ)*(i+1)) (4*m) ≤ ‖w q i‖ := by
  have hc := H.arc hm
  have hb : (512:ℝ) ≤ m := by exact_mod_cast H.big
  have first {j : ℕ} (hj : 8*(j:ℝ) ≤ m) : 3 ≤ r q j := by
    have hu := H.chord j
    have h1 : ‖q^j-1‖ ≤ 1 := by
      linarith [mul_le_mul_of_nonneg_left hj H.delta_pos.le,H.delta_upper]
    have h2 : ‖q^j-1‖^2 ≤ 1 := by nlinarith [norm_nonneg (q^j-1)]
    rw [← Complex.normSq_eq_norm_sq,Complex.normSq_sub,Complex.normSq_eq_norm_sq,norm_pow,
      H.toBlock.unit,one_pow,Complex.normSq_one,map_one,mul_one] at h2
    rw [hc.r_eq]; linarith
  induction i, hi using Nat.le_induction with
  | base =>
    have h1 := first (j:=1) (by push_cast; linarith)
    apply le_trans (min_le_left _ _)
    rw [show w q 1 = a q 1 by simpa [w_zero] using w_step q 0]
    change 3/2*((1:ℕ):ℝ)*(((1:ℕ):ℝ)+1) ≤ r q 1
    push_cast; linarith
  | succ i hi ih =>
    have hl := ih (by omega) (hr.trans (hc.r_drop (by omega : i < h)).1)
    rw [w_step,norm_mul]
    change _ ≤ ‖w q i‖*r q (i+1)
    have hw := le_mul_of_one_le_right (norm_nonneg (w q i)) hr
    rcases le_total (4*(m:ℝ)) (3/2*(i:ℝ)*(i+1)) with he|he
    · rw [min_eq_right he] at hl
      exact (min_le_right _ _).trans (hl.trans hw)
    rw [min_eq_left he] at hl
    have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi
    have hj : 8*((i+1:ℕ):ℝ) ≤ m := by
      push_cast
      by_contra! h
      have : (63:ℝ) < i := by linarith
      nlinarith
    have hu := mul_le_mul_of_nonneg_left (first hj) (norm_nonneg (w q i))
    apply le_trans (min_le_left _ _)
    push_cast
    nlinarith

lemma row_size {h i : ℕ} (hm : m = 2*h+1) (hi : 1 ≤ i) (hit : i < h) :
    min (3/2*(i:ℝ)*(i+1)) (4*m) ≤ ‖w q i‖ := by
  rcases le_total 1 (r q i) with hr|hr
  · exact H.front_rows hm hi hit.le hr
  have hh (j : ℕ) (hl : i ≤ j) (hu : j ≤ h) :
      r q j ≤ 1 ∧ ‖w q j‖ ≤ ‖w q i‖ := by
    induction j,hl using Nat.le_induction with
    | base => exact ⟨hr,le_rfl⟩
    | succ j _ ih =>
      have ⟨ha,hb⟩ := ih (by omega)
      have hd := ((H.arc hm).r_drop (by omega : j < h)).1.trans ha
      rw [w_step,norm_mul]
      exact ⟨hd,(mul_le_of_le_one_right (norm_nonneg _) hd).trans hb⟩
  apply le_trans (min_le_right _ _)
  have he := (hh (h-1) (by omega) (by omega)).2
  linarith [H.penultimate hm,Nat.cast_nonneg (α:=ℝ) m]

lemma inv_bound {h i : ℕ} (hm : m = 2*h+1) (hi : 1 ≤ i) (hit : i < h) :
    ‖w q (m-1-i)‖ ≤ 2/3*(1/(i:ℝ)-1/((i:ℝ)+1)) + 1/(4*(m:ℝ)) := by
  have hi' : 0 < (i:ℝ) := by exact_mod_cast hi
  have hm' : 0 < (m:ℝ) := by exact_mod_cast H.odd.pos
  have he := H.w_mirror (show i < m by omega)
  have hw := H.row_size hm hi hit
  have hw' : 0 < ‖w q i‖ := lt_of_lt_of_le (by positivity) hw
  have he' : (2:ℝ)/3*(1/i-1/(i+1))=1/(3/2*(i:ℝ)*(i+1)) := by field_simp;ring
  rw [he']
  apply le_of_mul_le_mul_right _ hw'
  rw [he]
  rcases min_le_iff.mp hw with hh|hh
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) hw'.le)
    rw [one_div,le_inv_mul_iff₀ (by positivity)]
    simpa using hh
  · apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) hw'.le)
    rw [one_div,le_inv_mul_iff₀ (by positivity)]
    simpa using hh
end MainRoot

namespace MainRoot
variable {m : ℕ} {q : ℂ} (H : MainRoot m q)
include H

lemma tail {h : ℕ} (hm : m = 2*h+1) :
    ∑ i ∈ Ico h m, ‖w q i‖ ≤ 3 := by
  have hb := H.big
  have hh : 1 ≤ h := by omega
  have hs := sum_le_sum (s:=Ico 1 h)
    (fun i hi => H.inv_bound hm (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have he := sum_Ico_reflect (fun j => ‖w q j‖) 1 (m:=h) (n:=m-1) (by omega)
  rw [show m-1+1-h=h+1 by omega,show m-1+1-1=m-1 by omega] at he
  rw [he,sum_add_distrib,← mul_sum,sum_const,Nat.card_Ico,nsmul_eq_mul] at hs
  have ht : ∑ i ∈ Ico 1 h, (1/(i:ℝ)-1/((i:ℝ)+1)) = 1-1/(h:ℝ) := by
    have hu := sum_Ico_sub (fun i => 1/(i:ℝ)) hh
    push_cast at hu
    rw [sum_sub_distrib] at hu ⊢
    linarith
  rw [ht,Nat.cast_sub hh,Nat.cast_one] at hs
  have hm' : (0:ℝ) < m := by exact_mod_cast H.odd.pos
  have hl : ((h:ℝ)-1)*(1/(4*m)) ≤ 1/4 := by
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith [show (h:ℝ) ≤ m by exact_mod_cast (show h ≤ m by omega)]
  rw [sum_eq_sum_Ico_succ_bot (by omega : h < m),H.w_mid hm]
  have hu := sum_Ico_succ_top (show h+1 ≤ m-1 by omega) (fun j => ‖w q j‖)
  rw [Nat.sub_add_cancel H.odd.pos,H.w_last] at hu
  rw [hu]
  linarith [show (0:ℝ) ≤ 1/h by positivity]

lemma after_half {h t : ℕ} (hm : m = 2*h+1) (ht : h ≤ t) (hu : t ≤ m) :
    ‖S q m-S q t‖ ≤ 3 := by
  unfold S
  rw [← sum_Ico_eq_sub _ hu]
  apply le_trans (norm_sum_le _ _)
  apply le_trans _ (H.tail hm)
  exact sum_le_sum_of_subset_of_nonneg (Ico_subset_Ico ht le_rfl) (fun i _ _ => norm_nonneg _)

lemma middle_bound {h : ℕ} (hm : m = 2*h+1) : ‖E q h‖ < 1/5*‖w q (h-1)‖ := by
  have ha := H.arc hm
  have hd : ‖d q h‖ ≤ 1 := by
    have he := ha.denom (le_refl h)
    have h1 : 1 ≤ ‖1-a q h‖ := by nlinarith [(ha.r_bounds h).1,norm_nonneg (1-a q h)]
    rw [d,norm_inv]
    exact inv_le_one_of_one_le₀ h1
  unfold E
  apply lt_of_le_of_lt (norm_add_le _ _)
  rw [norm_mul,H.w_mid hm,mul_one]
  have hs := H.after_half hm (le_refl h) (by omega)
  rw [norm_sub_rev] at hs
  linarith [norm_sub_norm_le (S q h) (S q m),H.penultimate hm,H.full_upper,
    show (512:ℝ) ≤ m by exact_mod_cast H.big]

theorem nonzero {t : ℕ} (ht : 0 < t) (hu : t ≤ m) : S q t ≠ 0 := by
  obtain ⟨h,hh⟩ := H.odd
  rcases lt_or_ge t h with hl|hl
  · exact (H.arc hh).nonzero (H.middle_bound hh) ht hl
  intro hz
  have hs := H.after_half hh hl hu
  rw [hz,sub_zero] at hs
  exact H.full_lower.not_ge hs
end MainRoot

open Polynomial

def rows (p b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, x, y, s =>
    let z := x*b%p
    let y' := y*b*(1+z)^2%p
    let s' := (s+y)%p
    (s' != 0) && ((n == 0 || z != 1) && rows p b n z y' s')

def check (m p b : ℕ) : Bool :=
  decide ((2 ≤ p ∧ p < 14400 ∧ ∀ d : Fin 120, 2 ≤ d.val → d.val*d.val ≤ p → ¬ d.val ∣ p) ∧ m < p ∧ b^m%p = 1) && rows p b m 1 1 0

def term (p b i : ℕ) : ZMod p :=
  ∏ j ∈ Icc 1 i, (b:ZMod p)*(1+(b:ZMod p)^j)^2

lemma rows_valid {p b : ℕ} [Fact p.Prime] {n i x y s : ℕ}
    (h : rows p b n x y s = true)
    (hx : (x:ZMod p) = (b:ZMod p)^i)
    (hy : (y:ZMod p) = term p b i)
    (hs : (s:ZMod p) = ∑ j ∈ range i, term p b j)
    (t : ℕ) (hl : i < t) (hu : t ≤ i+n) :
    (∑ j ∈ range t, term p b j) ≠ 0 := by
  induction n generalizing i x y s with
  | zero => omega
  | succ n ih =>
    rw [rows] at h
    obtain ⟨hn,hh⟩ := Bool.and_eq_true_iff.mp h
    have hs' : (((s+y)%p:ℕ):ZMod p) = ∑ j ∈ range (i+1), term p b j := by
      rw [ZMod.natCast_mod,Nat.cast_add,hs,hy,sum_range_succ]
    by_cases ht : t = i+1
    · rw [ht,← hs']
      intro hz
      have hzero := (ZMod.natCast_eq_zero_iff _ _).mp hz
      have he := Nat.eq_zero_of_dvd_of_lt hzero (Nat.mod_lt _ (Fact.out : p.Prime).pos)
      exact (bne_iff_ne.mp hn) he
    have hx' : ((x*b%p:ℕ):ZMod p) = (b:ZMod p)^(i+1) := by
      rw [ZMod.natCast_mod,Nat.cast_mul,hx,pow_succ]
    apply ih (Bool.and_eq_true_iff.mp hh).2 hx' _ hs' (by omega) (by omega)
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,hy,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one,hx']
    unfold term
    rw [prod_Icc_succ_top (show 1 ≤ i+1 by omega),mul_assoc]

lemma order_valid {p b : ℕ} [Fact p.Prime] {n i x y s : ℕ}
    (h : rows p b n x y s = true)
    (hx : (x:ZMod p) = (b:ZMod p)^i)
    (t : ℕ) (hl : i < t) (hu : t < i+n) :
    (b:ZMod p)^t ≠ 1 := by
  induction n generalizing i x y s with
  | zero => omega
  | succ n ih =>
    rw [rows] at h
    obtain ⟨hn,hh⟩ := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).2
    have hx' : ((x*b%p:ℕ):ZMod p) = (b:ZMod p)^(i+1) := by
      rw [ZMod.natCast_mod,Nat.cast_mul,hx,pow_succ]
    by_cases ht : t = i+1
    · rw [ht,← hx']
      intro he
      have hh' := congrArg ZMod.val he
      rw [ZMod.val_natCast,Nat.mod_mod,ZMod.val_one] at hh'
      simp [show n ≠ 0 by omega,hh'] at hn
    exact ih hh hx' (by omega) (by omega)

theorem check_valid {m p b : ℕ} (hm : 0 < m) (h : check m p b = true)
    {t : ℕ} (ht : 0 < t) (hu : t ≤ m) :
    ¬cyclotomic m ℤ ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) := by
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hl,hb⟩ := of_decide_eq_true hc
  have hprime : p.Prime := by
    refine Nat.prime_def_le_sqrt.mpr ⟨hp.1,?_⟩
    intro d hd hu
    have hu' : d < 120 := by
      have hh := Nat.sqrt_le' p
      nlinarith [hp.2.1]
    exact hp.2.2 ⟨d,hu'⟩ hd (show d*d ≤ p by nlinarith [Nat.sqrt_le' p])
  let : Fact p.Prime := ⟨hprime⟩
  let : NeZero ((m:ℕ):ZMod p) := ⟨fun hz => by
    have := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) this)⟩
  have hr : IsPrimitiveRoot (b:ZMod p) m := by
    apply IsPrimitiveRoot.mk_of_lt _ (by omega)
    · rw [← Nat.cast_pow,← ZMod.natCast_mod,hb,Nat.cast_one]
    · intro l h1 h2
      exact order_valid (i:=0) hs (by simp) l h1 (by omega)
  intro hd
  have hd' := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hd
  rw [map_cyclotomic_int] at hd'
  have hz := (isRoot_cyclotomic_iff.mpr hr).dvd hd'
  have hh := rows_valid (p := p) (b := b) (i := 0) hs (by simp) (by simp [term])
    (by simp) t ht (by omega)
  apply hh
  simpa [Polynomial.IsRoot,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_add,eval_prod,eval_finsetSum,term] using hz

-- The bound p < 120² lets the kernel check primality using divisors below 120.
-- Each line supplies a prime and an element of exact order m.
-- The kernel checks all initial sums through m at once.
set_option maxHeartbeats 9000000 in
set_option maxRecDepth 8192 in
theorem finite_table (m : ℕ) (hm : Odd m) (hl : m < 512) :
    ∃ p b : ℕ, check m p b = true := by
  obtain ⟨h,rfl⟩ := hm
  have hu : h < 256 := by omega
  interval_cases h
  · exact ⟨2,1,by decide +kernel⟩
  · exact ⟨7,2,by decide +kernel⟩
  · exact ⟨11,3,by decide +kernel⟩
  · exact ⟨29,16,by decide +kernel⟩
  · exact ⟨19,4,by decide +kernel⟩
  · exact ⟨23,2,by decide +kernel⟩
  · exact ⟨53,13,by decide +kernel⟩
  · exact ⟨31,7,by decide +kernel⟩
  · exact ⟨103,8,by decide +kernel⟩
  · exact ⟨191,5,by decide +kernel⟩
  · exact ⟨43,14,by decide +kernel⟩
  · exact ⟨47,6,by decide +kernel⟩
  · exact ⟨101,5,by decide +kernel⟩
  · exact ⟨109,3,by decide +kernel⟩
  · exact ⟨59,3,by decide +kernel⟩
  · exact ⟨311,7,by decide +kernel⟩
  · exact ⟨67,4,by decide +kernel⟩
  · exact ⟨71,6,by decide +kernel⟩
  · exact ⟨149,6,by decide +kernel⟩
  · exact ⟨79,2,by decide +kernel⟩
  · exact ⟨83,3,by decide +kernel⟩
  · exact ⟨173,6,by decide +kernel⟩
  · exact ⟨181,3,by decide +kernel⟩
  · exact ⟨283,4,by decide +kernel⟩
  · exact ⟨197,16,by decide +kernel⟩
  · exact ⟨103,2,by decide +kernel⟩
  · exact ⟨107,3,by decide +kernel⟩
  · exact ⟨331,22,by decide +kernel⟩
  · exact ⟨229,3,by decide +kernel⟩
  · exact ⟨709,20,by decide +kernel⟩
  · exact ⟨367,7,by decide +kernel⟩
  · exact ⟨127,9,by decide +kernel⟩
  · exact ⟨131,4,by decide +kernel⟩
  · exact ⟨269,14,by decide +kernel⟩
  · exact ⟨139,4,by decide +kernel⟩
  · exact ⟨569,18,by decide +kernel⟩
  · exact ⟨293,16,by decide +kernel⟩
  · exact ⟨151,5,by decide +kernel⟩
  · exact ⟨463,18,by decide +kernel⟩
  · exact ⟨317,15,by decide +kernel⟩
  · exact ⟨163,4,by decide +kernel⟩
  · exact ⟨167,2,by decide +kernel⟩
  · exact ⟨1021,12,by decide +kernel⟩
  · exact ⟨349,9,by decide +kernel⟩
  · exact ⟨179,5,by decide +kernel⟩
  · exact ⟨547,10,by decide +kernel⟩
  · exact ⟨373,9,by decide +kernel⟩
  · exact ⟨191,3,by decide +kernel⟩
  · exact ⟨389,5,by decide +kernel⟩
  · exact ⟨199,2,by decide +kernel⟩
  · exact ⟨607,7,by decide +kernel⟩
  · exact ⟨619,9,by decide +kernel⟩
  · exact ⟨211,4,by decide +kernel⟩
  · exact ⟨643,4,by decide +kernel⟩
  · exact ⟨1091,3,by decide +kernel⟩
  · exact ⟨223,9,by decide +kernel⟩
  · exact ⟨227,4,by decide +kernel⟩
  · exact ⟨461,5,by decide +kernel⟩
  · exact ⟨937,4,by decide +kernel⟩
  · exact ⟨239,2,by decide +kernel⟩
  · exact ⟨727,2,by decide +kernel⟩
  · exact ⟨739,4,by decide +kernel⟩
  · exact ⟨251,7,by decide +kernel⟩
  · exact ⟨509,14,by decide +kernel⟩
  · exact ⟨1033,4,by decide +kernel⟩
  · exact ⟨263,2,by decide +kernel⟩
  · exact ⟨1597,10,by decide +kernel⟩
  · exact ⟨271,4,by decide +kernel⟩
  · exact ⟨823,8,by decide +kernel⟩
  · exact ⟨557,6,by decide +kernel⟩
  · exact ⟨283,6,by decide +kernel⟩
  · exact ⟨859,6,by decide +kernel⟩
  · exact ⟨1451,33,by decide +kernel⟩
  · exact ⟨883,22,by decide +kernel⟩
  · exact ⟨1193,4,by decide +kernel⟩
  · exact ⟨907,10,by decide +kernel⟩
  · exact ⟨307,10,by decide +kernel⟩
  · exact ⟨311,4,by decide +kernel⟩
  · exact ⟨1571,15,by decide +kernel⟩
  · exact ⟨3181,56,by decide +kernel⟩
  · exact ⟨967,8,by decide +kernel⟩
  · exact ⟨653,6,by decide +kernel⟩
  · exact ⟨331,5,by decide +kernel⟩
  · exact ⟨2339,11,by decide +kernel⟩
  · exact ⟨677,13,by decide +kernel⟩
  · exact ⟨2053,12,by decide +kernel⟩
  · exact ⟨347,3,by decide +kernel⟩
  · exact ⟨701,7,by decide +kernel⟩
  · exact ⟨709,3,by decide +kernel⟩
  · exact ⟨359,2,by decide +kernel⟩
  · exact ⟨1087,8,by decide +kernel⟩
  · exact ⟨367,13,by decide +kernel⟩
  · exact ⟨1481,4,by decide +kernel⟩
  · exact ⟨1123,17,by decide +kernel⟩
  · exact ⟨379,4,by decide +kernel⟩
  · exact ⟨383,2,by decide +kernel⟩
  · exact ⟨773,10,by decide +kernel⟩
  · exact ⟨1171,23,by decide +kernel⟩
  · exact ⟨3547,7,by decide +kernel⟩
  · exact ⟨797,6,by decide +kernel⟩
  · exact ⟨1609,2,by decide +kernel⟩
  · exact ⟨2437,12,by decide +kernel⟩
  · exact ⟨821,19,by decide +kernel⟩
  · exact ⟨829,9,by decide +kernel⟩
  · exact ⟨419,4,by decide +kernel⟩
  · exact ⟨2111,9,by decide +kernel⟩
  · exact ⟨853,12,by decide +kernel⟩
  · exact ⟨431,5,by decide +kernel⟩
  · exact ⟨1303,8,by decide +kernel⟩
  · exact ⟨439,10,by decide +kernel⟩
  · exact ⟨443,3,by decide +kernel⟩
  · exact ⟨2677,10,by decide +kernel⟩
  · exact ⟨1801,9,by decide +kernel⟩
  · exact ⟨5449,16,by decide +kernel⟩
  · exact ⟨2749,5,by decide +kernel⟩
  · exact ⟨463,2,by decide +kernel⟩
  · exact ⟨467,3,by decide +kernel⟩
  · exact ⟨941,6,by decide +kernel⟩
  · exact ⟨1423,2,by decide +kernel⟩
  · exact ⟨479,2,by decide +kernel⟩
  · exact ⟨1447,7,by decide +kernel⟩
  · exact ⟨487,4,by decide +kernel⟩
  · exact ⟨491,5,by decide +kernel⟩
  · exact ⟨1483,6,by decide +kernel⟩
  · exact ⟨499,14,by decide +kernel⟩
  · exact ⟨503,2,by decide +kernel⟩
  · exact ⟨1013,6,by decide +kernel⟩
  · exact ⟨1021,5,by decide +kernel⟩
  · exact ⟨1543,7,by decide +kernel⟩
  · exact ⟨2591,3,by decide +kernel⟩
  · exact ⟨523,4,by decide +kernel⟩
  · exact ⟨1579,4,by decide +kernel⟩
  · exact ⟨1061,5,by decide +kernel⟩
  · exact ⟨1069,5,by decide +kernel⟩
  · exact ⟨2153,7,by decide +kernel⟩
  · exact ⟨1627,4,by decide +kernel⟩
  · exact ⟨547,4,by decide +kernel⟩
  · exact ⟨3301,12,by decide +kernel⟩
  · exact ⟨1109,6,by decide +kernel⟩
  · exact ⟨1117,16,by decide +kernel⟩
  · exact ⟨563,3,by decide +kernel⟩
  · exact ⟨1699,4,by decide +kernel⟩
  · exact ⟨571,5,by decide +kernel⟩
  · exact ⟨1723,4,by decide +kernel⟩
  · exact ⟨3469,20,by decide +kernel⟩
  · exact ⟨1747,10,by decide +kernel⟩
  · exact ⟨587,4,by decide +kernel⟩
  · exact ⟨1181,6,by decide +kernel⟩
  · exact ⟨1783,28,by decide +kernel⟩
  · exact ⟨599,2,by decide +kernel⟩
  · exact ⟨3011,41,by decide +kernel⟩
  · exact ⟨607,2,by decide +kernel⟩
  · exact ⟨1831,2,by decide +kernel⟩
  · exact ⟨1229,6,by decide +kernel⟩
  · exact ⟨619,4,by decide +kernel⟩
  · exact ⟨1867,9,by decide +kernel⟩
  · exact ⟨1879,8,by decide +kernel⟩
  · exact ⟨631,9,by decide +kernel⟩
  · exact ⟨8243,35,by decide +kernel⟩
  · exact ⟨1277,11,by decide +kernel⟩
  · exact ⟨643,7,by decide +kernel⟩
  · exact ⟨647,3,by decide +kernel⟩
  · exact ⟨1301,6,by decide +kernel⟩
  · exact ⟨2617,6,by decide +kernel⟩
  · exact ⟨659,3,by decide +kernel⟩
  · exact ⟨1987,15,by decide +kernel⟩
  · exact ⟨1999,2,by decide +kernel⟩
  · exact ⟨2011,13,by decide +kernel⟩
  · exact ⟨3371,14,by decide +kernel⟩
  · exact ⟨2713,16,by decide +kernel⟩
  · exact ⟨683,10,by decide +kernel⟩
  · exact ⟨1373,7,by decide +kernel⟩
  · exact ⟨691,6,by decide +kernel⟩
  · exact ⟨2083,17,by decide +kernel⟩
  · exact ⟨3491,12,by decide +kernel⟩
  · exact ⟨3511,18,by decide +kernel⟩
  · exact ⟨4943,25,by decide +kernel⟩
  · exact ⟨2131,7,by decide +kernel⟩
  · exact ⟨1429,7,by decide +kernel⟩
  · exact ⟨719,4,by decide +kernel⟩
  · exact ⟨10831,37,by decide +kernel⟩
  · exact ⟨727,26,by decide +kernel⟩
  · exact ⟨6571,5,by decide +kernel⟩
  · exact ⟨2203,4,by decide +kernel⟩
  · exact ⟨739,6,by decide +kernel⟩
  · exact ⟨743,3,by decide +kernel⟩
  · exact ⟨1493,6,by decide +kernel⟩
  · exact ⟨751,2,by decide +kernel⟩
  · exact ⟨5279,2,by decide +kernel⟩
  · exact ⟨4549,16,by decide +kernel⟩
  · exact ⟨2287,2,by decide +kernel⟩
  · exact ⟨4597,16,by decide +kernel⟩
  · exact ⟨2311,8,by decide +kernel⟩
  · exact ⟨1549,20,by decide +kernel⟩
  · exact ⟨9337,17,by decide +kernel⟩
  · exact ⟨2347,4,by decide +kernel⟩
  · exact ⟨787,15,by decide +kernel⟩
  · exact ⟨2371,6,by decide +kernel⟩
  · exact ⟨2383,2,by decide +kernel⟩
  · exact ⟨1597,17,by decide +kernel⟩
  · exact ⟨3209,16,by decide +kernel⟩
  · exact ⟨1613,10,by decide +kernel⟩
  · exact ⟨811,5,by decide +kernel⟩
  · exact ⟨3257,2,by decide +kernel⟩
  · exact ⟨1637,10,by decide +kernel⟩
  · exact ⟨823,2,by decide +kernel⟩
  · exact ⟨827,4,by decide +kernel⟩
  · exact ⟨11621,7,by decide +kernel⟩
  · exact ⟨1669,20,by decide +kernel⟩
  · exact ⟨839,2,by decide +kernel⟩
  · exact ⟨4211,16,by decide +kernel⟩
  · exact ⟨1693,9,by decide +kernel⟩
  · exact ⟨2551,8,by decide +kernel⟩
  · exact ⟨1709,6,by decide +kernel⟩
  · exact ⟨859,7,by decide +kernel⟩
  · exact ⟨863,2,by decide +kernel⟩
  · exact ⟨1733,6,by decide +kernel⟩
  · exact ⟨1741,9,by decide +kernel⟩
  · exact ⟨7867,4,by decide +kernel⟩
  · exact ⟨4391,13,by decide +kernel⟩
  · exact ⟨883,4,by decide +kernel⟩
  · exact ⟨887,3,by decide +kernel⟩
  · exact ⟨2671,2,by decide +kernel⟩
  · exact ⟨1789,9,by decide +kernel⟩
  · exact ⟨3593,16,by decide +kernel⟩
  · exact ⟨2707,17,by decide +kernel⟩
  · exact ⟨907,4,by decide +kernel⟩
  · exact ⟨911,3,by decide +kernel⟩
  · exact ⟨13711,5,by decide +kernel⟩
  · exact ⟨919,10,by decide +kernel⟩
  · exact ⟨2767,2,by decide +kernel⟩
  · exact ⟨5557,19,by decide +kernel⟩
  · exact ⟨1861,12,by decide +kernel⟩
  · exact ⟨2803,9,by decide +kernel⟩
  · exact ⟨1877,6,by decide +kernel⟩
  · exact ⟨3769,5,by decide +kernel⟩
  · exact ⟨947,3,by decide +kernel⟩
  · exact ⟨1901,11,by decide +kernel⟩
  · exact ⟨6679,9,by decide +kernel⟩
  · exact ⟨3833,11,by decide +kernel⟩
  · exact ⟨2887,8,by decide +kernel⟩
  · exact ⟨967,16,by decide +kernel⟩
  · exact ⟨971,5,by decide +kernel⟩
  · exact ⟨1949,5,by decide +kernel⟩
  · exact ⟨5869,25,by decide +kernel⟩
  · exact ⟨983,3,by decide +kernel⟩
  · exact ⟨1973,31,by decide +kernel⟩
  · exact ⟨991,2,by decide +kernel⟩
  · exact ⟨6959,2,by decide +kernel⟩
  · exact ⟨1997,7,by decide +kernel⟩
  · exact ⟨5011,23,by decide +kernel⟩
  · exact ⟨3019,9,by decide +kernel⟩
  · exact ⟨5051,5,by decide +kernel⟩
  · exact ⟨2029,13,by decide +kernel⟩
  · exact ⟨1019,4,by decide +kernel⟩
  · exact ⟨3067,9,by decide +kernel⟩

open OMA.MockTheta

/-- Single factors are already impossible through the first complete block. -/
theorem first_period {m t : ℕ} (hm : Odd m) (ht : 0 < t) (hl : t ≤ m) :
    ¬cyclotomic m ℤ ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) := by
  by_cases hb : m < 512
  · obtain ⟨p,b,h⟩ := finite_table m hm hb
    exact check_valid hm.pos h ht hl
  obtain ⟨q,H⟩ := main_root hm (by omega)
  intro h
  have hd := Polynomial.aeval_dvd (x := q) h
  have hz : aeval q (cyclotomic m ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly H.prim hm.pos]
    exact minpoly.aeval _ _
  rw [hz,zero_dvd_iff,OMA.MockTheta.eval_sum] at hd
  exact H.nonzero ht hl hd

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6208c08ab4d0ee3d7164588d75f0f020c719a728/reductions/mo-262380.R1.H1.R1.lean#L26-L29 (via LTS Wiki)
private theorem map_truncation {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : ℕ) : ((∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)).map f = (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (S)[X]) * (1 + X ^ j) ^ 2) := by
  simp only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one]


theorem odd_no_square {m t : ℕ} (hm : Odd m) (ht : 0 < t) :
    ¬(cyclotomic m ℤ)^2 ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) := by
  intro hs
  rcases le_total t m with hl|hl
  · exact first_period hm ht hl ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs)
  have hmap := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hs
  rw [Polynomial.map_pow,map_cyclotomic_int,map_truncation] at hmap
  have hf : cyclotomic m (ZMod 2) ∣ 1+X^m := by
    simpa [CharTwo.sub_eq_add,add_comm] using cyclotomic.dvd_X_pow_sub_one m (ZMod 2)
  apply MockThetaEndpoint.endpoint_all hm
  simpa [MockThetaEndpoint.sitePoly] using dvd_sub hmap (stable_square hm.pos hl hf)

end
end ThetaOdd

open Polynomial

theorem OMA.solution : OMA.R_mo_262380_R1.H2 := by
  intro m t hm ht P G hP hi _ _ _ _ _ _ z hz hroot _ _ _ he
  have hinteg : IsIntegral ℤ z := ⟨P,hP,hroot⟩
  have hminDvd := minpoly.isIntegrallyClosed_dvd hinteg hroot
  have hPeq := Polynomial.eq_of_monic_of_associated (minpoly.monic hinteg) hP
    ((minpoly.irreducible hinteg).associated_of_dvd hi hminDvd)
  rw [← cyclotomic_eq_minpoly hz hm.pos] at hPeq
  exact ThetaOdd.odd_no_square hm (by omega : 0 < t) ⟨G,by rw [hPeq]; exact he⟩
