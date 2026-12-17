import OMAReductions.R_mo_262380_R1

-- Step mo-262380.R1.H1: hypothesis H1 of reduction mo-262380.R1
-- Credit: @Falcury

/-!
# No repeated even-order cyclotomic factor in a mock-theta truncation

For a primitive root q = exp(πi/m), all initial sums strictly before m
are nonzero for m ≥ 128. This is a complex estimate. A two-parameter
recurrence bounds the complete sum by m, the magnitude of the last row.
Discrete summation by parts gives an error E whose changes are bounded
by the chord |q-1| times the size of one row. Follow it forward as long
as the row magnitudes increase and backward once they decrease.
The finite table treats smaller m by reduction at a prime of good order.

The completed range is handled by @IbnouT's characteristic-two endpoint
theorem and the reduction of @wesleyfei1. The proof uses the evaluation
and stability lemmas of @masmt555. The conclusion even_no_square holds
for every positive truncation index and any nonconstant monic irreducible
factor of 1+X^m. Odd-order roots and noncyclotomic factors remain outside
the scope of this step.

Original question: https://mathoverflow.net/questions/262380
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

namespace ThetaArc
open Finset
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

lemma F_step {m : ℕ} {q a b : ℂ} (h : row q a b m = 0) :
    q*(a*F m q a b + b*(1+a*q)*F m q (a*q) b) = -1 := by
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

def D (m : ℕ) (q : ℂ) (i : ℕ) := (1+q^i)*F m q (q^i) (q^i)⁻¹

theorem D_step {m i : ℕ} {q : ℂ} (hq : q^m = -1) (hi : i < m) :
    D m q (i+1) = q^i*(q^(2*i+1)-1)+(q^i)^3*q^2*D m q i := by
  have hn : q ≠ 0 := by
    intro he
    rw [he,zero_pow (by omega : m ≠ 0)] at hq
    norm_num at hq
  let a := q^i
  let b := (a*q)⁻¹
  have ha : a ≠ 0 := pow_ne_zero i hn
  have hab : b*(a*q) = 1 := inv_mul_cancel₀ (mul_ne_zero ha hn)
  have hz : row q a b m = 0 := by
    apply prod_eq_zero (i := m-i) (mem_Icc.mpr ⟨by omega,by omega⟩)
    simp [a, ← pow_add, Nat.add_sub_of_le hi.le, hq]
  have hz' : row q b a m = 0 := by
    unfold row
    simp_rw [mul_comm (1+b*_)]
    exact hz
  have h1 := F_step hz
  have h2 := F_step hz'
  rw [F_symm m q b a, F_symm m q (b*q) a] at h2
  have e1 : D m q (i+1) = -a - a^2*q*F m q a b := by
    unfold D
    rw [pow_succ]
    change (1+a*q)*F m q (a*q) b = _
    linear_combination a * h1 - ((1+a*q)*F m q (a*q) b) * hab
  have e2 : F m q a b = -a-a*q*D m q i := by
    have e : b*q = a⁻¹ := by apply mul_right_cancel₀ ha; rw [inv_mul_cancel₀ ha]; convert hab using 1; ring
    rw [e] at h2
    unfold D
    change F m q a b = -a-a*q*((1+a)*F m q a a⁻¹)
    have h3 : a*a⁻¹ = 1 := mul_inv_cancel₀ ha
    linear_combination a * h2 - F m q a b * hab - q*a*F m q a a⁻¹ * h3
  rw [e1,e2,pow_succ q (2*i),show q^(2*i) = (q^i)^2 by rw [mul_comm,pow_mul],show q^i = a from rfl]
  ring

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

theorem full_bound {m : ℕ} {q : ℂ} (hm : 0 < m) (hq : q^m = -1)
    (hu : ‖q‖ = 1) (hd : ‖q-1‖ < 2) : ‖S q m‖ < m := by
  have step (i : ℕ) (hi : i < m) :
      ‖D m q i‖ ≤ ‖D m q (i+1)‖ + ‖q^(2*i+1)-1‖ := by
    have hh := norm_sub_le (D m q (i+1)) (q^i*(q^(2*i+1)-1))
    nth_rw 1 [D_step hq hi] at hh
    rw [add_sub_cancel_left] at hh
    simpa only [norm_mul,norm_pow,hu,one_pow,mul_one,one_mul] using hh
  have hh (i : ℕ) (hi : i ≤ m) : ‖D m q i‖ ≤ 2*((m:ℝ)-i) := by
    induction hi using Nat.decreasingInduction with
    | self => simp [D,hq]
    | of_succ i hi ih =>
      have h := step i hi
      have hb := norm_sub_le (q^(2*i+1)) 1
      rw [norm_pow,hu,one_pow,norm_one] at hb
      push_cast at ih
      linarith
  have h := step 0 hm
  have he : D m q 0 = 2*S q m := by simp [D,F_eq,two_mul,add_mul]
  rw [he,norm_mul,Complex.norm_ofNat] at h
  norm_num at h
  have h1 := hh 1 hm
  norm_num at h1
  linarith

theorem last_size {m : ℕ} {q : ℂ} (hm : 0 < m) (hp : IsPrimitiveRoot q (2*m))
    (hq : q^m = -1) (hu : ‖q‖ = 1) : ‖w q (m-1)‖ = m := by
  have he (j : ℕ) (hj : j ∈ Ico 1 m) : ‖1+q^(m-j)‖ = ‖1-q^j‖ := by
    have hh := (mem_Ico.mp hj).2
    have h := norm_mul (1+q^(m-j)) (q^j)
    rw [add_mul,one_mul,← pow_add,Nat.sub_add_cancel hh.le,hq,norm_pow,hu,
      one_pow,mul_one] at h
    rw [← h, ← sub_eq_add_neg, norm_sub_rev]
  have reflection : (∏ j ∈ Ico 1 m, ‖1+q^j‖) = ∏ j ∈ Ico 1 m, ‖1-q^j‖ := by
    have hh := prod_Ico_reflect (fun j => ‖1+q^j‖) 1 (m := m) (n := m) (by omega)
    rw [show m+1-m=1 by omega, Nat.add_sub_cancel] at hh
    exact hh.symm.trans (prod_congr rfl he)
  have hp2 : IsPrimitiveRoot (q^2) m := by
    simpa using hp.pow_of_dvd (by decide : 2 ≠ 0) (dvd_mul_right _ _)
  have prod : ∏ j ∈ Ico 1 m, (1-(q^2)^j) = (m:ℂ) := by
    obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm.ne'
    rw [prod_Ico_eq_prod_range]
    simpa [Nat.add_comm] using hp2.prod_one_sub_pow_eq_order
  have hv : Icc 1 (m-1) = Ico 1 m := by ext i; simp only [mem_Icc,mem_Ico]; omega
  unfold w a
  rw [hv,norm_prod]
  simp only [norm_mul,hu,one_mul,sq]
  rw [prod_mul_distrib]
  nth_rw 1 [reflection]
  rw [← prod_mul_distrib]
  calc
    _ = ‖∏ j ∈ Ico 1 m, (1-(q^2)^j)‖ := by
      rw [norm_prod]
      apply prod_congr rfl
      intro j _
      rw [← norm_mul, pow_right_comm q 2 j]
      congr 1
      ring
    _ = _ := by rw [prod]; simp

def r (q : ℂ) (i : ℕ) := ‖a q i‖
def d (q : ℂ) (i : ℕ) := (1-a q i)⁻¹

structure Arc (q : ℂ) (m : ℕ) : Prop where
  pos : 1 < m
  prim : IsPrimitiveRoot q (2*m)
  last : q^m = -1
  unit : ‖q‖ = 1
  close : ‖q-1‖ ≤ 1/40
  upper : ∀ i ≤ m, 0 ≤ (q^i).im
  mono : ∀ i < m, (q^(i+1)).re ≤ (q^i).re

theorem standard_arc {m : ℕ} (hm : 128 ≤ m) :
    ∃ q : ℂ, Arc q m := by
  let t := Real.pi/m
  let q := Complex.exp (t * Complex.I)
  have ht : 0 ≤ t := by unfold t; positivity
  have ht' : t * m = Real.pi := div_mul_cancel₀ _ (by positivity)
  have exp (n : ℕ) : q^n = Complex.exp (↑(t*n)*Complex.I) := by
    unfold q
    rw [← Complex.exp_nat_mul,Complex.ofReal_mul,Complex.ofReal_natCast]
    congr 1
    ring
  refine ⟨q,by omega,?_,?_,Complex.norm_exp_ofReal_mul_I _,?_,?_,?_⟩
  · have he : ((t:ℂ)*Complex.I) = 2*↑Real.pi*Complex.I/((2*m:ℕ):ℂ) := by
      unfold t
      push_cast
      field_simp
    unfold q
    rw [he]
    exact Complex.isPrimitiveRoot_exp _ (by omega)
  · rw [exp,ht',Complex.exp_pi_mul_I]
  · unfold q
    rw [mul_comm]
    apply Real.norm_exp_I_mul_ofReal_sub_one_le.trans
    rw [Real.norm_eq_abs,abs_of_nonneg ht]
    unfold t
    rw [div_le_iff₀ (by positivity : 0 < (m:ℝ))]
    linarith [Real.pi_lt_d2,show (128:ℝ) ≤ m by exact_mod_cast hm]
  · intro i hi
    rw [exp,Complex.exp_ofReal_mul_I_im]
    exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
      (by rw [← ht']; gcongr)
  · intro i hi
    rw [exp,exp,Complex.exp_ofReal_mul_I_re,Complex.exp_ofReal_mul_I_re]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by rw [← ht']; gcongr; omega)
      (by gcongr; omega)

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
  constructor <;> linarith [H.mono i hi]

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
  by_cases hm : i = m
  · subst i
    simp [r,a,H.last]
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

lemma w_pos {i : ℕ} (hi : i < m) : 0 < ‖w q i‖ := by
  have hh := last_size (by have := H.pos; omega) H.prim H.last H.unit
  by_contra! h
  have hn := norm_le_zero_iff.mp h
  have hh' : w q (m-1) = 0 := by
    have hg : ∀ j, i ≤ j → w q j = 0 := by
      intro j hj
      induction j, hj using Nat.le_induction with
      | base => exact hn
      | succ j _ ih => rw [w_step,ih,zero_mul]
    exact hg _ (by omega)
  rw [hh',norm_zero] at hh
  have := H.pos
  exact (by positivity : 0 < (m:ℝ)).ne hh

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
    ((if i+1=m then 1 else V (r q (i+1))) + ‖q-1‖) * r q i ≤ V (r q i) := by
  obtain ⟨hl,hu⟩ := H.r_drop hi
  have hc := H.close
  have hx := (H.r_bounds i).1
  have hp : 1/5 ≤ V (r q i) := le_add_of_nonneg_right (le_max_left _ _)
  split
  · rename_i he
    rw [he] at hu
    have hz : r q m = 0 := by simp [r,a,H.last]
    nlinarith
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

lemma backward {i : ℕ} (hi : i ≤ m) (hp : 0 < i) (hr : r q i ≤ 1) :
    ‖E q i‖ < (if i=m then 1 else V (r q i))*‖w q (i-1)‖ := by
  induction hi using Nat.decreasingInduction with
  | self =>
    have hw : w q m = 0 := by
      have hh := w_step q (m-1)
      rw [Nat.sub_add_cancel hp] at hh
      simpa [a,H.last] using hh
    rw [E,hw,mul_zero,add_zero,if_pos rfl,one_mul,last_size hp H.prim H.last H.unit]
    exact full_bound hp H.last H.unit (by linarith [H.close])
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
    rw [if_neg (by omega : i ≠ m)]
    linarith

theorem nonzero {t : ℕ} (ht : 0 < t) (htm : t < m) : S q t ≠ 0 := by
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
    have hh := H.backward (show t+1 ≤ m by omega) (by omega) hr
    rw [H.E_succ htm,hz,zero_add,norm_mul,Nat.add_sub_cancel] at hh
    have hlt := lt_of_mul_lt_mul_right hh (norm_nonneg _)
    have hl := H.d_lower (show t+1 ≤ m by omega)
    split at hlt
    · rename_i he
      rw [he] at hlt
      simp [d,a,H.last] at hlt
    · have hv : V (r q (t+1)) ≤ 2/5 := by
        unfold V
        have := max_le (by norm_num : (0:ℝ) ≤ 1/5)
          (by linarith : r q (t+1)-4/5 ≤ 1/5)
        linarith
      nlinarith [norm_nonneg (d q (t+1))]
end Arc

open Polynomial

def rows (p b : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | n+1, x, y, s =>
    let z := x*b%p
    let y' := y*b*(1+z)^2%p
    let s' := (s+y)%p
    (s' != 0) && rows p b n z y' s'

def check (m p b : ℕ) : Bool :=
  decide (p.Prime ∧ 2*m < p ∧ b^(2*m)%p = 1 ∧
    ∀ i : Fin (2*m), 0 < i.val → b^i.val%p ≠ 1) && rows p b m 1 1 0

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
    apply ih hh hx' _ hs' (by omega) (by omega)
    rw [ZMod.natCast_mod,Nat.cast_mul,Nat.cast_mul,hy,Nat.cast_pow,Nat.cast_add,
      Nat.cast_one,hx']
    unfold term
    rw [prod_Icc_succ_top (show 1 ≤ i+1 by omega),mul_assoc]

theorem check_valid {m p b : ℕ} (hm : 0 < m) (h : check m p b = true)
    {t : ℕ} (ht : 0 < t) (hu : t ≤ m) :
    ¬cyclotomic (2*m) ℤ ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) := by
  obtain ⟨hc,hs⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨hp,hl,hb,ho⟩ := of_decide_eq_true hc
  let : Fact p.Prime := ⟨hp⟩
  let : NeZero ((2*m:ℕ):ZMod p) := ⟨fun hz => by
    have := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact (not_le_of_gt hl) (Nat.le_of_dvd (by omega) this)⟩
  have hr : IsPrimitiveRoot (b:ZMod p) (2*m) := by
    apply IsPrimitiveRoot.mk_of_lt _ (by omega)
    · rw [← Nat.cast_pow,← ZMod.natCast_mod,hb,Nat.cast_one]
    · intro l h1 h2 he
      apply ho ⟨l,h2⟩ h1
      have := congrArg ZMod.val he
      rw [← Nat.cast_pow,ZMod.val_natCast,ZMod.val_one] at this
      exact this
  intro hd
  have hd' := Polynomial.map_dvd (Int.castRingHom (ZMod p)) hd
  rw [map_cyclotomic_int] at hd'
  have hz := (isRoot_cyclotomic_iff.mpr hr).dvd hd'
  have hh := rows_valid (p := p) (b := b) (i := 0) hs (by simp) (by simp [term])
    (by simp) t ht (by omega)
  apply hh
  simpa [Polynomial.IsRoot,Polynomial.map_sum,Polynomial.map_prod,Polynomial.map_mul,
    Polynomial.map_pow,Polynomial.map_add,eval_prod,eval_finsetSum,term] using hz

-- Each line supplies a prime and an element of exact order 2*m.
-- The kernel checks all initial sums through m at once.
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem finite_table (m : ℕ) (hm : 1 ≤ m) (hl : m < 128) :
    ∃ p b : ℕ, check m p b = true := by
  interval_cases m
  · exact ⟨3,2,by decide +kernel⟩
  · exact ⟨5,2,by decide +kernel⟩
  · exact ⟨7,5,by decide +kernel⟩
  · exact ⟨17,2,by decide +kernel⟩
  · exact ⟨11,2,by decide +kernel⟩
  · exact ⟨13,2,by decide +kernel⟩
  · exact ⟨29,5,by decide +kernel⟩
  · exact ⟨17,6,by decide +kernel⟩
  · exact ⟨19,3,by decide +kernel⟩
  · exact ⟨41,2,by decide +kernel⟩
  · exact ⟨23,5,by decide +kernel⟩
  · exact ⟨73,7,by decide +kernel⟩
  · exact ⟨53,25,by decide +kernel⟩
  · exact ⟨29,2,by decide +kernel⟩
  · exact ⟨31,3,by decide +kernel⟩
  · exact ⟨97,30,by decide +kernel⟩
  · exact ⟨103,3,by decide +kernel⟩
  · exact ⟨37,2,by decide +kernel⟩
  · exact ⟨191,11,by decide +kernel⟩
  · exact ⟨41,7,by decide +kernel⟩
  · exact ⟨43,3,by decide +kernel⟩
  · exact ⟨89,5,by decide +kernel⟩
  · exact ⟨47,11,by decide +kernel⟩
  · exact ⟨97,3,by decide +kernel⟩
  · exact ⟨101,9,by decide +kernel⟩
  · exact ⟨53,2,by decide +kernel⟩
  · exact ⟨109,12,by decide +kernel⟩
  · exact ⟨113,9,by decide +kernel⟩
  · exact ⟨59,2,by decide +kernel⟩
  · exact ⟨61,2,by decide +kernel⟩
  · exact ⟨311,11,by decide +kernel⟩
  · exact ⟨193,11,by decide +kernel⟩
  · exact ⟨67,2,by decide +kernel⟩
  · exact ⟨137,2,by decide +kernel⟩
  · exact ⟨71,7,by decide +kernel⟩
  · exact ⟨73,5,by decide +kernel⟩
  · exact ⟨149,4,by decide +kernel⟩
  · exact ⟨229,2,by decide +kernel⟩
  · exact ⟨79,3,by decide +kernel⟩
  · exact ⟨241,21,by decide +kernel⟩
  · exact ⟨83,6,by decide +kernel⟩
  · exact ⟨337,9,by decide +kernel⟩
  · exact ⟨173,4,by decide +kernel⟩
  · exact ⟨89,3,by decide +kernel⟩
  · exact ⟨181,4,by decide +kernel⟩
  · exact ⟨277,2,by decide +kernel⟩
  · exact ⟨283,2,by decide +kernel⟩
  · exact ⟨97,5,by decide +kernel⟩
  · exact ⟨197,7,by decide +kernel⟩
  · exact ⟨101,2,by decide +kernel⟩
  · exact ⟨103,11,by decide +kernel⟩
  · exact ⟨313,7,by decide +kernel⟩
  · exact ⟨107,2,by decide +kernel⟩
  · exact ⟨109,10,by decide +kernel⟩
  · exact ⟨331,7,by decide +kernel⟩
  · exact ⟨113,6,by decide +kernel⟩
  · exact ⟨229,5,by decide +kernel⟩
  · exact ⟨233,7,by decide +kernel⟩
  · exact ⟨709,12,by decide +kernel⟩
  · exact ⟨241,3,by decide +kernel⟩
  · exact ⟨367,3,by decide +kernel⟩
  · exact ⟨373,8,by decide +kernel⟩
  · exact ⟨127,3,by decide +kernel⟩
  · exact ⟨257,9,by decide +kernel⟩
  · exact ⟨131,8,by decide +kernel⟩
  · exact ⟨397,17,by decide +kernel⟩
  · exact ⟨269,4,by decide +kernel⟩
  · exact ⟨137,5,by decide +kernel⟩
  · exact ⟨139,2,by decide +kernel⟩
  · exact ⟨281,5,by decide +kernel⟩
  · exact ⟨569,4,by decide +kernel⟩
  · exact ⟨433,42,by decide +kernel⟩
  · exact ⟨293,6,by decide +kernel⟩
  · exact ⟨149,2,by decide +kernel⟩
  · exact ⟨151,6,by decide +kernel⟩
  · exact ⟨457,10,by decide +kernel⟩
  · exact ⟨463,7,by decide +kernel⟩
  · exact ⟨157,6,by decide +kernel⟩
  · exact ⟨317,4,by decide +kernel⟩
  · exact ⟨641,35,by decide +kernel⟩
  · exact ⟨163,2,by decide +kernel⟩
  · exact ⟨821,32,by decide +kernel⟩
  · exact ⟨167,5,by decide +kernel⟩
  · exact ⟨337,3,by decide +kernel⟩
  · exact ⟨1021,4,by decide +kernel⟩
  · exact ⟨173,7,by decide +kernel⟩
  · exact ⟨349,3,by decide +kernel⟩
  · exact ⟨353,9,by decide +kernel⟩
  · exact ⟨179,7,by decide +kernel⟩
  · exact ⟨181,24,by decide +kernel⟩
  · exact ⟨547,8,by decide +kernel⟩
  · exact ⟨1289,3,by decide +kernel⟩
  · exact ⟨373,4,by decide +kernel⟩
  · exact ⟨941,12,by decide +kernel⟩
  · exact ⟨191,19,by decide +kernel⟩
  · exact ⟨193,10,by decide +kernel⟩
  · exact ⟨389,4,by decide +kernel⟩
  · exact ⟨197,3,by decide +kernel⟩
  · exact ⟨199,3,by decide +kernel⟩
  · exact ⟨401,2,by decide +kernel⟩
  · exact ⟨607,10,by decide +kernel⟩
  · exact ⟨409,3,by decide +kernel⟩
  · exact ⟨619,3,by decide +kernel⟩
  · exact ⟨1249,3,by decide +kernel⟩
  · exact ⟨211,2,by decide +kernel⟩
  · exact ⟨1061,10,by decide +kernel⟩
  · exact ⟨643,2,by decide +kernel⟩
  · exact ⟨433,6,by decide +kernel⟩
  · exact ⟨1091,32,by decide +kernel⟩
  · exact ⟨661,8,by decide +kernel⟩
  · exact ⟨223,5,by decide +kernel⟩
  · exact ⟨449,2,by decide +kernel⟩
  · exact ⟨227,2,by decide +kernel⟩
  · exact ⟨229,6,by decide +kernel⟩
  · exact ⟨461,4,by decide +kernel⟩
  · exact ⟨233,3,by decide +kernel⟩
  · exact ⟨937,3,by decide +kernel⟩
  · exact ⟨709,8,by decide +kernel⟩
  · exact ⟨239,7,by decide +kernel⟩
  · exact ⟨241,13,by decide +kernel⟩
  · exact ⟨727,3,by decide +kernel⟩
  · exact ⟨733,2,by decide +kernel⟩
  · exact ⟨739,2,by decide +kernel⟩
  · exact ⟨1489,8,by decide +kernel⟩
  · exact ⟨251,6,by decide +kernel⟩
  · exact ⟨757,8,by decide +kernel⟩
  · exact ⟨509,5,by decide +kernel⟩

open Polynomial OMA.MockTheta

-- Cyclotomic and reduction lemmas from @wesleyfei1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6208c08ab4d0ee3d7164588d75f0f020c719a728/reductions/mo-262380.R1.H1.R1.lean#L26-L29 (via LTS Wiki)
private theorem map_truncation {R S : Type} [CommRing R] [CommRing S]
    (f : R →+* S) (t : ℕ) : ((∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (R)[X]) * (1 + X ^ j) ^ 2)).map f = (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X : (S)[X]) * (1 + X ^ j) ^ 2) := by
  simp only [Polynomial.map_sum, Polynomial.map_prod, Polynomial.map_mul,
    Polynomial.map_X, Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6208c08ab4d0ee3d7164588d75f0f020c719a728/reductions/mo-262380.R1.H1.R1.lean#L58-L99 (via LTS Wiki)
private theorem even_cyclotomic_order {m : ℕ} {P : ℤ[X]}
    (hP : P.Monic) (hi : Irreducible P) (hdeg : 0 < P.natDegree)
    (hPfactor : P ∣ 1 + X ^ m) :
    ∃ a u : ℕ, 0 < a ∧ Odd u ∧ u ∣ m ∧ P = cyclotomic (u * 2 ^ a) ℤ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_root (P.map (algebraMap ℤ ℂ)) (by
    rw [hP.degree_map, degree_eq_natDegree hP.ne_zero]
    exact_mod_cast hdeg.ne')
  have hroot : aeval z P = 0 := by
    rw [aeval_def, eval₂_eq_eval_map]
    exact hz
  have hpower := Polynomial.aeval_dvd (x := z) hPfactor
  rw [hroot, zero_dvd_iff] at hpower
  simp only [map_add, map_one, map_pow, aeval_X] at hpower
  have hmz : z ^ m = -1 := by linear_combination hpower
  have hzperiod : z ^ (2 * m) = 1 := by rw [mul_comm, pow_mul, hmz]; norm_num
  let d := orderOf z
  have hdvd : d ∣ 2 * m := orderOf_dvd_of_pow_eq_one hzperiod
  have hmpos : 0 < m := by
    by_contra! hm
    have hm0 : m = 0 := by omega
    have hfalse : (1 : ℂ) = -1 := by simpa [hm0] using hmz
    norm_num at hfalse
  have hdpos : 0 < d := Nat.pos_of_dvd_of_pos hdvd (by omega)
  have hprim : IsPrimitiveRoot z d := IsPrimitiveRoot.orderOf z
  obtain ⟨a, u, hu, heq⟩ := Nat.exists_eq_two_pow_mul_odd hdpos.ne'
  have ha : 0 < a := by
    by_contra! ha
    have ha0 : a = 0 := by omega
    have hdodd : Odd d := by simpa [heq, ha0] using hu
    have hdm : d ∣ m := (Nat.Coprime.dvd_of_dvd_mul_left
      (Nat.coprime_two_right.mpr hdodd) hdvd)
    have hzm : z ^ m = 1 := (orderOf_dvd_iff_pow_eq_one).mp hdm
    rw [hmz] at hzm
    norm_num at hzm
  have hud : u ∣ d := by rw [heq]; exact dvd_mul_left _ _
  have hum : u ∣ m := (Nat.coprime_two_right.mpr hu).dvd_of_dvd_mul_left (hud.trans hdvd)
  have hinteg : IsIntegral ℤ z := ⟨P, hP, hroot⟩
  have hminDvd := minpoly.isIntegrallyClosed_dvd hinteg hroot
  have hPeq := eq_of_monic_of_associated (minpoly.monic hinteg) hP
    ((minpoly.irreducible hinteg).associated_of_dvd hi hminDvd)
  refine ⟨a, u, ha, hu, hum, ?_⟩
  rw [← hPeq, ← cyclotomic_eq_minpoly hprim hdpos, heq, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6208c08ab4d0ee3d7164588d75f0f020c719a728/reductions/mo-262380.R1.H1.R1.lean#L101-L129 (via LTS Wiki), adapted for fixed odd part

lemma endpoint {u t a : ℕ} (hu : Odd u) (ha : 0 < a) (ht : u ≤ t)
    (hs : (cyclotomic (u*2^a) ℤ)^2 ∣
      (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2)) : False := by
  have hmap := Polynomial.map_dvd (Int.castRingHom (ZMod 2)) hs
  have hu' := Nat.odd_iff.mp hu
  have hn : ¬2 ∣ u := by omega
  rw [Polynomial.map_pow,map_cyclotomic_int,map_truncation,mul_comm u (2^a),
    cyclotomic_mul_prime_pow_eq (ZMod 2) hn ha] at hmap
  have he : 2^a-2^(a-1) ≠ 0 := by
    obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
    rw [pow_succ,Nat.succ_sub_one]
    have : 0 < (2:ℕ)^b := by positivity
    omega
  have hb : (cyclotomic u (ZMod 2)) ∣ (cyclotomic u (ZMod 2))^(2^a-2^(a-1)) :=
    dvd_pow_self _ he
  have hd := (pow_dvd_pow_of_dvd hb 2).trans hmap
  have hf : cyclotomic u (ZMod 2) ∣ 1+X^u := by
    simpa [CharTwo.sub_eq_add,add_comm] using cyclotomic.dvd_X_pow_sub_one u (ZMod 2)
  apply MockThetaEndpoint.endpoint_all hu
  simpa [MockThetaEndpoint.sitePoly] using dvd_sub hd (stable_square (by omega : 0 < u) ht hf)

/-- In the strict initial range not even a single cyclotomic factor occurs. -/
theorem strict_range {m t : ℕ} (ht : 0 < t) (hl : t < m) :
    ¬cyclotomic (2*m) ℤ ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) := by
  by_cases hm : m < 128
  · obtain ⟨p,b,h⟩ := finite_table m (by omega) hm
    exact check_valid (by omega) h ht hl.le
  obtain ⟨q,H⟩ := standard_arc (by omega : 128 ≤ m)
  intro h
  have hd := Polynomial.aeval_dvd (x := q) h
  have hz : aeval q (cyclotomic (2*m) ℤ) = 0 := by
    rw [cyclotomic_eq_minpoly H.prim (by omega)]
    exact minpoly.aeval _ _
  rw [hz,zero_dvd_iff,OMA.MockTheta.eval_sum] at hd
  exact H.nonzero ht hl hd

theorem even_no_square {m t : ℕ} (ht : 0 < t) {P : ℤ[X]} (hP : P.Monic)
    (hi : Irreducible P) (hdeg : 0 < P.natDegree) (hd : P ∣ 1+X^m) :
    ¬P^2 ∣ (∑ n ∈ range t, ∏ j ∈ Icc 1 n, (X:ℤ[X])*(1+X^j)^2) := by
  obtain ⟨a,u,ha,hu,_,rfl⟩ := even_cyclotomic_order hP hi hdeg hd
  intro hs
  by_cases h : u ≤ t
  · exact endpoint hu ha h hs
  obtain ⟨b,rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hl : t < u*2^b := lt_of_lt_of_le (by omega : t < u)
    (Nat.le_mul_of_pos_right _ (by positivity))
  rw [show u*2^(b+1) = 2*(u*2^b) by ring] at hs
  exact strict_range ht hl ((dvd_pow_self _ (by decide : 2 ≠ 0)).trans hs)

end
end ThetaArc

theorem OMA.solution : OMA.R_mo_262380_R1.H1 := by
  intro m t ht _ P hm hi hd hp
  exact ThetaArc.even_no_square (by omega) hm hi (by omega) hp
