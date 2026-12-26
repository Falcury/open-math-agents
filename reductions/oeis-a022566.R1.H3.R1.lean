import OMAReductions.R_oeis_a022566_R1

/-!
Square tests for four nonnegative cubes.

After pairing two roots of the same parity, their midpoint b and
half-difference y contribute 2b³ + 6by². For even n the remaining
pair has an integral midpoint too. For odd n use its sum a and
difference x instead, multiplying the equation by four. In the latter
case x is automatically odd. In both tests the final coordinate is
recovered from a divisible, bounded square quotient.

The two tests are proved equivalent to representability on their
domains. Both uniform existence assertions remain open.
-/

-- Credit: @Falcury

namespace OMA.R_oeis_a022566_R1_H3_R1

open OMA.S_oeis_a022566

lemma square_test (A N d a : ℕ) (hd : 0 < d) :
    (∃ x ≤ a, A + d*x^2 = N) ↔
      A ≤ N ∧ N ≤ A + d*a^2 ∧ d ∣ N-A ∧ IsSquare ((N-A)/d) := by
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hd]
    exact ⟨by omega, Nat.add_le_add_left (Nat.mul_le_mul_left d
      (Nat.pow_le_pow_left hx 2)) _, dvd_mul_right _ _, ⟨x, pow_two x⟩⟩
  · rintro ⟨lo, hi, dv, x, hx⟩
    have e : d*x^2 = N-A := by
      rw [pow_two, ← hx, Nat.mul_div_cancel' dv]
    refine ⟨x, ?_, by omega⟩
    have h : x^2 ≤ a^2 := le_of_mul_le_mul_left (by omega : d*x^2 ≤ d*a^2) hd
    by_contra! h'
    nlinarith

lemma midpoint_back (a x : ℕ) (h : x ≤ a) :
    (a+x)^3 + (a-x)^3 = 2*a^3 + 6*a*x^2 := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [Nat.add_sub_cancel_left]
  ring

lemma midpoint (r s : ℕ) (h : r%2 = s%2) :
    ∃ b y : ℕ, y ≤ b ∧ r^3+s^3 = 2*b^3 + 6*b*y^2 := by
  rcases le_total r s with e | e
  · refine ⟨(r+s)/2, (s-r)/2, by omega, ?_⟩
    rw [← midpoint_back _ _ (by omega), show (r+s)/2+(s-r)/2 = s by omega,
      show (r+s)/2-(s-r)/2 = r by omega, add_comm]
  · refine ⟨(r+s)/2, (r-s)/2, by omega, ?_⟩
    rw [← midpoint_back _ _ (by omega), show (r+s)/2+(r-s)/2 = r by omega,
      show (r+s)/2-(r-s)/2 = s by omega]

lemma one_pair {n : ℕ} (h : IsSum4Cubes n) :
    ∃ r s b y : ℕ, y ≤ b ∧ r^3+s^3 + (2*b^3+6*b*y^2) = n := by
  obtain ⟨p,q,r,s,rfl⟩ := h
  by_cases e : p%2 = q%2
  · obtain ⟨b,y,hy,hb⟩ := midpoint p q e
    exact ⟨r,s,b,y,hy, by rw [← hb]; ring⟩
  by_cases f : p%2 = r%2
  · obtain ⟨b,y,hy,hb⟩ := midpoint p r f
    exact ⟨q,s,b,y,hy, by rw [← hb]; ring⟩
  obtain ⟨b,y,hy,hb⟩ := midpoint q r (by omega)
  exact ⟨p,s,b,y,hy, by rw [← hb]; ring⟩

lemma cube_parity (r : ℕ) : r^3 % 2 = r % 2 := by
  rw [Nat.pow_mod]
  rcases Nat.mod_two_eq_zero_or_one r with h|h <;> rw [h]

lemma pair_parity {n r s b y : ℕ}
    (eq : r^3+s^3 + (2*b^3+6*b*y^2) = n) :
    (r+s)%2 = n%2 := by
  have := cube_parity r
  have := cube_parity s
  rw [show 6*b*y^2 = 2*(3*b*y^2) by ring] at eq
  omega

lemma doubled_pair (r s : ℕ) :
    ∃ x ≤ r+s, (r+s)^3+3*(r+s)*x^2 = 4*(r^3+s^3) := by
  rcases le_total r s with h|h
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨t, by omega, by ring⟩
  · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le h
    exact ⟨t, by omega, by ring⟩

lemma doubled_back (a x : ℕ) (hx : x ≤ a) (par : a%2 = x%2) :
    4*(((a+x)/2)^3+((a-x)/2)^3) = a^3+3*a*x^2 := by
  have formula (u v : ℕ) : 2*(4*(u^3+v^3)) = (2*u)^3+(2*v)^3 := by ring
  apply Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2)
  rw [formula, show 2*((a+x)/2) = a+x by omega,
    show 2*((a-x)/2) = a-x by omega, midpoint_back a x hx]
  ring

lemma even_test {n : ℕ} (hn : 0 < n) (par : n%2 = 0) :
    IsSum4Cubes n ↔ ∃ a b y : ℕ, 0 < a ∧ y ≤ b ∧
      let A := 2*a^3+2*b^3+6*b*y^2
      A ≤ n ∧ n ≤ A+6*a*a^2 ∧ 6*a ∣ n-A ∧ IsSquare ((n-A)/(6*a)) := by
  constructor
  · intro h
    obtain ⟨r,s,b,y,hy,eq⟩ := one_pair h
    have := pair_parity eq
    obtain ⟨a,x,hx,he⟩ := midpoint r s (by omega)
    rw [he] at eq
    by_cases ha : 0 < a
    · refine ⟨a,b,y,ha,hy,?_⟩
      exact (square_test _ _ _ _ (by positivity)).mp ⟨x,hx,by linarith⟩
    · have hb : 0 < b := by
        by_contra! hle
        simp [show b = 0 by omega, show a = 0 by omega] at eq
        omega
      refine ⟨b,a,x,hb,hx,?_⟩
      exact (square_test _ _ _ _ (by positivity)).mp ⟨y,hy,by linarith⟩
  · rintro ⟨a,b,y,ha,hy,h⟩
    obtain ⟨x,hx,eq⟩ := (square_test _ n (6*a) a (by positivity)).mpr h
    refine ⟨a+x,a-x,b+y,b-y,?_⟩
    rw [add_assoc (_+_) _ _, midpoint_back a x hx, midpoint_back b y hy]
    linarith

lemma odd_test {n : ℕ} (par : n%2 = 1) :
    IsSum4Cubes n ↔ ∃ a b y : ℕ, a%2 = 1 ∧ y ≤ b ∧
      let A := a^3+8*b^3+24*b*y^2
      A ≤ 4*n ∧ 4*n ≤ A+3*a*a^2 ∧ 3*a ∣ 4*n-A ∧ IsSquare ((4*n-A)/(3*a)) := by
  constructor
  · intro h
    obtain ⟨r,s,b,y,hy,eq⟩ := one_pair h
    have ha := (pair_parity eq).trans par
    obtain ⟨x,hx,he⟩ := doubled_pair r s
    refine ⟨r+s,b,y,ha,hy,?_⟩
    exact (square_test _ (4*n) (3*(r+s)) (r+s) (by omega)).mp ⟨x,hx,by linarith⟩
  · rintro ⟨a,b,y,ha,hy,h⟩
    obtain ⟨x,hx,eq⟩ := (square_test _ (4*n) (3*a) a (by omega)).mpr h
    have hp : a%2 = x%2 := by
      by_contra hne
      obtain ⟨k,hk⟩ : Even x := Nat.even_iff.mpr (by omega)
      have := cube_parity a
      rw [hk, show 3*a*(k+k)^2 = 2*(6*a*k^2) by ring,
        show 24*b*y^2 = 2*(12*b*y^2) by ring] at eq
      omega
    refine ⟨(a+x)/2,(a-x)/2,b+y,b-y,?_⟩
    rw [add_assoc (_+_) _ _, midpoint_back b y hy]
    linarith [doubled_back a x hx hp]

def H1 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → n%9 ≠ 4 → n%9 ≠ 5 → n%2 = 0 →
    ∃ a b y : ℕ, 0 < a ∧ y ≤ b ∧
      let A := 2*a^3+2*b^3+6*b*y^2
      A ≤ n ∧ n ≤ A+6*a*a^2 ∧ 6*a ∣ n-A ∧ IsSquare ((n-A)/(6*a))

def H2 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → n%9 ≠ 4 → n%9 ≠ 5 → n%2 = 1 →
    ∃ a b y : ℕ, a%2 = 1 ∧ y ≤ b ∧
      let A := a^3+8*b^3+24*b*y^2
      A ≤ 4*n ∧ 4*n ≤ A+3*a*a^2 ∧ 3*a ∣ 4*n-A ∧ IsSquare ((4*n-A)/(3*a))

theorem main : H1 → H2 → OMA.R_oeis_a022566_R1.H3 := by
  intro even odd n hn h4 h5
  rcases Nat.mod_two_eq_zero_or_one n with he|ho
  · exact (even_test (by omega : 0 < n) he).mpr (even n hn h4 h5 he)
  · exact (odd_test ho).mpr (odd n hn h4 h5 ho)

end OMA.R_oeis_a022566_R1_H3_R1
