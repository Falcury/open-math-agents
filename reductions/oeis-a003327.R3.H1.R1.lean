import OMAReductions.R_oeis_a003327_R3

/-! Use (a+b+c)³−a³−b³−c³ = 3(a+b)(a+c)(b+c). Fix the fourth root d
and the sum s of the first three. For every candidate divisor x = a+b,
the remaining two factors have known sum and product. The search for
roots becomes a bounded divisor search with a single square test. -/

-- Reduction oeis-a003327.R3.H1.R1 of step oeis-a003327.R3.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a003327_R3_H1_R1

/-- Let x be the sum of two roots, c the third. The other two pair
sums have product q and sum x+2c. The lower bound on q ensures
their difference is small enough to give two nonnegative roots. -/
theorem split_pair {x c q : ℕ} (lo : (x+c)*c ≤ q) (hi : 4*q ≤ (x+2*c)^2)
    (sq : IsSquare ((x+2*c)^2 - 4*q)) :
    ∃ a b : ℕ, x = a+b ∧ q = (a+c)*(b+c) := by
  obtain ⟨w, hw⟩ := sq
  have bal : (x+2*c)^2 = w^2 + 4*q := by rw [pow_two w]; omega
  have wx : w ≤ x := by
    by_contra! h
    nlinarith only [bal, lo, Nat.pow_lt_pow_left h (by decide : 2 ≠ 0)]
  have parity (m : ℕ) : m^2 % 2 = m % 2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one m with e | e <;> rw [e]
  have hp := parity (x+2*c)
  have hp' := parity w
  rw [bal] at hp
  let a := (x-w)/2
  have ha : x = a + (a+w) := by unfold a; omega
  refine ⟨a, a+w, ha, ?_⟩
  rw [ha] at bal
  nlinarith only [bal]

theorem from_divisor {n d s x : ℕ} (hn : n ≤ s^3+d^3) (xs : x ≤ s)
    (div : 3*x ∣ s^3+d^3-n)
    (lo : s*(s-x) ≤ (s^3+d^3-n)/(3*x))
    (hi : 4*((s^3+d^3-n)/(3*x)) ≤ (2*s-x)^2)
    (sq : IsSquare ((2*s-x)^2 - 4*((s^3+d^3-n)/(3*x)))) :
    ∃ a b c : ℕ, n = a^3+b^3+c^3+d^3 ∧ a+b+c = s ∧ a+b = x := by
  let c := s-x
  let q := (s^3+d^3-n)/(3*x)
  have e : s^3+d^3 = 3*x*q+n := by
    unfold q
    rw [Nat.mul_div_cancel' div, Nat.sub_add_cancel hn]
  have c1 : x+c = s := by unfold c; omega
  have c2 : x+2*c = 2*s-x := by omega
  obtain ⟨a,b,ab,prod⟩ := split_pair (x:=x) (c:=c) (q:=q)
    (by rw [c1]; exact lo) (by rw [c2]; exact hi) (by rw [c2]; exact sq)
  refine ⟨a,b,c,?_,by omega,ab.symm⟩
  rw [← c1, ab, prod] at e
  nlinarith only [e]

/-- The divisor and discriminant tests are necessary too. For a fixed
ordering the discriminant recovers the first two roots' squared gap. -/
theorem divisor_data {a b c d n : ℕ} (rep : n = a^3+b^3+c^3+d^3)
    (pa : 0 < a) (pb : 0 < b) (pc : 0 < c) :
    let s := a+b+c
    let x := a+b
    let q := (s^3+d^3-n)/(3*x)
    d^3 ≤ n ∧ n < s^3+d^3 ∧ s^3 ≤ 9*(n-d^3) ∧
      0 < x ∧ x ≤ s ∧ 3*x ∣ s^3+d^3-n ∧ s*(s-x) ≤ q ∧
      4*q ≤ (2*s-x)^2 ∧ (2*s-x)^2 - 4*q = (max a b - min a b)^2 := by
  dsimp only
  have pos : 0 < 3*(a+b) := by omega
  have ep : (a+b+c)^3+d^3 = 3*(a+b)*((a+c)*(b+c)) + n := by rw [rep]; ring
  have dif := Nat.sub_eq_of_eq_add ep
  have qeq : ((a+b+c)^3+d^3-n)/(3*(a+b)) = (a+c)*(b+c) := by
    rw [dif, Nat.mul_div_cancel_left _ pos]
  have spread : 0 < 3*(a+b)*((a+c)*(b+c)) := by positivity
  have jensen : (a+b+c)^3 ≤ 9*(n-d^3) := by
    rw [rep, Nat.add_sub_cancel]
    zify
    nlinarith only [
      mul_nonneg (sq_nonneg ((a:ℤ)-b)) (show (0:ℤ) ≤ 4*a+4*b+c by omega),
      mul_nonneg (sq_nonneg ((b:ℤ)-c)) (show (0:ℤ) ≤ 4*b+4*c+a by omega),
      mul_nonneg (sq_nonneg ((c:ℤ)-a)) (show (0:ℤ) ≤ 4*c+4*a+b by omega)]
  have gap : (2*(a+b+c)-(a+b))^2 = 4*((a+c)*(b+c)) + (max a b - min a b)^2 := by
    rw [show 2*(a+b+c)-(a+b) = a+b+2*c by omega]
    rcases le_total a b with h | h
    · rw [max_eq_right h, min_eq_left h]
      zify [h]
      ring
    · rw [max_eq_left h, min_eq_right h]
      zify [h]
      ring
  rw [qeq]
  refine ⟨by omega, by omega, jensen, by omega, by omega, ⟨_, dif⟩, ?_, by omega, by omega⟩
  rw [show a+b+c-(a+b) = c by omega]
  nlinarith

theorem forced {a b c d n : ℕ} (rep : n = a^3+b^3+c^3+d^3)
    (hn : n%9 = 4 ∨ n%9 = 5) :
    a%3 = d%3 ∧ b%3 = d%3 ∧ c%3 = d%3 ∧ d%3 ≠ 0 := by
  have r (t : ℕ) : (t^3%9 = 0 ∧ t%3 = 0) ∨ (t^3%9 = 1 ∧ t%3 = 1) ∨
      (t^3%9 = 8 ∧ t%3 = 2) := by
    simp only [Nat.pow_mod t 3 9]
    have bound := Nat.mod_lt t (by decide : 0 < 9)
    interval_cases h : t%9 <;> norm_num <;> omega
  have ra := r a
  have rb := r b
  have rc := r c
  have rd := r d
  omega

/-- In the two extreme residue classes the sum of any three roots is a
multiple of three and the squared gap has a factor nine. -/
theorem forced_data {a b c d n : ℕ} (rep : n = a^3+b^3+c^3+d^3)
    (hn : n%9 = 4 ∨ n%9 = 5) :
    0 < a ∧ 0 < b ∧ 0 < c ∧ 0 < d ∧ 3 ∣ a+b+c ∧
    (a+b)%3 = (2*d)%3 ∧ ∃ w : ℕ, (max a b - min a b)^2 = 9*w^2 := by
  obtain ⟨ra,rb,rc,rd⟩ := forced rep hn
  refine ⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_⟩
  have div : 3 ∣ max a b - min a b := by omega
  obtain ⟨w, hw⟩ := div
  exact ⟨w, by rw [hw]; ring⟩

/-- The two extreme residues. Only multiples of three need be
considered as triple sums, and only one residue for the divisor x. -/
def H1 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → (n%9 = 4 ∨ n%9 = 5) →
    (∀ m t : ℕ, 1 < t → n = m*t^3 → m ≤ 7373170279850) →
    ∃ d s x : ℕ, d^3 ≤ n ∧ n < s^3+d^3 ∧ s^3 ≤ 9*(n-d^3) ∧
      3 ∣ s ∧ x%3 = (2*d)%3 ∧ 0 < x ∧ x ≤ s ∧ 3*x ∣ s^3+d^3-n ∧
      let q := (s^3+d^3-n)/(3*x)
      s*(s-x) ≤ q ∧ 4*q ≤ (2*s-x)^2 ∧
        ∃ w : ℕ, (2*s-x)^2 - 4*q = 9*w^2

/-- All other residues after removing sums of three cubes and targets
obtainable from a smaller one above the threshold by scaling. -/
def H2 : Prop :=
  ∀ n : ℕ, 7373170279850 < n → n%9 ≠ 4 → n%9 ≠ 5 →
    (∀ m t : ℕ, 1 < t → n = m*t^3 → m ≤ 7373170279850) →
    (¬ ∃ a b c : ℕ, n = a^3+b^3+c^3) →
    ∃ d s x : ℕ, d^3 ≤ n ∧ n < s^3+d^3 ∧ s^3 ≤ 9*(n-d^3) ∧
      0 < x ∧ x ≤ s ∧ 3*x ∣ s^3+d^3-n ∧
      let q := (s^3+d^3-n)/(3*x)
      s*(s-x) ≤ q ∧ 4*q ≤ (2*s-x)^2 ∧ IsSquare ((2*s-x)^2 - 4*q)

theorem main : H1 → H2 → OMA.R_oeis_a003327_R3.H1 := by
  intro packed other n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro big _
    by_cases prim : ∀ m t : ℕ, 1 < t → n = m*t^3 → m ≤ 7373170279850
    · by_cases h : n%9 = 4 ∨ n%9 = 5
      · obtain ⟨d,s,x,_,hn,_,_,_,_,xs,div,lo,hi,w,hw⟩ := packed n big h prim
        obtain ⟨a,b,c,rep,_,_⟩ := from_divisor hn.le xs div lo hi
          ⟨3*w, by rw [hw]; ring⟩
        exact ⟨a,b,c,d,rep⟩
      by_cases tern : ∃ a b c : ℕ, n = a^3+b^3+c^3
      · obtain ⟨a,b,c,e⟩ := tern
        exact ⟨a,b,c,0,by simpa using e⟩
      obtain ⟨d,s,x,_,hn,_,_,xs,div,lo,hi,sq⟩ :=
        other n big (by omega) (by omega) prim tern
      obtain ⟨a,b,c,rep,_,_⟩ := from_divisor hn.le xs div lo hi sq
      exact ⟨a,b,c,d,rep⟩
    · push Not at prim
      obtain ⟨m,t,ht,e,hm⟩ := prim
      have mt : m < n := by
        rw [e]
        exact lt_mul_of_one_lt_right (by omega) (one_lt_pow₀ ht (by decide : 3 ≠ 0))
      obtain ⟨a,b,c,d,rep⟩ :=
        ih m mt hm (OMA.R_oeis_a003327_R3.local_positive m)
      refine ⟨a*t,b*t,c*t,d*t,?_⟩
      rw [e, rep]
      ring

end OMA.R_oeis_a003327_R3_H1_R1
