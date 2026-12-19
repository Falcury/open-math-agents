import OMAReductions.R_mse_5153990_R1_H2_R1

-- Reduction mse-5153990.R1.H2.R1.H2.R1 of step mse-5153990.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_mse_5153990_R1_H2_R1_H2_R1

open scoped NumberTheorySymbols

theorem prime_symbol {p : ℕ} (hp : p.Prime) :
    ∃ t : ℕ, t % 4 = 1 ∧ J(p | t) = -1 := by
  by_cases two : p = 2
  · subst p
    exact ⟨5, by decide, by decide +kernel⟩
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨a,ha⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by
    rw [ZMod.ringChar_zmod_n]
    exact two)
  have cop : p.Coprime 4 := by
    have := Nat.coprime_two_right.mpr (hp.odd_of_ne_two two)
    exact this.pow_right 2
  obtain ⟨t,ta,t4⟩ := Nat.chineseRemainder cop a.val 1
  have h4 : t % 4 = 1 := t4
  refine ⟨t,h4,?_⟩
  rw [jacobiSym.quadratic_reciprocity_one_mod_four' (hp.odd_of_ne_two two) h4,
    ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
  rw [Int.cast_natCast, (ZMod.natCast_eq_natCast_iff _ _ _).mpr ta, ZMod.natCast_zmod_val]
  exact ha

theorem extend_symbol {a b : ℕ} (co : a.Coprime b)
    (test : ∃ t : ℕ, t%4 = 1 ∧ J(a | t) = -1) :
    ∃ t : ℕ, t%4 = 1 ∧ J(a*b | t) = -1 := by
  obtain ⟨r,r4,hr⟩ := test
  have compat : r ≡ 1 [MOD Nat.gcd (4*a) (4*b)] := by
    rw [Nat.gcd_mul_left, co.gcd_eq_one, mul_one]
    exact r4
  obtain ⟨t,ta,tb⟩ := Nat.chineseRemainder' compat
  have t4 : t%4 = 1 := tb.of_mul_right b
  have to' := Nat.odd_iff.mpr (show t%2 = 1 by omega)
  have ro := Nat.odd_iff.mpr (show r%2 = 1 by omega)
  have left : J(a | t) = J(a | r) := by
    rw [jacobiSym.mod_right' a to', jacobiSym.mod_right' a ro]
    exact congrArg (jacobiSym a) ta
  have right : J(b | t) = J(b | 1) := by
    rw [jacobiSym.mod_right' b to', jacobiSym.mod_right' b (by decide : Odd (1:ℕ))]
    exact congrArg (jacobiSym b) tb
  refine ⟨t,t4,?_⟩
  rw [jacobiSym.mul_left, left, right, hr, jacobiSym.one_right, mul_one]

theorem detect (n : ℕ) (hn : ¬ IsSquare n) :
    ∃ t : ℕ, t%4 = 1 ∧ J(n | t) = -1 := by
  induction n using Nat.recOnPrimeCoprime with
  | zero => exact (hn ⟨0,by simp⟩).elim
  | prime_pow p e hp =>
    obtain ⟨t,h4,ht⟩ := prime_symbol hp
    rcases Nat.even_or_odd e with h | h
    · obtain ⟨k,hk⟩ := h
      exact (hn ⟨p^k, by rw [hk,pow_add]⟩).elim
    · exact ⟨t,h4, by rw [Nat.cast_pow, jacobiSym.pow_left, ht, h.neg_one_pow]⟩
  | coprime a b _ _ co iha ihb =>
    by_cases h : IsSquare a
    · rw [mul_comm]
      exact extend_symbol co.symm (ihb fun h' => hn (h.mul h'))
    · exact extend_symbol co (iha h)

theorem prime_test (n : ℕ) (hn : ¬ IsSquare n) :
    ∃ p : ℕ, p.Prime ∧ ∀ r : Fin p, r.val^2 % p ≠ n % p := by
  obtain ⟨t,_,ht⟩ := detect n hn
  obtain ⟨p,hp,_,h⟩ := jacobiSym.eq_neg_one_at_prime_divisor_of_eq_neg_one ht
  refine ⟨p,hp,?_⟩
  intro r he
  apply ZMod.nonsquare_of_jacobiSym_eq_neg_one h
  refine ⟨(r.val : ZMod p),?_⟩
  rw [Int.cast_natCast, ← pow_two, ← Nat.cast_pow, ZMod.natCast_eq_natCast_iff']
  exact he.symm

theorem factor_pair {s l w : ℕ} (big : 5*s < l)
    (dif : (l-s)^2 = w*w + 4*(s*l)) :
    ∃ x y : ℕ, x*y = s^2 ∧ l = 3*s + (x+2*y) := by
  let t := l-3*s
  have lt : l = t + 3*s := by omega
  have le : l-s = t + 2*s := by omega
  rw [le, lt] at dif
  have tt : t^2 = w^2 + 8*s^2 := by nlinarith only [dif]
  have wt : w ≤ t := by nlinarith [Nat.zero_le (8*s^2)]
  have parity (x : ℕ) : x^2%2 = x%2 := by
    rw [Nat.pow_mod]
    rcases Nat.mod_two_eq_zero_or_one x with e|e <;> rw [e]
  have par := parity t
  rw [tt] at par
  have pw := parity w
  let a := (t-w)/2
  let b := (t+w)/2
  have tab : t = a+b := by omega
  have ba : b = a+w := by omega
  have ab : a*b = 2*s^2 := by
    rw [tab,ba] at tt
    rw [ba]
    nlinarith only [tt]
  have two : 2 ∣ a*b := ⟨s^2,ab⟩
  rcases Nat.prime_two.dvd_mul.mp two with ⟨y,hy⟩ | ⟨y,hy⟩
  · refine ⟨b,y,?_,by omega⟩
    rw [hy] at ab
    nlinarith only [ab]
  · refine ⟨a,y,?_,by omega⟩
    rw [hy] at ab
    nlinarith only [ab]

theorem parameters {s l w : ℕ} (big : 5*s < l) (co : s.Coprime l)
    (dif : (l-s)^2 = w*w + 4*(s*l)) :
    ∃ u v : ℕ, s = u*v ∧ l = (u+v)*(u+2*v) ∧ Odd u := by
  obtain ⟨x,y,xy,le⟩ := factor_pair big dif
  have cop : x.Coprime y := by
    have cs := co
    rw [le,Nat.coprime_mul_right_add_right] at cs
    have dx := Nat.gcd_dvd_left x y
    have dy := Nat.gcd_dvd_right x y
    apply Nat.eq_one_of_dvd_one
    rw [← (cs.pow_left 2).gcd_eq_one, ← xy]
    exact Nat.dvd_gcd (dvd_mul_of_dvd_left dx y) (dvd_add dx (dvd_mul_of_dvd_right dy 2))
  have unit {a b : ℕ} (h : a.Coprime b) : IsUnit (gcd a b) := by
    change IsUnit (Nat.gcd a b)
    rw [h.gcd_eq_one]
    exact isUnit_one
  obtain ⟨u,ux⟩ := exists_eq_pow_of_mul_eq_pow (unit cop) xy
  obtain ⟨v,vy⟩ := exists_eq_pow_of_mul_eq_pow (unit cop.symm) ((mul_comm y x).trans xy)
  rw [ux,vy,← mul_pow] at xy
  have su : s = u*v := Nat.pow_left_injective (by decide : 2 ≠ 0) xy.symm
  have lu : l = (u+v)*(u+2*v) := by rw [le,ux,vy,su]; ring
  refine ⟨u,v,su,lu,?_⟩
  rcases Nat.even_or_odd u with ⟨j,hj⟩ | ho
  · have ds : 2 ∣ s := ⟨j*v,by rw [su,hj]; ring⟩
    have dl : 2 ∣ l := ⟨(u+v)*(j+v),by rw [lu,hj]; ring⟩
    have := Nat.dvd_gcd ds dl
    rw [co.gcd_eq_one] at this
    omega
  · exact ho

theorem interior_bound {u v : ℕ} (hu : 3 ≤ u) (hv : 2 ≤ v) :
    4*((u+v)*(u+2*v)) ≤ (u*v)^2+12*(u*v)+32 := by
  zify at hu hv ⊢
  have a : (0 : ℤ) ≤ (u : ℤ)^2 - 8 := by nlinarith
  have b : (0 : ℤ) ≤ (v : ℤ)^2 - 4 := by nlinarith
  nlinarith only [mul_nonneg a b]

-- Boundary families u = 1 or v = 1.
def H1 : Prop := ∀ i : ℕ, 120 < i → 12 ∣ i → ∀ k s : ℕ, 1 < k → 0 < s →
  Nat.fib i ≠ k^2 * (s*((s+1)*(2*s+1))) ∧ Nat.fib i ≠ k^2 * (s*((s+1)*(s+2)))

-- Interior families with the stronger upper bound on the larger factor.
def H2 : Prop := ∀ i : ℕ, 120 < i → 12 ∣ i → ∀ k u v : ℕ, 1 < k → 3 ≤ u → 2 ≤ v →
  Odd u → Nat.Coprime (u*v) ((u+v)*(u+2*v)) → 5*(u*v) < (u+v)*(u+2*v) →
  4*((u+v)*(u+2*v)) ≤ (u*v)^2+12*(u*v)+32 →
  Nat.fib i ≠ k^2 * ((u*v)*((u+v)*(u+2*v)))

theorem main : H1 → H2 → OMA.R_mse_5153990_R1_H2_R1.H2 := by
  intro boundary interior i hi hd k s l hk hs big co fib ge
  apply prime_test
  rintro ⟨w,hw⟩
  have dif : (l-s)^2 = w*w + 4*(s*l) := by omega
  obtain ⟨u,v,su,lu,odd⟩ := parameters big co dif
  by_cases hu : u = 1
  · have sv : s = v := by simpa [hu] using su
    apply (boundary i hi hd k s hk hs).1
    rw [fib,lu,hu,sv]
    ring
  by_cases hv : v = 1
  · have se : s = u := by simpa [hv] using su
    apply (boundary i hi hd k s hk hs).2
    rw [fib,lu,hv,se]
  have h3 : 3 ≤ u := by have := Nat.odd_iff.mp odd; omega
  have h2 : 2 ≤ v := by
    have : v ≠ 0 := by intro ez; simp [su,ez] at hs
    omega
  rw [su,lu] at co big fib
  exact interior i hi hd k u v hk h3 h2 odd co big (interior_bound h3 h2) fib

end OMA.R_mse_5153990_R1_H2_R1_H2_R1
