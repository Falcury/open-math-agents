import OMAReductions.R_oeis_a056921_R1_H2_R1_H1_R1

/-! Exact converse to the prime-obstruction reduction and the implication of a finite
prime-residue search for composite cofactors. -/

namespace AlternatingFactorialCofactors
open OMA.S_oeis_a056921
open OMA.R_oeis_a056921_R1_H2_R1_H1_R1

private theorem rough_lift (m : ℕ) (large : ∀ p : ℕ, p.Prime → p ∣ m → 999 < p) :
    ∀ d : ℕ, Odd d → 3 ≤ d → d ≤ 999 → d ≠ 5 → ¬ d ∣ 5*m := by
  intro d _ low high ne div
  have cop : Nat.Coprime d m := Nat.coprime_of_dvd fun p hp hd hm =>
    (not_lt_of_ge (Nat.le_trans (Nat.le_of_dvd (by omega) hd) high)) (large p hp hm)
  have := cop.dvd_mul_right.mp div
  rcases (Nat.dvd_prime (by decide : Nat.Prime 5)).mp this with h | h <;> omega

private theorem exclude_cofactor (step : OMA.R_oeis_a056921_R1_H2_R1.H1)
    (m : ℕ) (hm : 1 < m) (cls : m%4=1) (large : ∀ p : ℕ, p.Prime → p ∣ m → 999 < p) :
    ¬ m ∣ a (m-1) := by
  intro bad
  have odd : Odd m := Nat.odd_iff.mpr (by omega)
  have cop : Nat.Coprime 5 m :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
      (fun h => by have := large 5 (by decide) h; omega)
  have nbad := (lift_by_five m odd cop).mpr ⟨cls,bad⟩
  have composite : ¬ (5*m).Prime := Nat.not_prime_mul (by decide) (by omega)
  exact step (5*m) (Odd.mul (by decide : Odd 5) odd) (by omega) composite (dvd_mul_right ..)
    (rough_lift m large) nbad

/-- Each of the three prime obstructions individually follows from the original project step. -/
theorem step_iff_three : OMA.R_oeis_a056921_R1_H2_R1.H1 ↔ H1 ∧ H2 ∧ H3 := by
  constructor
  · intro step
    refine ⟨?_,?_,?_⟩
    · intro p hp big cls
      apply exclude_cofactor step p hp.one_lt cls
      intro q hq h
      simpa [(Nat.prime_dvd_prime_iff_eq hq hp).mp h] using big
    · intro p hp big cls
      have cs : p^2%4=1 := by rw [pow_two,product_mod_four,cls]
      apply exclude_cofactor step (p^2) (by nlinarith [hp.one_lt]) cs
      intro q hq h
      have e := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
      simpa [e] using big
    · intro p q hp hq bp bq cp cq zp zq
      by_contra ne
      have c : (p*q)%4=1 := by rw [product_mod_four,cp,cq]
      have size : 1 < p*q := by nlinarith [hp.one_lt,hq.one_lt]
      have large (r : ℕ) (hr : r.Prime) (h : r ∣ p*q) : 999 < r := by
        rcases hr.dvd_mul.mp h with u | v
        · exact (Nat.prime_dvd_prime_iff_eq hr hp).mp u ▸ bp
        · exact (Nat.prime_dvd_prime_iff_eq hr hq).mp v ▸ bq
      have pp := (residue p q 3 (hp.odd_of_ne_two (by omega)) (by decide) cq).mpr zp
      have qq := (residue q p 3 (hq.odd_of_ne_two (by omega)) (by decide) cp).mpr zq
      rw [Nat.mul_comm q p] at qq
      exact exclude_cofactor step (p*q) size c large
        (((Nat.coprime_primes hp hq).mpr ne).mul_dvd_of_dvd_of_dvd pp qq)
  · rintro ⟨h₁,h₂,h₃⟩
    exact OMA.R_oeis_a056921_R1_H2_R1_H1_R1.main h₁ h₂ h₃

/-- A residue test through B rules out any composite cofactor at most B²,
and more generally every cofactor with a tested prime factor. -/
theorem composite_cofactor_bound (B m : ℕ) (hm : 1 < m) (comp : ¬ m.Prime)
    (size : m ≤ B^2) (odd : Odd m)
    (rough : ∀ p : ℕ, p.Prime → p ∣ m → 999 < p)
    (checked : ∀ p : ℕ, p.Prime → 999 < p → p ≤ B → ¬ p ∣ a ((p%4)*p-1)) :
    ¬ 5*m ∣ a (5*m-1) := by
  intro bad
  have cop : Nat.Coprime 5 m :=
    (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 5)).mpr
      (fun h => by have := rough 5 (by decide) h; omega)
  obtain ⟨cls,mbad⟩ := (lift_by_five m odd cop).mp bad
  have hp := Nat.minFac_prime (show m ≠ 1 by omega)
  have hd := Nat.minFac_dvd m
  have small := Nat.minFac_sq_le_self (show 0 < m by omega) comp
  have lim : m.minFac ≤ B := (Nat.pow_le_pow_iff_left (by decide : 2 ≠ 0)).mp (small.trans size)
  exact checked m.minFac hp (rough _ hp hd) lim (divisor_residue cls hd mbad)

/-- The project’s earlier finite sieve discharges every non-rough cofactor. Thus the
prime checks also exclude all odd composite cofactors up to B² without a roughness hypothesis. -/
theorem all_composite_cofactors (B m : ℕ) (hm : 1 < m) (comp : ¬ m.Prime)
    (size : m ≤ B^2) (odd : Odd m)
    (checked : ∀ p : ℕ, p.Prime → 999 < p → p ≤ B → ¬ p ∣ a ((p%4)*p-1)) :
    ¬ 5*m ∣ a (5*m-1) := by
  by_cases rough : ∀ p : ℕ, p.Prime → p ∣ m → 999 < p
  · exact composite_cofactor_bound B m hm comp size odd rough checked
  · push Not at rough
    obtain ⟨p,hp,hd,small⟩ := rough
    intro bad
    have no := Odd.mul (by decide : Odd 5) odd
    by_cases five : p=5
    · subst p
      have divides : 25 ∣ 5*m := Nat.mul_dvd_mul_left 5 hd
      exact OMA.R_oeis_a056921_R1_H2_R1.key 25 (by decide) (by decide) (by decide)
        (by decide) no divides (divides.trans bad)
    · have ntwo : p ≠ 2 := by rintro rfl; exact odd.not_two_dvd_nat hd
      have divides : p ∣ 5*m := hd.trans (dvd_mul_left m 5)
      exact OMA.R_oeis_a056921_R1_H2_R1.key p (hp.odd_of_ne_two ntwo)
        (by have := hp.two_le; omega) small five no divides (divides.trans bad)

end AlternatingFactorialCofactors
