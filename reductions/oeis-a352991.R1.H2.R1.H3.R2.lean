import OMAReductions.R_oeis_a352991_R1_H2_R1

/-! Strip trailing zeros from the known suffix and choose the largest base
among 2, 5 and 10 coprime to what remains. For every prime exponent
at least seven, the remaining digits determine a single residue of the
root. Only a bounded progression of larger candidates can survive. -/

-- Reduction oeis-a352991.R1.H2.R1.H3.R2 of step oeis-a352991.R1.H2.R1.H3
-- Credit: @Falcury

namespace OMA.R_oeis_a352991_R1_H2_R1_H3_R2

open OMA.S_oeis_a352991 OMA.R_oeis_a352991_R1 OMA.R_oeis_a352991_R1_H2_R1

/-- Strip complete trailing powers of ten before using the known digits. -/
theorem strip {b p D T : ℕ} (ht : 0 < T) (lt : T < 10^D)
    (tail : b^p ≡ T [MOD 10^D]) (hp : 0 < p) :
    ∃ z u : ℕ, b = 10^z*u ∧ ¬10 ∣ u ∧ z*p < D ∧
      10^(z*p) ∣ T ∧ u^p ≡ T/10^(z*p) [MOD 10^(D-z*p)] := by
  have bn : b ≠ 0 := by
    intro h
    rw [h, zero_pow hp.ne'] at tail
    exact (Nat.not_dvd_of_pos_of_lt ht lt) (Nat.modEq_zero_iff_dvd.mp tail.symm)
  obtain ⟨z,u,hu,hb⟩ := Nat.exists_eq_pow_mul_and_not_dvd bn 10 (by decide)
  rw [hb, mul_pow, ← pow_mul] at tail
  have k : z*p < D := by
    by_contra! h
    exact (Nat.not_dvd_of_pos_of_lt ht lt) ((tail.dvd_iff (dvd_refl _)).mp
      (dvd_mul_of_dvd_left (pow_dvd_pow _ h) _))
  have dm := pow_dvd_pow 10 k.le
  have div := (tail.dvd_iff dm).mp (dvd_mul_right _ _)
  refine ⟨z,u,hb,hu,k,div,?_⟩
  apply Nat.ModEq.mul_left_cancel' (by positivity : 10^(z*p) ≠ 0)
  rw [Nat.mul_div_cancel' div, ← pow_add, Nat.add_sub_of_le k.le]
  exact tail

theorem suffix_root {p u T d q : ℕ} (hp : p.Prime) (big : 7 ≤ p)
    (base : q = 2 ∨ q = 5 ∨ q = 10) (co : u.Coprime q)
    (tail : u^p ≡ T [MOD 10^d]) :
    ∃ e : ℕ, p*e ≡ 1 [MOD (q^d).totient] ∧ u % q^d = T^e % q^d := by
  have q10 : q ∣ 10 := by rcases base with rfl | rfl | rfl <;> decide
  have cop : p.Coprime 10 := hp.coprime_iff_not_dvd.mpr (by
    intro h
    have := hp.dvd_or_dvd (show p ∣ 2*5 from h)
    rcases this with h2 | h5
    · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
    · have := Nat.le_of_dvd (by decide : 0 < 5) h5; omega)
  have pd : p.Coprime (q^d).totient := by
    apply Nat.Coprime.of_dvd_right (Nat.totient_dvd_of_dvd (pow_dvd_pow_of_dvd q10 d))
    cases d with
    | zero => simp
    | succ d =>
      have val : (10 ^ (d+1) : ℕ).totient = 10^d * 4 := by
        rw [show (10:ℕ) = 2*5 by decide, mul_pow, mul_pow,
          Nat.totient_mul (((by decide : Nat.Coprime 2 5).pow_left _).pow_right _),
          Nat.totient_prime_pow_succ Nat.prime_two,
          Nat.totient_prime_pow_succ (by decide : Nat.Prime 5)]
        norm_num
        ring
      rw [val]
      exact Nat.Coprime.of_dvd_right (show 10^d*4 ∣ 10^(d+2) by
        rw [pow_add]
        exact Nat.mul_dvd_mul_left _ (by decide : 4 ∣ 10^2)) (cop.pow_right _)
  have qpos : 0 < q := by omega
  let e := p^((q^d).totient.totient-1)
  have pe : p*e ≡ 1 [MOD (q^d).totient] := by
    have h := Nat.totient_pos.mpr (Nat.totient_pos.mpr (show 0 < q^d by positivity))
    unfold e
    rw [← pow_succ', Nat.sub_add_cancel h]
    exact Nat.ModEq.pow_totient pd
  refine ⟨e, pe, ?_⟩
  obtain ⟨j,hj⟩ := pe.symm.dvd'
  have nz : 0 < e := pow_pos hp.pos _
  have ep : p*e = 1 + (q^d).totient*j := by have := Nat.mul_pos hp.pos nz; omega
  have h := (tail.of_dvd (pow_dvd_pow_of_dvd q10 d)).pow e
  rw [← pow_mul, ep, pow_add, pow_mul, pow_one] at h
  have g := ((Nat.ModEq.pow_totient (co.pow_right d)).pow j).mul_left u
  rw [one_pow, mul_one] at g
  exact g.symm.trans h

theorem choose_base {p u V d : ℕ} (hp : p.Prime) (big : 7 ≤ p)
    (hu : ¬10 ∣ u) (hd : 0 < d) (tail : u^p ≡ V [MOD 10^d]) :
    let q := if 5 ∣ V then 2 else if 2 ∣ V then 5 else 10
    ¬10 ∣ V ∧ ∃ e : ℕ, p*e ≡ 1 [MOD (q^d).totient] ∧ u % q^d = V^e % q^d := by
  have dt := dvd_pow_self 10 hd.ne'
  have r (l : ℕ) (hl : l.Prime) (hl10 : l ∣ 10) : l ∣ V ↔ l ∣ u := by
    rw [← tail.dvd_iff (hl10.trans dt)]
    exact ⟨hl.dvd_of_dvd_pow, fun h => h.trans (dvd_pow_self u hp.ne_zero)⟩
  have a := r 2 Nat.prime_two (by decide)
  have f := r 5 (by decide) (by decide)
  have two : ¬ 2 ∣ V → u.Coprime 2 := fun h =>
    (Nat.prime_two.coprime_iff_not_dvd.mpr (mt a.mpr h)).symm
  have five : ¬ 5 ∣ V → u.Coprime 5 := fun h =>
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr (mt f.mpr h)).symm
  dsimp only
  refine ⟨by omega, ?_⟩
  split
  · exact suffix_root hp big (Or.inl rfl) (two (by omega)) tail
  · split
    · exact suffix_root hp big (Or.inr (Or.inl rfl)) (five (by omega)) tail
    · exact suffix_root hp big (Or.inr (Or.inr rfl))
        ((two (by omega)).mul_right (five (by omega))) tail

/-- The canonical residue gives a single candidate for the root. -/
def H1 : Prop :=
  ∀ m r p : ℕ, 2 ≤ m → r < m → p.Prime → 7 ≤ p → m % 9 ∈ [0,1,4,7,8] →
    let T := concat (List.range' 1 (if r = 0 then m else r))
    let D := (Nat.digits 10 T).length
    let N := concat ((List.range' 1 m).rotate r)
    ∀ z : ℕ, z*p < D → 10^(z*p) ∣ T →
    let V := T / 10^(z*p)
    let Q := (if 5 ∣ V then 2 else if 2 ∣ V then 5 else 10)^(D-z*p)
    ¬10 ∣ V → ∀ e : ℕ, p*e ≡ 1 [MOD Q.totient] →
      N ≠ (10^z * (V^e % Q))^p

/-- All other candidates lie in a sparse progression with a bounded
positive index. This case is empty if the step to the p-th power exceeds N. -/
def H2 : Prop :=
  ∀ m r p : ℕ, 2 ≤ m → r < m → p.Prime → 7 ≤ p → m % 9 ∈ [0,1,4,7,8] →
    let T := concat (List.range' 1 (if r = 0 then m else r))
    let D := (Nat.digits 10 T).length
    let N := concat ((List.range' 1 m).rotate r)
    ∀ z : ℕ, z*p < D → 10^(z*p) ∣ T →
    let V := T / 10^(z*p)
    let Q := (if 5 ∣ V then 2 else if 2 ∣ V then 5 else 10)^(D-z*p)
    ¬10 ∣ V → ∀ e : ℕ, p*e ≡ 1 [MOD Q.totient] →
      ∀ j : ℕ, 0 < j → (10^z * Q * j)^p ≤ N →
        N ≠ (10^z * (V^e % Q + Q*j))^p

theorem main : H1 → H2 → OMA.R_oeis_a352991_R1_H2_R1.H3 := by
  intro single rest m r x b p hm hr hx hp big h9 _ _ _ _ eq
  subst x
  let T := concat (List.range' 1 (if r = 0 then m else r))
  let D := (Nat.digits 10 T).length
  have pos (i : ℕ) (hi : 0 < i) : 0 < concat (List.range' 1 i) := by
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
    rw [range'_snoc, concat_snoc]
    omega
  have ht : 0 < T := pos _ (by split <;> omega)
  have tail : b^p ≡ T [MOD 10^D] := by
    unfold Nat.ModEq
    rw [Nat.mod_eq_of_lt (by exact Nat.lt_base_pow_length_digits (by decide : 1 < 10) :
        T < 10^D)]
    exact tail_rot m r hr p b eq
  obtain ⟨z,u,hb,hu,k,div,h⟩ :=
    strip ht (Nat.lt_base_pow_length_digits (by decide : 1 < 10)) tail hp.pos
  let V := T / 10^(z*p)
  let Q : ℕ := (if 5 ∣ V then 2 else if 2 ∣ V then 5 else 10)^(D-z*p)
  obtain ⟨hv,e,pe,ue⟩ := choose_base hp big hu (by omega : 0 < D-z*p) h
  change u % Q = V^e % Q at ue
  have parts : b = 10^z * (V^e % Q + Q*(u/Q)) := by
    rw [← ue, Nat.mod_add_div, hb]
  rw [parts] at eq
  by_cases small : u/Q = 0
  · rw [small, mul_zero, add_zero] at eq
    exact single m r p hm hr hp big h9 z k div hv e pe eq
  · apply rest m r p hm hr hp big h9 z k div hv e pe (u/Q) (Nat.pos_of_ne_zero small) _ eq
    rw [eq, mul_assoc]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) _

end OMA.R_oeis_a352991_R1_H2_R1_H3_R2
