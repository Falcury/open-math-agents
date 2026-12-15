import OMAReductions.R_arxiv_2604_17847_R1_H1_R1
import Mathlib.Dynamics.PeriodicPts.Lemmas

-- Reduction arxiv-2604.17847.R1.H1.R1.H2.R2 of step arxiv-2604.17847.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R2

open OMA.S_arxiv_2604_17847
open OMA.R_arxiv_2604_17847_R1_H1_R1

-- The zero-branch normalization below is adapted from Nutcasey,
-- arxiv-2604.17847.R1.H1.R1.H2.R1. Its module is a sibling reduction.
-- The Pisano period is the minimal period of the orbit of (0, 1).
private lemma pisano_dvd_of_return {q k : ℕ} (hk : q ∣ Nat.fib k)
    (hone : Nat.fib (k + 1) ≡ 1 [MOD q]) (hP : 0 < pisano q) :
    pisano q ∣ k := by
  let T := fun x : ZMod q × ZMod q => (x.2, x.1 + x.2)
  let x : ZMod q × ZMod q := (0, 1)
  have orbit (n : ℕ) : T^[n] x = ((Nat.fib n : ZMod q), (Nat.fib (n + 1) : ZMod q)) := by
    induction n with
    | zero => simp [x]
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      simp [T, Nat.fib_add_two]
  have ret (n : ℕ) : Function.IsPeriodicPt T n x ↔
      q ∣ Nat.fib n ∧ Nat.fib (n + 1) ≡ 1 [MOD q] := by
    change T^[n] x = x ↔ _
    rw [orbit]
    change (_, _) = (0, 1) ↔ _
    rw [Prod.mk.injEq, ZMod.natCast_eq_zero_iff, ← Nat.cast_one (R := ZMod q),
      ZMod.natCast_eq_natCast_iff]
  have periodic : 0 < pisano q ∧ ∀ n : ℕ, Nat.fib (n + pisano q) ≡ Nat.fib n [MOD q] :=
    Nat.sInf_mem (Nat.nonempty_of_pos_sInf
    (s := {j : ℕ | 0 < j ∧ ∀ n : ℕ, Nat.fib (n + j) ≡ Nat.fib n [MOD q]}) hP)
  have atP := (ret (pisano q)).mpr ⟨Nat.modEq_zero_iff_dvd.mp (by simpa using periodic.2 0),
      by simpa [Nat.add_comm] using periodic.2 1⟩
  let M := Function.minimalPeriod T x
  have pos : 0 < M := Function.minimalPeriod_pos_of_mem_periodicPts ⟨pisano q, hP, atP⟩
  have start := (ret M).mp (Function.isPeriodicPt_minimalPeriod T x)
  have eq : pisano q = M := by
    apply OMA.R_arxiv_2604_17847_R1.pisano_eq_of_certificate pos
        ⟨Nat.modEq_zero_iff_dvd.mpr start.1, start.2⟩
    intro j hj h
    have hd := ((ret j).mpr ⟨Nat.modEq_zero_iff_dvd.mp h.1, h.2⟩).minimalPeriod_dvd
    exact (Nat.not_le_of_lt j.isLt) (Nat.le_of_dvd hj hd)
  rw [eq]
  exact ((ret k).mpr ⟨hk, hone⟩).minimalPeriod_dvd

-- Cassini forces a return by four times the first zero.
private lemma pisano_dvd_four_rank {q : ℕ} (hP : 0 < pisano q) :
    pisano q ∣ 4 * rankOfApparition q := by
  let z := rankOfApparition q
  have first := fib_at_rank q
  have twice := first.trans (Nat.fib_dvd _ _ (dvd_mul_left z 2))
  have fourth := twice.trans (Nat.fib_dvd _ _ (dvd_mul_left (2*z) 2))
  have zero : (Nat.fib z : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr first
  have zero2 : (Nat.fib (2*z) : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr twice
  have det := congrArg (fun x : ZMod q => x^2) (signed_cassini q z)
  change (((Nat.fib (z+1) : ZMod q)^2 - (Nat.fib z : ZMod q) * Nat.fib (z+1) -
    (Nat.fib z : ZMod q)^2)^2) = _ at det
  have sign : (((-1 : ZMod q)^z)^2) = 1 := by
    rw [← pow_mul, Nat.mul_comm z 2, pow_mul, neg_one_sq, one_pow]
  have one : ((Nat.fib (z+1) : ZMod q)^2)^2 = 1 := by
    simpa [zero, sign] using det
  have ret : Nat.fib (2*(2*z)+1) ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, zero2, zero] using one
  rw [show 4*z = 2*(2*z) by omega]
  exact pisano_dvd_of_return fourth ret hP

-- Normalising by the common divisor leaves at most three positive residues.
private lemma zero_branch_residue {q r : ℕ} (hq : q.Prime) (hl : 53 < q)
    (hr : r < pisano q) (hrpos : 0 < r)
    (test : ∀ m : Fin (q * rankOfApparition q), 0 < m.val → m.val ≡ r [MOD pisano q] →
      q ∣ (Nat.fib m.val / Nat.fib (r.gcd (pisano q))).totient)
    (zero : q ∣ Nat.fib (r.gcd (pisano q))) :
    let z := rankOfApparition q
    pisano q = 4 * z ∧ r = 3 * z ∧ Odd z := by
  let P := pisano q
  let g := r.gcd P
  let z := rankOfApparition q
  have hP : 0 < P := Nat.zero_lt_of_lt hr
  have hg : 0 < g := Nat.gcd_pos_of_pos_right r hP
  have hzdg : z ∣ g := rank_dvd_iff_fib.mpr zero
  have hz : 0 < z := Nat.pos_of_dvd_of_pos hzdg hg
  have hrbound : r < q * z := hr.trans ((period_le_four_rank hP).trans_lt
    (Nat.mul_lt_mul_of_pos_right (by omega) hz))
  have different : r ≠ g := by
    intro he
    have bad := test ⟨r, hrbound⟩ hrpos (Nat.ModEq.refl r)
    change q ∣ (Nat.fib r / Nat.fib g).totient at bad
    rw [he, Nat.div_self (Nat.fib_pos.mpr hg), Nat.totient_one] at bad
    exact hq.not_dvd_one bad
  obtain ⟨a, ha⟩ : g ∣ r := Nat.gcd_dvd_left _ _
  obtain ⟨b, hb⟩ : g ∣ P := Nat.gcd_dvd_right _ _
  have hab : a < b := by
    apply Nat.lt_of_mul_lt_mul_left
    rwa [← ha, ← hb]
  have haone : a ≠ 1 := by
    intro h
    exact different (by simpa [h] using ha)
  have hapos : 0 < a := Nat.pos_of_ne_zero fun h => by simp [h, hrpos.ne'] at ha
  have cop : a.Coprime b := by
    have he : g = g * (a.gcd b) := calc
      g = r.gcd P := rfl
      _ = _ := by nth_rw 1 [ha, hb]; exact Nat.gcd_mul_left _ _ _
    exact Nat.eq_of_mul_eq_mul_left hg (by simpa using he.symm)
  have bdiv : b ∣ 4 := by
    exact Nat.dvd_of_mul_dvd_mul_left hg (show g * b ∣ g * 4 from by
      rw [← hb, mul_comm g 4]
      exact (pisano_dvd_four_rank hP).trans (Nat.mul_dvd_mul_left 4 hzdg))
  have bpos : 0 < b := hab.trans' hapos
  have bchoices : b = 1 ∨ b = 2 ∨ b = 4 := by
    have bound := Nat.le_of_dvd (by decide : 0 < 4) bdiv
    interval_cases b <;> simp_all
  have beq : b = 4 := by omega
  have aeq : a = 3 := by
    have hne : a ≠ 2 := by
      intro h
      rw [h, beq] at cop
      exact (by decide : ¬ Nat.Coprime 2 4) cop
    omega
  have gz : g = z := by
    have bound : P ≤ 4 * z := period_le_four_rank hP
    rw [hb, beq, mul_comm] at bound
    exact Nat.le_antisymm (by omega) (Nat.le_of_dvd hg hzdg)
  have pEq : pisano q = 4 * z := by simpa [beq, gz, mul_comm] using hb
  have rEq : r = 3 * z := by simpa [aeq, gz, mul_comm] using ha
  refine ⟨pEq, rEq, ?_⟩
  by_contra hn
  have even : Even z := Nat.not_odd_iff_even.mp hn
  have first := fib_at_rank q
  have twice := first.trans (Nat.fib_dvd _ _ (dvd_mul_left z 2))
  have zz : (Nat.fib z : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff ..).mpr first
  have det := signed_cassini q z
  change (Nat.fib (z+1) : ZMod q)^2 - (Nat.fib z : ZMod q) * Nat.fib (z+1) -
    (Nat.fib z : ZMod q)^2 = _ at det
  have sq : (Nat.fib (z+1) : ZMod q)^2 = 1 := by
    simpa [zz, even.neg_one_pow] using det
  have ret : Nat.fib (2*z+1) ≡ 1 [MOD q] := by
    apply (ZMod.natCast_eq_natCast_iff ..).mp
    simpa [Nat.fib_two_mul_add_one, Nat.cast_add, Nat.cast_pow, zz] using sq
  have hdiv := Nat.le_of_dvd (show 0 < 2*z by omega) (pisano_dvd_of_return twice ret hP)
  omega

private lemma gcd_three_four_mul (d : ℕ) : (3 * d).gcd (4 * d) = d := by
  rw [Nat.gcd_mul_right]
  simp

-- A zero carry would make 3 and 5 represent the same square class.
private lemma nonzeroCarry {a h : ℕ} (ha : 0 < a) (hh : 0 < h) :
    3 * a^2 ≠ 5 * h^2 := by
  intro e
  have he := congrArg (fun m : ℕ => m.factorization 3) e
  have three : Nat.Prime 3 := by decide
  rw [Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_mul (by decide) (by positivity),
    Nat.factorization_pow, Nat.factorization_pow,
    Finsupp.add_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply,
    three.factorization_self, Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 3 ∣ 5),
    smul_eq_mul, smul_eq_mul] at he
  omega

-- A divisor 1 + aq leaves a cofactor bq - 3. Comparing coefficients
-- modulo q twice forces a nonzero carry between b and 3a.
private lemma carry {q h p X : ℕ} (hl : 53 < q) (hh : 0 < h)
    (hp : 1 < p) (hc : p ≡ 1 [MOD q]) (hp4 : 4*q ∣ p-1) (hdiv : p ∣ X)
    (hX : X + 3 = 5 * (q*h)^2) :
    q ≤ 5*h^2 + 2 := by
  obtain ⟨a,ha⟩ := hc.symm.dvd'
  have pe : p = q*a+1 := by omega
  have ap : 0 < a := by by_contra! h; simp [show a = 0 by omega] at pe; omega
  obtain ⟨c,rfl⟩ := hdiv
  have qb : q ∣ c+3 := by
    have e : p*c+3 ≡ c+3 [MOD q] := by simpa using (hc.mul_right c).add_right 3
    rw [hX] at e
    exact (e.dvd_iff (dvd_refl q)).mp (dvd_mul_of_dvd_right
      (dvd_pow (dvd_mul_right q h) (by decide : 2 ≠ 0)) _)
  obtain ⟨b,hb⟩ := qb
  have bp : 0 < b := by by_contra! h; simp [show b = 0 by omega] at hb
  have key : a*c+b = 5*h^2*q := by
    apply Nat.eq_of_mul_eq_mul_left (by omega : 0 < q)
    rw [pe] at hX
    nlinarith
  have balance : q*(a*b)+b = q*(5*h^2)+3*a := by
    nlinarith [congrArg (fun x => a*x) hb]
  by_contra! hlarge
  have smallA : a < q := by
    by_contra! hbig
    have hc' : q ≤ c+3 := by nlinarith
    have hb' : 5*h^2 + 3 ≤ q := by omega
    nlinarith [Nat.mul_le_mul_right c hbig, Nat.mul_le_mul_left q hc',
      Nat.mul_le_mul_right q hb']
  have smallB : b < q := by
    have hca : c ≤ a*c := Nat.le_mul_of_pos_left c ap
    have he : b*q < q*q := by nlinarith [Nat.mul_le_mul_right q (show 5*h^2+1 ≤ q by omega)]
    exact Nat.lt_of_mul_lt_mul_right he
  have ab : a*b % 4 = 0 := by
    have ha4 : 4 ∣ a := by
      rw [ha, Nat.mul_comm 4 q] at hp4
      exact Nat.dvd_of_mul_dvd_mul_left (by omega : 0 < q) hp4
    exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_left ha4 _)
  have parity : 5*h^2 % 4 = 0 ∨ 5*h^2 % 4 = 1 := by
    rw [Nat.mul_mod, Nat.pow_mod]
    have hb4 := Nat.mod_lt h (by decide : 0 < 4)
    interval_cases h % 4 <;> decide
  have eq : a*b = 5*h^2 := by
    by_contra ne
    rcases lt_or_gt_of_ne ne with hlo | hhi
    · have hlt : a*b + 1 ≤ 5*h^2 := by omega
      nlinarith [Nat.mul_le_mul_left q hlt]
    · have hgt : 5*h^2 + 3 ≤ a*b := by omega
      nlinarith [Nat.mul_le_mul_left q hgt]
  rw [eq] at balance
  have be : b = 3*a := by omega
  apply nonzeroCarry ap hh
  rw [be] at eq
  nlinarith

/-- Odd-index Lucas quotients at an odd base index. -/
def H1 : Prop :=
  ∀ d : ℕ, Odd d →
    let U := fun j : ℕ => Nat.fib (d*(2*j+1)) / Nat.fib d
    U 0 = 1 ∧ U 1 + 3 = 5 * Nat.fib d ^ 2 ∧
      ∀ j, U (j+2) + U j = (5 * Nat.fib d ^ 2 - 2) * U (j+1)

/-- The remaining arithmetic problem concerns prime factors of a recurrence
with an explicit initial segment covered and a lower bound on its cofactor.
Only the odd positions matter. -/
def H2 : Prop :=
  ∀ (q d h : ℕ) (U : ℕ → ℕ), q.Prime → 53 < q → Odd d →
    d = rankOfApparition q → pisano q = 4*d →
    ¬ q ∣ (Nat.fib (pisano q)).totient → ¬ pisano q ∣ 96 →
    Nat.fib d = q*h → 0 < h → q ≤ 5*h^2+2 →
    U 0 = 1 → U 1 + 3 = 5*(q*h)^2 →
    (∀ j, U (j+2) + U j = (5*(q*h)^2-2) * U (j+1)) →
    (∀ j, Odd j → 2*j+1 < q →
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ p ∣ U j) →
    ∃ j : ℕ, Odd j ∧ q < 2*j+1 ∧ ¬ q ∣ 2*j+1 ∧
      ∀ p : ℕ, p.Prime → p ≡ 1 [MOD q] → ¬ p ∣ U j

set_option maxHeartbeats 850000 in
theorem main : H1 → H2 → OMA.R_arxiv_2604_17847_R1_H1_R1.H2 := by
  intro recurrence escape q r hq hl hr hbad hout hlarge _ test
  dsimp only
  intro hzero
  let d := rankOfApparition q
  obtain ⟨hP, hrank, odd⟩ := zero_branch_residue hq hl hr (by omega) test hzero
  have hd : 0 < d := by omega
  have hpos : 0 < pisano q := by omega
  have common : r.gcd (pisano q) = d := by rw [hrank, hP, gcd_three_four_mul]
  rw [common, hrank] at test
  let U := fun j : ℕ => Nat.fib (d*(2*j+1)) / Nat.fib d
  have hcng (j : ℕ) (hj : Odd j) : d*(2*j+1) ≡ 3*d [MOD pisano q] := by
    rw [hP, mul_comm 4 d, mul_comm 3 d]
    apply Nat.ModEq.mul_left'
    obtain ⟨k,hk⟩ := hj
    change (2*j+1)%4 = 3%4
    omega
  have base (p : ℕ) (hp : p.Prime) (hc : p ≡ 1 [MOD q]) : ¬ p ∣ Nat.fib d := by
    intro h
    have dd : d ∣ pisano q := by rw [hP]; exact dvd_mul_left _ _
    exact hbad ((totient_witness_iff hq hpos).mpr
      (Or.inr ⟨p,hp,hc,h.trans (Nat.fib_dvd _ _ dd)⟩))
  have early (j : ℕ) (hj : Odd j) (hlt : 2*j+1 < q) :
      ∃ p : ℕ, p.Prime ∧ p ≡ 1 [MOD q] ∧ p ∣ U j := by
    have lt : d*(2*j+1) < q * rankOfApparition q := by
      change d*(2*j+1) < q*d
      rw [mul_comm q d]
      exact Nat.mul_lt_mul_of_pos_left hlt hd
    have pos : 0 < d*(2*j+1) := by positivity
    have has := test ⟨_,lt⟩ pos (hcng j hj)
    have full := has.trans (Nat.totient_dvd_of_dvd
      (Nat.div_dvd_of_dvd (Nat.fib_dvd _ _ (dvd_mul_right d (2*j+1)))))
    rcases (totient_witness_iff hq pos).mp full with sq | ⟨p,hp,hc,hf⟩
    · have bound := Nat.le_of_dvd pos (rank_dvd_iff_fib.mpr sq)
      rw [(first_square_after_period hq (by omega) hpos hbad).1] at bound
      exact (lt.not_ge bound).elim
    · rw [← fib_quotient_product d (2*j+1)] at hf
      exact ⟨p,hp,hc,(hp.dvd_mul.mp hf).resolve_left (base p hp hc)⟩
  obtain ⟨h,hh⟩ : q ∣ Nat.fib d := fib_at_rank q
  have hp : 0 < h := Nat.pos_of_mul_pos_left (show 0 < q*h by rw [← hh]; exact Nat.fib_pos.mpr hd)
  have laws : U 0 = 1 ∧ U 1 + 3 = 5 * Nat.fib d ^ 2 ∧
      ∀ j, U (j+2) + U j = (5 * Nat.fib d ^ 2 - 2) * U (j+1) := recurrence d odd
  rw [hh] at laws
  obtain ⟨p,hpr,hcon,hdiv⟩ := early 1 (by decide) (by omega)
  have hp4 : 4*q ∣ p-1 := by
    have div : p ∣ Nat.fib (d*(2*1+1)) :=
      hdiv.trans (Nat.div_dvd_of_dvd (Nat.fib_dvd _ _ (dvd_mul_right _ _)))
    exact aligned_odd_factor hq (by omega) hpr hcon (odd.mul (by decide)) div
  have screen := carry hl hp hpr.one_lt hcon hp4 hdiv laws.2.1
  obtain ⟨j,hj,_,hn,havoid⟩ := escape q d h U hq hl odd rfl hP hbad hout hh hp screen
    laws.1 laws.2.1 laws.2.2 early
  rw [common,hrank]
  refine ⟨2*j+1, by omega, hcng j hj, hn, ?_⟩
  intro p hpr hc hdiv
  have hf := (normalized_rank_test hd).mpr hdiv
  rw [← fib_quotient_product d (2*j+1)] at hf
  exact havoid p hpr hc ((hpr.dvd_mul.mp hf).resolve_left (base p hpr hc))

end OMA.R_arxiv_2604_17847_R1_H1_R1_H2_R2
