import OMAReductions.R_oeis_a254576_R1_H2_R1
import Mathlib

-- Reduction oeis-a254576.R1.H2.R1.H2.R2
-- Credit: @Falcury

/-!
Remove the two largest primes q < r of a least counterexample n = Rqr.
Writing h = c φ(R) − R, the equation gives

  (h(q−1) − R)(h(r−1) − R) = R² + h(R+1).

Both factors are positive. If the smaller one d were 1, then r = Rq+2,
and Rq itself would be a smaller counterexample. In fact 1 < d < R.
Telescoping over odd primes below q gives 3R² ≤ (q−1)φ(R)². Hence
3Rh < 2φ(R)², 4h < φ(R) and c = floor(R/φ(R))+1. Thus the remaining tests involve
only R and proper divisors of an explicit integer, with neither a free
multiplier nor a search over two additional primes.
-/

namespace OMA.R_oeis_a254576_R1_H2_R1_H2_R2

open Finset

/-- When h = 1 the divisors come from the third cyclotomic polynomial.
Here R + 2 must be composite by minimality. -/
def H1 : Prop :=
  ∀ R d : ℕ, Squarefree R → ¬ 2 ∣ R → R % 3 = 2 → 15 * R.totient < 4 * R →
    R.totient ∣ R + 1 → ¬ (R + 2).Prime →
    1 < d → d < R → d ∣ R ^ 2 + R + 1 → d % 3 = 1 →
    let q := R + d + 1
    let r := R + (R ^ 2 + R + 1) / d + 1
    (∀ t ∈ R.primeFactors, t < q) →
    q.Prime → r.Prime → ¬ (R * q * r + 2).Prime

/-- Otherwise the two complementary divisors lie in the same residue
class modulo the distance to the next multiple of φ(R). -/
def H2 : Prop :=
  ∀ R d : ℕ, Squarefree R → ¬ 2 ∣ R → ¬ 3 ∣ R → 15 * R.totient < 4 * R →
    let h := R.totient - R % R.totient
    let T := R ^ 2 + h * (R + 1)
    1 < h → 3 * R * h < 2 * R.totient ^ 2 → 1 < d → d < R → d ∣ T →
    h ∣ R + d → h ∣ R + T / d →
    let q := (R + d) / h + 1
    let r := (R + T / d) / h + 1
    (∀ t ∈ R.primeFactors, t < q) →
    q.Prime → r.Prime → ¬ (R * q * r + 2).Prime

/-- Squaring the Euler factors lets the product telescope at spacing two. -/
lemma telescoping (s : Finset ℕ) {b : ℕ} (hb : 5 ≤ b) (ho : b % 2 = 1)
    (hs : ∀ t ∈ s, 5 ≤ t ∧ t % 2 = 1 ∧ t < b) :
    3 * (∏ t ∈ s, t) ^ 2 ≤ (b - 2) * (∏ t ∈ s, (t - 1)) ^ 2 := by
  induction s using Finset.induction_on_max generalizing b with
  | empty => simp; omega
  | insert p s big ih =>
    obtain ⟨hp, hop, hpb⟩ := hs p (mem_insert_self ..)
    have h := ih hp hop (by
      intro t ht
      obtain ⟨ht1, ht2, _⟩ := hs t (mem_insert_of_mem ht)
      exact ⟨ht1, ht2, big t ht⟩)
    have fresh : p ∉ s := fun hmem => (big p hmem).false
    have hc : p ^ 2 * (p - 2) ≤ (b - 2) * (p - 1) ^ 2 := by
      calc
        _ ≤ p * (p - 1) ^ 2 := by
          obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
          rw [hk, show k + 2 - 1 = k + 1 by omega, Nat.add_sub_cancel]
          nlinarith
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    rw [prod_insert fresh, prod_insert fresh, mul_pow, mul_pow]
    calc
      _ = p ^ 2 * (3 * (∏ t ∈ s, t) ^ 2) := by ring
      _ ≤ p ^ 2 * ((p - 2) * (∏ t ∈ s, (t - 1)) ^ 2) := Nat.mul_le_mul_left _ h
      _ ≤ _ := by rw [← mul_assoc, ← mul_assoc (b - 2)]; exact Nat.mul_le_mul_right _ hc

private lemma ratio {R q : ℕ} (hR : Squarefree R) (h2 : ¬ 2 ∣ R)
    (h3 : ¬ 3 ∣ R) (hq : 5 ≤ q) (ho : q % 2 = 1)
    (hmax : ∀ t ∈ R.primeFactors, t < q) :
    3 * R ^ 2 ≤ (q - 1) * R.totient ^ 2 := by
  have he := Nat.prod_primeFactors_of_squarefree hR
  have ht := Nat.totient_eq_div_primeFactors_mul R
  rw [he, Nat.div_self (Nat.pos_of_ne_zero hR.ne_zero), one_mul] at ht
  have h := telescoping R.primeFactors hq ho (by
    intro t h
    obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp h
    have h2' : t ≠ 2 := by rintro rfl; contradiction
    have h3' : t ≠ 3 := by rintro rfl; contradiction
    have h4 : t ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ pr)
    have := pr.two_le
    exact ⟨by omega, Nat.odd_iff.mp (pr.odd_of_ne_two h2'), hmax t h⟩)
  rw [he, ← ht] at h
  exact h.trans (Nat.mul_le_mul_right _ (by omega))

private lemma peel {N : ℕ} (hN : 1 < N) (hs : Squarefree N) :
    ∃ B t : ℕ, N = B * t ∧ t.Prime ∧ (∀ u ∈ B.primeFactors, u < t) := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show N ≠ 1 by omega)
  have hn : N.primeFactors.Nonempty := ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩⟩
  let t := N.primeFactors.max' hn
  obtain ⟨ht, htN, _⟩ := Nat.mem_primeFactors.mp (max'_mem _ hn)
  obtain ⟨B, hB⟩ := htN
  have he : N = B * t := hB.trans (mul_comm _ _)
  refine ⟨B, t, he, ht, ?_⟩
  intro u hu
  obtain ⟨hu', hdu, _⟩ := Nat.mem_primeFactors.mp hu
  have huN : u ∣ N := he.symm ▸ dvd_mul_of_dvd_left hdu t
  have hle : u ≤ t := le_max' _ u (Nat.mem_primeFactors.mpr ⟨hu', huN, by omega⟩)
  apply lt_of_le_of_ne hle
  intro heq
  have hco := Nat.coprime_of_squarefree_mul (show Squarefree (B * t) by rwa [← he])
  exact (ht.coprime_iff_not_dvd.mp hco.symm) (show t ∣ B by rw [← heq]; exact hdu)

private lemma split {N c : ℕ} (hs : Squarefree N) (hc : 4 ≤ c)
    (he : N + 1 = N.totient * c) :
    ∃ R q r : ℕ, N = R * q * r ∧ q.Prime ∧ r.Prime ∧ q < r ∧
      (∀ u ∈ R.primeFactors, u < q) := by
  have hn : 1 < N := by
    have := Nat.mul_le_mul_left c (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hs.ne_zero))
    rw [mul_comm N.totient c] at he
    omega
  obtain ⟨B, r, hB, hr, hmax⟩ := peel hn hs
  have hb : 1 < B := by
    by_contra! h
    have : B = 1 := by
      by_contra hne
      rw [show B = 0 by omega, zero_mul] at hB
      omega
    rw [this, one_mul] at hB
    rw [hB, Nat.totient_prime hr] at he
    have := Nat.mul_le_mul_left (r - 1) hc
    have := hr.two_le
    omega
  have hbs := (Nat.squarefree_mul_iff.mp (show Squarefree (B * r) by rwa [← hB])).2.1
  obtain ⟨R, q, hR, hq, hmax'⟩ := peel hb hbs
  exact ⟨R, q, r, by rw [← hR, ← hB], hq, hr, hmax q
    (Nat.mem_primeFactors.mpr ⟨hq, by rw [hR]; exact dvd_mul_left _ _, by omega⟩), hmax'⟩

/-- The factorisation is exact. Keeping d*b and e*a avoids subtraction
in the descent to the smaller candidate. -/
private lemma pair {R A a b : ℕ} (hR : 0 < R) (ha : 4 ≤ a) (hab : a + 2 ≤ b)
    (he : R * (a + 1) * (b + 1) + 1 = A * a * b) :
    ∃ h d e : ℕ, A = R + h ∧ 0 < h ∧ 0 < d ∧ d < R ∧
      R + d = h * a ∧ R + e = h * b ∧ d * b = R * (a + 1) + 1 ∧
      d * e = R ^ 2 + h * (R + 1) := by
  have hh : R < A := by
    by_contra! h
    have := Nat.mul_le_mul_right b (Nat.mul_le_mul_right a h)
    nlinarith
  obtain ⟨h, rfl⟩ := Nat.exists_eq_add_of_le hh.le
  have hp : 0 < h := by omega
  have hsum : h * a * b = R * a + R * b + R + 1 := by nlinarith
  have hd : R < h * a := by
    by_contra! hle
    have := Nat.mul_le_mul_right b hle
    omega
  have he' : R ≤ h * b := hd.le.trans (Nat.mul_le_mul_left h (by omega))
  obtain ⟨d, hd'⟩ := Nat.exists_eq_add_of_le hd.le
  obtain ⟨e, he''⟩ := Nat.exists_eq_add_of_le he'
  have hdp : 0 < d := by omega
  have hdb : d * b = R * (a + 1) + 1 := by rw [hd'] at hsum; nlinarith
  have hlt : d < R := by
    by_contra! hle
    have hh := Nat.mul_le_mul hle hab
    have hR' : R ≤ 1 := by nlinarith
    have hA : R = 1 := by omega
    subst R
    have hh' : d = 1 := by
      by_contra hne
      have := Nat.mul_le_mul_right b (show 2 ≤ d by omega)
      nlinarith
    subst d
    have : 4 ≤ h * a := (show 1 * 4 ≤ h * a from Nat.mul_le_mul hp ha)
    omega
  have hde : d * e = R ^ 2 + h * (R + 1) := by
    have h₁ := congrArg (fun z : ℕ => d * z) he''
    have h₂ := congrArg (fun z : ℕ => h * z) hdb
    have h₃ := congrArg (fun z : ℕ => R * z) hd'
    change d * (h * b) = d * (R + e) at h₁
    change h * (d * b) = h * (R * (a + 1) + 1) at h₂
    change R * (h * a) = R * (R + d) at h₃
    nlinarith only [h₁, h₂, h₃]
  exact ⟨h, d, e, rfl, hp, hdp, hlt, hd'.symm, he''.symm, hdb, hde⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/proofs/DescartesNumber.descartes_cubeFree_not_dvd_three_primeFactors_gt_million.lean#L30-L53 (via LTS Wiki)
private theorem cyclotomic_prime_mod_three {p q : ℕ} (hq : q.Prime)
    (h : q ∣ p ^ 2 + p + 1) : q = 3 ∨ q % 3 = 1 := by
  let : Fact q.Prime := ⟨hq⟩
  have hz : (p : ZMod q) ^ 2 + p + 1 = 0 := by
    exact_mod_cast (ZMod.natCast_eq_zero_iff _ q).mpr h
  by_cases h1 : (p : ZMod q) = 1
  · left
    have hz3 : (3 : ZMod q) = 0 := by norm_num [h1] at hz ⊢; exact hz
    have hd := (ZMod.natCast_eq_zero_iff 3 q).mp (by exact_mod_cast hz3)
    exact (Nat.prime_three.eq_one_or_self_of_dvd q hd).resolve_left hq.ne_one
  · right
    have hpow : (p : ZMod q) ^ 3 = 1 := by
      linear_combination ((p : ZMod q) - 1) * hz
    have hp0 : (p : ZMod q) ≠ 0 := by
      intro hz0
      simp [hz0] at hz
    have ho := orderOf_dvd_of_pow_eq_one hpow
    have ho3 := (Nat.prime_three.eq_one_or_self_of_dvd _ ho).resolve_left
      (orderOf_eq_one_iff.not.mpr h1)
    have hd := ZMod.orderOf_dvd_card_sub_one hp0
    rw [ho3] at hd
    rw [Nat.dvd_iff_mod_eq_zero] at hd
    have hq2 := hq.two_le
    omega

private lemma divisor_residue {R d : ℕ} (h : d ∣ R ^ 2 + R + 1) :
    d % 3 ≠ 2 := by
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro h2
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (show d ≠ 1 by omega)
    have hmod := cyclotomic_prime_mod_three hp (hd.trans h)
    obtain ⟨k, rfl⟩ := hd
    have hk : 0 < k := by
      by_contra! hle
      simp [show k = 0 by omega] at h2
    have hlt : k < p * k := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hk
    have hk2 := ih k hlt ((dvd_mul_left k p).trans h)
    rw [Nat.mul_mod] at h2
    rcases hmod with h3 | h1
    · simp [h3] at h2
    · rw [h1, one_mul, Nat.mod_mod] at h2
      contradiction

private lemma unit_residue {R d e q r : ℕ} (h3 : ¬ 3 ∣ R)
    (hq : q.Prime) (hr : r.Prime) (hp : (R * q * r + 2).Prime)
    (hq5 : 5 ≤ q) (hqr : q < r) (hd : R + d + 1 = q) (he : R + e + 1 = r)
    (hde : d * e = R ^ 2 + R + 1) : R % 3 = 2 ∧ d % 3 = 1 ∧ e % 3 = 1 := by
  have hd2 := divisor_residue (R := R) (d := d) ⟨e, hde.symm⟩
  have he2 := divisor_residue (R := R) (d := e) ⟨d, hde.symm.trans (mul_comm _ _)⟩
  have np : ∀ t : ℕ, t.Prime → 3 < t → t % 3 ≠ 0 := by
    intro t ht hlt heq
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three ht).mp (Nat.dvd_of_mod_eq_zero heq)
    omega
  have q3 := np q hq (by omega)
  have r3 := np r hr (by omega)
  have hrp : 0 < R := by omega
  have hbig := Nat.mul_le_mul (Nat.mul_le_mul (show 1 ≤ R from hrp) hq5)
    (show 5 ≤ r by omega)
  have p3 := np _ hp (by omega)
  have hR : R % 3 = 2 := by
    by_contra h
    rw [Nat.add_mod, Nat.mul_mod, Nat.mul_mod R] at p3
    rw [show R % 3 = 1 by omega, show q % 3 = 2 by omega, show r % 3 = 2 by omega] at p3
    exact p3 (by decide)
  omega

private lemma distance {R h c a d : ℕ} (hR : 0 < R) (ha : 4 ≤ a) (hc : 4 ≤ c)
    (hh : 0 < h) (hd : d < R) (hA : R.totient * c = R + h)
    (hD : R + d = h * a) (hr : 3 * R ^ 2 ≤ a * R.totient ^ 2) :
    15 * R.totient < 4 * R ∧ 3 * R * h < 2 * R.totient ^ 2 ∧
    h = R.totient - R % R.totient := by
  have hphi := Nat.totient_pos.mpr hR
  have hlt : 3 * R * h < 2 * R.totient ^ 2 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le R)
    calc
      _ = h * (3 * R ^ 2) := by ring
      _ ≤ h * (a * R.totient ^ 2) := Nat.mul_le_mul_left _ hr
      _ = (R + d) * R.totient ^ 2 := by rw [hD, mul_assoc]
      _ < (2 * R) * R.totient ^ 2 := Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
      _ = _ := by ring
  have h4 := Nat.mul_le_mul_left h ha
  have hl := Nat.mul_le_mul_left R.totient hc
  have hlo : 8 * R.totient < 3 * R := by omega
  have hsmall : 4 * h < R.totient := by
    by_contra! hle
    nlinarith only [hlt, Nat.mul_le_mul hle hlo.le]
  refine ⟨by omega, hlt, ?_⟩
  have he : R = (R.totient - h) + (c - 1) * R.totient := by
    rw [Nat.sub_mul, one_mul, mul_comm c R.totient]
    omega
  have hm : R % R.totient = R.totient - h := by
    calc
      _ = ((R.totient - h) + (c - 1) * R.totient) % R.totient :=
        congrArg (· % R.totient) he
      _ = _ := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  omega

private lemma exclude (unitGap : H1) (larger : H2) {c : ℕ} (hc : 4 ≤ c)
    (N : ℕ) (hs : Squarefree N) (h3 : ¬ 3 ∣ N) (hp : (N + 2).Prime)
    (he : N + 1 = N.totient * c) : False := by
  induction N using Nat.strong_induction_on with
  | h N ih =>
    have h2 : ¬ 2 ∣ N := by
      have hh := Nat.odd_iff.mp (hp.odd_of_ne_two (by have := hs.ne_zero; omega))
      omega
    obtain ⟨R, q, r, hN, hq, hr, hqr, hmax⟩ := split hs hc he
    subst N
    obtain ⟨hcor, hsB, _⟩ := Nat.squarefree_mul_iff.mp hs
    obtain ⟨hcoq, hsR, _⟩ := Nat.squarefree_mul_iff.mp hsB
    have hR : 0 < R := Nat.pos_of_ne_zero hsR.ne_zero
    have hB : 0 < R * q := Nat.pos_of_ne_zero hsB.ne_zero
    have hBR : R * q < R * q * r := by
      simpa using Nat.mul_lt_mul_of_pos_left hr.one_lt hB
    have hRB : R < R * q := by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hR
    have h3B : ¬ 3 ∣ R * q := fun h => h3 (dvd_mul_of_dvd_left h _)
    have h3R : ¬ 3 ∣ R := fun h => h3B (dvd_mul_of_dvd_left h _)
    have h2R : ¬ 2 ∣ R := fun h => h2 (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h _) _)
    have q5 : 5 ≤ q := by
      have hn2 : q ≠ 2 := fun e => h2 (dvd_mul_of_dvd_left (by rw [← e]; exact dvd_mul_left q R) _)
      have hn3 : q ≠ 3 := fun e => h3B (by rw [← e]; exact dvd_mul_left q R)
      have hn4 : q ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hq)
      have := hq.two_le
      omega
    have hgap : q + 2 ≤ r := by
      have := Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))
      have := Nat.odd_iff.mp (hr.odd_of_ne_two (by omega))
      omega
    obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hq.ne_zero
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hr.ne_zero
    rw [Nat.totient_mul hcor, Nat.totient_mul hcoq, Nat.totient_prime hq,
      Nat.totient_prime hr, Nat.succ_sub_one, Nat.succ_sub_one] at he
    have eq : R * (a + 1) * (b + 1) + 1 = R.totient * c * a * b :=
      he.trans (by ring)
    obtain ⟨h, d, e, hA, hh, hd, hdR, hD, hE, hdb, hde⟩ :=
      pair hR (by omega : 4 ≤ a) (by omega : a + 2 ≤ b) eq
    have hbound := ratio hsR h2R h3R q5 (Nat.odd_iff.mp (hq.odd_of_ne_two (by omega))) hmax
    rw [Nat.succ_sub_one] at hbound
    obtain ⟨hlo, hlt, hdist⟩ := distance hR (by omega : 4 ≤ a) hc hh hdR hA hD hbound
    have hd1 : 1 < d := by
      by_contra! hle
      have heq : d = 1 := by omega
      rw [heq, one_mul] at hdb
      have hpr : (R * (a + 1) + 2).Prime := by
        rwa [show R * (a + 1) + 2 = b.succ by omega]
      apply ih _ hBR hsB h3B hpr
      rw [Nat.totient_mul hcoq, Nat.totient_prime hq, Nat.succ_sub_one]
      calc
        _ = (R + h) * a := by rw [heq] at hD; nlinarith
        _ = _ := by rw [← hA]; ring
    have hdiv : (R ^ 2 + h * (R + 1)) / d = e := by
      rw [← hde, Nat.mul_div_cancel_left _ hd]
    by_cases hunit : h = 1
    · subst hunit
      have hcomp : ¬ (R + 2).Prime := by
        intro hpr
        exact ih R (hRB.trans hBR) hsR h3R hpr hA.symm
      rw [one_mul, ← add_assoc] at hde hdiv
      rw [one_mul] at hD hE
      obtain ⟨hmR, hmd, _⟩ := unit_residue h3R hq hr hp q5 hqr
        (congrArg Nat.succ hD) (congrArg Nat.succ hE) hde
      have ht := unitGap R d hsR h2R hmR hlo ⟨c, hA.symm⟩ hcomp hd1 hdR
        ⟨e, hde.symm⟩ hmd
      dsimp only at ht
      rw [hdiv, hD, hE] at ht
      exact ht hmax hq hr hp
    · have ht := larger R d hsR h2R h3R hlo
      dsimp only at ht
      rw [← hdist] at ht
      specialize ht (by omega) hlt hd1 hdR ⟨e, hde.symm⟩ ⟨a, hD⟩
        (by rw [hdiv]; exact ⟨b, hE⟩)
      rw [hdiv, hD, hE, Nat.mul_div_cancel_left _ hh, Nat.mul_div_cancel_left _ hh] at ht
      exact ht hmax hq hr hp

theorem main : H1 → H2 → OMA.R_oeis_a254576_R1_H2_R1.H2 := by
  intro unitGap larger p c hp hc hs h3 he
  have := hp.two_le
  exact exclude unitGap larger hc (p - 2) hs h3 (by rwa [Nat.sub_add_cancel this]) (by omega)

end OMA.R_oeis_a254576_R1_H2_R1_H2_R2
