import OMAReductions.R_oeis_a047363_R1

-- Reduction oeis-a047363.R1.H2.R2 of step oeis-a047363.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a047363_R1_H2_R2

open Finset Nat

/-- A composite with all prime factors above p but smaller than (p+1)³
has exactly two prime factors with multiplicity. -/
private lemma twoFactors {p y : ℕ} (hy : 2 ≤ y) (h : ¬ y.Prime)
    (hs : p < y.minFac) (hb : y < (p+1)^3) :
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q ≤ r ∧ q*r = y := by
  let q := y.minFac
  let r := y / q
  have pq : q.Prime := minFac_prime (by omega)
  have qr : q ≤ r := minFac_le_div (by omega) h
  have eq : q*r = y := Nat.mul_div_cancel' (minFac_dvd y)
  refine ⟨q, r, pq, ?_, hs, qr, eq⟩
  have rp : 2 ≤ r := pq.two_le.trans qr
  by_contra np
  have small : q ≤ r.minFac := minFac_le_of_dvd
    (minFac_prime (by omega : r ≠ 1)).two_le ((minFac_dvd r).trans ⟨q, by rw [mul_comm, eq]⟩)
  have rs : q^2 ≤ r := (Nat.pow_le_pow_left small 2).trans (minFac_sq_le_self (by omega) np)
  apply (not_le_of_gt hb)
  calc
    (p+1)^3 ≤ q^3 := Nat.pow_le_pow_left hs 3
    _ = q * q^2 := by ring
    _ ≤ q*r := Nat.mul_le_mul_left q rs
    _ = y := eq

/-- Switching q=p+i moves the divisibility test from p³±c to i³∓c.
The noncube assumption is what ensures that the second quotient s
cannot vanish in the plus case. -/
private lemma switch {p q r c : ℕ} (hc : c < p) (hn : ∀ i : ℕ, c ≠ i^3)
    (hpq : p < q) (he : q*r+c = p^3 ∨ q*r = p^3+c) :
    let i := q-p
    ∃ s : ℕ, 0 < s ∧ r+s+p*i = p^2+i^2 ∧
      ((q*r+c = p^3 ∧ q*s = i^3+c) ∨ (q*r = p^3+c ∧ q*s+c = i^3)) := by
  intro i
  have hq : q = p+i := by unfold i; omega
  have idn : q*(p^2+i^2) = q*(p*i) + p^3 + i^3 := by rw [hq]; ring
  have hlt : r+p*i < p^2+i^2 := by
    by_contra! hle
    rcases hle.eq_or_lt with h | h
    · have h₀ : 0 < i^3 := pow_pos (by unfold i; omega) _
      rw [h, mul_add] at idn
      specialize hn i
      omega
    · have hh := Nat.mul_le_mul_left q (show p^2+i^2+1 ≤ r+p*i by omega)
      rw [mul_add q _ 1, mul_one, mul_add q r] at hh
      omega
  obtain ⟨s, hs⟩ := Nat.exists_eq_add_of_le hlt.le
  have hx : r+s+p*i = p^2+i^2 := by omega
  have hi : q*r+q*s = p^3+i^3 := by
    rw [hs, mul_add, mul_add q r] at idn
    omega
  exact ⟨s, by omega, hx, by omega⟩

/-- Infinitely often both cubic translates have least prime factor above
the input. This permits semiprimes on either or both sides. -/
def H1 : Prop := ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) →
    (m%7 = 2 ∨ m%7 = 3 ∨ m%7 = 4 ∨ m%7 = 5) →
    ∀ M : ℕ, ∃ p : ℕ, M < p ∧ p.Prime ∧ p < (p^3 - 6*m).minFac ∧ p < (p^3 + 6*m).minFac

/-- An upper bound for shifted divisor pairs (i,q). For each gap i, look
for prime divisors q of i³+c or i³−c in [X+i,2X+i). The identity
r+s+p*i=p²+i² recovers the cofactor r. The other translate must still
pass the sieve. If both sides are composite we allow both pairs in B.

The constant 9/10 leaves room for a union bound. It is conjectural. -/
def H2 : Prop := ∀ m : ℕ, 0 < m → (∀ k : ℕ, 6*m ≠ k^3) →
    (m%7 = 2 ∨ m%7 = 3 ∨ m%7 = 4 ∨ m%7 = 5) →
    ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
    let c := 6*m
    let R := (Ico X (2*X)).filter fun p =>
      p.Prime ∧ p < (p^3-c).minFac ∧ p < (p^3+c).minFac
    ∀ B : Finset (ℕ × ℕ), (∀ z ∈ B,
      let i := z.1
      let q := z.2
      let p := q-i
      0 < i ∧ X+i ≤ q ∧ q < 2*X+i ∧ p.Prime ∧ q.Prime ∧
        ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ 0 < s ∧ r+s+p*i = p^2+i^2 ∧
          ((q*s = i^3+c ∧ p < (q*r+2*c).minFac) ∨
           (q*s+c = i^3 ∧ p < (q*r-2*c).minFac))) →
      10 * B.card ≤ 9 * R.card

theorem main : H1 → H2 → OMA.R_oeis_a047363_R1.H2 := by
  intro lo hi m hm hn h7 fin
  obtain ⟨L, hL⟩ := fin.bddAbove
  obtain ⟨X₀, upper⟩ := hi m hm hn h7
  let c := 6*m
  obtain ⟨X, hX, hXP, hXm, hXp⟩ := lo m hm hn h7 (L+X₀+c)
  let R := (Ico X (2*X)).filter fun p =>
    p.Prime ∧ p < (p^3-c).minFac ∧ p < (p^3+c).minFac
  have pos : 0 < R.card :=
    card_pos.mpr ⟨X, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, hXP, hXm, hXp⟩⟩
  let W := fun z : ℕ × ℕ =>
    let i := z.1
    let q := z.2
    let p := q-i
    0 < i ∧ X+i ≤ q ∧ q < 2*X+i ∧ p.Prime ∧ q.Prime ∧
      ∃ r s : ℕ, r.Prime ∧ q ≤ r ∧ 0 < s ∧ r+s+p*i = p^2+i^2 ∧
        ((q*s = i^3+c ∧ p < (q*r+2*c).minFac) ∨
         (q*s+c = i^3 ∧ p < (q*r-2*c).minFac))
  have build (p : ℕ) (hp : p ∈ R) : ∃ z : ℕ × ℕ, z.2-z.1 = p ∧ W z := by
    obtain ⟨hI, pr, sm, sp⟩ := mem_filter.mp hp
    obtain ⟨hl, hu⟩ := mem_Ico.mp hI
    have hc : c < p := by omega
    have hp2 := pr.two_le
    have hlarge : c + 2 ≤ p^3 := by
      have hh := Nat.pow_le_pow_right (by omega : 0 < p) (by decide : 2 ≤ 3)
      nlinarith
    have hsize : p^3 + c < (p+1)^3 := by nlinarith
    obtain ⟨q, r, pq, rp, hq, qr, he⟩ :
        ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ p < q ∧ q ≤ r ∧
          (q*r+c = p^3 ∨ q*r = p^3+c) := by
      by_cases neg : (p^3-c).Prime
      · have np : ¬ (p^3+c).Prime := by
          intro h
          have hle : p ≤ L := hL (show p ∈ _ from ⟨pr, by change c < p^3; omega, neg, h⟩)
          omega
        obtain ⟨q,r,hq,hr,lt,le,e⟩ := twoFactors (by omega) np sp hsize
        exact ⟨q,r,hq,hr,lt,le,Or.inr e⟩
      · obtain ⟨q,r,hq,hr,lt,le,e⟩ := twoFactors (by omega) neg sm (by omega)
        exact ⟨q,r,hq,hr,lt,le,Or.inl (by omega)⟩
    obtain ⟨s, hs, hid, hd⟩ := switch hc hn hq he
    refine ⟨(q-p,q), by change q-(q-p) = p; omega, ?_⟩
    dsimp [W]
    rw [show q-(q-p) = p by omega]
    refine ⟨by omega, by omega, by omega, pr, pq, r, s, rp, qr, hs, hid, ?_⟩
    rcases hd with ⟨h, e⟩ | ⟨h, e⟩
    · exact Or.inl ⟨e, by rw [show q*r+2*c = p^3+c by omega]; exact sp⟩
    · exact Or.inr ⟨e, by rw [show q*r-2*c = p^3-c by omega]; exact sm⟩
  choose! f hf hw using build
  have inj : Set.InjOn f R := by
    intro p hp q hq h
    rw [← hf p hp, ← hf q hq, h]
  have hb := upper X (by omega) (R.image f) (by
    intro z hz
    obtain ⟨p, hp, rfl⟩ := mem_image.mp hz
    exact hw p hp)
  change 10 * (R.image f).card ≤ 9 * R.card at hb
  rw [Finset.card_image_of_injOn inj] at hb
  omega

end OMA.R_oeis_a047363_R1_H2_R2
