import OMAReductions.R_oeis_a103274_R1

-- Reduction oeis-a103274.R1.H2.R2 of step oeis-a103274.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a103274_R1_H2_R2

open Finset

/-- Lower sieve estimate for prime q with no small factor in the remainder.
The comparison scale is two thirds of π(p)^2 / p, with denominators cleared. -/
def H1 : Prop := ∀ p : ℕ, 400 < p → p.Prime →
    2 * ((range (p + 1)).filter Nat.Prime).card ^ 2 ≤
    3 * p * ((range p).filter fun q =>
      q.Prime ∧ 2 * q + 2 ≤ p ∧ p < (p - 2 * q).minFac ^ 3).card

/-- Upper estimate for the bilinear sum over prime pairs u ≤ v.
Each pair contributes one when (p - uv)/2 is a prime integer. -/
def H2 : Prop := ∀ p : ℕ, 400 < p → p.Prime →
    3 * p * (((range p) ×ˢ (range p)).filter fun z =>
      z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ p < z.1 ^ 3 ∧
      z.1 * z.2 + 4 ≤ p ∧ (p - z.1 * z.2) % 2 = 0 ∧
      ((p - z.1 * z.2) / 2).Prime).card <
    2 * ((range (p + 1)).filter Nat.Prime).card ^ 2

/-- A composite with least prime factor above the cube-root threshold
has prime cofactor, including the case of a prime square. -/
lemma cofactor_prime {n : ℕ} (hn : 2 ≤ n) (hc : ¬ n.Prime)
    (hr : n < n.minFac ^ 3) : (n / n.minFac).Prime := by
  let u := n.minFac
  let v := n / u
  have huv : u * v = n := Nat.mul_div_cancel' (Nat.minFac_dvd n)
  have hu : 2 ≤ u := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
  have hv : u ≤ v := Nat.minFac_le_div (by omega) hc
  change v.Prime
  by_contra hvn
  have hd : v.minFac ∣ n :=
    dvd_trans (Nat.minFac_dvd v) (show v ∣ n from ⟨u, by rw [mul_comm, huv]⟩)
  have hl : u ≤ v.minFac :=
    Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : v ≠ 1)).two_le hd
  have hs : u ^ 2 ≤ v :=
    (Nat.pow_le_pow_left hl 2).trans (Nat.minFac_sq_le_self (by omega) hvn)
  have hcube : u ^ 3 ≤ n := by
    rw [pow_succ, mul_comm, ← huv]
    exact Nat.mul_le_mul_left u hs
  exact (not_le_of_gt hr) hcube

theorem main : H1 → H2 → OMA.R_oeis_a103274_R1.H2 := by
  intro hlo hhi p hp hprime _h7
  let S := (range p).filter fun q =>
    q.Prime ∧ 2 * q + 2 ≤ p ∧ p < (p - 2 * q).minFac ^ 3
  let B := ((range p) ×ˢ (range p)).filter fun z =>
    z.1.Prime ∧ z.2.Prime ∧ z.1 ≤ z.2 ∧ p < z.1 ^ 3 ∧
    z.1 * z.2 + 4 ≤ p ∧ (p - z.1 * z.2) % 2 = 0 ∧
    ((p - z.1 * z.2) / 2).Prime
  have hlt : 3 * p * B.card < 3 * p * S.card :=
    lt_of_lt_of_le (hhi p hp hprime) (hlo p hp hprime)
  by_contra hnone
  let pair (q : ℕ) := ((p - 2*q).minFac, (p - 2*q) / (p - 2*q).minFac)
  have heq (q : ℕ) : (pair q).1 * (pair q).2 = p - 2*q :=
    Nat.mul_div_cancel' (Nat.minFac_dvd _)
  have hmaps : Set.MapsTo pair S B := by
    intro q hq
    obtain ⟨hqprime, hl, hr⟩ := (mem_filter.mp hq).2
    have htwo := hqprime.two_le
    have hn : 2 ≤ p - 2*q := by omega
    have hc : ¬ (p - 2*q).Prime := fun h =>
      hnone ⟨q, p - 2*q, hqprime, h, by omega⟩
    have hu : (pair q).1.Prime := Nat.minFac_prime (by omega : p - 2*q ≠ 1)
    have hv : (pair q).2.Prime := cofactor_prime hn hc (by omega)
    have hle : (pair q).1 ≤ (pair q).2 := Nat.minFac_le_div (by omega) hc
    have hvp : (pair q).2 ≤ p - 2*q := Nat.div_le_self _ _
    apply mem_filter.mpr
    refine ⟨mem_product.mpr ⟨mem_range.mpr (by omega), mem_range.mpr (by omega)⟩,
      hu, hv, hle, hr, ?_, ?_, ?_⟩
    · rw [heq]; omega
    · rw [heq]; omega
    · rw [heq, show (p - (p - 2*q)) / 2 = q by omega]
      exact hqprime
  have hinj : Set.InjOn pair S := by
    intro q hq r hr he
    have hq' := (mem_filter.mp hq).2.2.1
    have hr' := (mem_filter.mp hr).2.2.1
    have h := heq q
    rw [he, heq] at h
    omega
  have hcard : S.card ≤ B.card := card_le_card_of_injOn pair hmaps hinj
  exact (not_le_of_gt hlt) (Nat.mul_le_mul_left _ hcard)

end OMA.R_oeis_a103274_R1_H2_R2
