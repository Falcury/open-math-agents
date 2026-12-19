import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1

/-! Recover the least prime and its full power by Euclidean division on the
remaining square. This leaves two prime interval tests indexed by the smaller root. -/

-- Reduction OeisA215926.conjecture_2.R1.H1.R1.H1.R3 of step OeisA215926.conjecture_2.R1.H1.R1.H1
-- Credit: @Falcury

namespace OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R3

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-- Division by the cofactor's deficiency recovers both the deleted prime
and a positive multiplier of the geometric sum. -/
theorem recover {p m s e : ℕ} (po : Odd p) (he : 0 < e)
    (eq : (∑ i ∈ range (e+1), p^i) * s + 1 = 2 * (p^e * m)) :
    let d := 2*m - s
    let r := 2*m % d
    2*m / d = p ∧ 0 < r ∧ 2*m = p*d + r ∧
      d = 1 + r * ∑ i ∈ range e, p^i ∧ s + 1 = p + p^e * r := by
  let g := ∑ i ∈ range e, p^i
  have gp : 0 < g := Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    ⟨0, mem_range.mpr he, by simp⟩
  have rel : g + p^e = p*g + 1 := by
    change (∑ i ∈ range e, p^i) + p^e = p * (∑ i ∈ range e, p^i) + 1
    rw [← sum_range_succ, sum_range_succ', mul_sum]
    simp only [pow_succ', pow_zero]
  rw [sum_range_succ] at eq
  change (g + p^e) * s + 1 = 2 * (p^e * m) at eq
  have lt : s < 2*m := by
    by_contra! h
    nlinarith only [eq, Nat.mul_le_mul_left (p^e) h, Nat.zero_le (g*s)]
  let d := 2*m - s
  have ds : d + s = 2*m := Nat.sub_add_cancel lt.le
  have bal : d + g * (p*d) = 1 + g * (2*m) := by
    nlinarith only [eq, congrArg (· * d) rel, congrArg ((g+p^e) * ·) ds]
  have dlo : 1 ≤ d := by omega
  have le : p*d ≤ 2*m := by
    by_contra! h
    have := Nat.mul_lt_mul_of_pos_left h gp
    omega
  let r := 2*m - p*d
  have split : 2*m = p*d + r := (Nat.add_sub_of_le le).symm
  have de : d = 1 + r*g := by
    nlinarith only [bal, congrArg (g * ·) split]
  have rp : 0 < r := by
    by_contra! h
    have hz : r = 0 := by omega
    rw [hz, zero_mul, add_zero] at de
    rw [hz, add_zero, de, mul_one] at split
    have := Nat.odd_iff.mp po
    omega
  have rd : r < d := by
    have := Nat.mul_le_mul_left r (show 1 ≤ g from gp)
    rw [mul_one] at this
    omega
  have quo : 2*m / d = p := Nat.div_eq_of_lt_le le (by rw [add_mul, one_mul]; omega)
  have rem : 2*m % d = r := by
    have h := Nat.mod_add_div (2*m) d
    rw [quo, mul_comm d p] at h
    omega
  change 2*m / d = p ∧ 0 < 2*m % d ∧ 2*m = p*d + 2*m % d ∧
    d = 1 + (2*m % d)*g ∧ s + 1 = p + p^e * (2*m % d)
  rw [rem]
  refine ⟨quo, rp, split, de, ?_⟩
  nlinarith only [ds, split, de, congrArg (p * ·) de, congrArg (r * ·) rel]

theorem square_remainder {p m d r : ℕ} (po : Odd p) (mo : Odd m)
    (rp : 0 < r) (split : 2*m = p*d + r) (de : d = 1 + r*(1+p)) : 3 ≤ r := by
  obtain ⟨k, hk⟩ := po
  obtain ⟨l, hl⟩ := mo
  by_contra! h
  have hr : r = 1 ∨ r = 2 := by omega
  rw [de, hk, hl] at split
  rcases hr with h1 | h2
  · rw [h1] at split
    have : 2 * (2*l+1) = 4*((k+1)^2) := by rw [split]; ring
    omega
  · rw [h2] at split
    have : 2 * (2*l+1) = 2*(4*k^2+7*k+3)+1 := by rw [split]; ring
    omega

/-- Delete the smallest prime from the root. When it occurs just once,
the remainder cannot be 1 or 2 and the deficiency is linear in it. -/
def H1 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c →
    let m := c^2
    let d := 2*m - σ 1 m
    let p := 2*m / d
    let r := 2*m % d
    p.Prime → p < c.minFac → 3 ≤ r → d = 1 + r*(1+p) →
    let n := p^2*m
    ∀ q : ℕ, q.Prime → 2^(n.log2+1) < q → 2*n ≤ q

/-- For higher multiplicity, the quotient w recovers the entire removed
prime power and the small remainder divides d−1. -/
def H2 : Prop :=
  ∀ c : ℕ, Odd c → 1 < c →
    let m := c^2
    let d := 2*m - σ 1 m
    let p := 2*m / d
    let r := 2*m % d
    let w := (σ 1 m + 1 - p) / r
    p.Prime → p < c.minFac → 0 < r → r ∣ d-1 →
    1 + r*(1+p+p^2+p^3) ≤ d → (∃ j : ℕ, 2 ≤ j ∧ w = p^(2*j)) →
    let n := w*m
    ∀ q : ℕ, q.Prime → 2^(n.log2+1) < q → 2*n ≤ q

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_2_R1_H1_R1.H1 := by
  intro one more b bo hb np eq
  let p := b.minFac
  let j := b.factorization p
  let c := b / p^j
  have bz : b ≠ 0 := by omega
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ b := Nat.minFac_dvd b
  have jp : 0 < j := hp.factorization_pos_of_dvd bz pd
  have bc : b = p^j*c := (Nat.ordProj_mul_ordCompl_eq_self b p).symm
  have co : p.Coprime c := Nat.coprime_ordCompl hp bz
  have cd : c ∣ b := Nat.ordCompl_dvd b p
  have po := bo.of_dvd_nat pd
  have oc := bo.of_dvd_nat cd
  have cl : 1 < c := by
    have cz : 0 < c := Nat.ordCompl_pos p bz
    have cn : c ≠ 1 := fun h => np p j hp jp (by simpa only [h, mul_one] using bc)
    omega
  have small : p < c.minFac := by
    have cm := Nat.minFac_dvd c
    have le : p ≤ c.minFac :=
      Nat.minFac_le_of_dvd (Nat.minFac_prime cl.ne').two_le (cm.trans cd)
    exact lt_of_le_of_ne le fun h => (hp.coprime_iff_not_dvd.mp co) (h.symm ▸ cm)
  have sq : b^2 = p^(2*j) * c^2 := by rw [bc, mul_pow, ← pow_mul, Nat.mul_comm j 2]
  rw [sq, isMultiplicative_sigma.map_mul_of_coprime ((co.pow_left _).pow_right _),
    sigma_one_apply_prime_pow hp] at eq
  obtain ⟨pq, rp, split, de, se⟩ := recover po (by omega : 0 < 2*j) eq
  rw [sq]
  by_cases hj : j = 1
  · rw [hj, mul_one] at de ⊢
    rw [sum_range_succ, sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at de
    specialize one c oc cl
    dsimp only at one
    rw [pq] at one
    exact one hp small (square_remainder po (oc.pow) rp split de) de
  · let r := 2*c^2 % (2*c^2 - σ 1 (c^2))
    have div : (σ 1 (c^2) + 1 - p) / r = p^(2*j) := by
      rw [se, Nat.add_sub_cancel_left]
      exact Nat.mul_div_cancel _ rp
    specialize more c oc cl
    dsimp only at more
    rw [pq, div] at more
    refine more hp small rp ?_ ?_ ⟨j, by omega, rfl⟩
    · exact ⟨∑ i ∈ range (2*j), p^i, by omega⟩
    · have h : (∑ i ∈ range 4, p^i) ≤ ∑ i ∈ range (2*j), p^i :=
        sum_le_sum_of_subset_of_nonneg (range_mono (by omega)) (by intros; omega)
      simp only [sum_range_succ, sum_range_zero, zero_add, pow_zero, pow_one] at h
      exact le_trans (Nat.add_le_add_left (Nat.mul_le_mul_left r h) 1) de.ge

end OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R3
