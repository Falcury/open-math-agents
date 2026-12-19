import OMAReductions.R_oeis_a214891_R1_H2_R2

-- Reduction oeis-a214891.R1.H2.R2.H1.R1 of step oeis-a214891.R1.H2.R2.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a214891_R1_H2_R2_H1_R1

/-!
Use one free quartic shift and a second one from 0, 1, 16.
Require opposite parity so the residual is 1 modulo four. In this
class it is enough to sieve out the small divisors that are 3 modulo
four, since every large such divisor has a small partner in that class.
An external sieve through four billion found three gaps in this
stronger test. The three representations are proved below.
-/

private lemma sieve {n : ℕ} (hm : n % 4 = 1)
    (hs : ∀ q : ℕ, q % 4 = 3 → q^2 ≤ n → ¬ q ∣ n) :
    ∃ a b : ℕ, n = a^2 + b^2 := by
  apply Nat.eq_sq_add_sq_iff.mpr
  intro q hq h3
  have hd := Nat.dvd_of_mem_primeFactors hq
  by_cases h : q^2 ≤ n
  · exact (hs q h3 h hd).elim
  obtain ⟨r, hr⟩ := hd
  have hr3 : r % 4 = 3 := by
    rw [hr, Nat.mul_mod, h3] at hm
    omega
  have hlt : r < q := by
    by_contra! hle
    exact h (by rw [hr, pow_two]; exact Nat.mul_le_mul_left q hle)
  exact (hs r hr3 (by rw [hr, pow_two]; exact Nat.mul_le_mul_right r hlt.le)
    ⟨q, hr.trans (Nat.mul_comm q r)⟩).elim

private lemma shifted (m c d : ℕ) (hm : m % 4 = 2)
    (hcd : (c+d) % 2 = 1) (hlt : c^4+d^4 < m)
    (hs : ∀ q : ℕ, q % 4 = 3 → q^2 ≤ m - (c^4+d^4) → m % q ≠ (c^4+d^4) % q) :
    ∃ a b c d : ℕ, m = a^2 + b^2 + c^4 + d^4 := by
  let n := m - (c^4+d^4)
  have he : n + (c^4+d^4) = m := Nat.sub_add_cancel hlt.le
  have h4 (t : ℕ) : t^4 % 4 = t%2 := by
    rw [Nat.pow_mod]
    have heq : t % 2 = t % 4 % 2 := by omega
    rw [heq]
    have hu : t % 4 < 4 := Nat.mod_lt _ (by decide)
    interval_cases t % 4 <;> decide
  have hn : n % 4 = 1 := by
    have hc := h4 c
    have hd := h4 d
    omega
  obtain ⟨a,b,hab⟩ := sieve hn (by
    intro q hq hle hd
    apply hs q hq hle
    rw [← he, Nat.add_mod, Nat.mod_eq_zero_of_dvd hd, zero_add, Nat.mod_mod])
  exact ⟨a,b,c,d,by omega⟩

/-- Sieve the shifts leaving the residual 1 modulo eight. -/
def H1 : Prop :=
  ∀ m : ℕ, 2000 < m → m % 8 = 2 → m ≠ 5042 → m ≠ 20794 →
    ∃ c d : ℕ, d ≤ 2 ∧ d < c ∧ (c+d) % 2 = 1 ∧ c^4+d^4 < m ∧
      ∀ q : ℕ, q % 4 = 3 → q^2 ≤ m - (c^4+d^4) → m % q ≠ (c^4+d^4) % q

/-- Sieve the shifts leaving the residual 5 modulo eight. -/
def H2 : Prop :=
  ∀ m : ℕ, 2000 < m → m % 8 = 6 → m ≠ 7198 →
    ∃ c d : ℕ, d ≤ 2 ∧ d < c ∧ (c+d) % 2 = 1 ∧ c^4+d^4 < m ∧
      ∀ q : ℕ, q % 4 = 3 → q^2 ≤ m - (c^4+d^4) → m % q ≠ (c^4+d^4) % q

theorem main : H1 → H2 → OMA.R_oeis_a214891_R1_H2_R2.H1 := by
  intro h1 h2 m hm hr _ _
  by_cases ha : m = 5042
  · exact ⟨55,44,0,3,by rw [ha]; decide⟩
  by_cases hb : m = 7198
  · exact ⟨75,14,6,3,by rw [hb]; decide⟩
  by_cases hc : m = 20794
  · exact ⟨141,24,4,3,by rw [hc]; decide⟩
  rcases (show m % 8 = 2 ∨ m % 8 = 6 by omega) with h | h
  · obtain ⟨c,d,_,_,hp,hl,hs⟩ := h1 m hm h ha hc
    exact shifted m c d hr hp hl hs
  · obtain ⟨c,d,_,_,hp,hl,hs⟩ := h2 m hm h hb
    exact shifted m c d hr hp hl hs

end OMA.R_oeis_a214891_R1_H2_R2_H1_R1
