import OMAReductions.R_oeis_a338019_R1_H2_R1

-- Reduction oeis-a338019.R1.H2.R1.H2.R1 of step oeis-a338019.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a338019_R1_H2_R1_H2_R1

/-!
Sun, arXiv:2010.05775, Conjecture 6.9 (first assertion).
Use the norm of the Gaussian integer 3 + 10i to avoid prescribing
a residue class in a binary quadratic representation problem.
-/

lemma orient (a u : ℤ) (h : (109 : ℤ) ∣ a^2 + u^2) :
    ∃ b : ℤ, (b = u ∨ b = -u) ∧ (109 : ℤ) ∣ 10*a - 3*b := by
  have hp : Prime (109 : ℤ) := by norm_num
  have prod : (109 : ℤ) ∣ (10*a - 3*u) * (10*a + 3*u) := by
    obtain ⟨c, hc⟩ := h
    refine ⟨a^2 - 9*c, ?_⟩
    linear_combination -9 * hc
  rcases hp.dvd_or_dvd prod with hl | hr
  · exact ⟨u, Or.inl rfl, hl⟩
  · exact ⟨-u, Or.inr rfl, by simpa only [mul_neg, sub_neg_eq_add] using hr⟩

lemma recover (a u z w n : ℕ) (bound : 10*u ≤ 3*a)
    (norm : a^2 + u^2 + 109*(w^2 + z^2) = 109*n) :
    ∃ x y : ℕ, 3*x + 10*y = a ∧ n = x^2 + y^2 + z^2 + w^2 := by
  have hn : (a:ℤ)^2 + (u:ℤ)^2 + 109*((w:ℤ)^2 + (z:ℤ)^2) = 109*(n:ℤ) := by
    exact_mod_cast norm
  obtain ⟨b, hb, y, hy⟩ := orient a u
    ⟨(n:ℤ) - ((w:ℤ)^2 + (z:ℤ)^2), by linear_combination hn⟩
  have hb2 : b^2 = (u:ℤ)^2 := by rcases hb with rfl | rfl <;> ring
  have lo : 0 ≤ 3*(a:ℤ) + 10*b := by omega
  have yp : 0 ≤ y := by omega
  let x : ℤ := (3*(a:ℤ) + 10*b) / 109
  have hx : 109*x = 3*(a:ℤ) + 10*b := by unfold x; omega
  have xp : 0 ≤ x := by omega
  have ha : 3*x + 10*y = (a:ℤ) := by omega
  have he : 10*x - 3*y = b := by omega
  rw [← hb2, ← he, ← ha] at hn
  have eq : (n:ℤ) = x^2 + y^2 + (z:ℤ)^2 + (w:ℤ)^2 := by
    linarith only [hn]
  refine ⟨x.toNat, y.toNat, ?_, ?_⟩
  · zify
    simpa only [Int.toNat_of_nonneg xp, Int.toNat_of_nonneg yp] using ha
  · zify
    simpa only [Int.toNat_of_nonneg xp, Int.toNat_of_nonneg yp] using eq

/-- Finite exceptions to the narrower cone must be treated separately. -/
def H1 : Prop :=
  ∀ n : ℕ, 450 < n → n ≤ 3644 → ¬ 8 ∣ n →
    ∃ x y z w : ℕ, n = x^2 + y^2 + z^2 + w^2 ∧
      0 < 3*x + 10*y + 36*z ∧ IsSquare (3*x + 10*y + 36*z)

/-- Find a value of 109(n - z²) - (t² - 36z)² represented by u² + 109w².
The cone inequality guarantees nonnegative coordinates for either sign of u. -/
def H2 : Prop :=
  ∀ n : ℕ, 3644 < n → ¬ 8 ∣ n →
    ∃ z t a u w : ℕ, 0 < a ∧ a + 36*z = t^2 ∧ 10*u ≤ 3*a ∧
      a^2 + u^2 + 109*(w^2 + z^2) = 109*n

theorem main : H1 → H2 → OMA.R_oeis_a338019_R1_H2_R1.H2 := by
  intro small large n hn hd
  rcases le_or_gt n 3644 with hs | hl
  · exact small n hn hs hd
  obtain ⟨z, t, a, u, w, ha, ht, bound, norm⟩ := large n hl hd
  obtain ⟨x, y, eq, sum⟩ := recover a u z w n bound norm
  refine ⟨x, y, z, w, sum, by omega, t, ?_⟩
  rw [eq, ht, sq]

end OMA.R_oeis_a338019_R1_H2_R1_H2_R1
