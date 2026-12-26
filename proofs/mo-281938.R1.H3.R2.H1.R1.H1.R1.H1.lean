import OMAReductions.R_mo_281938_R1_H3_R2_H1_R1_H1_R1

-- Step mo-281938.R1.H3.R2.H1.R1.H1.R1.H1: hypothesis H1 of reduction mo-281938.R1.H3.R2.H1.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ q a : ℕ, q ≤ 300 → q.Prime → 2 < q → 1 < a →     q < 2^a → 2^(2*a+1) < q^3 → (19 < q ∨ 16 < a) →     2^(28 * ((fun a : ℕ => ((fun a : ℕ => 2*a+1) : ℕ → ℕ) a * ((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a) : ℕ → ℕ) a) < q^(27 * ((fun a : ℕ => 3*(((fun a : ℕ => 4*a*(a+1)) : ℕ → ℕ) a)+1) : ℕ → ℕ) a) →     q^(24 * ((fun a : ℕ => 3*(((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^2+1) : ℕ → ℕ) a) < 2^(25 * ((fun a : ℕ => (((fun a : ℕ => 2*a+1) : ℕ → ℕ) a)^3) : ℕ → ℕ) a) →     ∃ u v : ℕ, 0 < v ∧       ((2^u * a^v < (a+1)^v ∧ 2^v < q^u) ∨        ((a+1)^v < 2^u * a^v ∧ q^u < 2^v))

-- For a fixed a, put the crossing point between the integers k and k+1.
-- The two fractions t/w and u/v work on the entire left and right rays.
private lemma bracket (a q k t w u v : ℕ)
    (cert : 0 < w ∧ (a+1)^w < 2^t * a^w ∧ k^t < 2^w ∧
            0 < v ∧ 2^u * a^v < (a+1)^v ∧ 2^v < (k+1)^u) :
    ∃ i j : ℕ, 0 < j ∧
      ((2^i * a^j < (a+1)^j ∧ 2^j < q^i) ∨
       ((a+1)^j < 2^i * a^j ∧ q^i < 2^j)) := by
  obtain ⟨hw, ht, hk, hv, hu, hl⟩ := cert
  rcases Nat.lt_or_ge k q with h|h
  · exact ⟨u, v, hv, Or.inl ⟨hu, hl.trans_le (Nat.pow_le_pow_left h _)⟩⟩
  · exact ⟨t, w, hw, Or.inr ⟨ht, (Nat.pow_le_pow_left h _).trans_lt hk⟩⟩

theorem OMA.solution : OMA.R_mo_281938_R1_H3_R2_H1_R1_H1_R1.H1 := by
  intro q a hq _ _ ha _ hpow _ _ _
  have small : a ≤ 11 := by
    by_contra! h
    have impossible := (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
      (show 25 ≤ 2*a+1 by omega)).trans_lt (hpow.trans_le (Nat.pow_le_pow_left hq 3))
    exact (by decide : ¬ (2:ℕ)^25 < 300^3) impossible
  interval_cases a
  · exact bracket 2 q 3 3 5 4 7 (by decide +kernel)
  · exact bracket 3 q 5 3 7 2 5 (by decide +kernel)
  · exact bracket 4 q 8 10 31 6 19 (by decide +kernel)
  · exact bracket 5 q 13 4 15 31 118 (by decide +kernel)
  · exact bracket 6 q 22 13 58 2 9 (by decide +kernel)
  · exact bracket 7 q 36 11 57 5 26 (by decide +kernel)
  · exact bracket 8 q 59 26 153 9 53 (by decide +kernel)
  · exact bracket 9 q 95 7 46 12 79 (by decide +kernel)
  · exact bracket 10 q 154 26 189 11 80 (by decide +kernel)
  · exact bracket 11 q 250 59 470 30 239 (by decide +kernel)
