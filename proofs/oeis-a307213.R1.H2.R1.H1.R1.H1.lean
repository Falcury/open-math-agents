import OMAReductions.R_oeis_a307213_R1_H2_R1_H1_R1

-- Step oeis-a307213.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a307213.R1.H2.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ a b : ℕ, a ≤ 300 → a.Prime → b.Prime → a < b → a < 132000000000000000000 →     (∀ p : ℕ, a < p → p < b → ¬ p.Prime) → b - a ≤ 1854

theorem OMA.solution : OMA.R_oeis_a307213_R1_H2_R1_H1_R1.H1 := by
  intro a b ha _ _ _ _ gap
  have hb : b ≤ 307 := by
    by_contra! h
    exact gap 307 (by omega) h (by norm_num)
  omega
