import OMAReductions.R_oeis_a056851_R1_H1_R1_H1_R1_H1_R1

-- Step oeis-a056851.R1.H1.R1.H1.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a056851.R1.H1.R1.H1.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ n k : ℕ, n ≤ 300 → 257 ≤ k → Even n → n % 128 = 0 → n % 9 = 0 →     n % 5 = 0 → (n % 7 = 0 ∨ n % 7 = 1 ∨ n % 7 = 6) →     n ^ 3 - n ≠ k.factorial

theorem OMA.solution : OMA.R_oeis_a056851_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro n k hn hk _ _ _ _ _
  exact ne_of_lt (calc
    n ^ 3 - n ≤ n ^ 3 := Nat.sub_le _ _
    _ ≤ 300 ^ 3 := Nat.pow_le_pow_left hn _
    _ < Nat.factorial 11 := by decide
    _ ≤ k.factorial := Nat.factorial_le (by omega))
