import OMAReductions.R_oeis_a093600_R1_H1_R1

-- Step oeis-a093600.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a093600.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ n e : ℕ, n ≤ 300 → 3 ≤ n → 4 ≤ e → (n : ℤ) ^ e ∣ OMA.S_oeis_a093600.a n →     (n : ℤ) ^ (e - 3) ∣       (∑ k ∈ (Finset.Icc 1 n).filter (fun k => Nat.Coprime k n ∧ 2 * k < n),         (1 : ℚ) / (((k : ℚ) * ((n : ℚ) - k)) ^ 2)).num

open Finset

/-- Add the terms from m down to 1 to an unreduced fraction x/y. -/
private def accumulate (n d : ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, x, y => (x,y)
  | m + 1, x, y =>
    if (m+1).gcd n = 1 then
      accumulate n d m (x * (m+1)^d + y) (y * (m+1)^d)
    else accumulate n d m x y

private theorem accumulate_spec (n d m x y : ℕ) (hy : y ≠ 0) :
    (accumulate n d m x y).2 ≠ 0 ∧
    ((accumulate n d m x y).1 : ℚ) / (accumulate n d m x y).2 =
      (x : ℚ) / y +
        ∑ k ∈ (Icc 1 m).filter (fun k => Nat.Coprime k n), (1 : ℚ) / (k : ℚ)^d := by
  induction m generalizing x y with
  | zero => simp [accumulate, hy]
  | succ m ih =>
    have hI : Icc 1 (m+1) = insert (m+1) (Icc 1 m) := by
      ext k
      simp only [mem_Icc, mem_insert]
      omega
    rw [hI, filter_insert, accumulate]
    by_cases h : Nat.Coprime (m+1) n
    · rw [if_pos h, if_pos (show (m+1).gcd n = 1 from h), sum_insert (by simp)]
      obtain ⟨hpos, heq⟩ := ih (x*(m+1)^d + y) (y*(m+1)^d) (by positivity)
      refine ⟨hpos, ?_⟩
      rw [heq]
      push_cast
      have hy' : (y : ℚ) ≠ 0 := by exact_mod_cast hy
      have hm : (m : ℚ) + 1 ≠ 0 := by positivity
      field_simp
      <;> ring
    · rw [if_neg h, if_neg (show (m+1).gcd n ≠ 1 from h)]
      exact ih x y hy

private theorem numerator_dvd (n d : ℕ) :
    (∑ k ∈ (Icc 1 n).filter (fun k => Nat.Coprime k n), (1 : ℚ) / (k : ℚ)^d).num ∣
      ((accumulate n d n 0 1).1 : ℤ) := by
  obtain ⟨hb, he⟩ := accumulate_spec n d n 0 1 (by decide)
  have dvd := Rat.num_dvd ((accumulate n d n 0 1).1 : ℤ) (Int.natCast_ne_zero.mpr hb)
  rw [Rat.divInt_eq_div] at dvd
  simp only [Int.cast_natCast] at dvd
  simp only [Nat.cast_zero, zero_div, zero_add] at he
  rw [he] at dvd
  exact dvd

set_option maxRecDepth 20000 in
set_option maxHeartbeats 6000000 in
private theorem small_check :
    ∀ n : ℕ, n < 301 → 3 ≤ n → (accumulate n 1 n 0 1).1 % n^4 ≠ 0 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a093600_R1_H1_R1.H1 := by
  intro n e hn hn3 he hd
  have divA : OMA.S_oeis_a093600.a n ∣ ((accumulate n 1 n 0 1).1 : ℤ) := by
    simpa only [OMA.S_oeis_a093600.a, pow_one] using numerator_dvd n 1
  have big : (n : ℤ)^4 ∣ ((accumulate n 1 n 0 1).1 : ℤ) :=
    (pow_dvd_pow (n : ℤ) he).trans (hd.trans divA)
  have bad : n^4 ∣ (accumulate n 1 n 0 1).1 := by exact_mod_cast big
  exact (small_check n (by omega) hn3 (Nat.dvd_iff_mod_eq_zero.mp bad)).elim
