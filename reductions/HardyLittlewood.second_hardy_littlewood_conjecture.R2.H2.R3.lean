import OMAReductions.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2

/-! Index primes from zero. A shortest block of k+1 consecutive primes
violating the expected width bound has k ≥ 19. Dropping each end in turn
forces both end gaps to be smaller than the gap from prime k−1 to prime k.
This also rules out a reference gap of two. -/

-- Reduction HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2.R3 of step HardyLittlewood.second_hardy_littlewood_conjecture.R2.H2
-- Credit: @Falcury

namespace OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R3

open scoped Nat.Prime
open Nat (nth)

/-- With a reference gap of four, the only obstruction is a pair of twin
prime pairs. The two starts must be exactly the (k−1)-indexed prime minus one apart. -/
def H1 : Prop :=
  ∀ i k : ℕ, 19 ≤ k → nth Nat.Prime k = nth Nat.Prime (k-1) + 4 →
    2 * (nth Nat.Prime (k-1) + 2) + 1 < nth Nat.Prime i →
    nth Nat.Prime (i+1) = nth Nat.Prime i + 2 → nth Nat.Prime (i+k) = nth Nat.Prime (i+k-1) + 2 →
    nth Nat.Prime (i+k-1) + 1 ≠ nth Nat.Prime i + nth Nat.Prime (k-1)

/-- For larger reference gaps only blocks whose every proper subblock
has the required width need testing. Both end gaps must be at least
two less than the reference gap. -/
def H2 : Prop :=
  ∀ i k : ℕ, 19 ≤ k → nth Nat.Prime (k-1) + 6 ≤ nth Nat.Prime k →
    2 * (nth Nat.Prime (i+k) + 1 - nth Nat.Prime i) + 1 < nth Nat.Prime i →
    (∀ a b : ℕ, i ≤ a → 0 < b → b < k → a+b ≤ i+k →
      nth Nat.Prime a + nth Nat.Prime b ≤ nth Nat.Prime (a+b) + 1) →
    nth Nat.Prime (i+1) + nth Nat.Prime (k-1) + 2 ≤ nth Nat.Prime i + nth Nat.Prime k →
    nth Nat.Prime (i+k) + nth Nat.Prime (k-1) + 2 ≤ nth Nat.Prime (i+k-1) + nth Nat.Prime k →
    nth Nat.Prime i + nth Nat.Prime k ≤ nth Nat.Prime (i+k) + 1

theorem idx (i : ℕ) : π (nth Nat.Prime i) = i + 1 := by
  change Nat.count Nat.Prime (nth Nat.Prime i + 1) = i+1
  rw [Nat.count_succ, if_pos (Nat.prime_nth_prime i)]
  exact congrArg (· + 1) (Nat.primeCounting'_nth_eq i)

theorem odd_at (i : ℕ) (hi : 0 < i) : nth Nat.Prime i % 2 = 1 := by
  have := Nat.add_two_le_nth_prime i
  exact (Nat.prime_nth_prime i).eq_two_or_odd.resolve_left (by omega)

theorem index_floor {i k : ℕ} (hk : 0 < k)
    (hx : 2 * (nth Nat.Prime (i+k) + 1 - nth Nat.Prime i) + 1 < nth Nat.Prime i)
    (bad : nth Nat.Prime (i+k) + 1 < nth Nat.Prime i + nth Nat.Prime k) : 19 ≤ k := by
  have inc : nth Nat.Prime i < nth Nat.Prime (i+k) := Nat.nth_strictMono Nat.infinite_setOfPred_prime (by omega)
  let y := nth Nat.Prime (i+k) + 1 - nth Nat.Prime i
  have big : 68 < y := by
    by_contra! h
    have low : 2 ≤ y := by unfold y; omega
    have hc := OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.short_interval
      (nth Nat.Prime i - 1) y low (by unfold y; omega) h
    rw [show nth Nat.Prime i - 1 + y = nth Nat.Prime (i+k) by unfold y; omega, idx,
      Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq] at hc
    have ho := Nat.monotone_primeCounting' (show y+1 ≤ nth Nat.Prime k by unfold y; omega)
    rw [Nat.primeCounting'_nth_eq] at ho
    change π y ≤ k at ho
    omega
  have ho := Nat.monotone_primeCounting' (show 68+1 ≤ nth Nat.Prime k by unfold y at big; omega)
  rw [Nat.primeCounting'_nth_eq] at ho
  exact le_trans (by decide : 19 ≤ π 68) ho

theorem width (tw : H1) (wide : H2) (k : ℕ) :
    ∀ i : ℕ, 0 < k → 2 * (nth Nat.Prime (i+k) + 1 - nth Nat.Prime i) + 1 < nth Nat.Prime i →
      nth Nat.Prime i + nth Nat.Prime k ≤ nth Nat.Prime (i+k) + 1 := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro i hk hx
    by_contra! h
    have big := index_floor hk hx h
    have mono : StrictMono (nth Nat.Prime) := Nat.nth_strictMono Nat.infinite_setOfPred_prime
    have sub : ∀ a b : ℕ, i ≤ a → 0 < b → b < k → a+b ≤ i+k →
        nth Nat.Prime a + nth Nat.Prime b ≤ nth Nat.Prime (a+b) + 1 := by
      intro a b ia hb bk ab
      apply ih b bk a hb
      have := mono.monotone ia
      have := mono.monotone ab
      omega
    have l := sub (i+1) (k-1) (by omega) (by omega) (by omega) (by omega)
    have r := sub i (k-1) le_rfl (by omega) (by omega) (by omega)
    rw [show i+1+(k-1) = i+k by omega] at l
    rw [show i+(k-1) = i+k-1 by omega] at r
    have ip : 0 < i := by
      by_contra! z
      have iz : i = 0 := by omega
      rw [iz, Nat.nth_prime_zero_eq_two, zero_add] at hx
      have := Nat.add_two_le_nth_prime k
      omega
    have a1 := odd_at i ip
    have a2 := odd_at (i+1) (by omega)
    have a3 := odd_at (i+k-1) (by omega)
    have a4 := odd_at (i+k) (by omega)
    have a5 := odd_at k hk
    have a6 := odd_at (k-1) (by omega)
    have f := mono (show i < i+1 by omega)
    have g := mono (show i+k-1 < i+k by omega)
    by_cases hw : nth Nat.Prime (k-1) + 6 ≤ nth Nat.Prime k
    · exact h.not_ge (wide i k big hw hx sub (by omega) (by omega))
    · exact tw i k big (by omega) (by omega) (by omega) (by omega) (by omega)

theorem main : H1 → H2 →
    OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2.H2 := by
  intro tw wide x y hy hx _
  by_contra! h
  have low : x+1 ≤ nth Nat.Prime (π x) := Nat.le_nth_count Nat.infinite_setOfPred_prime (x+1)
  have high : y+1 ≤ nth Nat.Prime (π y) := Nat.le_nth_count Nat.infinite_setOfPred_prime (y+1)
  have last : nth Nat.Prime (π x + π y) < x+y+1 := Nat.nth_lt_of_lt_count h
  have pos : 0 < π y := lt_of_lt_of_le (by decide : 0 < π 2)
    (Nat.monotone_primeCounting (by omega))
  have := width tw wide (π y) (π x) pos (by omega)
  omega

end OMA.R_HardyLittlewood_second_hardy_littlewood_conjecture_R2_H2_R3
