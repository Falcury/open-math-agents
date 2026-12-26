import OMAReductions.R_oeis_a247834_R2_H2_R1

-- Step oeis-a247834.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a247834.R2.H2.R1
-- Credit: @Falcury
-- H1 := ∀ p q : ℕ, p ≤ 300 → p.Prime → q.Prime → 5 ≤ p → p < q →     (∀ r : ℕ, r.Prime → p < r → q ≤ r) →     (p^3).sqrt.primeCounting + 2 ≤ (q^3).sqrt.primeCounting

-- Trial division need only run to the integer square root.
private def primeTest (n : ℕ) : Bool :=
  decide (2 ≤ n ∧ ∀ m : ℕ, 2 ≤ m → m ≤ n.sqrt → ¬ m ∣ n)

private lemma primeTest_spec (n : ℕ) : primeTest n = true ↔ n.Prime := by
  rw [primeTest, decide_eq_true_eq, Nat.prime_def_le_sqrt]

/-- Look ahead by at most `fuel` integers. Exhaustion returns a lower bound,
so the search for the next prime after p needs no assumption on prime gaps. -/
private def scanPrime : ℕ → ℕ → ℕ
  | 0, m => m
  | k + 1, m => if primeTest m then m else scanPrime k (m + 1)

private lemma scanPrime_le {q : ℕ} (hq : q.Prime) (k m : ℕ) (hm : m ≤ q) :
    scanPrime k m ≤ q := by
  induction k generalizing m with
  | zero => exact hm
  | succ k ih =>
    rw [scanPrime]
    simp only [primeTest_spec]
    split
    · exact hm
    · have hne : m ≠ q := by rintro rfl; contradiction
      exact ih _ (by omega)

private lemma count_jump {x y r : ℕ} (hr : r.Prime) (hx : x < r) (hy : r ≤ y) :
    x.primeCounting < y.primeCounting :=
  (Nat.monotone_primeCounting' hx).trans_lt
    ((Nat.count_lt_count_succ_iff.2 hr).trans_le
      (Nat.monotone_primeCounting' (Nat.succ_le_succ hy)))

-- Check two intervening primes instead of evaluating both prime counts.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
private theorem small_witnesses :
    ∀ p : ℕ, p < 301 → 5 ≤ p → primeTest p →
      let r := scanPrime 24 ((p^3).sqrt + 1)
      let s := scanPrime 24 (r+1)
      primeTest r ∧ primeTest s ∧ (p^3).sqrt < r ∧ r < s ∧ s^2 ≤ (scanPrime 14 (p+1))^3 := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a247834_R2_H2_R1.H1 := by
  intro p q hp300 hp hq hp5 hpq _
  obtain ⟨hr, hs, hlo, hrs, hhi⟩ :=
    small_witnesses p (by omega) hp5 ((primeTest_spec _).2 hp)
  have first := count_jump ((primeTest_spec _).1 hr) hlo le_rfl
  have second := count_jump ((primeTest_spec _).1 hs) hrs (Nat.le_sqrt'.2
    (hhi.trans (Nat.pow_le_pow_left (scanPrime_le hq 14 _ hpq) 3)))
  omega
