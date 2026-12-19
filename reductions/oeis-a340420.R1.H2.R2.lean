import OMAReductions.R_oeis_a340420_R1
import Mathlib

/-!
Credit: @Falcury
Source: https://oeis.org/A340420

Compress a journey to its odd prime visits. The next such visit, if any, is
the first prime binary prefix of 3p+1 after deleting at least one bit.
d counts the bits removed. A cycle must satisfy two close exponential
bounds, which exclude every length below twelve in the prime itinerary.
-/

namespace OMA.R_oeis_a340420_R1_H2_R2

open OMA.S_oeis_a340420

/-- Exclude closed prime itineraries in the residual numerical window. -/
def H1 : Prop := ∀ p d : ℕ → ℕ,
    (∀ i, 100 < p i ∧ (p i).Prime ∧ 0 < d i ∧
      p (i+1) = (3 * p i + 1) / 2 ^ d i ∧
      ∀ j, 0 < j → j < d i → ¬ ((3 * p i + 1) / 2 ^ j).Prime) →
    ∀ n : ℕ, 12 ≤ n →
      299 ^ n < 100 ^ n * 2 ^ (∑ i ∈ Finset.range n, d i) →
      100 ^ n * 2 ^ (∑ i ∈ Finset.range n, d i) < 301 ^ n →
      p n ≠ p 0

/-- On an injective prime itinerary, some prefix discards enough bits. -/
def H2 : Prop := ∀ p d : ℕ → ℕ,
    (∀ i, 100 < p i ∧ (p i).Prime ∧ 0 < d i ∧
      p (i+1) = (3 * p i + 1) / 2 ^ d i ∧
      ∀ j, 0 < j → j < d i → ¬ ((3 * p i + 1) / 2 ^ j).Prime) →
    Function.Injective p →
    ∃ n : ℕ, 0 < n ∧ 301 ^ n ≤ 100 ^ n * 2 ^ (∑ i ∈ Finset.range n, d i)

lemma cycleLength (n s : ℕ)
    (lo : 299 ^ n < 100 ^ n * 2 ^ s) (hi : 100 ^ n * 2 ^ s < 301 ^ n) :
    12 ≤ n := by
  by_contra! h
  have hs : s < 24 := by
    by_contra! ht
    have hh := Nat.pow_le_pow_right (n := 2) (by decide) ht
    have h' : 301 ^ n ≤ 100 ^ n * 2 ^ 24 := by
      have h₁ := Nat.pow_le_pow_left (show 301 ≤ 100 * 4 by decide) n
      rw [mul_pow] at h₁
      exact h₁.trans (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide : 0 < 4)
        (show n ≤ 11 by omega)).trans (by decide)))
    exact (not_lt_of_ge (h'.trans (Nat.mul_le_mul_left _ hh))) hi
  have test : ∀ a < 12, ∀ b < 24, 299 ^ a < 100 ^ a * 2 ^ b →
      ¬ 100 ^ a * 2 ^ b < 301 ^ a := by decide +kernel
  exact test n h s hs lo hi

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a340420.R1.H1.lean (via LTS Wiki)
set_option maxRecDepth 100000 in
private lemma large {n : ℕ} (h : 0 < n) (bad : ¬ ∃ k : ℕ, step^[k] n = 1) :
    100 < n := by
  have key : ∀ m < 101, 1 ≤ m → ∃ k < 37, step^[k] m = 1 := by decide +kernel
  by_contra! hle
  obtain ⟨k, -, hk⟩ := key n (by omega) h
  exact bad ⟨k, hk⟩

private lemma advance {n : ℕ} (bad : ¬ ∃ k : ℕ, step^[k] n = 1) :
    ¬ ∃ k : ℕ, step^[k] (step n) = 1 := by
  rintro ⟨k, hk⟩
  exact bad ⟨k+1, by rw [Function.iterate_succ_apply, hk]⟩

private lemma primePrefix (m : ℕ) (h : 0 < m) (bad : ¬ ∃ k : ℕ, step^[k] m = 1) :
    ∃ t : ℕ, 100 < m / 2^t ∧ (m / 2^t).Prime ∧
      (¬ ∃ k : ℕ, step^[k] (m / 2^t) = 1) ∧
      ∀ j < t, ¬ (m / 2^j).Prime := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    have hm := large h bad
    by_cases hp : m.Prime
    · exact ⟨0, by simpa using hm, by simpa using hp, by simpa using bad, by simp⟩
    have half : ¬ ∃ k : ℕ, step^[k] (m / 2) = 1 := by
      by_cases he : m % 2 = 0
      · simpa [step, he] using advance bad
      have hh : step (step m) = m / 2 := by
        rw [show step m = m-1 by simp [step, he, hp]]
        rw [step, if_pos (by omega)]
        omega
      rw [← hh]
      exact advance (advance bad)
    obtain ⟨t, ht, ht', hb, hj⟩ := ih (m/2) (by omega) (by omega) half
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ht ht' hb
    refine ⟨t+1, ht, ht', hb, ?_⟩
    rintro (_|j) hj'
    · simpa using hp
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hj j (by omega)


private lemma bounds (p d : ℕ → ℕ)
    (path : ∀ i, 100 < p i ∧ (p i).Prime ∧ 0 < d i ∧
      p (i+1) = (3 * p i + 1) / 2 ^ d i ∧
      ∀ j, 0 < j → j < d i → ¬ ((3 * p i + 1) / 2 ^ j).Prime)
    (n : ℕ) (hn : 0 < n) :
    299 ^ n * (p 0 + 1) < (100 ^ n * 2 ^ (∑ i ∈ Finset.range n, d i)) * (p n + 1) ∧
    (100 ^ n * 2 ^ (∑ i ∈ Finset.range n, d i)) * p n < 301 ^ n * p 0 := by
  induction n with
  | zero => omega
  | succ n ih =>
    let w := 100 ^ n * 2 ^ (∑ i ∈ Finset.range n, d i)
    have prev : 299 ^ n * (p 0 + 1) ≤ w * (p n + 1) ∧ w * p n ≤ 301 ^ n * p 0 := by
      by_cases h : n = 0
      · simp [w, h]
      exact ⟨(ih (by omega)).1.le, (ih (by omega)).2.le⟩
    obtain ⟨hp, -, -, he, -⟩ := path n
    have low : 299 * (p n + 1) < 100 * 2 ^ d n * (p (n+1) + 1) := by
      have hl := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 2 ^ d n)).mp
        (show (3 * p n + 1) / 2 ^ d n < p (n+1) + 1 by omega)
      linarith
    have high : 100 * 2 ^ d n * p (n+1) < 301 * p n := by
      have hu := Nat.div_mul_le_self (3 * p n + 1) (2 ^ d n)
      rw [← he] at hu
      linarith
    have hw : 0 < w := by unfold w; positivity
    rw [Finset.sum_range_succ, pow_add, pow_succ, pow_succ, pow_succ]
    constructor
    · calc
        _ = 299 * (299 ^ n * (p 0 + 1)) := by ring
        _ ≤ 299 * (w * (p n + 1)) := Nat.mul_le_mul_left _ prev.1
        _ = w * (299 * (p n + 1)) := by ring
        _ < w * (100 * 2 ^ d n * (p (n+1) + 1)) := (Nat.mul_lt_mul_left hw).mpr low
        _ = _ := by unfold w; ring
    · calc
        _ = w * (100 * 2 ^ d n * p (n+1)) := by unfold w; ring
        _ < w * (301 * p n) := (Nat.mul_lt_mul_left hw).mpr high
        _ = 301 * (w * p n) := by ring
        _ ≤ 301 * (301 ^ n * p 0) := Nat.mul_le_mul_left _ prev.2
        _ = _ := by ring

private lemma distinct (h₁ : H1) (p d : ℕ → ℕ)
    (path : ∀ i, 100 < p i ∧ (p i).Prime ∧ 0 < d i ∧
      p (i+1) = (3 * p i + 1) / 2 ^ d i ∧
      ∀ j, 0 < j → j < d i → ¬ ((3 * p i + 1) / 2 ^ j).Prime) : Function.Injective p := by
  have never (i j : ℕ) (hij : i < j) : p i ≠ p j := by
    intro heq
    let q := fun t => p (i+t)
    let e := fun t => d (i+t)
    have walk : ∀ i, 100 < q i ∧ (q i).Prime ∧ 0 < e i ∧
      q (i+1) = (3 * q i + 1) / 2 ^ e i ∧
      ∀ j, 0 < j → j < e i → ¬ ((3 * q i + 1) / 2 ^ j).Prime := by
      intro t
      simpa only [q, e, Nat.add_assoc] using path (i+t)
    have ret : q (j-i) = q 0 := by
      simp only [q, Nat.add_zero, Nat.add_sub_of_le hij.le, heq]
    obtain ⟨a,b⟩ := bounds q e walk (j-i) (by omega)
    rw [ret] at a b
    have lo := Nat.lt_of_mul_lt_mul_right a
    have hi := Nat.lt_of_mul_lt_mul_right b
    exact h₁ q e walk (j-i) (cycleLength _ _ lo hi) lo hi ret
  intro i j h
  rcases lt_trichotomy i j with l | l | l
  · exact (never i j l h).elim
  · exact l
  · exact (never j i l h.symm).elim

theorem main : H1 → H2 → OMA.R_oeis_a340420_R1.H2 := by
  classical
  intro h₁ h₂ n _ hn
  by_contra hb
  let B := fun m : ℕ => 100 < m ∧ m.Prime ∧ (¬ ∃ k : ℕ, step^[k] m = 1)
  have ex : ∃ m, B m := by
    obtain ⟨t, h, hp, bad, -⟩ := primePrefix n hn hb
    exact ⟨_, h, hp, bad⟩
  have nextPrime : ∀ x : Subtype B, ∃ t : ℕ, 0 < t ∧ B ((3*x.val+1)/2^t) ∧
      ∀ j, 0 < j → j < t → ¬ ((3*x.val+1)/2^j).Prime := by
    rintro ⟨m, hm, hp, bad⟩
    change ∃ t : ℕ, 0 < t ∧ B ((3*m+1)/2^t) ∧
      ∀ j, 0 < j → j < t → ¬ ((3*m+1)/2^j).Prime
    have odd := hp.eq_two_or_odd.resolve_left (by omega)
    have eq : step m = 3*m+1 := by simp [step, hp, odd]
    have eq' : step (step m) = (3*m+1)/2 := by
      rw [eq, step, if_pos (by omega)]
    have b := advance (advance bad)
    rw [eq'] at b
    obtain ⟨t, ht, hq, badq, hj⟩ := primePrefix _ (by omega : 0 < (3*m+1)/2) b
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at ht hq badq
    refine ⟨t+1, by omega, ⟨ht,hq,badq⟩, ?_⟩
    rintro (_|j) hj' hlt
    · omega
    · rw [pow_succ', ← Nat.div_div_eq_div_mul]
      exact hj j (by omega)
  choose gap hg using nextPrime
  let move : Subtype B → Subtype B := fun x => ⟨_, (hg x).2.1⟩
  let start : Subtype B := ⟨Nat.find ex, Nat.find_spec ex⟩
  let f := fun i : ℕ => move^[i] start
  let p := fun i => (f i).val
  let d := fun i => gap (f i)
  have path : ∀ i, 100 < p i ∧ (p i).Prime ∧ 0 < d i ∧
      p (i+1) = (3 * p i + 1) / 2 ^ d i ∧
      ∀ j, 0 < j → j < d i → ¬ ((3 * p i + 1) / 2 ^ j).Prime := by
    intro i
    refine ⟨(f i).property.1, (f i).property.2.1, (hg (f i)).1, ?_, (hg (f i)).2.2⟩
    change (move^[i+1] start).val = _
    rw [Function.iterate_succ_apply']
  obtain ⟨k, hk, shift⟩ := h₂ p d path (distinct h₁ p d path)
  have hmin : p 0 ≤ p k := Nat.find_min' ex (f k).property
  exact (not_lt_of_ge (Nat.mul_le_mul shift hmin)) (bounds p d path k hk).2

end OMA.R_oeis_a340420_R1_H2_R2
