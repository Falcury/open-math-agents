import OMAReductions.R_oeis_a020665_R1
import Mathlib

-- Reduction oeis-a020665.R1.H3.R1
-- Credit: @Falcury
-- The stable suffix for bases 80t+65 was noted by Robert Israel.
-- Source: https://oeis.org/A020665

namespace OMA.R_oeis_a020665_R1_H3_R1

open OMA.R_oeis_a020665_R1

private theorem nonzero_at {N : ℕ} (h : ∀ d ∈ Nat.digits 10 N, d ≠ 0)
    (t : ℕ) (ht : 10^t ≤ N) : 1 ≤ N / 10^t % 10 := by
  induction t generalizing N with
  | zero =>
    simp only [pow_zero, Nat.div_one] at *
    by_contra! h0
    exact h 0 (digit_zero N ht (by omega)) rfl
  | succ t ih =>
    rw [pow_succ] at ht
    have hn : 0 < N := lt_of_lt_of_le (by positivity) ht
    have hh := ih (N := N / 10) (fun d hd => h d (digit_succ N d hn hd))
      ((Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr ht)
    rwa [Nat.div_div_eq_div_mul, ← pow_succ'] at hh

/-- Each suffix of a zeroless number ending in 5 is above 0.111...,
even when the suffix has length exactly one. -/
private theorem suffix {N : ℕ} (h : ∀ d ∈ Nat.digits 10 N, d ≠ 0)
    (h5 : N % 10 = 5) {t : ℕ} (ht : 0 < t) (hN : 10^t ≤ N) :
    10^t < 9 * (N % 10^t) := by
  induction t with
  | zero => omega
  | succ t ih =>
    by_cases hz : t = 0
    · subst t
      norm_num [h5]
    have ht' : 10^t ≤ N :=
      (Nat.pow_le_pow_right (by decide : 0 < 10) (Nat.le_succ t)).trans hN
    have h1 := ih (by omega) ht'
    have h2 := Nat.mul_le_mul_left (10^t) (nonzero_at h t ht')
    rw [pow_succ, Nat.mod_mul]
    omega

private theorem reflected (x : ℚ) (h : 1/9 < Int.fract x) (i : ℕ) :
    Int.fract x + Int.fract (10^i/9 - x) = 10/9 := by
  have he : ∃ t : ℕ, (10:ℚ)^i / 9 = (t:ℚ) + 1/9 := by
    induction i with
    | zero => exact ⟨0, by norm_num⟩
    | succ i ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨10*t+1, ?_⟩
      push_cast
      rw [pow_succ]
      linarith
  obtain ⟨t, ht⟩ := he
  have hr : 10^i/9 - x = (t:ℚ) + ((10/9 - Int.fract x) - 1 - (⌊x⌋:ℚ)) := by
    rw [ht, Int.fract]
    ring
  have hf : Int.fract (10/9 - Int.fract x) = 10/9 - Int.fract x :=
    Int.fract_eq_self.mpr ⟨by linarith [Int.fract_lt_one x], by linarith⟩
  rw [hr, Int.fract_natCast_add, Int.fract_sub_intCast, Int.fract_sub_one, hf]
  ring

private theorem above (u j i : ℕ) (hu : 0 < u) (ho : u%2 = 1) (hi : i < j)
    (h : ∀ d ∈ Nat.digits 10 ((5*u)^(2*j+1)), d ≠ 0) :
    1/9 < Int.fract (10^i * (5*(u:ℚ)*(5*u^2)^j / 2^j)) := by
  let N := (5*u)^(2*j+1)
  have he : N % 10 = 5 := by
    have h5 : 5*u % 10 = 5 := by omega
    have step (k : ℕ) : (5*u)^(k+1) % 10 = 5 := by
      induction k with
      | zero => simpa using h5
      | succ k ih => rw [pow_succ, Nat.mul_mod, ih, h5]
    exact step _
  have hn : 10^(j-i) ≤ N := by
    calc
      _ ≤ 10^j := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ ((5*u)^2)^j := Nat.pow_le_pow_left (by nlinarith) _
      _ ≤ N := by rw [← pow_mul]; exact Nat.pow_le_pow_right (by omega) (by omega)
  have hs := suffix h he (show 0 < j-i by omega) hn
  have hr : 10^i * (5*(u:ℚ)*(5*u^2)^j / 2^j) = (N:ℚ) / ((10^(j-i) : ℕ):ℚ) := by
    dsimp [N]
    push_cast
    rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity),
      mul_right_comm, ← pow_add, Nat.add_sub_of_le hi.le, pow_succ (5*(u:ℚ)) (2*j), pow_mul (5*(u:ℚ)) 2 j,
      show (10:ℚ) = 2*5 by norm_num, mul_pow (2:ℚ) 5,
      show (5*(u:ℚ))^2 = 5*(5*u^2) by ring, mul_pow (5:ℚ) (5*u^2)]
    ring
  rw [hr, Int.fract_div_natCast_eq_div_natCast_mod]
  rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
  rw [one_mul, mul_comm _ (9:ℚ)]
  exact_mod_cast hs

private theorem stable {n k : ℕ} (hn : 5 ≤ n) (h5 : 5 ∣ n) (hk : 5 ≤ k)
    (h16 : n^k % 16 = 1) : 0 ∈ Nat.digits 10 (n^k) := by
  have hb : 3125 ≤ n^k := by
    calc
      _ = 5^5 := by decide
      _ ≤ n^5 := Nat.pow_le_pow_left hn _
      _ ≤ n^k := Nat.pow_le_pow_right (by omega) hk
  have hd : 625 ∣ n^k :=
    dvd_trans (show 5^4 ∣ n^4 from pow_dvd_pow_of_dvd h5 4) (pow_dvd_pow n (by omega))
  obtain ⟨a, ha⟩ := hd
  have ht : a % 16 = 1 := by rw [ha, Nat.mul_mod] at h16; norm_num at h16; omega
  apply digit_succ _ _ (by omega)
  apply digit_succ _ _ (by omega)
  apply digit_succ _ _ (by omega)
  exact digit_zero _ (by omega) (by omega)

private theorem fourth {n k : ℕ} (ho : n % 2 = 1) (hk : 4 ∣ k) : n^k % 16 = 1 := by
  have h4 : n^4 % 16 = 1 := by
    rw [Nat.pow_mod]
    have hlt : n % 16 < 16 := Nat.mod_lt _ (by decide)
    have hm : (n%16)%2 = 1 := by omega
    interval_cases n % 16 <;> first | decide | omega
  obtain ⟨a, rfl⟩ := hk
  rw [pow_mul, Nat.pow_mod, h4, one_pow]
  decide

/-- Upper mean for multiplication by 10 starting at a dyadic point.
The modulus is 2^j and the numerator comes from a geometric progression. -/
def H1 : Prop := ∀ u : ℕ, u % 2 = 1 → 5*u % 16 ≠ 1 →
    ∃ J : ℕ, ∀ j ≥ J,
      (∑ i ∈ Finset.range j, Int.fract (10^i * (5*(u:ℚ)*(5*u^2)^j / 2^j))) <
      5*(j:ℚ)/9

/-- The same one-sided bound for the reflected starting point.
The map x ↦ 1/9 − x commutes with multiplication by 10 modulo one. -/
def H2 : Prop := ∀ u : ℕ, u % 2 = 1 → 5*u % 16 ≠ 1 →
    ∃ J : ℕ, ∀ j ≥ J,
      (∑ i ∈ Finset.range j, Int.fract (10^i * (1/9 - 5*(u:ℚ)*(5*u^2)^j / 2^j))) <
      5*(j:ℚ)/9

theorem main : H1 → H2 → OMA.R_oeis_a020665_R1.H3 := by
  intro h1 h2 n hn ho h5 _
  have odd_case (b : ℕ) (hb : b % 2 = 1) (hd : 5 ∣ b) :
      ∃ K : ℕ, ∀ k ≥ K, k % 2 = 1 → 0 ∈ Nat.digits 10 (b^k) := by
    obtain ⟨u, rfl⟩ := hd
    by_cases hr : 5*u % 16 = 1
    · refine ⟨5, fun k hk _ => stable (by omega) (by simp) hk ?_⟩
      rw [Nat.pow_mod, hr, one_pow]
      decide
    have hu : u%2 = 1 := by omega
    obtain ⟨A, hA⟩ := h1 u hu hr
    obtain ⟨B, hB⟩ := h2 u hu hr
    refine ⟨2*(A+B)+1, ?_⟩
    intro k hk hk1
    obtain ⟨j, rfl⟩ : ∃ j, k = 2*j+1 := ⟨k/2, by omega⟩
    by_contra h
    have hno : ∀ d ∈ Nat.digits 10 ((5*u)^(2*j+1)), d ≠ 0 :=
      fun d hd e => h (e ▸ hd)
    have hlt := add_lt_add (hA j (by omega)) (hB j (by omega))
    rw [← Finset.sum_add_distrib] at hlt
    let x := 5*(u:ℚ)*(5*u^2)^j / 2^j
    have he : (∑ i ∈ Finset.range j,
        (Int.fract (10^i*x) + Int.fract (10^i*(1/9-x)))) =
        ∑ _i ∈ Finset.range j, (10/9:ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hh := reflected (10^i*x) (above u j i (by omega) hu (Finset.mem_range.mp hi) hno) i
      rwa [show 10^i*(1/9-x) = 10^i/9 - 10^i*x by ring]
    dsimp [x] at he
    rw [he, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hlt
    linarith
  have hd : 5 ∣ n := Nat.dvd_of_mod_eq_zero h5
  obtain ⟨A, hA⟩ := odd_case n ho hd
  obtain ⟨B, hB⟩ := odd_case (n^2) (by rw [Nat.pow_mod, ho])
    (dvd_pow hd (by decide))
  apply fin_of n (A+2*B+5)
  intro k hk
  by_cases hk1 : k%2 = 1
  · exact hA k (by omega) hk1
  by_cases hk4 : 4 ∣ k
  · exact stable (by omega) hd (by omega) (fourth ho hk4)
  have he : k = 2 * (k/2) := by omega
  rw [he, pow_mul]
  exact hB (k/2) (by omega) (by omega)

end OMA.R_oeis_a020665_R1_H3_R1
