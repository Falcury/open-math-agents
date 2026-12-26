import OMAReductions.R_oeis_a213677_R1_H2_R1

-- Reduction oeis-a213677.R1.H2.R1.H2.R1 of step oeis-a213677.R1.H2.R1.H2
-- Credit: @Falcury

/-!
For x = 2^(k/2), the two candidate primes are norms of x + √3 and x + 3i.
Test for extra representations in two sectors: a ≥ 3b in the real form
(the boundary is where multiplication by 2 − √3 followed by conjugation
preserves the second coordinate), and a ≥ b in the circular form.
The obvious b = 1 and b = 3 are excluded. Both tests are Diophantine:
no primality assumption remains in either step. Separate out the cubes,
where x is a power of eight and the right hand sides are shifts of sixth powers.
-/

namespace OMA.R_oeis_a213677_R1_H2_R1_H2_R1

lemma no_split {p u v : ℤ} (hp : Prime p) (hv : 0 ≤ v) (hu : v < u) (hs : u + v < p)
    (hd : p ∣ (u - v) * (u + v)) : False := by
  rcases hp.dvd_or_dvd hd with h | h
  · have := Int.le_of_dvd (show 0 < u - v by omega) h
    omega
  · have := Int.le_of_dvd (show 0 < u + v by omega) h
    omega

lemma real_gap {x : ℤ} (hx : 32 ≤ x) (hp : Prime (x^2 - 3)) :
    ¬ ∃ a b : ℤ, 2 ≤ b ∧ 3*b ≤ a ∧ a^2 - 3*b^2 = x^2 - 3 := by
  rintro ⟨a,b,hb,hba,e⟩
  have hb' : 2*b ≤ x := by
    nlinarith [mul_nonneg (show 0 ≤ a - 3*b by omega) (show 0 ≤ a + 3*b by omega)]
  have ha : a < 2*x := by nlinarith
  refine no_split (u := x*b) (v := a) hp (by omega) (by nlinarith) (by nlinarith) ?_
  refine ⟨b^2 - 1, ?_⟩
  linear_combination -e

lemma circular_gap {x : ℤ} (hx : 32 ≤ x) (hp : Prime (x^2 + 9)) :
    ¬ ∃ a b : ℤ, 4 ≤ b ∧ b ≤ a ∧ a^2 + b^2 = x^2 + 9 := by
  rintro ⟨a,b,hb,hba,e⟩
  have hb' : 4*b ≤ 3*x := by nlinarith
  have ha : a < x := by nlinarith
  refine no_split (u := x*b) (v := 3*a) hp (by omega) (by nlinarith) (by nlinarith) ?_
  refine ⟨b^2 - 9, ?_⟩
  linear_combination -9*e

lemma gaps {k : ℕ} (hk : 10 ≤ k) (hp : (2^k - 3).Prime) (hq : (2^k + 9).Prime)
    {x : ℕ} (hx : x^2 = 2^k) :
    (¬ ∃ a b : ℤ, 2 ≤ b ∧ 3*b ≤ a ∧ a^2 - 3*b^2 = (x : ℤ)^2 - 3) ∧
    (¬ ∃ a b : ℤ, 4 ≤ b ∧ b ≤ a ∧ a^2 + b^2 = (x : ℤ)^2 + 9) := by
  have ht : 1024 ≤ 2^k := by
    exact Nat.pow_le_pow_right (by decide : 0 < 2) hk
  have hx' : (32 : ℤ) ≤ x := by exact_mod_cast (show 32 ≤ x by nlinarith)
  rw [← hx] at hp hq ht
  constructor
  · apply real_gap hx'
    have h : Prime (((x^2 - 3 : ℕ) : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by simpa using hp)
    rw [Nat.cast_sub (by omega : 3 ≤ x^2)] at h
    push_cast at h
    exact h
  · apply circular_gap hx'
    have h : Prime (((x^2 + 9 : ℕ) : ℤ)) := Int.prime_iff_natAbs_prime.mpr (by simpa only [Int.natAbs_natCast] using hq)
    exact_mod_cast h

def H1 : Prop :=
  {n : ℕ | n % 30 ∈ ([5, 9, 15, 29] : List ℕ) ∧
    (6*n % 11 ≠ 8 ∧ 6*n % 23 ≠ 19 ∧ 6*n % 35 ≠ 16) ∧
    (¬ ∃ a b : ℤ, 2 ≤ b ∧ 3*b ≤ a ∧ a^2 - 3*b^2 = ((8^n : ℕ) : ℤ)^2 - 3) ∧
    (¬ ∃ a b : ℤ, 4 ≤ b ∧ b ≤ a ∧ a^2 + b^2 = ((8^n : ℕ) : ℤ)^2 + 9)}.Finite

def H2 : Prop :=
  {n : ℕ | n % 90 ∈ ([5, 23, 41, 47, 65, 77, 83] : List ℕ) ∧
    (2*n % 11 ≠ 8 ∧ 2*n % 23 ≠ 19 ∧ 2*n % 35 ≠ 16) ∧
    (¬ ∃ a b : ℤ, 2 ≤ b ∧ 3*b ≤ a ∧ a^2 - 3*b^2 = ((2^n : ℕ) : ℤ)^2 - 3) ∧
    (¬ ∃ a b : ℤ, 4 ≤ b ∧ b ≤ a ∧ a^2 + b^2 = ((2^n : ℕ) : ℤ)^2 + 9)}.Finite

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_oeis_a213677_R1_H2_R1.H2 := by
  intro h₁ h₂
  unfold H1 at h₁
  unfold H2 at h₂
  refine ((h₁.image (fun n => 6*n)).union (h₂.image (fun n => 2*n))).subset ?_
  rintro k ⟨⟨hr, -, h11, -, -, h23, h35⟩, hp, hq⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
  have hk : 10 ≤ k := by omega
  by_cases hc : k % 3 = 0
  · have he : 6*(k/6) = k := by omega
    left
    refine ⟨k/6, ⟨?_, ?_, gaps hk hp hq ?_⟩, he⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [he]
      exact ⟨h11, h23, h35⟩
    · rw [show (8 : ℕ) = 2^3 by decide, ← pow_mul, ← pow_mul]
      congr 1
      omega
  · have he : 2*(k/2) = k := by omega
    right
    refine ⟨k/2, ⟨?_, ?_, gaps hk hp hq ?_⟩, he⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false]
      omega
    · rw [he]
      exact ⟨h11, h23, h35⟩
    · rw [← pow_mul, Nat.mul_comm, he]

end OMA.R_oeis_a213677_R1_H2_R1_H2_R1
