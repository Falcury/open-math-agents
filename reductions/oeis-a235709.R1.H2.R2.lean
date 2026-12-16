import OMAReductions.R_oeis_a235709_R1
import Mathlib

-- Reduction oeis-a235709.R1.H2.R2 of step oeis-a235709.R1.H2
-- Credit: @Falcury

/-!
Pair the exponents instead of fixing finitely many Mersenne numbers.
If q+r=p−1, the two powers are inverse. If q+r=p+1, their product is 4.
For odd q, with x=2^q and c=2^(q+r), the sign identity in both cases is
  χ(2^q−1) χ(2^r−1) = χ(−2) χ((x−1)(x−c)).
When χ(−2)=−1 the first pairing always works for distinct primes. When
χ(−2)=1 we use the second pairing and compute the complete field average
exactly. Only a lower bound for its sampling along Goldbach pairs is needed.
The correction terms at 1 and 4 prevent counting zero as a residue.

Before pairing, we settle every Mersenne prime above 7 with 2q ≤ t+3
for p=2^t−1. Also, p=(b²−1)·2^k+1 is covered whenever k is positive
and has a nontrivial odd divisor, by folding the exponent modulo that
divisor and using quadratic reciprocity with a composite denominator.

There are two open inputs: distinct odd Goldbach representations and
a one-sided discrepancy estimate. The latter is restricted to primes that
survive both a direct residue test and a progression test using ord_p(2).
-/

namespace OMA.R_oeis_a235709_R1_H2_R2

open OMA.S_oeis_a235709

section
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7e2240bc37d4ccc61a41b932d8614aae50ec659/proofs/Hadamard.HadamardConjecture.R1.H3.R1.H3.R3.H1.lean#L18-L42 (via LTS Wiki)
lemma sum_chi_mul_chi_add (hF : ringChar F ≠ 2) {d : F} (hd : d ≠ 0) :
    ∑ c : F, quadraticChar F c * quadraticChar F (c + d) = -1 := by
  have h1 : ∀ c : F, quadraticChar F c * quadraticChar F (c + d) =
      quadraticChar F (1 + d * c⁻¹) - (if c = 0 then 1 else 0) := by
    intro c
    by_cases hc : c = 0
    · subst hc
      simp
    · have hcd : c + d = c * (1 + d * c⁻¹) := by field_simp
      rw [hcd, map_mul, ← mul_assoc, if_neg hc, sub_zero]
      have hsq : quadraticChar F c * quadraticChar F c = 1 := by
        rw [← sq]; exact quadraticChar_sq_one hc
      rw [hsq, one_mul]
  have hbij : Function.Bijective (fun c : F => 1 + d * c⁻¹) := by
    rw [← Finite.injective_iff_bijective]
    intro a b hab
    have : d * a⁻¹ = d * b⁻¹ := by simpa using hab
    have : a⁻¹ = b⁻¹ := mul_left_cancel₀ hd this
    exact inv_injective this
  have h2 : ∑ c : F, quadraticChar F (1 + d * c⁻¹) = 0 := by
    rw [Fintype.sum_bijective _ hbij (fun c => quadraticChar F (1 + d * c⁻¹))
      (fun e => quadraticChar F e) (fun _ => rfl)]
    exact quadraticChar_sum_zero hF
  rw [Finset.sum_congr rfl (fun c _ => h1 c), Finset.sum_sub_distrib, h2]
  simp

end

variable {p : ℕ} [Fact p.Prime]

lemma small_nonzero (h : 700 < p) {n : ℕ} (hn : 0 < n) (hl : n < 700) :
    (n : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hd
  have := Nat.le_of_dvd hn hd
  omega

lemma two_ne (h : 700 < p) : (2 : ZMod p) ≠ 0 := by
  simpa using small_nonzero h (n := 2) (by decide) (by decide)

/-- The corrected score is twice the indicator of a nonsquare product. -/
lemma total_score (h : 700 < p) :
    (∑ x : ZMod p, (1 - quadraticChar (ZMod p) ((x - 1) * (x - 4))
        - (if x = 1 then 1 else 0) - (if x = 4 then 1 else 0))) = (p : ℤ) - 1 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_nonzero h (n := 3) (by decide) (by decide)
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have hsum : ∑ x : ZMod p, quadraticChar (ZMod p) ((x - 1) * (x - 4)) = -1 := by
    rw [← sum_chi_mul_chi_add hc (neg_ne_zero.mpr h3),
        ← Equiv.sum_comp (Equiv.subRight (1 : ZMod p))
          (fun c => quadraticChar (ZMod p) c * quadraticChar (ZMod p) (c + -3))]
    refine Finset.sum_congr rfl fun x _ => ?_
    change _ = quadraticChar (ZMod p) (x - 1) * quadraticChar (ZMod p) (x - 1 + -3)
    rw [map_mul, show x - 1 + -3 = x - 4 by ring]
  simp only [Finset.sum_sub_distrib, hsum]
  simp [ZMod.card]

-- The final conversion to a natural-number root follows the method of
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7e2240bc37d4ccc61a41b932d8614aae50ec659/proofs/oeis-a235709.R1.H2.R1.H1.lean#L16-L35 (via LTS Wiki)
lemma to_residue {q : ℕ} (hc : quadraticChar (ZMod p) (2 ^ q - 1) = 1) :
    IsQuadraticResidue (2 ^ q - 1) p := by
  have hn : (2 : ZMod p) ^ q - 1 ≠ 0 := by
    intro hz
    rw [hz, quadraticChar_zero] at hc
    omega
  have hcast : ((2 ^ q - 1 : ℕ) : ZMod p) = 2 ^ q - 1 := by
    rw [Nat.cast_sub (show 1 ≤ (2 : ℕ) ^ q from pow_pos (show 0 < (2 : ℕ) by decide) q)]
    push_cast
    rfl
  refine ⟨?_, ?_⟩
  · rw [← ZMod.natCast_eq_zero_iff, hcast]
    exact hn
  obtain ⟨y, hy⟩ := (quadraticChar_one_iff_isSquare hn).mp hc
  refine ⟨y.val, ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, hcast, hy, Nat.cast_pow, ZMod.natCast_zmod_val, sq]

lemma pair_identity (h : 700 < p) {q : ℕ} (ho : Odd q) (r : ℕ) :
    quadraticChar (ZMod p) (2 ^ q - 1) * quadraticChar (ZMod p) (2 ^ r - 1) =
      quadraticChar (ZMod p) (-2) *
        quadraticChar (ZMod p) ((2 ^ q - 1) * (2 ^ q - 2 ^ (q + r))) := by
  have h2 := two_ne h
  obtain ⟨k, hk⟩ := ho
  have he : (-2 : ZMod p) * ((2 ^ q - 1) * (2 ^ q - 2 ^ (q+r))) =
      ((2 ^ q - 1) * (2 ^ r - 1)) * (2 ^ (k + 1)) ^ 2 := by
    rw [pow_add, hk, Nat.mul_comm 2 k, pow_add, pow_mul, pow_add]
    ring
  rw [← map_mul, ← map_mul, he, map_mul _ _ (((2 : ZMod p) ^ (k + 1)) ^ 2), quadraticChar_sq_one' (pow_ne_zero (k+1) h2), mul_one]

lemma from_opposite {q r : ℕ}
    (hs : quadraticChar (ZMod p) (2 ^ q - 1) * quadraticChar (ZMod p) (2 ^ r - 1) = -1) :
    IsQuadraticResidue (2 ^ q - 1) p ∨ IsQuadraticResidue (2 ^ r - 1) p := by
  have hn : (2 : ZMod p) ^ q - 1 ≠ 0 := by
    intro hz
    rw [hz, quadraticChar_zero, zero_mul] at hs
    omega
  rcases quadraticChar_dichotomy hn with ha | ha
  · exact Or.inl (to_residue ha)
  · rw [ha] at hs
    exact Or.inr (to_residue (by omega))

/-- No zero can occur for the inverse pair. Otherwise its two prime
exponents would both be divisible by the same nontrivial order. -/
lemma inverse_pair (h : 700 < p) (hns : ¬IsSquare (-2 : ZMod p))
    {q r : ℕ} (hq : q.Prime) (hr : r.Prime) (hql : 2 < q) (hqr : q < r)
    (hs : q + r = p - 1) :
    IsQuadraticResidue (2 ^ q - 1) p ∨ IsQuadraticResidue (2 ^ r - 1) p := by
  have he : (2 : ZMod p) ^ (q + r) = 1 := by
    rw [hs, ZMod.pow_card_sub_one_eq_one (two_ne h)]
  have hn : (2 : ZMod p) ^ q - 1 ≠ 0 := by
    intro hz
    have eq1 := sub_eq_zero.mp hz
    rw [pow_add, eq1, one_mul] at he
    have hd := Nat.dvd_gcd (orderOf_dvd_of_pow_eq_one eq1) (orderOf_dvd_of_pow_eq_one he)
    rw [((Nat.coprime_primes hq hr).mpr hqr.ne).gcd_eq_one] at hd
    have hb := orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one hd)
    exact one_ne_zero (show (1 : ZMod p) = 0 by linear_combination hb)
  apply from_opposite (p := p)
  rw [pair_identity h (hq.odd_of_ne_two (by omega)), he,
      quadraticChar_neg_one_iff_not_isSquare.mpr hns,
      ← sq, quadraticChar_sq_one' hn, mul_one]

/-- At small order one can bypass character estimates entirely. -/
lemma progression {q : ℕ} (hq : q.Prime)
    (hd : orderOf (2 : ZMod p) ∣ q - 1) : IsQuadraticResidue (2 ^ q - 1) p := by
  have hp := hq.pos
  have he : (2 : ZMod p) ^ (q - 1) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
  have he' : (2 : ZMod p) ^ q - 1 = 1 := by
    calc
      _ = 2 ^ (q - 1) * (2 : ZMod p) - 1 := by
        rw [← pow_succ, Nat.sub_add_cancel hp]
      _ = 1 := by rw [he]; ring
  apply to_residue (p := p)
  rw [he', map_one]

/-- Every sample without a sign change contributes zero. -/
lemma score_zero (h : 700 < p) (x : ZMod p)
    (hn : quadraticChar (ZMod p) ((x - 1) * (x - 4)) ≠ -1) :
    1 - quadraticChar (ZMod p) ((x - 1) * (x - 4)) -
      (if x = 1 then 1 else 0) - (if x = 4 then 1 else 0) = 0 := by
  have h3 : (3 : ZMod p) ≠ 0 := by
    simpa using small_nonzero h (n := 3) (by decide) (by decide)
  have hn14 : (1 : ZMod p) ≠ 4 := fun he => h3 (by linear_combination -he)
  by_cases h1 : x = 1
  · subst x
    simp [hn14]
  by_cases h4 : x = 4
  · subst x
    simp [h1]
  have h0 := mul_ne_zero (sub_ne_zero.mpr h1) (sub_ne_zero.mpr h4)
  have hh := (quadraticChar_dichotomy h0).resolve_right hn
  simp [hh, h1, h4]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c7e2240bc37d4ccc61a41b932d8614aae50ec659/proofs/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H3.R1.H1.lean#L15-L33 (via LTS Wiki)
lemma prime_two_mod_three (k : ℕ) :
    k % 3 = 2 → ∃ q, Nat.Prime q ∧ q ∣ k ∧ q % 3 = 2 := by
  induction k using Nat.recOnMul with
  | zero => norm_num
  | one => norm_num
  | prime p hp => exact fun h => ⟨p, hp, dvd_refl _, h⟩
  | mul a b ha hb =>
    intro h
    have hor : a % 3 = 2 ∨ b % 3 = 2 := by
      rw [Nat.mul_mod] at h
      by_contra! hn
      have h₁ : a % 3 = 0 ∨ a % 3 = 1 := by omega
      have h₂ : b % 3 = 0 ∨ b % 3 = 1 := by omega
      rcases h₁ with h₁ | h₁ <;> rcases h₂ with h₂ | h₂ <;> simp_all
    rcases hor with h | h
    · obtain ⟨q, hp, hd, hr⟩ := ha h
      exact ⟨q, hp, hd.mul_right b, hr⟩
    · obtain ⟨q, hp, hd, hr⟩ := hb h
      exact ⟨q, hp, hd.mul_left a, hr⟩

/-- The Mersenne denominator is not required to be prime. -/
lemma m_mod8 {t : ℕ} (ht : 3 ≤ t) : (2 ^ t - 1 : ℕ) % 8 = 7 := by
  have hd : 8 ∣ (2 : ℕ) ^ t := Nat.pow_dvd_pow 2 ht
  have hp := Nat.lt_two_pow_self (n := t)
  omega

lemma j_neg7 {q : ℕ} (hq : 3 ≤ q) (hm : q % 3 = 2) :
    jacobiSym (-7) (2 ^ q - 1) = -1 := by
  let m := 2 ^ q - 1
  have h8 : m % 8 = 7 := m_mod8 hq
  have h4 : m % 4 = 3 := by omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have he : 2 ^ q % 7 = 4 := by
    have hc : 2 ^ q ≡ 4 [MOD 7] := by
      conv_lhs => rw [show q = 3 * (q / 3) + 2 by omega, pow_add, pow_mul]
      exact ((show (2 : ℕ) ^ 3 ≡ 1 [MOD 7] by decide).pow (q/3)).mul_right 4
        |>.trans (by simp; rfl)
    exact hc
  have hm7 : m % 7 = 3 := by unfold m; omega
  have h7 : jacobiSym (m : ℤ) 7 = -1 := by
    rw [jacobiSym.mod_left' (a₂ := 3) (by omega)]
    norm_num
  change jacobiSym (-7) m = -1
  rw [show (-7 : ℤ) = -1 * (↑(7 : ℕ) : ℤ) by norm_num, jacobiSym.mul_left,
      jacobiSym.at_neg_one ho, ZMod.χ₄_nat_three_mod_four h4,
      jacobiSym.quadratic_reciprocity_three_mod_four (by decide) h4, h7]
  norm_num

/-- If q divides t+d then 2^d p is congruent to 1−2^d modulo 2^q−1.
The only shifts used below are d=1 and d=3. -/
lemma shift_sign {t q d : ℕ} (hp : p = 2 ^ t - 1) (ht : 3 ≤ t) (hq : 3 ≤ q)
    (hd : q ∣ t + d) (hj : jacobiSym (1 - 2 ^ d) (2 ^ q - 1) = -1) :
    IsQuadraticResidue (2 ^ q - 1) p := by
  let m := 2 ^ q - 1
  have h8 : m % 8 = 7 := m_mod8 hq
  have h4 : m % 4 = 3 := by omega
  have ho : Odd m := Nat.odd_iff.mpr (by omega)
  have hp8 : p % 8 = 7 := hp ▸ m_mod8 ht
  have h2 : jacobiSym 2 m = 1 := by
    rw [jacobiSym.at_two ho, ZMod.χ₈_nat_eq_if_mod_eight]
    split_ifs <;> omega
  have he : (1 : ℕ) ≡ 2 ^ (t + d) [MOD m] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hd)
  have hc : (1 : ℤ) - 2 ^ d ≡ (p : ℤ) * 2 ^ d [ZMOD (m : ℤ)] := by
    have hx : (1 : ℤ) ≡ 2 ^ (t + d) [ZMOD (m : ℤ)] := by exact_mod_cast he
    rw [show (p : ℤ) = 2 ^ t - 1 by rw [hp, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]; push_cast; rfl]
    rw [sub_mul, one_mul, ← pow_add]
    exact hx.sub (Int.ModEq.refl _)
  have hjp : jacobiSym (p : ℤ) m = -1 := by
    rw [jacobiSym.mod_left' hc, jacobiSym.mul_left, jacobiSym.pow_left, h2, one_pow, mul_one] at hj
    exact hj
  have hc1 : jacobiSym (m : ℤ) p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_three_mod_four h4 (by omega), hjp]
    norm_num
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hc1
  unfold legendreSym m at hc1
  rw [Int.cast_natCast, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hc1
  push_cast at hc1
  exact to_residue hc1

/-- Unconditional logarithmic witness for every Mersenne prime above 7.
Either (t+1)/2 is odd or (t+3)/2 is odd. In the latter case t ≡ 2 mod 3
still allows q=3 in t+1, and t ≡ 1 mod 3 forces a prime 2 mod 3 in (t+3)/2. -/
theorem mersenne_witness {t : ℕ} (h : 7 < p) (hp : p = 2 ^ t - 1) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ 2 * q ≤ t + 3 ∧ IsQuadraticResidue (2 ^ q - 1) p := by
  have ht : 3 < t := by
    by_contra! hle
    have hu : (2 : ℕ) ^ t ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hle
    omega
  have htp : t ≤ p := by have := Nat.lt_two_pow_self (n := t); omega
  have hnodiv (d : ℕ) (hd : 2 ≤ d) (hl : d ≤ 3) : ¬d ∣ t := by
    intro hdv
    have hm : 2 ^ d - 1 ∣ p := hp ▸ Nat.pow_sub_one_dvd_pow_sub_one 2 hdv
    have hprime : p.Prime := Fact.out
    have hlow : (2 : ℕ) ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd
    have hupp : (2 : ℕ) ^ d ≤ 2 ^ 3 := Nat.pow_le_pow_right (by decide) hl
    have := hprime.eq_one_or_self_of_dvd _ hm
    omega
  have ho := hnodiv 2 (by decide) (by decide)
  have hn := hnodiv 3 (by decide) (by decide)
  have easy (q : ℕ) (hq : q.Prime) (hq3 : 3 ≤ q) (hl : 2 * q ≤ t + 3) (hd : q ∣ t + 1) :
      ∃ q : ℕ, q.Prime ∧ q < p ∧ 2 * q ≤ t + 3 ∧ IsQuadraticResidue (2 ^ q - 1) p := by
    refine ⟨q, hq, by omega, hl, shift_sign hp ht.le hq3 hd ?_⟩
    have h8 := m_mod8 hq3
    rw [show (1 : ℤ) - 2 ^ 1 = -1 by norm_num,
        jacobiSym.at_neg_one (Nat.odd_iff.mpr (by omega)), ZMod.χ₄_nat_three_mod_four (by omega)]
  by_cases hm : t % 3 = 2
  · exact easy 3 Nat.prime_three le_rfl (by omega) (by omega)
  by_cases hf : t % 4 = 1
  · obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (show (t + 1) / 2 ≠ 1 by omega)
    have hl := Nat.le_of_dvd (show 0 < (t + 1) / 2 by omega) hd
    have hq2 := hq.two_le
    have hq3 : 3 ≤ q := by
      by_contra! hu
      have hh : q = 2 := by omega
      subst q
      omega
    exact easy q hq hq3 (by omega) (hd.trans ⟨2, by omega⟩)
  obtain ⟨q,hq,hd,hqmod⟩ := prime_two_mod_three ((t + 3) / 2) (by omega)
  have hl := Nat.le_of_dvd (show 0 < (t + 3) / 2 by omega) hd
  have hq2 := hq.two_le
  have hq3 : 3 ≤ q := by
    by_contra! hu
    have hh : q = 2 := by omega
    subst q
    omega
  refine ⟨q, hq, by omega, by omega,
    shift_sign (d := 3) hp ht.le hq3 (hd.trans ⟨2, by omega⟩) ?_⟩
  rw [show (1 : ℤ) - 2 ^ 3 = -7 by norm_num]
  exact j_neg7 hq3 hqmod

/-- A direct witness for p = 1 + u·2^t if folding the exponent to d
produces a square 1 + u·2^d and t−d has an odd prime factor.
In particular d=3 works for u=1,3,6,10,... and even t ≥ 6. -/
theorem folded_witness {u t d y : ℕ} (hu : 0 < u) (hp : p = u * 2 ^ t + 1)
    (ht : 2 ≤ t) (hd : d + 3 ≤ t) (hy : u * 2 ^ d + 1 = y ^ 2)
    {a : ℕ} (ha : 3 ≤ a) (hodd : Odd a) (had : a ∣ t - d) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ q ≤ t - d ∧ IsQuadraticResidue (2 ^ q - 1) p := by
  obtain ⟨q,hq,hqa⟩ := Nat.exists_prime_and_dvd (show a ≠ 1 by omega)
  have hdiv := hqa.trans had
  have hl := Nat.le_of_dvd (show 0 < t - d by omega) hdiv
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    have ho := Nat.odd_iff.mp hodd
    by_contra! hsmall
    have e : q = 2 := by omega
    subst q
    omega
  let m := 2 ^ q - 1
  have h8 : m % 8 = 7 := m_mod8 hq3
  have h4 : p % 4 = 1 := by
    have dvd : 4 ∣ u * 2 ^ t := dvd_mul_of_dvd_right (Nat.pow_dvd_pow 2 ht) u
    omega
  have htp : 2 ^ t < p := by
    have := Nat.le_mul_of_pos_left (2 ^ t) hu
    omega
  have hmp : m < p := by
    have hle : (2 : ℕ) ^ q ≤ 2 ^ t := Nat.pow_le_pow_right (by decide) (by omega)
    unfold m
    omega
  refine ⟨q,hq,by have := Nat.lt_two_pow_self (n := t); omega,hl,?_⟩
  have he : (1 : ℕ) ≡ 2 ^ (t - d) [MOD m] :=
    (Nat.modEq_iff_dvd' (Nat.one_le_pow _ _ (by decide))).mpr
      (Nat.pow_sub_one_dvd_pow_sub_one 2 hdiv)
  have hc : y ^ 2 ≡ p [MOD m] := by
    rw [← hy,hp]
    have hh := (((he.mul_right (2 ^ d)).mul_left u).add_right 1)
    rwa [one_mul, ← pow_add, Nat.sub_add_cancel (by omega)] at hh
  have hp' : Nat.Prime p := Fact.out
  have hg : (p : ℤ).gcd m = 1 := by
    have hc' : p.Coprime m := hp'.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) hmp)
    simpa [Int.gcd_eq_natAbs] using hc'.gcd_eq_one
  have hj : jacobiSym (p : ℤ) m = 1 := by
    rcases jacobiSym.eq_one_or_neg_one hg with hj | hj
    · exact hj
    have hzi : (p : ℤ) ≡ (y : ℤ) ^ 2 [ZMOD (m : ℤ)] := by exact_mod_cast hc.symm
    rw [jacobiSym.mod_left' hzi, jacobiSym.pow_left] at hj
    nlinarith [sq_nonneg (jacobiSym (y : ℤ) m)]
  have hc1 : jacobiSym (m : ℤ) p = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' (Nat.odd_iff.mpr (by omega)) h4, hj]
  rw [← jacobiSym.legendreSym.to_jacobiSym] at hc1
  unfold legendreSym m at hc1
  rw [Int.cast_natCast, Nat.cast_sub (Nat.one_le_pow _ _ (by decide))] at hc1
  push_cast at hc1
  exact to_residue hc1

/-- Reparametrization for the exceptional set in both inputs.
In particular 2^t+1 = (3²−1)·2^(t−3)+1 for every t ≥ 3. -/
theorem square_witness (h : 700 < p) {k a b : ℕ} (ha : 3 ≤ a) (ho : Odd a)
    (hd : a ∣ k) (hk : 0 < k) (he : p = (b ^ 2 - 1) * 2 ^ k + 1) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ IsQuadraticResidue (2 ^ q - 1) p := by
  have hb : 0 < b ^ 2 - 1 := by
    by_contra! hle
    rw [show b ^ 2 - 1 = 0 by omega, zero_mul] at he
    omega
  have hl := Nat.le_of_dvd hk hd
  obtain ⟨q,hq,hqp,_,hw⟩ :=
    folded_witness (d := 0) (y := b) hb he (by omega) (by omega)
      (by rw [pow_zero,mul_one]; omega) ha ho hd
  exact ⟨q,hq,hqp,hw⟩

/-- Distinct odd binary Goldbach, needed only at the two neighbors of primes. -/
def H1 : Prop :=
  ∀ p : ℕ, 700 < p → p.Prime → (∀ t : ℕ, p ≠ 2 ^ t - 1) →
    (∀ k a b : ℕ, 3 ≤ a → Odd a → a ∣ k → 0 < k → p ≠ (b ^ 2 - 1) * 2 ^ k + 1) →
    ∃ q r : ℕ, q.Prime ∧ r.Prime ∧ 2 < q ∧ q < r ∧
      q + r = if p % 8 = 5 ∨ p % 8 = 7 then p - 1 else p + 1

/-- On the surviving primes, the sample average of the corrected score
is at least a quarter of the complete average. No lower bound on the number
of representations is included here, and all denominators are cleared. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 700 < p → p % 8 ≠ 5 → p % 8 ≠ 7 →
    ¬IsSquare (3 : ZMod p) →
    (∀ a : ℕ, a.Prime → a < p → ¬ orderOf (2 : ZMod p) ∣ a - 1) →
    (∀ k a b : ℕ, 3 ≤ a → Odd a → a ∣ k → 0 < k → p ≠ (b ^ 2 - 1) * 2 ^ k + 1) →
    let G := (Finset.range p).filter fun q =>
      q.Prime ∧ 2 < q ∧ q < p + 1 - q ∧ (p + 1 - q).Prime
    let W := fun x : ZMod p => 1 - quadraticChar (ZMod p) ((x - 1) * (x - 4))
        - (if x = 1 then 1 else 0) - (if x = 4 then 1 else 0)
    (G.card : ℤ) * (∑ x : ZMod p, W x) ≤ 4 * (p : ℤ) * ∑ q ∈ G, W (2 ^ q)

theorem main : H1 → H2 → OMA.R_oeis_a235709_R1.H2 := by
  intro hg hd p h hp _
  letI : Fact p.Prime := ⟨hp⟩
  by_cases hm : ∃ t : ℕ, p = 2 ^ t - 1
  · obtain ⟨t,ht⟩ := hm
    obtain ⟨q,hq,hqp,_,hw⟩ := mersenne_witness (by omega : 7 < p) ht
    exact ⟨q,hq,hqp,hw⟩
  push Not at hm
  by_cases hf : ∃ k a b : ℕ, 3 ≤ a ∧ Odd a ∧ a ∣ k ∧ 0 < k ∧ p = (b ^ 2 - 1) * 2 ^ k + 1
  · obtain ⟨_,_,_,ha,ho,hdv,hk,he⟩ := hf
    exact square_witness h ha ho hdv hk he
  push Not at hf
  by_cases h3 : IsSquare (3 : ZMod p)
  · refine ⟨2, Nat.prime_two, by omega, to_residue (p := p) ?_⟩
    rw [show (2 : ZMod p) ^ 2 - 1 = 3 by ring]
    have hn : (3 : ZMod p) ≠ 0 := by
      simpa using small_nonzero h (n := 3) (by decide) (by decide)
    exact (quadraticChar_one_iff_isSquare hn).mpr h3
  by_cases ha : ∃ a : ℕ, a.Prime ∧ a < p ∧ orderOf (2 : ZMod p) ∣ a - 1
  · obtain ⟨a, hap, hal, had⟩ := ha
    exact ⟨a, hap, hal, progression hap had⟩
  push Not at ha
  obtain ⟨q, r, hq, hr, hq2, hqr, hs⟩ := hg p h hp hm hf
  have h8 : IsSquare (-2 : ZMod p) ↔ p % 8 ≠ 5 ∧ p % 8 ≠ 7 := by
    rw [FiniteField.isSquare_neg_two_iff, ZMod.card]
  split_ifs at hs with hm
  · have hns : ¬IsSquare (-2 : ZMod p) := fun hsq => by
      rcases h8.mp hsq with ⟨h5,h7⟩
      exact hm.elim h5 h7
    rcases inverse_pair h hns hq hr hq2 hqr hs with hx | hx
    · exact ⟨q, hq, by omega, hx⟩
    · exact ⟨r, hr, by omega, hx⟩
  push Not at hm
  have hm2 := h8.mpr hm
  let G := (Finset.range p).filter fun a =>
    a.Prime ∧ 2 < a ∧ a < p + 1 - a ∧ (p + 1 - a).Prime
  have hgpos : 0 < (G.card : ℤ) := by
    have hgq : q ∈ G := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hq, hq2, by omega, ?_⟩
      rwa [show p + 1 - q = r by omega]
    exact_mod_cast Finset.card_pos.mpr ⟨q, hgq⟩
  let W := fun x : ZMod p => 1 - quadraticChar (ZMod p) ((x - 1) * (x - 4))
      - (if x = 1 then 1 else 0) - (if x = 4 then 1 else 0)
  have ht : (∑ x : ZMod p, W x) = (p : ℤ) - 1 := total_score h
  have hb : (G.card : ℤ) * (∑ x : ZMod p, W x) ≤ 4 * (p : ℤ) * ∑ a ∈ G, W (2 ^ a) :=
    hd p h hm.1 hm.2 h3 ha hf
  rw [ht] at hb
  have hex : ∃ a ∈ G, quadraticChar (ZMod p) ((2 ^ a - 1) * (2 ^ a - 4)) = -1 := by
    by_contra! hnone
    have hz : ∑ a ∈ G, W (2 ^ a) = 0 :=
      Finset.sum_eq_zero fun a hag => score_zero h _ (hnone a hag)
    rw [hz, mul_zero] at hb
    exact (not_lt.mpr hb) (mul_pos hgpos (by omega))
  obtain ⟨a, hag, han⟩ := hex
  obtain ⟨hal, hap, ha2, _, hbp⟩ := Finset.mem_filter.mp hag
  have hal' := Finset.mem_range.mp hal
  have hpow : (2 : ZMod p) ^ (a + (p + 1 - a)) = 4 := by
    rw [show a + (p + 1 - a) = p + 1 by omega, pow_succ, ZMod.pow_card]
    ring
  have hsgn := pair_identity h (hap.odd_of_ne_two (by omega)) (p + 1 - a)
  rw [hpow, han, (quadraticChar_one_iff_isSquare (neg_ne_zero.mpr (two_ne h))).mpr hm2,
    one_mul] at hsgn
  rcases from_opposite hsgn with hx | hx
  · exact ⟨a, hap, hal', hx⟩
  · exact ⟨p + 1 - a, hbp, by omega, hx⟩

end OMA.R_oeis_a235709_R1_H2_R2
