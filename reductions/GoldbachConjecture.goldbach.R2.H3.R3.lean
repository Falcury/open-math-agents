import OMAReductions.R_GoldbachConjecture_goldbach_R2
import Mathlib

-- Credit: @Falcury
/-
# Square-root reciprocity for the Goldbach tail

For m = n-x > 1, pair squarefree divisors d with rad(m)/d. At any
logarithmic threshold t, the two complementary positive parts recover
the full Mangoldt weight. Taking t = log(n)/2 keeps both sums strictly
below sqrt n, including for nonsquarefree m. The two remaining estimates
concern ordinary prime progressions and parity of distinct prime factors.
-/
namespace OMA.R_GoldbachConjecture_goldbach_R2_H3_R3
open Finset ArithmeticFunction
open UniqueFactorizationMonoid (radical radical_ne_zero squarefree_radical dvd_radical_iff radical_dvd_self)

/-- Squarefree support permits changing the ambient divisor lattice. -/
theorem radical_sum {m : ℕ} (hm : m ≠ 0) (f : ℕ → ℝ) :
    ∑ d ∈ m.divisors, (moebius d : ℝ) * f d =
      ∑ d ∈ (radical m).divisors, (moebius d : ℝ) * f d := by
  symm
  apply sum_subset
  · intro d hd
    exact Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hd).1.trans radical_dvd_self, hm⟩
  intro d hd h
  have hn : ¬ Squarefree d := by
    intro hs
    exact h (Nat.mem_divisors.mpr
      ⟨(dvd_radical_iff hs.isRadical hm).mpr (Nat.mem_divisors.mp hd).1, radical_ne_zero⟩)
  simp [moebius_eq_zero_of_not_squarefree hn]

/-- Reflection on the squarefree divisor lattice. -/
theorem mirror {r : ℕ} (hr : Squarefree r) (f : ℕ → ℕ → ℝ) :
    (moebius r : ℝ) * ∑ d ∈ r.divisors, (moebius d : ℝ) * f d (r / d) =
      ∑ d ∈ r.divisors, (moebius d : ℝ) * f (r / d) d := by
  let F : ℕ → ℕ → ℝ := fun d e => (moebius e : ℝ) * f d e
  have swap := (Nat.sum_divisorsAntidiagonal F (n := r)).symm.trans
    (Nat.sum_divisorsAntidiagonal' F)
  refine Eq.trans ?_ swap
  rw [mul_sum]
  apply sum_congr rfl
  intro d hd
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hs := Nat.squarefree_mul_iff.mp (he.symm ▸ hr : Squarefree (d * (r / d)))
  have ht : moebius r = moebius d * moebius (r / d) :=
    (congrArg (fun z => moebius z) he.symm).trans
      (isMultiplicative_moebius.map_mul_of_coprime hs.1)
  have hc : (moebius d : ℝ) ^ 2 = 1 := by
    exact_mod_cast moebius_sq_eq_one_of_squarefree hs.2.1
  change _ = (moebius (r / d) : ℝ) * f d (r / d)
  rw [ht, Int.cast_mul]
  linear_combination (moebius (r / d) : ℝ) * f d (r / d) * hc

theorem mass_zero {m : ℕ} (hm : 1 < m) :
    ∑ d ∈ m.divisors, (moebius d : ℝ) = 0 := by
  have h := DFunLike.congr_fun (coe_moebius_mul_coe_zeta (R := ℝ)) m
  rw [coe_mul_zeta_apply, one_apply, if_neg hm.ne'] at h
  simpa using h

/-- The parameter t is a logarithm. No side conditions on t are needed. -/
theorem reciprocal {m : ℕ} (hm : 1 < m) (t : ℝ) :
    vonMangoldt m =
      (∑ d ∈ m.divisors, (moebius d : ℝ) * max 0 (t - Real.log d)) -
      (moebius (radical m) : ℝ) *
        ∑ d ∈ m.divisors, (moebius d : ℝ) *
          max 0 (Real.log (radical m : ℕ) - t - Real.log d) := by
  have hm0 : m ≠ 0 := by omega
  have hsum : ∑ d ∈ m.divisors, (moebius d : ℝ) * (t - Real.log d) =
      vonMangoldt m := by
    simp_rw [mul_sub]
    rw [sum_sub_distrib, ← sum_mul, mass_zero hm, zero_mul, zero_sub]
    simpa [log_apply] using congrArg Neg.neg (sum_moebius_mul_log_eq (n := m))
  rw [← hsum, radical_sum hm0, radical_sum hm0 (fun d => max 0 (t - Real.log d)),
    radical_sum hm0 (fun d => max 0 (Real.log (radical m : ℕ) - t - Real.log d))]
  have h := mirror (r := radical m) squarefree_radical
    (fun d _ => max 0 (Real.log (radical m : ℕ) - t - Real.log d))
  rw [h, ← sum_sub_distrib]
  apply sum_congr rfl
  intro d hd
  have he := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
  have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
  have he0 : radical m / d ≠ 0 := right_ne_zero_of_mul (show d * (radical m / d) ≠ 0 by rw [he]; exact radical_ne_zero)
  have hl : Real.log (radical m : ℕ) = Real.log d + Real.log (radical m / d : ℕ) := by
    rw [← Real.log_mul (by exact_mod_cast hd0) (by exact_mod_cast he0), ← Nat.cast_mul, he]
  rw [← mul_sub]
  congr 1
  rw [hl]
  simp only [max_def]
  split_ifs <;> linarith

/-- Restrict either sum to the same fixed short range. -/
theorem short_support {m n : ℕ} (hm : 1 < m) (hmn : m ≤ n) (t : ℝ)
    (ht : t ≤ Real.log n / 2) :
    (∑ d ∈ m.divisors, (moebius d : ℝ) * max 0 (t - Real.log d)) =
      ∑ d ∈ m.divisors.filter (fun d => d*d < n),
        (moebius d : ℝ) * max 0 (t - Real.log d) := by
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hout
  have he : n ≤ d*d := le_of_not_gt fun h => hout (mem_filter.mpr ⟨hd,h⟩)
  have hd0 : (0 : ℝ) < d := by exact_mod_cast Nat.pos_of_mem_divisors hd
  have h := Real.log_le_log (show (0 : ℝ) < n by exact_mod_cast (by omega : 0 < n))
    (show (n : ℝ) ≤ d * d by exact_mod_cast he)
  rw [Real.log_mul hd0.ne' hd0.ne'] at h
  rw [max_eq_left (by linarith : t - Real.log d ≤ 0), mul_zero]

theorem half_split {m n : ℕ} (hm : 1 < m) (hmn : m ≤ n) :
    vonMangoldt m =
      (∑ d ∈ m.divisors.filter (fun d => d*d < n),
        (moebius d : ℝ) * max 0 (Real.log n / 2 - Real.log d)) -
      (moebius (radical m) : ℝ) *
        ∑ d ∈ m.divisors.filter (fun d => d*d < n), (moebius d : ℝ) *
          max 0 (Real.log (radical m : ℕ) - Real.log n / 2 - Real.log d) := by
  have hle : radical m ≤ n := (Nat.le_of_dvd (by omega : 0 < m) radical_dvd_self).trans hmn
  have h := Real.log_le_log (show (0 : ℝ) < (radical m : ℕ) by
    exact_mod_cast Nat.pos_of_ne_zero radical_ne_zero)
    (show ((radical m : ℕ) : ℝ) ≤ n by exact_mod_cast hle)
  rw [reciprocal hm (Real.log n / 2), short_support hm hmn _ le_rfl,
    short_support hm hmn (Real.log (radical m : ℕ) - Real.log n / 2) (by linarith)]

/-- With the cutoff fixed at sqrt n, the unsigned side only involves
prime counts in residue classes with moduli strictly below sqrt n. -/
theorem progressions (n : ℕ) (hn : 4 ≤ n) (w : ℕ → ℝ) :
    (∑ x ∈ (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
      Real.log x * ∑ d ∈ (n-x).divisors.filter (fun d => d*d < n), w d) =
    ∑ d ∈ (Icc 1 n.sqrt).filter (fun d => d*d < n ∧ Nat.Coprime d n),
      w d * ∑ x ∈ (Icc 1 (n-2)).filter
        (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n-x), Real.log x := by
  let X := (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)
  let B := (Icc 1 n.sqrt).filter (fun d => d*d < n ∧ Nat.Coprime d n)
  trans ∑ x ∈ X, ∑ d ∈ B, if d ∣ n-x then w d * Real.log x else 0
  · apply sum_congr rfl
    intro x hx
    simp only [mem_filter, mem_Icc] at hx
    have hc := OMA.R_GoldbachConjecture_goldbach_R2.coprime_sub_of_coprime
      (by omega : x ≤ n) hx.2.2
    rw [mul_sum, ← sum_filter]
    refine sum_congr ?_ fun d _ => mul_comm _ _
    ext d
    simp only [B, mem_filter, Nat.mem_divisors, mem_Icc]
    constructor
    · rintro ⟨⟨hd,_⟩,hlt⟩
      exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hd (by omega), Nat.le_sqrt.mpr hlt.le⟩,
        hlt,hc.coprime_dvd_left hd⟩, hd⟩
    · rintro ⟨⟨_,hlt,_⟩,hd⟩
      exact ⟨⟨hd,by omega⟩,hlt⟩
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [mul_sum, ← sum_filter]
  refine sum_congr ?_ fun _ _ => rfl
  ext x
  simp only [X, mem_filter]
  tauto

/-- This finite input is already proved in
proofs/GoldbachConjecture.goldbach.R2.H3.R2.H1.lean. -/
def H1 : Prop := ∀ n : ℕ, 50000 < n → Even n → n ≤ 1000000 →
    ∑ k ∈ (Finset.Icc 1 ((n-1) / (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) + 1))).filter
        (fun k => Nat.Coprime k n),
      ∑ x ∈ (Finset.Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧
          k ∣ (n-x) ∧ x + k * Nat.sqrt (n / Nat.sqrt (Nat.sqrt n)) < n),
        Real.log (x : ℝ) * (ArithmeticFunction.moebius ((n-x)/k) : ℝ) *
          Real.log (((n-x)/k : ℕ) : ℝ) ≤ (1 : ℝ)/2 * n

/-- Compare two weights against the same table of prime progressions. -/
def H2 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
    let D := Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))
    let θ : ℕ → ℝ := fun d => ∑ x ∈ (Finset.Icc 1 (n-2)).filter
      (fun x => Nat.Prime x ∧ Nat.Coprime x n ∧ d ∣ n-x), Real.log x;
    -(∑ d ∈ (Finset.Icc 1 D).filter (fun d => Nat.Coprime d n),
      (ArithmeticFunction.moebius d : ℝ) * Real.log d * θ d) -
      (∑ d ∈ (Finset.Icc 1 n.sqrt).filter (fun d => d*d < n ∧ Nat.Coprime d n),
        (ArithmeticFunction.moebius d : ℝ) * max 0 (Real.log n / 2 - Real.log d) * θ d)
      ≤ (3 : ℝ)/8 * n

/-- The parity-sensitive term. Only m with radical > sqrt n contribute. -/
def H3 : Prop := ∀ n : ℕ, 1000000 < n → Even n →
    (∑ x ∈ (Finset.Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n),
      let r : ℕ := UniqueFactorizationMonoid.radical (n-x)
      Real.log x * ((ArithmeticFunction.moebius r : ℝ) *
        ∑ d ∈ (n-x).divisors.filter (fun d => d*d < n), (ArithmeticFunction.moebius d : ℝ) *
          max 0 (Real.log r - Real.log n / 2 - Real.log d))) ≤ (1 : ℝ)/8 * n

theorem main : H1 → H2 → H3 → OMA.R_GoldbachConjecture_goldbach_R2.H3 := by
  intro small prog par n hn he
  by_cases h : n ≤ 1000000
  · exact small n hn he h
  have hn4 : 4 ≤ n := by omega
  have hp := prog n (lt_of_not_ge h) he
  have hq := par n (lt_of_not_ge h) he
  have hi := OMA.R_GoldbachConjecture_goldbach_R2.divisor_cutoff_identity n
    (Nat.sqrt (n / Nat.sqrt (Nat.sqrt n))) hn4
  let X := (Icc 1 (n-2)).filter (fun x => Nat.Prime x ∧ Nat.Coprime x n)
  have hc : (∑ x ∈ X, Real.log x * vonMangoldt (n-x)) =
      (∑ x ∈ X, Real.log x *
        ∑ d ∈ (n-x).divisors.filter (fun d => d*d < n),
          (moebius d : ℝ) * max 0 (Real.log n / 2 - Real.log d)) -
      (∑ x ∈ X, Real.log x * ((moebius (radical (n-x)) : ℝ) *
        ∑ d ∈ (n-x).divisors.filter (fun d => d*d < n), (moebius d : ℝ) *
          max 0 (Real.log (radical (n-x) : ℕ) - Real.log n / 2 - Real.log d))) := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro x hx
    simp only [X, mem_filter, mem_Icc] at hx
    rw [half_split (by omega : 1 < n-x) (Nat.sub_le n x), mul_sub]
  unfold X at hc
  rw [hi, progressions n hn4 (fun d => (moebius d : ℝ) *
      max 0 (Real.log n / 2 - Real.log d))] at hc
  linarith only [hc, hp, hq]

end OMA.R_GoldbachConjecture_goldbach_R2_H3_R3
