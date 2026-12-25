import OMAReductions.R_oeis_a359795_R1
import Mathlib

-- Reduction oeis-a359795.R1.H1.R2 of step oeis-a359795.R1.H1
-- Credit: @Falcury

/-! A necessary window for the leading terms of a collision.
With at least four ordinary weights and two exceptional weights the
sizes alone fix the difference of the two sums of exponents uniquely.
A lower bound r on the indices narrows the window by a further factor
of 2^r. The equal effective degrees are excluded separately. -/

namespace OMA.R_oeis_a359795_R1_H1_R2

-- Credit: @YizhiJiao
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b7f7bb6b3c25636d9698b709e1e137d984f198a7/reductions/oeis-a359795.R1.H2.R2.lean (via LTS Wiki)
-- Reuse the parity-independent equal-degree argument, factoring out
-- the normalization estimates to control unequal degrees as well.

namespace Leading

theorem controls (S T : Finset ℕ) (hsz : 2 ≤ S.card)
    (he : (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2 : ℕ) ^ (i + 1)) =
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, (2 : ℕ) ^ (i + 1)) :
    (S.card = T.card + 2 → (∑ J ∈ S.powerset, ((S.card - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹) =
    ∑ J ∈ T.powerset, ((S.card - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹) ∧
    (
    let X := S.card.factorial * 2^(∑ i ∈ S, (i+1))
    let Y := (3:ℕ).ascFactorial T.card * 2^(∑ i ∈ T, (i+1))
    ∀ r : ℕ, (∀ i ∈ S, r ≤ i) → (∀ i ∈ T, r ≤ i) →
      let D := (S.card-1)*2^r
      let E := (T.card+1)*2^r
      D*Y < (D+1)*X ∧ E*X < (E+1)*Y) := by
  let w (i : ℕ) : ℚ := 2 ^ (i + 1)

  let reciprocalSum (S : Finset ℕ) : ℚ := ∑ i ∈ S, (w i)⁻¹

  let row (b : ℕ) (S : Finset ℕ) : ℚ :=
    ∑ I ∈ S.powerset, (b.ascFactorial I.card : ℚ) * ∏ i ∈ I, w i

  let leading (b : ℕ) (S : Finset ℕ) : ℚ :=
    (b.ascFactorial S.card : ℚ) * ∏ i ∈ S, w i

  let normalized (b : ℕ) (S : Finset ℕ) : ℚ := row b S / leading b S

  have reciprocalSum_insert (i : ℕ) (S : Finset ℕ) (hi : i ∉ S) :
      reciprocalSum (insert i S) = (w i)⁻¹ + reciprocalSum S := by
    simp only [reciprocalSum, Finset.sum_insert hi]

  have w_pos (i : ℕ) : 0 < w i := by unfold w; positivity

  have leading_pos {b : ℕ} (hb : 0 < b) (S : Finset ℕ) :
      0 < leading b S := by
    obtain ⟨a, rfl⟩ : ∃ a, b = a + 1 := ⟨b - 1, by omega⟩
    have hcast : 0 < ((a + 1).ascFactorial S.card : ℚ) := by
      exact_mod_cast Nat.ascFactorial_pos a S.card
    exact mul_pos hcast (Finset.prod_pos fun i _ => w_pos i)

  have row_insert (b i : ℕ) {S : Finset ℕ} (hi : i ∉ S) :
      row b (insert i S) = row b S + (b : ℚ) * w i * row (b + 1) S := by
    simp only [row, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    push_cast
    ring

  have normalized_insert {b i : ℕ} {S : Finset ℕ} (hb : 0 < b) (hi : i ∉ S) :
      normalized b (insert i S) = normalized (b + 1) S +
        (w i)⁻¹ / ((b : ℚ) + S.card) * normalized b S := by
    have hp : 0 < leading b S := leading_pos hb S
    have hp' : 0 < leading (b + 1) S := leading_pos (by omega) S
    have hw : w i ≠ 0 := (w_pos i).ne'
    have hbq : (b : ℚ) ≠ 0 := by exact_mod_cast hb.ne'
    have hk : (b : ℚ) + S.card ≠ 0 := by positivity
    have h₁ : leading b (insert i S) = leading b S * (w i * ((b : ℚ) + S.card)) := by
      simp only [leading, Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
        Nat.ascFactorial_succ]
      push_cast
      ring
    have h₂ : leading b (insert i S) = (b : ℚ) * w i * leading (b + 1) S := by
      simp only [leading, Finset.card_insert_of_notMem hi, Finset.prod_insert hi,
        Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
      push_cast
      ring
    conv_lhs => dsimp only [normalized]
    rw [row_insert b i hi, add_div, add_comm]
    congr 1
    · rw [h₂]
      dsimp only [normalized]
      field_simp [hw, hbq, hp'.ne']
    · rw [h₁]
      dsimp only [normalized]
      field_simp [hw, hk, hp.ne']

  have reciprocal_range (k : ℕ) :
      reciprocalSum (Finset.range k) = 1 - ((2 : ℚ) ^ k)⁻¹ := by
    induction k with
    | zero => simp [reciprocalSum]
    | succ k ih =>
      rw [Finset.range_add_one, reciprocalSum_insert k (Finset.range k) (by simp), ih]
      dsimp only [w]
      simp only [pow_succ, mul_inv_rev]
      norm_num
      ring

  have reciprocal_lt_one (S : Finset ℕ) : reciprocalSum S < 1 := by
    obtain ⟨k, hk⟩ := S.bddAbove
    have hs : S ⊆ Finset.range (k + 1) := fun i hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (hk hi))
    have hle : reciprocalSum S ≤ reciprocalSum (Finset.range (k + 1)) :=
      Finset.sum_le_sum_of_subset_of_nonneg hs fun i _ _ => inv_nonneg.mpr (w_pos i).le
    rw [reciprocal_range] at hle
    have hp : (0 : ℚ) < ((2 : ℚ) ^ (k + 1))⁻¹ := by positivity
    linarith

  have reciprocal_lt_half {S : Finset ℕ} (hS : 0 ∉ S) : reciprocalSum S < 1 / 2 := by
    have h := reciprocal_lt_one (insert 0 S)
    rw [reciprocalSum_insert 0 S hS] at h
    norm_num [w] at h
    linarith

  have reciprocal_nonneg (S : Finset ℕ) : 0 ≤ reciprocalSum S :=
    Finset.sum_nonneg fun i _ => inv_nonneg.mpr (w_pos i).le

  have normalized_lower (b : ℕ) (S : Finset ℕ) (hb : 0 < b) :
      1 + reciprocalSum S / ((b : ℚ) + S.card - 1) ≤ normalized b S := by
    induction S using Finset.induction_on generalizing b with
    | empty => simp [reciprocalSum, normalized, row, leading]
    | @insert i S hi ih =>
      rw [normalized_insert hb hi, reciprocalSum_insert i S hi,
        Finset.card_insert_of_notMem hi]
      push_cast
      have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
      have hK : 0 < (b : ℚ) + S.card := by positivity
      have h₁ := ih (b + 1) (by omega)
      push_cast at h₁
      rw [show (b : ℚ) + 1 + S.card - 1 = b + S.card by ring] at h₁
      have h₂ : 1 ≤ normalized b S := by
        have hcard : (0 : ℚ) ≤ S.card := by positivity
        have hden : 0 ≤ (b : ℚ) + S.card - 1 := by linarith
        have hh := div_nonneg (reciprocal_nonneg S) hden
        linarith [ih b hb]
      rw [show (b : ℚ) + (S.card + 1) - 1 = b + S.card by ring, add_div]
      have h₃ : 0 ≤ (w i)⁻¹ / ((b : ℚ) + S.card) :=
        div_nonneg (inv_nonneg.mpr (w_pos i).le) hK.le
      nlinarith [mul_le_mul_of_nonneg_left h₂ h₃]

  have upper_step (b : ℕ) (T : Finset ℕ) (hb : 0 < b) (hz : 0 ∉ T) :
      (1 + reciprocalSum T / max 1 ((b : ℚ) + T.card - 2)) / ((b : ℚ) + T.card) ≤
        1 / max 1 ((b : ℚ) + T.card - 1) := by
    by_cases hsmall : b + T.card = 1
    · have hT : T = ∅ := Finset.card_eq_zero.mp (by omega)
      have hb1 : b = 1 := by omega
      simp [hT, hb1, reciprocalSum]
    · have hK : (2 : ℚ) ≤ (b : ℚ) + T.card := by exact_mod_cast (show 2 ≤ b + T.card by omega)
      let K : ℚ := (b : ℚ) + T.card
      change 2 ≤ K at hK
      change (1 + reciprocalSum T / max 1 (K - 2)) / K ≤ 1 / max 1 (K - 1)
      rw [max_eq_right (show (1 : ℚ) ≤ K - 1 by linarith)]
      let E : ℚ := max 1 (K - 2)
      change (1 + reciprocalSum T / E) / K ≤ 1 / (K - 1)
      have hE : 0 < E := lt_of_lt_of_le zero_lt_one (le_max_left ..)
      have hEbound : K - 1 ≤ 2 * E := by
        have h₁ : 1 ≤ E := le_max_left ..
        have h₂ : K - 2 ≤ E := le_max_right ..
        linarith
      have hY := (reciprocal_lt_half hz).le
      have hYD : reciprocalSum T * (K - 1) ≤ E :=
        calc
          reciprocalSum T * (K - 1) ≤ 1 / 2 * (K - 1) :=
            mul_le_mul_of_nonneg_right hY (by linarith)
          _ ≤ E := by linarith
      have hprod : reciprocalSum T / E * (K - 1) ≤ 1 := by
        rw [div_mul_eq_mul_div, div_le_iff₀ hE, one_mul]
        exact hYD
      rw [div_le_div_iff₀ (by linarith : 0 < K) (by linarith : 0 < K - 1)]
      linarith

  have normalized_upper (b : ℕ) (S : Finset ℕ) (hb : 0 < b) :
      normalized b S ≤ 1 + reciprocalSum S / max 1 ((b : ℚ) + S.card - 2) := by
    revert b
    refine Finset.strongInductionOn S ?_
    intro S ih b hb
    ·
      by_cases hempty : S = ∅
      · simp [hempty, reciprocalSum, normalized, row, leading]
      · have hs : S.Nonempty := Finset.nonempty_iff_ne_empty.mpr hempty
        let i := S.min' hs
        have hi : i ∈ S := Finset.min'_mem S hs
        let T := S.erase i
        have hiT : i ∉ T := Finset.notMem_erase i S
        have hTS : T ⊂ S := Finset.erase_ssubset hi
        have hT0 : 0 ∉ T := by
          intro h0
          have h0S := Finset.mem_of_mem_erase h0
          have hmin : i ≤ 0 := Finset.min'_le S 0 h0S
          have hi0 : i = 0 := Nat.eq_zero_of_le_zero hmin
          exact hiT (by simpa only [hi0] using h0)
        rw [← Finset.insert_erase hi, normalized_insert hb hiT,
          reciprocalSum_insert i T hiT, Finset.card_insert_of_notMem hiT]
        push_cast
        have h₁ := ih T hTS (b + 1) (by omega)
        push_cast at h₁
        rw [show (b : ℚ) + 1 + T.card - 2 = b + T.card - 1 by ring] at h₁
        have h₂ := ih T hTS b hb
        rw [show (b : ℚ) + (T.card + 1) - 2 = b + T.card - 1 by ring, add_div]
        have hK : 0 ≤ (b : ℚ) + T.card := by positivity
        have hw : 0 ≤ (w i)⁻¹ := inv_nonneg.mpr (w_pos i).le
        have hh := div_le_div_of_nonneg_right h₂ hK
        have hstep := upper_step b T hb hT0
        have hlast := mul_le_mul_of_nonneg_left (hh.trans hstep) hw
        have hlast' : (w i)⁻¹ / ((b : ℚ) + T.card) * normalized b T ≤
            (w i)⁻¹ / max 1 ((b : ℚ) + T.card - 1) := by
          simpa only [div_mul_eq_mul_div, ← mul_div_assoc, mul_one] using hlast
        linarith

  let reciprocalTotal (N : ℕ) (S : Finset ℕ) : ℚ :=
    ∑ J ∈ S.powerset, ((N - J.card).factorial : ℚ) * ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹

  have row_reciprocalTotal (b : ℕ) (S : Finset ℕ) :
      (b.factorial : ℚ) * row (b + 1) S =
        (∏ i ∈ S, w i) * reciprocalTotal (b + S.card) S := by
    simp only [row, reciprocalTotal, Finset.mul_sum]
    refine Finset.sum_bij (fun I _ => S \ I) ?_ ?_ ?_ ?_
    · intro I hI
      exact Finset.mem_powerset.mpr Finset.sdiff_subset
    · intro I hI J hJ heq
      have hi := Finset.mem_powerset.mp hI
      have hj := Finset.mem_powerset.mp hJ
      simpa only [Finset.sdiff_sdiff_eq_self hi, Finset.sdiff_sdiff_eq_self hj] using
        congrArg (fun X => S \ X) heq
    · intro J hJ
      have hj := Finset.mem_powerset.mp hJ
      exact ⟨S \ J, Finset.mem_powerset.mpr Finset.sdiff_subset, Finset.sdiff_sdiff_eq_self hj⟩
    · intro I hI
      have hi := Finset.mem_powerset.mp hI
      have hcard : b + S.card - (S \ I).card = b + I.card := by
        rw [Finset.card_sdiff_of_subset hi]
        have := Finset.card_mono hi
        omega
      have hf : (b.factorial : ℚ) * ((b + 1).ascFactorial I.card : ℚ) =
          ((b + I.card).factorial : ℚ) := by exact_mod_cast Nat.factorial_mul_ascFactorial b I.card
      have hp : (∏ i ∈ S \ I, w i) ≠ 0 := (Finset.prod_pos fun i _ => w_pos i).ne'
      rw [hcard, ← mul_assoc, hf]
      have hwinv (i : ℕ) : ((2 : ℚ) ^ (i + 1))⁻¹ = (w i)⁻¹ := rfl
      simp_rw [hwinv, Finset.prod_inv_distrib]
      rw [← Finset.prod_sdiff (f := w) hi]
      field_simp [hp]

  have three_ascFactorial (k : ℕ) :
      (2 : ℚ) * ((3 : ℕ).ascFactorial k : ℚ) = ((k + 2).factorial : ℚ) := by
    have hf := Nat.factorial_mul_ascFactorial 2 k
    norm_num at hf
    exact_mod_cast (show 2 * (3 : ℕ).ascFactorial k = (k + 2).factorial by simpa [Nat.add_comm] using hf)

  have row_bounds (b : ℕ) (S : Finset ℕ) (hb : 0 < b) :
      leading b S ≤ row b S ∧ row b S < 2 * leading b S := by
    have hp := leading_pos hb S
    have hx := reciprocal_lt_one S
    have hnonneg := reciprocal_nonneg S
    have hbq : (1 : ℚ) ≤ b := by exact_mod_cast hb
    have hcard : (0 : ℚ) ≤ S.card := by positivity
    have hnlo := normalized_lower b S hb
    have hnhi := normalized_upper b S hb
    have hlo : (1 : ℚ) ≤ normalized b S := by
      have hfrac := div_nonneg hnonneg (show 0 ≤ (b : ℚ) + S.card - 1 by linarith)
      linarith
    have hhi : normalized b S < 2 := by
      have hmax : 1 ≤ max 1 ((b : ℚ) + S.card - 2) := le_max_left ..
      have hfrac : reciprocalSum S / max 1 ((b : ℚ) + S.card - 2) < 1 :=
        (div_lt_one (lt_of_lt_of_le zero_lt_one hmax)).mpr (hx.trans_le hmax)
      linarith
    unfold normalized at hlo hhi
    exact ⟨by simpa using (le_div_iff₀ hp).mp hlo, (div_lt_iff₀ hp).mp hhi⟩

  have heq : row 1 S = row 3 T := by
    simp only [row, w, Nat.one_ascFactorial]
    exact_mod_cast he
  let A := ∑ i ∈ S, (i + 1)
  let B := ∑ i ∈ T, (i + 1)
  have hPS : (∏ i ∈ S, w i) = (2 : ℚ)^A := by simp only [w, A, Finset.prod_pow_eq_pow_sum]
  have hPT : (∏ i ∈ T, w i) = (2 : ℚ)^B := by simp only [w, B, Finset.prod_pow_eq_pow_sum]
  obtain ⟨hS₁, hS₂⟩ := row_bounds 1 S (by decide)
  obtain ⟨hT₁, hT₂⟩ := row_bounds 3 T (by decide)
  refine ⟨?_, ?_⟩
  · intro hc
    change reciprocalTotal S.card S = reciprocalTotal S.card T
    let F : ℚ := (S.card.factorial : ℚ)
    have hLS : leading 1 S = F * (2 : ℚ)^A := by
      dsimp only [leading]
      rw [Nat.one_ascFactorial, hPS]
    have hLT : 2 * leading 3 T = F * (2 : ℚ)^B := by
      dsimp only [leading]
      rw [hPT, ← mul_assoc, three_ascFactorial, ← hc]
    have hF : 0 < F := by
      unfold F
      exact_mod_cast Nat.factorial_pos S.card
    have hab : A < B := by
      by_contra! hab
      have hpow : (2 : ℚ)^B ≤ (2 : ℚ)^A := pow_le_pow_right₀ (by norm_num) hab
      have hl : 2 * leading 3 T ≤ leading 1 S := by
        rw [hLT, hLS]
        exact mul_le_mul_of_nonneg_left hpow hF.le
      exact (not_lt_of_ge (hl.trans (hS₁.trans_eq heq))) hT₂
    have hba : B ≤ A + 1 := by
      by_contra! hba
      have hpow : (2 : ℚ)^(A+2) ≤ (2 : ℚ)^B := pow_le_pow_right₀ (by norm_num) (by omega)
      have hl : 2 * leading 1 S ≤ leading 3 T := by
        have h := mul_le_mul_of_nonneg_left hpow hF.le
        rw [pow_add] at h
        norm_num at h
        rw [hLS]
        linarith [hLT]
      exact (not_lt_of_ge (hl.trans (hT₁.trans_eq heq.symm))) hS₂
    have hB : B = A + 1 := by omega
    have hprod : (∏ i ∈ T, w i) = 2 * ∏ i ∈ S, w i := by
      rw [hPS, hPT, hB, pow_succ]
      ring
    have hs := row_reciprocalTotal 0 S
    norm_num at hs
    have ht := row_reciprocalTotal 2 T
    norm_num at ht
    rw [Nat.add_comm, ← hc, hprod, ← heq, hs] at ht
    have hp : (∏ i ∈ S, w i) ≠ 0 := (Finset.prod_pos fun i _ => w_pos i).ne'
    exact mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℚ) ≠ 0) hp) (by simpa [mul_assoc] using ht)
  dsimp only
  intro r hrS hrT
  have tight (b : ℕ) (U : Finset ℕ) (hb : 0 < b) (hu : ∀ i ∈ U, r ≤ i)
      (k : ℕ) (hk : 0 < k) (hk' : (k : ℚ) = (b : ℚ)+U.card-2) :
      ((k:ℚ)*2^r) * row b U < ((k:ℚ)*2^r+1) * leading b U := by
    have d : Disjoint (Finset.range r) U :=
      Finset.disjoint_left.mpr fun i hi hu' => (Finset.mem_range.mp hi).not_ge (hu i hu')
    have sum : reciprocalSum (Finset.range r ∪ U) =
        reciprocalSum (Finset.range r) + reciprocalSum U := Finset.sum_union d
    have tail : reciprocalSum U < ((2:ℚ)^r)⁻¹ := by
      have h := reciprocal_lt_one (Finset.range r ∪ U)
      rw [sum, reciprocal_range] at h
      linarith
    have pos := leading_pos hb U
    have k1 : (1:ℚ) ≤ k := by exact_mod_cast hk
    have bound := normalized_upper b U hb
    rw [← hk', max_eq_right k1] at bound
    have strict : normalized b U < 1 + ((2:ℚ)^r)⁻¹ / k :=
      bound.trans_lt (by gcongr)
    unfold normalized at strict
    field_simp at strict
    linarith
  have left := tight 1 S (by decide) hrS (S.card-1) (by omega)
    (by rw [Nat.cast_sub (by omega : 1 ≤ S.card)]; push_cast; ring)
  have right := tight 3 T (by decide) hrT (T.card+1) (by omega) (by push_cast; ring)
  have l := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hT₁.trans_eq heq.symm)
    (by positivity : 0 ≤ ((S.card-1 : ℕ):ℚ)*2^r)) left
  have u := lt_of_le_of_lt (mul_le_mul_of_nonneg_left (hS₁.trans_eq heq)
    (by positivity : 0 ≤ ((T.card+1 : ℕ):ℚ)*2^r)) right
  simp only [leading, Nat.one_ascFactorial, hPS, hPT, A, B] at l u
  exact ⟨by exact_mod_cast l, by exact_mod_cast u⟩

end Leading
namespace LowBits

/-- In a collision the first differing index precedes every difference in the other direction by at least two. -/
theorem first_difference_gap (S T : Finset ℕ) (hS : S.Nonempty)
    (h : (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, 2 ^ (i + 1)) =
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)) :
    (∃ k ∈ S \ T, ∀ i ∈ T \ S, k + 2 ≤ i) ∨
      (∃ k ∈ T \ S, ∀ i ∈ S \ T, k + 2 ≤ i) := by
  let row (b : ℕ) (S : Finset ℕ) : ℕ :=
    ∑ I ∈ S.powerset, b.ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1)

  have row_insert (b i : ℕ) {S : Finset ℕ} (hi : i ∉ S) :
      row b (insert i S) = row b S + b * 2 ^ (i + 1) * row (b + 1) S := by
    simp only [row, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro I hI
    have hiI : i ∉ I := fun h => hi (Finset.mem_powerset.mp hI h)
    rw [Finset.card_insert_of_notMem hiI, Finset.prod_insert hiI,
      Nat.ascFactorial_succ, ← Nat.succ_ascFactorial]
    ring

  have linear_mod (a b : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, a ≤ i) :
      row b S ≡ 1 + b * (∑ i ∈ S, 2 ^ (i + 1)) [MOD 2 ^ (a + 4)] := by
    induction S using Finset.induction_on generalizing b with
    | empty => simp [row]; rfl
    | @insert i S hi ih =>
      have hil : a ≤ i := hS i (Finset.mem_insert_self _ _)
      have hSl : ∀ j ∈ S, a ≤ j := fun j hj => hS j (Finset.mem_insert_of_mem hj)
      have hb : 2 ∣ b * (b + 1) := by
        rcases Nat.even_or_odd b with he | ho
        · exact dvd_mul_of_dvd_left (even_iff_two_dvd.mp he) _
        · have hd : 2 ∣ b + 1 := by obtain ⟨k, hk⟩ := ho; omega
          exact dvd_mul_of_dvd_right hd _
      obtain ⟨d, hd⟩ := hb
      have hdiv : 2 ^ (a + 4) ∣ b * 2 ^ (i + 1) * ((b + 1) * ∑ j ∈ S, 2 ^ (j + 1)) := by
        simp only [Finset.mul_sum]
        apply Finset.dvd_sum
        intro j hj
        have hjl := hSl j hj
        have hne : i ≠ j := fun h => hi (h ▸ hj)
        refine dvd_trans (pow_dvd_pow 2 (show a + 4 ≤ (i + 1) + (j + 1) + 1 by omega)) ?_
        refine ⟨d, ?_⟩
        calc
          _ = (b * (b + 1)) * (2 ^ (i + 1) * 2 ^ (j + 1)) := by ring
          _ = 2 ^ ((i + 1) + (j + 1) + 1) * d := by rw [hd, pow_add, pow_add]; norm_num; ring
      have hterm : b * 2 ^ (i + 1) * row (b + 1) S ≡ b * 2 ^ (i + 1) [MOD 2 ^ (a + 4)] := by
        refine ((ih (b + 1) hSl).mul_left _).trans ?_
        rw [mul_add, mul_one]
        simpa using (Nat.ModEq.refl (b * 2 ^ (i + 1))).add (Nat.modEq_zero_iff_dvd.mpr hdiv)
      rw [row_insert b i hi, Finset.sum_insert hi]
      convert (ih b hSl).add hterm using 1; ring

  let mask (a : ℕ) (S : Finset ℕ) : ℕ :=
    (if a ∈ S then 1 else 0) + (if a + 1 ∈ S then 2 else 0) +
      (if a + 2 ∈ S then 4 else 0)

  have sum_mod (a : ℕ) (S : Finset ℕ) (hS : ∀ i ∈ S, a ≤ i) :
      (∑ i ∈ S, 2 ^ (i + 1)) ≡ 2 ^ (a + 1) * mask a S [MOD 2 ^ (a + 4)] := by
    let digit (i : ℕ) : ℕ :=
      (if i = a then 1 else 0) + (if i = a + 1 then 2 else 0) +
        (if i = a + 2 then 4 else 0)
    have hsum : (∑ i ∈ S, digit i) = mask a S := by
      simp only [digit, mask, Finset.sum_add_distrib, Finset.sum_ite_eq']
    rw [← hsum, Finset.mul_sum]
    apply Nat.ModEq.sum
    intro i hi
    have h := hS i hi
    by_cases h0 : i = a
    · subst i; simp [digit]; rfl
    by_cases h1 : i = a + 1
    · subst i
      simp [digit, pow_succ]; rfl
    by_cases h2 : i = a + 2
    · subst i
      have he : (2 : ℕ) ^ (a + 2 + 1) = 2 ^ (a + 1) * 4 := by
        rw [show a + 2 + 1 = a + 1 + 2 by omega, pow_add]
        rfl
      simp only [digit, h0, h1, if_false, if_true, zero_add, he]
      rfl
    simp only [digit, h0, h1, h2, if_false, add_zero, mul_zero]
    exact Nat.modEq_zero_iff_dvd.mpr (pow_dvd_pow 2 (by omega))

  have mask_compatibility (a : ℕ) (S T : Finset ℕ)
      (ha : a ∈ S ∨ a ∈ T) (hc : mask a S ≡ 3 * mask a T [MOD 8]) :
      a ∈ S ∧ a ∈ T ∧ ((a + 1 ∈ S ∧ a + 1 ∉ T) ∨ (a + 1 ∈ T ∧ a + 1 ∉ S)) ∧
        (a + 2 ∈ S ↔ a + 2 ∈ T) := by
    have finite : ∀ s0 t0 s1 t1 s2 t2 : Bool,
        (s0 = true ∨ t0 = true) →
        (((if s0 = true then 1 else 0) + (if s1 = true then 2 else 0) +
          (if s2 = true then 4 else 0)) ≡
          3 * ((if t0 = true then 1 else 0) + (if t1 = true then 2 else 0) +
            (if t2 = true then 4 else 0)) [MOD 8]) →
        s0 = true ∧ t0 = true ∧ ((s1 = true ∧ t1 ≠ true) ∨ (t1 = true ∧ s1 ≠ true)) ∧
          (s2 = true ↔ t2 = true) := by
      intro s0 t0 s1 t1 s2 t2
      cases s0 <;> cases t0 <;> cases s1 <;> cases t1 <;> cases s2 <;> cases t2 <;> decide
    have checked := finite (decide (a ∈ S)) (decide (a ∈ T))
      (decide (a + 1 ∈ S)) (decide (a + 1 ∈ T)) (decide (a + 2 ∈ S)) (decide (a + 2 ∈ T))
    simp only [ne_eq, decide_eq_true_eq] at checked
    exact checked ha hc
  have he : row 1 S = row 3 T := by simpa [row, Nat.one_ascFactorial] using h
  have hu : (S ∪ T).Nonempty := hS.mono Finset.subset_union_left
  let a := (S ∪ T).min' hu
  have ha : a ∈ S ∨ a ∈ T := Finset.mem_union.mp (Finset.min'_mem _ _)
  have hSl : ∀ i ∈ S, a ≤ i := fun i hi => Finset.min'_le _ _ (Finset.mem_union_left _ hi)
  have hTl : ∀ i ∈ T, a ≤ i := fun i hi => Finset.min'_le _ _ (Finset.mem_union_right _ hi)
  have hl (b : ℕ) (U : Finset ℕ) (hU : ∀ i ∈ U, a ≤ i) :
      row b U ≡ 1 + b * (2 ^ (a + 1) * mask a U) [MOD 2 ^ (a + 4)] :=
    (linear_mod a b U hU).trans ((Nat.ModEq.refl 1).add ((sum_mod a U hU).mul_left b))
  have hc := (hl 1 S hSl).symm.trans (he ▸ hl 3 T hTl)
  have hc' := Nat.ModEq.add_left_cancel' 1 hc
  rw [one_mul, mul_left_comm 3, show a + 4 = (a + 1) + 3 by omega, pow_add] at hc'
  have hmask : mask a S ≡ 3 * mask a T [MOD 8] :=
    Nat.ModEq.mul_left_cancel' (by positivity : (2 : ℕ) ^ (a + 1) ≠ 0) hc'
  obtain ⟨hs, ht, hb, hc₂⟩ := mask_compatibility a S T ha hmask
  rcases hb with ⟨hs₁, ht₁⟩ | ⟨ht₁, hs₁⟩
  · left
    refine ⟨a + 1, Finset.mem_sdiff.mpr ⟨hs₁, ht₁⟩, ?_⟩
    intro i hi
    obtain ⟨hiT, hiS⟩ := Finset.mem_sdiff.mp hi
    have hlower := hTl i hiT
    have h0 : i ≠ a := fun h => hiS (h ▸ hs)
    have h1 : i ≠ a + 1 := fun h => ht₁ (h ▸ hiT)
    have h2 : i ≠ a + 2 := fun h => hiS (h ▸ hc₂.mpr (h ▸ hiT))
    omega
  · right
    refine ⟨a + 1, Finset.mem_sdiff.mpr ⟨ht₁, hs₁⟩, ?_⟩
    intro i hi
    obtain ⟨hiS, hiT⟩ := Finset.mem_sdiff.mp hi
    have hlower := hSl i hiS
    have h0 : i ≠ a := fun h => hiT (h ▸ ht)
    have h1 : i ≠ a + 1 := fun h => hs₁ (h ▸ hiS)
    have h2 : i ≠ a + 2 := fun h => hiT (h ▸ hc₂.mp (h ▸ hiS))
    omega

end LowBits

namespace Reciprocal

set_option maxHeartbeats 1000000 in
theorem recipOrder {N k : ℕ} {A B : Finset ℕ} (hkA : k ∈ A) (hkB : k ∉ B)
    (htail : ∀ i ∈ B \ A, k + 2 ≤ i) :
    (∑ J ∈ B.powerset, ((N - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹) <
    ∑ J ∈ A.powerset, ((N - J.card).factorial : ℚ) *
      ∏ i ∈ J, ((2 : ℚ) ^ (i + 1))⁻¹ := by
  let r (i : ℕ) : ℚ := ((2 : ℚ) ^ (i + 1))⁻¹

  let U (N : ℕ) (A : Finset ℕ) : ℚ :=
    ∑ J ∈ A.powerset, ((N - J.card).factorial : ℚ) * ∏ i ∈ J, r i

  have r_pos (i : ℕ) : 0 < r i := by unfold r; positivity

  have r_le_half (i : ℕ) : r i ≤ 1 / 2 := by
    unfold r
    rw [pow_succ, mul_inv_rev]
    have hpow : (1 : ℚ) ≤ 2 ^ i := one_le_pow₀ (by norm_num)
    have hinv : ((2 : ℚ) ^ i)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hpow
    linarith

  have range_sum (n : ℕ) :
      ∑ i ∈ Finset.range n, r i = 1 - ((2 : ℚ) ^ n)⁻¹ := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, ih]
      simp only [r, pow_succ, mul_inv_rev]
      ring

  have sum_r_lt_one (D : Finset ℕ) : ∑ i ∈ D, r i < 1 := by
    obtain ⟨M, hM⟩ := D.bddAbove
    have hsub : D ⊆ Finset.range (M + 1) := fun i hi =>
      Finset.mem_range.mpr (Nat.lt_succ_of_le (hM hi))
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => (r_pos i).le).trans_lt
      (by rw [range_sum]; have hp : (0 : ℚ) < ((2 : ℚ) ^ (M + 1))⁻¹ := by positivity
          linarith)

  have tail_sum_lt {k : ℕ} {D : Finset ℕ}
      (ht : ∀ i ∈ D, k + 2 ≤ i) : ∑ i ∈ D, r i < r k / 2 := by
    have hd : Disjoint D (Finset.range (k + 2)) := Finset.disjoint_left.mpr fun i hi hj =>
      (not_lt_of_ge (ht i hi)) (Finset.mem_range.mp hj)
    have h := sum_r_lt_one (D ∪ Finset.range (k + 2))
    rw [Finset.sum_union hd, range_sum] at h
    have hr : ((2 : ℚ) ^ (k + 2))⁻¹ = r k / 2 := by
      change ((2 : ℚ) ^ ((k + 1) + 1))⁻¹ = _
      rw [pow_succ, mul_inv_rev]
      dsimp only [r]
      ring
    rw [hr] at h
    linarith

  have tail_product_bound (D : Finset ℕ) :
      (1 - ∑ i ∈ D, r i) * ∏ i ∈ D, (1 + r i) ≤ 1 := by
    induction D using Finset.induction_on with
    | empty => simp
    | @insert i D hi ih =>
      rw [Finset.sum_insert hi, Finset.prod_insert hi, ← mul_assoc]
      have hs : 0 ≤ ∑ j ∈ D, r j := Finset.sum_nonneg fun j _ => (r_pos j).le
      have hpos : 0 ≤ ∏ j ∈ D, (1 + r j) := Finset.prod_nonneg fun j _ => by
        linarith [r_pos j]
      have hh : (1 - (r i + ∑ j ∈ D, r j)) * (1 + r i) ≤ 1 - ∑ j ∈ D, r j := by
        nlinarith [mul_nonneg (r_pos i).le hs, sq_nonneg (r i)]
      exact (mul_le_mul_of_nonneg_right hh hpos).trans ih

  have tail_prod_lt {k : ℕ} {D : Finset ℕ} (ht : ∀ i ∈ D, k + 2 ≤ i) :
      ∏ i ∈ D, (1 + r i) - 1 < r k := by
    let s : ℚ := ∑ i ∈ D, r i
    let p : ℚ := ∏ i ∈ D, (1 + r i)
    change p - 1 < r k
    have hs : s < r k / 2 := tail_sum_lt ht
    have hhalf : s < 1 / 2 := by linarith [r_le_half k]
    have hbound : (1 - s) * p ≤ 1 := tail_product_bound D
    have haux : 1 < (1 - s) * (1 + r k) := by
      have h1 : 0 < r k / 2 - s := by linarith
      have h2 : 0 < r k * (1 / 2 - s) := mul_pos (r_pos k) (by linarith)
      nlinarith
    have hp : p < 1 + r k :=
      lt_of_mul_lt_mul_left (hbound.trans_lt haux) (by linarith)
    linarith

  have U_insert (N i : ℕ) {A : Finset ℕ} (hi : i ∉ A) :
      U N (insert i A) = U N A + r i * U (N - 1) A := by
    simp only [U, Finset.sum_powerset_insert hi, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro J hJ
    have hiJ : i ∉ J := fun h => hi (Finset.mem_powerset.mp hJ h)
    rw [Finset.card_insert_of_notMem hiJ, Finset.prod_insert hiJ,
      show N - (J.card + 1) = N - 1 - J.card by omega]
    ring

  have U_mono (N : ℕ) {A B : Finset ℕ} (hAB : A ⊆ B) : U N A ≤ U N B :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.powerset_mono.mpr hAB) fun J _ _ =>
      mul_nonneg (by positivity) (Finset.prod_nonneg fun i _ => (r_pos i).le)

  have U_tail_lt {k : ℕ} {D : Finset ℕ} (ht : ∀ i ∈ D, k + 2 ≤ i) (N : ℕ) :
      U N D < U N {k} := by
    have he : ∅ ∈ D.powerset := Finset.mem_powerset.mpr (Finset.empty_subset D)
    have h₁ : U N D ≤ (N.factorial : ℚ) + ((N - 1).factorial : ℚ) *
        ((∏ i ∈ D, (1 + r i)) - 1) := by
      unfold U
      rw [Finset.prod_one_add, ← Finset.sum_erase_add _ _ he, ← Finset.sum_erase_add _ _ he]
      simp only [Finset.card_empty, Nat.sub_zero, Finset.prod_empty, mul_one, add_sub_cancel_right,
        Finset.mul_sum, add_comm (N.factorial : ℚ)]
      apply add_le_add_left
      apply Finset.sum_le_sum
      intro J hJ
      have hJnon : J.Nonempty := Finset.nonempty_iff_ne_empty.mpr (Finset.mem_erase.mp hJ).1
      have hc : 0 < J.card := Finset.card_pos.mpr hJnon
      have hfact : (((N - J.card).factorial : ℕ) : ℚ) ≤ ((N - 1).factorial : ℚ) := by
        exact_mod_cast Nat.factorial_le (show N - J.card ≤ N - 1 by omega)
      exact mul_le_mul_of_nonneg_right hfact (Finset.prod_nonneg fun i _ => (r_pos i).le)
    have htail := tail_prod_lt ht
    have hfactpos : (0 : ℚ) < (N - 1).factorial := by exact_mod_cast Nat.factorial_pos (N - 1)
    have hempty (j : ℕ) : U j ∅ = (j.factorial : ℚ) := by simp [U]
    calc
      U N D ≤ (N.factorial : ℚ) + ((N - 1).factorial : ℚ) *
          ((∏ i ∈ D, (1 + r i)) - 1) := h₁
      _ < (N.factorial : ℚ) + ((N - 1).factorial : ℚ) * r k :=
        add_lt_add_right (mul_lt_mul_of_pos_left htail hfactpos) _
      _ = U N {k} := by
        change _ = U N (insert k ∅)
        rw [U_insert N k (by simp), hempty, hempty, mul_comm (r k)]

  have U_common_lt {k : ℕ} {D : Finset ℕ} (ht : ∀ i ∈ D, k + 2 ≤ i)
      (C : Finset ℕ) (hd : Disjoint C D) (hkC : k ∉ C) (N : ℕ) :
      U N (C ∪ D) < U N (insert k C) := by
    induction C using Finset.induction_on generalizing N with
    | empty => simpa using U_tail_lt ht N
    | @insert i C hi ih =>
      have hiD : i ∉ D := fun h => Finset.disjoint_left.mp hd (Finset.mem_insert_self ..) h
      have hCD : Disjoint C D := hd.mono_left (Finset.subset_insert i C)
      have hkC' : k ∉ C := fun h => hkC (Finset.mem_insert_of_mem h)
      have hik : i ≠ k := fun h => hkC (h ▸ Finset.mem_insert_self i C)
      rw [Finset.insert_union, Finset.insert_comm k i,
        U_insert N i (by simp [hi, hiD]), U_insert N i (by simp [hik, hi])]
      exact add_lt_add (ih hCD hkC' N) (mul_lt_mul_of_pos_left (ih hCD hkC' (N - 1)) (r_pos i))

  change U N B < U N A
  let C := A ∩ B
  let D := B \ A
  have hB : C ∪ D = B := by
    dsimp [C, D]
    rw [Finset.union_comm, Finset.inter_comm, Finset.sdiff_union_inter]
  have hd : Disjoint C D := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_sdiff.mp hj).2 (Finset.mem_inter.mp hi).1
  have hkC : k ∉ C := fun h => hkB (Finset.mem_inter.mp h).2
  have hsub : insert k C ⊆ A := Finset.insert_subset_iff.mpr ⟨hkA, Finset.inter_subset_left⟩
  have h := U_common_lt htail C hd hkC N
  rw [hB] at h
  exact h.trans_le (U_mono N hsub)

end Reciprocal

/-- The ordinary and exceptional indices cannot give the same magnitude
when their numbers of prime factors, counted with multiplicity, agree. -/
theorem no_equal_prime_factor_count_collision (S T : Finset ℕ)
    (hcard : S.card = T.card + 2) :
    (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2 : ℕ) ^ (i + 1)) ≠
      ∑ I ∈ T.powerset, (3 : ℕ).ascFactorial I.card * ∏ i ∈ I, 2 ^ (i + 1) := by
  intro he
  have hs : S.Nonempty := Finset.card_pos.mp (by omega)
  have hrec := (Leading.controls S T (by omega) he).1 hcard
  rcases LowBits.first_difference_gap S T hs he with ⟨k, hk, htail⟩ | ⟨k, hk, htail⟩
  · obtain ⟨hkS, hkT⟩ := Finset.mem_sdiff.mp hk
    exact (Reciprocal.recipOrder (N := S.card) hkS hkT htail).ne hrec.symm
  · obtain ⟨hkT, hkS⟩ := Finset.mem_sdiff.mp hk
    exact (Reciprocal.recipOrder (N := S.card) hkT hkS htail).ne hrec

/-- Fix the two factorial coefficients. In a window of width ratio
at most (4/3)^2 < 2 the exponent difference is unique. -/
theorem unique_difference (p q a b c d : ℕ)
    (h₁ : 3*(q*2^b) < 4*(p*2^a)) (h₂ : 3*(p*2^a) < 4*(q*2^b))
    (h₃ : 3*(q*2^d) < 4*(p*2^c)) (h₄ : 3*(p*2^c) < 4*(q*2^d)) :
    a + d = c + b := by
  have cmp (i j k l : ℕ)
      (lo : 3*(q*2^j) < 4*(p*2^i)) (hi : 3*(p*2^k) < 4*(q*2^l)) :
      k+j ≤ i+l := by
    by_contra! h
    have pow : 2^(i+l+1) ≤ 2^(k+j) := Nat.pow_le_pow_right (by decide) h
    have cross := Nat.mul_le_mul_left (p*q) pow
    simp only [pow_add, pow_one] at cross
    have bound := Nat.mul_lt_mul_of_lt_of_lt lo hi
    linarith only [cross,bound, Nat.zero_le (p*q*(2^i*2^l))]
  exact Nat.le_antisymm (cmp c d a b h₃ h₂) (cmp a b c d h₁ h₄)

theorem narrow {D X Y : ℕ} (h : D*Y < (D+1)*X) (hd : 3 ≤ D) :
    3*Y < 4*X := by
  by_cases le : Y ≤ X
  · have pos : 0 < X := by by_contra! neg; simp [show X=0 by omega] at h
    omega
  have step : D*X + 3*Y ≤ D*Y + 3*X := by
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hd
    obtain ⟨f, hf⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_ge le)
    rw [he,hf]
    nlinarith only [Nat.zero_le (e*f)]
  linarith only [step,h]


/-- For equal even sizes n, only n immediately below a power of
two times the square root of two can survive. -/
theorem equal_sizes {n a b : ℕ} (hn : 2 ≤ n) (even : Even n)
    (lo : (n-1)*((3:ℕ).ascFactorial n * 2^b) < (n-1+1)*(n.factorial*2^a))
    (hi : (n+1)*(n.factorial*2^a) < (n+1+1)*((3:ℕ).ascFactorial n * 2^b)) :
    ∃ j : ℕ, a = b+2*j ∧ n*(n+1) < 2*4^j ∧ 2*4^j < (n+2)^2 := by
  have fact : 2*(3:ℕ).ascFactorial n = (n+2)*(n+1)*n.factorial := by
    have h := Nat.factorial_mul_ascFactorial 2 n
    rw [add_comm 2 n, Nat.factorial_succ (n+1), Nat.factorial_succ n, ← mul_assoc] at h
    exact h
  have L : n*(n+1)*2^b < 2^(a+1) := by
    have h : n*n ≤ (n-1)*(n+2) := by
      obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
      rw [show 2+k-1 = k+1 by omega]
      nlinarith
    rw [show n-1+1=n by omega] at lo
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (n*n.factorial))
    calc
      _ = (n*n)*((n+1)*n.factorial*2^b) := by ring
      _ ≤ ((n-1)*(n+2))*((n+1)*n.factorial*2^b) := Nat.mul_le_mul_right _ h
      _ = (n-1)*((n+2)*(n+1)*n.factorial*2^b) := by ring
      _ = 2*((n-1)*((3:ℕ).ascFactorial n*2^b)) := by rw [← fact]; ring
      _ < 2*(n*(n.factorial*2^a)) := Nat.mul_lt_mul_of_pos_left lo (by decide)
      _ = _ := by rw [pow_succ]; ring
  have U : 2^(a+1) < (n+2)^2*2^b := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le ((n+1)*n.factorial))
    calc
      _ = 2*((n+1)*(n.factorial*2^a)) := by rw [pow_succ]; ring
      _ < 2*((n+1+1)*((3:ℕ).ascFactorial n*2^b)) := Nat.mul_lt_mul_of_pos_left hi (by decide)
      _ = (n+1+1)*((2*(3:ℕ).ascFactorial n)*2^b) := by ring
      _ = _ := by rw [fact]; ring
  have ab : b ≤ a := by
    by_contra! h
    have one : 1 ≤ n*(n+1) := by nlinarith
    exact L.not_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) h).trans
      (Nat.le_mul_of_pos_left _ one))
  let t := a+1-b
  have split : 2^(a+1) = 2^t * 2^b := by rw [← pow_add, show t+b=a+1 by unfold t; omega]
  rw [split] at L U
  have l := lt_of_mul_lt_mul_right L (Nat.zero_le _)
  have u := lt_of_mul_lt_mul_right U (Nat.zero_le _)
  have odd : t%2=1 := by
    by_contra bad
    let j := t/2
    have hj : 0 < j := by
      have ht : 0 < t := by unfold t; omega
      unfold j; omega
    have e : 2^t = (2^j)^2 := by rw [← pow_mul, show j*2=t by unfold j; omega]
    rw [e] at l u
    have l' : n < 2^j := by
      by_contra! h
      exact l.not_ge ((Nat.pow_le_pow_left h 2).trans (by nlinarith))
    have u' : 2^j < n+2 := by
      by_contra! h
      exact u.not_ge (Nat.pow_le_pow_left h 2)
    have p : 2^j = 2 * 2^(j-1) := by rw [← pow_succ', Nat.sub_add_cancel hj]
    obtain ⟨w, hw⟩ := even
    omega
  refine ⟨t/2, by unfold t at odd ⊢; omega, ?_⟩
  have e : 2^t = 2*4^(t/2) := by
    calc
      _ = 2^(2*(t/2)+1) := congrArg (fun m : ℕ => 2^m) (by omega)
      _ = _ := by rw [pow_succ', pow_mul]; rfl
  rw [← e]
  exact ⟨l,u⟩

/-- The ordinary support is smaller. Only exponents meeting
the window test for every common lower bound remain. -/
def H1 : Prop :=
  ∀ S T : Finset ℕ, Even S.card → Even T.card → 2 ≤ S.card → S.card < T.card →
  (let X := S.card.factorial * 2^(∑ i ∈ S, (i+1))
   let Y := (3:ℕ).ascFactorial T.card * 2^(∑ i ∈ T, (i+1))
   ∀ r : ℕ, (∀ i ∈ S, r ≤ i) → (∀ i ∈ T, r ≤ i) →
      let D := (S.card-1)*2^r
      let E := (T.card+1)*2^r
      D*Y < (D+1)*X ∧ E*X < (E+1)*Y) →
  (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2:ℕ)^(i+1)) ≠
    ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

/-- The ordinary support has at least four more weights. -/
def H2 : Prop :=
  ∀ S T : Finset ℕ, Even S.card → Even T.card → 2 ≤ S.card → T.card + 4 ≤ S.card →
  (let X := S.card.factorial * 2^(∑ i ∈ S, (i+1))
   let Y := (3:ℕ).ascFactorial T.card * 2^(∑ i ∈ T, (i+1))
   ∀ r : ℕ, (∀ i ∈ S, r ≤ i) → (∀ i ∈ T, r ≤ i) →
      let D := (S.card-1)*2^r
      let E := (T.card+1)*2^r
      D*Y < (D+1)*X ∧ E*X < (E+1)*Y) →
  (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2:ℕ)^(i+1)) ≠
    ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

/-- Equal sizes have an additional sparse list of possible cardinalities. -/
def H3 : Prop :=
  ∀ S T : Finset ℕ, Even S.card → Even T.card → 2 ≤ S.card → S.card = T.card →
  (∃ j : ℕ, (∑ i ∈ S, (i+1)) = (∑ i ∈ T, (i+1))+2*j ∧
    S.card*(S.card+1) < 2*4^j ∧ 2*4^j < (S.card+2)^2) →
  (let X := S.card.factorial * 2^(∑ i ∈ S, (i+1))
   let Y := (3:ℕ).ascFactorial T.card * 2^(∑ i ∈ T, (i+1))
   ∀ r : ℕ, (∀ i ∈ S, r ≤ i) → (∀ i ∈ T, r ≤ i) →
      let D := (S.card-1)*2^r
      let E := (T.card+1)*2^r
      D*Y < (D+1)*X ∧ E*X < (E+1)*Y) →
  (∑ I ∈ S.powerset, I.card.factorial * ∏ i ∈ I, (2:ℕ)^(i+1)) ≠
    ∑ I ∈ T.powerset, (3:ℕ).ascFactorial I.card * ∏ i ∈ I, 2^(i+1)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a359795_R1.H1 := by
  intro small large same S T hs ht ne eq
  have pos := Finset.card_pos.mpr ne
  obtain ⟨a, ha⟩ := hs
  obtain ⟨b, hb⟩ := ht
  have two : 2 ≤ S.card := by omega
  have window := (Leading.controls S T two eq).2
  have diff : S.card ≠ T.card + 2 :=
    fun h => no_equal_prime_factor_count_collision S T h eq
  rcases lt_trichotomy S.card T.card with lt|eqc|gt
  · exact small S T ⟨a,ha⟩ ⟨b,hb⟩ two lt window eq
  · have pair := window 0 (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    simp only [← eqc, pow_zero, mul_one] at pair
    exact same S T ⟨a,ha⟩ ⟨b,hb⟩ two eqc (equal_sizes two ⟨a,ha⟩ pair.1 pair.2) window eq
  · exact large S T ⟨a,ha⟩ ⟨b,hb⟩ two (by omega) window eq

end OMA.R_oeis_a359795_R1_H1_R2
