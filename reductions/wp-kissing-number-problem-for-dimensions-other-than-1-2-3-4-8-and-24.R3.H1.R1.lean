import OMAReductions.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3

-- Reduction wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.H1.R1 of step wp-kissing-number-problem-for-dimensions-other-than-1-2-3-4-8-and-24.R3.H1
-- Credit: @Falcury

namespace OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3_H1_R1

/-!
# A missing band in five dimensions and the 22-point equatorial obstruction

Use unit vectors (x,z) with mutual inner products at most 1/2.
Seven points at height at least sqrt(1/2) allow at most one other at
height .663 or above. At eight the frame is tight and centered, all
eight lie exactly at the threshold, and the next height is below .22.

For either sign of the pole, use these estimates to show that at most
eighteen points fit if each point outside the two high caps has
horizontal ℓ¹ norm at most one and exceeds 1/2 only in two allowed
signed directions. In particular any code containing the equatorial
4-cube and six of its signed coordinate axes has at most 40 points.

The proof refines the one-sided projection method of PR #303622.
The two remaining exclusions address a saturated cap and the case
where no frame has one. Neither exclusion is established here.
-/

open Finset


-- The moment calculation builds on the one-sided argument in PR #303622.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c0c546074e2c84495a9666a8058f897c1b5175ef/proofs/mo-85126.lean#L18-L39 (via LTS Wiki)
-- Adapted to a rectangular coordinate array.
private lemma gram_sum_sq {V : Type} (X : V → Fin 4 → ℝ) (S : Finset V) :
    ∑ i : Fin 4, ∑ j : Fin 4, (∑ u ∈ S, X u i * X u j) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (∑ j, X u j * X v j) ^ 2 := by
  have h1 : ∀ i j : Fin 4, (∑ u ∈ S, X u i * X u j) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, (X u i * X v i) * (X u j * X v j) := by
    intro i j
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun v _ => by ring)
  simp_rw [h1]
  trans (∑ i : Fin 4, ∑ u ∈ S, ∑ v ∈ S, ∑ j : Fin 4, (X u i * X v i) * (X u j * X v j))
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u _ => Finset.sum_comm)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
  rw [sq]

set_option maxHeartbeats 1300000 in
theorem frame {k : ℕ} (X : Fin k → Fin 4 → ℝ) (s : Finset (Fin k))
    (hu : ∀ i ∈ s, ∑ j, X i j ^ 2 = 1)
    (w : Fin k → ℝ)
    (hp : ∀ i ∈ s, ∀ l ∈ s, i ≠ l →
      (∑ j, X i j * X l j)^2 + (∑ j, X i j * X l j) ≤ w i + w l) :
    (s.card : ℝ)^2 ≤ 8 * s.card + 8 * (s.card-1:ℝ) * (∑ i ∈ s, w i) ∧
    (s.card = 8 → (∀ i ∈ s, w i = 0) →
      (∀ j, ∑ i ∈ s, X i j = 0) ∧
      ∀ p q, ∑ i ∈ s, X i p * X i q = if p = q then 2 else 0) := by
  let G (i l) := ∑ j, X i j * X l j
  let A (p q : Fin 4) := ∑ i ∈ s, X i p * X i q
  have E : (∑ i ∈ s, ∑ l ∈ s, G i l) = ∑ j, (∑ i ∈ s, X i j)^2 := by
    symm
    trans ∑ i ∈ s, ∑ j, ∑ l ∈ s, X i j * X l j
    · rw [sum_comm (s := s) (t := univ)]
      refine sum_congr rfl fun j _ => ?_
      rw [sq, sum_mul]
      exact sum_congr rfl fun i _ => mul_sum _ _ _
    exact sum_congr rfl fun _ _ => sum_comm
  have et : ∑ p, A p p = s.card := by
    unfold A
    rw [sum_comm]
    simp only [← sq, sum_congr rfl hu, sum_const, nsmul_eq_mul, mul_one]
  let c := (s.card : ℝ) / 4
  let D (p q : Fin 4) := A p q - if p = q then c else 0
  have F : (∑ p, ∑ q, D p q ^ 2) =
      (∑ i ∈ s, ∑ l ∈ s, G i l ^ 2) - (s.card : ℝ)^2/4 := by
    have d (p q) : D p q ^ 2 = A p q ^ 2 +
        if p = q then c^2-2*c*A p p else 0 := by
      unfold D
      split_ifs with h
      · subst q; ring
      · ring
    simp only [d, sum_add_distrib, sum_ite_eq, mem_univ, if_true,
      sum_sub_distrib, ← mul_sum, et, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    change (∑ p, ∑ q, A p q ^ 2) + _ = (∑ i ∈ s, ∑ l ∈ s, G i l ^ 2) - _
    unfold A G c
    rw [gram_sum_sq]
    push_cast
    ring
  have bd (i) (hi : i ∈ s) (l) (hl : l ∈ s) :
      G i l ^ 2 + G i l ≤ w i + w l + if l = i then 2 - 2*w i else 0 := by
    split_ifs with he
    · subst l
      simp only [G, ← sq, hu i hi]
      linarith
    · rw [add_zero]; exact hp i hi l hl (Ne.symm he)
  have total := sum_le_sum (s := s) (fun i hi => sum_le_sum (s := s) (bd i hi))
  have ee : ∑ i ∈ s, (if i ∈ s then 2 - 2*w i else 0) = ∑ i ∈ s, (2 - 2*w i) :=
    sum_congr rfl fun i hi => if_pos hi
  simp only [sum_add_distrib, sum_const, nsmul_eq_mul, sum_ite_eq', ee,
    sum_sub_distrib, ← mul_sum, E] at total
  have p1 : 0 ≤ ∑ j, (∑ i ∈ s, X i j)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have p2 : 0 ≤ ∑ p, ∑ q, D p q ^ 2 :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  refine ⟨by linarith only [F,total,p1,p2], ?_⟩
  intro hs hw
  have hz : ∑ i ∈ s, w i = 0 := sum_eq_zero hw
  rw [hz, hs] at total
  rw [hs] at F
  norm_num at total F
  constructor
  · intro j
    have h := single_le_sum (s := univ) (f := fun j => (∑ i ∈ s, X i j)^2)
      (fun _ _ => sq_nonneg _) (mem_univ j)
    nlinarith only [h, F,total,p2, sq_nonneg (∑ i ∈ s, X i j)]
  · intro p q
    have h := single_le_sum (s := univ) (f := fun p => ∑ q, D p q ^ 2)
      (fun _ _ => sum_nonneg fun _ _ => sq_nonneg _) (mem_univ p)
    have h' := single_le_sum (s := univ) (f := fun q => D p q ^ 2)
      (fun _ _ => sq_nonneg _) (mem_univ q)
    have he : D p q = 0 := by nlinarith only [h,h', F,total,p1, sq_nonneg (D p q)]
    have hc : c = 2 := by norm_num [c,hs]
    unfold D A at he
    rw [hc] at he
    exact sub_eq_zero.mp he

theorem covering {k : ℕ} (X : Fin k → Fin 4 → ℝ) (s : Finset (Fin k))
    (hu : ∀ i ∈ s, ∑ j, X i j ^ 2 = 1)
    (hp : ∀ i ∈ s, ∀ l ∈ s, i ≠ l → ∑ j, X i j * X l j ≤ 0)
    (hs : s.card = 8) (v : Fin 4 → ℝ) (a : ℝ)
    (hv : ∀ i ∈ s, ∑ j, X i j * v j ≤ a) : ∑ j, v j ^ 2 ≤ 4*a^2 ∧
      (∀ i ∈ s, v = X i → ∃ l ∈ s, i ≠ l ∧ 0 ≤ ∑ j, X l j * X i j) := by
  have hp' (i) (hi : i ∈ s) (l) (hl : l ∈ s) (hne : i ≠ l) :
      (∑ j, X i j * X l j)^2 + (∑ j, X i j * X l j) ≤ (0:ℝ) + 0 := by
    have h : 0 ≤ ∑ j, (X i j + X l j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, hu i hi, hu l hl] at h
    nlinarith [hp i hi l hl hne]
  obtain ⟨hc, hf⟩ := (frame X s hu (fun _ => 0) hp').2 hs (by simp)
  let b i := ∑ j, X i j * v j
  have e (p) : ∑ l ∈ s, X l p * b l = 2 * v p := by
    unfold b
    simp only [mul_sum, ← mul_assoc]
    rw [sum_comm]
    simp only [← sum_mul, hf, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true]
  have h (i) (hi : i ∈ s) : b i ^ 2 ≤ a^2 := by
    let G (l) := ∑ j, X i j * X l j
    have h1 : ∑ l ∈ s, G l = 0 := by
      unfold G
      rw [sum_comm]
      simp only [← mul_sum, hc, mul_zero, sum_const_zero]
    have h2 : ∑ l ∈ s, G l * b l = 2 * b i := by
      unfold G b
      simp only [sum_mul, mul_assoc]
      rw [sum_comm]
      refine Eq.trans (sum_congr rfl fun p _ => ?_) (mul_sum univ (fun j => X i j * v j) 2).symm
      change ∑ l ∈ s, X i p * (X l p * b l) = _
      rw [← mul_sum, e]; ring
    have h3 : ∀ l ∈ s, G l * a + (if l = i then b i - a else 0) ≤ G l * b l := by
      intro l hl
      split_ifs with he
      · subst l
        have hg : G i = 1 := by simp only [G, ← sq, hu i hi]
        rw [hg]; linarith
      · rw [add_zero]
        exact mul_le_mul_of_nonpos_left (hv l hl) (hp i hi l hl (Ne.symm he))
    have h4 := sum_le_sum h3
    rw [sum_add_distrib, ← sum_mul, h1, sum_ite_eq', if_pos hi, h2] at h4
    have h5 : b i ≤ a := hv i hi
    nlinarith
  have hs2 : ∑ l ∈ s, b l ^ 2 = 2 * ∑ j, v j ^ 2 := by
    simp only [sq (b _)]
    calc
      _ = ∑ l ∈ s, ∑ j, X l j * b l * v j := by
        refine sum_congr rfl fun l _ => ?_
        simp_rw [mul_right_comm (X l _) (b l), ← sum_mul]
        rfl
      _ = _ := by
        rw [sum_comm]
        simp only [← sum_mul, e]
        simp only [mul_assoc, ← sq, ← mul_sum]
  have B := sum_le_sum h
  rw [hs2, sum_const, hs, nsmul_eq_mul] at B
  norm_num at B
  refine ⟨by linarith, ?_⟩
  intro i hi hv'
  have bi : b i = 1 := by simp only [b, hv', ← sq, hu i hi]
  have sb : ∑ l ∈ s, b l = 0 := by
    unfold b
    rw [sum_comm]
    simp only [← sum_mul, hc, zero_mul, sum_const_zero]
  have sb2 : ∑ l ∈ s, b l^2 = 2 := by rw [hs2, hv',hu i hi,mul_one]
  rw [← sum_erase_add _ _ hi, bi] at sb sb2
  by_contra! hno
  have hn (l) (hl : l ∈ s.erase i) : b l < 0 := by
    obtain ⟨ne,hl'⟩ := mem_erase.mp hl
    unfold b; rw [hv']
    exact hno l hl' (Ne.symm ne)
  have he (l) (hl : l ∈ s.erase i) : -1 ≤ b l := by
    have hh : 0 ≤ ∑ j, (X l j + X i j)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, hu l (mem_erase.mp hl).2, hu i hi] at hh
    unfold b; rw [hv']; linarith
  have ex : ∃ l ∈ s.erase i, -1 < b l := by
    by_contra! hh
    have he' := sum_le_sum hh
    rw [sum_const,card_erase_of_mem hi,hs,nsmul_eq_mul] at he'
    norm_num at he'
    linarith
  have ht : ∑ l ∈ s.erase i, b l ^ 2 < ∑ l ∈ s.erase i, - b l := by
    apply sum_lt_sum
    · exact fun l hl => by nlinarith [he l hl, hn l hl]
    obtain ⟨l,hl,hh⟩ := ex
    exact ⟨l,hl,by nlinarith [hn l hl]⟩
  rw [sum_neg_distrib] at ht
  linarith

lemma proj_bound (a b r t : ℝ) (ha : 663/1000 ≤ a) (hb : 663/1000 ≤ b)
    (hr : 0 < r) (ht : 0 < t) (ea : a^2+r^2 = 1) (eb : b^2+t^2 = 1) :
    1/2 ≤ a*b + 12/100 * (r*t) ∧ (707/1000 ≤ a → 1/2 ≤ a*b + 65/1000 * (r*t)) := by
  have E (x y : ℝ) (h : 663/1000 ≤ x) (h' : 0 < y) (e : x^2+y^2 = 1) :
      0 ≤ 222/100 * (1-x) ∧ 222/100 * (1-x) ≤ y := by
    have hx : x ≤ 1 := by nlinarith
    constructor
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
  have he := mul_le_mul (E a r ha hr ea).2 (E b t hb ht eb).2 (E b t hb ht eb).1 hr.le
  constructor
  · linarith only [he, ha, hb, mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]
  intro hu
  linarith only [he, hu, hb, mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hb)]

set_option maxHeartbeats 1300000 in
theorem eight_of_seven {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (c : ℝ) (hc : 707/1000 ≤ c) (hc' : c^2 = 1/2)
    (H S : Finset (Fin k)) (hH : ∀ i ∈ H, c ≤ z i)
    (hS : ∀ i ∈ S, 663/1000 ≤ z i) (sub : H ⊆ S) (h7 : 7 ≤ H.card) :
    S.card ≤ 8 := by
  classical
  by_contra! h
  obtain ⟨A, hA, ca⟩ := exists_subset_card_eq h7
  obtain ⟨B, ab, sb, cb⟩ := exists_subsuperset_card_eq (hA.trans sub)
    (show A.card ≤ 9 by omega) (by omega)
  let r (i) := Real.sqrt (∑ j, x i j ^ 2)
  have hr (i) : r i ^ 2 = ∑ j, x i j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have e (i) : z i ^ 2 + r i ^ 2 = 1 := by rw [hr, hu]
  have rp (i) (hi : i ∈ B) : 0 < r i := by
    refine Real.sqrt_pos.mpr ?_
    by_contra! hz
    obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne (show 1 < B.card by omega) i
    have iz (p) : x i p = 0 := by
      have ha := single_le_sum (s := univ) (f := fun j => x i j ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ p)
      nlinarith
    have d := hd i l hne.symm
    simp only [iz, zero_mul, sum_const_zero, add_zero] at d
    have ei : 1 ≤ z i := by nlinarith [hu i,hS i (sb hi)]
    nlinarith [hS l (sb hl)]
  let X i j := x i j / r i
  have u (i) (hi : i ∈ B) : ∑ j, X i j ^ 2 = 1 := by
    simp only [X, div_pow, ← sum_div, ← hr i, div_self (pow_ne_zero 2 (rp i hi).ne')]
  let w (i) : ℝ := if i ∈ A then 0 else 7/100
  have p (i) (hi : i ∈ B) (l) (hl : l ∈ B) (hne : i ≠ l) :
      (∑ j, X i j * X l j)^2 + (∑ j, X i j * X l j) ≤ w i + w l := by
    let g := ∑ j, X i j * X l j
    have a : -1 ≤ g := by
      have ha : 0 ≤ ∑ j, (X i j + X l j)^2 := sum_nonneg fun _ _ => sq_nonneg _
      simp only [add_sq, sum_add_distrib, mul_assoc, ← mul_sum, u i hi, u l hl] at ha
      unfold g; linarith
    have b (v : ℝ) (hv : 1/2 ≤ z i * z l + v * (r i * r l)) : g ≤ v := by
      simp only [g, X, div_mul_div_comm, ← sum_div]
      rw [div_le_iff₀ (mul_pos (rp i hi) (rp l hl))]
      linarith [hd i l hne]
    have q := proj_bound _ _ _ _ (hS i (sb hi)) (hS l (sb hl)) (rp i hi) (rp l hl) (e i) (e l)
    change g^2 + g ≤ w i + w l
    unfold w
    split_ifs with ia la la
    · have h1 := hH i (hA ia)
      have h2 := hH l (hA la)
      have hg := b 0 (by nlinarith [mul_le_mul h1 h2 (by linarith) (by linarith)])
      nlinarith
    · nlinarith [b _ (q.2 (hc.trans (hH i (hA ia))))]
    · have q' := proj_bound _ _ _ _ (hS l (sb hl)) (hS i (sb hi)) (rp l hl) (rp i hi) (e l) (e i)
      have hh := q'.2 (hc.trans (hH l (hA la)))
      rw [mul_comm (z l), mul_comm (r l)] at hh
      nlinarith [b _ hh]
    · nlinarith [b _ q.1]
  have hw : ∑ i ∈ B, w i = 14/100 := by
    rw [← sum_sdiff ab]
    have hcard : (B \ A).card = 2 := by rw [card_sdiff_of_subset ab]; omega
    rw [sum_eq_zero (s := A) (f := w) (fun i hi => if_pos hi), add_zero]
    rw [sum_congr rfl (g := fun _ => (7/100:ℝ)) (fun i hi => if_neg (mem_sdiff.mp hi).2)]
    norm_num [hcard]
  have d := (frame X B u w p).1
  rw [cb,hw] at d
  norm_num at d

set_option maxHeartbeats 1300000 in
theorem gap {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (c : ℝ) (hc : 707/1000 ≤ c) (hc' : c^2 = 1/2)
    (H : Finset (Fin k)) (hH : ∀ i ∈ H, c ≤ z i) (h8 : H.card = 8) :
    (∀ i ∈ H, z i = c) ∧ (∀ p : Fin k, z p < c → z p < 22/100) := by
  let B := H
  have cb : B.card = 8 := h8
  have hS (i) (hi : i ∈ B) : 663/1000 ≤ z i := by linarith [hH i hi]
  have sb : B ⊆ B := Subset.rfl
  let r (i) := Real.sqrt (∑ j, x i j ^ 2)
  have hr (i) : r i ^ 2 = ∑ j, x i j ^ 2 := Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have e (i) : z i ^ 2 + r i ^ 2 = 1 := by rw [hr, hu]
  have rp (i) (hi : i ∈ B) : 0 < r i := by
    refine Real.sqrt_pos.mpr ?_
    by_contra! hz
    obtain ⟨l, hl, hne⟩ := Finset.exists_mem_ne (show 1 < B.card by omega) i
    have iz (p) : x i p = 0 := by
      have ha := single_le_sum (s := univ) (f := fun j => x i j ^ 2)
        (fun j _ => sq_nonneg _) (mem_univ p)
      nlinarith
    have d := hd i l hne.symm
    simp only [iz, zero_mul, sum_const_zero, add_zero] at d
    have ei : 1 ≤ z i := by nlinarith [hu i,hS i (sb hi)]
    nlinarith [hS l (sb hl)]
  let X i j := x i j / r i
  have u (i) (hi : i ∈ B) : ∑ j, X i j ^ 2 = 1 := by
    simp only [X, div_pow, ← sum_div, ← hr i, div_self (pow_ne_zero 2 (rp i hi).ne')]

  have d (i) (hi : i ∈ H) (l) (hl : l ∈ H) (ne : i ≠ l) :
      ∑ j, X i j * X l j ≤ 0 := by
    simp only [X, div_mul_div_comm, ← sum_div]
    rw [div_le_iff₀ (mul_pos (rp i hi) (rp l hl)), zero_mul]
    nlinarith [hd i l ne, mul_le_mul (hH i hi) (hH l hl) (by linarith) (by linarith [hH i hi])]
  have exactZ (i) (hi : i ∈ H) : z i = c ∧ r i = c := by
    have hh (l) (hl : l ∈ H) : ∑ j, X l j * X i j ≤ 1 := by
      by_cases he : l = i
      · subst l; simp only [← sq, u i hi, le_refl]
      · linarith [d l hl i hi he]
    obtain ⟨l,hl,hne,hg⟩ := (covering X H u d h8 (X i) 1 hh).2 i hi rfl
    simp only [X, div_mul_div_comm, ← sum_div] at hg
    rw [le_div_iff₀ (mul_pos (rp l hl) (rp i hi)), zero_mul] at hg
    have hz : z i = c := by
      nlinarith [hd l i hne.symm, hH i hi, mul_le_mul_of_nonneg_right (hH l hl)
        (show 0 ≤ z i by linarith [hH i hi])]
    exact ⟨hz, by nlinarith [e i,rp i hi]⟩
  refine ⟨fun i hi => (exactZ i hi).1, ?_⟩
  intro p hp
  have hv (i) (hi : i ∈ H) : ∑ j, X i j * x p j ≤ c - z p := by
    have ne : i ≠ p := by rintro rfl; linarith [hH i hi]
    have h := hd i p ne
    rw [(exactZ i hi).1] at h
    simp only [X, (exactZ i hi).2, div_mul_eq_mul_div, ← sum_div]
    rw [div_le_iff₀ (show 0 < c by linarith)]
    nlinarith
  have ha := (covering X H u d h8 (x p) (c-z p) hv).1
  by_contra! h
  nlinarith [hu p, mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr h), mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr hp.le)]
private lemma height (x : Fin 4 → ℝ) (z : ℝ)
    (hu : z^2 + ∑ j, x j ^ 2 = 1) (hs : ∑ j, |x j| ≤ 1) (p : Fin 4) :
    0 ≤ 1 - |x p| ∧ 1 - |x p|^2 - (1-|x p|)^2 ≤ z^2 := by
  let t := univ.erase p
  have ht : ∑ j ∈ t, |x j| ≤ 1 - |x p| := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ p)]
    exact hs
  have hn : 0 ≤ ∑ j ∈ t, |x j| := sum_nonneg fun _ _ => abs_nonneg _
  have hx := sum_sq_le_sq_sum_of_nonneg (s := t) (f := fun j => |x j|)
    (fun _ _ => abs_nonneg _)
  simp only [sq_abs] at hx
  have hq : ∑ j ∈ t, x j ^ 2 ≤ (1 - |x p|)^2 := hx.trans (by gcongr)
  have he : ∑ j ∈ t, x j ^ 2 + x p ^ 2 = ∑ j, x j ^ 2 :=
    sum_erase_add _ _ (mem_univ p)
  exact ⟨hn.trans ht, by nlinarith [sq_abs (x p)]⟩

set_option maxHeartbeats 1300000 in
private lemma same_axis (x y : Fin 4 → ℝ) (z w : ℝ)
    (ux : z^2 + ∑ j, x j ^ 2 = 1) (uy : w^2 + ∑ j, y j ^ 2 = 1)
    (sx : ∑ j, |x j| ≤ 1) (sy : ∑ j, |y j| ≤ 1)
    (hp : 0 ≤ z*w ∨ (-663/1000 < z ∧ z < 22/100 ∧ -663/1000 < w ∧ w < 22/100)) (p : Fin 4) (hx : 1/2 < |x p|) (hy : 1/2 < |y p|)
    (he : x p * y p = |x p| * |y p|) :
    1/2 < z*w + ∑ j, x j * y j := by
  let t := univ.erase p
  obtain ⟨ax, bx⟩ := height x z ux sx p
  obtain ⟨ay, by'⟩ := height y w uy sy p
  have h : 1/2 < |x p| * |y p| - (1-|x p|)*(1-|y p|) + z*w := by
    by_cases hz : 0 ≤ z*w
    · have h1 : 2*(1-|x p|)^2 ≤ z^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hx.le) ax]
      have h2 : 2*(1-|y p|)^2 ≤ w^2 := by
        nlinarith [mul_nonneg (sub_nonneg.mpr hy.le) ay]
      have ht : (2*(1-|x p|)*(1-|y p|))^2 ≤ (z*w)^2 := by
        rw [mul_pow z w]
        apply le_trans _ (mul_le_mul h1 h2 (by positivity) (sq_nonneg _))
        exact le_of_eq (by ring)
      have hr : 2*(1-|x p|)*(1-|y p|) ≤ z*w := by nlinarith
      nlinarith [mul_pos (sub_pos.mpr hx) (sub_pos.mpr hy)]
    · obtain ⟨zl,zu,wl,wu⟩ := hp.resolve_left hz
      have bound (a b u v : ℝ) (ha : 1/2 < a) (hb : 1/2 < b)
          (ba : 1-a^2-(1-a)^2 ≤ u^2) (bb : 1-b^2-(1-b)^2 ≤ v^2)
          (lu : 0 ≤ u) (uu : u < 22/100) (lv : -663/1000 < v) (uv : v < 22/100) :
          1/2 < a*b - (1-a)*(1-b) + u*v := by
        have h1 : 975/1000 ≤ a := by nlinarith
        have h2 : 673/1000 ≤ b := by nlinarith
        nlinarith
      by_cases hn : 0 ≤ z
      · exact bound _ _ _ _ hx hy bx by' hn zu wl wu
      by_cases hw : 0 ≤ w
      · rw [mul_comm |x p|,mul_comm (1-|x p|),mul_comm z]
        exact bound _ _ _ _ hy hx by' bx hw wu zl zu
      exact (hz (mul_nonneg_of_nonpos_of_nonpos (not_le.mp hn).le (not_le.mp hw).le)).elim
  have ht : ∑ j ∈ t, |y j| ≤ 1 - |y p| := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ p)]
    exact sy
  have hs : ∑ j ∈ t, |x j| ≤ 1 - |x p| := by
    rw [le_sub_iff_add_le, sum_erase_add _ _ (mem_univ p)]
    exact sx
  have hl : ∑ j ∈ t, -(x j * y j) ≤ (1-|x p|)*(1-|y p|) := by
    calc
      _ ≤ ∑ j ∈ t, |x j| * (1-|y p|) := by
        apply sum_le_sum
        intro j hj
        have hj' : |y j| ≤ 1-|y p| :=
          (single_le_sum (f := fun l => |y l|) (fun _ _ => abs_nonneg _) hj).trans ht
        exact (neg_le_abs _).trans (by rw [abs_mul]; gcongr)
      _ ≤ _ := by rw [← sum_mul]; exact mul_le_mul_of_nonneg_right hs ay
  rw [sum_neg_distrib] at hl
  have hd : ∑ j ∈ t, x j * y j + x p * y p = ∑ j, x j * y j :=
    sum_erase_add _ _ (mem_univ p)
  nlinarith

theorem low {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (t : Finset (Fin k)) (A : Finset (Fin 4 × Bool))
    (hs : ∀ i ∈ t, ∑ j, |x i j| ≤ 1)
    (ha : ∀ i ∈ t, ∃ p, 1/2 < |x i p| ∧ (p, decide (0 ≤ x i p)) ∈ A)
    (hp : ∀ i ∈ t, ∀ l ∈ t, 0 ≤ z i*z l ∨
      (-663/1000 < z i ∧ z i < 22/100 ∧ -663/1000 < z l ∧ z l < 22/100)) :
    t.card ≤ A.card := by
  classical
  choose p h using fun i : t => ha i i.property
  have hh (i : t) := (h i).1
  let f (i : t) : A := ⟨(p i, decide (0 ≤ x i (p i))), (h i).2⟩
  have inj : Function.Injective f := by
    intro i l e
    have ep : p i = p l := congrArg (fun a : A => a.val.1) e
    have eq : decide (0 ≤ x i (p i)) = decide (0 ≤ x l (p l)) :=
      congrArg (fun a : A => a.val.2) e
    rw [← ep] at eq
    have same : x i (p i) * x l (p i) = |x i (p i)| * |x l (p i)| := by
      rw [← abs_mul, abs_of_nonneg]
      by_cases hi : 0 ≤ x i (p i)
      · exact mul_nonneg hi (by simpa [hi] using eq)
      · have hl : ¬ 0 ≤ x l (p i) := by simpa [hi] using eq
        exact mul_nonneg_of_nonpos_of_nonpos (not_le.mp hi).le (not_le.mp hl).le
    apply Subtype.ext
    by_contra hn
    exact (hd i l hn).not_gt (same_axis _ _ _ _ (hu i) (hu l)
      (hs i i.property) (hs l l.property) (hp i i.property l l.property)
      (p i) (hh i) (ep.symm ▸ hh l) same)
  simpa using Fintype.card_le_of_injective f inj

set_option maxHeartbeats 1300000 in
theorem side {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (c : ℝ) (hc : 707/1000 ≤ c) (hc' : c^2 = 1/2)
    (t : Finset (Fin k)) (A : Finset (Fin 4 × Bool)) (ca : A.card ≤ 2)
    (hs : ∀ i ∈ t, z i ^ 2 < 1/2 → (∑ j, |x i j| ≤ 1) ∧
      ∃ p, 1/2 < |x i p| ∧ (p, decide (0 ≤ x i p)) ∈ A)
    (h9 : 9 ≤ (t.filter (fun i => 0 ≤ z i)).card) :
    (t.filter (fun i => 0 ≤ z i)).card ≤ 10 ∧
    (t.filter (fun i => 663/1000 ≤ z i)).card ≤ 8 ∧
    (10 ≤ (t.filter (fun i => 0 ≤ z i)).card →
      ∀ p, z p < c → z p < 22/100) ∧
    (t.filter (fun i => c ≤ z i)).card ≤ 8 := by
  let P := t.filter (fun i => 0 ≤ z i)
  let H := t.filter (fun i => c ≤ z i)
  let S := t.filter (fun i => 663/1000 ≤ z i)
  have hp : H ⊆ P := monotone_filter_right t (fun i _ hi => by linarith)
  have sub : H ⊆ S := monotone_filter_right t (fun i _ hi => by linarith)
  have l (i) (hi : i ∈ P \ H) : 0 ≤ z i ∧ z i ^ 2 < 1/2 := by
    obtain ⟨hm,hn⟩ := mem_sdiff.mp hi
    obtain ⟨ht,hz⟩ := mem_filter.mp hm
    have hu' : z i < c := lt_of_not_ge (fun e => hn (mem_filter.mpr ⟨ht,e⟩))
    exact ⟨hz, by nlinarith⟩
  have hh (i) (hi : i ∈ P \ H) := hs i (mem_filter.mp (mem_sdiff.mp hi).1).1 (l i hi).2
  have hl := low x z hu hd (P \ H) A (fun i hi => (hh i hi).1) (fun i hi => (hh i hi).2)
    (fun i hi j hj => Or.inl (mul_nonneg (l i hi).1 (l j hj).1))
  rw [card_sdiff_of_subset hp] at hl
  change 9 ≤ P.card at h9
  have hH (i) (hi : i ∈ H) : c ≤ z i := (mem_filter.mp hi).2
  have hS (i) (hi : i ∈ S) : 663/1000 ≤ z i := (mem_filter.mp hi).2
  have e := eight_of_seven x z hu hd c hc hc' H S hH hS sub (by omega)
  have o := (card_le_card sub).trans e
  exact ⟨show P.card ≤ 10 by omega,e,
    fun h => (gap x z hu hd c hc hc' H hH (by change 10 ≤ P.card at h; omega)).2,o⟩

set_option maxHeartbeats 1300000 in
theorem eighteen {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (t : Finset (Fin k)) (A : Finset (Fin 4 × Bool)) (ca : A.card ≤ 2)
    (hs : ∀ i ∈ t, z i ^ 2 < 1/2 → (∑ j, |x i j| ≤ 1) ∧
      ∃ p, 1/2 < |x i p| ∧ (p, decide (0 ≤ x i p)) ∈ A) :
    t.card ≤ 18 := by
  by_contra! h
  let c := Real.sqrt (1/2)
  have hc' : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hc : 707/1000 ≤ c := by nlinarith [show 0 ≤ c from Real.sqrt_nonneg _]
  have both (w : Fin k → ℝ) : t.card ≤ (t.filter (fun i => 0 ≤ w i)).card +
      (t.filter (fun i => 0 ≤ -w i)).card := by
    have le : t.filter (fun i => ¬0 ≤ w i) ⊆ t.filter (fun i => 0 ≤ -w i) :=
      monotone_filter_right t (fun i _ hi => by linarith)
    have e : (t.filter (fun i => 0 ≤ w i)).card + (t.filter (fun i => ¬0 ≤ w i)).card =
        t.card := card_filter_add_card_filter_not _
    have := card_le_card le
    omega
  have dir (w : Fin k → ℝ) (hw : w = z ∨ w = fun i => -z i)
      (hp : 10 ≤ (t.filter (fun i => 0 ≤ w i)).card) : False := by
    have uw (i) : w i ^ 2 = z i ^ 2 := by rcases hw with e|e <;> simp [e]
    have dw (i j) : w i * w j = z i * z j := by rcases hw with e|e <;> simp [e]
    have u (i) : w i ^ 2 + ∑ j, x i j ^ 2 = 1 := by rw [uw,hu]
    have d (i j) (ne : i ≠ j) : w i*w j + ∑ p, x i p * x j p ≤ 1/2 := by
      rw [dw]; exact hd i j ne
    obtain ⟨e,_,g,h8⟩ := side x w u d c hc hc' t A ca
      (fun i hi h' => hs i hi (by rwa [← uw])) (by omega)
    have h9 : 9 ≤ (t.filter (fun i => 0 ≤ -w i)).card := by have := both w; omega
    have h8' := (side x (fun i => -w i) (by intro i; simpa using u i)
      (by intro i j ne; simpa using d i j ne) c hc hc' t A ca
      (fun i hi h' => hs i hi (by simpa only [neg_sq, uw] using h')) h9).2.1
    let P := t.filter (fun i => c ≤ w i)
    let N := t.filter (fun i => 663/1000 ≤ -w i)
    let R := t \ (P ∪ N)
    have b (i) (hi : i ∈ R) : -663/1000 < w i ∧ w i < 22/100 ∧ w i ^ 2 < 1/2 := by
      obtain ⟨ht,hn⟩ := mem_sdiff.mp hi
      have l : -w i < 663/1000 := lt_of_not_ge
        (fun e => hn (mem_union_right P (mem_filter.mpr ⟨ht,e⟩)))
      have m : w i < c := lt_of_not_ge
        (fun e => hn (mem_union_left N (mem_filter.mpr ⟨ht,e⟩)))
      have a := g hp i m
      exact ⟨by linarith, a, by nlinarith⟩
    have f (i) (hi : i ∈ R) := hs i (mem_sdiff.mp hi).1 (by rw [← uw]; exact (b i hi).2.2)
    have r := low x w u d R A (fun i hi => (f i hi).1) (fun i hi => (f i hi).2)
      (fun i hi j hj => Or.inr ⟨(b i hi).1,(b i hi).2.1,(b j hj).1,(b j hj).2.1⟩)
    have b1 := card_union_le P N
    have b2 : t.card ≤ R.card + (P ∪ N).card := by
      have sub : t ⊆ R ∪ (P ∪ N) := fun i hi => by
        by_cases e : i ∈ P ∪ N
        · exact mem_union_right _ e
        · exact mem_union_left _ (mem_sdiff.mpr ⟨hi,e⟩)
      exact (card_le_card sub).trans (card_union_le _ _)
    change P.card ≤ 8 at h8
    change N.card ≤ 8 at h8'
    omega
  have := both z
  by_cases e : 10 ≤ (t.filter (fun i => 0 ≤ z i)).card
  · exact dir z (Or.inl rfl) e
  exact dir (fun i => -z i) (Or.inr rfl) (by omega)

/-- The equatorial 4-cube with any six of its eight signed coordinate axes.
The witnesses can lie in any exceptional set of size at most 22. -/
theorem cube_six {k : ℕ} (x : Fin k → Fin 4 → ℝ) (z : Fin k → ℝ)
    (hu : ∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1)
    (hd : ∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2)
    (B : Finset (Fin k)) (A : Finset (Fin 4 × Bool)) (cb : B.card ≤ 22) (ca : A.card ≤ 2)
    (hc : ∀ b : Fin 4 → Bool, ∃ l ∈ B, z l = 0 ∧
      ∀ j, x l j = if b j then 1/2 else -1/2)
    (ha : ∀ p : Fin 4, ∀ b : Bool, (p,b) ∉ A → ∃ l ∈ B, z l = 0 ∧
      ∀ j, x l j = if p = j then (if b then 1 else -1) else 0) : k ≤ 40 := by
  classical
  have sm : Bᶜ.card ≤ 18 := by
    apply eighteen x z hu hd Bᶜ A ca
    intro i hi hz
    let b (j) := decide (0 ≤ x i j)
    have hs : ∑ j, |x i j| ≤ 1 := by
      obtain ⟨l,hl,e,f⟩ := hc b
      have ne : i ≠ l := fun he => mem_compl.mp hi (he.symm ▸ hl)
      have hd' := hd i l ne
      have h (j) : x i j * x l j = (1/2) * |x i j| := by
        rw [f]
        by_cases hj : 0 ≤ x i j
        · rw [if_pos (show b j = true from decide_eq_true hj),abs_of_nonneg hj]; ring
        · rw [if_neg (show ¬ b j = true from fun h => hj (of_decide_eq_true h)),
            abs_of_neg (not_le.mp hj)]; ring
      simp only [e,h,← mul_sum,mul_zero] at hd'
      linarith
    have ex : ∃ p, 1/2 < |x i p| := by
      by_contra! h
      have e : ∑ j, x i j ^ 2 ≤ ∑ j, (1/2) * |x i j| := by
        apply sum_le_sum
        intro j _
        nlinarith [mul_le_mul_of_nonneg_right (h j) (abs_nonneg (x i j)), sq_abs (x i j)]
      rw [← mul_sum] at e
      linarith [hu i]
    obtain ⟨p,hp⟩ := ex
    refine ⟨hs,p,hp,?_⟩
    by_contra hn
    obtain ⟨l,hl,e,f⟩ := ha p (b p) hn
    have d := hd i l (fun he => mem_compl.mp hi (he.symm ▸ hl))
    simp only [e,mul_zero,zero_add,f,mul_ite,sum_ite_eq,mem_univ,if_true,mul_one,mul_neg] at d
    by_cases hj : 0 ≤ x i p
    · simp [b,hj] at d
      linarith [abs_of_nonneg hj]
    · simp [b,hj] at d
      linarith [abs_of_neg (not_le.mp hj)]
  have he := card_add_card_compl B
  rw [Fintype.card_fin] at he
  omega

/-- The saturated case. Thirty-three points must fit strictly below height .22.
Even counting the eight fixed cap points, at most eighteen fit in the
indicated union of the two caps and two regions near signed axes. -/
def H1 : Prop :=
  ¬ ∃ (x : Fin 41 → Fin 4 → ℝ) (z : Fin 41 → ℝ) (H : Finset (Fin 41)),
    (∀ i, z i ^ 2 + ∑ j, x i j ^ 2 = 1) ∧
    (∀ i l, i ≠ l → z i * z l + ∑ j, x i j * x l j ≤ 1/2) ∧
    H.card = 8 ∧ (∀ i ∈ H, z i = Real.sqrt (1/2)) ∧ (∀ i ∉ H, z i < 22/100) ∧
    ∀ (t : Finset (Fin 41)) (A : Finset (Fin 4 × Bool)), A.card ≤ 2 →
      (∀ i ∈ t, z i ^ 2 < 1/2 → (∑ j, |x i j| ≤ 1) ∧
        ∃ p, 1/2 < |x i p| ∧ (p, decide (0 ≤ x i p)) ∈ A) → t.card ≤ 18

open scoped InnerProductSpace

/-- The unsaturated case. In every realization of the same normalized Gram matrix
there are at most seven high points. If seven are present then at most one
additional point has height at least .663. Keep the equilibrium constraints. -/
def H2 : Prop :=
  ¬ ∃ (r : ℝ) (y : Fin 41 → EuclideanSpace ℝ (Fin 5)),
    2 ≤ r ∧ r^2 < 107/25 ∧
    (∀ i, ‖y i‖ = 2) ∧ (∀ i j, i ≠ j → r ≤ dist (y i) (y j)) ∧
    (∀ u : EuclideanSpace ℝ (Fin 5), ‖u‖ = 1 → ∃ i, ⟪y i,u⟫_ℝ < -2/9) ∧
    (∀ i, ∀ S : Finset (Fin 41), (∀ j ∈ S, dist (y i) (y j) = r) → S.card ≤ 15) ∧
    (∀ x : Fin 41 → Fin 4 → ℝ, ∀ z : Fin 41 → ℝ,
      (∀ i l, z i * z l + ∑ j, x i j * x l j = 1 - dist (y i) (y l)^2/8) →
      let H := univ.filter (fun i => Real.sqrt (1/2) ≤ z i)
      H.card ≤ 7 ∧ (H.card = 7 → (univ.filter (fun i => 663/1000 ≤ z i)).card ≤ 8)) ∧
    ∃ S : Finset (Fin 41), 9 ≤ S.card ∧
      (∀ i ∈ S, ∀ v : EuclideanSpace ℝ (Fin 5), v ≠ 0 → 0 ≤ ⟪v,y i⟫_ℝ →
        ∃ j ∈ S, dist (y i) (y j) = r ∧ 0 < ⟪v,y j⟫_ℝ) ∧
      ∃ w : Fin 41 → Fin 41 → ℝ,
        (∀ i j, 0 ≤ w i j) ∧ (∀ i j, w i j = w j i) ∧
        (∀ i j, i ∉ S → w i j = 0) ∧ (∀ i j, dist (y i) (y j) ≠ r → w i j = 0) ∧
        (∑ i, ∑ j, w i j) = 2 ∧
        ∀ i, (∑ j, w i j • (y j - (1-r^2/8) • y i)) = 0

theorem main : H1 → H2 → OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3.H1 := by
  rintro h1 h2 ⟨r,y,hr,hr',hdirection,hdegree,_,hy,hdist,_,_,S,_,hs,hv,_,_,_,hw⟩
  apply h2
  refine ⟨r,y,hr,hr',hy,hdist,hdirection,hdegree,?_,S,hs,hv,hw⟩
  intro x z eq
  let c := Real.sqrt (1/2)
  have hc' : c^2 = 1/2 := Real.sq_sqrt (by norm_num)
  have hc : 707/1000 ≤ c := by nlinarith [show 0 ≤ c from Real.sqrt_nonneg _]
  have hu (i) : z i ^ 2 + ∑ j, x i j ^ 2 = 1 := by
    simpa [← sq] using eq i i
  have hd (i l) (ne : i ≠ l) : z i * z l + ∑ j, x i j * x l j ≤ 1/2 := by
    rw [eq]
    nlinarith [hdist i l ne]
  let H := univ.filter (fun i => c ≤ z i)
  let N := univ.filter (fun i => 663/1000 ≤ z i)
  have hH (i) (hi : i ∈ H) : c ≤ z i := (mem_filter.mp hi).2
  have sub : H ⊆ N := monotone_filter_right univ (fun _ _ h => by linarith)
  have step := eight_of_seven x z hu hd c hc hc' H N hH (fun _ hi => (mem_filter.mp hi).2) sub
  change H.card ≤ 7 ∧ (H.card = 7 → N.card ≤ 8)
  refine ⟨?_,fun e => step e.ge⟩
  by_contra! h
  have hh : H.card = 8 := by have := (card_le_card sub).trans (step (by omega)); omega
  obtain ⟨eh,g⟩ := gap x z hu hd c hc hc' H hH hh
  exact h1 ⟨x,z,H,hu,hd,hh,eh,
    fun i hi => g i (lt_of_not_ge (fun e => hi (mem_filter.mpr ⟨mem_univ _,e⟩))),
    eighteen x z hu hd⟩

end OMA.R_wp_kissing_number_problem_for_dimensions_other_than_1_2_3_4_8_and_24_R3_H1_R1
