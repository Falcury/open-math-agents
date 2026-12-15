import OMAReductions.R_mo_181515_R1

-- Reduction mo-181515.R1.H1.R1 of step mo-181515.R1.H1
-- Credit: @Falcury

namespace OMA.R_mo_181515_R1_H1_R1

open OMA.S_mo_181515 Filter Finset
open scoped Topology Classical

/-- A popular gap can be normalized to one. All three differences are
squares because the two translates lie in the same clique. -/
theorem normalize {K : Type} [Field K] (C : Finset K)
    (hc : ∀ x ∈ C, ∀ y ∈ C, IsSquare (x-y))
    {a b : K} (ha : a ∈ C) (hb : b ∈ C) (hne : a ≠ b)
    (U : Finset K) (hu : ∀ x ∈ U, x+a ∈ C ∧ x+b ∈ C) :
    ∃ T : Finset K, T.card = U.card ∧
      ∀ x ∈ T, ∀ y ∈ T, IsSquare (x-y) ∧ IsSquare (x-y+1) ∧ IsSquare (x-y-1) := by
  have hn := sub_ne_zero.mpr hne
  have hd := hc a ha b hb
  refine ⟨U.image (fun x => x / (a-b)), card_image_of_injective _
    (fun _ _ h => (div_left_inj' hn).mp h), ?_⟩
  intro u hu' v hv'
  obtain ⟨x, hx, rfl⟩ := mem_image.mp hu'
  obtain ⟨y, hy, rfl⟩ := mem_image.mp hv'
  obtain ⟨hxa, hxb⟩ := hu x hx
  obtain ⟨hya, hyb⟩ := hu y hy
  rw [← sub_div]
  refine ⟨?_, ?_, ?_⟩
  · have h := hc _ hxa _ hya
    rw [add_sub_add_right_eq_sub] at h
    exact h.div hd
  · rw [show (x-y)/(a-b)+1 = ((x+a)-(y+b))/(a-b) by
      field_simp; ring]
    exact (hc _ hxa _ hyb).div hd
  · rw [show (x-y)/(a-b)-1 = ((x+b)-(y+a))/(a-b) by
      field_simp; ring]
    exact (hc _ hxb _ hya).div hd

/-- Every clique gives a shifted pattern or a separated family in the
neighbourhood of zero (including zero). -/
theorem packing_or_shift {K : Type} [Field K] [DecidableEq K] (C : Finset K)
    (hc : ∀ x ∈ C, ∀ y ∈ C, IsSquare (x-y)) :
    (∃ T : Finset K, C.card ≤ 2*T.card ∧
      ∀ x ∈ T, ∀ y ∈ T, IsSquare (x-y) ∧ IsSquare (x-y+1) ∧ IsSquare (x-y-1)) ∨
    (∃ F : Finset (Finset K), C.card = F.card ∧
      (∀ X ∈ F, 0 ∈ X ∧ X.card = F.card ∧ ∀ x ∈ X, ∀ y ∈ X, IsSquare (x-y)) ∧
      ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → 2 * (X ∩ Y).card < F.card) := by
  let f (a : K) := C.image (fun x => x - a)
  have size (a : K) : (f a).card = C.card :=
    card_image_of_injective _ (fun _ _ h => sub_left_inj.mp h)
  have back (a x : K) (h : x ∈ f a) : x+a ∈ C := by
    obtain ⟨y, hy, rfl⟩ := mem_image.mp h
    simpa using hy
  by_cases close : ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ C.card ≤ 2 * (f a ∩ f b).card
  · obtain ⟨a, ha, b, hb, ne, large⟩ := close
    obtain ⟨T, eq, ht⟩ := normalize C hc ha hb ne (f a ∩ f b)
      (fun x hx => ⟨back a x (mem_inter.mp hx).1, back b x (mem_inter.mp hx).2⟩)
    exact Or.inl ⟨T, by rw [eq]; exact large, ht⟩
  push Not at close
  have inj : Set.InjOn f (C : Set K) := by
    intro a ha b hb eq
    by_contra ne
    have h := close a ha b hb ne
    rw [eq, inter_self, size] at h
    omega
  have count := card_image_iff.mpr inj
  refine Or.inr ⟨C.image f, count.symm, ?_, ?_⟩
  · intro X hX
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    refine ⟨mem_image.mpr ⟨a, ha, sub_self _⟩, (size a).trans count.symm, ?_⟩
    intro x hx y hy
    simpa using hc _ (back a x hx) _ (back a y hy)
  · intro X hX Y hY ne
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hX
    obtain ⟨b, hb, rfl⟩ := mem_image.mp hY
    rw [count]
    exact close a ha b hb (fun e => ne (congrArg f e))

theorem witness (p : ℕ) (hp : 0 < p) :
    ∃ C : Finset (ZMod p), cliqueNumber p hp = C.card ∧
      ∀ x ∈ C, ∀ y ∈ C, IsSquare (x-y) := by
  let : NeZero p := ⟨hp.ne'⟩
  let A := (univ : Finset (ZMod p)).powerset.filter fun S : Finset (ZMod p) =>
    (S : Set (ZMod p)).Pairwise fun x y => IsSquare (x-y)
  have h : A.Nonempty := ⟨∅, by simp [A]⟩
  obtain ⟨C, hc, eq⟩ := exists_mem_eq_sup A h Finset.card
  refine ⟨C, eq, ?_⟩
  intro x hx y hy
  by_cases e : x = y
  · simp [e]
  exact (mem_filter.mp hc).2 hx hy e

/-- The density of large sets with all three square constraints. -/
def H1 : Prop :=
  ∃ B : ℝ, 0 < B ∧ Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, let p := paleyPrime i
      if ∃ T : Finset (ZMod p), B * Real.log p < (T.card : ℝ) ∧
        ∀ x ∈ T, ∀ y ∈ T, IsSquare (x-y) ∧ IsSquare (x-y+1) ∧ IsSquare (x-y-1)
      then (1:ℝ) else 0) / n) atTop (𝓝 0)

/-- The density of large packings of cliques through zero. -/
def H2 : Prop :=
  ∃ B : ℝ, 0 < B ∧ Tendsto (fun n : ℕ =>
    (∑ i ∈ range n, let p := paleyPrime i
      if ∃ F : Finset (Finset (ZMod p)), B * Real.log p < (F.card : ℝ) ∧
        (∀ X ∈ F, 0 ∈ X ∧ X.card = F.card ∧ ∀ x ∈ X, ∀ y ∈ X, IsSquare (x-y)) ∧
        ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → 2 * (X ∩ Y).card < F.card
      then (1:ℝ) else 0) / n) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_mo_181515_R1.H1 := by
  rintro ⟨A, ha, hA⟩ ⟨B, hb, hB⟩
  refine ⟨2*A+B, by positivity, ?_⟩
  have ht := hA.add hB
  simp only [zero_add, ← add_div, ← sum_add_distrib] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
  · intro n
    apply div_nonneg _ (by positivity)
    apply sum_nonneg
    intro i _
    split_ifs <;> norm_num
  intro n
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply sum_le_sum
  intro i _
  by_cases hp : 0 < paleyPrime i
  · rw [dif_pos hp]
    by_cases large : (2*A+B)*Real.log (paleyPrime i) < (cliqueNumber (paleyPrime i) hp : ℝ)
    · rw [if_pos large]
      have hprime : (paleyPrime i).Prime :=
        (Nat.nth_mem_of_ne_zero (p := fun p => p.Prime ∧ p % 4 = 1) (n := i) hp.ne').1
      let : Fact (paleyPrime i).Prime := ⟨hprime⟩
      have hl := Real.log_nonneg (show (1:ℝ) ≤ paleyPrime i by exact_mod_cast hp)
      obtain ⟨C, eq, hc⟩ := witness (paleyPrime i) hp
      rw [eq] at large
      rcases packing_or_shift C hc with ⟨T, size, good⟩ | ⟨F, size, good, sep⟩
      · have small : A * Real.log (paleyPrime i) < (T.card : ℝ) := by
          have le : (C.card : ℝ) ≤ 2 * T.card := by exact_mod_cast size
          linarith [mul_nonneg hb.le hl]
        split
        · split <;> norm_num
        · rename_i h
          exact (h ⟨T, small, good⟩).elim
      · have small : B * Real.log (paleyPrime i) < (F.card : ℝ) := by
          rw [size] at large
          linarith [mul_nonneg ha.le hl]
        by_cases h : ∃ F : Finset (Finset (ZMod (paleyPrime i))), B * Real.log (paleyPrime i) < (F.card : ℝ) ∧
        (∀ X ∈ F, 0 ∈ X ∧ X.card = F.card ∧ ∀ x ∈ X, ∀ y ∈ X, IsSquare (x-y)) ∧
        ∀ X ∈ F, ∀ Y ∈ F, X ≠ Y → 2 * (X ∩ Y).card < F.card
        · rw [if_pos h]
          split <;> norm_num
        · exact (h ⟨F, small, good, sep⟩).elim
    · rw [if_neg large]
      split_ifs <;> norm_num
  · rw [dif_neg hp]
    split_ifs <;> norm_num

end OMA.R_mo_181515_R1_H1_R1
