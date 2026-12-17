import OMAReductions.R_VizingConjecture_vizing_conjecture_R1_H2_R2

-- Reduction VizingConjecture.vizing_conjecture.R1.H2.R2.H2.R1 of step VizingConjecture.vizing_conjecture.R1.H2.R2.H2
-- Credit: @Falcury

/-!
# A finite test for each pair of domination numbers

Fix positive k,l and a budget d. If any product of factors with domination
numbers k,l can be dominated by d vertices, there is one with a factor of
order at most d, the other of order at most d + choose(r + d/2, r-1) where
r is its domination number. Both graphs may be assumed edge-maximal.
See bounded_iff. In particular four_by_four reduces the first open diagonal
case to orders at most 15 and 180.

Keep the rows used by the product dominating set. On an unused row each
column must supply a vertical witness. Keep one such neighbor per column,
and then a minimal family of unused rows enforcing the domination threshold.
Deleting one demand gives a small set hitting all the others. These sets
and the demands form Bollobás pairs after removing all common representatives.
Restore the exact domination numbers one edge at a time.
-/

namespace OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R2_H2_R1

open Finset SimpleGraph

-- Bollobás's two families inequality, via deletion as in
-- S. Schlesinger, CslibFrontier.Foundations.Combinatorics.SetFamily.Bollobas.
-- We sum the signed change from each deletion over a fixed ground set.
lemma balance (a b : ℕ) (hb : 0 < b) :
    (b : ℚ) * (((a+b-1).choose a : ℚ)⁻¹ - ((a+b).choose a : ℚ)⁻¹) =
      (a : ℚ) * ((a+b).choose a : ℚ)⁻¹ := by
  have hp := Nat.choose_pos (show a ≤ a+b-1 by omega)
  have hq := Nat.choose_pos (show a ≤ a+b by omega)
  have he := Nat.choose_mul_succ_eq (a+b-1) a
  rw [Nat.sub_add_cancel (by omega : 1 ≤ a+b), Nat.add_sub_cancel_left] at he
  have ht : ((a+b-1).choose a : ℚ) * ((a:ℚ)+b) = ((a+b).choose a : ℚ) * b := by
    exact_mod_cast he
  field_simp
  linear_combination -ht

lemma delete_weight {α : Type} [DecidableEq α] (U A B : Finset α)
    (ha : A ⊆ U) (hb : B ⊆ U) (hd : Disjoint A B) (hp : 0 < #B) :
    (∑ x ∈ U, if x ∈ A then (0 : ℚ) else ((#A + #(B.erase x)).choose #A : ℚ)⁻¹) =
      (#U:ℚ)*((#A + #B).choose #A : ℚ)⁻¹ := by
  let w : ℚ := ((#A + #B).choose #A : ℚ)⁻¹
  let v : ℚ := ((#A + #B-1).choose #A : ℚ)⁻¹
  have ht (x : α) : (if x ∈ A then (0 : ℚ) else ((#A + #(B.erase x)).choose #A : ℚ)⁻¹) =
      w + (if x ∈ B then v-w else 0) - (if x ∈ A then w else 0) := by
    by_cases h : x ∈ B
    · simp [h,disjoint_right.mp hd h,card_erase_of_mem h,v,
        show #A+(#B-1)=#A+#B-1 by omega]
    · simp [h,w]; split <;> simp
  simp_rw [ht]
  rw [sum_sub_distrib,sum_add_distrib,← sum_filter,← sum_filter,
    filter_mem_eq_inter,filter_mem_eq_inter,inter_eq_right.mpr hb,inter_eq_right.mpr ha]
  simp only [sum_const,nsmul_eq_mul]
  change (#U:ℚ)*w + (#B:ℚ)*(v-w) - (#A:ℚ)*w = (#U:ℚ)*w
  rw [show (#B:ℚ)*(v-w) = (#A:ℚ)*w from balance #A #B hp,add_sub_cancel_right]

lemma bollobas_sum {α ι : Type} [DecidableEq α] (U : Finset α)
    (s : Finset ι) (A B : ι → Finset α)
    (hU : ∀ i ∈ s, A i ⊆ U ∧ B i ⊆ U)
    (sep : ∀ i ∈ s, Disjoint (A i) (B i))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ z ∈ A i, z ∈ B j) :
    ∑ i ∈ s, ((#(A i)+#(B i)).choose #(A i) : ℚ)⁻¹ ≤ 1 := by
  induction U using Finset.strongInductionOn generalizing s B with
  | _ U ih =>
    by_cases h : 1 < #s
    · have hp (i) (hi : i ∈ s) : 0 < #(B i) := by
        obtain ⟨j,hj,hne⟩ := Finset.exists_mem_ne h i
        obtain ⟨z,_,hz⟩ := cross j hj i hi hne
        exact card_pos.mpr ⟨z,hz⟩
      obtain ⟨i,hi⟩ := card_pos.mp (by omega : 0 < #s)
      have hu : 0 < #U := (hp i hi).trans_le (card_le_card (hU i hi).2)
      have step (x : α) (hx : x ∈ U) :
          (∑ i ∈ s, if x ∈ A i then (0 : ℚ) else
            ((#(A i)+#((B i).erase x)).choose #(A i) : ℚ)⁻¹) ≤ 1 := by
        have eqf (j : ι) (q : ℚ) : (if x ∈ A j then 0 else q) = (if x ∉ A j then q else 0) := by rw [ite_not]
        simp_rw [eqf]
        rw [← sum_filter]
        apply ih (U.erase x) (erase_ssubset hx) _ (fun j => (B j).erase x)
        · intro j hj
          obtain ⟨hj,hxj⟩ := mem_filter.mp hj
          exact ⟨subset_erase.mpr ⟨(hU j hj).1,hxj⟩,erase_subset_erase x (hU j hj).2⟩
        · intro j hj
          exact (sep j (mem_filter.mp hj).1).mono_right (erase_subset _ _)
        · intro j hj k hk hjk
          obtain ⟨z,hz,hw⟩ := cross j (mem_filter.mp hj).1 k (mem_filter.mp hk).1 hjk
          exact ⟨z,hz,mem_erase.mpr ⟨fun he => (mem_filter.mp hj).2 (he ▸ hz),hw⟩⟩
      have hh := sum_le_sum step
      rw [sum_comm] at hh
      refine (mul_le_iff_le_one_right (Nat.cast_pos.mpr hu : (0:ℚ) < #U)).mp ?_
      rw [mul_sum]
      simpa only [sum_const,nsmul_eq_mul,mul_one] using
        (sum_congr (rfl : s = s) fun i hi => delete_weight U _ _ (hU i hi).1
          (hU i hi).2 (sep i hi) (hp i hi)).symm.trans_le hh
    · rcases Nat.eq_zero_or_pos #s with h0|h0
      · simp [card_eq_zero.mp h0]
      obtain ⟨i,rfl⟩ := card_eq_one.mp (show #s = 1 by omega)
      rw [sum_singleton]
      exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr (Nat.choose_pos (by omega)))

lemma bollobas {α ι : Type} [Fintype α] [DecidableEq α] (s : Finset ι)
    (A B : ι → Finset α) (r t : ℕ)
    (bound : ∀ i ∈ s, #(A i) ≤ r ∧ #(B i) ≤ t)
    (sep : ∀ i ∈ s, Disjoint (A i) (B i))
    (cross : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → ∃ z ∈ A i, z ∈ B j) :
    #s ≤ (r+t).choose r := by
  have ht := bollobas_sum univ s A B (by simp) sep cross
  have hp : (0:ℚ) < (r+t).choose r := by exact_mod_cast Nat.choose_pos (by omega : r ≤ r+t)
  suffices (#s:ℚ) / (r+t).choose r ≤ 1 by exact_mod_cast (div_le_one hp).mp this
  rw [div_eq_mul_inv,← nsmul_eq_mul,← sum_const]
  refine le_trans (sum_le_sum fun i hi => ?_) ht
  apply inv_anti₀ (by exact_mod_cast Nat.choose_pos (Nat.le_add_right #(A i) #(B i)))
  have hb := bound i hi
  norm_cast
  apply le_trans (b := (#(A i)+t).choose #(A i)) (Nat.choose_le_choose _ (by omega))
  rw [Nat.choose_symm_add,Nat.choose_symm_add]
  exact Nat.choose_le_choose _ (by omega)

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

-- T is the protected set. Outside T, each row has a small list of possible
-- dominators, except for a common part C. Retain a minimal set of demands.
lemma compress_demands (T C : Finset α) (N : α → Finset α) (k b : ℕ)
    (bound : ∀ x ∉ T, C ⊆ N x ∧ #(N x \ C) ≤ b)
    (large : ∀ S : Finset α, (∀ x, ∃ z ∈ S, z ∈ N x) → k ≤ #S) :
    ∃ U : Finset α, #U ≤ #T + (k-1+b).choose (k-1) ∧ T ⊆ U ∧
      ∀ S : Finset α, (∀ x ∈ U, ∃ z ∈ S, z ∈ N x) → k ≤ #S := by
  classical
  let P (W : Finset α) := ∀ S : Finset α,
    (∀ x ∈ T ∪ W, ∃ z ∈ S, z ∈ N x) → k ≤ #S
  have he : (univ.filter P).Nonempty :=
    ⟨univ, mem_filter.mpr ⟨mem_univ _, fun S h => large S fun x => h x (by simp)⟩⟩
  obtain ⟨W,hw,hmin⟩ := exists_min_image _ Finset.card he
  have hp := (mem_filter.mp hw).2
  have aux (i : α) (hi : i ∈ W) :
      ∃ S : Finset α, #S < k ∧ Disjoint S (N i) ∧ i ∉ T ∧
        ∀ j ∈ W, i ≠ j → ∃ z ∈ S, z ∈ N j := by
    have hf : ¬ P (W.erase i) := fun h =>
      (card_erase_lt_of_mem hi).not_ge (hmin _ (mem_filter.mpr ⟨mem_univ _,h⟩))
    unfold P at hf
    push Not at hf
    obtain ⟨S,hs,hk⟩ := hf
    have hdis : Disjoint S (N i) := by
      by_contra hn
      apply hk.not_ge
      apply hp S
      intro x hx
      by_cases h : x = i
      · subst x; exact not_disjoint_iff.mp hn
      · exact hs x (by simpa [h] using hx)
    refine ⟨S,hk,hdis,fun ht => (show ¬ Disjoint S (N i) from ?_) hdis,fun j hj h => hs j ?_⟩
    · exact not_disjoint_iff.mpr (hs i (mem_union_left _ ht))
    · exact mem_union_right _ (mem_erase.mpr ⟨Ne.symm h,hj⟩)
  choose! S hs using aux
  refine ⟨T ∪ W, (card_union_le _ _).trans (Nat.add_le_add_left ?_ _),subset_union_left,hp⟩
  apply bollobas W S (fun i => N i \ C)
  · intro i hi
    exact ⟨Nat.le_pred_of_lt (hs i hi).1,(bound i (hs i hi).2.2.1).2⟩
  · intro i hi
    exact (hs i hi).2.1.mono_right sdiff_subset
  · intro i hi j hj hij
    obtain ⟨z,hz,hjz⟩ := (hs i hi).2.2.2 j hj hij
    have hn := (bound i (hs i hi).2.2.1).1
    exact ⟨z,hz,mem_sdiff.mpr ⟨hjz,fun h => disjoint_left.mp (hs i hi).2.1 hz (hn h)⟩⟩

-- Only columns with at least two cells can give different representatives
-- for different omitted rows. Their number is at most half the budget.
open Classical in
lemma representatives (D : Finset (α × β)) (f : β → α) (hf : ∀ y, (f y,y) ∈ D)
    (x : α) :
    let C := univ.filter (fun a : α => ∃ y : β, ∀ b : α, (b,y) ∈ D → b = a)
    C ⊆ insert x (univ.image f) ∧ #(insert x (univ.image f) \ C) ≤ #D/2+1 := by
  classical
  intro C
  constructor
  · intro a ha
    obtain ⟨y,hy⟩ := (mem_filter.mp ha).2
    exact mem_insert_of_mem (mem_image.mpr ⟨y,mem_univ _,hy _ (hf y)⟩)
  let Y := univ.filter fun y => f y ∉ C
  have aux (y : β) (hy : y ∈ Y) : ∃ b : α, (b,y) ∈ D ∧ b ≠ f y := by
    by_contra! h
    exact (mem_filter.mp hy).2 (mem_filter.mpr ⟨mem_univ _,y,h⟩)
  let : Nonempty α := ⟨x⟩
  choose! g hg using aux
  let F (a : β → α) := Y.image (fun y => (a y,y))
  have hinj (a : β → α) : #(F a) = #Y :=
    card_image_of_injective _ fun _ _ he => congrArg Prod.snd he
  have hd : Disjoint (F f) (F g) := by
    refine disjoint_left.mpr ?_
    intro z hz hw
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    obtain ⟨v,hv,he⟩ := mem_image.mp hw
    obtain rfl : v = y := congrArg Prod.snd he
    exact (hg v hv).2 (congrArg Prod.fst he)
  have he : F f ∪ F g ⊆ D := by
    apply union_subset
    · exact image_subset_iff.mpr fun y _ => hf y
    · exact image_subset_iff.mpr fun y hy => (hg y hy).1
  have hy := card_le_card he
  rw [card_union_of_disjoint hd,hinj,hinj] at hy
  have hs : insert x (univ.image f) \ C ⊆ insert x (Y.image f) := by
    intro z hz
    obtain ⟨hz,hc⟩ := mem_sdiff.mp hz
    rcases mem_insert.mp hz with rfl|h
    · exact mem_insert_self _ _
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h
    exact mem_insert_of_mem (mem_image_of_mem f (mem_filter.mpr ⟨hy,hc⟩))
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    (Nat.add_le_add_right (card_image_le.trans (by omega)) _))

-- An extra edge can lower the domination number by at most one.
lemma one_edge (G : SimpleGraph α) (x y : α) :
    G.dominationNumber ≤ (G ⊔ edge x y).dominationNumber + 1 := by
  obtain ⟨S,hs,hc⟩ := exists_isNDominatingSet_dominationNumber (G ⊔ edge x y)
  let a := if x ∈ S then y else x
  rw [← hc]
  refine (dominationNumber_le_of_isDominating _ (insert a S) ?_).trans (card_insert_le _ _)
  intro z
  rcases hs z with hz | ⟨w,hw,hadj⟩
  · exact Or.inl (mem_insert_of_mem hz)
  rw [sup_adj,edge_adj] at hadj
  rcases hadj with h | ⟨h,_⟩
  · exact Or.inr ⟨w,mem_insert_of_mem hw,h⟩
  left
  change z ∈ insert a S
  change w ∈ S at hw
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · by_cases hh : z ∈ S <;> simp [a,hh]
  · simp [a,hw]

lemma saturate (G : SimpleGraph α) {k : ℕ} (hk : 1 ≤ k) (hg : k ≤ G.dominationNumber) :
    ∃ L : SimpleGraph α, G ≤ L ∧ L.dominationNumber = k ∧
      ∀ M : SimpleGraph α, L < M → M.dominationNumber < k := by
  classical
  let F := {L : SimpleGraph α | G ≤ L ∧ k ≤ L.dominationNumber}
  obtain ⟨L,hL,hmax⟩ := (Set.toFinite F).exists_maximal ⟨G,le_rfl,hg⟩
  change G ≤ L ∧ k ≤ L.dominationNumber at hL
  have hm (M : SimpleGraph α) (h : L < M) : M.dominationNumber < k := by
    by_contra! h'
    exact h.not_ge (hmax (show M ∈ F from ⟨hL.1.trans h.le,h'⟩) h.le)
  refine ⟨L,hL.1,le_antisymm ?_ hL.2,hm⟩
  by_cases he : ∃ x y, x ≠ y ∧ ¬ L.Adj x y
  · obtain ⟨x,y,hne,hno⟩ := he
    exact (one_edge L x y).trans (hm _ (lt_sup_edge L x y hne hno))
  push Not at he
  cases isEmpty_or_nonempty α with
  | inl ha => exact (dominationNumber_le_of_isDominating L ∅
      fun x => (isEmptyElim x)).trans (by simp)
  | inr ha =>
    obtain ⟨x⟩ := ha
    refine (dominationNumber_le_of_isDominating L {x} ?_).trans (by simpa using hk)
    intro z
    by_cases hz : z=x
    · simp [hz]
    · exact Or.inr ⟨x,by simp,he z x hz⟩

-- Turn a system of row demands back into an undirected graph.
-- All product witnesses are on protected rows, so symmetry costs nothing.
lemma realize {α β : Type} [DecidableEq α] [DecidableEq β]
    (H : SimpleGraph β) (D : Finset (α × β)) (U : Finset α)
    (N : α → Finset α) (k : ℕ)
    (hi : ∀ p ∈ D, p.1 ∈ U)
    (hr : ∀ x, x ∈ N x)
    (hN : ∀ S : Finset α, (∀ x ∈ U, ∃ z ∈ S, z ∈ N x) → k ≤ #S)
    (hw : ∀ x y, (x,y) ∈ D ∨ (∃ z, (z,y) ∈ D ∧ z ∈ N x ∧ x ∈ N z) ∨
      ∃ w, (x,w) ∈ D ∧ H.Adj y w) :
    ∃ L : SimpleGraph ↥U, k ≤ L.dominationNumber ∧
      (L □ H).dominationNumber ≤ #D := by
  let L : SimpleGraph ↥U := {
    Adj := fun x z => x ≠ z ∧ z.val ∈ N x.val ∧ x.val ∈ N z.val
    symm := ⟨fun _ _ h => ⟨Ne.symm h.1,h.2.2,h.2.1⟩⟩
    loopless := ⟨fun _ h => h.1 rfl⟩ }
  refine ⟨L,?_,?_⟩
  · obtain ⟨S,hs,hc⟩ := exists_isNDominatingSet_dominationNumber L
    rw [← hc]
    refine le_trans (hN (S.image Subtype.val) ?_) card_image_le
    intro x hx
    rcases hs ⟨x,hx⟩ with h | ⟨w,hw',ha⟩
    · exact ⟨x,mem_image.mpr ⟨⟨x,hx⟩,h,rfl⟩,hr x⟩
    · exact ⟨w.val,mem_image_of_mem _ hw',ha.2.1⟩
  · let f : ↥D → ↥U × β := fun p => (⟨p.val.1,hi p.val p.property⟩,p.val.2)
    let E := D.attach.image f
    have hm (x : ↥U) (y : β) (h : (x.val,y) ∈ D) : (x,y) ∈ E :=
      mem_image.mpr ⟨⟨(x.val,y),h⟩,mem_attach _ _,rfl⟩
    refine le_trans (dominationNumber_le_of_isDominating _ E ?_)
      (card_image_le.trans card_attach.le)
    rintro ⟨x,y⟩
    rcases hw x.val y with h|⟨z,hz,hxz,hzx⟩|⟨w,hw',hadj⟩
    · exact Or.inl (hm x y h)
    · let u : ↥U := ⟨z,hi (z,y) hz⟩
      by_cases he : x = u
      · exact Or.inl (he.symm ▸ hm u y hz)
      · exact Or.inr ⟨(u,y),hm u y hz,boxProd_adj.mpr (Or.inl ⟨⟨he,hxz,hzx⟩,rfl⟩)⟩
    · exact Or.inr ⟨(x,w),hm x w hw',boxProd_adj.mpr (Or.inr ⟨hadj,rfl⟩)⟩

set_option maxHeartbeats 1200000 in
theorem thin (G : SimpleGraph α) (H : SimpleGraph β) (D : Finset (α × β))
    (hD : (G □ H).IsDominating D) :
    ∃ U : Finset α, ∃ L : SimpleGraph ↥U,
      #U ≤ #D + (G.dominationNumber + #D/2).choose (G.dominationNumber-1) ∧
      G.dominationNumber ≤ L.dominationNumber ∧ (L □ H).dominationNumber ≤ #D := by
  classical
  let T := D.image Prod.fst
  have ht (x : α) (y : β) (h : (x,y) ∈ D) : x ∈ T := mem_image_of_mem Prod.fst h
  have he (x : α) (y : β) : ∃ z, x ∈ T ∨ (z,y) ∈ D ∧ G.Adj x z := by
    by_cases h : x ∈ T
    · exact ⟨x,Or.inl h⟩
    rcases hD (x,y) with hm | ⟨⟨z,w⟩,hm,ha⟩
    · exact False.elim (h (ht _ _ hm))
    change (z,w) ∈ D at hm
    simp only [boxProd_adj] at ha
    rcases ha with ⟨hg,rfl⟩|⟨_,rfl⟩
    · exact ⟨z,Or.inr ⟨hm,hg⟩⟩
    · exact False.elim (h (ht _ _ hm))
  choose f hf' using he
  have hf (x : α) (y : β) (h : x ∉ T) := (hf' x y).resolve_left h
  let C := univ.filter (fun a : α => ∃ y : β, ∀ b : α, (b,y) ∈ D → b = a)
  let N (x : α) := if x ∈ T then univ.filter (fun a => x = a ∨ G.Adj x a)
    else insert x (univ.image (f x))
  have hr (x : α) : x ∈ N x := by unfold N; split <;> simp
  have nh (x : α) (hx : x ∈ T) (z : α) (ha : G.Adj x z) : z ∈ N x := by
    rw [show N x = _ from if_pos hx]
    exact mem_filter.mpr ⟨mem_univ _,Or.inr ha⟩
  have hb (x : α) (hx : x ∉ T) : C ⊆ N x ∧ #(N x \ C) ≤ #D/2+1 := by
    unfold N
    rw [if_neg hx]
    exact representatives D (f x) (fun y => (hf x y hx).1) x
  have hl (S : Finset α) (hs : ∀ x, ∃ z ∈ S, z ∈ N x) : G.dominationNumber ≤ #S := by
    apply dominationNumber_le_of_isDominating
    intro x
    obtain ⟨z,hz,hxz⟩ := hs x
    unfold N at hxz
    split at hxz
    · rcases (mem_filter.mp hxz).2 with rfl|ha
      · exact Or.inl hz
      · exact Or.inr ⟨z,hz,ha⟩
    · rename_i hx
      rcases mem_insert.mp hxz with rfl|hm
      · exact Or.inl hz
      obtain ⟨y,_,rfl⟩ := mem_image.mp hm
      exact Or.inr ⟨_,hz,(hf x y hx).2⟩
  obtain ⟨U,hu,hsub,hu'⟩ := compress_demands T C N _ _ hb hl
  have hw (x : α) (y : β) : (x,y) ∈ D ∨ (∃ z, (z,y) ∈ D ∧ z ∈ N x ∧ x ∈ N z) ∨
      ∃ w, (x,w) ∈ D ∧ H.Adj y w := by
    by_cases hx : x ∈ T
    · rcases hD (x,y) with hm | ⟨⟨z,w⟩,hm,ha⟩
      · exact Or.inl hm
      simp only [boxProd_adj] at ha
      rcases ha with ⟨hg,rfl⟩|⟨hh,rfl⟩
      · exact Or.inr (Or.inl ⟨z,hm,nh x hx z hg,nh z (ht _ _ hm) x hg.symm⟩)
      · exact Or.inr (Or.inr ⟨w,hm,hh⟩)
    · obtain ⟨hm,ha⟩ := hf x y hx
      refine Or.inr (Or.inl ⟨_,hm,?_,nh _ (ht _ _ hm) x ha.symm⟩)
      unfold N
      rw [if_neg hx]
      exact mem_insert_of_mem (mem_image_of_mem _ (mem_univ y))
  obtain ⟨L,hk,hp⟩ := realize H D U N _ (fun p h => hsub (ht p.1 p.2 h)) hr hu' hw
  refine ⟨U,L,?_,hk,hp⟩
  have hle : #T ≤ #D := card_image_le
  by_cases hk0 : G.dominationNumber = 0
  · simpa [hk0] using hu.trans (Nat.add_le_add_right hle _)
  rw [show G.dominationNumber-1+(#D/2+1)=G.dominationNumber+#D/2 by omega] at hu
  exact hu.trans (Nat.add_le_add_right hle _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/061d0150002c4690883aaf84a881bac79c6e931f/proofs/VizingConjecture.vizing_conjecture.R3.H2.R1.H1.lean#L15-L27 (via LTS Wiki)
lemma dominationNumber_le_of_iso {α α' : Type} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] {G : SimpleGraph α} {G' : SimpleGraph α'}
    (f : G ≃g G') : G.dominationNumber ≤ G'.dominationNumber := by
  obtain ⟨D', hD', hcard⟩ := exists_isNDominatingSet_dominationNumber G'
  refine (dominationNumber_le_of_isDominating G (D'.image f.symm) fun v => ?_).trans
    (hcard ▸ Finset.card_image_le)
  rcases hD' (f v) with hmem | ⟨w', hw', hadj⟩
  · left
    exact Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨f v, Finset.mem_coe.mp hmem, f.symm_apply_apply v⟩)
  · right
    refine ⟨f.symm w', Finset.mem_coe.mpr (Finset.mem_image_of_mem f.symm (Finset.mem_coe.mp hw')), ?_⟩
    have h1 : G'.Adj (f v) (f (f.symm w')) := by simpa only [RelIso.apply_symm_apply] using hadj
    exact f.map_adj_iff.mp h1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/061d0150002c4690883aaf84a881bac79c6e931f/proofs/VizingConjecture.vizing_conjecture.R3.H2.R1.H1.lean#L29-L32 (via LTS Wiki)
lemma dominationNumber_eq_of_iso {α α' : Type} [Fintype α] [Fintype α']
    [DecidableEq α] [DecidableEq α'] {G : SimpleGraph α} {G' : SimpleGraph α'}
    (f : G ≃g G') : G.dominationNumber = G'.dominationNumber :=
  le_antisymm (dominationNumber_le_of_iso f) (dominationNumber_le_of_iso f.symm)

lemma swap_eq (G : SimpleGraph α) (H : SimpleGraph β) :
    (G □ H).dominationNumber = (H □ G).dominationNumber :=
  dominationNumber_eq_of_iso (boxProdComm G H)

lemma grow {α β : Type} [Fintype α] [Fintype β]
    (G L : SimpleGraph α) (H M : SimpleGraph β) (hg : G ≤ L) (hh : H ≤ M) :
    (L □ M).dominationNumber ≤ (G □ H).dominationNumber := by
  obtain ⟨S,hs,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hc]
  apply dominationNumber_le_of_isDominating
  intro z
  rcases hs z with hz | ⟨w,hw,ha⟩
  · exact Or.inl hz
  refine Or.inr ⟨w,hw,?_⟩
  rw [boxProd_adj] at ha ⊢
  exact ha.imp (fun h => ⟨hg h.1,h.2⟩) (fun h => ⟨hh h.1,h.2⟩)

lemma one_full (G : SimpleGraph α) (H : SimpleGraph β) :
    Fintype.card α ≤ (G □ H).dominationNumber ∨
    Fintype.card β ≤ (G □ H).dominationNumber := by
  obtain ⟨S,hs,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  rw [← hc]
  by_cases h : ∀ x : α, x ∈ S.image Prod.fst
  · left
    have hh : univ ⊆ S.image Prod.fst := fun x _ => h x
    exact card_univ.ge.trans ((card_le_card hh).trans card_image_le)
  push Not at h
  obtain ⟨x,hx⟩ := h
  right
  have hh : univ ⊆ S.image Prod.snd := by
    intro y _
    rcases hs (x,y) with hm | ⟨⟨a,b⟩,hm,ha⟩
    · exact mem_image.mpr ⟨(x,y),hm,rfl⟩
    simp only [boxProd_adj] at ha
    rcases ha with ⟨_,rfl⟩ | ⟨_,rfl⟩
    · exact mem_image.mpr ⟨_,hm,rfl⟩
    · exact (hx (mem_image.mpr ⟨_,hm,rfl⟩)).elim
  exact card_univ.ge.trans ((card_le_card hh).trans card_image_le)

-- The first coordinate is compressed. The second keeps its entire
-- vertex set. Both factors become edge-maximal at the prescribed numbers.
theorem finite_witness (G : SimpleGraph α) (H : SimpleGraph β) {k l d : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hg : G.dominationNumber = k)
    (hh : H.dominationNumber = l) (hd : (G □ H).dominationNumber ≤ d) :
    ∃ U : Finset α, ∃ L : SimpleGraph ↥U, ∃ M : SimpleGraph β,
      Fintype.card ↥U ≤ d + (k+d/2).choose (k-1) ∧
      L.dominationNumber = k ∧ M.dominationNumber = l ∧
      (∀ L' : SimpleGraph ↥U, L < L' → L'.dominationNumber < k) ∧
      (∀ M' : SimpleGraph β, M < M' → M'.dominationNumber < l) ∧
      (L □ M).dominationNumber ≤ d := by
  obtain ⟨S,hs,hc⟩ := exists_isNDominatingSet_dominationNumber (G □ H)
  obtain ⟨U,K,hu,hk',hp⟩ := thin G H S hs
  rw [hg] at hu hk'
  obtain ⟨L,hkl,hL,hmL⟩ := saturate K hk hk'
  obtain ⟨M,hhm,hM,hmM⟩ := saturate H hl hh.ge
  have hsd := hc.le.trans hd
  refine ⟨U,L,M,?_,hL,hM,hmL,hmM,(grow K L H M hkl hhm).trans (hp.trans hsd)⟩
  rw [Fintype.card_coe]
  exact hu.trans (Nat.add_le_add hsd (Nat.choose_le_choose _ (by omega)))

-- Reindex onto initial segments, then add edges up to saturation.
lemma on_fin (G : SimpleGraph α) (H : SimpleGraph β) {k l d : ℕ}
    (hk : 1 ≤ k) (hl : 1 ≤ l) (hg : G.dominationNumber = k)
    (hh : H.dominationNumber = l) (hd : (G □ H).dominationNumber ≤ d) :
    ∃ (L : SimpleGraph (Fin (Fintype.card α))) (M : SimpleGraph (Fin (Fintype.card β))),
      L.dominationNumber = k ∧ M.dominationNumber = l ∧
      (∀ L', L < L' → L'.dominationNumber < k) ∧
      (∀ M', M < M' → M'.dominationNumber < l) ∧
      (L □ M).dominationNumber ≤ d := by
  let e := (Fintype.equivFin α).symm
  let f := (Fintype.equivFin β).symm
  have he := dominationNumber_eq_of_iso (SimpleGraph.Iso.comap e G)
  have hf := dominationNumber_eq_of_iso (SimpleGraph.Iso.comap f H)
  have hi : (G.comap e □ H.comap f) ≃g (G □ H) :=
    ⟨Equiv.prodCongr e f, fun {x y} => by simp [boxProd_adj]⟩
  obtain ⟨L,hL,hk',hmL⟩ := saturate (G.comap e) hk (he.trans hg).ge
  obtain ⟨M,hM,hl',hmM⟩ := saturate (H.comap f) hl (hf.trans hh).ge
  exact ⟨L,M,hk',hl',hmL,hmM,(grow _ _ _ _ hL hM).trans
    ((dominationNumber_eq_of_iso hi).le.trans hd)⟩

-- For every pair of positive domination numbers and every budget d,
-- determine feasibility on two explicit finite boxes of graphs.
theorem bounded_iff (k l d : ℕ) (hk : 1 ≤ k) (hl : 1 ≤ l) :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (G : SimpleGraph X) (H : SimpleGraph Y),
      G.dominationNumber = k → H.dominationNumber = l → d < (G □ H).dominationNumber) ↔
    (∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      (m ≤ d + (k+d/2).choose (k-1) ∧ n ≤ d ∨
       m ≤ d ∧ n ≤ d + (l+d/2).choose (l-1)) →
      G.dominationNumber = k → H.dominationNumber = l →
      (∀ G', G < G' → G'.dominationNumber < k) →
      (∀ H', H < H' → H'.dominationNumber < l) → d < (G □ H).dominationNumber) := by
  constructor
  · intro h m n G H _ hG hH _ _
    exact h G H hG hH
  intro h X Y _ _ _ _ G H hg hh
  by_contra! hsmall
  rcases one_full G H with hX|hY
  · obtain ⟨U,L,M,hu,hL,hM,_,_,hp⟩ := finite_witness H G hl hk hh hg
      ((swap_eq H G).le.trans hsmall)
    obtain ⟨G',H',hG',hH',hmG,hmH,hd⟩ := on_fin M L hk hl hM hL ((swap_eq M L).le.trans hp)
    exact hd.not_gt (h _ _ G' H' (Or.inr ⟨hX.trans hsmall,hu⟩) hG' hH' hmG hmH)
  · obtain ⟨U,L,M,hu,hL,hM,_,_,hp⟩ := finite_witness G H hk hl hg hh hsmall
    obtain ⟨G',H',hG',hH',hmG,hmH,hd⟩ := on_fin L M hk hl hL hM hp
    exact hd.not_gt (h _ _ G' H' (Or.inl ⟨hu,hY.trans hsmall⟩) hG' hH' hmG hmH)

-- The first open diagonal case needs only orders 15 by 180.
theorem four_by_four :
    (∀ {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
      (G : SimpleGraph X) (H : SimpleGraph Y),
      G.dominationNumber = 4 → H.dominationNumber = 4 → 15 < (G □ H).dominationNumber) ↔
    (∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      m ≤ 15 → n ≤ 180 → G.dominationNumber = 4 → H.dominationNumber = 4 →
      (∀ G', G < G' → G'.dominationNumber < 4) →
      (∀ H', H < H' → H'.dominationNumber < 4) → 15 < (G □ H).dominationNumber) := by
  rw [bounded_iff 4 4 15 (by decide) (by decide)]
  have hnum : 15 + Nat.choose (4+15/2) (4-1) = 180 := by decide
  rw [hnum]
  constructor
  · intro h m n G H hm hn
    exact h m n G H (Or.inr ⟨hm,hn⟩)
  intro h m n G H hs hG hH hg hh
  rcases hs with ⟨hm,hn⟩|⟨hm,hn⟩
  · rw [swap_eq G H]
    exact h n m H G hn hm hH hG hh hg
  · exact h m n G H hm hn hG hH hg hh

-- The following two finite-size tests remain conjectural.
def H1 : Prop :=
  ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
    m ≤ 15 → n ≤ 180 → G.dominationNumber = 4 → H.dominationNumber = 4 →
    (∀ G', G < G' → G'.dominationNumber < 4) →
    (∀ H', H < H' → H'.dominationNumber < 4) → 15 < (G □ H).dominationNumber

def H2 : Prop :=
  ∀ k l : ℕ, 4 ≤ k → k ≤ l → 5 ≤ l →
    let d := k*l-1
    ∀ (m n : ℕ) (G : SimpleGraph (Fin m)) (H : SimpleGraph (Fin n)),
      (m ≤ d + (k+d/2).choose (k-1) ∧ n ≤ d ∨
       m ≤ d ∧ n ≤ d + (l+d/2).choose (l-1)) →
      G.dominationNumber = k → H.dominationNumber = l →
      (∀ G', G < G' → G'.dominationNumber < k) →
      (∀ H', H < H' → H'.dominationNumber < l) → d < (G □ H).dominationNumber

theorem main : H1 → H2 → OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R2.H2 := by
  intro h1 h2 X Y _ _ _ _ G H hg hh
  by_cases h : 5 ≤ H.dominationNumber
  · have hb := (bounded_iff G.dominationNumber H.dominationNumber
      (G.dominationNumber*H.dominationNumber-1) (by omega) (by omega)).mpr
      (h2 _ _ hg hh h) G H rfl rfl
    omega
  · have he : G.dominationNumber = 4 := by omega
    have hf : H.dominationNumber = 4 := by omega
    rw [he,hf]
    exact four_by_four.mpr h1 G H he hf

end OMA.R_VizingConjecture_vizing_conjecture_R1_H2_R2_H2_R1
