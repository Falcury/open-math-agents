import OMAReductions.R_mo_171428_R1
import Mathlib

-- Reduction mo-171428.R1.H1.R2 of step mo-171428.R1.H1
-- Credit: @Falcury

namespace OMA.R_mo_171428_R1_H1_R2

/-!
Test growth on subgroups generated on disjoint parts of the alphabet.
If a subgroup remains positive-dimensional after deleting any fewer
than continuum many generators, it contains two positive-dimensional
subgroups supported on disjoint alphabets. They can be taken to have the SAME
dimension, equal to the minimum dimension after small deletions.
At each ordinal choose two fresh finite supports whose traces escape
a Borel set of smaller dimension. No regularity of the continuum is needed.
-/

open Set MeasureTheory Cardinal
open scoped Cardinal ENNReal NNReal Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aacff9728c3a1c4d4d5d9a2128f1e153b10918be/reductions/mo-171428.R1.H1.R1.lean (via LTS Wiki)
-- Credit: @minimumnz
theorem small_hull (δ : ℝ≥0∞) {s : Set ℝ} (hs : dimH s < δ) :
    ∃ B : Set ℝ, MeasurableSet B ∧ dimH B < δ ∧ s ⊆ B := by
  obtain ⟨t, ht, ht'⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hs
  let μ : Measure ℝ := Measure.hausdorffMeasure (t : ℝ)
  have hz : μ s = 0 := hausdorffMeasure_of_dimH_lt ht
  refine ⟨toMeasurable μ s, measurableSet_toMeasurable _ _, ?_, subset_toMeasurable _ _⟩
  apply lt_of_le_of_lt _ ht'
  apply dimH_le_of_hausdorffMeasure_ne_top
  change μ (toMeasurable μ s) ≠ ⊤
  rw [measure_toMeasurable, hz]
  exact ENNReal.zero_ne_top

theorem small_codes (δ : ℝ≥0∞) (pos : 0 < δ) :
    ∃ B : (𝔠 : Cardinal.{0}).ord.ToType → Set ℝ, (∀ i, dimH (B i) < δ) ∧
      ∀ s : Set ℝ, dimH s < δ → ∃ i, s ⊆ B i := by
  classical
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  let D := {s : Set ℝ | MeasurableSet s ∧ dimH s < δ}
  let _ : Nonempty D := ⟨⟨∅, MeasurableSet.empty, by simpa using pos⟩⟩
  have hcard : #D ≤ 𝔠 := by
    have hD : D ⊆ {s : Set ℝ | MeasurableSet s} := fun _ hs => hs.1
    refine (mk_le_mk_of_subset hD).trans ?_
    obtain ⟨b, hb, he⟩ := (inferInstance : MeasurableSpace.CountablyGenerated ℝ).isCountablyGenerated
    change #{s : Set ℝ | @MeasurableSet ℝ _ s} ≤ 𝔠
    rw [he]
    exact MeasurableSpace.cardinal_measurableSet_le_continuum (hb.le_aleph0.trans aleph0_le_continuum)
  obtain ⟨e⟩ := (Cardinal.le_def D I).mp (hcard.trans_eq (mk_ord_toType _).symm)
  let B (i : I) : D := Function.invFun e i
  refine ⟨fun i => (B i).1, fun i => (B i).2.2, ?_⟩
  intro s hs
  obtain ⟨t, htm, htd, hst⟩ := small_hull δ hs
  let d : D := ⟨t, htm, htd⟩
  have hd : B (e d) = d := Function.leftInverse_invFun e.injective d
  exact ⟨e d, by simpa only [hd] using hst⟩

lemma finite_support {S : Set ℝ} {x : ℝ} (hx : x ∈ AddSubgroup.closure S) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S ∧ x ∈ AddSubgroup.closure (F : Set ℝ) := by
  classical
  induction hx using AddSubgroup.closure_induction with
  | mem x hx => exact ⟨{x}, by simpa using hx, AddSubgroup.subset_closure (by simp)⟩
  | zero => exact ⟨∅, by simp, zero_mem _⟩
  | neg x _ ih =>
    obtain ⟨F, hF, hx⟩ := ih
    exact ⟨F,hF,neg_mem hx⟩
  | add x y _ _ ih jh =>
    obtain ⟨F, hF, hx⟩ := ih
    obtain ⟨G, hG, hy⟩ := jh
    refine ⟨F ∪ G, by simp only [Finset.coe_union]; exact union_subset hF hG, ?_⟩
    rw [Finset.coe_union]
    exact add_mem (AddSubgroup.closure_mono subset_union_left hx)
      (AddSubgroup.closure_mono subset_union_right hy)

lemma escape (δ : ℝ≥0∞) (K : AddSubgroup ℝ) (S : Set ℝ)
    (tail : ∀ D : Set ℝ, #D < 𝔠 → δ ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (S \ D))))
    (U : Set ℝ) (hU : dimH U < δ) (D : Set ℝ) (hD : #D < 𝔠) :
    ∃ F : Finset ℝ, (F : Set ℝ) ⊆ S \ D ∧
      ¬ ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (F : Set ℝ))) ⊆ U := by
  obtain ⟨x, ⟨hx, hx'⟩, out⟩ := not_subset.mp (show ¬ ((K : Set ℝ) ∩
    ↑(AddSubgroup.closure (S \ D))) ⊆ U from fun h =>
      hU.not_ge ((tail D hD).trans (dimH_mono h)))
  obtain ⟨F, hF, h⟩ := finite_support hx'
  exact ⟨F,hF,fun sub => out (sub ⟨hx,h⟩)⟩

lemma separate (δ : ℝ≥0∞) (pos : 0 < δ) (K : AddSubgroup ℝ) (S : Set ℝ)
    (tail : ∀ D : Set ℝ, #D < 𝔠 → δ ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (S \ D)))) :
    ∃ A B : Set ℝ, A ⊆ S ∧ B ⊆ S ∧ Disjoint A B ∧
      δ ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure A)) ∧
      δ ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure B)) := by
  classical
  obtain ⟨U,hU,codes⟩ := small_codes δ pos
  let I := (𝔠 : Cardinal.{0}).ord.ToType
  let P := Finset ℝ × Finset ℝ
  let letters (p : P) := (p.1 : Set ℝ) ∪ (p.2 : Set ℝ)
  let fresh (i : I) (p : P) := letters p ⊆ S ∧ Disjoint (p.1 : Set ℝ) (p.2 : Set ℝ) ∧
    (¬ ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (p.1 : Set ℝ))) ⊆ U i) ∧
    (¬ ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (p.2 : Set ℝ))) ⊆ U i)
  have pick (i : I) (v : ∀ j, j < i → P) :
      ∃ p : P, fresh i p ∧ ∀ j (h : j < i), Disjoint (letters p) (letters (v j h)) := by
    let D := ⋃ j : Iio i, letters (v j j.2)
    have hi : #(Iio i) < 𝔠 := by simpa [I] using mk_Iio_lt i (by simp [I])
    have hd : #D < 𝔠 := by
      refine (mk_iUnion_le _).trans_lt (mul_lt_of_lt aleph0_le_continuum hi
        (lt_of_le_of_lt (ciSup_le' ?_) aleph0_lt_continuum))
      intro j
      exact le_aleph0_iff_set_countable.mpr
        ((Finset.countable_toSet _).union (Finset.countable_toSet _))
    obtain ⟨F,hF,u⟩ := escape δ K S tail (U i) (hU i) D hd
    have hdf : #(D ∪ (F : Set ℝ) : Set ℝ) < 𝔠 :=
      (mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hd
        ((le_aleph0_iff_set_countable.mpr F.countable_toSet).trans_lt aleph0_lt_continuum))
    obtain ⟨G,hG,w⟩ := escape δ K S tail (U i) (hU i) (D ∪ (F : Set ℝ)) hdf
    refine ⟨(F,G), ⟨union_subset (hF.trans sdiff_subset) (hG.trans sdiff_subset),
      Set.disjoint_left.mpr (fun x hx hy => (hG hy).2 (Or.inr hx)),u,w⟩, ?_⟩
    intro j lt
    apply Set.disjoint_left.mpr
    intro x hx hy
    have xd : x ∈ D := mem_iUnion.mpr ⟨⟨j,lt⟩,hy⟩
    exact hx.elim (fun h => (hF h).2 xd) (fun h => (hG h).2 (Or.inl xd))
  let step := fun i v => (pick i v).choose
  let p : I → P := wellFounded_lt.fix step
  have spec (i : I) : fresh i (p i) ∧ ∀ j < i, Disjoint (letters (p i)) (letters (p j)) := by
    have eq : p i = step i (fun j _ => p j) := wellFounded_lt.fix_eq step i
    rw [eq]
    exact (pick i (fun j _ => p j)).choose_spec
  have positive (T : I → Finset ℝ)
      (h : ∀ i, ¬ ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T i : Set ℝ))) ⊆ U i) :
      δ ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (⋃ i, (T i : Set ℝ)))) := by
    apply le_of_not_gt
    intro e
    obtain ⟨i,sub⟩ := codes _ e
    exact h i fun _ hx => sub ⟨hx.1, AddSubgroup.closure_mono (subset_iUnion _ i) hx.2⟩
  refine ⟨⋃ i, ((p i).1 : Set ℝ), ⋃ i, ((p i).2 : Set ℝ),
    iUnion_subset fun i => subset_union_left.trans (spec i).1.1,
    iUnion_subset fun i => subset_union_right.trans (spec i).1.1,
    ?_, positive (fun i => (p i).1) (fun i => (spec i).1.2.2.1),
    positive (fun i => (p i).2) (fun i => (spec i).1.2.2.2)⟩
  apply Set.disjoint_left.mpr
  intro x hx hy
  obtain ⟨i,hi⟩ := mem_iUnion.mp hx
  obtain ⟨j,hj⟩ := mem_iUnion.mp hy
  rcases lt_trichotomy i j with lt | rfl | gt
  · exact Set.disjoint_left.mp ((spec j).2 i lt) (Or.inr hj) (Or.inl hi)
  · exact Set.disjoint_left.mp (spec i).1.2.1 hi hj
  · exact Set.disjoint_left.mp ((spec i).2 j gt) (Or.inl hi) (Or.inr hj)

lemma dim_span_le (A : Set ℝ) (t : ℝ≥0∞)
    (bound : ∀ n : ℕ, dimH (n • (A ∪ -A)) ≤ t) :
    dimH (AddSubgroup.closure A : Set ℝ) ≤ t := by
  let T := A ∪ -A
  have negT : ∀ x ∈ T, -x ∈ T := by
    intro x h
    rcases h with h | h
    · exact Or.inr (by simpa using h)
    · exact Or.inl h
  have stable (n : ℕ) : ∀ x ∈ n • T, -x ∈ n • T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [succ_nsmul]
      rintro _ ⟨x,hx,y,hy,rfl⟩
      exact ⟨-x,ih x hx,-y,negT y hy, by simp [add_comm]⟩
  have sub : (AddSubgroup.closure A : Set ℝ) ⊆ ⋃ n : ℕ, n • T := by
    intro x hx
    apply mem_iUnion.mpr
    change x ∈ AddSubgroup.closure A at hx
    induction hx using AddSubgroup.closure_induction with
    | mem x hx => exact ⟨1,by rw [one_nsmul]; exact Or.inl hx⟩
    | zero => exact ⟨0,by simp⟩
    | add x y _ _ ih jh =>
      obtain ⟨m,hm⟩ := ih
      obtain ⟨n,hn⟩ := jh
      exact ⟨m+n,by rw [add_nsmul]; exact ⟨x,hm,y,hn,rfl⟩⟩
    | neg x _ ih =>
      obtain ⟨n,hn⟩ := ih
      exact ⟨n,stable n x hn⟩
  exact (dimH_mono sub).trans (by rw [dimH_iUnion]; exact iSup_le bound)

/-- Deleting a countable alphabet cannot drop the dimension: there
are only countably many fibres and each nonempty fibre is a translate. -/
lemma countable_loss (T D : Set ℝ) (K : AddSubgroup ℝ) (hK : K ≤ AddSubgroup.closure T)
    (hc : D.Countable) :
    dimH (K : Set ℝ) ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T \ D))) := by
  let V := AddSubgroup.closure (T \ D)
  let F := Subfield.closure D
  have : Countable F := mk_le_aleph0_iff.mp
    ((Subfield.cardinalMk_closure_le_max D).trans
      (max_le (le_aleph0_iff_set_countable.mpr hc) le_rfl))
  let C (d : F) := {x : ℝ | x ∈ K ∧ x - d.val ∈ V}
  have sub : (K : Set ℝ) ⊆ ⋃ d, C d := by
    intro x hx
    have le : AddSubgroup.closure T ≤ F.toAddSubgroup ⊔ V := by
      rw [AddSubgroup.closure_le]
      intro y hy
      by_cases yd : y ∈ D
      · exact AddSubgroup.mem_sup_left (show y ∈ F.toAddSubgroup from Subfield.subset_closure yd)
      · exact AddSubgroup.mem_sup_right (show y ∈ V from AddSubgroup.subset_closure ⟨hy,yd⟩)
    obtain ⟨d,hd,z,hz,rfl⟩ := AddSubgroup.mem_sup.mp (le (hK hx))
    exact mem_iUnion.mpr ⟨⟨d,hd⟩,hx,by simpa using hz⟩
  refine (dimH_mono sub).trans ?_
  rw [dimH_iUnion]
  apply iSup_le
  intro d
  rcases (C d).eq_empty_or_nonempty with e | ⟨a,ha⟩
  · rw [e,dimH_empty]; exact bot_le
  refine le_trans (dimH_mono ?_) ((isometry_add_left a).lipschitz.dimH_image_le _)
  intro x hx
  refine ⟨x-a,⟨K.sub_mem hx.1 ha.1,?_⟩,by simp⟩
  exact (show x - d.val - (a - d.val) = x - a by abel) ▸ V.sub_mem hx.2 ha.2

/-- The infimum over deleted small alphabets is attained, even for
singular continuum. Only a countable union of deletions is needed. -/
lemma min_tail (T : Set ℝ) (K : AddSubgroup ℝ) :
    ∃ D : Set ℝ, #D < 𝔠 ∧
      ∀ E : Set ℝ, #E < 𝔠 →
      dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T \ D))) ≤
        dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T \ E))) := by
  let f (E : Set ℝ) := dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T \ E)))
  let W := {a | ∃ E : Set ℝ, #E < 𝔠 ∧ f E = a}
  have hw : W.Nonempty := ⟨f ∅, ∅, by simpa using (aleph0_pos.trans aleph0_lt_continuum : (0 : Cardinal.{0}) < 𝔠), rfl⟩
  obtain ⟨u, -, lim, hu⟩ := exists_seq_tendsto_sInf hw (OrderBot.bddBelow W)
  choose E he eq using hu
  let D := ⋃ i, E i
  have hc : #(ℕ) < (𝔠 : Cardinal.{0}).ord.cof := by
    rw [mk_nat, ← two_power_aleph0]
    exact lt_cof_ord_power le_rfl one_lt_two
  have hd : #D < 𝔠 :=
    (mk_iUnion_le E).trans_lt (mul_lt_of_lt aleph0_le_continuum
      (by rw [mk_nat]; exact aleph0_lt_continuum) (iSup_lt_of_lt_cof_ord hc he))
  refine ⟨D,hd,fun A ha => le_trans ?_ (sInf_le (show f A ∈ W from ⟨A,ha,rfl⟩))⟩
  apply ge_of_tendsto' lim
  intro i
  rw [← eq i]
  exact dimH_mono (inter_subset_inter_right _ (AddSubgroup.closure_mono
    (sdiff_subset_sdiff_right (subset_iUnion E i))))

/-- Strict growth for two subgroups of equal intermediate dimension
supported on disjoint parts of one generating set. -/
def H1 : Prop :=
  (∀ s : Set ℝ, #s < 𝔠 → dimH s = 0) →
  ∀ (ι : Type) (C : ι → Set ℝ), #ι < 𝔠 → (∀ i, dimH (C i) < 1) → (⋃ i, C i) = Set.univ →
  ∃ S : Set ℝ, 0 < dimH S ∧
    ∀ A B : Set ℝ, A ⊆ S → B ⊆ S → Disjoint A B →
      ∀ L M : AddSubgroup ℝ, L ≤ AddSubgroup.closure A → M ≤ AddSubgroup.closure B →
      0 < dimH (L : Set ℝ) → dimH (L : Set ℝ) < 1 → dimH (L : Set ℝ) = dimH (M : Set ℝ) →
        dimH (L : Set ℝ) < dimH (↑(L ⊔ M) : Set ℝ)

/-- Thin the generating set while retaining positive dimension, ruling
out a dimension jump from zero after restoring an uncountable alphabet
of cardinality below the continuum. -/
def H2 : Prop :=
  (∀ s : Set ℝ, #s < 𝔠 → dimH s = 0) →
  ∀ (ι : Type) (C : ι → Set ℝ), #ι < 𝔠 → (∀ i, dimH (C i) < 1) → (⋃ i, C i) = Set.univ →
  ∀ S : Set ℝ, 0 < dimH S →
    (∀ A B : Set ℝ, A ⊆ S → B ⊆ S → Disjoint A B →
      ∀ L M : AddSubgroup ℝ, L ≤ AddSubgroup.closure A → M ≤ AddSubgroup.closure B →
      0 < dimH (L : Set ℝ) → dimH (L : Set ℝ) < 1 → dimH (L : Set ℝ) = dimH (M : Set ℝ) →
        dimH (L : Set ℝ) < dimH (↑(L ⊔ M) : Set ℝ)) →
  ∃ T ⊆ S, 0 < dimH T ∧
    ∀ D ⊆ T, ℵ₀ < #D → #D < 𝔠 →
    ∀ K : AddSubgroup ℝ, K ≤ AddSubgroup.closure T → dimH (K : Set ℝ) < 1 →
      dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T \ D))) = 0 → dimH (K : Set ℝ) = 0

theorem main : H1 → H2 → OMA.R_mo_171428_R1.H1 := by
  intro grow thin small ι C hc hd cover
  obtain ⟨S,hs,inc⟩ := grow small ι C hc hd cover
  obtain ⟨T,ts,ht,noJump⟩ := thin small ι C hc hd cover S hs inc
  refine ⟨T,ht,?_⟩
  intro X _ hx hp t ht'
  by_contra! bounded
  let K := AddSubgroup.closure X
  have sub : K ≤ AddSubgroup.closure T := by unfold K; rw [AddSubgroup.closure_le]; exact hx
  have pos : 0 < dimH (K : Set ℝ) := hp.trans_le (dimH_mono AddSubgroup.subset_closure)
  have low : dimH (K : Set ℝ) < 1 := (dim_span_le X t bounded).trans_lt ht'
  obtain ⟨D,hdc,hmin⟩ := min_tail T K
  let R := T \ D
  let N := K ⊓ AddSubgroup.closure R
  let δ := dimH (N : Set ℝ)
  have δpos : 0 < δ := by
    apply pos_iff_ne_zero.mpr
    intro eq
    have sd : T \ (D ∩ T) = R := by ext; simp [R]
    have z : dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (T \ (D ∩ T)))) = 0 := by
      rw [sd]; exact eq
    apply pos.ne'
    rcases le_or_gt (#(D ∩ T : Set ℝ)) ℵ₀ with h | h
    · exact le_antisymm ((countable_loss T _ K sub (le_aleph0_iff_set_countable.mp h)).trans_eq z) bot_le
    · exact noJump _ inter_subset_right h
        ((mk_le_mk_of_subset inter_subset_left).trans_lt hdc) K sub low z
  have tail (E : Set ℝ) (he : #E < 𝔠) :
      δ ≤ dimH ((K : Set ℝ) ∩ ↑(AddSubgroup.closure (R \ E))) := by
    have e : R \ E = T \ (D ∪ E) := by ext; simp [R]; tauto
    rw [e]
    exact hmin _ ((mk_union_le _ _).trans_lt (add_lt_of_lt aleph0_le_continuum hdc he))
  obtain ⟨A,B,ha,hb,dis,pa,pb⟩ := separate δ δpos K R tail
  let L := K ⊓ AddSubgroup.closure A
  let M := K ⊓ AddSubgroup.closure B
  have ln : L ≤ N := inf_le_inf_left _ (AddSubgroup.closure_mono ha)
  have mn : M ≤ N := inf_le_inf_left _ (AddSubgroup.closure_mono hb)
  have dl : dimH (L : Set ℝ) = δ := le_antisymm (dimH_mono (show (L : Set ℝ) ⊆ N from ln)) pa
  have dm : dimH (M : Set ℝ) = δ := le_antisymm (dimH_mono (show (M : Set ℝ) ⊆ N from mn)) pb
  have rs : R ⊆ S := sdiff_subset.trans ts
  have gt := inc A B (ha.trans rs) (hb.trans rs) dis L M inf_le_right inf_le_right
    (dl.symm ▸ δpos) ((dimH_mono (show (L : Set ℝ) ⊆ K from inf_le_left)).trans_lt low)
    (dl.trans dm.symm)
  exact gt.not_ge ((dimH_mono (show (↑(L ⊔ M) : Set ℝ) ⊆ N from sup_le ln mn)).trans_eq dl.symm)

end OMA.R_mo_171428_R1_H1_R2
