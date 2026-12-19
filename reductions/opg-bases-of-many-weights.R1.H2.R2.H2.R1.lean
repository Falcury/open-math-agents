import OMAReductions.R_opg_bases_of_many_weights_R1_H2_R2

-- Reduction opg-bases-of-many-weights.R1.H2.R2.H2.R1 of step opg-bases-of-many-weights.R1.H2.R2.H2
-- Credit: @Falcury

namespace OMA.R_opg_bases_of_many_weights_R1_H2_R2_H2_R1

open Set Matroid Pointwise
open OMA.S_opg_bases_of_many_weights (baseWeights)

variable {α G : Type} [Finite α] [AddCommGroup G] {M : Matroid α} {w : α → G}

/-- Two basis weights with equal doubles, but another one lacking its translate. -/
def H1 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    1 < M.eRank → M.eRank.toNat + 3 ≤ M.E.ncard →
    ¬ (∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I) →
    let S := baseWeights M w
    (∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u+u = v+v ∧ ∃ a ∈ S, (u-v)+a ∉ S) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

/-- With distinct doubles at least two different weights must be genuine midpoints. -/
def H2 : Prop :=
  ∀ (α G : Type) [Finite α] [AddCommGroup G] [Finite G] (M : Matroid α) (w : α → G),
    ¬ IsAddCyclic G → (∀ g : G, M.Indep (M.E ∩ {a | w a = g})) →
    AddAction.stabilizer G (baseWeights M w) = ⊥ →
    1 < M.eRank → M.eRank.toNat + 3 ≤ M.E.ncard →
    ¬ (∀ I : Set α, I ⊆ M.E → I.ncard ≤ M.eRank.toNat → M.Indep I) →
    let S := baseWeights M w
    (∀ u ∈ S, ∀ v ∈ S, u+u = v+v → u = v) →
    (∀ s ∈ S, ∃ t ∈ S, t ≠ s ∧ ∃ u ∈ S, ∃ v ∈ S, u ≠ v ∧ u+v = t+t) →
    ((baseWeights M w).ncard : ℤ) ≥ 1 - (M.eRank.toNat : ℤ) + M.E.ncard

-- Finsum calculation adapted from @TheBeems.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e936894f04645cb6ba1bbc4488e87550aa92df5a/reductions/opg-bases-of-many-weights.R1.H2.R2.lean#L20-L74 (via LTS Wiki)
theorem exchanged (w : α → G) {B : Set α} {x e : α} (hx : x ∈ B) (he : e ∉ B) :
    (∑ᶠ i ∈ insert e (B \ {x}), w i) = (∑ᶠ i ∈ B, w i) + (w e - w x) := by
  have sum : (∑ᶠ i ∈ B, w i) = w x + ∑ᶠ i ∈ B \ {x}, w i := by
    have out : x ∉ B \ {x} := by simp
    rw [← finsum_mem_insert _ out (Set.toFinite _),
      Set.insert_sdiff_singleton, Set.insert_eq_of_mem hx]
  have out : e ∉ B \ {x} := fun h => he h.1
  rw [finsum_mem_insert _ out (Set.toFinite _),sum]
  abel

theorem crossing {B : Set α} (hb : M.IsBase B) {x y e f : α}
    (hx : x ∈ B) (hy : y ∈ B) (he : e ∈ M.E \ B) (hf : f ∈ M.E \ B)
    (ex : M.IsBase (insert e (B \ {x}))) (fy : M.IsBase (insert f (B \ {y})))
    (diff : w e ≠ w f) (s d : G) (bs : s = ∑ᶠ i ∈ B, w i)
    (ed : w e - w x = d) (fd : w f - w y = d)
    (no : s+d+d ∉ baseWeights M w) : s+d+(w f-w e) ∈ baseWeights M w := by
  have ne : f ≠ e := fun h => diff (congrArg w h.symm)
  have fcl : f ∈ M.closure B := by rw [hb.closure_eq]; exact hf.1
  have ymem : y ∈ M.fundCircuit f B := by
    apply (hb.indep.mem_fundCircuit_iff fcl hf.2).mpr
    have yne : y ≠ f := fun h => hf.2 (h ▸ hy)
    simpa only [← Set.insert_sdiff_singleton_comm yne.symm] using fy.indep
  have xmem : x ∈ M.fundCircuit f B := by
    by_contra miss
    let C := insert e (B \ {x})
    have incl : M.fundCircuit f B ⊆ insert f C := by
      intro i hi
      rcases mem_insert_iff.mp (M.fundCircuit_subset_insert f B hi) with rfl|h
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ (mem_insert_of_mem _ ⟨h,fun hix => miss ((mem_singleton_iff.mp hix) ▸ hi)⟩)
    have ce := (hb.fundCircuit_isCircuit hf.1 hf.2).eq_fundCircuit_of_subset ex.indep incl
    have yc : y ∈ C := mem_insert_of_mem _ ⟨hy, fun h => miss ((mem_singleton_iff.mp h) ▸ ymem)⟩
    have fc : f ∉ C := fun h => (mem_insert_iff.mp h).elim ne (fun h => hf.2 h.1)
    have cl : f ∈ M.closure C := by rw [show M.closure C = M.E from ex.closure_eq]; exact hf.1
    have ind := (ex.indep.mem_fundCircuit_iff cl fc).mp (ce ▸ ymem : y ∈ M.fundCircuit f C)
    have yne : y ≠ f := fun h => fc (h ▸ yc)
    have new : M.IsBase (insert f (C \ {y})) := by
      simpa only [← Set.insert_sdiff_singleton_comm yne.symm] using ex.exchange_isBase_of_indep' yc fc ind
    apply no
    refine ⟨_,new,?_⟩
    rw [exchanged w yc fc, fd, show (∑ᶠ i ∈ C, w i) = s+d by rw [bs,← ed]; exact exchanged w hx he.2]
  have xne : x ≠ f := fun h => hf.2 (h ▸ hx)
  have ind := (hb.indep.mem_fundCircuit_iff fcl hf.2).mp xmem
  have new : M.IsBase (insert f (B \ {x})) := by
    simpa only [← Set.insert_sdiff_singleton_comm xne.symm] using hb.exchange_isBase_of_indep' hx hf.2 ind
  refine ⟨_,new,?_⟩
  rw [exchanged w hx hf.2,bs,← ed]
  abel

theorem twice_same {B C : Set α} (hb : M.IsBase B) (hc : M.IsBase C)
    (g : G) (mono : ∀ i ∈ C \ B, w i = g) {x y : α}
    (hx : x ∈ B \ C) (hy : y ∈ B \ C) (ne : y ≠ x) (eq : w y = w x) :
    (∑ᶠ i ∈ B, w i) + (g-w x) + (g-w x) ∈ baseWeights M w := by
  obtain ⟨e,he,b'⟩ := hb.exchange hc hx
  have yb : y ∈ insert e (B \ {x}) := mem_insert_of_mem _ ⟨hy.1,ne⟩
  obtain ⟨f,hf,b''⟩ := b'.exchange hc (show y ∈ insert e (B \ {x}) \ C from ⟨yb,hy.2⟩)
  have fB : f ∉ B := fun h => hf.2 (mem_insert_of_mem _ ⟨h,fun hfx =>
    hx.2 ((mem_singleton_iff.mp hfx) ▸ hf.1)⟩)
  refine ⟨_,b'',?_⟩
  rw [exchanged w yb hf.2,exchanged w hx.1 he.2,mono e he,mono f ⟨hf.1,fB⟩,eq]

/-- Match each outside element to a removed element, separately for each weight. -/
theorem match_fiber [Nonempty α] {B : Set α} (hb : M.IsBase B)
    (hfib : ∀ g : G, M.Indep (M.E ∩ {a | w a = g})) (g : G) :
    ∃ (C : Set α) (f : α → α), M.IsBase C ∧ C \ B = {e ∈ M.E \ B | w e = g} ∧
      (∀ x ∈ B \ C, w x ≠ g) ∧ MapsTo f (C \ B) (B \ C) ∧ InjOn f (C \ B) := by
  obtain ⟨C,hc,sub,big⟩ := (hfib g).exists_isBase_subset_union_isBase hb
  have eq : C \ B = {e ∈ M.E \ B | w e = g} := by
    ext e
    simp only [mem_ofPred_eq,mem_sdiff]
    constructor
    · rintro ⟨he,h⟩
      exact ⟨⟨hc.subset_ground he,h⟩,((big he).resolve_right h).2⟩
    · rintro ⟨⟨he,h⟩,r⟩
      exact ⟨sub ⟨he,r⟩,h⟩
  have card : (C \ B).encard = (B \ C).encard :=
    (encard_eq_encard_iff_encard_sdiff_eq_encard_sdiff (Set.toFinite _)).mp
      (hc.encard_eq_eRank.trans hb.encard_eq_eRank.symm)
  obtain ⟨f,hm,hi⟩ := (Set.toFinite _).exists_injOn_of_encard_le card.le
  exact ⟨C,f,hc,eq,fun x hx wh => hx.2 (sub ⟨hb.subset_ground hx.1,wh⟩),hm,hi⟩

/-- If all points of the spectrum other than s have unique doubles, the
outside elements can be injected into the other basis weights. -/
theorem rigid [Finite G] [Nonempty α] {B : Set α} (hb : M.IsBase B)
    (hfib : ∀ g : G, M.Indep (M.E ∩ {a | w a = g}))
    (s : G) (bs : s = ∑ᶠ i ∈ B, w i)
    (unique : ∀ t ∈ baseWeights M w, t ≠ s →
      ∀ u ∈ baseWeights M w, ∀ v ∈ baseWeights M w, u+v = t+t → u = t) :
    M.E.ncard + 1 ≤ M.eRank.toNat + (baseWeights M w).ncard := by
  classical
  choose C f hc outside diff maps inj using match_fiber hb hfib
  let X (i : α) := f (w i) i
  let d (i : α) := w i - w (X i)
  have out (i : α) (hi : i ∈ M.E \ B) : i ∈ C (w i) \ B := by
    rw [outside]
    exact ⟨hi,rfl⟩
  have inside (i : α) (hi : i ∈ M.E \ B) : X i ∈ B \ C (w i) :=
    maps _ (out i hi)
  have nz (i : α) (hi : i ∈ M.E \ B) : s+d i ≠ s := by
    intro e
    have z := add_left_cancel (e.trans (add_zero s).symm)
    exact diff _ _ (inside i hi) (sub_eq_zero.mp z).symm
  have swap (i : α) (hi : i ∈ M.E \ B) :
      ∃ e ∈ M.E \ B, w e = w i ∧ M.IsBase (insert e (B \ {X i})) := by
    obtain ⟨e,he,hb'⟩ := hb.exchange (hc _) (inside i hi)
    rw [outside] at he
    exact ⟨e,he.1,he.2,hb'⟩
  have spec (i : α) (hi : i ∈ M.E \ B) : s+d i ∈ baseWeights M w := by
    obtain ⟨e,he,eq,new⟩ := swap i hi
    refine ⟨_,new,?_⟩
    rw [exchanged w (inside i hi).1 he.2,eq,← bs]
  have no (i : α) (hi : i ∈ M.E \ B) : s+d i+d i ∉ baseWeights M w := by
    intro hm
    exact nz i hi (unique _ (spec i hi) (nz i hi) s ⟨_,hb,bs⟩ _ hm (by abel)).symm
  have inject : InjOn (fun i => s+d i) (M.E \ B) := by
    intro i hi j hj e
    have de : d j = d i := (add_left_cancel e).symm
    by_cases h : w j = w i
    · have y := inside j hj
      rw [h] at y
      have eq : w (X j) = w (X i) := by
        unfold d at de
        rw [h] at de
        exact sub_right_inj.mp de
      have same : X j = X i := by
        by_contra hne
        apply no i hi
        rw [bs]
        apply twice_same hb (hc (w i)) (w i) _ (inside i hi) y hne eq
        intro k hk
        rw [outside] at hk
        exact hk.2
      have oj := out j hj
      rw [h] at oj
      apply inj (w i) (out i hi) oj
      unfold X at same
      rw [h] at same
      exact same.symm
    obtain ⟨a,ha,wa,ea⟩ := swap i hi
    obtain ⟨b,hb',wb,eb⟩ := swap j hj
    have neq : w b ≠ w a := by rwa [wb,wa]
    have da : w a - w (X i) = d i := by rw [wa]
    have db : w b - w (X j) = d i := by rw [wb]; exact de
    have u := crossing hb (inside i hi).1 (inside j hj).1 ha hb' ea eb neq.symm
      s (d i) bs da db (no i hi)
    have v := crossing hb (inside j hj).1 (inside i hi).1 hb' ha eb ea neq
      s (d i) bs db da (no i hi)
    have z := unique _ (spec i hi) (nz i hi) _ u _ v (by abel)
    exact (neq (sub_eq_zero.mp (add_left_cancel (z.trans (add_zero _).symm)))).elim
  have bound : (M.E \ B).ncard ≤ (baseWeights M w \ {s}).ncard :=
    ncard_le_ncard_of_injOn _ (fun i hi => ⟨spec i hi,nz i hi⟩) inject
  have ground := ncard_sdiff_add_ncard_of_subset hb.subset_ground
  have card : B.ncard = M.eRank.toNat := by rw [Set.ncard_def, hb.encard_eq_eRank]
  have total := ncard_sdiff_singleton_add_one (show s ∈ baseWeights M w from ⟨_,hb,bs⟩)
  omega

theorem partial_pair {S : Set G} (stab : AddAction.stabilizer G S = ⊥)
    {u v : G} (ne : u ≠ v) (eq : u+u = v+v) : ∃ a ∈ S, (u-v)+a ∉ S := by
  by_contra! h
  have inv (a : G) : (u-v)+((u-v)+a) = a := by
    calc
      _ = (u+u) - (v+v) + a := by abel
      _ = a := by rw [eq,sub_self,zero_add]
  have per : u-v ∈ AddAction.stabilizer G S := by
    apply AddAction.mem_stabilizer_iff.mpr
    apply Subset.antisymm
    · exact Set.vadd_set_subset_iff.mpr h
    · intro a ha
      have step : (u-v)+((u-v)+a) ∈ (u-v) +ᵥ S := Set.vadd_mem_vadd_set (h a ha)
      rwa [inv] at step
  rw [stab] at per
  exact ne (sub_eq_zero.mp (show u-v = 0 from per))

theorem main : H1 → H2 → OMA.R_opg_bases_of_many_weights_R1_H2_R2.H2 := by
  intro torsion ordinary α G _ _ _ M w nc hfib stab rank co nonuniform
  classical
  let S := baseWeights M w
  have hpos : 0 < M.E.ncard := by omega
  obtain ⟨e,_⟩ := (Set.ncard_pos (Set.toFinite _)).mp hpos
  let _ : Nonempty α := ⟨e⟩
  by_contra! fail
  have mid (s : G) (hs : s ∈ S) :
      ∃ t ∈ S, t ≠ s ∧ ∃ u ∈ S, ∃ v ∈ S, u+v = t+t ∧ u ≠ t := by
    obtain ⟨B,hb,bs⟩ := hs
    by_contra! rigid_case
    have := rigid hb hfib s bs rigid_case
    unfold S at *
    omega
  have three : 3 ≤ S.ncard := by
    by_cases dbl : ∀ u ∈ S, ∀ v ∈ S, u+u = v+v → u = v
    · obtain ⟨B,hb⟩ := M.exists_isBase
      obtain ⟨t,ht,_,u,hu,v,hv,add,diff⟩ := mid _ ⟨B,hb,rfl⟩
      have uv : u ≠ v := by
        intro h
        rw [← h] at add
        exact diff (dbl u hu t ht add)
      have tv : t ≠ v := by
        intro h
        rw [← h] at add
        exact diff (add_right_cancel add)
      have bound := ncard_le_ncard (show ({u,t,v} : Set G) ⊆ S from
        insert_subset_iff.mpr ⟨hu,insert_subset_iff.mpr ⟨ht,singleton_subset_iff.mpr hv⟩⟩)
      simpa [ncard_insert_of_notMem,diff,uv,tv] using bound
    · push Not at dbl
      obtain ⟨u,hu,v,hv,eq,ne⟩ := dbl
      obtain ⟨a,ha,miss⟩ := partial_pair stab ne eq
      have av : a ≠ v := fun h => miss (by rw [h,sub_add_cancel]; exact hu)
      have au : a ≠ u := by
        intro h
        apply miss
        rw [h,show (u-v)+u = v by
          calc
            _ = (u+u)-v := by abel
            _ = v := by rw [eq,add_sub_cancel_right]]
        exact hv
      have bound := ncard_le_ncard (show ({a,u,v} : Set G) ⊆ S from
        insert_subset_iff.mpr ⟨ha,insert_subset_iff.mpr ⟨hu,singleton_subset_iff.mpr hv⟩⟩)
      simpa [ncard_insert_of_notMem,au,av,ne] using bound
  have large : M.eRank.toNat + 3 ≤ M.E.ncard := by unfold S at three; omega
  by_cases dbl : ∀ u ∈ S, ∀ v ∈ S, u+u = v+v → u = v
  · have ans := ordinary α G M w nc hfib stab rank large nonuniform dbl
    apply (not_le_of_gt fail) (ans ?_)
    intro s hs
    obtain ⟨t,ht,ne,u,hu,v,hv,add,diff⟩ := mid s hs
    refine ⟨t,ht,ne,u,hu,v,hv,?_,add⟩
    intro h
    rw [← h] at add
    exact diff (dbl u hu t ht add)
  · push Not at dbl
    obtain ⟨u,hu,v,hv,eq,ne⟩ := dbl
    exact (not_le_of_gt fail) (torsion α G M w nc hfib stab rank large nonuniform
      ⟨u,hu,v,hv,ne,eq,partial_pair stab ne eq⟩)

end OMA.R_opg_bases_of_many_weights_R1_H2_R2_H2_R1
