import OMAReductions.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3

-- Reduction LinearArboricityConjecture.linear_arboricity_conjecture.R3.H2.R2 of step LinearArboricityConjecture.linear_arboricity_conjecture.R3.H2
-- Credit: @Falcury

namespace OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R2

open LinearArboricityConjecture SimpleGraph

private theorem closedWalk {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (step : ∀ a b, G.Adj a b → P a → P b)
    {x y : V} (h : G.Reachable x y) : P x → P y := by
  obtain ⟨p⟩ := h
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hx => ih (step _ _ h hx)

private theorem addStar {V : Type} [Fintype V] (F : SimpleGraph V) (v : V)
    (hf : F.IsAcyclic) (hv : F.neighborSet v = ∅) (S : Set V)
    (hne : v ∉ S) (hin : Set.InjOn F.connectedComponentMk S) :
    (F ⊔ fromRel (fun x y => x = v ∧ y ∈ S)).IsAcyclic := by
  classical
  induction S, Set.toFinite S using Set.Finite.induction_on with
  | empty =>
    have he : fromRel (fun x y : V => x = v ∧ y ∈ (∅ : Set V)) = ⊥ := by ext; simp
    simpa only [he, sup_bot_eq] using hf
  | @insert x T hx _ ih =>
    have hsub : T ⊆ insert x T := Set.subset_insert _ _
    have hvx : v ≠ x := fun e => hne (e.symm ▸ Set.mem_insert _ _)
    have hnv : ¬ F.Reachable v x := not_reachable_of_neighborSet_left_eq_empty hvx hv
    have hnt (y) (hy : y ∈ T) : ¬ F.Reachable y x := by
      intro h
      have e := hin (hsub hy) (Set.mem_insert x T) (ConnectedComponent.sound h)
      exact hx (e ▸ hy)
    let K := F ⊔ fromRel (fun a b => a = v ∧ b ∈ T)
    have hstep : ∀ a b, K.Adj a b → ¬ F.Reachable a x → ¬ F.Reachable b x := by
      intro a b hab ha hb
      rcases hab with hab | ⟨_,(⟨_,hb'⟩|⟨hb',_⟩)⟩
      · exact ha (hab.reachable.trans hb)
      · exact hnt b hb' hb
      · exact hnv (hb' ▸ hb)
    have hnr : ¬ K.Reachable v x := fun h =>
      closedWalk (fun z => ¬ F.Reachable z x) hstep h hnv Reachable.rfl
    have he : F ⊔ fromRel (fun a b => a = v ∧ b ∈ insert x T) = K ⊔ edge v x := by
      ext a b
      simp only [K, sup_adj, fromRel_adj, Set.mem_insert_iff, edge_adj]
      tauto
    rw [he]
    exact (ih (fun h => hne (hsub h)) (hin.mono hsub)).sup_edge_of_not_reachable hnr

private theorem attach {V : Type} [Fintype V] (F : SimpleGraph V) (v : V) (S : Set V)
    (hf : IsLinearForest F) (hv : F.neighborSet v = ∅) (hne : v ∉ S)
    (he : S ⊆ {x | (F.neighborSet x).ncard ≤ 1}) (hs : S.ncard ≤ 2)
    (hin : Set.InjOn F.connectedComponentMk S) :
    IsLinearForest (F ⊔ fromRel (fun x y => x = v ∧ y ∈ S)) := by
  refine ⟨addStar F v hf.1 hv S hne hin, ?_⟩
  intro x
  rw [neighborSet_sup]
  by_cases hx : x = v
  · subst x
    rw [hv, Set.empty_union]
    apply le_trans _ hs
    refine Set.ncard_le_ncard ?_
    intro y hy
    rcases hy with ⟨hne', (⟨_,hy⟩|⟨e,_⟩)⟩
    · exact hy
    · exact (hne' e.symm).elim
  by_cases hxS : x ∈ S
  · have hsub : (fromRel (fun a b => a = v ∧ b ∈ S)).neighborSet x ⊆ {v} := by
      intro y hy
      rcases hy with ⟨_, (⟨e,_⟩|⟨e,_⟩)⟩
      · exact (hx e).elim
      · exact e
    have hb := (Set.ncard_le_ncard hsub).trans_eq (Set.ncard_singleton v)
    exact (Set.ncard_union_le _ _).trans (Nat.add_le_add (he hxS) hb)
  · have hempty : (fromRel (fun a b => a = v ∧ b ∈ S)).neighborSet x = ∅ := by
      ext y
      simp [mem_neighborSet, hx, hxS]
    rw [hempty, Set.union_empty]
    exact hf.2 x

-- A minimal obstruction cannot have an element whose removal lowers any rank.
private theorem rankTest {V : Type} [Fintype V] {k : ℕ} (N : Set V)
    (b : Fin k → Set V → ℕ)
    (mono : ∀ i S T, S ⊆ T → b i S ≤ b i T)
    (raw : ∀ S ⊆ N, S.ncard ≤ ∑ i, b i S)
    (test : ∀ S ⊆ N, (∃ i, 2 < b i S) →
      (∀ x ∈ S, ∀ i, min 2 (b i (S \ {x})) = min 2 (b i S)) →
      S.ncard ≤ ∑ i, min 2 (b i S)) :
    ∀ S ⊆ N, S.ncard ≤ ∑ i, min 2 (b i S) := by
  classical
  intro S
  induction S using (measure fun s : Set V => s.ncard).wf.induction with
  | h S ih =>
    intro hS
    by_cases h : ∃ i, 2 < b i S
    · by_contra hb
      apply hb
      apply test S hS h
      intro x hx i
      let T := S \ {x}
      have ht : T.ncard + 1 = S.ncard := Set.ncard_sdiff_singleton_add_one hx
      have hi := ih T (show T.ncard < S.ncard by omega) (Set.sdiff_subset.trans hS)
      have hm (j : Fin k) : min 2 (b j T) ≤ min 2 (b j S) :=
        min_le_min le_rfl (mono j T S Set.sdiff_subset)
      have he : (∑ j, min 2 (b j T)) = ∑ j, min 2 (b j S) :=
        le_antisymm (Finset.sum_le_sum fun j _ => hm j) (by omega)
      exact (Finset.sum_eq_sum_iff_of_le fun j _ => hm j).mp he i (Finset.mem_univ _)
    · push Not at h
      simpa only [min_eq_right (h _)] using raw S hS

private theorem restore {V : Type} [Fintype V] {k : ℕ} (G : SimpleGraph V) (v : V)
    (D : Fin k → SimpleGraph V)
    (hf : ∀ i, IsLinearForest (D i) ∧ D i ≤ G \ starGraph v)
    (hd : ∀ x y, (G \ starGraph v).Adj x y ↔ ∃! i, (D i).Adj x y)
    (a : V → Fin k)
    (ha : ∀ i, IsLinearForest (D i ⊔ fromRel (fun x y => x = v ∧ G.Adj v y ∧ a y = i))) :
    HasLinearForestDecomposition G k := by
  classical
  refine ⟨fun i => D i ⊔ fromRel (fun x y => x = v ∧ G.Adj v y ∧ a y = i),
    fun i => ⟨ha i, sup_le ((hf i).2.trans sdiff_le) ?_⟩, ?_⟩
  · intro x y he
    rcases (fromRel_adj _ _ _).mp he with ⟨_, (⟨rfl, h, _⟩ | ⟨rfl, h, _⟩)⟩
    · exact h
    · exact h.symm
  · intro x y
    have away (i : Fin k) (h : (D i).Adj x y) : x ≠ v ∧ y ≠ v := by
      have hn := (sdiff_adj _ _ _ _).mp ((hf i).2 h)
      have hxy := h.ne
      rw [starGraph_adj] at hn
      tauto
    simp only [sup_adj, fromRel_adj]
    by_cases hx : x = v
    · subst x
      have hh (i : Fin k) : ¬ (D i).Adj v y := fun h => (away i h).1 rfl
      constructor
      · intro h
        exact ⟨a y, Or.inr ⟨h.ne, Or.inl ⟨rfl,h,rfl⟩⟩, by
          intro j hj
          rcases hj with h' | ⟨hne, (⟨_,_,e⟩|⟨e,_,_⟩)⟩
          · exact (hh _ h').elim
          · exact e.symm
          · exact (hne e.symm).elim⟩
      · rintro ⟨i, h | ⟨hne, (⟨_,h,_⟩|⟨e,_,_⟩)⟩, _⟩
        · exact (hh _ h).elim
        · exact h
        · exact (hne e.symm).elim
    by_cases hy : y = v
    · subst y
      have hh (i : Fin k) : ¬ (D i).Adj x v := fun h => (away i h).2 rfl
      simp only [hh, false_or, hx, false_and, true_and]
      constructor
      · intro h
        exact ⟨a x, ⟨hx, h.symm, rfl⟩, fun _ hj => hj.2.2.symm⟩
      · rintro ⟨i, ⟨_,h,_⟩, _⟩
        exact h.symm
    · simpa [sdiff_adj, starGraph_adj, hx, hy] using hd x y

/-- Only the crowded, single-deletion-stable tests have to be arranged by
recolouring the smaller graph. This is the conjectural input. -/
def H1 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V),
    (∀ x, (G.neighborSet x).ncard < 2*k) →
    HasLinearForestDecomposition (G \ starGraph v) k →
    ∃ D : Fin k → SimpleGraph V,
      (∀ i, IsLinearForest (D i) ∧ D i ≤ G \ starGraph v) ∧
      (∀ x y, (G \ starGraph v).Adj x y ↔ ∃! i, (D i).Adj x y) ∧
      let b := fun (i : Fin k) (S : Set V) =>
        ((D i).connectedComponentMk '' {x ∈ S | ((D i).neighborSet x).ncard ≤ 1}).ncard
      ∀ S ⊆ G.neighborSet v, (∃ i, 2 < b i S) →
        (∀ x ∈ S, ∀ i, min 2 (b i (S \ {x})) = min 2 (b i S)) →
        S.ncard ≤ ∑ i, min 2 (b i S)

/-- Without capping, each component has at most two spare incidences and
each neighbour has at least two spare incidences after the star deletion. -/
def H2 : Prop :=
  ∀ {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ) (v : V),
    (∀ x, (G.neighborSet x).ncard < 2*k) →
    ∀ D : Fin k → SimpleGraph V,
      (∀ i, IsLinearForest (D i) ∧ D i ≤ G \ starGraph v) →
      (∀ x y, (G \ starGraph v).Adj x y ↔ ∃! i, (D i).Adj x y) →
      ∀ S ⊆ G.neighborSet v, S.ncard ≤ ∑ i,
        ((D i).connectedComponentMk '' {x ∈ S | ((D i).neighborSet x).ncard ≤ 1}).ncard

/-- Rank-two transversal for arbitrary lists and arbitrary component labels. -/
def H3 : Prop :=
  ∀ {V : Type} [Fintype V] (k : ℕ), 0 < k → ∀ (N : Set V) (E : Fin k → Set V)
    (C : Fin k → Type) (p : ∀ i, V → C i),
    (∀ S ⊆ N, S.ncard ≤ ∑ i, min 2 (p i '' (S ∩ E i)).ncard) →
    ∃ a : V → Fin k, ∀ i,
      {x ∈ N | a x = i} ⊆ E i ∧ {x ∈ N | a x = i}.ncard ≤ 2 ∧
      Set.InjOn (p i) {x ∈ N | a x = i}

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3.H2 := by
  classical
  intro repair raw allocate V _ G _ _
  let k := (G.maxDegree + 2) / 2
  have hk : 0 < k := by unfold k; omega
  suffices all : ∀ F : SimpleGraph V, F ≤ G → HasLinearForestDecomposition F k from
    Nat.sInf_le (all G le_rfl)
  intro F
  have hwf : WellFounded ((· < ·) : SimpleGraph V → SimpleGraph V → Prop) := wellFounded_lt
  induction F using hwf.induction with
  | h F ih =>
    intro hFG
    by_cases h : F = ⊥
    · subst F
      exact ⟨fun _ => ⊥, fun _ => ⟨isLinearForest_bot, le_rfl⟩, by simp⟩
    obtain ⟨v,u,hu⟩ := ne_bot_iff_exists_adj.mp h
    have hlt : F \ starGraph v < F := by
      refine lt_of_le_of_ne sdiff_le ?_
      intro he
      have hh : (F \ starGraph v).Adj v u := he.symm ▸ hu
      exact hh.2 (starGraph_adj.mpr ⟨hu.ne, Or.inl rfl⟩)
    have hdeg (x : V) : (F.neighborSet x).ncard < 2*k := by
      have hsub : F.neighborSet x ⊆ G.neighborSet x := fun _ h => hFG h
      have hl := Set.ncard_le_ncard hsub
      rw [← Set.fintypeCard_eq_ncard (s := G.neighborSet x), G.card_neighborSet_eq_degree] at hl
      have := G.degree_le_maxDegree x
      unfold k
      omega
    obtain ⟨D,hf,hd,ht⟩ := repair F k v hdeg (ih _ hlt (sdiff_le.trans hFG))
    let E := fun i : Fin k => {x | ((D i).neighborSet x).ncard ≤ 1}
    let p := fun i : Fin k => (D i).connectedComponentMk
    let b := fun (i : Fin k) (S : Set V) => (p i '' (S ∩ E i)).ncard
    have hm (i : Fin k) (S T : Set V) (h : S ⊆ T) : b i S ≤ b i T :=
      Set.ncard_le_ncard (Set.image_mono (fun _ hx => ⟨h hx.1, hx.2⟩))
    obtain ⟨a,ha⟩ := allocate k hk (F.neighborSet v) E (fun i => (D i).ConnectedComponent) p
      (rankTest _ b hm (raw F k v hdeg D hf hd) ht)
    apply restore F v D hf hd a
    intro i
    have hv : (D i).neighborSet v = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro x hx
      have hh := (hf i).2 (show (D i).Adj v x from hx)
      exact hh.2 (starGraph_adj.mpr ⟨hh.1.ne, Or.inl rfl⟩)
    exact attach (D i) v {x ∈ F.neighborSet v | a x = i} (hf i).1 hv
      (fun h => (show F.Adj v v from h.1).ne rfl) (ha i).1 (ha i).2.1 (ha i).2.2

end OMA.R_LinearArboricityConjecture_linear_arboricity_conjecture_R3_H2_R2
