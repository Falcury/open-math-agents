import OMAReductions.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1

-- Reduction opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1.H2.R2 of step opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1.H2
-- Credit: @Falcury

namespace OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2

/-!
A local parity formulation. Mark each edge with two natural numbers, using
zero precisely on the prescribed subgraph. At every vertex, each label must
occur evenly. The two inputs ask only for these local constraints, with
tree and cyclic residual graphs handled separately.

In a cubic graph this forces a triangle of distinct label pairs at every
vertex. Thus the cycles obtained from the two labels of an edge cannot
coincide, even though no global uniqueness or connectivity conditions
are imposed on the labels.
-/

open OMA.S_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs
variable {V : Type} {G : SimpleGraph V}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f41304017133fccde6b8f5259c02a82e423942b5/reductions/opg-cycle-double-covers-containing-predefined-2-regular-subgraphs.R1.H2.R3.lean (via LTS Wiki)
-- Reuse sat_sub and sat_eq and adapt the component argument to arbitrary labels.
/-- Two connected subgraphs whose neighbourhoods are saturated in the same graph `H` and
which share a vertex have the same vertices. -/
private theorem sat_sub {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K.verts ⊆ K'.verts := by
  intro x hx
  obtain ⟨⟨hpre⟩, _⟩ := SimpleGraph.Subgraph.connected_iff.mp hK
  obtain ⟨p⟩ := hpre ⟨u, hu⟩ ⟨x, hx⟩
  have key : ∀ (a b : K.verts) (_ : K.coe.Walk a b), a.1 ∈ K'.verts → b.1 ∈ K'.verts := by
    intro a b p
    induction p with
    | nil => exact id
    | cons h _ ih =>
      intro ha
      apply ih
      have h1 : H.Adj _ _ := (hsK _ (Subtype.prop _) _).mp h
      exact K'.edge_vert ((hsK' _ ha _).mpr h1).symm
  exact key _ _ p hu'

private theorem sat_eq {H : SimpleGraph V} {K K' : G.Subgraph} (hK : K.Connected)
    (hK' : K'.Connected) (hsK : ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ H.Adj x y)
    (hsK' : ∀ x ∈ K'.verts, ∀ y, K'.Adj x y ↔ H.Adj x y) {u : V} (hu : u ∈ K.verts)
    (hu' : u ∈ K'.verts) : K = K' := by
  have hv : K.verts = K'.verts :=
    Set.Subset.antisymm (sat_sub hK hsK hsK' hu hu') (sat_sub hK' hsK' hsK hu' hu)
  refine SimpleGraph.Subgraph.ext hv ?_
  funext x y
  apply propext
  by_cases hx : x ∈ K.verts
  · rw [hsK x hx, hsK' x (hv ▸ hx)]
  · have hx' : x ∉ K'.verts := hv ▸ hx
    exact iff_of_false (fun h => hx (K.edge_vert h)) (fun h => hx' (K'.edge_vert h))

private theorem assemble [Fintype V] [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 3)
    (S : G.Subgraph) (hS : IsTwoRegular S)
    (c : Sym2 V → Set ℕ) (pair : ∀ e ∈ G.edgeSet, (c e).ncard = 2)
    (zero : ∀ e, 0 ∈ c e ↔ e ∈ S.edgeSet)
    (parity : ∀ u i, Even {v | G.Adj u v ∧ i ∈ c s(u,v)}.ncard) :
    ∃ 𝒞 : Set G.Subgraph, (∀ C ∈ 𝒞, IsCycleSubgraph C) ∧
      (∀ e ∈ G.edgeSet, {C ∈ 𝒞 | e ∈ C.edgeSet}.ncard = 2) ∧
      ∀ C : G.Subgraph, C ≤ S → IsCycleSubgraph C → C ∈ 𝒞 := by
  classical
  let X (r : ℕ) : SimpleGraph V := {
    Adj := fun u v => G.Adj u v ∧ r ∈ c s(u,v)
    symm := ⟨fun u v h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
    loopless := ⟨fun u h => G.loopless.irrefl u h.1⟩ }
  let comp (r : ℕ) (u : V) : G.Subgraph := {
    verts := {x | (X r).Reachable u x}
    Adj := fun x y => (X r).Adj x y ∧ (X r).Reachable u x
    adj_sub := fun h => h.1.1
    edge_vert := fun h => h.2
    symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.trans h.1.reachable⟩⟩ }
  have deg (u : V) : (G.neighborSet u).ncard = 3 := by
    rw [← Set.fintypeCard_eq_ncard, G.card_neighborSet_eq_degree, hreg u]
  have count (r : ℕ) (x : V) (hne : ((X r).neighborSet x).Nonempty) :
      ((X r).neighborSet x).ncard = 2 := by
    have le : ((X r).neighborSet x).ncard ≤ (G.neighborSet x).ncard :=
      Set.ncard_le_ncard (fun _ h => h.1)
    rw [deg] at le
    have pos := (Set.ncard_pos (Set.toFinite _)).mpr hne
    obtain ⟨m, hm⟩ : Even ((X r).neighborSet x).ncard := parity x r
    omega
  have comp_connected (r : ℕ) (u : V) : (comp r u).Connected := by
    have hu : u ∈ (comp r u).verts := SimpleGraph.Reachable.refl u
    have key : ∀ (a b : V) (p : (X r).Walk a b) (ha : a ∈ (comp r u).verts),
        (comp r u).coe.Reachable ⟨a, ha⟩ ⟨b, (show (X r).Reachable u b from
          ha.trans p.reachable)⟩ := by
      intro a b p
      induction p with
      | nil => intro ha; exact SimpleGraph.Reachable.refl _
      | cons h p ih =>
        intro ha
        have ha' : _ ∈ (comp r u).verts :=
          (show (X r).Reachable u _ from ha.trans h.reachable)
        have hstep : (comp r u).coe.Adj ⟨_, ha⟩ ⟨_, ha'⟩ := ⟨h, ha⟩
        exact hstep.reachable.trans (ih ha')
    rw [SimpleGraph.Subgraph.connected_iff]
    refine ⟨?_, ⟨u, hu⟩⟩
    have hpre : (comp r u).coe.Preconnected := by
      intro x y
      obtain ⟨p⟩ := x.2
      obtain ⟨q⟩ := y.2
      exact (key u x.1 p hu).symm.trans (key u y.1 q hu)
    exact ⟨hpre⟩
  let 𝒞 : Set G.Subgraph := {K | IsCycleSubgraph K ∧
    ∃ r, ∀ x ∈ K.verts, ∀ y, K.Adj x y ↔ (X r).Adj x y}
  have hcomp : ∀ r u v, (X r).Adj u v → comp r u ∈ 𝒞 := by
    intro r u v huv
    refine ⟨⟨comp_connected r u, ?_⟩, r, fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩⟩
    intro x hx
    have hn : (comp r u).neighborSet x = {z | (X r).Adj x z} := by
      ext z
      exact ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩
    rw [hn]
    apply count r x
    by_cases hxu : x = u
    · subst hxu
      exact ⟨v, huv⟩
    · obtain ⟨p⟩ := (show (X r).Reachable u x from hx).symm
      cases p with
      | nil => exact absurd rfl hxu
      | cons h _ => exact ⟨_, h⟩
  refine ⟨𝒞, fun C hC => hC.1, ?_, ?_⟩
  · intro e he
    induction e using Sym2.ind with
    | h u v =>
    have huv : G.Adj u v := he
    obtain ⟨p, q, hpq, hpqset⟩ := Set.ncard_eq_two.mp (pair _ he)
    have hall : ∀ r, r ∈ c s(u,v) → r = p ∨ r = q := by
      intro r hr
      simpa [hpqset] using hr
    have hXp : (X p).Adj u v := ⟨huv, by simp [hpqset]⟩
    have hXq : (X q).Adj u v := ⟨huv, by simp [hpqset]⟩
    have hKp := hcomp p u v hXp
    have hKq := hcomp q u v hXq
    have hne : comp p u ≠ comp q u := by
      intro heq
      have same (w : V) : (X p).Adj u w ↔ (X q).Adj u w := by
        have atRoot (i : ℕ) : (X i).Adj u w ↔ (comp i u).Adj u w :=
          ⟨fun h => ⟨h, SimpleGraph.Reachable.refl u⟩, fun h => h.1⟩
        rw [atRoot p, atRoot q, heq]
      have cp := count p u ⟨v,hXp⟩
      have sub : G.neighborSet u ⊆ (X p).neighborSet u := by
        intro z hz
        by_contra hn
        obtain ⟨a,b,_,hab⟩ := Set.ncard_eq_two.mp (pair s(u,z) hz)
        have az : (X a).Adj u z := ⟨hz, by simp [hab]⟩
        have ca := count a u ⟨z,az⟩
        have dis : Disjoint ((X p).neighborSet u) ((X a).neighborSet u) := by
          apply Set.disjoint_left.mpr
          intro w hw hwa
          have pw : (X p).Adj u w := hw
          have qw := (same w).mp pw
          have eq : ({p,q} : Set ℕ) = c s(u,w) := by
            refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero ?_)
            · simp [Set.insert_subset_iff, pw.2, qw.2]
            · rw [pair _ pw.1, Set.ncard_pair hpq]
            · rw [pair _ pw.1]; decide
          have am : a ∈ c s(u,w) := (show (X a).Adj u w from hwa).2
          rw [← eq, Set.mem_insert_iff, Set.mem_singleton_iff] at am
          rcases am with rfl | rfl
          · exact hn az
          · exact hn ((same z).mpr az)
        have le : ((X p).neighborSet u ∪ (X a).neighborSet u).ncard ≤
            (G.neighborSet u).ncard := Set.ncard_le_ncard
              (Set.union_subset (fun _ h => h.1) (fun _ h => h.1))
        rw [Set.ncard_union_eq dis, ca, cp, deg] at le
        omega
      have le := Set.ncard_le_ncard sub
      rw [deg, cp] at le
      omega
    have hset : {C ∈ 𝒞 | s(u, v) ∈ C.edgeSet} = {comp p u, comp q u} := by
      ext K
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨⟨hKc, r, hr⟩, hK⟩
        have hKuv : K.Adj u v := hK
        have huK : u ∈ K.verts := K.edge_vert hKuv
        have hXr : (X r).Adj u v := (hr u huK v).mp hKuv
        rcases hall r hXr.2 with h | h
        · left
          subst h
          exact sat_eq hKc.1 (comp_connected _ u) hr
            (fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) huK (SimpleGraph.Reachable.refl u)
        · right
          subst h
          exact sat_eq hKc.1 (comp_connected _ u) hr
            (fun x hx y => ⟨fun h => h.1, fun h => ⟨h, hx⟩⟩) huK (SimpleGraph.Reachable.refl u)
      · rintro (rfl | rfl)
        · exact ⟨hKp, ⟨hXp, SimpleGraph.Reachable.refl u⟩⟩
        · exact ⟨hKq, ⟨hXq, SimpleGraph.Reachable.refl u⟩⟩
    rw [hset, Set.ncard_pair hne]
  · intro C hCS hC
    refine ⟨hC, 0, ?_⟩
    intro x hx y
    show C.Adj x y ↔ G.Adj x y ∧ 0 ∈ c s(x, y)
    rw [zero]
    constructor
    · intro h
      exact ⟨C.adj_sub h, hCS.2 h⟩
    · rintro ⟨_, hxy⟩
      have hsub : C.neighborSet x ⊆ S.neighborSet x := fun _ h => hCS.2 h
      have heq : C.neighborSet x = S.neighborSet x :=
        Set.eq_of_subset_of_ncard_le hsub (by rw [hS x (hCS.1 hx), hC.2 x hx])
      have hy : y ∈ S.neighborSet x := hxy
      rw [← heq] at hy
      exact hy

/-- Tree complement. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → IsKConnected G 2 →
    G.IsRegularOfDegree 3 → ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
    (G.deleteEdges S.edgeSet).Connected → (G.deleteEdges S.edgeSet).IsAcyclic →
    ∃ c : Sym2 V → Set ℕ, (∀ e ∈ G.edgeSet, (c e).ncard = 2) ∧
      (∀ e, 0 ∈ c e ↔ e ∈ S.edgeSet) ∧
      ∀ u i, Even {v | G.Adj u v ∧ i ∈ c s(u,v)}.ncard

/-- Complement with a cycle. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj],
    6 ≤ Fintype.card V → Even (Fintype.card V) → IsKConnected G 2 →
    G.IsRegularOfDegree 3 → ∀ S : G.Subgraph, S.edgeSet.Nonempty → IsTwoRegular S →
    (G.deleteEdges S.edgeSet).Connected → ¬ (G.deleteEdges S.edgeSet).IsAcyclic →
    ∃ c : Sym2 V → Set ℕ, (∀ e ∈ G.edgeSet, (c e).ncard = 2) ∧
      (∀ e, 0 ∈ c e ↔ e ∈ S.edgeSet) ∧
      ∀ u i, Even {v | G.Adj u v ∧ i ∈ c s(u,v)}.ncard

theorem main : H1 → H2 →
    OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1.H2 := by
  intro tree cyclic V _ G _ h6 hev conn reg S ne two del
  by_cases h : (G.deleteEdges S.edgeSet).IsAcyclic
  · obtain ⟨c, pair, zero, par⟩ := tree V G h6 hev conn reg S ne two del h
    exact assemble reg S two c pair zero par
  · obtain ⟨c, pair, zero, par⟩ := cyclic V G h6 hev conn reg S ne two del h
    exact assemble reg S two c pair zero par

end OMA.R_opg_cycle_double_covers_containing_predefined_2_regular_subgraphs_R1_H2_R2
