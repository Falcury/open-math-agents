import OMAReductions.R_opg_triangle_packing_vs_triangle_edge_transversal_R1
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
import Mathlib.Tactic

/-! Pairing overlapping triangles gives a transversal bound in terms of the number of
triangles and the packing number. The edge-deletion argument follows board note #1080335. -/

namespace TrianglePairing

open Finset
variable {V : Type} [DecidableEq V]

def Hits (e : Sym2 V) (t : Finset V) : Prop :=
  ∃ x ∈ t, ∃ y ∈ t, x ≠ y ∧ e = s(x,y)

def PackingBound (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ T : Finset (Finset V), (∀ t ∈ T, G.IsNClique 3 t) →
    (∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1) → T.card ≤ k

omit [DecidableEq V] in
private theorem one_edge (G : SimpleGraph V) {t : Finset V} (ht : G.IsNClique 3 t) :
    ∃ e, Hits e t := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp (show 1 < t.card by rw [ht.card_eq]; decide)
  exact ⟨s(x,y),x,hx,y,hy,hxy,rfl⟩

private theorem covers_family (G : SimpleGraph V) (k : ℕ) (bound : PackingBound G k)
    (T : Finset (Finset V)) (tri : ∀ t ∈ T, G.IsNClique 3 t) :
    ∃ S : Finset (Sym2 V), 2 * S.card ≤ T.card + k ∧
      ∀ t ∈ T, ∃ e ∈ S, Hits e t := by
  classical
  induction T using Finset.strongInductionOn with
  | _ T ih =>
    by_cases sep : ∀ t ∈ T, ∀ u ∈ T, t ≠ u → (t ∩ u).card ≤ 1
    · have pick (t : T) : ∃ e, Hits e t.val := one_edge G (tri t t.property)
      let f (t : T) := (pick t).choose
      refine ⟨T.attach.image f, ?_, ?_⟩
      · have hsize : (T.attach.image f).card ≤ T.card := by
          simpa using (Finset.card_image_le : (T.attach.image f).card ≤ T.attach.card)
        have := bound T tri sep
        omega
      · intro t ht
        exact ⟨f ⟨t,ht⟩, Finset.mem_image_of_mem f (Finset.mem_attach _ _), (pick ⟨t,ht⟩).choose_spec⟩
    · push Not at sep
      obtain ⟨t, ht, u, hu, htu, hoverlap⟩ := sep
      obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hoverlap
      let R := (T.erase t).erase u
      have sub : R ⊆ T := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
      have hu' : u ∈ T.erase t := Finset.mem_erase.mpr ⟨htu.symm, hu⟩
      have hcount : R.card + 2 = T.card := by
        have h₁ := Finset.card_erase_add_one ht
        have h₂ := Finset.card_erase_add_one hu'
        dsimp [R]
        omega
      have proper : R ⊂ T := Finset.ssubset_iff_subset_ne.mpr ⟨sub, fun eq => by
        have := congrArg Finset.card eq
        omega⟩
      obtain ⟨S,hS,covers⟩ := ih R proper (fun v hv => tri v (sub hv))
      refine ⟨insert s(x,y) S, ?_, ?_⟩
      · have := Finset.card_insert_le s(x,y) S
        omega
      · intro v hv
        by_cases vt : v = t
        · subst v
          exact ⟨s(x,y), Finset.mem_insert_self ..,x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,hxy,rfl⟩
        by_cases vu : v = u
        · subst v
          exact ⟨s(x,y), Finset.mem_insert_self ..,x,(mem_inter.mp hx).2,y,(mem_inter.mp hy).2,hxy,rfl⟩
        obtain ⟨e,he,hits⟩ := covers v (mem_erase.mpr ⟨vu,mem_erase.mpr ⟨vt,hv⟩⟩)
        exact ⟨e,mem_insert_of_mem he,hits⟩

omit [DecidableEq V] in
private theorem free_of_cover (G : SimpleGraph V) (S : Finset (Sym2 V))
    (cover : ∀ t, G.IsNClique 3 t → ∃ e ∈ S, Hits e t) :
    (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  intro t ht
  have original : G.IsNClique 3 t := ⟨fun _ hx _ hy hxy =>
    (SimpleGraph.deleteEdges_adj.mp (ht.1 hx hy hxy)).1, ht.2⟩
  obtain ⟨e,he,x,hx,y,hy,hxy,rfl⟩ := cover t original
  exact (SimpleGraph.deleteEdges_adj.mp (ht.1 hx hy hxy)).2 he

variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Every graph with t triangles and packing number at most k admits a transversal
of at most floor((t+k)/2) edges. -/
theorem triangle_count_bound (k : ℕ) (bound : PackingBound G k) :
    ∃ S : Finset (Sym2 V), 2 * S.card ≤ (G.cliqueFinset 3).card + k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  obtain ⟨S,hS,cover⟩ := covers_family G k bound (G.cliqueFinset 3)
    (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.mp ht)
  refine ⟨S,hS,?_⟩
  exact free_of_cover G S (fun t ht => cover t (SimpleGraph.mem_cliqueFinset_iff.mpr ht))

/-- Tuza's inequality holds whenever the total triangle count is at most 3k+1. -/
theorem tuza_of_triangle_count (k : ℕ) (bound : PackingBound G k)
    (count : (G.cliqueFinset 3).card ≤ 3*k+1) :
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  obtain ⟨S,hS,hfree⟩ := triangle_count_bound G k bound
  exact ⟨S, by omega, hfree⟩


/-- Three triangle packings whose union contains all triangles certify Tuza's bound. -/
theorem tuza_of_three_packings (k : ℕ) (bound : PackingBound G k)
    (A B C : Finset (Finset V)) (cover : G.cliqueFinset 3 ⊆ A ∪ B ∪ C)
    (packed : ∀ D ∈ ({A,B,C} : Finset (Finset (Finset V))),
      (∀ t ∈ D, G.IsNClique 3 t) ∧ (∀ t ∈ D, ∀ u ∈ D, t ≠ u → (t ∩ u).card ≤ 1)) :
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  apply tuza_of_triangle_count G k bound
  have cap (D : Finset (Finset V)) (h : D ∈ ({A,B,C} : Finset (Finset (Finset V)))) :=
    bound D (packed D h).1 (packed D h).2
  have ha := cap A (by simp)
  have hb := cap B (by simp)
  have hc := cap C (by simp)
  have eq := Finset.card_le_card cover
  have h₁ := Finset.card_union_le A B
  have h₂ := Finset.card_union_le (A ∪ B) C
  omega

end TrianglePairing

namespace TrianglePairing

open Finset
section Cut
variable {α : Type*} [DecidableEq α] (R : α → α → Prop) [DecidableRel R]

private def crossing (A B : Finset α) : ℕ := ∑ x ∈ A, (B.filter (R x)).card

omit [DecidableEq α] in
private theorem crossing_comm (sym : ∀ {a b}, R a b → R b a) (A B : Finset α) :
    crossing R A B = crossing R B A := by
  unfold crossing
  calc
    _ = ∑ b ∈ B, (A.filter (fun a => R a b)).card :=
      Finset.sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow R
    _ = _ := by
      apply Finset.sum_congr rfl
      intro b _
      congr 1
      exact Finset.filter_congr (fun _ _ => ⟨fun h => sym h, fun h => sym h⟩)

private theorem side_bound (sym : ∀ {a b}, R a b → R b a) (irr : ∀ x, ¬ R x x)
    (T A B : Finset α) (apart : Disjoint A B) (whole : A ∪ B = T)
    (optimal : ∀ X Y : Finset α, Disjoint X Y → X ∪ Y = T → crossing R X Y ≤ crossing R A B)
    (degree : ∀ x ∈ T, (T.filter (R x)).card ≤ 3) :
    ∀ x ∈ A, (A.filter (R x)).card ≤ 1 := by
  intro x hx
  have outside : x ∉ B := fun hb => Finset.disjoint_left.mp apart hx hb
  have smaller : Disjoint (A.erase x) (insert x B) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hzb
    rcases Finset.mem_insert.mp hzb with eq | hz'
    · exact (mem_erase.mp hz).1 eq
    · exact Finset.disjoint_left.mp apart (mem_of_mem_erase hz) hz'
  have all : A.erase x ∪ insert x B = T := by
    rw [← whole]
    ext z
    by_cases h : z = x <;> simp [h, hx]
  have opt := optimal _ _ smaller all
  have old : crossing R A B = (B.filter (R x)).card + crossing R (A.erase x) B := by
    conv_lhs => rw [← Finset.insert_erase hx]
    exact Finset.sum_insert (by simp)
  have change : crossing R (A.erase x) (insert x B) =
      (A.filter (R x)).card + crossing R (A.erase x) B := by
    rw [crossing_comm R sym (A.erase x) (insert x B), crossing,
      Finset.sum_insert outside]
    have same : (A.erase x).filter (R x) = A.filter (R x) := by
      ext z
      by_cases eq : z = x <;> simp [eq, irr x]
    rw [same]
    congr 1
    exact crossing_comm R sym B (A.erase x)
  have unionCount : (T.filter (R x)).card = (A.filter (R x)).card + (B.filter (R x)).card := by
    rw [← whole, Finset.filter_union, Finset.card_union_of_disjoint]
    exact apart.mono (Finset.filter_subset ..) (Finset.filter_subset ..)
  have cap := degree x (whole ▸ mem_union_left _ hx)
  omega

/-- A maximum cut of a subcubic graph gives two parts of induced maximum degree one. -/
theorem subcubic_partition (sym : ∀ {a b}, R a b → R b a) (irr : ∀ x, ¬ R x x) (T : Finset α)
    (degree : ∀ x ∈ T, (T.filter (R x)).card ≤ 3) :
    ∃ A B : Finset α, A ∪ B = T ∧ (∀ x ∈ A, (A.filter (R x)).card ≤ 1) ∧
      (∀ x ∈ B, (B.filter (R x)).card ≤ 1) := by
  classical
  let choices := (T.powerset ×ˢ T.powerset).filter
    (fun p : Finset α × Finset α => Disjoint p.1 p.2 ∧ p.1 ∪ p.2 = T)
  have eligible (A B : Finset α) (apart : Disjoint A B) (whole : A ∪ B = T) :
      (A,B) ∈ choices := by
    have left : A ⊆ T := whole ▸ Finset.subset_union_left
    have right : B ⊆ T := whole ▸ Finset.subset_union_right
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_powerset.mpr left,mem_powerset.mpr right⟩,apart,whole⟩
  have nonempty : choices.Nonempty := ⟨(∅,T), eligible _ _ (by simp) (by simp)⟩
  obtain ⟨⟨A,B⟩, hmem, hmax⟩ := Finset.exists_max_image choices
    (fun p => crossing R p.1 p.2) nonempty
  have ⟨apart,whole⟩ := (mem_filter.mp hmem).2
  have opt (X Y : Finset α) (h : Disjoint X Y) (u : X ∪ Y = T) :=
    hmax (X,Y) (eligible X Y h u)
  refine ⟨A,B,whole,side_bound R sym irr T A B apart whole opt degree,?_⟩
  apply side_bound R sym irr T B A apart.symm (by simpa [union_comm] using whole) _ degree
  intro X Y h u
  rw [crossing_comm R sym X Y, crossing_comm R sym B A]
  exact opt Y X h.symm (by simpa [union_comm] using u)

end Cut
end TrianglePairing

namespace TrianglePairing
open Finset
variable {V : Type} [DecidableEq V]

/-- Adjacency in the graph whose vertices are triangles and whose edges
join different triangles sharing a graph edge. -/
def overlap (t u : Finset V) : Prop := t ≠ u ∧ 1 < (t ∩ u).card

instance (t u : Finset V) : Decidable (overlap t u) :=
  inferInstanceAs (Decidable (t ≠ u ∧ 1 < (t ∩ u).card))

private theorem overlap_sym {t u : Finset V} : overlap t u → overlap u t :=
  fun h => ⟨h.1.symm, by simpa [inter_comm] using h.2⟩

private theorem overlap_irrefl (t : Finset V) : ¬ overlap t t := fun h => h.1 rfl

private theorem shared {t u : Finset V} (h : overlap t u) : ∃ e, Hits e t ∧ Hits e u := by
  obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp h.2
  exact ⟨s(x,y),⟨x,(mem_inter.mp hx).1,y,(mem_inter.mp hy).1,hxy,rfl⟩,
    x,(mem_inter.mp hx).2,y,(mem_inter.mp hy).2,hxy,rfl⟩

private theorem matching_cover (G : SimpleGraph V) (k : ℕ) (bound : PackingBound G k)
    (T : Finset (Finset V)) (tri : ∀ t ∈ T, G.IsNClique 3 t)
    (one : ∀ t ∈ T, ∀ u ∈ T, ∀ v ∈ T, overlap t u → overlap t v → u = v) :
    ∃ S : Finset (Sym2 V), S.card ≤ k ∧ ∀ t ∈ T, ∃ e ∈ S, Hits e t := by
  classical
  let independent (Q : Finset (Finset V)) := ∀ t ∈ Q, ∀ u ∈ Q, ¬ overlap t u
  let choices := T.powerset.filter independent
  have empty : ∅ ∈ choices := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simp [independent]⟩
  obtain ⟨P,hP,hmax⟩ := Finset.exists_max_image choices Finset.card ⟨∅,empty⟩
  have hp := mem_filter.mp hP
  have sub := mem_powerset.mp hp.1
  have sep : independent P := hp.2
  have size := bound P (fun t ht => tri t (sub ht)) (fun t ht u hu ne => by
    by_contra! h
    exact sep t ht u hu ⟨ne,h⟩)
  have dominates (t : Finset V) (ht : t ∈ T) : t ∈ P ∨ ∃ u ∈ P, overlap u t := by
    by_contra! missed
    have extInd : independent (insert t P) := by
      intro a ha b hb
      rcases mem_insert.mp ha with eq | ha'
      · subst a
        rcases mem_insert.mp hb with eq | hb'
        · subst b
          exact overlap_irrefl _
        · exact fun h => missed.2 _ hb' (overlap_sym h)
      · rcases mem_insert.mp hb with eq | hb'
        · subst b
          exact missed.2 _ ha'
        · exact sep _ ha' _ hb'
    have larger := hmax (insert t P) (mem_filter.mpr
      ⟨mem_powerset.mpr (insert_subset ht sub),extInd⟩)
    rw [card_insert_of_notMem missed.1] at larger
    omega
  have pick (p : P) : ∃ e, Hits e p.val ∧ ∀ t ∈ T, overlap p.val t → Hits e t := by
    by_cases h : ∃ t ∈ T, overlap p.val t
    · obtain ⟨t,ht,hov⟩ := h
      obtain ⟨e,he,het⟩ := shared hov
      refine ⟨e,he,?_⟩
      intro u hu ho
      exact one p (sub p.property) t ht u hu hov ho ▸ het
    · obtain ⟨e,he⟩ := one_edge G (tri p (sub p.property))
      exact ⟨e,he,fun u hu ho => (h ⟨u,hu,ho⟩).elim⟩
  let f (p : P) := (pick p).choose
  refine ⟨P.attach.image f, ?_, ?_⟩
  · exact (Finset.card_image_le.trans (by simpa using size : P.attach.card ≤ k))
  · intro t ht
    rcases dominates t ht with hp | ⟨u,hu,hov⟩
    · exact ⟨f ⟨t,hp⟩,mem_image_of_mem f (mem_attach _ _),(pick ⟨t,hp⟩).choose_spec.1⟩
    · exact ⟨f ⟨u,hu⟩,mem_image_of_mem f (mem_attach _ _),(pick ⟨u,hu⟩).choose_spec.2 t ht hov⟩

/-- Tuza's bound for every graph in which each triangle shares an edge with at most
three other triangles. The ambient graph can have arbitrarily large vertex degree. -/
theorem tuza_of_overlap_degree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (k : ℕ) (bound : PackingBound G k)
    (degree : ∀ t ∈ G.cliqueFinset 3,
      ((G.cliqueFinset 3).filter (overlap t)).card ≤ 3) :
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 := by
  classical
  let T := G.cliqueFinset 3
  have hdeg (t : Finset V) (ht : t ∈ T) : (T.filter (overlap t)).card ≤ 3 := by
    exact degree t ht
  obtain ⟨A,B,whole,ha,hb⟩ := subcubic_partition overlap overlap_sym overlap_irrefl T hdeg
  have part (D : Finset (Finset V)) (sub : D ⊆ T)
      (deg : ∀ t ∈ D, (D.filter (overlap t)).card ≤ 1) :=
    matching_cover G k bound D (fun _ ht => SimpleGraph.mem_cliqueFinset_iff.mp (sub ht))
      (fun t ht u hu v hv htu htv => Finset.card_le_one.mp (deg t ht)
        u (mem_filter.mpr ⟨hu,htu⟩) v (mem_filter.mpr ⟨hv,htv⟩))
  obtain ⟨S,hS,cS⟩ := part A (whole ▸ subset_union_left) ha
  obtain ⟨U,hU,cU⟩ := part B (whole ▸ subset_union_right) hb
  refine ⟨S ∪ U, (Finset.card_union_le S U).trans (by omega), ?_⟩
  apply free_of_cover
  intro t original
  have intotal : t ∈ T := SimpleGraph.mem_cliqueFinset_iff.mpr original
  rw [← whole] at intotal
  rcases mem_union.mp intotal with h | h
  · obtain ⟨e,he,hit⟩ := cS t h
    exact ⟨e,mem_union_left _ he,hit⟩
  · obtain ⟨e,he,hit⟩ := cU t h
    exact ⟨e,mem_union_right _ he,hit⟩

end TrianglePairing

namespace TrianglePairing
open Finset
variable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]

/-- If each edge is contained in at most two triangles, the triangle-overlap graph is subcubic. -/
theorem degree_of_edge_multiplicity_two
    (two : ∀ p : Finset V, p.card = 2 →
      ((G.cliqueFinset 3).filter (fun t => p ⊆ t)).card ≤ 2) :
    ∀ t ∈ G.cliqueFinset 3, ((G.cliqueFinset 3).filter (overlap t)).card ≤ 3 := by
  classical
  intro t ht
  let T := G.cliqueFinset 3
  let others (p : Finset V) := (T.filter (fun u => p ⊆ u)).erase t
  have one (p : Finset V) (hp : p ∈ t.powersetCard 2) : (others p).card ≤ 1 := by
    obtain ⟨sub,card⟩ := mem_powersetCard.mp hp
    have mem : t ∈ T.filter (fun u => p ⊆ u) := mem_filter.mpr ⟨ht,sub⟩
    have he := Finset.card_erase_add_one mem
    have hs := two p card
    change ((T.filter (fun u => p ⊆ u)).erase t).card ≤ 1
    change (T.filter (fun u => p ⊆ u)).card ≤ 2 at hs
    omega
  have sub : T.filter (overlap t) ⊆ (t.powersetCard 2).biUnion others := by
    intro u hu
    obtain ⟨mem,hov⟩ := mem_filter.mp hu
    obtain ⟨x,hx,y,hy,hxy⟩ := Finset.one_lt_card.mp hov.2
    have pair (v : Finset V) (hx : x ∈ v) (hy : y ∈ v) : ({x,y} : Finset V) ⊆ v :=
      Finset.insert_subset hx (Finset.singleton_subset_iff.mpr hy)
    exact mem_biUnion.mpr ⟨{x,y},mem_powersetCard.mpr
      ⟨pair t (mem_inter.mp hx).1 (mem_inter.mp hy).1, by simp [hxy]⟩,
      mem_erase.mpr ⟨hov.1.symm,mem_filter.mpr ⟨mem,pair u (mem_inter.mp hx).2 (mem_inter.mp hy).2⟩⟩⟩
  have h := (Finset.card_le_card sub).trans
    (Finset.card_biUnion_le_card_mul (t.powersetCard 2) others 1 one)
  have size := (SimpleGraph.mem_cliqueFinset_iff.mp ht).card_eq
  simpa [T,Finset.card_powersetCard,size] using h

/-- Tuza's inequality for all finite graphs with at most two triangles through every edge. -/
theorem tuza_of_edge_multiplicity_two (k : ℕ) (bound : PackingBound G k)
    (two : ∀ p : Finset V, p.card = 2 →
      ((G.cliqueFinset 3).filter (fun t => p ⊆ t)).card ≤ 2) :
    ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧ (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3 :=
  tuza_of_overlap_degree G k bound (degree_of_edge_multiplicity_two G two)

/-- Necessary conditions on any counterexample with packing number at most k. -/
theorem counterexample_conditions (k : ℕ) (bound : PackingBound G k)
    (fails : ¬ ∃ S : Finset (Sym2 V), S.card ≤ 2*k ∧
      (G.deleteEdges (S : Set (Sym2 V))).CliqueFree 3) :
    3*k+2 ≤ (G.cliqueFinset 3).card ∧
    (∃ t ∈ G.cliqueFinset 3, 4 ≤ ((G.cliqueFinset 3).filter (overlap t)).card) ∧
    (∃ p : Finset V, p.card = 2 ∧ 3 ≤ ((G.cliqueFinset 3).filter (fun t => p ⊆ t)).card) := by
  classical
  refine ⟨?_,?_,?_⟩
  · by_contra! h
    exact fails (tuza_of_triangle_count G k bound (by omega))
  · by_contra! h
    exact fails (tuza_of_overlap_degree G k bound (fun t ht => by have := h t ht; omega))
  · by_contra! h
    exact fails (tuza_of_edge_multiplicity_two G k bound (fun p hp => by have := h p hp; omega))

/-- The project step is equivalent to its restriction to graphs meeting all three
necessary conditions. The restricted case is open. -/
theorem project_step_iff :
    OMA.R_opg_triangle_packing_vs_triangle_edge_transversal_R1.H2 ↔
    ∀ (W : Type) [Fintype W] [DecidableEq W] (H : SimpleGraph W) [DecidableRel H.Adj]
      (k : ℕ), 2 ≤ k → PackingBound H k →
      3*k+2 ≤ (H.cliqueFinset 3).card →
      (∃ t ∈ H.cliqueFinset 3, 4 ≤ ((H.cliqueFinset 3).filter (overlap t)).card) →
      (∃ p : Finset W, p.card = 2 ∧ 3 ≤ ((H.cliqueFinset 3).filter (fun t => p ⊆ t)).card) →
      ∃ S : Finset (Sym2 W), S.card ≤ 2*k ∧ (H.deleteEdges (S : Set (Sym2 W))).CliqueFree 3 := by
  constructor
  · intro step W _ _ H _ k hk bound _ _ _
    exact step W H k hk bound
  · intro restricted W _ _ H k hk bound
    classical
    by_contra fails
    obtain ⟨many,neighbors,book⟩ := counterexample_conditions H k bound fails
    exact fails (restricted W H k hk bound many neighbors book)

end TrianglePairing
