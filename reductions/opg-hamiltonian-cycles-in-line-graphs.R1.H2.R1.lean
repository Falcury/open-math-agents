import OMAReductions.R_opg_hamiltonian_cycles_in_line_graphs_R1

-- Reduction opg-hamiltonian-cycles-in-line-graphs.R1.H2.R1 of step opg-hamiltonian-cycles-in-line-graphs.R1.H2
-- Credit: @Falcury

namespace OMA.R_opg_hamiltonian_cycles_in_line_graphs_R1_H2_R1

/-!
# Dominating closed trails via spanning-tree packing and parity correction

A vertex cover is enough to dominate every edge. If its induced graph has two
edge-disjoint spanning trees, protect one and use the other to correct the odd
degrees. More generally the unused edges need only connect the odd vertices in
even groups. We prove that correction directly by toggling walks and then lift
an Euler circuit from the cover. This includes singleton covers.

The partition bound counts each crossing edge once. Its failure on *every*
cover is the remaining structural case. The line-graph assumption is replaced
there by the essential cut bound in the root. Only its edge set need be finite.
-/

open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical symmDiff

section Euler
variable {W : Type*}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fb7f0614393894373d46ec6459825505a46f242/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1.lean#L2176-L2180 (via LTS Wiki)
private lemma countP_edges_eq_card_filter [DecidableEq W] {H : SimpleGraph W} {u v : W}
    {p : H.Walk u v} (hp : p.IsTrail) (x : W) :
    p.edges.countP (fun e => x ∈ e) = (hp.edgesFinset.filter (fun e => x ∈ e)).card := by
  rw [← Multiset.coe_countP, Multiset.countP_eq_card_filter]
  rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fb7f0614393894373d46ec6459825505a46f242/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1.lean#L2183-L2202 (via LTS Wiki)
private lemma degree_deleteEdges_walk_add_countP [Fintype W] [DecidableEq W] {H : SimpleGraph W}
    [DecidableRel H.Adj] {u v : W} {p : H.Walk u v}
    [DecidableRel (H.deleteEdges p.edgeSet).Adj] (hp : p.IsTrail) (x : W) :
    (H.deleteEdges p.edgeSet).degree x + p.edges.countP (fun e => x ∈ e) = H.degree x := by
  rw [countP_edges_eq_card_filter hp x, ← card_incidenceFinset_eq_degree,
    ← card_incidenceFinset_eq_degree]
  have h1 : (H.deleteEdges p.edgeSet).incidenceFinset x =
      (H.incidenceFinset x).filter (fun e => e ∉ hp.edgesFinset) := by
    ext e
    simp only [mem_incidenceFinset, mem_filter, incidenceSet, Set.mem_ofPred_eq,
      edgeSet_deleteEdges, Set.mem_sdiff, Walk.mem_edgeSet]
    tauto
  have h2 : hp.edgesFinset.filter (fun e => x ∈ e) =
      (H.incidenceFinset x).filter (fun e => e ∈ hp.edgesFinset) := by
    ext e
    simp only [mem_filter, mem_incidenceFinset, incidenceSet, Set.mem_ofPred_eq]
    exact ⟨fun ⟨he, hx⟩ => ⟨⟨p.edges_subset_edgeSet he, hx⟩, he⟩,
      fun ⟨⟨_, hx⟩, he⟩ => ⟨he, hx⟩⟩
  rw [h1, h2, add_comm]
  exact Finset.card_filter_add_card_filter_not (fun e => e ∈ hp.edgesFinset)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fb7f0614393894373d46ec6459825505a46f242/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1.lean#L2206-L2250 (via LTS Wiki)
private lemma exists_nonempty_closed_isTrail_of_even_degree [Fintype W] [DecidableEq W]
    {H : SimpleGraph W} [DecidableRel H.Adj]
    (heven : ∀ x : W, Even (H.degree x)) {w : W} (hw : 0 < H.degree w) :
    ∃ c : H.Walk w w, c.IsTrail ∧ 0 < c.length := by
  classical
  let S : Set ℕ := {n | ∃ (z : W) (t : H.Walk w z), t.IsTrail ∧ t.length = n}
  have hS_fin : S.Finite :=
    (Set.finite_le_nat H.edgeFinset.card).subset fun n ⟨_, _, ht, hn⟩ =>
      hn ▸ ht.length_le_card_edgeFinset
  have hS_ne : S.Nonempty := ⟨0, w, Walk.nil, Walk.IsTrail.nil, rfl⟩
  obtain ⟨m, ⟨z, t, ht, rfl⟩, hmax⟩ := hS_fin.exists_maximal hS_ne
  have ht_pos : 0 < t.length := by
    obtain ⟨w', hww'⟩ := (H.degree_pos_iff_exists_adj w).mp hw
    have h1 : 1 ∈ S := ⟨w', Walk.cons hww' Walk.nil, by simp, rfl⟩
    have hle : 1 ≤ t.length := by
      by_contra hlt
      have ht0 : t.length < 1 := Nat.lt_of_not_ge hlt
      exact absurd (hmax h1 ht0.le) (by omega)
    exact lt_of_lt_of_le Nat.zero_lt_one hle
  have hzw : z = w := by
    by_contra hne
    have hne' : w ≠ z := Ne.symm hne
    have hnotEven : ¬ Even (t.edges.countP (fun e => z ∈ e)) := by
      rw [ht.even_countP_edges_iff z]
      intro h
      exact (h hne').2 rfl
    have hdeg_eq := degree_deleteEdges_walk_add_countP ht z
    have hdel_pos : 0 < (H.deleteEdges t.edgeSet).degree z := by
      by_contra hzero
      have h0 : (H.deleteEdges t.edgeSet).degree z = 0 := Nat.eq_zero_of_not_pos hzero
      rw [h0, zero_add] at hdeg_eq
      exact hnotEven (hdeg_eq ▸ heven z)
    obtain ⟨z', hzz'⟩ := ((H.deleteEdges t.edgeSet).degree_pos_iff_exists_adj z).mp hdel_pos
    rw [deleteEdges_adj] at hzz'
    have hnotmem : s(z, z') ∉ t.edges := hzz'.2
    have hconcat_trail : (t.concat hzz'.1).IsTrail := by
      rw [Walk.concat_eq_append, Walk.isTrail_append]
      refine ⟨ht, by simp, ?_⟩
      intro e he1 he2
      simp only [Walk.edges_cons, Walk.edges_nil, List.mem_singleton] at he2
      exact hnotmem (he2 ▸ he1)
    have hmem : t.length + 1 ∈ S := ⟨z', t.concat hzz'.1, hconcat_trail, t.length_concat hzz'.1⟩
    exact absurd (hmax hmem (Nat.le_succ _)) (by omega)
  subst hzw
  exact ⟨t, ht, ht_pos⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8fb7f0614393894373d46ec6459825505a46f242/proofs/TotalColoringConjecture.total_coloring_conjecture.variants.maxDegree_le_five.R1.H2.R1.H1.lean#L2254-L2316 (via LTS Wiki)
theorem exists_closed_isEulerian [Fintype W] [DecidableEq W] (H : SimpleGraph W)
    [DecidableRel H.Adj] (hconn : H.Connected) (heven : ∀ x : W, Even (H.degree x)) :
    ∃ (r : W) (p : H.Walk r r), p.IsEulerian := by
  classical
  let S : Set ℕ := {n | ∃ (u : W) (p : H.Walk u u), p.IsTrail ∧ p.length = n}
  have hS_fin : S.Finite :=
    (Set.finite_le_nat H.edgeFinset.card).subset fun n ⟨_, _, hp, hn⟩ =>
      hn ▸ hp.length_le_card_edgeFinset
  obtain ⟨r₀⟩ := hconn.nonempty
  have hS_ne : S.Nonempty := ⟨0, r₀, Walk.nil, Walk.IsTrail.nil, rfl⟩
  obtain ⟨m, ⟨u, p, hp, rfl⟩, hmax⟩ := hS_fin.exists_maximal hS_ne
  refine ⟨u, p, hp.isEulerian_of_forall_mem fun e he => ?_⟩
  by_contra hnotmem
  let H' : SimpleGraph W := H.deleteEdges p.edgeSet
  have heven' : ∀ x : W, Even (H'.degree x) := by
    intro x
    have hsum := degree_deleteEdges_walk_add_countP hp x
    have hp_even : Even (p.edges.countP (fun e => x ∈ e)) :=
      (hp.even_countP_edges_iff x).mpr fun hne => (hne rfl).elim
    have hadd : Even (H'.degree x + p.edges.countP (fun e => x ∈ e)) := hsum ▸ heven x
    exact (Nat.even_add.mp hadd).mpr hp_even
  -- Find a vertex `w ∈ p.support` with positive degree in `H'`.
  have hex_w : ∃ w ∈ p.support, 0 < H'.degree w := by
    induction e using Sym2.ind with
    | _ a b =>
      have hab : H.Adj a b := he
      have hab' : H'.Adj a b := by
        rw [deleteEdges_adj]
        exact ⟨hab, hnotmem⟩
      by_cases ha : a ∈ p.support
      · exact ⟨a, ha, hab'.degree_pos_left⟩
      · obtain ⟨q⟩ := hconn u a
        obtain ⟨d, _, hd_fst, hd_snd⟩ :=
          q.exists_boundary_dart {x | x ∈ p.support} p.start_mem_support ha
        have hd_notmem : s(d.fst, d.snd) ∉ p.edges := fun hmem =>
          hd_snd (p.snd_mem_support_of_mem_edges hmem)
        have hd_adj' : H'.Adj d.fst d.snd := by
          rw [deleteEdges_adj]
          exact ⟨d.adj, hd_notmem⟩
        exact ⟨d.fst, hd_fst, hd_adj'.degree_pos_left⟩
  obtain ⟨w, hw_supp, hw_pos⟩ := hex_w
  obtain ⟨c, hc_trail, hc_pos⟩ := exists_nonempty_closed_isTrail_of_even_degree heven' hw_pos
  let cH : H.Walk w w := c.mapLe (H.deleteEdges_le p.edgeSet)
  let p' : H.Walk w w := p.rotate w hw_supp
  have hcH_edges : cH.edges = c.edges := Walk.edges_mapLe_eq_edges _ _
  have hcH_trail : cH.IsTrail := by
    rw [Walk.isTrail_def, hcH_edges]
    exact hc_trail.edges_nodup
  have hp'_trail : p'.IsTrail := hp.rotate hw_supp
  have hdisj : p'.edges.Disjoint cH.edges := by
    intro e' he1 he2
    have he1' : e' ∈ p.edges := (p.rotate_edges w hw_supp).perm.mem_iff.mp he1
    rw [hcH_edges] at he2
    have he2' : e' ∈ H'.edgeSet := c.edges_subset_edgeSet he2
    rw [edgeSet_deleteEdges] at he2'
    exact he2'.2 he1'
  have hcomb_trail : (p'.append cH).IsTrail :=
    (Walk.isTrail_append p' cH).mpr ⟨hp'_trail, hcH_trail, hdisj⟩
  have hcomb_len : (p'.append cH).length = p.length + c.length := by
    rw [Walk.length_append, Walk.length_rotate, Walk.length_mapLe]
  have hmem : p.length + c.length ∈ S := ⟨w, p'.append cH, hcomb_trail, hcomb_len⟩
  have hle : p.length + c.length ≤ p.length := hmax hmem (Nat.le_add_right _ _)
  omega

end Euler

section Correction
variable {W : Type} [Fintype W]

private lemma toggle_one (L : SimpleGraph W) {x y : W} (hne : x ≠ y) :
    (L ∆ SimpleGraph.edge x y).degree x % 2 = (L.degree x + 1) % 2 := by
  let M := L ∆ SimpleGraph.edge x y
  change M.degree x % 2 = _
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  by_cases h : L.Adj x y
  · have hm : M.neighborFinset x = (L.neighborFinset x).erase y := by
      ext z
      rw [mem_neighborFinset]
      by_cases hz : z = y
      · subst z
        simp [M, symmDiff_def, sdiff_adj, edge_adj, hne, h]
      · simp [M, symmDiff_def, sup_adj, sdiff_adj, edge_adj, hne, hz]
    rw [hm, card_erase_of_mem ((mem_neighborFinset ..).mpr h)]
    have : 0 < (L.neighborFinset x).card := card_pos.mpr ⟨y, (mem_neighborFinset ..).mpr h⟩
    omega
  · have hm : M.neighborFinset x = insert y (L.neighborFinset x) := by
      ext z
      rw [mem_neighborFinset]
      by_cases hz : z = y
      · subst z
        simp [M, symmDiff_def, sup_adj, sdiff_adj, edge_adj, hne, h]
      · simp [M, symmDiff_def, sup_adj, sdiff_adj, edge_adj, hne, hz]
    rw [hm, card_insert_of_notMem (by simpa using h)]

private lemma toggle (L : SimpleGraph W) {x y : W} (hne : x ≠ y) (z : W) :
    (L ∆ SimpleGraph.edge x y).degree z % 2 =
      (L.degree z + (if z = x then 1 else 0) + (if z = y then 1 else 0)) % 2 := by
  by_cases hx : z = x
  · subst z
    simpa [hne] using toggle_one L hne
  by_cases hy : z = y
  · subst z
    rw [SimpleGraph.edge_comm]
    simpa [hne.symm] using toggle_one L hne.symm
  have hm : (L ∆ SimpleGraph.edge x y).neighborFinset z = L.neighborFinset z := by
    ext w
    rw [mem_neighborFinset, mem_neighborFinset]
    simp [ symmDiff_def, sup_adj, sdiff_adj, edge_adj, hx, hy]
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree, hm]
  simp [hx, hy]

private lemma correct_pair {A K : SimpleGraph W} {x y : W} (p : (K \ A).Walk x y)
    (L : SimpleGraph W) (ha : A ≤ L) (hk : L ≤ K) :
    ∃ M : SimpleGraph W, A ≤ M ∧ M ≤ K ∧ ∀ z, M.degree z % 2 =
        (L.degree z + (if z = x then 1 else 0) + (if z = y then 1 else 0)) % 2 := by
  induction p generalizing L with
  | nil =>
    refine ⟨L, ha, hk, fun z => ?_⟩
    split <;> omega
  | @cons u v w huv p ih =>
    let N := L ∆ SimpleGraph.edge u v
    have han : A ≤ N := by
      intro a b hab
      apply Or.inl
      refine ⟨ha hab, fun he => ?_⟩
      rcases ((edge_adj ..).mp he).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv.2 hab
      · exact huv.2 hab.symm
    have hnk : N ≤ K := by
      intro a b hab
      rcases hab with hab | hab
      · exact hk hab.1
      rcases ((edge_adj ..).mp hab.1).1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact huv.1
      · exact huv.1.symm
    obtain ⟨M, ham, hmk, he⟩ := ih N han hnk
    refine ⟨M, ham, hmk, fun z => ?_⟩
    have hn : N.degree z % 2 = _ := toggle L huv.ne z
    specialize he z
    split_ifs at he hn ⊢ <;> omega

/-- Keep A connected throughout. Each correction removes two odd vertices from one
component of the available graph and changes no other degree parity. -/
private lemma even_extension {A K : SimpleGraph W} (ha : A ≤ K)
    (h : ∀ x, Even ((univ.filter fun z => Odd (A.degree z)).filter
        fun z => (K \ A).Reachable x z).card) :
    ∃ M : SimpleGraph W, A ≤ M ∧ M ≤ K ∧ ∀ z, Even (M.degree z) := by
  let D := K \ A
  let bad (L : SimpleGraph W) := univ.filter fun z => Odd (L.degree z)
  have aux (n : ℕ) (L : SimpleGraph W) (hal : A ≤ L) (hlk : L ≤ K)
      (hlen : (bad L).card ≤ n)
      (hp : ∀ x, Even ((bad L).filter (D.Reachable x)).card) :
      ∃ M : SimpleGraph W, A ≤ M ∧ M ≤ K ∧ ∀ z, Even (M.degree z) := by
    induction n using Nat.strong_induction_on generalizing L with
    | h n ih =>
      by_cases hall : ∀ z, Even (L.degree z)
      · exact ⟨L, hal, hlk, hall⟩
      push Not at hall
      obtain ⟨x, hx⟩ := hall
      have hxL : x ∈ bad L := mem_filter.mpr ⟨mem_univ _, Nat.not_even_iff_odd.mp hx⟩
      let U := (bad L).filter (D.Reachable x)
      have hxu : x ∈ U := mem_filter.mpr ⟨hxL, Reachable.refl _⟩
      have hpos : 0 < (U.erase x).card := by
        have h1 := card_erase_add_one hxu
        have h2 : U.card % 2 = 0 := Nat.even_iff.mp (hp x)
        omega
      obtain ⟨y, hy⟩ := card_pos.mp hpos
      obtain ⟨hyx, hyu⟩ := mem_erase.mp hy
      obtain ⟨hyL, hxy⟩ := mem_filter.mp hyu
      obtain ⟨M, ham, hmk, he⟩ := correct_pair (Classical.choice hxy) L hal hlk
      have heq : bad M = ((bad L).erase x).erase y := by
        ext z
        have ho := (mem_filter.mp hyL).2
        simp only [bad, mem_filter, mem_univ, true_and, mem_erase, Nat.odd_iff]
        specialize he z
        rw [Nat.not_even_iff_odd, Nat.odd_iff] at hx
        rw [Nat.odd_iff] at ho
        by_cases hzx : z = x
        · subst z
          simp [hyx.symm] at he ⊢
          omega
        by_cases hzy : z = y
        · subst z
          simp [hyx] at he ⊢
          omega
        simp [hzx, hzy] at he ⊢
        omega
      refine ih (bad M).card ?_ M ham hmk le_rfl ?_
      · rw [heq]
        exact lt_of_le_of_lt card_erase_le ((card_erase_lt_of_mem hxL).trans_le hlen)
      intro z
      rw [heq, filter_erase, filter_erase]
      have ht : D.Reachable z x ↔ D.Reachable z y :=
        ⟨fun hz => hz.trans hxy, fun hz => hz.trans hxy.symm⟩
      by_cases hz : D.Reachable z x
      · have h₁ := card_erase_add_one (mem_filter.mpr ⟨hxL, hz⟩)
        have h₂ := card_erase_add_one (mem_erase.mpr ⟨hyx, mem_filter.mpr ⟨hyL, ht.mp hz⟩⟩)
        have h₃ := Nat.even_iff.mp (hp z)
        rw [Nat.even_iff]
        omega
      · have hzx : x ∉ (bad L).filter (D.Reachable z) := fun hx' => hz (mem_filter.mp hx').2
        have hzy : y ∉ (bad L).filter (D.Reachable z) :=
          fun hy' => hz (ht.mpr (mem_filter.mp hy').2)
        rw [erase_eq_of_notMem hzx, erase_eq_of_notMem hzy]
        exact hp z
  exact aux _ A le_rfl ha le_rfl h

private lemma even_pack {A K : SimpleGraph W} (ha : A ≤ K) (hd : (K \ A).Connected) :
    ∃ M : SimpleGraph W, A ≤ M ∧ M ≤ K ∧ ∀ z, Even (M.degree z) := by
  apply even_extension ha
  intro x
  have heq : ((univ.filter fun z => Odd (A.degree z)).filter
      fun z => (K \ A).Reachable x z) = (univ.filter fun z => Odd (A.degree z)) := by
    ext z
    simp [hd x z]
  rw [heq]
  exact A.even_card_odd_degree_vertices

end Correction

private lemma lift_cover {X : Type} (H : SimpleGraph X) (S : Finset X)
    (hc : ∀ e ∈ H.edgeSet, ∃ v ∈ S, v ∈ e)
    (L : SimpleGraph S) (hle : L ≤ H.induce (↑S : Set X)) (hl : L.Connected)
    (he : ∀ z, Even (L.degree z)) :
    ∃ (u : X) (T : H.Walk u u), T.IsTrail ∧ ∀ x ∈ H.edgeSet, ∃ v ∈ T.support, v ∈ x := by
  obtain ⟨r, p, hp⟩ := exists_closed_isEulerian L hl he
  have hv (z : S) : z ∈ p.support := by
    by_cases hz : z = r
    · exact hz.symm ▸ p.start_mem_support
    let : Nontrivial S := ⟨z, r, hz⟩
    obtain ⟨y, hzy⟩ := hl.preconnected.exists_adj_of_nontrivial z
    exact p.fst_mem_support_of_mem_edges (hp.mem_edges_iff.mpr hzy)
  let f : L →g H := ⟨Subtype.val, fun {_ _} h => hle h⟩
  have hinj : Function.Injective f := Subtype.val_injective
  refine ⟨r.val, p.map f, hp.isTrail.map hinj, fun e he' => ?_⟩
  obtain ⟨v, hvs, hve⟩ := hc e he'
  refine ⟨v, ?_, hve⟩
  rw [Walk.support_map]
  exact List.mem_map.mpr ⟨⟨v, hvs⟩, hv _, rfl⟩

open OMA.S_opg_hamiltonian_cycles_in_line_graphs

private lemma propagate {V : Type} {G : SimpleGraph V} (P : V → Prop)
    (step : ∀ i j, G.Adj i j → P i → P j) {i j : V} (p : G.Walk i j) :
    P i → P j := by
  induction p with
  | nil => exact id
  | cons h _ ih => exact fun hi => ih (step _ _ h hi)

/-- Deleting all crossing edges separates any two edges lying strictly on opposite shores. -/
private lemma essential {V X : Type} [Fintype V] {G : SimpleGraph V} {H : SimpleGraph X}
    [Fintype H.edgeSet] (f : G ≃g H.lineGraph) (hg : IsKConnected G 4) :
    ∀ (U : Set X) (a b c d : X), H.Adj a b → H.Adj c d →
        a ∈ U → b ∈ U → c ∉ U → d ∉ U →
        4 ≤ (univ.filter fun e : H.edgeSet =>
          ∃ x ∈ e.val, ∃ y ∈ e.val, x ∈ U ∧ y ∉ U).card := by
  intro U a b c d hab hcd ha hb hc hd
  let C := univ.filter fun e : H.edgeSet =>
    ∃ x ∈ e.val, ∃ y ∈ e.val, x ∈ U ∧ y ∉ U
  let B := C.map f.symm.toEquiv.toEmbedding
  have hB (v : V) : v ∈ B ↔ f v ∈ C := by
    change v ∈ C.map f.toEquiv.symm.toEmbedding ↔ f.toEquiv v ∈ C
    simp
  by_contra! h
  have hconn := hg.2 B (by rw [show B.card = C.card from card_map _]; exact h)
  let i := f.symm ⟨s(a,b), hab⟩
  let j := f.symm ⟨s(c,d), hcd⟩
  have fi : (f i).val = s(a,b) := by simp [i]
  have fj : (f j).val = s(c,d) := by simp [j]
  have hi : ∀ x ∈ (f i).val, x ∈ U := by
    rw [fi]
    simp [Sym2.mem_iff, ha, hb]
  have hj : ∀ x ∈ (f j).val, x ∉ U := by
    rw [fj]
    simp [Sym2.mem_iff, hc, hd]
  have hi' : i ∉ B := by
    rw [hB]
    rintro h'
    obtain ⟨_, _, y, hy, _, hy'⟩ := (mem_filter.mp h').2
    exact hy' (hi _ hy)
  have hj' : j ∉ B := by
    rw [hB]
    rintro h'
    obtain ⟨x, hx, _, _, hx', _⟩ := (mem_filter.mp h').2
    exact hj _ hx hx'
  let P (v : ↥((↑B : Set V)ᶜ)) := ∀ x ∈ (f v.val).val, x ∈ U
  have step : ∀ u v, (G.induce (↑B : Set V)ᶜ).Adj u v → P u → P v := by
    intro u v huv hu y hy
    have hh : H.lineGraph.Adj (f u.val) (f v.val) := f.map_rel_iff.mpr huv
    obtain ⟨x, hx, hx'⟩ := (lineGraph_adj_iff_exists.mp hh).2
    by_contra hn
    exact v.property ((hB v.val).mpr (mem_filter.mpr
      ⟨mem_univ _, x, hx', y, hy, hu _ hx, hn⟩))
  obtain ⟨p⟩ := hconn ⟨i, hi'⟩ ⟨j, hj'⟩
  have hjU : ∀ x ∈ (f j).val, x ∈ U := propagate P step p hi
  exact hc (hjU c (by simp [fj]))

/-- The two-tree case of the Nash-Williams–Tutte packing theorem. Only connected
spanning subgraphs are needed, so the second one may use every remaining edge. -/
def H1 : Prop :=
  ∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : SimpleGraph Y),
    (∀ (n : ℕ) (f : Y → Fin n), Function.Surjective f →
      2 * (n - 1) ≤ (univ.filter fun e : Sym2 Y => e ∈ (K).edgeSet ∧ ¬ (e.map f).IsDiag).card) →
    ∃ A : SimpleGraph Y, A ≤ K ∧ A.Connected ∧ (K \ A).Connected

/-- The sparse case. Every finite nonempty cover admits a deficient partition.
Find one cover and a connected spanning subgraph A for which every component of
the remaining graph contains an even number of odd-degree vertices of A. -/
def H2 : Prop :=
  ∀ (X : Type) (H : SimpleGraph X) [Fintype H.edgeSet], 4 < Fintype.card H.edgeSet →
    (∀ (U : Set X) (a b c d : X), H.Adj a b → H.Adj c d →
        a ∈ U → b ∈ U → c ∉ U → d ∉ U →
        4 ≤ (univ.filter fun e : H.edgeSet =>
          ∃ x ∈ e.val, ∃ y ∈ e.val, x ∈ U ∧ y ∉ U).card) →
    (∀ S : Finset X, S.Nonempty → (∀ e ∈ H.edgeSet, ∃ v ∈ S, v ∈ e) →
      ∃ (n : ℕ) (f : S → Fin n), Function.Surjective f ∧
        (univ.filter fun e : Sym2 S => e ∈ (H.induce (↑S : Set X)).edgeSet ∧ ¬ (e.map f).IsDiag).card <
          2 * (n - 1)) →
    ∃ S : Finset X, (∀ e ∈ H.edgeSet, ∃ v ∈ S, v ∈ e) ∧
      let K : SimpleGraph S := H.induce (↑S : Set X)
      ∃ A : SimpleGraph S, A ≤ K ∧ A.Connected ∧
        ∀ x, Even ((univ.filter fun z => Odd (A.degree z)).filter
          fun z => (K \ A).Reachable x z).card

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_cycles_in_line_graphs_R1.H2 := by
  intro pack sparse V _ G X H hf hg
  obtain ⟨f⟩ := hf
  let : Fintype H.edgeSet := Fintype.ofEquiv V f.toEquiv
  have hc : 4 < Fintype.card H.edgeSet := (Fintype.card_congr f.toEquiv) ▸ hg.1
  by_cases poor : ∀ S : Finset X, S.Nonempty → (∀ e ∈ H.edgeSet, ∃ v ∈ S, v ∈ e) →
      ∃ (n : ℕ) (g : S → Fin n), Function.Surjective g ∧
        (univ.filter fun e : Sym2 S => e ∈ (H.induce (↑S : Set X)).edgeSet ∧ ¬ (e.map g).IsDiag).card <
          2 * (n - 1)
  · obtain ⟨S, hS, A, ha, hconn, hp⟩ := sparse X H hc (essential f hg) poor
    have hex : ∃ M : SimpleGraph S, A ≤ M ∧ M ≤ H.induce (↑S : Set X) ∧
        ∀ z, Even (M.degree z) := by
      apply even_extension ha
      intro x
      convert! hp x using 2
      ext z
      simp
    obtain ⟨M, h₁, h₂, he⟩ := hex
    exact lift_cover H S hS M h₂ (hconn.mono h₁) he
  push Not at poor
  obtain ⟨S, hne, hS, hs⟩ := poor
  let : Nonempty S := hne.to_subtype
  obtain ⟨A, ha, hconn, hd⟩ := pack S (H.induce (↑S : Set X)) hs
  obtain ⟨M, h₁, h₂, he⟩ := even_pack ha hd
  exact lift_cover H S hS M h₂ (hconn.mono h₁) he

end OMA.R_opg_hamiltonian_cycles_in_line_graphs_R1_H2_R1
