import OMAReductions.R_wp_1_factorization_conjecture_R1

-- Reduction wp-1-factorization-conjecture.R1.H2.R2
-- Credit: @Falcury

/-!
# Reduction to the two exact threshold degrees

After removing s vertices, every remaining component has at least n+1-s
vertices when the original degree is at least n. For 1 ≤ s ≤ n, even
s+1 such components would require more than 2n-s vertices. At s=0 use
the parity of the number of odd components. Thus Tutte gives a perfect
matching at every step down to the required degree. Restore each removed
matching as one extra color.
-/

namespace OMA.R_wp_1_factorization_conjecture_R1_H2_R2

open SimpleGraph Finset

lemma find_matching {n k : ℕ} (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj]
    (reg : G.IsRegularOfDegree k) (high : n ≤ k) :
    ∃ M : G.Subgraph, M.IsPerfectMatching := by
  classical
  rw [SimpleGraph.tutte]
  intro u
  let L := (⊤ : G.Subgraph).deleteVerts u
  let H := L.coe
  let C := H.oddComponents.toFinset
  have hc : C.card = H.oddComponents.ncard := (Set.ncard_eq_toFinset_card' _).symm
  have total : u.ncard + Nat.card L.verts = 2*n := by
    have hu : L.verts = uᶜ := by ext; simp [L]
    rw [hu, Nat.card_coe_set_eq, Set.ncard_add_ncard_compl, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have low (c : H.ConnectedComponent) : n+1 ≤ u.ncard + c.supp.toFinset.card := by
    obtain ⟨x,hx⟩ := c.nonempty_supp
    have sub : insert x.val (G.neighborFinset x.val) ⊆
        u.toFinset ∪ c.supp.toFinset.image Subtype.val := by
      intro y hy
      rcases mem_insert.mp hy with rfl | hy
      · exact mem_union_right _ (mem_image.mpr ⟨x,Set.mem_toFinset.mpr hx,rfl⟩)
      by_cases h : y ∈ u
      · exact mem_union_left _ (Set.mem_toFinset.mpr h)
      let z : L.verts := ⟨y,⟨Set.mem_univ _,h⟩⟩
      have ha : H.Adj x z := by
        apply Subgraph.deleteVerts_adj.mpr
        exact ⟨x.property.1,x.property.2,z.property.1,z.property.2,by simpa using hy⟩
      exact mem_union_right _ (mem_image.mpr
        ⟨z,Set.mem_toFinset.mpr (c.mem_supp_of_adj_mem_supp hx ha),rfl⟩)
    have h := (card_le_card sub).trans (card_union_le _ _)
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, reg x.val,
      ← Set.ncard_eq_toFinset_card'] at h
    exact (show n+1 ≤ k+1 by omega).trans
      (h.trans (Nat.add_le_add_left (card_image_le) _))
  have dis : (C : Set H.ConnectedComponent).PairwiseDisjoint (fun c => c.supp.toFinset) := by
    intro a _ b _ hab
    apply Finset.disjoint_left.mpr
    intro x hxa hxb
    exact hab (((a.mem_supp_iff x).mp (Set.mem_toFinset.mp hxa)).symm.trans
      ((b.mem_supp_iff x).mp (Set.mem_toFinset.mp hxb)))
  have count : (∑ c ∈ C, c.supp.toFinset.card) ≤ Nat.card L.verts := by
    rw [← card_biUnion dis, Nat.card_eq_fintype_card]
    exact card_le_univ _
  have small : C.card ≤ Nat.card L.verts := by
    refine le_trans ?_ count
    calc
      _ = ∑ _c ∈ C, 1 := by simp
      _ ≤ _ := sum_le_sum fun c _ => card_pos.mpr (by simpa using c.nonempty_supp)
  have bound : C.card * (n+1-u.ncard) ≤ Nat.card L.verts := by
    refine le_trans ?_ count
    simpa using (sum_le_sum (s := C) (f := fun _ => n+1-u.ncard)
      (g := fun c => c.supp.toFinset.card) (fun c _ => by have := low c; omega))
  intro viol
  change u.ncard < H.oddComponents.ncard at viol
  rw [← hc] at viol
  by_cases zero : u.ncard = 0
  · have one : C.card = 1 := by
      rw [zero,Nat.sub_zero] at bound
      nlinarith
    have ho : Odd (Nat.card L.verts) := (odd_ncard_oddComponents H).mp (by rw [← hc,one]; decide)
    obtain ⟨a,ha⟩ := ho
    omega
  have hu : u.ncard ≤ n := by omega
  have hb := (Nat.mul_le_mul_right (n+1-u.ncard) viol).trans bound
  have hd : n+1-u.ncard+u.ncard = n+1 := by omega
  nlinarith [show 1 ≤ u.ncard by omega, show 1 ≤ n+1-u.ncard by omega]

lemma lift_color {V : Type} {G : SimpleGraph V} {k : ℕ} {M : G.Subgraph}
    (hm : M.IsPerfectMatching) (c : (G \ M.spanningCoe).lineGraph.Coloring (Fin k)) :
    Nonempty (G.lineGraph.Coloring (Fin (k+1))) := by
  classical
  let sub := fun (e : G.edgeSet) (h : e.val ∉ M.spanningCoe.edgeSet) =>
    (⟨e.val,by rw [edgeSet_sdiff]; exact ⟨e.property,h⟩⟩ : (G \ M.spanningCoe).edgeSet)
  let col := fun e : G.edgeSet =>
    if h : e.val ∈ M.spanningCoe.edgeSet then (0 : Fin (k+1)) else (c (sub e h)).succ
  refine ⟨Coloring.mk col ?_⟩
  intro e f adj
  obtain ⟨hne,v,he,hf⟩ := lineGraph_adj_iff_exists.mp adj
  unfold col
  split_ifs with a b b
  · exfalso
    have e' : M.Adj v (Sym2.Mem.other he) := by
      change s(v,Sym2.Mem.other he) ∈ M.spanningCoe.edgeSet
      rwa [Sym2.other_spec he]
    have f' : M.Adj v (Sym2.Mem.other hf) := by
      change s(v,Sym2.Mem.other hf) ∈ M.spanningCoe.edgeSet
      rwa [Sym2.other_spec hf]
    have eq := (Subgraph.isPerfectMatching_iff.mp hm v).unique e' f'
    apply hne
    apply Subtype.ext
    exact (Sym2.other_spec he).symm.trans ((congrArg (fun w => s(v,w)) eq).trans (Sym2.other_spec hf))
  · exact (Fin.succ_ne_zero _).symm
  · exact Fin.succ_ne_zero _
  · intro eq
    apply c.valid (v := sub e a) (w := sub f b) _ (Fin.succ_injective _ eq)
    apply lineGraph_adj_iff_exists.mpr
    exact ⟨fun h => hne (Subtype.ext (congrArg (fun z : (G \ M.spanningCoe).edgeSet => z.val) h)),v,he,hf⟩

lemma lower {V : Type} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {M : G.Subgraph} {k : ℕ} (hm : M.IsPerfectMatching) (reg : G.IsRegularOfDegree (k+1))
    [DecidableRel (G \ M.spanningCoe).Adj] : (G \ M.spanningCoe).IsRegularOfDegree k := by
  classical
  intro v
  have one : M.spanningCoe.degree v = 1 :=
    degree_eq_one_iff_existsUnique_adj.mpr (Subgraph.isPerfectMatching_iff.mp hm v)
  have sub : M.spanningCoe.neighborFinset v ⊆ G.neighborFinset v := by
    intro w hw
    simp only [mem_neighborFinset] at hw ⊢
    exact M.spanningCoe_le hw
  rw [← card_neighborFinset_eq_degree, neighborFinset_sdiff, card_sdiff_of_subset sub,
    card_neighborFinset_eq_degree, card_neighborFinset_eq_degree, reg v, one, Nat.add_sub_cancel]

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → Odd n →
    ∀ (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree n → Nonempty (G.lineGraph.Coloring (Fin n))

def H2 : Prop :=
  ∀ n : ℕ, 4 ≤ n → Even n →
    ∀ (G : SimpleGraph (Fin (2*n))) [DecidableRel G.Adj],
      G.IsRegularOfDegree (n-1) → Nonempty (G.lineGraph.Coloring (Fin (n-1)))

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R1.H2 := by
  classical
  intro h₁ h₂ n k threshold dense lo hi
  have hn : 3 ≤ n := by omega
  clear dense lo hi
  induction k with
  | zero => rcases threshold with h | h <;> omega
  | succ k ih =>
    intro G inst reg
    by_cases ok : (Odd n ∧ n ≤ k) ∨ (Even n ∧ n-1 ≤ k)
    · have high : n ≤ k+1 := by rcases ok with h | h <;> omega
      obtain ⟨M,hm⟩ := find_matching G reg high
      obtain ⟨c⟩ := ih ok (G \ M.spanningCoe) (lower hm reg)
      exact lift_color hm c
    · rcases threshold with ⟨ho,hle⟩ | ⟨he,hle⟩
      · have hk : k+1 = n := by
          have : ¬ n ≤ k := fun h => ok (.inl ⟨ho,h⟩)
          omega
        rw [hk] at reg ⊢
        exact h₁ n hn ho G reg
      · have hk : k+1 = n-1 := by
          have : ¬ n-1 ≤ k := fun h => ok (.inr ⟨he,h⟩)
          omega
        rw [hk] at reg ⊢
        have h4 : 4 ≤ n := by obtain ⟨a,ha⟩ := he; omega
        exact h₂ n h4 he G reg

end OMA.R_wp_1_factorization_conjecture_R1_H2_R2
