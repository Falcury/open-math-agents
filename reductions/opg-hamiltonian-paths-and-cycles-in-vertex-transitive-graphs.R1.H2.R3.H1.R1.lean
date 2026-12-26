import OMAReductions.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3

-- Reduction opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R3.H1.R1 of step opg-hamiltonian-paths-and-cycles-in-vertex-transitive-graphs.R1.H2.R3.H1
-- Credit: @Falcury

/-
A Hamiltonian path lifts through a spanning family of fibers. The quotient
only needs a Hamiltonian path. Each fiber must allow a spanning path from
any specified entry vertex, which follows from transitivity and a single
Hamiltonian path. For each quotient edge, every vertex on the departing
side must have at least one neighbor on the arriving side. No matching
or compatibility between successive choices is required. Extra edges in
the ambient graph and different graphs in different fibers are allowed.

Hence it suffices to treat connected vertex-transitive graphs with no
proper presentation of this kind by smaller connected vertex-transitive
graphs. The induction includes odd factors because an even product can
have an odd factor. The resulting implication applies to all orders.
-/

namespace OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3_H1_R1

open OMA.S_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs

variable {V I J : Type} [DecidableEq J]

lemma traverse (G : SimpleGraph V) (e : I × J ≃ V) (i : I) (H : SimpleGraph J)
    (ht : IsVertexTransitive H)
    (inc : ∀ x y, H.Adj x y → G.Adj (e (i,x)) (e (i,y)))
    (path : ∃ u v, ∃ p : H.Walk u v, p.IsHamiltonian) (j : J) :
    ∃ k, ∃ w : G.Walk (e (i,j)) (e (i,k)), w.support.Nodup ∧
      ∀ z, z ∈ w.support ↔ (e.symm z).1 = i := by
  obtain ⟨u,v,p,hp⟩ := path
  obtain ⟨σ,hσ⟩ := ht u j
  subst j
  let f : H →g G := ⟨fun x => e (i,σ x), fun h => inc _ _ (σ.map_rel_iff.mpr h)⟩
  have hf : Function.Injective f := by
    intro x y he
    exact σ.injective (congrArg Prod.snd (e.injective he))
  refine ⟨σ v,p.map f,?_,?_⟩
  · rw [SimpleGraph.Walk.support_map]
    exact hp.isPath.support_nodup.map hf
  · intro z
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    constructor
    · rintro ⟨x,_,rfl⟩
      change (e.symm (e (i,σ x))).1 = i
      simp
    · intro hz
      obtain ⟨y,hy⟩ := σ.surjective (e.symm z).2
      refine ⟨y,hp.mem_support y,?_⟩
      change e (i,σ y) = z
      rw [hy,← hz,Prod.mk.eta,e.apply_symm_apply]

lemma lift_walk (G : SimpleGraph V) (e : I × J ≃ V) (Q : SimpleGraph I)
    (H : I → SimpleGraph J)
    (ht : ∀ i, IsVertexTransitive (H i))
    (inc : ∀ i x y, (H i).Adj x y → G.Adj (e (i,x)) (e (i,y)))
    (link : ∀ i i', Q.Adj i i' → ∀ x, ∃ y, G.Adj (e (i,x)) (e (i',y)))
    (paths : ∀ i, ∃ u v, ∃ p : (H i).Walk u v, p.IsHamiltonian)
    {s t : I} (p : Q.Walk s t) (hn : p.support.Nodup) (j : J) :
    ∃ v, ∃ w : G.Walk (e (s,j)) v, w.support.Nodup ∧
      ∀ z, z ∈ w.support ↔ (e.symm z).1 ∈ p.support := by
  induction p generalizing j with
  | @nil i =>
    obtain ⟨k,w,hw,hm⟩ := traverse G e i (H i) (ht i) (inc i) (paths i) j
    exact ⟨_,w,hw,fun z => by simpa using hm z⟩
  | @cons i i' t h p ih =>
    rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at hn
    obtain ⟨k,w,hw,hm⟩ := traverse G e i (H i) (ht i) (inc i) (paths i) j
    obtain ⟨l,hkl⟩ := link i i' h k
    obtain ⟨v,u,hu,hum⟩ := ih hn.2 l
    refine ⟨v,w.append (.cons hkl u),?_,?_⟩
    · rw [SimpleGraph.Walk.support_append,SimpleGraph.Walk.support_cons,List.tail_cons]
      apply hw.append hu
      refine List.disjoint_left.mpr fun z hz hz' => hn.1 ?_
      exact (hm z).mp hz ▸ (hum z).mp hz'
    · intro z
      rw [SimpleGraph.Walk.support_append,SimpleGraph.Walk.support_cons,List.tail_cons,
        SimpleGraph.Walk.support_cons,List.mem_append,hm,hum,List.mem_cons]

/-- Even orders without a proper lifting presentation. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → Even (Fintype.card V) →
    ¬ (∃ r c : ℕ, 2 ≤ r ∧ 2 ≤ c ∧
      ∃ (e : Fin r × Fin c ≃ V) (Q : SimpleGraph (Fin r)) (H : Fin r → SimpleGraph (Fin c)),
        Q.Connected ∧ IsVertexTransitive Q ∧
        (∀ i, (H i).Connected ∧ IsVertexTransitive (H i)) ∧
        (∀ i x y, (H i).Adj x y → G.Adj (e (i,x)) (e (i,y))) ∧
        (∀ i i', Q.Adj i i' → ∀ x, ∃ y, G.Adj (e (i,x)) (e (i',y)))) →
    ∃ (u v : V) (w : G.Walk u v), w.IsHamiltonian

/-- Odd orders without a proper lifting presentation. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
    G.Connected → IsVertexTransitive G → Odd (Fintype.card V) →
    ¬ (∃ r c : ℕ, 2 ≤ r ∧ 2 ≤ c ∧
      ∃ (e : Fin r × Fin c ≃ V) (Q : SimpleGraph (Fin r)) (H : Fin r → SimpleGraph (Fin c)),
        Q.Connected ∧ IsVertexTransitive Q ∧
        (∀ i, (H i).Connected ∧ IsVertexTransitive (H i)) ∧
        (∀ i x y, (H i).Adj x y → G.Adj (e (i,x)) (e (i,y))) ∧
        (∀ i i', Q.Adj i i' → ∀ x, ∃ y, G.Adj (e (i,x)) (e (i',y)))) →
    ∃ (u v : V) (w : G.Walk u v), w.IsHamiltonian

theorem main : H1 → H2 → OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3.H1 := by
  intro even_case odd_case
  have solve : ∀ n : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      Fintype.card V = n → G.Connected → IsVertexTransitive G →
      ∃ (u v : V) (w : G.Walk u v), w.IsHamiltonian := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro V _ _ G he hc ht
      by_cases split : ∃ r c : ℕ, 2 ≤ r ∧ 2 ≤ c ∧
          ∃ (e : Fin r × Fin c ≃ V) (Q : SimpleGraph (Fin r)) (H : Fin r → SimpleGraph (Fin c)),
            Q.Connected ∧ IsVertexTransitive Q ∧
            (∀ i, (H i).Connected ∧ IsVertexTransitive (H i)) ∧
            (∀ i x y, (H i).Adj x y → G.Adj (e (i,x)) (e (i,y))) ∧
            (∀ i i', Q.Adj i i' → ∀ x, ∃ y, G.Adj (e (i,x)) (e (i',y)))
      · obtain ⟨r,c,hr,hc',e,Q,H,hq,tq,hH,inc,link⟩ := split
        have hn : r*c = n := by
          simpa only [Fintype.card_prod,Fintype.card_fin,he] using Fintype.card_congr e
        have hrn : r < n := by nlinarith
        have hcn : c < n := by nlinarith
        obtain ⟨s,t,p,hp⟩ := ih r hrn (Fin r) Q (Fintype.card_fin _) hq tq
        have paths : ∀ i, ∃ u v, ∃ w : (H i).Walk u v, w.IsHamiltonian :=
          fun i => ih c hcn (Fin c) (H i) (Fintype.card_fin _) (hH i).1 (hH i).2
        obtain ⟨v,w,hw,hm⟩ := lift_walk G e Q H (fun i => (hH i).2) inc link paths
          p hp.isPath.support_nodup (⟨0,by omega⟩ : Fin c)
        have hpath : w.IsPath := SimpleGraph.Walk.IsPath.mk' hw
        exact ⟨_,v,w,hpath.isHamiltonian_of_mem fun z => (hm z).mpr (hp.mem_support _)⟩
      · rcases Nat.even_or_odd (Fintype.card V) with hev | hod
        · exact even_case V G hc ht hev split
        · exact odd_case V G hc ht hod split
  intro V _ _ G _ _ hc ht _ _
  exact solve _ V G rfl hc ht

end OMA.R_opg_hamiltonian_paths_and_cycles_in_vertex_transitive_graphs_R1_H2_R3_H1_R1
