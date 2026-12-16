import OMAReductions.R_opg_behzads_conjecture_R1
import Mathlib
open OMA.S_opg_behzads_conjecture
open Finset SimpleGraph
open scoped Classical
-- Credit: @Falcury
/-
# Reserving fresh colors for an edge set with a forest core

Color the vertices and any selected edges using q colors. Reserve k > 0
fresh colors for the residual graph H. It is enough that H have degree
at most k, and that every nonempty set of degree-k vertices have a leaf
in the graph it induces. The proof derives this forest criterion from a
local Vizing extension step. In a partially constructed edge set, focus
on the degree-k vertices with all incident edges already required. Take
a leaf x among them and delete the edge to its sole such neighbor if
there is one. Now the closed neighborhood of x has free colors, even
though the global maximum degree may equal the number of colors.
-/
namespace OMA.R_opg_behzads_conjecture_R1_H2_R3

variable {V : Type} [Fintype V] {k : ℕ}

/-- Choose an edge of the current set F whose removal leaves no
fully occupied vertex at either the center or any of its neighbors. -/
lemma pick_edge (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 0 < k)
    (leaf : ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, G.degree v = k) →
      ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → y = z)
    (F : Finset (V × V)) (ne : F.Nonempty) :
    ∃ x y, (x,y) ∈ F ∧ ∀ z, z = x ∨ G.Adj x z →
      G.degree z = k → z = x ∨ z = y ∨ ∃ w, G.Adj z w ∧ (z,w) ∉ F := by
  let A := univ.filter (fun z => G.degree z = k ∧ ∀ w, G.Adj z w → (z,w) ∈ F)
  by_cases ha : A.Nonempty
  · obtain ⟨x,hx,uniq⟩ := leaf A ha (fun _ h => (mem_filter.mp h).2.1)
    obtain ⟨dx,all⟩ := (mem_filter.mp hx).2
    have find : ∃ y, G.Adj x y ∧ ∀ z ∈ A, G.Adj x z → z = y := by
      by_cases h : ∃ y ∈ A, G.Adj x y
      · obtain ⟨y,hy,xy⟩ := h
        exact ⟨y,xy,fun z hz xz => uniq z hz y hy xz xy⟩
      have pos : 0 < (G.neighborFinset x).card := by rw [card_neighborFinset_eq_degree,dx]; exact hk
      obtain ⟨y,hy⟩ := card_pos.mp pos
      exact ⟨y,(mem_neighborFinset _ _ _).mp hy,fun z hz xz => (h ⟨z,hz,xz⟩).elim⟩
    obtain ⟨y,xy,h⟩ := find
    refine ⟨x,y,all y xy,?_⟩
    rintro z (rfl|xz) dz
    · exact Or.inl rfl
    by_cases hz : ∀ w, G.Adj z w → (z,w) ∈ F
    · exact Or.inr (Or.inl (h z (mem_filter.mpr ⟨mem_univ _,dz,hz⟩) xz))
    push Not at hz
    exact Or.inr (Or.inr hz)
  obtain ⟨⟨x,y⟩,h⟩ := ne
  refine ⟨x,y,h,?_⟩
  intro z _ dz
  right; right
  by_contra! h
  exact ha ⟨z,mem_filter.mpr ⟨mem_univ _,dz,h⟩⟩

lemma free_color (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → V → Option (Fin k))
    (adj : ∀ u v a, c u v = some a → G.Adj u v) (z : V) (bd : G.degree z ≤ k)
    (slack : G.degree z = k → ∃ w, G.Adj z w ∧ c z w = none) :
    ∃ a : Fin k, ∀ w, c z w ≠ some a := by
  by_contra! no
  choose g hg using no
  have inj : Function.Injective g := fun a b h => Option.some.inj
    ((hg a).symm.trans ((congrArg (c z) h).trans (hg b)))
  let S := univ.image g
  have sub : S ⊆ G.neighborFinset z := by
    intro w hw
    obtain ⟨a,_,rfl⟩ := mem_image.mp hw
    exact (mem_neighborFinset _ _ _).mpr (adj _ _ _ (hg a))
  have hs : S.card = k := by rw [show S = univ.image g from rfl,card_image_of_injective _ inj,
    card_univ,Fintype.card_fin]
  have ge := card_le_card sub
  rw [hs,card_neighborFinset_eq_degree] at ge
  obtain ⟨w,zw,miss⟩ := slack (le_antisymm bd ge)
  have he : S = G.neighborFinset z := eq_of_subset_of_card_le sub (by
    rw [hs,card_neighborFinset_eq_degree]; exact bd)
  have h : w ∈ S := he.symm ▸ ((mem_neighborFinset _ _ _).mpr zw)
  obtain ⟨a,_,rfl⟩ := mem_image.mp h
  rw [hg] at miss
  contradiction

/-- Repeated local extension proves the forest case of the core criterion. -/
lemma forest (fan : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (c : V → V → Option (Fin k)),
    (∀ u v, c u v = c v u) →
    (∀ u v a, c u v = some a → G.Adj u v) →
    (∀ u v w a, c u v = some a → c u w = some a → v = w) →
    ∀ x y, G.Adj x y → c x y = none →
    (∀ z, z = x ∨ G.Adj x z → ∃ a : Fin k, ∀ w, c z w ≠ some a) →
    ∃ c' : V → V → Option (Fin k),
      (∀ u v, c' u v = c' v u) ∧
      (∀ u v a, c' u v = some a → G.Adj u v) ∧
      (∀ u v w a, c' u v = some a → c' u w = some a → v = w) ∧
      (∀ u v, c u v ≠ none → c' u v ≠ none) ∧ c' x y ≠ none)
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hk : 0 < k) (bd : ∀ v, G.degree v ≤ k)
    (leaf : ∀ A : Finset V, A.Nonempty → (∀ v ∈ A, G.degree v = k) →
      ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, G.Adj x y → G.Adj x z → y = z) :
    ∃ c : V → V → Option (Fin k), (∀ u v, c u v = c v u) ∧
      (∀ u v w a, c u v = some a → c u w = some a → v = w) ∧
      ∀ u v, G.Adj u v → c u v ≠ none := by
  have go (F : Finset (V × V)) (sym : ∀ u v, (u,v) ∈ F → (v,u) ∈ F)
      (sub : ∀ u v, (u,v) ∈ F → G.Adj u v) :
      ∃ c : V → V → Option (Fin k), (∀ u v, c u v = c v u) ∧
        (∀ u v w a, c u v = some a → c u w = some a → v = w) ∧
        ∀ u v, c u v ≠ none ↔ (u,v) ∈ F := by
    induction F using Finset.strongInductionOn with
    | _ F ih =>
      by_cases ne : F.Nonempty
      case neg =>
        rw [not_nonempty_iff_eq_empty] at ne
        exact ⟨fun _ _ => none,by simp,by simp,by simp [ne]⟩
      obtain ⟨x,y,hxy,good⟩ := pick_edge G hk leaf F ne
      let S := F \ {(x,y),(y,x)}
      have strict : S ⊂ F :=
        ⟨sdiff_subset,fun h => (mem_sdiff.mp (h hxy)).2 (by simp)⟩
      have flip : ∀ u v, (u,v) ∈ S → (v,u) ∈ S := by
        intro u v h
        obtain ⟨a,b⟩ := mem_sdiff.mp h
        refine mem_sdiff.mpr ⟨sym u v a,?_⟩
        simp only [mem_insert,mem_singleton,Prod.mk.injEq] at b ⊢
        tauto
      obtain ⟨c,cs,cp,cover⟩ := ih S strict flip
        (fun u v h => sub u v (mem_sdiff.mp h).1)
      have empty (u v) (h : (u,v) ∉ S) : c u v = none := by
        by_contra hn
        exact h ((cover u v).mp hn)
      have adj : ∀ u v a, c u v = some a → G.Adj u v := by
        intro u v a h
        exact sub u v (mem_sdiff.mp ((cover u v).mp (by simp [h]))).1
      have missxy : c x y = Option.none := empty x y (by simp [S])
      have xy := sub x y hxy
      have avail : ∀ z, z = x ∨ G.Adj x z → ∃ a : Fin k, ∀ w, c z w ≠ some a := by
        intro z hz
        apply free_color G c adj z (bd z)
        intro deg
        rcases good z hz deg with rfl|rfl|⟨w,zw,miss⟩
        · exact ⟨y,xy,missxy⟩
        · exact ⟨x,xy.symm,(cs _ _).trans missxy⟩
        · exact ⟨w,zw,empty z w (fun h => miss (mem_sdiff.mp h).1)⟩
      obtain ⟨d,ds,_,dp,ext,hdone⟩ := fan V G k c cs adj cp x y xy missxy avail
      let e := fun u v => if (u,v) ∈ F then d u v else Option.none
      have use {u v a} (h : e u v = some a) : d u v = some a := by
        unfold e at h
        split at h
        · exact h
        contradiction
      refine ⟨e,?_,fun u v w a h l => dp u v w a (use h) (use l),?_⟩
      · intro u v
        simp only [e,show (u,v) ∈ F ↔ (v,u) ∈ F from ⟨sym u v,sym v u⟩,ds u v]
      intro u v
      by_cases h : (u,v) ∈ F
      · simp only [e,if_pos h,h,iff_true]
        by_cases s : (u,v) ∈ S
        · exact ext u v ((cover u v).mpr s)
        have eq : (u,v) ∈ ({(x,y),(y,x)} : Finset (V × V)) := by
          by_contra hh; exact s (mem_sdiff.mpr ⟨h,hh⟩)
        simp only [mem_insert,mem_singleton,Prod.mk.injEq] at eq
        rcases eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
        · exact hdone
        · rw [ds]; exact hdone
      simp [e,h]
  let F := (univ : Finset (V × V)).filter (fun p => G.Adj p.1 p.2)
  obtain ⟨c,cs,cp,cc⟩ := go F
    (fun u v h => mem_filter.mpr ⟨mem_univ _,G.adj_symm (mem_filter.mp h).2⟩)
    (fun _ _ h => (mem_filter.mp h).2)
  exact ⟨c,cs,cp,fun u v h => (cc u v).mpr (mem_filter.mpr ⟨mem_univ _,h⟩)⟩

omit [Fintype V] in
/-- Complete a partial total coloring using a disjoint palette on H. -/
lemma combine {q d : ℕ} (size : q + k = d + 2)
    (G H : SimpleGraph V) [DecidableRel H.Adj] (hk : 0 < k)
    (cv : V → Fin q) (p : V → V → Fin q)
    (vert : ∀ u v, G.Adj u v → cv u ≠ cv v)
    (sym : ∀ u v, p u v = p v u)
    (inc : ∀ u v, G.Adj u v → ¬ H.Adj u v → p u v ≠ cv u)
    (prop : ∀ u v w, G.Adj u v → G.Adj u w → ¬ H.Adj u v → ¬ H.Adj u w →
      p u v = p u w → v = w)
    (c : V → V → Option (Fin k)) (cs : ∀ u v, c u v = c v u)
    (cp : ∀ u v w a, c u v = some a → c u w = some a → v = w)
    (all : ∀ u v, H.Adj u v → c u v ≠ none) :
    ∃ (cv' : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)), IsTotalColoring G cv' ce := by
  let e : (Fin q ⊕ Fin k) ≃ Fin (d+2) :=
    Fintype.equivFinOfCardEq (by simp [size])
  let g (u v : V) : Fin q ⊕ Fin k :=
    if H.Adj u v then Sum.inr ((c u v).getD ⟨0,hk⟩) else Sum.inl (p u v)
  have gs (u v : V) : g u v = g v u := by
    unfold g
    simp only [show H.Adj u v ↔ H.Adj v u from ⟨H.adj_symm,H.adj_symm⟩,cs u v,sym u v]
  let f : Sym2 V → Fin q ⊕ Fin k := Sym2.lift ⟨g,gs⟩
  have gp (u v w : V) (uv : G.Adj u v) (uw : G.Adj u w) (h : g u v = g u w) : v = w := by
    by_cases a : H.Adj u v <;> by_cases b : H.Adj u w
    · obtain ⟨i,hi⟩ := Option.ne_none_iff_exists'.mp (all u v a)
      obtain ⟨j,hj⟩ := Option.ne_none_iff_exists'.mp (all u w b)
      have ij : i = j := by simpa [g,a,b,hi,hj] using h
      subst j
      exact cp _ _ _ _ hi hj
    · simp [g,a,b] at h
    · simp [g,a,b] at h
    · exact prop u v w uv uw a b (by simpa [g,a,b] using h)
  refine ⟨fun u => e (.inl (cv u)),fun b => e (f b.1),?_,?_,?_⟩
  · intro u v uv h
    exact vert u v uv (Sum.inl.inj (e.injective h))
  · rintro ⟨b,hb⟩ ⟨a,ha⟩ ne ⟨u,ub,ua⟩ h
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp ub
    obtain ⟨w,rfl⟩ := Sym2.mem_iff_exists.mp ua
    have eq := gp u v w (G.mem_edgeSet.mp hb) (G.mem_edgeSet.mp ha) (e.injective h)
    subst w
    exact ne rfl
  · rintro ⟨b,hb⟩ u ub h
    obtain ⟨v,rfl⟩ := Sym2.mem_iff_exists.mp ub
    have bad : g u v = .inl (cv u) := e.injective h
    by_cases a : H.Adj u v
    · simp [g,a] at bad
    exact inc u v (G.mem_edgeSet.mp hb) a (by simpa [g,a] using bad)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f87fa78bb8af30c2f662b969115299671cb85d4/reductions/opg-behzads-conjecture.R1.H2.R1.lean#L67-L85 (via LTS Wiki)
private theorem forces_stays_false {V : Type} {G : SimpleGraph V} {d : ℕ}
    {a : V → Bool → Fin (d + 2)}
    (hproper : ∀ u v : V, G.Adj u v → a u false ≠ a v false) :
    ∀ {p q : V × Bool},
      Relation.ReflTransGen (fun x y : V × Bool => G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)) p q →
      p.2 = false → q.2 = false := by
  intro p q hrt
  induction hrt with
  | refl => exact id
  | @tail y z _ hstep ih =>
    intro hp
    have hy : y.2 = false := ih hp
    rcases hstep with ⟨hadj, heq⟩
    rw [hy] at heq
    cases hz : z.2 with
    | false => rfl
    | true =>
      rw [hz] at heq
      exact absurd heq (hproper y.1 z.1 hadj)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2f87fa78bb8af30c2f662b969115299671cb85d4/reductions/opg-behzads-conjecture.R1.H2.R1.lean#L87-L148 (via LTS Wiki)
private theorem of_total_coloring {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ}
    (hreg : G.IsRegularOfDegree d)
    {cv : V → Fin (d + 2)} {ce : G.edgeSet → Fin (d + 2)}
    (htot : IsTotalColoring G cv ce) :
    ∃ (ce' : G.edgeSet → Fin (d + 2)) (a : V → Bool → Fin (d + 2)),
      (∀ (e f : G.edgeSet), e ≠ f → (∃ v : V, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) → ce' e ≠ ce' f) ∧
      (∀ v, a v false ≠ a v true) ∧
      (∀ (e : G.edgeSet) (v : V), v ∈ (e : Sym2 V) → ∀ b, ce' e ≠ a v b) ∧
      (let forces := fun (x y : V × Bool) ↦ G.Adj x.1 y.1 ∧ a x.1 x.2 = a y.1 (!y.2)
       ∀ v : V, ¬ (Relation.ReflTransGen forces (v, false) (v, true) ∧
         Relation.ReflTransGen forces (v, true) (v, false))) := by
  classical
  have hex_spare : ∀ v : V, ∃ c : Fin (d + 2),
      c ≠ cv v ∧ ∀ (e : G.edgeSet), v ∈ (e : Sym2 V) → c ≠ ce e := by
    intro v
    let incCols : Finset (Fin (d + 2)) :=
      (G.neighborFinset v).attach.image fun w =>
        ce ⟨s(v, w.1), G.mem_edgeSet.mpr ((SimpleGraph.mem_neighborFinset G v w.1).mp w.2)⟩
    let used : Finset (Fin (d + 2)) := insert (cv v) incCols
    have hcard : used.card ≤ d + 1 := by
      calc used.card ≤ incCols.card + 1 := Finset.card_insert_le _ _
        _ ≤ (G.neighborFinset v).attach.card + 1 := Nat.add_le_add_right Finset.card_image_le 1
        _ = (G.neighborFinset v).card + 1 := by rw [Finset.card_attach]
        _ = d + 1 := by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
    have hnonempty : (Finset.univ \ used).Nonempty := by
      rw [← Finset.card_pos]
      have hsub : Finset.univ.card - used.card ≤ (Finset.univ \ used).card :=
        Finset.le_card_sdiff used Finset.univ
      rw [Finset.card_univ, Fintype.card_fin] at hsub
      omega
    obtain ⟨c, hc⟩ := hnonempty
    rw [Finset.mem_sdiff] at hc
    refine ⟨c, ?_, ?_⟩
    · intro hcv; exact hc.2 (by simp [used, hcv])
    · intro e hve hce
      obtain ⟨w, hw⟩ := Sym2.mem_iff_exists.mp hve
      have hvw : G.Adj v w := by
        have := e.2
        rw [hw] at this
        exact G.mem_edgeSet.mp this
      have he_eq : e = ⟨s(v, w), hvw⟩ := Subtype.ext hw
      apply hc.2
      simp only [used, Finset.mem_insert, incCols, Finset.mem_image, Finset.mem_attach, true_and,
        Subtype.exists]
      right
      refine ⟨w, (SimpleGraph.mem_neighborFinset G v w).mpr hvw, ?_⟩
      rw [← he_eq, hce]
  choose spare hspare_v hspare_e using hex_spare
  let a : V → Bool → Fin (d + 2) := fun v b => match b with
    | false => cv v
    | true => spare v
  refine ⟨ce, a, htot.2.1, ?_, ?_, ?_⟩
  · intro v; exact (hspare_v v).symm
  · intro e v hv b
    cases b with
    | false => exact htot.2.2 e v hv
    | true => exact (hspare_e v e hv).symm
  · dsimp only
    intro v ⟨hft, _⟩
    have hfalse := forces_stays_false (a := a) (fun u w hadj => htot.1 u w hadj) hft rfl
    exact Bool.noConfusion hfalse

/-- Local fan extension, with a free color required only on the closed
neighborhood of the center. This version has been proved separately. -/
def H1 : Prop := ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (c : V → V → Option (Fin k)),
    (∀ u v, c u v = c v u) →
    (∀ u v a, c u v = some a → G.Adj u v) →
    (∀ u v w a, c u v = some a → c u w = some a → v = w) →
    ∀ x y, G.Adj x y → c x y = none →
    (∀ z, z = x ∨ G.Adj x z → ∃ a : Fin k, ∀ w, c z w ≠ some a) →
    ∃ c' : V → V → Option (Fin k),
      (∀ u v, c' u v = c' v u) ∧
      (∀ u v a, c' u v = some a → G.Adj u v) ∧
      (∀ u v w a, c' u v = some a → c' u w = some a → v = w) ∧
      (∀ u v, c u v ≠ none → c' u v ≠ none) ∧ c' x y ≠ none

/-- The remaining graphs have no partial total coloring with a fresh
palette reserved for a graph whose maximum-degree core is a forest.
The leaf condition is stated on every nonempty subset of the core. -/
def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (d : ℕ), G.IsRegularOfDegree d → ¬ G.IsBipartite →
    (¬ ∃ (q k : ℕ) (H : SimpleGraph V) (_ : DecidableRel H.Adj)
        (cv : V → Fin q) (p : V → V → Fin q),
      q + k = d + 2 ∧ 0 < k ∧ H ≤ G ∧ (∀ v, H.degree v ≤ k) ∧
      (∀ A : Finset V, A.Nonempty → (∀ v ∈ A, H.degree v = k) →
        ∃ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, H.Adj x y → H.Adj x z → y = z) ∧
      (∀ u v, G.Adj u v → cv u ≠ cv v) ∧
      (∀ u v, p u v = p v u) ∧
      (∀ u v, G.Adj u v → ¬ H.Adj u v → p u v ≠ cv u) ∧
      (∀ u v w, G.Adj u v → G.Adj u w → ¬ H.Adj u v → ¬ H.Adj u w →
        p u v = p u w → v = w)) →
    ∃ (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)),
      OMA.S_opg_behzads_conjecture.IsTotalColoring G cv ce

theorem main : H1 → H2 → OMA.R_opg_behzads_conjecture_R1.H2 := by
  intro fan rest V _ _ G _ d reg nb
  suffices ∃ (cv : V → Fin (d+2)) (ce : G.edgeSet → Fin (d+2)), IsTotalColoring G cv ce by
    obtain ⟨_,_,tot⟩ := this
    exact of_total_coloring G reg tot
  by_contra no
  have split := not_not.mp (mt (rest V G d reg nb) no)
  obtain ⟨q,k,H,dec,cv,p,size,hk,_,bd,leaf,vert,sym,inc,prop⟩ := split
  letI : DecidableRel H.Adj := dec
  obtain ⟨c,cs,cp,all⟩ := forest fan H hk bd leaf
  exact no (combine size G H hk cv p vert sym inc prop c cs cp all)

end OMA.R_opg_behzads_conjecture_R1_H2_R3
