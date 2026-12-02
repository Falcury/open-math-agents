import OMAReductions.R_Erdos86_erdos_86_R1_H2_R1
import OMAReductions.R_Erdos86_erdos_86_R2
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Finset.Sum
import Mathlib.Tactic

/-!
# Two-layer matching certificates for square-free hypercubes

The finite matching and gluing lemmas relate the independent vertical vertices to the adjacent-dimensional Turán bound. This uses the project reduction by @sanchan for its four-cycle criterion, cube flips and 63/100 density theorem.
-/


/- A finite bipartite graph has a matching at least as large as a vertex cover.
The proof applies Hall's theorem after adding the maximum deficiency in dummy vertices. -/
namespace CubeKonig
open Finset
open scoped Classical

theorem matching_cover {A B : Type*} [Fintype A] [Fintype B] (r : A → B → Prop) :
    ∃ (P : Finset A) (Q : Finset B) (M : Finset (A × B)),
      (∀ a b, r a b → a ∈ P ∨ b ∈ Q) ∧
      (∀ e ∈ M, r e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e.1 = f.1 ∨ e.2 = f.2 → e = f) ∧
      P.card + Q.card ≤ M.card := by
  classical
  let row (a : A) := univ.filter (r a)
  let N (s : Finset A) := s.biUnion row
  let defic (s : Finset A) : ℤ := (s.card : ℤ) - (N s).card
  obtain ⟨s,_,hs⟩ := (univ : Finset (Finset A)).exists_max_image defic univ_nonempty
  have maximal (t : Finset A) : (t.card : ℤ) - (N t).card ≤ (s.card : ℤ) - (N s).card :=
    hs t (mem_univ t)
  have nonneg : (N s).card ≤ s.card := by
    have H := maximal ∅
    simp [N] at H
    omega
  let d := s.card - (N s).card
  have necessary (t : Finset A) : t.card ≤ (N t).card + d := by
    have H := maximal t
    dsimp [d]
    omega
  let extRow (a : A) : Finset (B ⊕ Fin d) := (row a).disjSum univ
  have hall (t : Finset A) : t.card ≤ (t.biUnion extRow).card := by
    rcases t.eq_empty_or_nonempty with rfl | ⟨a,ha⟩
    · simp
    have eq : t.biUnion extRow = (N t).disjSum univ := by
      ext (b|j)
      · simp [extRow,N]
      · simpa [extRow] using (show ∃ x, x ∈ t from ⟨a,ha⟩)
    rw [eq,card_disjSum,card_univ,Fintype.card_fin]
    exact necessary t
  obtain ⟨f,inj,hf⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective extRow).1 hall
  let M := (univ : Finset (A × B)).filter (fun e => f e.1 = Sum.inl e.2)
  have memM (a : A) (b : B) : (a,b) ∈ M ↔ f a = Sum.inl b := by simp [M]
  let im := univ.image f
  have left : M.image Prod.snd = im.toLeft := by
    ext b
    simp only [mem_image, mem_toLeft, im, mem_univ, true_and, Prod.exists]
    constructor
    · rintro ⟨a,b',hab,rfl⟩
      exact ⟨a,(memM _ _).1 hab⟩
    · rintro ⟨a,ha⟩
      exact ⟨a,b,(memM _ _).2 ha,rfl⟩
  have markers : im.toRight.card ≤ d := by simpa using im.toRight.card_le_univ
  have partition := im.card_toLeft_add_card_toRight
  have total : im.card = Fintype.card A := by simp [im,card_image_of_injective _ inj]
  have low : im.toLeft.card ≤ M.card := by rw [← left]; exact card_image_le
  refine ⟨sᶜ,N s,M,?_,?_,?_,?_⟩
  · intro a b hab
    by_cases h : a ∈ s
    · exact Or.inr (mem_biUnion.mpr ⟨a,h,mem_filter.mpr ⟨mem_univ _,hab⟩⟩)
    · exact Or.inl (mem_compl.mpr h)
  · rintro ⟨a,b⟩ h
    have H := hf a
    rw [(memM _ _).1 h] at H
    simpa [extRow,row] using H
  · rintro ⟨a,b⟩ hab ⟨x,y⟩ hxy (h|h)
    · change a = x at h
      subst x
      exact Prod.ext rfl (Sum.inl.inj (((memM _ _).1 hab).symm.trans ((memM _ _).1 hxy)))
    · change b = y at h
      subst y
      exact Prod.ext (inj (((memM _ _).1 hab).trans ((memM _ _).1 hxy).symm)) rfl
  · have compl := s.card_compl_add_card
    dsimp [d] at markers
    omega

/-- For a properly two-coloured finite graph there is both an independent set and
a disjoint oriented matching whose combined cardinality covers the vertex count. -/
theorem colored_packing {V : Type*} [Fintype V] (G : SimpleGraph V) (col : V → Bool)
    (proper : ∀ ⦃x y⦄, G.Adj x y → col x ≠ col y) :
    ∃ (S : Finset V) (M : Finset (V × V)),
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ (∀ e ∈ M, G.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1,e.2} : Set V) ({f.1,f.2} : Set V)) ∧ Fintype.card V ≤ S.card+M.card := by
  classical
  let A := {x : V // col x = false}
  let B := {x : V // col x = true}
  let l : A ↪ V := Function.Embedding.subtype _
  let r : B ↪ V := Function.Embedding.subtype _
  let emb := l.prodMap r
  obtain ⟨P,Q,T,cover,edges,matching,size⟩ :=
    matching_cover (fun a : A => fun b : B => G.Adj a.val b.val)
  let C := (P.map l) ∪ (Q.map r)
  have inject (x : A) (y : B) : x.val ≠ y.val := by
    intro he
    have hh := x.property
    rw [he,y.property] at hh
    contradiction
  have hit {x y : V} (hx : col x = false) (hy : col y = true) (h : G.Adj x y) :
      x ∈ C ∨ y ∈ C := by
    rcases cover ⟨x,hx⟩ ⟨y,hy⟩ h with p | q
    · exact Or.inl (mem_union_left _ (mem_map.mpr ⟨_,p,rfl⟩))
    · exact Or.inr (mem_union_right _ (mem_map.mpr ⟨_,q,rfl⟩))
  refine ⟨Cᶜ,T.map emb,?_,?_,?_,?_⟩
  · intro x hx y hy h
    have opposite := proper h
    have hits : x ∈ C ∨ y ∈ C := by
      cases h1 : col x <;> cases h2 : col y
      · exact False.elim (opposite (h1.trans h2.symm))
      · exact hit h1 h2 h
      · exact (hit h2 h1 h.symm).symm
      · exact False.elim (opposite (h1.trans h2.symm))
    exact hits.elim (mem_compl.mp hx) (mem_compl.mp hy)
  · intro e he
    obtain ⟨t,ht,rfl⟩ := mem_map.mp he
    exact edges t ht
  · intro e he f hf hne
    obtain ⟨⟨a,b⟩,hab,rfl⟩ := mem_map.mp he
    obtain ⟨⟨x,y⟩,hxy,rfl⟩ := mem_map.mp hf
    apply Set.disjoint_left.mpr
    intro v hv hw
    change v ∈ ({a.val,b.val} : Set V) at hv
    change v ∈ ({x.val,y.val} : Set V) at hw
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at hv hw
    rcases hv with rfl | rfl <;> rcases hw with eq | eq
    · exact hne (congrArg emb (matching _ hab _ hxy (Or.inl (Subtype.ext eq))))
    · exact inject _ _ eq
    · exact inject _ _ eq.symm
    · exact hne (congrArg emb (matching _ hab _ hxy (Or.inr (Subtype.ext eq))))
  · have hC : C.card ≤ P.card + Q.card := by
      simpa [C] using card_union_le (P.map l) (Q.map r)
    have hc := C.card_compl_add_card
    rw [card_map]
    omega

/-- Every matching edge consumes a distinct vertex outside an independent set. -/
theorem independent_matching_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    (S : Finset V) (M : Finset (V × V))
    (indep : ∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y)
    (edges : ∀ e ∈ M, G.Adj e.1 e.2)
    (disj : ∀ e ∈ M, ∀ f ∈ M, e ≠ f →
      Disjoint ({e.1,e.2} : Set V) ({f.1,f.2} : Set V)) : S.card + M.card ≤ Fintype.card V := by
  classical
  let outside (e : V × V) := if e.1 ∈ S then e.2 else e.1
  have endpoint (e : V × V) : outside e ∈ ({e.1,e.2} : Set V) := by
    by_cases h : e.1 ∈ S <;> simp [h,outside]
  have bound : M.card ≤ Sᶜ.card := by
    apply card_le_card_of_injOn outside
    · intro e he
      apply Finset.mem_compl.mpr
      by_cases h : e.1 ∈ S
      · simpa [outside,h] using (fun h' => indep _ h _ h' (edges e he) : e.2 ∉ S)
      · simp [outside,h]
    · intro e he f hf eq
      by_contra hne
      exact Set.disjoint_left.mp (disj e he f hf hne) (endpoint e) (eq.symm ▸ endpoint f)
  have hc := S.card_compl_add_card
  omega

/-- An independent vertex set and a matching of complementary sizes attain both optima. -/
theorem optimal_colored_packing {V : Type*} [Fintype V] (G : SimpleGraph V) (col : V → Bool)
    (proper : ∀ ⦃x y⦄, G.Adj x y → col x ≠ col y) :
    ∃ (S : Finset V) (M : Finset (V × V)),
      (∀ x ∈ S, ∀ y ∈ S, ¬ G.Adj x y) ∧ (∀ e ∈ M, G.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1,e.2} : Set V) ({f.1,f.2} : Set V)) ∧ S.card+M.card = Fintype.card V := by
  obtain ⟨S,M,hi,he,hd,h⟩ := colored_packing G col proper
  exact ⟨S,M,hi,he,hd,le_antisymm (independent_matching_le G S M hi he hd) h⟩

end CubeKonig
#print axioms CubeKonig.matching_cover

#print axioms CubeKonig.colored_packing

#print axioms CubeKonig.optimal_colored_packing


/- The vertical edges of two square-free layers can be chosen precisely at
the vertices of an independent set in the intersection of those layers. -/
namespace CubeGlue
open SimpleGraph

variable {V : Type*}

def glueRel (L R : SimpleGraph V) (S : Set V) : Bool × V → Bool × V → Prop
  | (false,x), (false,y) => L.Adj x y
  | (true,x), (true,y) => R.Adj x y
  | (_,x), (_,y) => x = y ∧ x ∈ S

def glue (L R : SimpleGraph V) (S : Set V) : SimpleGraph (Bool × V) where
  Adj := glueRel L R S
  symm := by
    constructor
    rintro ⟨a,x⟩ ⟨b,y⟩
    cases a <;> cases b
    · exact fun h => h.symm
    · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩
    · rintro ⟨rfl,h⟩; exact ⟨rfl,h⟩
    · exact fun h => h.symm
  loopless := by
    constructor
    rintro ⟨a,x⟩
    cases a <;> simp [glueRel]

theorem square_free_iff (G : SimpleGraph V) :
    ¬cycleGraph 4 ⊑ G ↔ ∀ a b c d : V, G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a →
      a ≠ c → b ≠ d → False := by
  constructor
  · intro h a b c d ab bc cd da ac bd
    exact h (OMA.R_Erdos86_erdos_86_R2.four_cycle G ab bc cd da ac bd)
  · rintro h ⟨f⟩
    exact h (f 0) (f 1) (f 2) (f 3)
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
      (f.toHom.map_adj (by decide)) (f.toHom.map_adj (by decide))
      (fun he => (by decide : (0 : Fin 4) ≠ 2) (f.injective he))
      (fun he => (by decide : (1 : Fin 4) ≠ 3) (f.injective he))

theorem square_free_glue (L R : SimpleGraph V) (S : Set V) :
    ¬cycleGraph 4 ⊑ glue L R S ↔
      (¬cycleGraph 4 ⊑ L) ∧ (¬cycleGraph 4 ⊑ R) ∧
        ∀ x ∈ S, ∀ y ∈ S, L.Adj x y → ¬R.Adj x y := by
  constructor
  · intro h
    have left : L ⊑ glue L R S :=
      ⟨⟨⟨fun x => (false,x), fun h => h⟩, fun _ _ he => congrArg Prod.snd he⟩⟩
    have right : R ⊑ glue L R S :=
      ⟨⟨⟨fun x => (true,x), fun h => h⟩, fun _ _ he => congrArg Prod.snd he⟩⟩
    refine ⟨fun hc => h (hc.trans left), fun hc => h (hc.trans right), ?_⟩
    intro x hx y hy hl hr
    exact (square_free_iff _).1 h (false,x) (false,y) (true,y) (true,x)
      hl ⟨rfl,hy⟩ hr.symm ⟨rfl,hx⟩ (by simp) (by simp)
  · rintro ⟨hl,hr,hs⟩
    have lf := (square_free_iff L).1 hl
    have rf := (square_free_iff R).1 hr
    apply (square_free_iff _).2
    rintro ⟨a,x⟩ ⟨b,y⟩ ⟨c,z⟩ ⟨d,w⟩
    cases a <;> cases b <;> cases c <;> cases d <;>
      simp [glue, glueRel] <;> grind [SimpleGraph.adj_comm]

/-- Darts within each layer, together with the two orientations of each vertical edge. -/
def darts (L R : SimpleGraph V) (S : Finset V) :
    (glue L R (S : Set V)).Dart ≃ L.Dart ⊕ (R.Dart ⊕ (Bool × ↥S)) where
  toFun
    | ⟨((false,x),(false,y)),h⟩ => .inl ⟨(x,y),h⟩
    | ⟨((true,x),(true,y)),h⟩ => .inr (.inl ⟨(x,y),h⟩)
    | ⟨((false,x),(true,_)),h⟩ => .inr (.inr (false,⟨x,h.2⟩))
    | ⟨((true,x),(false,_)),h⟩ => .inr (.inr (true,⟨x,h.2⟩))
  invFun
    | .inl ⟨(x,y),h⟩ => ⟨((false,x),(false,y)),h⟩
    | .inr (.inl ⟨(x,y),h⟩) => ⟨((true,x),(true,y)),h⟩
    | .inr (.inr (false,⟨x,h⟩)) => ⟨((false,x),(true,x)),rfl,h⟩
    | .inr (.inr (true,⟨x,h⟩)) => ⟨((true,x),(false,x)),rfl,h⟩
  left_inv := by
    rintro ⟨⟨⟨a,x⟩,⟨b,y⟩⟩,h⟩
    cases a <;> cases b <;> first | rfl | (have e : x = y := h.1; subst y; rfl)
  right_inv := by
    rintro (⟨⟨x,y⟩,h⟩ | (⟨⟨x,y⟩,h⟩ | ⟨a,⟨x,h⟩⟩))
    · rfl
    · rfl
    · cases a <;> rfl

private theorem dart_card {W : Type*} [Fintype W] (G : SimpleGraph W) [DecidableRel G.Adj] :
    Fintype.card G.Dart = 2*G.edgeSet.ncard := by
  classical
  rw [dart_card_eq_twice_card_edges,edgeFinset_card,Set.ncard_eq_toFinset_card']
  simp

theorem edge_count [Fintype V] (L R : SimpleGraph V) (S : Finset V) :
    (glue L R (S : Set V)).edgeSet.ncard = L.edgeSet.ncard + R.edgeSet.ncard + S.card := by
  classical
  have h := Fintype.card_congr (darts L R S)
  simp only [Fintype.card_sum,Fintype.card_prod,Fintype.card_bool,Fintype.card_coe,dart_card] at h
  omega

end CubeGlue
#print axioms CubeGlue.square_free_glue

#print axioms CubeGlue.edge_count


/- Erdős 86: quantitative bounds for the common-edge matching target. -/
namespace CubeDensity
open SimpleGraph Filter Finset
open scoped Classical

/-- An empty packing suffices when the two individual layer bounds have enough slack. -/
def EmptyCertificate (m : ℕ) (δ : ℝ) : Prop :=
  ∀ L R : SimpleGraph (Fin m → Bool), L ≤ hypercube m → R ≤ hypercube m →
    ¬cycleGraph 4 ⊑ L → ¬cycleGraph 4 ⊑ R →
    (L.edgeSet.ncard : ℝ) + R.edgeSet.ncard + 2^m ≤ (1/2+δ)*((m:ℝ)+1)*2^m

def EventualDensity (c : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ G : SimpleGraph (Fin n → Bool), G ≤ hypercube n →
    ¬cycleGraph 4 ⊑ G → (G.edgeSet.ncard : ℝ) ≤ c*n*2^(n-1)

theorem eventually_empty {c δ : ℝ} (hd : 0 < δ) (hc : c < 1/2+δ) (h : EventualDensity c) :
    ∀ᶠ m : ℕ in atTop, EmptyCertificate m δ := by
  obtain ⟨k,hk⟩ := exists_nat_gt (1/((1/2+δ)-c))
  have hk' : 1 < (k:ℝ)*((1/2+δ)-c) := (div_lt_iff₀ (sub_pos.mpr hc)).1 hk
  filter_upwards [h, eventually_ge_atTop k, eventually_ge_atTop 1] with m hm hmk hm1
  intro L R hl hr fl fr
  have b1 := hm L hl fl
  have b2 := hm R hr fr
  have hmk' : (k:ℝ) ≤ m := by exact_mod_cast hmk
  have coef : c*(m:ℝ)+1 ≤ (1/2+δ)*((m:ℝ)+1) := by
    nlinarith only [hk',mul_le_mul_of_nonneg_right hmk' (sub_nonneg.mpr hc.le),hd]
  have two : (2:ℝ)^m = 2^(m-1)*2 := by
    conv_lhs => rw [show m = (m-1)+1 by omega, pow_succ]
  calc
    _ ≤ c*m*2^(m-1) + c*m*2^(m-1) + 2^m := by linarith only [b1,b2]
    _ = (c*m+1)*2^m := by rw [two]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right coef (by positivity)

theorem unconditional_large_slack {δ : ℝ} (hδ : 13/100 < δ) :
    ∀ᶠ m : ℕ in atTop, EmptyCertificate m δ := by
  apply eventually_empty (c := 63/100) (by linarith) (by linarith)
  filter_upwards [eventually_ge_atTop 10000] with n hn
  intro G hG hfree
  exact le_of_lt (lt_of_not_ge fun bad =>
    hfree (OMA.R_Erdos86_erdos_86_R2.c4_of_density_ge_63_100 hn G hG bad))

/-- The original conjecture would give the matching bound in all large dimensions
even with no common edges chosen. The root statement enters as a hypothesis. -/
theorem root_implies_packing (root : type_of% @Erdos86.erdos_86) :
    OMA.R_Erdos86_erdos_86_R1_H2_R1.H2 := by
  intro δ hd
  have dens : EventualDensity (1/2 + δ/2) := by
    filter_upwards [root (δ/2) (by linarith)] with n hn
    intro G hG hfree
    exact le_of_lt (lt_of_not_ge fun bad => hfree (hn G hG bad))
  obtain ⟨m,hm⟩ := (eventually_empty hd (by linarith : 1/2+δ/2 < 1/2+δ) dens).exists
  refine ⟨m, ?_⟩
  intro L R hl hr fl fr _ _
  refine ⟨∅, by simp, by simp, ?_⟩
  simpa using hm L R hl hr fl fr

/-- The converse uses the reductions' established face-averaging theorem and their
finite edge-enumeration lemma (the subject of @barislabs's PR #165626). -/
theorem root_iff_packing (enumerate : OMA.R_Erdos86_erdos_86_R1_H2_R1.H1) :
    (type_of% @Erdos86.erdos_86) ↔ OMA.R_Erdos86_erdos_86_R1_H2_R1.H2 :=
  ⟨root_implies_packing,fun h => OMA.R_Erdos86_erdos_86_R1.main
    OMA.R_Erdos86_erdos_86_R1.face_averaging
    (OMA.R_Erdos86_erdos_86_R1_H2_R1.main enumerate h)⟩

end CubeDensity
#print axioms CubeDensity.unconditional_large_slack
#print axioms CubeDensity.root_implies_packing

#print axioms CubeDensity.root_iff_packing

namespace CubeFinite
open SimpleGraph Finset
open scoped Classical

abbrev Vert (m : ℕ) := Fin m → Bool

def cubeColor {m : ℕ} (x : Vert m) : Bool := decide ((∑ i, (x i).toNat) % 2 = 1)

theorem cubeColor_proper {m : ℕ} {x y : Vert m} (h : (hypercube m).Adj x y) :
    cubeColor x ≠ cubeColor y := by
  classical
  obtain ⟨i,rfl⟩ := OMA.R_Erdos86_erdos_86_R2.hypercube_adj_iff_exists_flip.mp h
  let z := Function.update x i (!x i)
  have he : (∑ j ∈ univ.erase i, (z j).toNat) = ∑ j ∈ univ.erase i, (x j).toNat := by
    apply sum_congr rfl
    intro j hj
    simp [z, Function.update_of_ne (ne_of_mem_erase hj)]
  have sumX := sum_erase_add (s := (univ : Finset (Fin m))) (fun j => (x j).toNat) (mem_univ i)
  have sumZ := sum_erase_add (s := (univ : Finset (Fin m))) (fun j => (z j).toNat) (mem_univ i)
  rw [he] at sumZ
  change decide ((∑ j, (x j).toNat) % 2 = 1) ≠ decide ((∑ j, (z j).toNat) % 2 = 1)
  have flip : z i = !(x i) := Function.update_self ..
  rw [← sumX, ← sumZ, flip]
  cases hx : x i <;> simp <;> omega

theorem cube_glue_edges {m : ℕ} (L R : SimpleGraph (Vert m)) (S : Finset (Vert m))
    (hl : L ≤ hypercube m) (hr : R ≤ hypercube m) :
    (CubeGlue.glue L R (S : Set (Vert m))).map (Fin.consEquiv (fun _ : Fin (m+1) => Bool)) ≤
      hypercube (m+1) := by
  classical
  intro u v huv
  obtain ⟨⟨a,x⟩,⟨b,y⟩,h,rfl,rfl⟩ := huv.2
  change (hypercube (m+1)).Adj (Fin.cons a x) (Fin.cons b y)
  cases a <;> cases b
  · have hh := hl (show L.Adj x y from h)
    simpa [hypercube_adj,card_filter,Fin.sum_univ_succ] using hh
  · have e : x = y := h.1
    subst y
    simp [hypercube_adj,card_filter,Fin.sum_univ_succ]
  · have e : x = y := h.1
    subst y
    simp [hypercube_adj,card_filter,Fin.sum_univ_succ]
  · have hh := hr (show R.Adj x y from h)
    simpa [hypercube_adj,card_filter,Fin.sum_univ_succ] using hh

/-- For *fixed* layers, a common-edge packing certifies the edge bound B exactly
when every square-free gluing of those layers has at most B edges. -/
theorem fixed_layers_iff {V : Type*} [Fintype V] (L R : SimpleGraph V)
    (col : V → Bool) (proper : ∀ ⦃x y⦄, (L ⊓ R).Adj x y → col x ≠ col y)
    (fl : ¬cycleGraph 4 ⊑ L) (fr : ¬cycleGraph 4 ⊑ R) (B : ℕ) :
    (∃ M : Finset (V × V),
      (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1,e.2} : Set V) ({f.1,f.2} : Set V)) ∧
      L.edgeSet.ncard + R.edgeSet.ncard + Fintype.card V ≤ B + M.card) ↔
    ∀ S : Finset V, ¬cycleGraph 4 ⊑ CubeGlue.glue L R (S : Set V) →
      (CubeGlue.glue L R (S : Set V)).edgeSet.ncard ≤ B := by
  constructor
  · rintro ⟨M,he,hd,hm⟩ S free
    have common := ((CubeGlue.square_free_glue _ _ _).1 free).2.2
    have hc := CubeKonig.independent_matching_le (L ⊓ R) S M
      (fun x hx y hy h => common x hx y hy h.1 h.2) he hd
    rw [CubeGlue.edge_count]
    omega
  · intro bound
    obtain ⟨S,M,hi,he,hd,eq⟩ := CubeKonig.optimal_colored_packing (L ⊓ R) col proper
    have free := (CubeGlue.square_free_glue L R (S : Set V)).2
      ⟨fl,fr,fun x hx y hy a b => hi x hx y hy ⟨a,b⟩⟩
    have hs := bound S free
    rw [CubeGlue.edge_count] at hs
    exact ⟨M,he,hd,by omega⟩

/-- A fixed-dimensional extremal bound yields a common-edge matching certificate with
exactly that bound, even for layers which are not inclusion-maximal. -/
theorem packing_of_next_cube_bound {m : ℕ} {B : ℕ}
    (cap : ∀ G : SimpleGraph (Vert (m+1)), G ≤ hypercube (m+1) → ¬cycleGraph 4 ⊑ G →
      G.edgeSet.ncard ≤ B)
    (L R : SimpleGraph (Vert m)) (hl : L ≤ hypercube m) (hr : R ≤ hypercube m)
    (fl : ¬cycleGraph 4 ⊑ L) (fr : ¬cycleGraph 4 ⊑ R) :
    ∃ M : Finset (Vert m × Vert m),
      (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1,e.2} : Set (Vert m)) ({f.1,f.2} : Set (Vert m))) ∧
      L.edgeSet.ncard + R.edgeSet.ncard + 2^m ≤ B + M.card := by
  classical
  have packing := (fixed_layers_iff L R cubeColor
    (fun ⦃_ _⦄ h => cubeColor_proper (hl h.1)) fl fr B).2 (by
      intro S hfree
      let G := CubeGlue.glue L R (S : Set (Vert m))
      let move := Fin.consEquiv (fun _ : Fin (m+1) => Bool)
      let iso := SimpleGraph.Iso.map move G
      have bound := cap (G.map move) (cube_glue_edges L R S hl hr)
        (fun hc => hfree (hc.trans iso.symm.toEmbedding.isContained))
      have same : G.edgeSet.ncard = (G.map move).edgeSet.ncard := Nat.card_congr iso.mapEdgeSet
      exact same.le.trans bound)
  simpa only [Vert, Fintype.card_fun, Fintype.card_fin,Fintype.card_bool] using packing

/-- The upstream 63/100 edge bound proves the endpoint δ=13/100 in this matching
formulation for every m at least 9999, without any maximality assumptions. -/
theorem packing_thirteen_percent {m : ℕ} (hm : 9999 ≤ m)
    (L R : SimpleGraph (Vert m)) (hl : L ≤ hypercube m) (hr : R ≤ hypercube m)
    (fl : ¬cycleGraph 4 ⊑ L) (fr : ¬cycleGraph 4 ⊑ R) :
    ∃ M : Finset (Vert m × Vert m),
      (∀ e ∈ M, L.Adj e.1 e.2 ∧ R.Adj e.1 e.2) ∧
      (∀ e ∈ M, ∀ f ∈ M, e ≠ f →
        Disjoint ({e.1,e.2} : Set (Vert m)) ({f.1,f.2} : Set (Vert m))) ∧
      (L.edgeSet.ncard : ℝ) + R.edgeSet.ncard + 2^m ≤ (1/2+13/100)*((m:ℝ)+1)*2^m + M.card := by
  let bound : ℝ := (63/100)*((m:ℝ)+1)*2^m
  have hc (G : SimpleGraph (Vert (m+1))) (hG : G ≤ hypercube (m+1))
      (hfree : ¬cycleGraph 4 ⊑ G) : G.edgeSet.ncard ≤ ⌊bound⌋₊ := by
    apply Nat.le_floor
    apply le_of_lt
    apply lt_of_not_ge
    intro bad
    exact hfree (OMA.R_Erdos86_erdos_86_R2.c4_of_density_ge_63_100 (by omega) G hG
      (by simpa [bound] using bad))
  obtain ⟨M,he,hd,hs⟩ := packing_of_next_cube_bound hc L R hl hr fl fr
  refine ⟨M,he,hd,?_⟩
  have hcast : (L.edgeSet.ncard : ℝ) + R.edgeSet.ncard + 2^m ≤ (⌊bound⌋₊ : ℝ) + M.card :=
    by exact_mod_cast hs
  have hb : (⌊bound⌋₊ : ℝ) ≤ bound := Nat.floor_le (by dsimp [bound]; positivity)
  have hcst : (1/2+13/100:ℝ) = 63/100 := by norm_num
  rw [hcst]
  exact hcast.trans (add_le_add hb le_rfl)

end CubeFinite
#print axioms CubeFinite.packing_of_next_cube_bound

#print axioms CubeFinite.packing_thirteen_percent

#print axioms CubeFinite.fixed_layers_iff
