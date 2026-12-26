import OMAReductions.R_arxiv_2611_07082_R2

/-!
Regular triangle-free cores: the degree obstruction and even-order tests.

A fixed neighborhood A two-colors the graph if 5d > 2n. On each edge
at least one endpoint has a neighbor in A. Any endpoint with such a
neighbor sees more than half of A, so the two endpoints cannot both do so.

For the half estimates, pass to two independent copies of each vertex.
The two inputs below only ask for ordinary subsets of even-order graphs.
The projection to the original graph preserves normalized edge counts.
-/

-- Credit: @Falcury

namespace OMA.R_arxiv_2611_07082_R2_H1_R1

open SimpleGraph Finset

variable {V : Type} [Fintype V] [DecidableEq V]
  {T : SimpleGraph V} [DecidableRel T.Adj] {d : ℕ}

lemma degree_cap (tri : T.CliqueFree 3) (reg : T.IsRegularOfDegree d)
    (nb : ¬ T.Colorable 2) : 5*d ≤ 2*Fintype.card V := by
  by_contra! h
  apply nb
  cases isEmpty_or_nonempty V with
  | inl he => exact ⟨Coloring.ofIsEmpty⟩
  | inr ne =>
    obtain ⟨r⟩ := ne
    let N := T.neighborFinset
    have size (v : V) : (N v).card = d := reg v
    have sep {v w : V} (e : T.Adj v w) : Disjoint (N v) (N w) := by
      refine disjoint_left.mpr ?_
      intro z hv hw
      exact tri {v,w,z} (is3Clique_triple_iff.mpr
        ⟨e, (T.mem_neighborFinset _ _).mp hv, (T.mem_neighborFinset _ _).mp hw⟩)
    let A := N r
    have big (v : V) (hv : (A ∩ N v).Nonempty) : d < 2*(A ∩ N v).card := by
      obtain ⟨z,hz⟩ := hv
      obtain ⟨hr,hv⟩ := mem_inter.mp hz
      have dis : Disjoint (A ∪ N v) (N z) :=
        disjoint_union_left.mpr ⟨sep ((T.mem_neighborFinset _ _).mp hr), sep ((T.mem_neighborFinset _ _).mp hv)⟩
      have b := Finset.card_le_univ ((A ∪ N v) ∪ N z)
      rw [card_union_of_disjoint dis, size] at b
      have c := card_union_add_card_inter A (N v)
      rw [show A.card = d from size r, size] at c
      omega
    let col : V → Fin 2 := fun v => if (A ∩ N v).Nonempty then 1 else 0
    refine ⟨Coloring.mk col ?_⟩
    intro v w e
    have dis := sep e
    have notBoth (hv : (A ∩ N v).Nonempty) (hw : (A ∩ N w).Nonempty) : False := by
      have hd : Disjoint (A ∩ N v) (A ∩ N w) :=
        dis.mono inter_subset_right inter_subset_right
      have inc : (A ∩ N v) ∪ (A ∩ N w) ⊆ A :=
        union_subset inter_subset_left inter_subset_left
      have b := Finset.card_le_card inc
      rw [card_union_of_disjoint hd, show A.card = d from size r] at b
      have := big v hv
      have := big w hw
      omega
    have someHit : (A ∩ N v).Nonempty ∨ (A ∩ N w).Nonempty := by
      by_contra hn
      have hz := not_or.mp hn
      have hd : Disjoint A (N v ∪ N w) := by
        refine disjoint_left.mpr ?_
        intro z ha hmem
        rcases mem_union.mp hmem with hv|hw
        · exact hz.1 ⟨z,mem_inter.mpr ⟨ha,hv⟩⟩
        · exact hz.2 ⟨z,mem_inter.mpr ⟨ha,hw⟩⟩
      have b := Finset.card_le_univ (A ∪ (N v ∪ N w))
      rw [card_union_of_disjoint hd, card_union_of_disjoint dis,
        show A.card = d from size r, size, size] at b
      omega
    rcases someHit with hv|hw
    · simp [col,hv,show ¬(A ∩ N w).Nonempty from notBoth hv]
    · simp [col,hw,show ¬(A ∩ N v).Nonempty from fun hv => notBoth hv hw]

omit [Fintype V] [DecidableRel T.Adj] in
lemma double_free (tri : T.CliqueFree 3) :
    (T.comap (Prod.fst : V × Fin 2 → V)).CliqueFree 3 := by
  intro s hs
  obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp hs
  exact tri {a.1,b.1,c.1} (is3Clique_triple_iff.mpr ⟨ab,ac,bc⟩)

omit [DecidableEq V] in
lemma double_regular (reg : T.IsRegularOfDegree d) :
    (T.comap (Prod.fst : V × Fin 2 → V)).IsRegularOfDegree (2*d) := by
  intro v
  have eq : (T.comap (Prod.fst : V × Fin 2 → V)).neighborFinset v =
      (T.neighborFinset v.1) ×ˢ (univ : Finset (Fin 2)) := by
    ext x
    simp
  rw [← card_neighborFinset_eq_degree, eq, card_product, card_neighborFinset_eq_degree, reg v.1]
  simp [mul_comm]

omit [DecidableEq V] in
lemma uniform_half (reg : T.IsRegularOfDegree d) (lo : 128*d ≤ 27*Fintype.card V) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ)/2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j))/2 ≤
        (27/1024:ℝ)*(Fintype.card V : ℝ)^2 := by
  refine ⟨fun _ => 1/2, by intro i; norm_num, ?_, ?_⟩
  · simp [div_eq_mul_inv]
  · have row (i : V) : (∑ j, T.adjMatrix ℝ i j * (1/2)) = (d : ℝ)/2 := by
      change T.adjMatrix ℝ i ⬝ᵥ (fun _ => 1/2) = _
      rw [T.adjMatrix_dotProduct]
      simp [card_neighborFinset_eq_degree, reg i, div_eq_mul_inv]
    simp only [row, sum_const, card_univ, nsmul_eq_mul]
    have h : 128*(d : ℝ) ≤ 27*(Fintype.card V : ℝ) := by exact_mod_cast lo
    nlinarith [mul_le_mul_of_nonneg_right h (Nat.cast_nonneg (α := ℝ) (Fintype.card V))]

omit [DecidableEq V] in
lemma project (T : SimpleGraph V) [DecidableRel T.Adj] (c : ℝ)
    (x : V × Fin 2 → ℝ)
    (hx : ∀ i, x i = 0 ∨ x i = 1)
    (mass : (∑ i,x i) = (Fintype.card (V × Fin 2) : ℝ)/2)
    (cost : (∑ i, x i * (∑ j, (T.comap (Prod.fst : V × Fin 2 → V)).adjMatrix ℝ i j * x j))/2 ≤
        c*(Fintype.card (V × Fin 2) : ℝ)^2) :
    ∃ u : V → ℝ, (∀ i, 0 ≤ u i ∧ u i ≤ 1) ∧
      (∑ i, u i) = (Fintype.card V : ℝ)/2 ∧
      (∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j))/2 ≤ c*(Fintype.card V : ℝ)^2 := by
  let u := fun i => (x (i,0)+x (i,1))/2
  let D := T.comap (Prod.fst : V × Fin 2 → V)
  have row (i : V) (b : Fin 2) :
      (∑ j, D.adjMatrix ℝ (i,b) j * x j) = 2 * ∑ j, T.adjMatrix ℝ i j * u j := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Fin.sum_univ_two]
    simp only [D, u, adjMatrix_apply, comap_adj]
    ring
  have quad : (∑ i, x i * (∑ j, D.adjMatrix ℝ i j * x j)) =
      4 * ∑ i, u i * (∑ j, T.adjMatrix ℝ i j * u j) := by
    rw [Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [Fin.sum_univ_two, row, row]
    unfold u
    ring
  refine ⟨u, ?_, ?_, ?_⟩
  · intro i
    unfold u
    rcases hx (i,0) with h|h <;> rcases hx (i,1) with g|g <;> norm_num [h,g]
  · rw [Fintype.sum_prod_type] at mass
    simp only [Fin.sum_univ_two, Fintype.card_prod, Fintype.card_fin] at mass
    unfold u
    rw [← Finset.sum_div]
    push_cast at mass
    linarith
  · rw [Fintype.card_prod, Fintype.card_fin] at cost
    push_cast at cost
    rw [quad] at cost
    linarith

/-- Even-order, intermediate-degree case of Razborov's sparse-half bound
(arXiv:2104.09406). The variables are characteristic functions. -/
def H1 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (k : ℕ), Even (Fintype.card W) → G.CliqueFree 3 → G.IsRegularOfDegree k →
    27*Fintype.card W < 128*k → 29*k ≤ 10*Fintype.card W →
    ∃ x : W → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧
      (∑ i, x i) = (Fintype.card W : ℝ)/2 ∧
      (∑ i, x i * (∑ j, G.adjMatrix ℝ i j * x j))/2 ≤ (27/1024:ℝ)*(Fintype.card W : ℝ)^2

/-- Even-order regular case of Bedenknecht–Mota–Reiher–Schacht
(arXiv:1609.05712), restricted to the degree range still needed. -/
def H2 : Prop :=
  ∀ (W : Type) [Fintype W] [DecidableEq W] (G : SimpleGraph W) [DecidableRel G.Adj]
    (k : ℕ), Even (Fintype.card W) → G.CliqueFree 3 → G.IsRegularOfDegree k →
    10*Fintype.card W < 29*k → 5*k ≤ 2*Fintype.card W →
    ∃ x : W → ℝ, (∀ i, x i = 0 ∨ x i = 1) ∧
      (∑ i, x i) = (Fintype.card W : ℝ)/2 ∧
      (∑ i, x i * (∑ j, G.adjMatrix ℝ i j * x j))/2 ≤ (1/50:ℝ)*(Fintype.card W : ℝ)^2

theorem main : H1 → H2 → OMA.R_arxiv_2611_07082_R2.H1 := by
  intro medium high V _ _ G _ k tri reg nb
  have cap := degree_cap tri reg nb
  refine ⟨cap, ?_⟩
  let D := G.comap (Prod.fst : V × Fin 2 → V)
  have size : Fintype.card (V × Fin 2) = 2 * Fintype.card V := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm]
  have even : Even (Fintype.card (V × Fin 2)) := by
    rw [size]
    exact ⟨_, two_mul _⟩
  by_cases big : 10*Fintype.card V < 29*k
  · rw [if_pos big]
    obtain ⟨x,hx,mass,cost⟩ := high _ D (2*k) even (double_free tri) (double_regular reg)
      (by omega) (by omega)
    exact project G (1/50) x hx mass cost
  · rw [if_neg big]
    by_cases small : 128*k ≤ 27*Fintype.card V
    · exact uniform_half reg small
    obtain ⟨x,hx,mass,cost⟩ := medium _ D (2*k) even (double_free tri) (double_regular reg)
      (by omega) (by omega)
    exact project G (27/1024) x hx mass cost

end OMA.R_arxiv_2611_07082_R2_H1_R1
