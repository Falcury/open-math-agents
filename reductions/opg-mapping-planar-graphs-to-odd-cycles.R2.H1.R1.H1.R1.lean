import OMAReductions.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1

-- Reduction opg-mapping-planar-graphs-to-odd-cycles.R2.H1.R1.H1.R1
-- Credit: @Falcury

namespace OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1_H1_R1

open SimpleGraph Finset
open OMA.S_opg_mapping_planar_graphs_to_odd_cycles
open scoped Fin.CommRing

variable {V : Type} {G : SimpleGraph V} {A : Type} [AddCommGroup A]

-- The shortest-walk argument generalizes the parity argument in LTS Wiki #1057271.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/dbc6c4431ddcc951dab2512ae0f1a1ac8feb10f1/reductions/opg-odd-cycle-transversal-in-triangle-free-graphs.R1.H2.R1.lean#L948-L1026 (via LTS Wiki)
/-- A skew assignment with a nonzero period has one on a simple cycle. -/
lemma cycle_test (g : G.Dart → A) (rev : ∀ d, g d.symm = -g d)
    (hc : ∀ x (w : G.Walk x x), w.IsCycle → (w.darts.map g).sum = 0)
    (x : V) (w : G.Walk x x) : (w.darts.map g).sum = 0 := by
  classical
  by_contra hw
  let P (n : ℕ) := ∃ (y : V) (q : G.Walk y y), q.length = n ∧ (q.darts.map g).sum ≠ 0
  have he : ∃ n, P n := ⟨_,x,w,rfl,hw⟩
  obtain ⟨y,q,hlen,hq⟩ := Nat.find_spec he
  have small (z : V) (p : G.Walk z z) (hp : p.length < q.length) :
      (p.darts.map g).sum = 0 := by
    by_contra hn
    apply hp.not_ge
    rw [hlen]
    exact Nat.find_min' he ⟨z,p,rfl,hn⟩
  have h3 : 3 ≤ q.length := by
    cases q with
    | nil => simp at hq
    | @cons _ z _ h p =>
      cases p with
      | nil => exact (h.ne rfl).elim
      | cons h' r =>
        cases r with
        | nil =>
          apply (hq _).elim
          change g ⟨(y,z),h⟩ + (g (Dart.symm ⟨(y,z),h⟩) + 0) = 0
          rw [rev, add_zero, add_neg_cancel]
        | cons => simp
  have distinct {i j : ℕ} (hi : 0 < i) (hij : i < j) (hj : j ≤ q.length)
      (e : q.getVert i = q.getVert j) : False := by
    let a : G.Walk (q.getVert i) (q.getVert i) :=
      ((q.drop i).take (j-i)).copy rfl (by rw [Walk.drop_getVert, show i+(j-i)=j by omega, e])
    let b := (q.take i).append ((q.drop j).copy e.symm rfl)
    have ha := small _ a (by simp [a]; omega)
    have hb := small _ b (by simp [b]; omega)
    simp only [a, b, Walk.darts_append, Walk.darts_copy, Walk.darts_take, Walk.darts_drop,
      List.map_append, List.sum_append] at ha hb
    have split (l : List G.Dart) (n : ℕ) :
        ((l.take n).map g).sum + ((l.drop n).map g).sum = (l.map g).sum := by
      rw [← List.sum_append, ← List.map_append, List.take_append_drop]
    have hs := split (q.darts.drop i) (j-i)
    rw [ha, zero_add, List.drop_drop, show i+(j-i)=j by omega] at hs
    exact hq (by rw [← split q.darts i, ← hs, hb])
  apply hq
  apply hc
  refine Walk.isCycle_iff_isPath_tail_and_le_length.mpr ⟨?_, h3⟩
  apply (Walk.IsPath.getVert_injOn_iff _).mp
  intro i hi j hj heq
  change i ≤ q.tail.length at hi
  change j ≤ q.tail.length at hj
  rw [Walk.length_tail] at hi hj
  simp only [Walk.getVert_tail] at heq
  rcases lt_trichotomy i j with h|h|h
  · exact (distinct (i := i+1) (j := j+1) (by omega) (by omega) (by omega) heq).elim
  · exact h
  · exact (distinct (i := j+1) (j := i+1) (by omega) (by omega) (by omega) heq.symm).elim

/-- Internal edges of a region cancel in pairs, including dual loops. -/
lemma sum_cross [Fintype V] [DecidableRel G.Adj] {r : ℕ} (L : G.Dart → Fin r)
    (g : G.Dart → A) (rev : ∀ d, g d.symm = -g d)
    (h : ∀ i, ∑ d with L d = i, g d = 0) (U : Finset (Fin r)) :
    ∑ d with L d ∈ U ∧ L d.symm ∉ U, g d = 0 := by
  let S := univ.filter (fun d => L d ∈ U)
  have hz : ∑ d ∈ S, g d = 0 := by
    rw [← sum_fiberwise_of_maps_to (g := L) (t := U) (fun d hd => (mem_filter.mp hd).2)]
    refine sum_eq_zero fun i hi => ?_
    have he : S.filter (fun d => L d = i) = univ.filter (fun d => L d = i) := by
      ext d
      simp only [S, mem_filter, mem_univ, true_and]
      exact and_iff_right_of_imp fun e => e.symm ▸ hi
    rw [he, h]
  have hi : ∑ d ∈ S with L d.symm ∈ U, g d = 0 := by
    refine sum_involution (fun d _ => d.symm) ?_ ?_ ?_ ?_
    · intro d _
      rw [rev, add_neg_cancel]
    · exact fun d _ _ => d.symm_ne
    · simp [S, and_comm]
    · exact fun d _ => d.symm_symm
  rw [← sum_filter_add_sum_filter_not S (fun d => L d.symm ∈ U), hi, zero_add] at hz
  simpa only [S, filter_filter] using hz

/-- A mod-two cycle (a set of darts annulling all mod-two gradients)
of odd size contains at least as many darts as the odd girth. -/
lemma odd_cut [DecidableEq V] {m : ℕ}
    (ho : ∀ x (w : G.Walk x x), w.IsCycle → Odd w.length → m ≤ w.length)
    (S : Finset G.Dart) (bal : ∀ b : V → ZMod 2, ∑ d ∈ S, (b d.fst - b d.snd) = 0)
    (odd : Odd S.card) : m ≤ S.card := by
  classical
  by_contra! hsmall
  let E := S.image Dart.edge
  let H := fromEdgeSet (↑E : Set (Sym2 V))
  have sub : H ≤ G := by
    intro x y hxy
    obtain ⟨d, _, e⟩ := mem_image.mp (show s(x,y) ∈ E from (fromEdgeSet_adj _).mp hxy |>.1)
    exact show s(x,y) ∈ G.edgeSet from e ▸ d.edge_mem
  have cap : H.edgeFinset.card ≤ S.card := by
    apply le_trans _ (show E.card ≤ S.card from card_image_le)
    apply card_le_card
    intro e he
    have := mem_edgeFinset.mp he
    unfold H at this
    rw [edgeSet_fromEdgeSet] at this
    exact this.1
  have col : H.Colorable 2 := by
    apply two_colorable_iff_forall_loop_even.mpr
    intro x w
    have zero := cycle_test (G := H) (fun _ => (1 : ZMod 2)) (fun _ => by decide)
    have h : (w.darts.map (fun _ => (1 : ZMod 2))).sum = 0 := by
      apply zero _ x w
      intro y p hp
      have even : Even p.length := by
        apply Nat.not_odd_iff_even.mp
        intro hodd
        have hmin := ho y (p.mapLe sub) ((Walk.isCycle_mapLe sub).mpr hp) (by simpa)
        rw [Walk.length_mapLe] at hmin
        exact hsmall.not_ge (hmin.trans (hp.isTrail.length_le_card_edgeFinset.trans cap))
      simpa [List.map_const', ZMod.natCast_eq_zero_iff, even_iff_two_dvd] using even
    simpa [List.map_const', ZMod.natCast_eq_zero_iff, even_iff_two_dvd] using h
  obtain ⟨c⟩ := col
  let b : V → ZMod 2 := fun v => ((c v).val : ZMod 2)
  have hc : ∀ d ∈ S, b d.fst - b d.snd = 1 := by
    intro d hd
    have adj : H.Adj d.fst d.snd :=
      (fromEdgeSet_adj _).mpr ⟨mem_image.mpr ⟨d,hd,rfl⟩, d.fst_ne_snd⟩
    exact (show ∀ i j : Fin 2, i ≠ j → (i.val : ZMod 2) - j.val = 1 by decide)
      _ _ (c.valid adj)
  have hz := bal b
  rw [sum_congr rfl hc, sum_const, nsmul_eq_mul, mul_one, ZMod.natCast_eq_zero_iff] at hz
  exact Nat.not_even_iff_odd.mpr odd (even_iff_two_dvd.mpr hz)

/-- Integrate a tension separately in every component. -/
lemma integrate (g : G.Dart → A) (rev : ∀ d, g d.symm = -g d)
    (hc : ∀ x (w : G.Walk x x), w.IsCycle → (w.darts.map g).sum = 0) :
    ∃ f : V → A, ∀ d : G.Dart, f d.snd - f d.fst = g d := by
  classical
  let root (x : V) := (G.connectedComponentMk x).out
  have reach (x : V) : G.Reachable (root x) x :=
    ConnectedComponent.exact (G.connectedComponentMk x).out_eq
  let p (x : V) := (reach x).some
  refine ⟨fun x => ((p x).darts.map g).sum, ?_⟩
  intro d
  have eq : root d.fst = root d.snd :=
    congrArg (fun c : G.ConnectedComponent => c.out) (ConnectedComponent.sound d.adj.reachable)
  let q := (p d.snd).reverse.copy rfl eq.symm
  have h := cycle_test g rev hc _ ((p d.fst).append (Walk.cons d.adj q))
  have hr : (q.darts.map g).sum = -((p d.snd).darts.map g).sum := by
    simp only [q, Walk.darts_copy, Walk.darts_reverse, List.map_reverse, List.sum_reverse,
      List.sum_neg, List.map_map, Function.comp_def, rev]
  simp only [Walk.darts_append, Walk.darts_cons, List.map_append, List.sum_append,
    List.map_cons, List.sum_cons, hr] at h
  change ((p d.fst).darts.map g).sum + (g d + -((p d.snd).darts.map g).sum) = 0 at h
  apply sub_eq_iff_eq_add.mpr
  rw [add_comm]
  exact (sub_eq_zero.mp (by simpa only [sub_eq_add_neg, add_assoc] using h :
    ((p d.fst).darts.map g).sum + g d - ((p d.snd).darts.map g).sum = 0)).symm

/-- Plane duality, with a face label on the left of each dart. Each face
boundary is closed mod 2. A directed Jordan cycle is precisely the set
of darts leaving a region of the dual (choose its left side). -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
    IsPlanar G → ∃ (r : ℕ) (L : G.Dart → Fin r),
      (∀ i (b : V → ZMod 2), ∑ d with L d = i, (b d.fst - b d.snd) = 0) ∧
      (∀ x (w : G.Walk x x), w.IsCycle → ∃ U : Finset (Fin r),
        w.darts.Perm (univ.filter (fun d => L d ∈ U ∧ L d.symm ∉ U)).toList)

/-- Odd-cut modulo orientation theorem for finite multigraphs, including
loops. Each pair d, t d represents one edge with ends L d and L (t d).
See Naserasr, arXiv:2611.08862, Theorem 1 and §7.1, all-negative case. -/
def H2 : Prop :=
  ∀ (k : ℕ), 1 ≤ k → ∀ (D : Type) [Fintype D] (t : D → D),
    Function.Involutive t → (∀ d, t d ≠ d) → ∀ (r : ℕ) (L : D → Fin r),
    (∀ U : Finset (Fin r),
      let s := univ.filter (fun d => L d ∈ U ∧ L (t d) ∉ U)
      Odd s.card → 4*k+3 ≤ s.card) →
    ∃ g : D → Fin (2*k+1), (∀ d, g (t d) = -g d) ∧
      (∀ d, g d = 1 ∨ g (t d) = 1) ∧ (∀ i, ∑ d with L d = i, g d = 0)

/-- The transfer works even without the restrictions on the minimal image,
the density of forests or the presence of a short even cycle. -/
theorem transfer (dual : H1) (orientation : H2)
    (k : ℕ) (hk : 1 ≤ k) [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hp : IsPlanar G)
    (ho : ∀ x (w : G.Walk x x), w.IsCycle → Odd w.length → 4*k+3 ≤ w.length) :
    Nonempty (G →g cycleGraph (2*k+1)) := by
  obtain ⟨r,L,bal,jordan⟩ := dual V G hp
  have large (U : Finset (Fin r)) :=
    odd_cut ho (univ.filter (fun d => L d ∈ U ∧ L d.symm ∉ U))
      (fun b => sum_cross L (fun d => b d.fst - b d.snd)
        (fun d => (neg_sub _ _).symm) (fun i => bal i b) U)
  obtain ⟨g,rev,unit,flow⟩ :=
    orientation k hk G.Dart Dart.symm Dart.symm_involutive Dart.symm_ne r L large
  have hc : ∀ x (w : G.Walk x x), w.IsCycle → (w.darts.map g).sum = 0 := by
    intro x w hw
    obtain ⟨U,hu⟩ := jordan x w hw
    rw [(hu.map g).sum_eq, Finset.sum_map_toList]
    exact sum_cross L g rev flow U
  obtain ⟨f,hf⟩ := integrate g rev hc
  refine ⟨⟨f, ?_⟩⟩
  intro x y hxy
  let d : G.Dart := ⟨(x,y), hxy⟩
  have one : (1 : Fin (2*k+1)).val = 1 := by
    rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]
  rw [cycleGraph_adj']
  rcases unit d with h | h
  · right
    exact (congrArg Fin.val ((hf d).trans h)).trans one
  · left
    exact (congrArg Fin.val ((hf d.symm).trans h)).trans one

theorem main : H1 → H2 → OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1.H1 := by
  intro h1 h2 k hk V _ _ G _ hp ho _ _ _
  exact transfer h1 h2 k hk (G := G) hp ho

end OMA.R_opg_mapping_planar_graphs_to_odd_cycles_R2_H1_R1_H1_R1
