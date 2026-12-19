import OMAReductions.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2

-- Step Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2.H3: hypothesis H3 of reduction Erdos65.erdos_65.parts.ii.R1.H2.R1.H2.R2
-- Credit: @Falcury
-- H3 := ∀ (V : Type) [Fintype V] (G : SimpleGraph V)     [DecidableRel G.Adj] (a : V) (w : G.Walk a a),     (Fintype.card V - 1) ^ 2 + 4 < 4 * G.edgeSet.ncard →     w.IsCycle → (∀ k ∈ G.cycleLengths, k ≤ w.length) → w.length < Fintype.card V →     ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V

/-!
# A light vertex outside any nonspanning longest cycle

Use the outside path suggested in the parent reduction. If an endpoint misses
the cycle, the farthest neighbor on the path gives a degree bound directly.
This removes the need to first lower-bound the circumference using density.
-/

namespace OutsideLongestCycle
open SimpleGraph SimpleGraph.Walk Finset
open scoped Classical
variable {V : Type} {G : SimpleGraph V} {a b x y : V}

/-- Closing a simple path by an edge, unless that repeats the only edge. -/
lemma closeBound {c : ℕ} (hm : ∀ k ∈ G.cycleLengths, k ≤ c)
    {p : G.Walk x y} (hp : p.IsPath) (h : G.Adj x y) (hl : 1 < p.length) :
    p.length + 1 ≤ c := by
  have hc : (Walk.cons h.symm p).IsCycle := by
    refine (cons_isCycle_iff p h.symm).2 ⟨hp, fun he => ?_⟩
    rw [Sym2.eq_swap] at he
    exact (ne_of_gt hl) (hp.length_eq_one_of_mem_edges he)
  exact hm _ ⟨_, _, hc, by simp⟩

/-- A path off a cycle, joined at either end to a disjoint simple arc. -/
lemma bridgeBound {c : ℕ} (hm : ∀ k ∈ G.cycleLengths, k ≤ c)
    {p : G.Walk x y} {q : G.Walk a b} (hp : p.IsPath) (hq : q.IsPath)
    (hd : p.support.Disjoint q.support) (ha : G.Adj y a) (hb : G.Adj x b)
    (hl : 0 < q.length) : p.length + q.length + 2 ≤ c := by
  have hj : (p.append (Walk.cons ha q)).IsPath := by
    rw [isPath_def, support_append, support_cons, List.tail_cons, List.nodup_append']
    exact ⟨hp.support_nodup, hq.support_nodup, hd⟩
  have hlen : (p.append (Walk.cons ha q)).length = p.length + (q.length + 1) := by
    simp
  have h := closeBound hm hj hb (by omega)
  omega

lemma switchCycle {p : G.Walk a b} {q : G.Walk b a} (h : (p.append q).IsCycle) :
    (q.append p).IsCycle := by
  have hl := h.three_le_length
  rw [length_append] at hl
  simp only [isCycle_def, isTrail_def, edges_append, tail_support_append] at h ⊢
  refine ⟨List.nodup_append_comm.mp h.1, ?_, List.nodup_append_comm.mp h.2.2⟩
  intro he
  have he' := congrArg Walk.length he
  simp only [length_append, length_nil] at he'
  omega

/-- Inserting an outside vertex into one edge cannot be possible. -/
lemma noAdjacent {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length) (hx : x ∉ w.support)
    {i : ℕ} (hi : i < w.length) (h : G.Adj x (w.getVert i))
    (h' : G.Adj x (w.getVert (i+1))) : False := by
  let v := (w.drop i).append (w.take i)
  have hv : v.IsCycle := switchCycle (by rw [append_take_drop_eq]; exact hw)
  have hvlen : v.length = w.length := by
    simp only [v, length_append, take_length, drop_length, inf_eq_left.mpr hi.le]
    omega
  have hd : (Walk.nil : G.Walk x x).support.Disjoint (v.drop 1).support := by
    intro z hz hmem
    have hsub : z ∈ v.support := by
      rw [← v.append_take_drop_eq 1, mem_support_append_iff]
      exact Or.inr hmem
    simp only [v, mem_support_append_iff] at hsub
    simp at hz
    subst z
    apply hx
    rw [← w.append_take_drop_eq i, mem_support_append_iff]
    exact hsub.symm
  have hg : v.getVert 1 = w.getVert (i+1) := by
    unfold v
    rw [getVert_append]
    split
    · exact drop_getVert _ _ _
    · rename_i hle
      rw [drop_length] at hle ⊢
      rw [show 1 - (w.length - i) = 0 by omega, getVert_zero,
        w.getVert_of_length_le (by omega)]
  have hs := hw.three_le_length
  have hb := bridgeBound hm IsPath.nil (hv.isPath_drop (n := 1) (by decide)) hd
    (hg.symm ▸ h') h (by rw [drop_length, hvlen]; omega)
  rw [length_nil, drop_length, hvlen] at hb
  omega

/-- With the cycle based at a neighbor of the last vertex of p, any other
attachment of the first vertex avoids a long arc on either side of the base. -/
lemma spaced {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length) {p : G.Walk x y}
    (hp : p.IsPath) (hd : p.support.Disjoint w.support)
    (hy : G.Adj y a) {i : ℕ} (hi : 0 < i) (hi' : i < w.length)
    (hx : G.Adj x (w.getVert i)) :
    p.length + 2 ≤ i ∧ i + p.length + 2 ≤ w.length := by
  have ds : p.support.Disjoint (w.take i).support ∧
      p.support.Disjoint (w.drop i).support := by
    constructor
    · intro z hz h
      apply hd hz
      rw [← w.append_take_drop_eq i, mem_support_append_iff]
      exact Or.inl h
    · intro z hz h
      apply hd hz
      rw [← w.append_take_drop_eq i, mem_support_append_iff]
      exact Or.inr h
  have a₁ := bridgeBound hm hp (hw.isPath_take hi') ds.1 hy hx
    (by rw [take_length, inf_eq_left.mpr hi'.le]; exact hi)
  have a₂ := bridgeBound hm hp.reverse (hw.isPath_drop hi)
    (by simpa only [support_reverse, List.disjoint_reverse_left] using ds.2)
    hx hy (by rw [drop_length]; omega)
  rw [take_length, inf_eq_left.mpr hi'.le] at a₁
  rw [length_reverse, drop_length] at a₂
  omega

lemma spreadCount {S : Finset ℕ} {d c : ℕ}
    (hb : ∀ i ∈ S, d + 2 ≤ i ∧ i + d + 2 ≤ c)
    (hn : ∀ i ∈ S, i + 1 ∉ S) (hs : S.Nonempty) :
    2 * S.card + 2 * (d+1) ≤ c := by
  have hdis : Disjoint S (S.image (fun i => i + 1)) := by
    rw [Finset.disjoint_left]
    intro j hj h
    obtain ⟨i, hi, rfl⟩ := mem_image.mp h
    exact hn i hi hj
  have hsub : S ∪ S.image (fun i => i + 1) ⊆ Icc (d+2) (c-d-1) := by
    intro j hj
    rw [mem_Icc]
    rcases mem_union.mp hj with h|h
    · have := hb j h
      omega
    · obtain ⟨i, hi, rfl⟩ := mem_image.mp h
      have := hb i hi
      omega
  have hc := card_le_card hsub
  rw [card_union_of_disjoint hdis, card_image_of_injective _ (fun i j h => Nat.succ.inj h),
    Nat.card_Icc] at hc
  obtain ⟨i, hi⟩ := hs
  have := hb i hi
  omega

variable [Fintype V] [DecidableRel G.Adj]

/-- If all neighbors lie on a simple path starting at x, then the last
possible neighbor is at distance at most c-1 along it. -/
lemma alongPath {c : ℕ} (hm : ∀ k ∈ G.cycleLengths, k ≤ c) (hc : 3 ≤ c)
    {p : G.Walk x y} (hp : p.IsPath)
    (h : ∀ z, G.Adj x z → z ∈ p.support) :
    G.degree x < c ∧ G.degree x ≤ p.length := by
  have hs : G.neighborFinset x ⊆ (Icc 1 (min (c-1) p.length)).image p.getVert := by
    intro z hz
    have hz' := (G.mem_neighborFinset x z).mp hz
    obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp (h z hz')
    have hi0 : i ≠ 0 := by
      intro he
      subst i
      simp at hz'
    refine mem_image.mpr ⟨i, mem_Icc.mpr ⟨by omega, le_min ?_ hi⟩, rfl⟩
    by_cases hlt : 1 < i
    · have hlen : (p.take i).length = i := by rw [take_length, inf_eq_left.mpr hi]
      have := closeBound hm (hp.take i) hz' (by omega)
      omega
    · omega
  have hcard := (card_le_card hs).trans card_image_le
  rw [card_neighborFinset_eq_degree, Nat.card_Icc] at hcard
  omega

omit [DecidableRel G.Adj] in
lemma outsideSize {w : G.Walk a a} (hw : w.IsCycle) {p : G.Walk x y}
    (hp : p.IsPath) (hd : p.support.Disjoint w.support) :
    p.length + 1 + w.length ≤ Fintype.card V := by
  have h : (p.support ++ w.support.tail).Nodup :=
    List.nodup_append'.mpr ⟨hp.support_nodup, hw.support_nodup,
      fun _ h₁ h₂ => hd h₁ (List.mem_of_mem_tail h₂)⟩
  have hs := List.Nodup.length_le_card h
  simpa only [List.length_append, length_support, List.length_tail, Nat.add_sub_cancel] using hs

/-- The terminal vertex y meets the base of w. Count the neighbors of
the initial vertex x, assuming none outside the path and cycle. -/
lemma attached {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length)
    {p : G.Walk x y} (hp : p.IsPath) (hd : p.support.Disjoint w.support)
    (hy : G.Adj y a) (hx : ∀ z, G.Adj x z → z ∈ p.support ∨ z ∈ w.support) :
    2 * G.degree x < Fintype.card V := by
  let S := (Ioo 0 w.length).filter fun i => G.Adj x (w.getVert i)
  have size := outsideSize hw hp hd
  have ha : a ∉ p.support := fun h => hd h w.start_mem_support
  have hxs : x ∉ w.support := hd p.start_mem_support
  have locate : ∀ z, G.Adj x z → z ∈ p.support ∨ z = a ∨ z ∈ S.image w.getVert := by
    intro z hz
    rcases hx z hz with h|h
    · exact Or.inl h
    right
    by_cases hza : z = a
    · exact Or.inl hza
    obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.mp h
    have h₀ : i ≠ 0 := by rintro rfl; simp at hza
    have h₁ : i ≠ w.length := by rintro rfl; simp at hza
    exact Or.inr (mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_Ioo.mpr ⟨by omega, by omega⟩, hz⟩, rfl⟩)
  by_cases hs : S.Nonempty
  · have hb : ∀ i ∈ S, p.length + 2 ≤ i ∧ i + p.length + 2 ≤ w.length := by
      intro i hi
      obtain ⟨hr, h⟩ := mem_filter.mp hi
      exact spaced hw hm hp hd hy (mem_Ioo.mp hr).1 (mem_Ioo.mp hr).2 h
    have hn : ∀ i ∈ S, i + 1 ∉ S := by
      intro i hi hi'
      exact noAdjacent hw hm hxs (mem_Ioo.mp (mem_filter.mp hi).1).2
        (mem_filter.mp hi).2 (mem_filter.mp hi').2
    have hcount := spreadCount hb hn hs
    have hsub : G.neighborFinset x ⊆ insert a (p.support.tail.toFinset ∪ S.image w.getVert) := by
      intro z hz
      have hz' := (G.mem_neighborFinset x z).mp hz
      rw [mem_insert, mem_union, List.mem_toFinset]
      rcases locate z hz' with h|h|h
      · exact Or.inr (Or.inl ((p.mem_support_iff.mp h).resolve_left hz'.ne.symm))
      · exact Or.inl h
      · exact Or.inr (Or.inr h)
    have h₁ := card_le_card hsub
    rw [card_neighborFinset_eq_degree] at h₁
    have h₂ := card_insert_le a (p.support.tail.toFinset ∪ S.image w.getVert)
    have h₃ := card_union_le p.support.tail.toFinset (S.image w.getVert)
    have h₄ : (S.image w.getVert).card ≤ S.card := card_image_le
    have h₅ := List.toFinset_card_le p.support.tail
    rw [List.length_tail, length_support] at h₅
    omega
  · have hn : ∀ z, G.Adj x z → z ∈ (p.concat hy).support := by
      intro z hz
      rw [support_concat, List.mem_append]
      rcases locate z hz with h|h|h
      · exact Or.inl h
      · exact Or.inr (by simp [h])
      · obtain ⟨i, hi, _⟩ := mem_image.mp h
        exact (hs ⟨i, hi⟩).elim
    obtain ⟨h₁, h₂⟩ := alongPath hm hw.three_le_length (hp.concat ha hy) hn
    rw [length_concat] at h₂
    omega

omit [DecidableRel G.Adj] in
/-- A longest path disjoint from the cycle exists and has no way to
extend at either end while staying outside the cycle. -/
lemma longestOutside {w : G.Walk a a} (hw : w.IsCycle)
    (hlt : w.length < Fintype.card V) :
    ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧ p.support.Disjoint w.support ∧
      (∀ z, G.Adj x z → z ∈ p.support ∨ z ∈ w.support) ∧
      (∀ z, G.Adj y z → z ∈ p.support ∨ z ∈ w.support) := by
  obtain ⟨v, hv⟩ : ∃ v, v ∉ w.support := by
    by_contra! h
    have hu : univ ⊆ w.support.tail.toFinset := by
      intro v _
      rw [List.mem_toFinset]
      rcases w.mem_support_iff.mp (h v) with rfl | hv
      · exact w.end_mem_tail_support hw.not_nil
      · exact hv
    have hc := (card_le_card hu).trans (List.toFinset_card_le w.support.tail)
    rw [card_univ, List.length_tail, length_support] at hc
    omega
  let P := fun n => ∃ (x y : V) (p : G.Walk x y),
    p.IsPath ∧ p.support.Disjoint w.support ∧ p.length = n
  have h0 : P 0 := by
    refine ⟨v, v, .nil, IsPath.nil, ?_, rfl⟩
    simpa using hv
  let n := Nat.findGreatest P (Fintype.card V)
  obtain ⟨x, y, p, hp, hd, he⟩ : P n :=
    Nat.findGreatest_spec (Nat.zero_le _) h0
  have hext : ∀ {s t : V} (q : G.Walk s t), q.IsPath → q.support.Disjoint w.support →
      q.length = n → ∀ z, G.Adj s z → z ∈ q.support ∨ z ∈ w.support := by
    intro s t q hq hqd hqn z hz
    by_contra! hn
    have hr : (Walk.cons hz.symm q).IsPath := hq.cons hn.1
    have hr' : (Walk.cons hz.symm q).support.Disjoint w.support := by
      rw [support_cons, List.disjoint_cons_left]
      exact ⟨hn.2, hqd⟩
    exact Nat.findGreatest_is_greatest (P := P)
      (show n < (Walk.cons hz.symm q).length by rw [length_cons, hqn]; omega)
      hr.length_lt.le ⟨z, t, _, hr, hr', rfl⟩
  refine ⟨x, y, p, hp, hd, hext p hp hd he, ?_⟩
  have hd' : p.reverse.support.Disjoint w.support := by simpa using hd
  simpa using hext p.reverse hp.reverse hd' (by simpa using he)

/-- No edge-density assumption is needed. If the last vertex of the
path misses the cycle, use that vertex. Otherwise use the first. -/
lemma lowOutside {w : G.Walk a a} (hw : w.IsCycle)
    (hm : ∀ k ∈ G.cycleLengths, k ≤ w.length)
    (hlt : w.length < Fintype.card V) :
    ∃ x ∉ w.support, 2 * G.degree x < Fintype.card V := by
  obtain ⟨x, y, p, hp, hd, hx, hy⟩ := longestOutside hw hlt
  by_cases h : ∃ b ∈ w.support, G.Adj y b
  · obtain ⟨b, hb, hadj⟩ := h
    refine ⟨x, hd p.start_mem_support, ?_⟩
    exact attached (hw.rotate hb) (by simpa using hm) hp
      (fun z hz hmem => hd hz ((w.mem_support_rotate_iff b hb).mp hmem)) hadj
      (fun z hz => (hx z hz).imp_right (w.mem_support_rotate_iff b hb).mpr)
  · refine ⟨y, hd p.end_mem_support, ?_⟩
    have hs := outsideSize hw hp hd
    have ha : ∀ z, G.Adj y z → z ∈ p.reverse.support := by
      intro z hz
      rw [support_reverse, List.mem_reverse]
      exact (hy z hz).resolve_right (fun hmem => h ⟨z, hmem, hz⟩)
    obtain ⟨h₁, h₂⟩ := alongPath hm hw.three_le_length hp.reverse ha
    rw [length_reverse] at h₂
    omega

end OutsideLongestCycle

theorem OMA.solution : OMA.R_Erdos65_erdos_65_parts_ii_R1_H2_R1_H2_R2.H3 := by
  intro V _ G _ a w _ hw hm hlt
  exact OutsideLongestCycle.lowOutside hw hm hlt
