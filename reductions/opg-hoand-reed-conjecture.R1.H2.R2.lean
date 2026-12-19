import OMAReductions.R_opg_hoand_reed_conjecture_R1

-- Reduction opg-hoand-reed-conjecture.R1.H2.R2 of step opg-hoand-reed-conjecture.R1.H2
-- Credit: @Falcury

namespace OMA.R_opg_hoand_reed_conjecture_R1_H2_R2

open OMA.S_opg_hoand_reed_conjecture Finset
open scoped Classical

-- The two lemmas below adapt @drobison00's orbit and viability arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edf149f077ea4431ddbf8d32f11a4742a85443c7/proofs/opg-hoand-reed-conjecture.R1.H1.lean#L29-L80
section
open Function Set
variable {V : Type} {G : Digraph V}

private theorem orbit {W : Type} [Finite W] [Nonempty W] (f : W → W) (hf : ∀ v, f v ≠ v) :
    ∃ (n : ℕ) (c : Fin n → W), 2 ≤ n ∧ Injective c ∧
      ∀ i, c (finRotate n i) = f (c i) := by
  classical
  let a := Classical.arbitrary W
  obtain ⟨i,j,heq,hij⟩ := Function.not_injective_iff.mp
    (not_injective_infinite_finite (fun n : ℕ => f^[n] a))
  have per {i j : ℕ} (hlt : i < j) (h : f^[i] a = f^[j] a) :
      f^[i] a ∈ periodicPts f := by
    apply mk_mem_periodicPts (n := j-i) (by omega)
    unfold IsPeriodicPt IsFixedPt
    rw [← iterate_add_apply, Nat.sub_add_cancel hlt.le, ← h]
  have ex : ∃ b, b ∈ periodicPts f := by
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact ⟨_, per hij heq⟩
    · exact ⟨_, per hij heq.symm⟩
  obtain ⟨b,hb⟩ := ex
  let n := minimalPeriod f b
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hb
  have hn2 : 2 ≤ n := by
    by_contra! small
    have one : minimalPeriod f b = 1 := by change n = 1; omega
    have h := iterate_minimalPeriod (f := f) (x := b)
    rw [one, iterate_one] at h
    exact hf b h
  refine ⟨n, fun i => f^[i.val] b, hn2, fun i j h => Fin.ext
    (iterate_eq_iterate_iff_of_lt_minimalPeriod i.isLt j.isLt |>.mp h), ?_⟩
  intro i
  have hi : (finRotate n i).val = (i.val+1)%n := by
    rw [finRotate_apply, Fin.val_add]
    simp [Nat.mod_eq_of_lt (by omega : 1<n)]
  dsimp only
  rw [hi, iterate_mod_minimalPeriod_eq, iterate_succ_apply']

private theorem viable_cycle [Finite V] (loop : ∀ v, ¬G.Adj v v) {S : Set V} (hs : S.Nonempty ∧ ∀ v ∈ S, ∃ w ∈ S, G.Adj v w) :
    ∃ (n : ℕ) (c : Fin n → V), IsDirectedCycle G c ∧ Set.range c ⊆ S := by
  classical
  let _ : Nonempty S := hs.1.to_subtype
  have step (u : S) : ∃ v : S, G.Adj u.val v.val := by
    obtain ⟨w,hw,he⟩ := hs.2 u u.property
    exact ⟨⟨w,hw⟩,he⟩
  choose f hf using step
  have fn (u : S) : f u ≠ u := by
    intro h
    have e := hf u
    rw [h] at e
    exact loop u e
  obtain ⟨n,c,hn,hc,hsucc⟩ := orbit f fn
  refine ⟨n, fun i => (c i).val, ⟨hn, Subtype.val_injective.comp hc, fun i => ?_⟩, ?_⟩
  · dsimp only
    rw [hsucc]; exact hf _
  · rintro _ ⟨i,rfl⟩; exact (c i).property

end

/-- Count shared incidences. At multiplicity d > 1, all d are shared,
and d ≤ 2(d-1). Singletons do not contribute. -/
private lemma leaf {V I : Type} [DecidableEq V] [DecidableEq I]
    (s : Finset I) (A : I → Finset V)
    (h : ∑ i ∈ s, (A i).card < (s.biUnion A).card + s.card) :
    ∃ i ∈ s, (A i ∩ (s.erase i).biUnion A).card ≤ 1 := by
  let U := s.biUnion A
  let B := fun i => A i ∩ (s.erase i).biUnion A
  have count (F : I → Finset V) (hf : ∀ i ∈ s, F i ⊆ U) :
      ∑ i ∈ s, (F i).card = ∑ x ∈ U, (s.filter fun i => x ∈ F i).card := by
    calc
      _ = ∑ i ∈ s, ∑ x ∈ U, if x ∈ F i then 1 else 0 := by
        refine sum_congr rfl fun i hi => ?_
        rw [sum_boole]
        congr 1
        ext x
        exact ⟨fun hx => mem_filter.mpr ⟨hf i hi hx, hx⟩, fun hx => (mem_filter.mp hx).2⟩
      _ = _ := by rw [sum_comm]; simp [sum_boole]
  have sub : ∀ i ∈ s, A i ⊆ U := fun i hi _ hx => mem_biUnion.mpr ⟨i, hi, hx⟩
  have bound : ∑ i ∈ s, (B i).card + 2 * U.card ≤ 2 * ∑ i ∈ s, (A i).card := by
    have hu : 2 * U.card = ∑ _x ∈ U, 2 := by simp [Nat.mul_comm]
    rw [count B (fun i hi => inter_subset_left.trans (sub i hi)), count A sub,
      hu,
      ← sum_add_distrib, mul_sum]
    refine sum_le_sum fun x hx => ?_
    let D := s.filter fun i => x ∈ A i
    let E := s.filter fun i => x ∈ B i
    change E.card + 2 ≤ 2 * D.card
    have le : E.card ≤ D.card := card_le_card (by
      intro i hi
      obtain ⟨hi, hxi⟩ := mem_filter.mp hi
      exact mem_filter.mpr ⟨hi, (mem_inter.mp hxi).1⟩)
    by_cases he : E.Nonempty
    · obtain ⟨i, hi⟩ := he
      obtain ⟨hi, hxi⟩ := mem_filter.mp hi
      obtain ⟨hai, hbi⟩ := mem_inter.mp hxi
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hbi
      have hd : 1 < D.card := one_lt_card.mpr
        ⟨j, mem_filter.mpr ⟨(mem_erase.mp hj).2, hxj⟩, i,
          mem_filter.mpr ⟨hi, hai⟩, (mem_erase.mp hj).1⟩
      omega
    · obtain ⟨i, hi, hxi⟩ := mem_biUnion.mp hx
      have hd : 0 < D.card := card_pos.mpr ⟨i, mem_filter.mpr ⟨hi, hxi⟩⟩
      rw [not_nonempty_iff_eq_empty.mp he, card_empty]
      omega
  by_contra! hbad
  have lower : 2 * s.card ≤ ∑ i ∈ s, (B i).card := by
    calc
      _ = ∑ _i ∈ s, 2 := by simp [Nat.mul_comm]
      _ ≤ _ := sum_le_sum fun i hi => hbad i hi
  change ∑ i ∈ s, (A i).card < U.card + s.card at h
  omega

private lemma ordering {V I : Type} [DecidableEq V] [DecidableEq I]
    (A : I → Finset V) (n : ℕ) (s : Finset I) (hn : s.card = n)
    (hs : ∀ t ⊆ s, t.Nonempty → ∑ i ∈ t, (A i).card < (t.biUnion A).card + t.card) :
    ∃ f : Fin n → I, (∀ j, f j ∈ s) ∧
      ∀ j x y, x ∈ A (f j) → y ∈ A (f j) →
        (∃ i, i < j ∧ x ∈ A (f i)) → (∃ i, i < j ∧ y ∈ A (f i)) → x = y := by
  induction n generalizing s with
  | zero => exact ⟨Fin.elim0, fun j => Fin.elim0 j, fun j => Fin.elim0 j⟩
  | succ n ih =>
    obtain ⟨a, ha, hl⟩ := leaf s A (hs s (Subset.refl _) (card_pos.mp (by omega)))
    obtain ⟨f, hf, he⟩ := ih (s.erase a) (by rw [card_erase_of_mem ha, hn]; omega)
      (fun t ht => hs t (ht.trans (erase_subset _ _)))
    let g : Fin (n+1) → I := Fin.lastCases a f
    have gc (i : Fin n) : g i.castSucc = f i := by simp [g]
    have gl : g (Fin.last n) = a := by simp [g]
    have earlier (j : Fin (n+1)) (v : V) (h : ∃ i, i < j ∧ v ∈ A (g i)) :
        ∃ i : Fin n, i.castSucc < j ∧ v ∈ A (f i) := by
      obtain ⟨i, hi, hvi⟩ := h
      cases i using Fin.lastCases with
      | last => exact False.elim ((not_lt_of_ge (Fin.le_last j)) hi)
      | cast i => exact ⟨i, hi, by rwa [gc] at hvi⟩
    refine ⟨g, ?_, ?_⟩
    · intro j
      cases j using Fin.lastCases with
      | last => rwa [gl]
      | cast i => rw [gc]; exact (mem_erase.mp (hf i)).2
    intro j x y hx hy hxi hyi
    obtain ⟨i, hi, hix⟩ := earlier j x hxi
    obtain ⟨l, hl', hly⟩ := earlier j y hyi
    cases j using Fin.lastCases with
    | last =>
      rw [gl] at hx hy
      exact card_le_one.mp hl x (mem_inter.mpr ⟨hx, mem_biUnion.mpr ⟨f i, hf i, hix⟩⟩)
        y (mem_inter.mpr ⟨hy, mem_biUnion.mpr ⟨f l, hf l, hly⟩⟩)
    | cast j =>
      rw [gc] at hx hy
      exact he j x y hx hy ⟨i, Fin.castSucc_lt_castSucc_iff.mp hi, hix⟩
        ⟨l, Fin.castSucc_lt_castSucc_iff.mp hl', hly⟩

/-- Three viable sets in a system with exactly three choices at each point.
For each pair the overlap has size at most one. Across the triple,
the number of incidences beyond the first at each vertex totals at most two. -/
def H1 : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (D : V → Finset V),
    (∀ v, (D v).card = 3) → (∀ v, v ∉ D v) →
    ∃ A : Fin 3 → Finset V,
      (∀ i, (A i).Nonempty ∧ ∀ v ∈ A i, ∃ w ∈ A i, w ∈ D v) ∧
      ∀ t : Finset (Fin 3), t.Nonempty → ∑ i ∈ t, (A i).card < (t.biUnion A).card + t.card

/-- For larger choice sets, find unordered nonempty subsets with
an internal successor for every member, satisfying the incidence bound
on every nonempty subfamily. -/
def H2 : Prop :=
  ∀ k : ℕ, 4 ≤ k →
  ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (D : V → Finset V),
    (∀ v, (D v).card = k) → (∀ v, v ∉ D v) →
    ∃ A : Fin k → Finset V,
      (∀ i, (A i).Nonempty ∧ ∀ v ∈ A i, ∃ w ∈ A i, w ∈ D v) ∧
      ∀ t : Finset (Fin k), t.Nonempty → ∑ i ∈ t, (A i).card < (t.biUnion A).card + t.card

theorem main : H1 → H2 → OMA.R_opg_hoand_reed_conjecture_R1.H2 := by
  intro h1 h2 V inst ne G dec k hk hl hd
  classical
  have build : ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (D : V → Finset V),
        (∀ v, (D v).card = k) → (∀ v, v ∉ D v) →
        ∃ A : Fin k → Finset V,
          (∀ i, (A i).Nonempty ∧ ∀ v ∈ A i, ∃ w ∈ A i, w ∈ D v) ∧
          ∀ t : Finset (Fin k), t.Nonempty → ∑ i ∈ t, (A i).card < (t.biUnion A).card + t.card := by
    rcases eq_or_lt_of_le hk with h | h
    · subst k; exact h1
    · exact h2 k h
  have narrow (v : V) : ∃ T ⊆ univ.filter (G.Adj v), T.card = k :=
    exists_subset_card_eq (hd v)
  choose D hD hcard using narrow
  have edge {v w : V} (h : w ∈ D v) : G.Adj v w := (mem_filter.mp (hD v h)).2
  obtain ⟨A, ha, hs⟩ := build V D hcard (fun v hv => hl v (edge hv))
  obtain ⟨f, _, hf⟩ := ordering A k univ (by simp) (fun t _ => hs t)
  have cycle (j : Fin k) : ∃ (l : ℕ) (c : Fin l → V),
      IsDirectedCycle G c ∧ Set.range c ⊆ (A (f j) : Set V) := by
    apply viable_cycle hl
    obtain ⟨x, hx⟩ := (ha (f j)).1
    refine ⟨⟨x, hx⟩, ?_⟩
    intro v hv
    obtain ⟨w, hw, he⟩ := (ha (f j)).2 v hv
    exact ⟨w, hw, edge he⟩
  choose len C hc hsub using cycle
  refine ⟨len, C, hc, fun j => (Set.ncard_le_one_iff (Set.toFinite _)).mpr ?_⟩
  have prior {x : V} (hx : x ∈ ⋃ i, ⋃ (_ : i < j), Set.range (C i)) :
      ∃ i, i < j ∧ x ∈ A (f i) := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
    obtain ⟨hij, hxi⟩ := Set.mem_iUnion.mp hi
    exact ⟨i, hij, hsub i hxi⟩
  intro x y hx hy
  exact hf j x y (hsub j hx.1) (hsub j hy.1) (prior hx.2) (prior hy.2)

end OMA.R_opg_hoand_reed_conjecture_R1_H2_R2
