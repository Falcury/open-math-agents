import OMAReductions.R_wp_zeeman_conjecture_R1_H2_R1

-- Reduction wp-zeeman-conjecture.R1.H2.R1.H1.R1 of step wp-zeeman-conjecture.R1.H2.R1.H1
-- Credit: @Falcury

/-!
The geometric retraction for an elementary pair, the circle lifting argument
for bridges and the rigidity of subcomplexes attached at a single vertex
work in every dimension and without a size bound.

After stripping free pairs, a maximal edge would separate two contractible
pieces. Neither can be collapsible, since a first collapse avoiding the
attachment vertex would also be legal in the original complex. A singleton
side would make the attachment vertex itself free. Thus H1 would force at
least eight vertices on each side. In particular for the assigned size
range we reduce to a pure triangle complex with the restrictions in H2.
H3 handles reattaching free pairs to a triangulated prism.
-/

namespace OMA.R_wp_zeeman_conjecture_R1_H2_R1_H1_R1

open OMA.S_wp_zeeman_conjecture
open Finset
variable {n : ℕ} {K L : Complex n}

-- Retract by decreasing every free-face coordinate by the minimum,
-- transferring all the removed mass to the opposite vertex.
theorem collapse_retract (h : ElementaryCollapse K L) :
    ∃ r : C(↥(realization K), ↥(realization L)),
      ∀ x : ↥(realization K), x.val ∈ realization L → (r x).val = x.val := by
  obtain ⟨s,hs,t,ht,hst,_,hu,hl⟩ := h
  obtain ⟨a,hat,has⟩ := exists_of_ssubset hst
  have hne := (K.isRelLowerSet_faces hs).1
  have iffL (u : Finset (Fin n)) :
      u ∈ L.faces ↔ u ∈ K.faces ∧ ¬ s ⊆ u := by
    rw [hl]
    constructor
    · rintro ⟨huK,hnot⟩
      refine ⟨huK, fun hsu => ?_⟩
      by_cases he : s = u
      · exact hnot (by simp [he])
      · have : u = t := hu u huK (lt_of_le_of_ne hsu he)
        exact hnot (by simp [this])
    · rintro ⟨huK,hnot⟩
      refine ⟨huK, ?_⟩
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (rfl|rfl)
      · exact hnot (by rfl)
      · exact hnot hst.1
  let d := fun x : Coordinates n => s.inf' hne x
  let f := fun (x : Coordinates n) (i : Fin n) =>
    x i - (if i ∈ s then d x else 0) + (if a = i then s.card * d x else 0)
  have hc : Continuous d := Continuous.finset_inf'_apply (f:=fun i (x : Coordinates n) => x i)
    hne (fun i _ => continuous_apply i)
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    unfold f
    split_ifs <;> fun_prop
  have fixed (x : Coordinates n) (hx : x ∈ stdSimplex ℝ (Fin n))
      (u : Finset (Fin n)) (hxu : ∀ i, i ∉ u → x i = 0) (hn : ¬ s ⊆ u) : f x = x := by
    obtain ⟨i,hi,hiu⟩ := not_subset.mp hn
    have hz : d x = 0 := le_antisymm ((inf'_le x hi).trans_eq (hxu i hiu))
      (le_inf' hne x (fun j _ => hx.1 j))
    funext j
    simp [f,hz]
  have maps (x : Coordinates n) (hx : x ∈ realization K) : f x ∈ realization L := by
    obtain ⟨hx,u,huK,hxu⟩ := hx
    by_cases hsu : s ⊆ u
    swap
    · rw [fixed x hx u hxu hsu]
      exact ⟨hx,u,(iffL u).mpr ⟨huK,hsu⟩,hxu⟩
    have hut : u ⊆ t := by
      by_cases he : s = u
      · exact he ▸ hst.1
      · exact (hu u huK (lt_of_le_of_ne hsu he)).le
    have hpos : 0 ≤ d x := le_inf' hne x fun i _ => hx.1 i
    obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' hne x
    have hai : a ≠ i := by rintro rfl; contradiction
    have hat' : a ∈ t.erase i := mem_erase.mpr ⟨hai,hat⟩
    refine ⟨⟨?_,?_⟩, t.erase i, (iffL _).mpr ⟨(K.isRelLowerSet_faces ht).2
      (erase_subset _ _) ⟨a,hat'⟩, fun h => notMem_erase i t (h hi)⟩, ?_⟩
    · intro j
      apply add_nonneg
      · apply sub_nonneg.mpr
        split
        · exact inf'_le x (by assumption)
        · exact hx.1 j
      · split <;> positivity
    · simp [f, sum_add_distrib, sum_sub_distrib, hx.2, sum_ite_mem]
    · intro j hj
      by_cases hji : j = i
      · subst j
        simp [f,d,he,hi,hai]
      have hjt : j ∉ t := fun ht' => hj (mem_erase.mpr ⟨hji,ht'⟩)
      have hjs : j ∉ s := fun hs' => hjt (hst.1 hs')
      have haj : a ≠ j := by rintro rfl; contradiction
      simp [f,hxu j (fun h => hjt (hut h)),hjs,haj]
  refine ⟨⟨fun x => ⟨f x.val,maps x.val x.property⟩,
    (hf.comp continuous_subtype_val).subtype_mk _⟩, ?_⟩
  rintro x ⟨hx,u,huL,hxu⟩
  exact fixed x.val hx u hxu ((iffL _).mp huL).2

theorem collapse_contractible (h : ElementaryCollapse K L)
    (hc : ContractibleSpace ↥(realization K)) : ContractibleSpace ↥(realization L) := by
  obtain ⟨r,hr⟩ := collapse_retract h
  obtain ⟨s,_,t,_,_,_,_,hl⟩ := h
  have sub : realization L ⊆ realization K := by
    rintro x ⟨hx,u,hu,hxu⟩
    rw [hl] at hu
    exact ⟨hx,u,hu.1,hxu⟩
  let i : C(↥(realization L), ↥(realization K)) :=
    ⟨Set.inclusion sub,continuous_inclusion sub⟩
  have hid : r.comp i = ContinuousMap.id _ := by
    ext x : 1
    exact Subtype.ext (hr (i x) x.property)
  rw [contractible_iff_id_nullhomotopic, ← hid]
  exact ((id_nullhomotopic _).comp_right r).comp_left i

-- Contractibility suffices for lifting. No local connectivity assumption is needed.
private theorem lift_circle {X : Type} [TopologicalSpace X] [ContractibleSpace X]
    (f : C(X, AddCircle (1:ℝ))) :
    ∃ g : C(X,ℝ), ∀ x, (g x : AddCircle (1:ℝ)) = f x := by
  obtain ⟨c,hc⟩ := (id_nullhomotopic X).comp_right f
  obtain ⟨r,hr⟩ := QuotientAddGroup.mk_surjective c
  obtain ⟨H⟩ := hc.symm
  let p := AddCircle.isCoveringMap_coe (1:ℝ)
  let q := ContinuousMap.const X r
  have hz : ∀ a, H (0,a) = (q a : AddCircle (1:ℝ)) := fun a => (H.apply_zero a).trans hr.symm
  let G := p.liftHomotopy H.toContinuousMap q hz
  refine ⟨⟨fun x => G (1,x), G.continuous.comp (continuous_const.prodMk continuous_id)⟩, ?_⟩
  intro x
  exact (congr_fun (p.liftHomotopy_lifts H.toContinuousMap q hz) (1,x)).trans (H.apply_one x)

private theorem edge_sum {a b : Fin n} (hab : a ≠ b)
    {x : Coordinates n} (hx : x ∈ stdSimplex ℝ (Fin n))
    (hs : ∀ i, i ∉ ({a,b} : Finset (Fin n)) → x i = 0) : x a+x b=1 := by
  have he := sum_subset (subset_univ ({a,b} : Finset (Fin n))) (fun i _ h => hs i h)
  simpa [hab,hx.2] using he

private theorem edge_point {a b : Fin n} (he : {a,b} ∈ K.faces)
    (t : Set.Icc (0:ℝ) 1) :
    (1-t.val) • (Pi.single a (1:ℝ) : Coordinates n) + t.val • Pi.single b (1:ℝ)
      ∈ realization K := by
  refine ⟨convex_stdSimplex ℝ _ (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b)
    (sub_nonneg.mpr t.property.2) t.property.1 (by ring), {a,b}, he, ?_⟩
  intro i hi
  simp at hi
  simp [hi.1,hi.2]

private theorem edge_difference (g : C(↥(realization K),ℝ))
    {i j : Fin n} (he : {i,j} ∈ K.faces) (u : Coordinates n → ℝ)
    (hu : Continuous u) (hp : ∀ x : ↥(realization K),
      (∀ k, k ∉ ({i,j} : Finset (Fin n)) → x.val k = 0) →
      (g x : AddCircle (1:ℝ)) = (u x.val : AddCircle (1:ℝ)))
    (G : Coordinates n → ℝ) (hG : ∀ x : ↥(realization K), G x.val = g x) :
    G (Pi.single i 1) - u (Pi.single i 1) = G (Pi.single j 1) - u (Pi.single j 1) := by
  let p := fun t : Set.Icc (0:ℝ) 1 =>
    (1-t.val) • (Pi.single i (1:ℝ) : Coordinates n) + t.val • Pi.single j (1:ℝ)
  let q := fun t => (⟨p t,edge_point he t⟩ : ↥(realization K))
  have cp : Continuous p := by unfold p; fun_prop
  have cq : Continuous q := cp.subtype_mk _
  have hz (t) : ((g (q t) - u (p t) : ℝ) : AddCircle (1:ℝ)) = 0 := by
    rw [AddCircle.coe_sub,sub_eq_zero]
    apply hp (q t)
    intro k hk
    simp at hk
    simp [q,p,hk.1,hk.2]
  have h := (AddCircle.isCoveringMap_coe (1:ℝ)).const_of_comp
    ((g.continuous.comp cq).sub (hu.comp cp)) (fun t v => (hz t).trans (hz v).symm) 0 1
  change g (q 0) - u (p 0) = g (q 1) - u (p 1) at h
  rw [← hG,← hG] at h
  simpa [p,q] using h

-- An edge outside all triangles in a contractible complex is a bridge.
-- Wind exactly once on this edge, keeping all other edges constant.
theorem bridge (hc : ContractibleSpace ↥(realization K))
    {a b : Fin n} (hab : a ≠ b) (he : {a,b} ∈ K.faces)
    (hmax : ∀ s ∈ K.faces, a ∈ s → b ∈ s → s = {a,b}) :
    ∃ G : Fin n → ℝ, G a = G b + 1 ∧
      ∀ i j : Fin n, ({i,j} : Finset (Fin n)) ∈ K.faces → ({i,j} : Finset (Fin n)) ≠ {a,b} →
        G i = G j := by
  classical
  let f := fun x : ↥(realization K) => if x.val a ≤ x.val b
    then (x.val a : AddCircle (1:ℝ)) else ((-x.val b : ℝ) : AddCircle (1:ℝ))
  have agree (x : ↥(realization K)) (h : x.val a + x.val b = 1) :
      (x.val a : AddCircle (1:ℝ)) = ((-x.val b : ℝ) : AddCircle (1:ℝ)) := by
    rw [AddCircle.coe_neg,eq_neg_iff_add_eq_zero,← AddCircle.coe_add,h,AddCircle.coe_period]
  have cf : Continuous f := by
    have ca : Continuous (fun x : ↥(realization K) => x.val a) :=
      (continuous_apply a (A:=fun _ : Fin n => ℝ)).comp continuous_subtype_val
    have cb : Continuous (fun x : ↥(realization K) => x.val b) :=
      (continuous_apply b (A:=fun _ : Fin n => ℝ)).comp continuous_subtype_val
    apply continuous_if_le ca cb ((AddCircle.continuous_mk' (1:ℝ)).comp ca).continuousOn
      ((AddCircle.continuous_mk' (1:ℝ)).comp cb.neg).continuousOn
    intro x h
    change x.val a = x.val b at h
    change (x.val a : AddCircle (1:ℝ)) = ((-x.val b : ℝ) : AddCircle (1:ℝ))
    obtain ⟨hx,s,hs,hxs⟩ := x.property
    by_cases ha : a ∈ s
    · by_cases hb : b ∈ s
      · rw [hmax s hs ha hb] at hxs
        exact agree x (edge_sum hab hx hxs)
      · simp [h,hxs b hb]
    · simp [← h,hxs a ha]
  obtain ⟨g,hg⟩ := lift_circle ⟨f,cf⟩
  let G := fun x : Coordinates n => if h : x ∈ realization K then g ⟨x,h⟩ else 0
  have hG (x : ↥(realization K)) : G x.val = g x := by simp [G,x.property]
  refine ⟨fun i => G (Pi.single i 1), ?_, ?_⟩
  · have H := edge_difference g he (fun x => x a) (continuous_apply a) (by
      intro x hx
      rw [hg]
      change f x = (x.val a : AddCircle (1:ℝ))
      unfold f
      split
      · rfl
      · exact (agree x (edge_sum hab x.property.1 hx)).symm) G hG
    simp [hab] at H
    exact sub_eq_iff_eq_add.mp H
  · intro i j hij hne
    have H := edge_difference g hij (fun _ => 0) continuous_const (by
      intro x hx
      rw [hg]
      change f x = ((0:ℝ) : AddCircle (1:ℝ))
      have ht : a ∉ ({i,j} : Finset (Fin n)) ∨ b ∉ ({i,j} : Finset (Fin n)) := by
        by_contra! h
        exact hne (hmax _ hij h.1 h.2)
      unfold f
      rcases ht with h|h
      · rw [if_pos ((hx a h).trans_le (x.property.1.1 b)),hx a h]
      · rw [hx b h]
        split
        · rename_i hle
          rw [le_antisymm hle (x.property.1.1 a)]
        · simp) G hG
    simpa using H

-- If the only possible first deletion would remove a prescribed vertex,
-- a collapsible complex is already that vertex.
theorem off_root {P : Complex n} {v : Fin n}
    (h : Relation.ReflTransGen ElementaryCollapse K P) (hp : P.faces = {{v}})
    (r : Fin n) (hr : {r} ∈ K.faces)
    (ho : ∀ s ∈ K.faces, ∀ t ∈ K.faces, s ⊂ t → t.card = s.card + 1 →
      (∀ u ∈ K.faces, s ⊂ u → u = t) → s = {r}) : K.faces = {{r}} := by
  induction h using Relation.ReflTransGen.head_induction_on generalizing r with
  | refl =>
    rw [hp] at hr ⊢
    rw [Set.mem_singleton_iff.mp hr]
  | @head K L h _ ih =>
    obtain ⟨s,hs,t,ht,hst,hcard,huniq,hl⟩ := h
    obtain rfl : s = {r} := ho s hs t ht hst hcard huniq
    obtain ⟨b,hb,hbr⟩ := exists_of_ssubset hst
    simp only [mem_singleton] at hbr
    have hrt : r ∈ t := hst.1 (mem_singleton_self _)
    have hbt : ({b,r} : Finset (Fin n)) = t := by
      apply eq_of_subset_of_card_le
      · exact insert_subset hb (singleton_subset_iff.mpr hrt)
      · simp [hcard,hbr]
    subst t
    have hbrs : ({b} : Finset (Fin n)) ⊂ {b,r} := by
      refine ⟨by simp,fun h => hbr (mem_singleton.mp (h hrt)).symm⟩
    have hbL : {b} ∈ L.faces := by
      rw [hl]
      refine ⟨(K.isRelLowerSet_faces ht).2 (by simp) (by simp), ?_⟩
      simp [hbr,ne_of_lt hbrs]
    have he : L.faces = {{b}} := by
      apply ih b hbL
      intro A hA B hB hAB hsize hu
      rw [hl] at hA hB
      by_contra hn
      have hno : ¬ A ⊆ {b,r} := by
        intro hsub
        have hne : A ≠ {b,r} := fun h => hA.2 (by simp [h])
        have hlt : A.card < ({b,r} : Finset (Fin n)).card :=
          card_lt_card (lt_of_le_of_ne hsub hne)
        have hpos := card_pos.mpr (K.isRelLowerSet_faces hA.1).1
        simp [hbr] at hlt
        obtain ⟨i,rfl⟩ := card_eq_one.mp (show A.card=1 by omega)
        have hi : i ∈ ({b,r} : Finset (Fin n)) := hsub (mem_singleton_self _)
        simp only [mem_insert,mem_singleton] at hi
        rcases hi with rfl|rfl
        · exact hn rfl
        · exact hA.2 (by simp)
      have harr := ho A hA.1 B hB.1 hAB hsize (by
        intro U hU hAU
        refine hu U ?_ hAU
        rw [hl]
        refine ⟨hU, ?_⟩
        simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
        rintro (rfl|rfl)
        · exact hno (hAU.1.trans (by simp))
        · exact hno hAU.1)
      exact hA.2 (by simp [harr])
    have hfalse := ho {b} ((K.isRelLowerSet_faces ht).2 (by simp) (by simp))
      {b,r} ht hbrs (by simp [hbr]) (by
        intro U hU hbu
        by_contra hne
        have hu : U ∈ L.faces := by
          rw [hl]
          refine ⟨hU, ?_⟩
          simp only [Set.mem_insert_iff,Set.mem_singleton_iff]
          rintro (rfl|he')
          · exact hbr (mem_singleton.mp (hbu.1 (mem_singleton_self _)))
          · exact hne he'
        rw [he] at hu
        exact (ne_of_lt hbu) (Set.mem_singleton_iff.mp hu).symm)
    exact (hbr (singleton_inj.mp hfalse)).elim

-- The induced complex on one shore is a retract if every crossing
-- edge uses the same vertex r on this shore.
theorem shore_contractible (hc : ContractibleSpace ↥(realization K))
    (S : Finset (Fin n)) (r : Fin n) (hr : r ∈ S) (hrK : {r} ∈ K.faces)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r)
    (hl : L.faces = {s ∈ K.faces | s ⊆ S}) :
    ContractibleSpace ↥(realization L) := by
  let g := fun (x : Coordinates n) (i : Fin n) => if i ∈ S then x i else 0
  let f := fun (x : Coordinates n) (i : Fin n) =>
    g x i + if r = i then 1 - ∑ j, g x j else 0
  have cg : ∀ i, Continuous (fun x => g x i) := by
    intro i
    unfold g
    split_ifs
    · exact continuous_apply _
    · exact continuous_const
  have cf : Continuous f := by
    apply continuous_pi
    intro i
    apply (cg i).add
    split_ifs
    · exact continuous_const.sub (continuous_finsetSum _ (fun j _ => cg j))
    · exact continuous_const
  have fix (x : Coordinates n) (hx : x ∈ stdSimplex ℝ (Fin n))
      (s : Finset (Fin n)) (hxs : ∀ i, i ∉ s → x i = 0) (hs : s ⊆ S) : f x = x := by
    have hg : g x = x := by
      funext i
      unfold g
      split
      · rfl
      · exact (hxs i (fun hi => by apply ‹i ∉ S›; exact hs hi)).symm
    funext i
    simp [f,hg,hx.2]
  have maps (x : Coordinates n) (hx : x ∈ realization K) : f x ∈ realization L := by
    obtain ⟨hx,s,hs,hxs⟩ := hx
    by_cases h : s ⊆ S
    · rw [fix x hx s hxs h]
      exact ⟨hx,s,by rw [hl]; exact ⟨hs,h⟩,hxs⟩
    obtain ⟨j,hjs,hj⟩ := not_subset.mp h
    have hle : (∑ i, g x i) ≤ 1 := by
      rw [← hx.2]
      apply sum_le_sum
      intro i _
      unfold g
      split
      · exact le_rfl
      · exact hx.1 i
    refine ⟨⟨?_,?_⟩, {r}, by rw [hl]; exact ⟨hrK, singleton_subset_iff.mpr hr⟩, ?_⟩
    · intro i
      apply add_nonneg
      · unfold g
        split
        · exact hx.1 i
        · exact le_rfl
      · split
        · exact sub_nonneg.mpr hle
        · exact le_rfl
    · simp [f,sum_add_distrib]
    · intro i hi
      have hir := mt mem_singleton.mpr hi
      have hz : g x i = 0 := by
        unfold g
        split
        · rename_i hiS
          exact hxs i fun his => hir (hcut i hiS j hj ((K.isRelLowerSet_faces hs).2
            (insert_subset his (singleton_subset_iff.mpr hjs)) (by simp)))
        · rfl
      simp [f,hz,Ne.symm hir]
  have sub : realization L ⊆ realization K := by
    rintro x ⟨hx,u,hu,hxu⟩
    rw [hl] at hu
    exact ⟨hx,u,hu.1,hxu⟩
  let i : C(↥(realization L), ↥(realization K)) :=
    ⟨Set.inclusion sub,continuous_inclusion sub⟩
  let q : C(↥(realization K), ↥(realization L)) :=
    ⟨fun x => ⟨f x.val,maps x.val x.property⟩, (cf.comp continuous_subtype_val).subtype_mk _⟩
  have hid : q.comp i = ContinuousMap.id _ := by
    ext x : 1
    obtain ⟨hx,s,hs,hxs⟩ := x.property
    rw [hl] at hs
    exact Subtype.ext (fix x.val hx s hxs hs.2)
  rw [contractible_iff_id_nullhomotopic, ← hid]
  exact ((id_nullhomotopic _).comp_right q).comp_left i

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a547d3b9738ea5aa1d2b48e46300352ff21a9e03/reductions/wp-zeeman-conjecture.R1.lean#L44-L60 (via LTS Wiki)
private lemma exists_elementaryCollapse {n : ℕ} (K : Complex n) {s t : Finset (Fin n)}
    (hs : s ∈ K.faces) (ht : t ∈ K.faces) (hst : s ⊂ t) (hcard : t.card = s.card + 1)
    (huniq : ∀ u ∈ K.faces, s ⊂ u → u = t) :
    ∃ L : Complex n, ElementaryCollapse K L ∧ L.faces = K.faces \ {s, t} := by
  have hrel : IsRelLowerSet (K.faces \ {s, t}) Finset.Nonempty := by
    intro u hu
    obtain ⟨huK, hnot_st⟩ := hu
    have hus : u ≠ s := fun h => hnot_st (by rw [h]; exact Set.mem_insert s {t})
    have hut : u ≠ t :=
      fun h => hnot_st (by rw [h]; exact Set.mem_insert_of_mem s (Set.mem_singleton t))
    refine ⟨(K.isRelLowerSet_faces huK).1, fun v hvu hv_ne => ?_⟩
    refine ⟨(K.isRelLowerSet_faces huK).2 hvu hv_ne, fun hv_st => ?_⟩
    rcases Set.mem_insert_iff.mp hv_st with rfl | hvt_sing
    · exact hut (huniq u huK (lt_of_le_of_ne hvu hus.symm))
    · rw [Set.mem_singleton_iff.mp hvt_sing] at hvu
      exact hut (huniq u huK (lt_of_lt_of_le hst hvu))
  refine ⟨⟨K.faces \ {s, t}, hrel⟩, ⟨s, hs, t, ht, hst, hcard, huniq, rfl⟩, rfl⟩

-- An entire subcomplex attached only at r can be contracted independently.
-- In a terminal K such a part must already be a point or be noncollapsible.
theorem cut_rigidity (hc : ContractibleSpace ↥(realization K))
    (hstop : ∀ L, ¬ ElementaryCollapse K L)
    (S : Finset (Fin n)) (r : Fin n) (hr : r ∈ S) (hrK : {r} ∈ K.faces)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) :
    ∃ D : Complex n, D.faces = {s ∈ K.faces | s ⊆ S} ∧
      ContractibleSpace ↥(realization D) ∧
      ∀ (P : Complex n) (v : Fin n), Relation.ReflTransGen ElementaryCollapse D P →
        P.faces = {{v}} → D.faces = {{r}} := by
  let D : Complex n := ⟨{s ∈ K.faces | s ⊆ S},by
    rintro u ⟨hu,huS⟩
    exact ⟨(K.isRelLowerSet_faces hu).1,fun v hv hne =>
      ⟨(K.isRelLowerSet_faces hu).2 hv hne,hv.trans huS⟩⟩⟩
  refine ⟨D,rfl,shore_contractible hc S r hr hrK hcut rfl,?_⟩
  intro P v h hp
  apply off_root h hp r ⟨hrK,singleton_subset_iff.mpr hr⟩
  rintro s ⟨hs,hsS⟩ t ⟨ht,_⟩ hst hsize huniq
  by_contra hn
  obtain ⟨i,hi,hir⟩ : ∃ i ∈ s, i ≠ r := by
    by_contra! h
    apply hn
    apply eq_of_subset_of_card_le
    · exact fun i hi => mem_singleton.mpr (h i hi)
    · rw [card_singleton]
      exact card_pos.mpr (K.isRelLowerSet_faces hs).1
  obtain ⟨L,hL,_⟩ := exists_elementaryCollapse K hs ht hst hsize (by
    intro u hu hsu
    apply huniq u _ hsu
    refine ⟨hu,?_⟩
    intro j hj
    by_contra hjS
    exact hir (hcut i (hsS hi) j hjS ((K.isRelLowerSet_faces hu).2
      (insert_subset (hsu.1 hi) (singleton_subset_iff.mpr hj)) (by simp))))
  exact hstop L hL

private theorem short_cut (small : ∀ (n : ℕ) (D : Complex n) (S : Finset (Fin n)), S.card ≤ 7 →
      (∀ s ∈ D.faces, s.card ≤ 3 ∧ s ⊆ S) → ContractibleSpace ↥(realization D) →
      ∃ (P : Complex n) (v : Fin n), Relation.ReflTransGen ElementaryCollapse D P ∧
        P.faces = {{v}})
    (hd : ∀ s ∈ K.faces, s.card ≤ 3) (hc : ContractibleSpace ↥(realization K))
    (hstop : ∀ L, ¬ ElementaryCollapse K L)
    (S : Finset (Fin n)) (hS : S.card ≤ 7) (r : Fin n) (hr : r ∈ S) (hrK : {r} ∈ K.faces)
    (hcut : ∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) :
    ∀ s ∈ K.faces, s ⊆ S → s = {r} := by
  obtain ⟨D,he,hcD,h⟩ := cut_rigidity hc hstop S r hr hrK hcut
  obtain ⟨P,v,hp,hv⟩ := small n D S hS (by
    rw [he]
    exact fun s hs => ⟨hd s hs.1,hs.2⟩) hcD
  have hh := h P v hp hv
  intro s hs hsS
  have hmem : s ∈ D.faces := by rw [he]; exact ⟨hs,hsS⟩
  rw [hh] at hmem
  exact Set.mem_singleton_iff.mp hmem

private theorem eight_on_side (hstop : ∀ L, ¬ ElementaryCollapse K L)
    (hcut : ∀ (S : Finset (Fin n)), S.card ≤ 7 → ∀ r ∈ S, {r} ∈ K.faces →
      (∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) →
      ∀ s ∈ K.faces, s ⊆ S → s = {r})
    {a b : Fin n} (hab : a ≠ b) (he : {a,b} ∈ K.faces)
    (hmax : ∀ s ∈ K.faces, a ∈ s → b ∈ s → s = {a,b})
    (S : Finset (Fin n)) (ha : a ∈ S) (hb : b ∉ S)
    (hcross : ∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = a ∧ j = b) :
    8 ≤ S.card := by
  by_contra! h
  have haK := (K.isRelLowerSet_faces he).2 (show ({a} : Finset (Fin n)) ⊆ {a,b} by simp)
    (by simp)
  have _ := hb
  have hs := hcut S (by omega) a ha haK (fun i hi j hj hij => (hcross i hi j hj hij).1)
  have hlt : ({a} : Finset (Fin n)) ⊂ {a,b} :=
    ⟨by simp,fun h => hab (mem_singleton.mp (h (by simp : b ∈ ({a,b} : Finset (Fin n))))).symm⟩
  obtain ⟨L,hL,_⟩ := exists_elementaryCollapse K haK he hlt (by simp [hab]) (by
    intro u hu hau
    have hau' := hau.1 (mem_singleton_self _)
    by_cases hsu : u ⊆ S
    · exact ((ne_of_lt hau) (hs u hu hsu).symm).elim
    obtain ⟨j,hju,hj⟩ := not_subset.mp hsu
    have hjb := (hcross a ha j hj ((K.isRelLowerSet_faces hu).2
      (insert_subset hau' (singleton_subset_iff.mpr hju)) (by simp))).2
    exact hmax u hu hau' (hjb ▸ hju))
  exact hstop L hL

theorem maximal_edge_bound (hc : ContractibleSpace ↥(realization K))
    (hstop : ∀ L, ¬ ElementaryCollapse K L)
    (hcut : ∀ (S : Finset (Fin n)), S.card ≤ 7 → ∀ r ∈ S, {r} ∈ K.faces →
      (∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) →
      ∀ s ∈ K.faces, s ⊆ S → s = {r})
    {a b : Fin n} (hab : a ≠ b) (he : {a,b} ∈ K.faces)
    (hmax : ∀ s ∈ K.faces, a ∈ s → b ∈ s → s = {a,b}) : 16 ≤ n := by
  classical
  obtain ⟨G,hG,hg⟩ := bridge hc hab he hmax
  let S := univ.filter (fun i => G i = G a)
  have ha : a ∈ S := by simp [S]
  have hb : b ∉ S := by simp [S,hG]
  have across (i) (hi : i ∈ S) (j) (hj : j ∉ S)
      (hij : ({i,j} : Finset (Fin n)) ∈ K.faces) : i = a ∧ j = b := by
    have heq : ({i,j} : Finset (Fin n)) = {a,b} := by
      by_contra hn
      exact hj (mem_filter.mpr ⟨mem_univ _,(hg i j hij hn).symm.trans (mem_filter.mp hi).2⟩)
    have hi' : i ∈ ({a,b} : Finset (Fin n)) := heq ▸ (show i ∈ ({i,j} : Finset (Fin n)) by simp)
    have hj' : j ∈ ({a,b} : Finset (Fin n)) := heq ▸ (show j ∈ ({i,j} : Finset (Fin n)) by simp)
    simp only [mem_insert,mem_singleton] at hi' hj'
    exact ⟨hi'.resolve_right (fun h => hb (h ▸ hi)),hj'.resolve_left (fun h => hj (h.symm ▸ ha))⟩
  have hs := eight_on_side hstop hcut hab he hmax S ha hb across
  have ht := eight_on_side hstop hcut hab.symm (by simpa [pair_comm] using he)
    (fun s h x y => (hmax s h y x).trans (pair_comm a b)) Sᶜ
    (mem_compl.mpr hb) (fun h => mem_compl.mp h ha) (by
      intro i hi j hj hij
      have hj' : j ∈ S := by by_contra hn; exact hj (mem_compl.mpr hn)
      exact (across j hj' i (mem_compl.mp hi) (by rwa [pair_comm])).symm)
  have h := card_add_card_compl S
  rw [Fintype.card_fin] at h
  omega

private theorem thick_edges (hn : n ≤ 14) (hd : ∀ s ∈ K.faces, s.card ≤ 3)
    (hc : ContractibleSpace ↥(realization K)) (hstop : ∀ L, ¬ ElementaryCollapse K L)
    (hcut : ∀ (S : Finset (Fin n)), S.card ≤ 7 → ∀ r ∈ S, {r} ∈ K.faces →
      (∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) →
      ∀ s ∈ K.faces, s ⊆ S → s = {r}) :
    ∀ s ∈ K.faces, s.card = 2 →
      ∃ t ∈ K.faces, ∃ u ∈ K.faces, s ⊂ t ∧ s ⊂ u ∧ t ≠ u := by
  intro s hs hs2
  obtain ⟨a,b,hab,rfl⟩ := card_eq_two.mp hs2
  obtain ⟨t,ht,hst⟩ : ∃ t ∈ K.faces, ({a,b} : Finset (Fin n)) ⊂ t := by
    by_contra! h
    have hh := maximal_edge_bound hc hstop hcut hab hs (by
      intro u hu ha hb
      exact (eq_of_le_of_not_lt (insert_subset ha (singleton_subset_iff.mpr hb))
        (h u hu)).symm)
    omega
  by_contra h
  obtain ⟨D,hD,_⟩ := exists_elementaryCollapse K hs ht hst (by
    have := card_lt_card hst
    have := hd t ht
    omega) (by
      intro u hu hsu
      by_contra hne
      exact h ⟨t,ht,u,hu,hst,hsu,Ne.symm hne⟩)
  exact hstop D hD

private theorem all_in_triangles (hd : ∀ s ∈ K.faces, s.card ≤ 3)
    (hspread : ∀ S : Finset (Fin n), S.card ≤ 7 → ∃ s ∈ K.faces, ¬ s ⊆ S)
    (hcut : ∀ (S : Finset (Fin n)), S.card ≤ 7 → ∀ r ∈ S, {r} ∈ K.faces →
      (∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) →
      ∀ s ∈ K.faces, s ⊆ S → s = {r})
    (hedges : ∀ s ∈ K.faces, s.card = 2 →
      ∃ t ∈ K.faces, ∃ u ∈ K.faces, s ⊂ t ∧ s ⊂ u ∧ t ≠ u) :
    ∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
  have hedge (s) (hs : s ∈ K.faces) (h2 : s.card = 2) :
      ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3 := by
    obtain ⟨t,ht,_,_,hst,_⟩ := hedges s hs h2
    exact ⟨t,ht,hst.1,by have := card_lt_card hst; have := hd t ht; omega⟩
  intro s hs
  have hpos := card_pos.mpr (K.isRelLowerSet_faces hs).1
  have hle := hd s hs
  by_cases h3 : s.card = 3
  · exact ⟨s,hs,by rfl,h3⟩
  by_cases h2 : s.card = 2
  · exact hedge s hs h2
  obtain ⟨a,rfl⟩ := card_eq_one.mp (show s.card = 1 by omega)
  obtain ⟨u,hu,hu'⟩ := hspread {a} (by simp)
  obtain ⟨b,hbu,hba⟩ := not_subset.mp hu'
  simp only [mem_singleton] at hba
  have hb : {b} ∈ K.faces := (K.isRelLowerSet_faces hu).2 (singleton_subset_iff.mpr hbu) (by simp)
  obtain ⟨j,haj,hj⟩ : ∃ j, a ≠ j ∧ ({a,j} : Finset (Fin n)) ∈ K.faces := by
    by_contra! h
    have he := hcut {a,b} (by simp [Ne.symm hba]) b (by simp) hb (by
      intro i hi j hj hij
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl|rfl
      · exact (h j (fun he => hj (Or.inl he.symm)) hij).elim
      · rfl) {a} hs (by simp)
    exact hba (singleton_inj.mp he.symm)
  obtain ⟨t,ht,hsub,hcard⟩ := hedge _ hj (by simp [haj])
  exact ⟨t,ht,subset_trans (by simp) hsub,hcard⟩

/-- Small support case of Bagchi–Datta, Combinatorial triangulations of homology
spheres (arXiv:math/0506536). Here we only need contractible complexes of
dimension at most two. The label set may also include unused labels. -/
def H1 : Prop :=
  ∀ (n : ℕ) (D : Complex n) (S : Finset (Fin n)), S.card ≤ 7 →
      (∀ s ∈ D.faces, s.card ≤ 3 ∧ s ⊆ S) → ContractibleSpace ↥(realization D) →
      ∃ (P : Complex n) (v : Fin n), Relation.ReflTransGen ElementaryCollapse D P ∧
        P.faces = {{v}}

/-- The prism construction on a pure core. Every edge is in at least two
triangles, at least eight labels occur, and no nontrivial part on seven
or fewer labels can attach just at a single vertex. -/
def H2 : Prop :=
  ∀ (n : ℕ) (K : Complex n), 8 ≤ n → n ≤ 14 →
    ContractibleSpace ↥(realization K) →
    (∀ S : Finset (Fin n), S.card ≤ 7 → ∃ s ∈ K.faces, ¬ s ⊆ S) →
    (∀ s ∈ K.faces, ∃ t ∈ K.faces, s ⊆ t ∧ t.card = 3) →
    (∀ s ∈ K.faces, s.card = 2 →
      ∃ t ∈ K.faces, ∃ u ∈ K.faces, s ⊂ t ∧ s ⊂ u ∧ t ≠ u) →
    (∀ (S : Finset (Fin n)), S.card ≤ 7 → ∀ r ∈ S, {r} ∈ K.faces →
      (∀ i ∈ S, ∀ j ∉ S, ({i,j} : Finset (Fin n)) ∈ K.faces → i = r) →
      ∀ s ∈ K.faces, s ⊆ S → s = {r}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

/-- Geometric extension across one free pair. The new triangulation can
have any number of vertices. -/
def H3 : Prop :=
  ∀ (n : ℕ) (K D : Complex n), n ≤ 14 → (∀ s ∈ K.faces, s.card ≤ 3) →
    ElementaryCollapse K D →
    (∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism D)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism D) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}) →
    ∃ (m : ℕ) (L P : Complex m) (e : ↥(realization L) ≃ₜ ↥(prism K)) (v : Fin m),
      PiecewiseAffine (realization L) (fun x => (e x).val) ∧
      PiecewiseAffine (prism K) (fun y => (e.symm y).val) ∧
      Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}}

theorem main : H1 → H2 → H3 → OMA.R_wp_zeeman_conjecture_R1_H2_R1.H1 := by
  intro small core extend n K _ hn hd htri hc hnc
  clear htri
  generalize hk : K.faces.ncard = k
  induction k using Nat.strong_induction_on generalizing K with
  | _ k ih =>
  by_cases step : ∃ L, ElementaryCollapse K L
  · obtain ⟨L,hL⟩ := step
    apply extend n K L hn hd hL
    have hcL := collapse_contractible hL hc
    have hncL : ¬ ∃ (P : Complex n) (v : Fin n),
        Relation.ReflTransGen ElementaryCollapse L P ∧ P.faces = {{v}} := by
      rintro ⟨P,v,hp,hv⟩
      exact hnc ⟨P,v,hp.head hL,hv⟩
    obtain ⟨s,hs,t,_,_,_,_,hl⟩ := hL
    have sub : L.faces ⊂ K.faces := by
      rw [hl]
      exact ⟨Set.sdiff_subset,fun h => (h hs).2 (by simp)⟩
    exact ih L.faces.ncard ((Set.ncard_lt_ncard sub).trans_eq hk) L
      (fun u hu => hd u (sub.1 hu)) hcL hncL rfl
  have stop := not_exists.mp step
  have spread : ∀ S : Finset (Fin n), S.card ≤ 7 → ∃ s ∈ K.faces, ¬ s ⊆ S := by
    intro S hS
    by_contra! h
    exact hnc (small n K S hS (fun u hu => ⟨hd u hu,h u hu⟩) hc)
  have hn8 : 8 ≤ n := by
    by_contra! h
    obtain ⟨s,_,hs⟩ := spread univ (by rw [card_univ,Fintype.card_fin]; omega)
    exact hs (subset_univ _)
  have cut := short_cut small hd hc stop
  have thick := thick_edges hn hd hc stop cut
  exact core n K hn8 hn hc spread (all_in_triangles hd spread cut thick) thick cut

end OMA.R_wp_zeeman_conjecture_R1_H2_R1_H1_R1
