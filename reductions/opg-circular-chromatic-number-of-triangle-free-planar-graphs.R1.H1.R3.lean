import OMAReductions.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1

-- Reduction opg-circular-chromatic-number-of-triangle-free-planar-graphs.R1.H1.R3 of step opg-circular-chromatic-number-of-triangle-free-planar-graphs.R1.H1
-- Credit: @Falcury

/-!
# Ghebleh–Zhu via odd face cuts

For an indexed dual multigraph, a (20,7)-flow is equivalent to an integer
discrepancy on faces, with prescribed parity and a family of cut bounds.
Use six copies of each edge in Hall's theorem. For at most four odd faces
we construct the discrepancy whenever every odd cut has size at least five.
The proof counts boundaries of four disjoint regions of three cuts.

The remaining steps are the topological passage from the drawing to the
indexed dual, and the discrepancy problem with at least six odd faces.
-/

namespace OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H1_R3

open Finset SimpleGraph
open OMA.S_opg_circular_chromatic_number_of_triangle_free_planar_graphs

variable {E F : Type} [Fintype E] [Fintype F] [DecidableEq F]

-- Allocate tokens to endpoints, with exact quotas. Hall's theorem on
-- copies of each vertex gives the assignment in the reverse direction.
lemma quota {I : Type} [Fintype I] (L R : I → F) (b : F → ℕ)
    (ht : ∑ v, b v = Fintype.card I)
    (h : ∀ S : Finset F, ∑ v ∈ S, b v ≤ #(univ.filter fun i => L i ∈ S ∨ R i ∈ S)) :
    ∃ f : I → F, (∀ i, f i = L i ∨ f i = R i) ∧
      ∀ v, #(univ.filter fun i => f i = v) = b v := by
  classical
  let J := Σ v, Fin (b v)
  let T (a : J) := univ.filter (fun i => L i = a.1 ∨ R i = a.1)
  have hall (U : Finset J) : #U ≤ #(U.biUnion T) := by
    let S := U.image Sigma.fst
    have hu : U ⊆ S.sigma (fun v => (univ : Finset (Fin (b v)))) := by
      intro a ha
      exact mem_sigma.mpr ⟨mem_image_of_mem _ ha,mem_univ _⟩
    have hc := card_le_card hu
    rw [Finset.card_sigma S (fun v => (univ : Finset (Fin (b v))))] at hc
    simp only [card_univ, Fintype.card_fin] at hc
    refine hc.trans ((h S).trans (card_le_card ?_))
    intro i hi
    rcases (mem_filter.mp hi).2 with hm|hm
    · obtain ⟨a,ha,he⟩ := mem_image.mp hm
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,Or.inl he.symm⟩⟩
    · obtain ⟨a,ha,he⟩ := mem_image.mp hm
      exact mem_biUnion.mpr ⟨a,ha,mem_filter.mpr ⟨mem_univ _,Or.inr he.symm⟩⟩
  obtain ⟨g,hg,hg'⟩ := (all_card_le_biUnion_card_iff_existsInjective' T).mp hall
  have hc : Fintype.card J = Fintype.card I := by
    simp [J,Fintype.card_sigma,ht]
  let e := Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg,hc⟩)
  refine ⟨fun i => (e.symm i).1,?_,?_⟩
  · intro i
    have hz : L (e (e.symm i)) = (e.symm i).1 ∨ R (e (e.symm i)) = (e.symm i).1 :=
      (mem_filter.mp (hg' (e.symm i))).2
    simpa only [Equiv.apply_symm_apply,eq_comm] using hz
  · intro v
    let r (a : Fin (b v)) := e ⟨v,a⟩
    have hinj : Function.Injective r := by
      intro a c h
      exact eq_of_heq (Sigma.mk.inj (e.injective h)).2
    have he : (univ.filter fun i => (e.symm i).1 = v) = univ.image r := by
      ext i
      obtain ⟨⟨w,a⟩,rfl⟩ := e.surjective i
      simp only [mem_filter,mem_univ,true_and,Equiv.symm_apply_apply,mem_image]
      constructor
      · rintro rfl; exact ⟨a,rfl⟩
      · rintro ⟨c,hc⟩
        exact (congrArg Sigma.fst (e.injective hc)).symm
    rw [he,card_image_of_injective _ hinj,card_univ,Fintype.card_fin]

lemma cast_filter {I : Type} [Fintype I] (P : I → Prop) [DecidablePred P] :
    ((#(univ.filter P) : ℕ) : ℤ) = ∑ i, if P i then (1:ℤ) else 0 := by
  rw [← sum_filter]
  simp

lemma count_tokens (L R : E → F) (s d : F → ℤ)
    (hd : ∀ v, d v = ∑ e, ((if L e = v then (1:ℤ) else 0) +
      (if R e = v then 1 else 0)))
    (S : Finset F) :
    (∑ v ∈ S, (3*d v+10*s v)) =
      6 * (#(univ.filter fun e => L e ∈ S ∨ R e ∈ S) : ℤ) +
      10*(∑ v ∈ S, s v) -
      3*(∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1) := by
  rw [sum_add_distrib,← mul_sum,← mul_sum,cast_filter]
  simp_rw [hd]
  rw [sum_comm (s := S) (t := univ)]
  suffices hh : 3*(∑ e, ∑ v ∈ S, ((if L e = v then (1:ℤ) else 0) +
        (if R e = v then 1 else 0))) =
      6*(∑ e, if L e ∈ S ∨ R e ∈ S then (1:ℤ) else 0) -
        3*(∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1) by linarith
  rw [mul_sum,mul_sum,mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun e _ => ?_
  rw [sum_add_distrib]
  by_cases h : L e ∈ S <;> by_cases k : R e ∈ S <;> simp [h,k]

lemma six_times (P : E → Prop) [DecidablePred P] :
    #(univ.filter fun i : E × Fin 6 => P i.1) = 6 * #(univ.filter P) := by
  have he : (univ.filter fun i : E × Fin 6 => P i.1) =
      (univ.filter P) ×ˢ (univ : Finset (Fin 6)) := by ext; simp
  rw [he,card_product,card_univ,Fintype.card_fin,mul_comm]

lemma allocate (L R : E → F) (s d : F → ℤ)
    (hd : ∀ v, d v = ∑ e, ((if L e = v then (1:ℤ) else 0) +
      (if R e = v then 1 else 0)))
    (hs : ∑ v, s v = 0)
    (hn : ∀ v, 0 ≤ 3*d v+10*s v)
    (hc : ∀ S : Finset F, 10*(∑ v ∈ S, s v) ≤
      3*(∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1)) :
    ∃ f : E × Fin 6 → F, (∀ i, f i = L i.1 ∨ f i = R i.1) ∧
      ∀ v, (∑ e : E, ∑ j : Fin 6, if f (e,j) = v then (1:ℤ) else 0) = 3*d v+10*s v := by
  let b (v : F) := (3*d v+10*s v).toNat
  have hb (v : F) : (b v : ℤ) = 3*d v+10*s v := Int.toNat_of_nonneg (hn v)
  have he (S : Finset F) : ((∑ v ∈ S, b v : ℕ) : ℤ) =
      6 * (#(univ.filter fun e => L e ∈ S ∨ R e ∈ S) : ℤ) +
      10*(∑ v ∈ S, s v) - 3*(∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1) := by
    rw [Nat.cast_sum]
    simp_rw [hb]
    exact count_tokens L R s d hd S
  have ht : ∑ v, b v = Fintype.card (E × Fin 6) := by
    have hh := he univ
    simp [hs] at hh
    rw [Fintype.card_prod,Fintype.card_fin,mul_comm]
    exact_mod_cast hh
  have cut (S : Finset F) : ∑ v ∈ S, b v ≤
      #(univ.filter fun i : E × Fin 6 => L i.1 ∈ S ∨ R i.1 ∈ S) := by
    rw [six_times (fun e => L e ∈ S ∨ R e ∈ S)]
    have hh := he S
    have h' := hc S
    omega
  obtain ⟨f,hf,hq⟩ := quota (fun i : E × Fin 6 => L i.1) (fun i => R i.1) b ht cut
  refine ⟨f,hf,fun v => ?_⟩
  have hh := cast_filter (fun i => f i = v)
  rw [hq,Fintype.sum_prod_type,hb] at hh
  exact hh.symm

lemma charge (l r v : F) (f : Fin 6 → F) (hf : ∀ i, f i = l ∨ f i = r) :
    let a := (∑ i, if f i = l then (1:ℤ) else 0)
    (if l = v then 7+a else 0) - (if r = v then 7+a else 0) =
      (∑ i, if f i = v then (1:ℤ) else 0) +
      (if l = v then 7 else 0) - (if r = v then 13 else 0) := by
  intro a
  by_cases h : l = v
  · subst l
    by_cases hr : r = v
    · subst r
      have hh (i : Fin 6) : f i = v := by simpa using hf i
      simp [hh]
    · simp [hr,a,add_comm]
  by_cases hr : r = v
  · subst r
    have hh : a + (∑ i, if f i = v then (1:ℤ) else 0) = 6 := by
      unfold a
      rw [← sum_add_distrib]
      calc
        _ = ∑ _ : Fin 6, (1:ℤ) := by
          refine sum_congr rfl fun i _ => ?_
          rcases hf i with he|he
          · simp [he,h]
          · simp [he,Ne.symm h]
        _ = 6 := by simp
    simp only [if_neg h,if_true]
    omega
  have hh (i) : f i ≠ v := by rcases hf i with he|he <;> simp [he,h,hr]
  simp [hh,h,hr]

theorem flow_of_cuts (L R : E → F) (s d : F → ℤ)
    (hd : ∀ v, d v = ∑ e, ((if L e = v then (1:ℤ) else 0) +
      (if R e = v then 1 else 0)))
    (hs : ∑ v, s v = 0)
    (he : ∀ v, Even (d v + s v))
    (hn : ∀ v, 0 ≤ 3*d v+10*s v)
    (hc : ∀ S : Finset F, 10*(∑ v ∈ S, s v) ≤
      3*(∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1)) :
    ∃ w : E → ℤ, (∀ e, 7 ≤ w e ∧ w e ≤ 13) ∧
      ∀ v, 20 ∣ ∑ e, ((if L e = v then w e else 0) - (if R e = v then w e else 0)) := by
  obtain ⟨f,hf,hq⟩ := allocate L R s d hd hs hn hc
  let w (e : E) := 7 + ∑ j : Fin 6, if f (e,j) = L e then (1:ℤ) else 0
  refine ⟨w,fun e => ?_,fun v => ?_⟩
  · unfold w
    rw [← cast_filter]
    have hm := card_le_univ (univ.filter fun j => f (e,j) = L e)
    rw [Fintype.card_fin] at hm
    omega
  · have hh (e : E) :
        (if L e = v then w e else 0) - (if R e = v then w e else 0) =
        (∑ j, if f (e,j) = v then (1:ℤ) else 0) +
        7*((if L e = v then 1 else 0) + (if R e = v then 1 else 0)) -
        20*(if R e = v then 1 else 0) := by
      have h := charge (L e) (R e) v (fun j => f (e,j)) (fun j => hf (e,j))
      refine Eq.trans h ?_
      split_ifs <;> ring
    simp_rw [hh]
    rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← hd v,hq]
    obtain ⟨t,ht⟩ := he v
    exact ⟨t - (∑ e, if R e = v then (1:ℤ) else 0),by omega⟩

lemma circular_of_lift {V : Type} (G : SimpleGraph V) (x y : E → V)
    (hedge : ∀ u v, G.Adj u v → ∃ e, (x e = u ∧ y e = v) ∨ (x e = v ∧ y e = u))
    (w : E → ℤ) (hw : ∀ e, 7 ≤ w e ∧ w e ≤ 13)
    (c : V → ℤ) (hc : ∀ e, 20 ∣ c (x e) - c (y e) - w e) :
    ∃ a, IsCircularColoring G 20 7 a := by
  let a (v : V) := (c v % 20).toNat
  have ha (v : V) : (a v : ℤ) = c v % 20 := by unfold a; omega
  have hb (v : V) : a v < 20 := by unfold a; omega
  have hh (e : E) : 7 ≤ |(a (x e) : ℤ) - a (y e)| ∧ |(a (x e) : ℤ) - a (y e)| ≤ 13 := by
    rw [ha,ha]
    have := hw e
    have := hc e
    rw [abs_eq_max_neg]
    omega
  refine ⟨a,hb,fun u v huv => ?_⟩
  obtain ⟨e,⟨rfl,rfl⟩|⟨rfl,rfl⟩⟩ := hedge u v huv
  · norm_num; exact hh e
  · rw [abs_sub_comm]; norm_num; exact hh e

-- Label each dual vertex by its membership in three cuts. Four atoms
-- have odd Hamming weight. Their boundaries cost at most the three cuts.
lemma atom_bound (L R : E → F) (C : Finset F → ℤ)
    (hc : ∀ S, C S = ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1)
    (X Y Z : Finset F) :
    C (X ∩ Y ∩ Z) + C (X \ (Y ∪ Z)) + C (Y \ (X ∪ Z)) + C (Z \ (X ∪ Y)) ≤
      C X + C Y + C Z := by
  have one : ∀ a b c d e f : Bool,
      (if (a ∧ b ∧ c ↔ d ∧ e ∧ f) then (0:ℤ) else 1) +
      (if (a ∧ ¬(b ∨ c) ↔ d ∧ ¬(e ∨ f)) then 0 else 1) +
      (if (b ∧ ¬(a ∨ c) ↔ e ∧ ¬(d ∨ f)) then 0 else 1) +
      (if (c ∧ ¬(a ∨ b) ↔ f ∧ ¬(d ∨ e)) then 0 else 1) ≤
      (if (a ↔ d) then 0 else 1) + (if (b ↔ e) then 0 else 1) +
      (if (c ↔ f) then 0 else 1) := by decide +kernel
  simp_rw [hc,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  simpa only [mem_inter,mem_union,mem_sdiff,and_assoc,decide_eq_true_eq] using
    one (decide (L i ∈ X)) (decide (L i ∈ Y)) (decide (L i ∈ Z))
        (decide (R i ∈ X)) (decide (R i ∈ Y)) (decide (R i ∈ Z))

set_option maxHeartbeats 800000 in
lemma good_pair (L R : E → F) (C : Finset F → ℤ)
    (hc : ∀ S, C S = ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1)
    (T : Finset F) (ht : #T = 4) (ho : ∀ S, Odd #(S ∩ T) → 5 ≤ C S) :
    ∃ P ⊆ T, #P = 2 ∧ ∀ S, S ∩ T = P → 7 ≤ C S := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,he⟩ := card_eq_four.mp ht
  by_contra! h
  obtain ⟨X,hx,hX⟩ := h {a,b} (by simp [he]) (by simp [hab])
  obtain ⟨Y,hy,hY⟩ := h {a,c} (by simp [he]) (by simp [hac])
  obtain ⟨Z,hz,hZ⟩ := h {a,d} (by simp [he]) (by simp [had])
  have ha : X ∩ Y ∩ Z ∩ T = {a} := by
    ext v
    have := congrArg (fun U : Finset F => v ∈ U) hx
    have := congrArg (fun U : Finset F => v ∈ U) hy
    have := congrArg (fun U : Finset F => v ∈ U) hz
    simp only [mem_inter,mem_insert,mem_singleton] at *
    grind
  have hb : (X \ (Y ∪ Z)) ∩ T = {b} := by
    ext v
    have := congrArg (fun U : Finset F => v ∈ U) hx
    have := congrArg (fun U : Finset F => v ∈ U) hy
    have := congrArg (fun U : Finset F => v ∈ U) hz
    simp only [mem_inter,mem_insert,mem_singleton,mem_union,mem_sdiff] at *
    grind
  have hc' : (Y \ (X ∪ Z)) ∩ T = {c} := by
    ext v
    have := congrArg (fun U : Finset F => v ∈ U) hx
    have := congrArg (fun U : Finset F => v ∈ U) hy
    have := congrArg (fun U : Finset F => v ∈ U) hz
    simp only [mem_inter,mem_insert,mem_singleton,mem_union,mem_sdiff] at *
    grind
  have hd : (Z \ (X ∪ Y)) ∩ T = {d} := by
    ext v
    have := congrArg (fun U : Finset F => v ∈ U) hx
    have := congrArg (fun U : Finset F => v ∈ U) hy
    have := congrArg (fun U : Finset F => v ∈ U) hz
    simp only [mem_inter,mem_insert,mem_singleton,mem_union,mem_sdiff] at *
    grind
  have low (S : Finset F) (x : F) (h : S ∩ T = {x}) : 5 ≤ C S := ho S (by simp [h])
  have := low _ _ ha
  have := low _ _ hb
  have := low _ _ hc'
  have := low _ _ hd
  have hu := atom_bound L R C hc X Y Z
  omega

lemma small_signs (L R : E → F) (C : Finset F → ℤ)
    (hc : ∀ S, C S = ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1)
    (T : Finset F) (ht : #T ≤ 4) (hev : Even #T)
    (ho : ∀ S, Odd #(S ∩ T) → 5 ≤ C S) :
    ∃ s : F → ℤ, (∑ v, s v) = 0 ∧
      (∀ v, (v ∈ T → s v = 1 ∨ s v = -1) ∧ (v ∉ T → s v = 0)) ∧
      ∀ S : Finset F, 10*(∑ v ∈ S, s v) ≤ 3*C S := by
  have he : ∃ P ⊆ T, 2 * #P = #T ∧ (#P = 2 → ∀ S, S ∩ T = P → 7 ≤ C S) := by
    by_cases h : #T = 4
    · obtain ⟨P,hP,hp,hs⟩ := good_pair L R C hc T h ho
      exact ⟨P,hP,by omega,fun _ => hs⟩
    obtain ⟨k,hk⟩ := hev
    obtain ⟨P,hP,hp⟩ := exists_subset_card_eq (show k ≤ #T by omega)
    exact ⟨P,hP,by omega,fun h => by omega⟩
  obtain ⟨P,hp,hcard,hok⟩ := he
  let s (v : F) : ℤ := 2*(if v ∈ P then 1 else 0) - (if v ∈ T then 1 else 0)
  have heq (S : Finset F) :
      ∑ v ∈ S, s v = 2*(#(S ∩ P):ℤ) - (#(S ∩ T):ℤ) := by
    unfold s
    rw [sum_sub_distrib,← mul_sum,← sum_filter,← sum_filter,
      filter_mem_eq_inter,filter_mem_eq_inter]
    simp
  refine ⟨s,?_,?_,?_⟩
  · rw [heq,univ_inter,univ_inter]
    omega
  · intro v
    unfold s
    by_cases h : v ∈ P
    · simp [h,hp h]
    · by_cases hv : v ∈ T <;> simp [hv,h]
  · intro S
    rw [heq]
    have hn : 0 ≤ C S := by rw [hc]; exact sum_nonneg fun _ _ => by split <;> norm_num
    have hu : #(S ∩ P) ≤ #P := card_le_card inter_subset_right
    have hsub : S ∩ P ⊆ S ∩ T := fun _ h => mem_inter.mpr ⟨(mem_inter.mp h).1,hp (mem_inter.mp h).2⟩
    have hh := card_le_card hsub
    by_cases h : Odd #(S ∩ T)
    · have h5 := ho S h
      rw [Nat.odd_iff] at h
      omega
    rw [Nat.odd_iff] at h
    by_cases hq : 2*#(S ∩ P) ≤ #(S ∩ T)
    · omega
    have h1 : P = S ∩ P := (eq_of_subset_of_card_le inter_subset_right (by omega)).symm
    have h2 : S ∩ T = S ∩ P := (eq_of_subset_of_card_le hsub (by omega)).symm
    have h7 := hok (by omega) S (h2.trans h1.symm)
    omega

theorem four_odd_flow (L R : E → F) (d : F → ℤ) (C : Finset F → ℤ)
    (hd : ∀ v, d v = ∑ e, ((if L e = v then (1:ℤ) else 0) +
      (if R e = v then 1 else 0)))
    (hc : ∀ S, C S = ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1)
    (T : Finset F) (hT : ∀ v, v ∈ T ↔ Odd (d v)) (ht : #T ≤ 4) (hev : Even #T)
    (ho : ∀ S, Odd #(S ∩ T) → 5 ≤ C S) :
    ∃ w : E → ℤ, (∀ e, 7 ≤ w e ∧ w e ≤ 13) ∧
      ∀ v, 20 ∣ ∑ e, ((if L e = v then w e else 0) - (if R e = v then w e else 0)) := by
  obtain ⟨s,hs,hq,hcut⟩ := small_signs L R C hc T ht hev ho
  refine flow_of_cuts L R s d hd hs ?_ ?_ (fun S => by rw [← hc]; exact hcut S)
  · intro v
    rw [Int.even_iff]
    have hv := hT v
    rw [Int.odd_iff] at hv
    by_cases h : v ∈ T
    · have h1 := hv.mp h
      have h2 := (hq v).1 h
      omega
    · have h1 := mt hv.mpr h
      rw [(hq v).2 h]
      omega
  · intro v
    have hh : C {v} ≤ d v := by
      rw [hd,hc]
      refine sum_le_sum fun e _ => ?_
      simp only [mem_singleton]
      by_cases hl : L e = v <;> by_cases hr : R e = v <;> simp [hl,hr]
    have hv : 0 ≤ C {v} := by rw [hc]; exact sum_nonneg fun e _ => by split <;> norm_num
    by_cases h : v ∈ T
    · have h5 := ho {v} (by rw [inter_eq_left.mpr (singleton_subset_iff.mpr h)]; simp)
      have := (hq v).1 h
      omega
    · rw [(hq v).2 h]; omega

lemma cuts_of_flow (L R : E → F) (d : F → ℤ)
    (hd : ∀ v, d v = ∑ e, ((if L e = v then (1:ℤ) else 0) +
      (if R e = v then 1 else 0)))
    (w : E → ℤ) (hw : ∀ e, 7 ≤ w e ∧ w e ≤ 13)
    (hdiv : ∀ v, 20 ∣ ∑ e, ((if L e = v then w e else 0) - (if R e = v then w e else 0))) :
    ∃ s : F → ℤ, (∑ v, s v) = 0 ∧ (∀ v, Even (d v + s v)) ∧
      (∀ v, 0 ≤ 3*d v+10*s v) ∧ ∀ S : Finset F, 10*(∑ v ∈ S, s v) ≤
        3*(∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1) := by
  choose q hq using hdiv
  let s (v : F) := 2*q v - d v + 2*(∑ e, if R e = v then (1:ℤ) else 0)
  let a (e : E) (v : F) := (if L e = v then w e-10 else 0) -
                             (if R e = v then w e-10 else 0)
  have he (v : F) : 10*s v = ∑ e, a e v := by
    have hh (e : E) : a e v = ((if L e = v then w e else 0)-(if R e = v then w e else 0)) -
        10*((if L e = v then 1 else 0)+(if R e = v then 1 else 0)) +
        20*(if R e = v then 1 else 0) := by unfold a; split_ifs <;> ring
    simp_rw [hh]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,← hd v,hq]
    unfold s
    ring
  have hsum (S : Finset F) : 10*(∑ v ∈ S, s v) =
      ∑ e, ((if L e ∈ S then w e-10 else 0) - (if R e ∈ S then w e-10 else 0)) := by
    rw [mul_sum]
    simp_rw [he]
    rw [sum_comm]
    exact sum_congr rfl fun e _ => by simp [a,sum_sub_distrib]
  refine ⟨s,?_,?_,?_,?_⟩
  · have := hsum univ
    simp at this
    exact this
  · intro v
    unfold s
    exact ⟨q v + ∑ e, if R e = v then (1:ℤ) else 0, by ring⟩
  · intro v
    rw [he,hd,mul_sum,← sum_add_distrib]
    apply sum_nonneg
    intro e _
    have := hw e
    unfold a
    split_ifs <;> omega
  · intro S
    rw [hsum,mul_sum]
    apply sum_le_sum
    intro e _
    have := hw e
    by_cases hl : L e ∈ S <;> by_cases hr : R e ∈ S <;> simp [hl,hr] <;> omega

-- Plane duality mod 20. The faces and edges can be indexed in any order.
-- A bridge is allowed, and gives L e = R e.
def H1 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    ∃ (m r : ℕ) (x y : Fin m → Fin n) (L R : Fin m → Fin r),
    let d (v : Fin r) := ∑ e, ((if L e = v then (1:ℤ) else 0)+(if R e = v then 1 else 0))
    let C (S : Finset (Fin r)) := ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1
    let T := univ.filter (fun v => d v % 2 = 1)
    (∀ u v, G.Adj u v ↔ ∃ e, (x e = u ∧ y e = v) ∨ (x e = v ∧ y e = u)) ∧
    (∀ w : Fin m → ℤ, (∀ v, 20 ∣ ∑ e, ((if L e = v then w e else 0) -
        (if R e = v then w e else 0))) ↔
      ∃ c : Fin n → ℤ, ∀ e, 20 ∣ c (x e) - c (y e) - w e) ∧
    Even #T ∧ (∀ S, Odd #(S ∩ T) → 5 ≤ C S)

-- The remaining discrepancy problem. The unknowns are integers on faces.
-- An odd degree requires an odd integer, not necessarily a unit.
def H2 : Prop :=
  ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
    G.Connected → (¬ ∃ f : Fin n → Bool, ∀ u v, G.Adj u v → f u ≠ f v) →
    IsPlanar G → G.CliqueFree 3 → (∀ v, G.degree v = 3) →
    ∀ (m r : ℕ) (x y : Fin m → Fin n) (L R : Fin m → Fin r),
    let d (v : Fin r) := ∑ e, ((if L e = v then (1:ℤ) else 0)+(if R e = v then 1 else 0))
    let C (S : Finset (Fin r)) := ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1
    let T := univ.filter (fun v => d v % 2 = 1)
    ((∀ u v, G.Adj u v ↔ ∃ e, (x e = u ∧ y e = v) ∨ (x e = v ∧ y e = u)) ∧
    (∀ w : Fin m → ℤ, (∀ v, 20 ∣ ∑ e, ((if L e = v then w e else 0) -
        (if R e = v then w e else 0))) ↔
      ∃ c : Fin n → ℤ, ∀ e, 20 ∣ c (x e) - c (y e) - w e) ∧
    Even #T ∧ (∀ S, Odd #(S ∩ T) → 5 ≤ C S)) →
    6 ≤ #T →
    ∃ s : Fin r → ℤ, (∑ v, s v) = 0 ∧ (∀ v, Even (d v+s v)) ∧
      (∀ v, 0 ≤ 3*d v+10*s v) ∧ ∀ S : Finset (Fin r), 10*(∑ v ∈ S, s v) ≤ 3*C S

theorem main : H1 → H2 → OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1.H1 := by
  intro h1 h2 n G inst hcon hb hp htri hdeg
  obtain ⟨m,r,x,y,L,R,H⟩ := h1 n G hcon hb hp htri hdeg
  let d (v : Fin r) := ∑ e, ((if L e = v then (1:ℤ) else 0)+(if R e = v then 1 else 0))
  let C (S : Finset (Fin r)) := ∑ e, if (L e ∈ S ↔ R e ∈ S) then (0:ℤ) else 1
  let T := univ.filter (fun v => d v % 2 = 1)
  have he : Even #T := H.2.2.1
  have hf : ∃ w : Fin m → ℤ, (∀ e, 7 ≤ w e ∧ w e ≤ 13) ∧
      ∀ v, 20 ∣ ∑ e, ((if L e = v then w e else 0) - (if R e = v then w e else 0)) := by
    by_cases h : 6 ≤ #T
    · obtain ⟨s,hs,hq,hn,hc⟩ := h2 n G hcon hb hp htri hdeg m r x y L R H h
      exact flow_of_cuts L R s d (fun _ => rfl) hs hq hn hc
    · have ht : #T ≤ 4 := by obtain ⟨j,hj⟩ := he; omega
      exact four_odd_flow L R d C (fun _ => rfl) (fun _ => rfl)
        T (by simp [T,Int.odd_iff]) ht he H.2.2.2
  obtain ⟨w,hw,hv⟩ := hf
  obtain ⟨c,hc⟩ := (H.2.1 w).mp hv
  exact circular_of_lift G x y (fun u v => (H.1 u v).mp) w hw c hc

end OMA.R_opg_circular_chromatic_number_of_triangle_free_planar_graphs_R1_H1_R3
