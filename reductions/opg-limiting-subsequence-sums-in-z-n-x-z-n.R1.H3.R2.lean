import OMAReductions.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1

-- Reduction opg-limiting-subsequence-sums-in-z-n-x-z-n.R1.H3.R2 of step opg-limiting-subsequence-sums-in-z-n-x-z-n.R1.H3
-- Credit: @Falcury

namespace OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H3_R2

open Finset OMA.S_opg_limiting_subsequence_sums_in_z_n_x_z_n
open OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1 (mem_subseqSums length_le_card)

/-- Olson's rank-two Davenport bound. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → ∀ (ι : Type) [Fintype ι], Fintype.card ι = 2*n-1 →
    ∀ a : ι → ZMod n × ZMod n, ∃ s : Finset ι, s.Nonempty ∧ ∑ i ∈ s, a i = 0

/-- Property B for a minimal zero-sum sequence with two distinguished terms u and v.
See Gao, Geroldinger and Grynkiewicz, and Reiher (prime case). -/
def H2 : Prop :=
  ∀ n l : ℕ, 2 ≤ n → l + 2 = 2*n-1 →
    ∀ (a : Fin l → ZMod n × ZMod n) (u v : ZMod n × ZMod n),
      0 ∉ subseqSums a → u + v + ∑ i, a i = 0 →
      (∀ s : Finset (Fin l), u + ∑ i ∈ s, a i ≠ 0) →
      (∀ s : Finset (Fin l), v + ∑ i ∈ s, a i ≠ 0) →
      ∃ x, n - 1 ≤ (univ.filter fun i => a i = x).card +
        (if u = x then 1 else 0) + (if v = x then 1 else 0)

/-- Equal doubles determine a coordinate once we know which half it lies in. -/
theorem coordinate {n : ℕ} [NeZero n] {x y : ZMod n}
    (hd : x+x = y+y) (flag : n ≤ x.val+x.val ↔ n ≤ y.val+y.val) : x = y := by
  have wrap (a : ZMod n) : (a+a).val =
      if n ≤ a.val+a.val then a.val+a.val-n else a.val+a.val := by
    have := a.val_lt
    rw [ZMod.val_add]
    split
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have he := congrArg ZMod.val hd
  rw [wrap,wrap,if_congr flag rfl rfl] at he
  apply ZMod.val_injective
  split at he <;> omega

theorem few_fixed {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    (M : Finset (ZMod n × ZMod n)) (c : ZMod n × ZMod n)
    (fix : ∀ x ∈ M, x+x = c) : M.card ≤ n := by
  by_cases e : n = 3
  · subst n
    have small : M.card ≤ 1 := by
      apply card_le_one.mpr
      intro x hx y hy
      have h := (fix x hx).trans (fix y hy).symm
      exact (show ∀ x y : ZMod 3 × ZMod 3, x+x = y+y → x = y by decide) x y h
    omega
  let flag (x : ZMod n) := decide (n ≤ x.val+x.val)
  let f (x : ZMod n × ZMod n) := (flag x.1,flag x.2)
  have inj : Set.InjOn f ↑M := by
    intro x hx y hy h
    have d := (fix x hx).trans (fix y hy).symm
    have a := congrArg Prod.fst h
    have b := congrArg Prod.snd h
    simp only [f,flag,decide_eq_decide] at a b
    exact Prod.ext (coordinate (congrArg Prod.fst d) a) (coordinate (congrArg Prod.snd d) b)
  rw [← card_image_of_injOn inj]
  exact (card_le_univ _).trans (by simp; omega)

theorem maximal (D : H1) {n l : ℕ} (hn : 2 ≤ n) (len : l = 2*n-2)
    (a : Fin l → ZMod n × ZMod n) (free : 0 ∉ subseqSums a) (g : ZMod n × ZMod n)
    (miss : g ∉ insert 0 (subseqSums a)) : False := by
  let b : Option (Fin l) → ZMod n × ZMod n := fun i => Option.elim i (-g) a
  obtain ⟨s,hs,h⟩ := D n hn (Option (Fin l)) (by simp; omega) b
  let t := univ.filter fun i => some i ∈ s
  have map : t.image some = s.erase none := by
    ext x
    cases x <;> simp [t]
  have sum : ∑ i ∈ s.erase none, b i = ∑ i ∈ t, a i := by
    rw [← map, sum_image (by exact Option.some_injective _ |>.injOn)]
    rfl
  by_cases m : none ∈ s
  · rw [← add_sum_erase _ _ m,sum] at h
    change -g + ∑ i ∈ t, a i = 0 at h
    have h' : ∑ i ∈ t, a i = g := by exact neg_add_eq_zero.mp h |>.symm
    apply miss
    rcases t.eq_empty_or_nonempty with ht|ht
    · simp [ht] at h'
      exact mem_insert.mpr (.inl h'.symm)
    · exact mem_insert_of_mem ((mem_subseqSums _ _).mpr ⟨t,ht,h'⟩)
  · rw [erase_eq_of_notMem m] at sum map
    have tn : t.Nonempty := by
      by_contra! h0
      rw [h0,image_empty] at map
      exact hs.ne_empty map.symm
    exact free ((mem_subseqSums _ _).mpr ⟨t,tn,sum.symm.trans h⟩)

theorem chain_subsets {α : Type} [DecidableEq α] (s : Finset α) :
    ∃ C : Finset (Finset α), C.card = s.card + 1 ∧
      (∀ a ∈ C, a ⊆ s) ∧ (∀ a ∈ C, ∀ b ∈ C, a ⊆ b ∨ b ⊆ a) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨{∅},by simp,by simp,by simp⟩
  | @insert x s hx ih =>
    obtain ⟨C,c,sub,cmp⟩ := ih
    have no : insert x s ∉ C := fun h => hx (sub _ h (mem_insert_self _ _))
    refine ⟨insert (insert x s) C, by rw [card_insert_of_notMem no,c,card_insert_of_notMem hx],?_,?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl|ha
      · exact Subset.rfl
      · exact (sub _ ha).trans (subset_insert _ _)
    · intro a ha b hb
      rcases mem_insert.mp ha with rfl|ha <;> rcases mem_insert.mp hb with rfl|hb
      · exact Or.inl Subset.rfl
      · exact Or.inr ((sub _ hb).trans (subset_insert _ _))
      · exact Or.inl ((sub _ ha).trans (subset_insert _ _))
      · exact cmp a ha b hb

theorem rows {n l : ℕ} (a : Fin l → ZMod n × ZMod n) (x : ZMod n × ZMod n)
    (I : Finset (Fin l)) (same : ∀ i ∈ I, a i = x) (lt : I.card < n)
    (avoid : ∀ K : Finset (Fin l), Disjoint I K → ∀ d : ℕ, d < n →
      d • x + ∑ i ∈ K, a i = 0 → d = 0 ∧ K = ∅) :
    (I.card+1)*(Iᶜ.card+1) ≤ (insert 0 (subseqSums a)).card := by
  obtain ⟨C,size,sub,cmp⟩ := chain_subsets Iᶜ
  let f (z : ℕ × Finset (Fin l)) := z.1 • x + ∑ i ∈ z.2, a i
  let D := range (I.card+1) ×ˢ C
  have inside (u : ℕ × Finset (Fin l)) (hu : u ∈ D) : f u ∈ insert 0 (subseqSums a) := by
    obtain ⟨m,K⟩ := u
    obtain ⟨hm,hk⟩ := mem_product.mp hu
    obtain ⟨U,us,uc⟩ := exists_subset_card_eq (show m ≤ I.card from Nat.le_of_lt_succ (mem_range.mp hm))
    have dis : Disjoint U K := (disjoint_compl_right.mono us (sub K hk))
    have e : ∑ i ∈ U ∪ K, a i = f (m,K) := by
      rw [sum_union dis, sum_congr (s₂ := U) rfl (fun i hi => same i (us hi)),sum_const,uc]
    rcases (U ∪ K).eq_empty_or_nonempty with h|h
    · rw [h,sum_empty] at e
      exact mem_insert.mpr (.inl e.symm)
    · exact mem_insert_of_mem ((mem_subseqSums _ _).mpr ⟨_,h,e⟩)
  have nx : n • x = 0 := by ext <;> simp [nsmul_eq_mul]
  have step (u v : ℕ × Finset (Fin l)) (hu : u ∈ D) (hv : v ∈ D)
      (s : u.2 ⊆ v.2) (e : f u = f v) : u = v := by
    obtain ⟨i,U⟩ := u
    obtain ⟨j,V⟩ := v
    change U ⊆ V at s
    change i • x + ∑ k ∈ U, a k = j • x + ∑ k ∈ V, a k at e
    have iu : i < n := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hu).1)) lt
    have jv : j < n := lt_of_le_of_lt (Nat.le_of_lt_succ (mem_range.mp (mem_product.mp hv).1)) lt
    let d := if i ≤ j then j-i else n+j-i
    have hd : d < n := by unfold d; split <;> omega
    have ds : d • x + i • x = j • x := by
      rw [← add_nsmul]
      unfold d
      split
      · rw [Nat.sub_add_cancel (by omega)]
      · rw [Nat.sub_add_cancel (by omega), add_nsmul,nx,zero_add]
    have dis : Disjoint I (V \ U) := disjoint_compl_right.mono_right
      (sdiff_subset.trans (sub V (mem_product.mp hv).2))
    have z : d • x + ∑ k ∈ V \ U, a k = 0 := by
      have h := sum_sdiff s (f := a)
      rw [← ds,← h] at e
      apply add_right_cancel (b := i • x + ∑ k ∈ U, a k)
      rw [zero_add]
      exact Eq.trans (by abel) e.symm
    obtain ⟨dz,sz⟩ := avoid _ dis d hd z
    have ij : i = j := by unfold d at dz; split at dz <;> omega
    have uv := Subset.antisymm s (sdiff_eq_empty_iff_subset.mp sz)
    exact Prod.ext ij uv
  have inj : Set.InjOn f ↑D := by
    intro u hu v hv e
    rcases cmp u.2 (mem_product.mp hu).2 v.2 (mem_product.mp hv).2 with s|s
    · exact step u v hu hv s e
    · exact (step v u hv hu s e.symm).symm
  have count := card_le_card (show D.image f ⊆ insert 0 (subseqSums a) from image_subset_iff.mpr inside)
  rw [card_image_of_injOn inj,show D.card = (I.card+1)*(Iᶜ.card+1) by
    unfold D; rw [card_product,card_range,size]] at count
  exact count

theorem rectangle (B : H2) {n l : ℕ} (hn : 3 ≤ n) (len : l + 2 = 2*n-1)
    (a : Fin l → ZMod n × ZMod n) (free : 0 ∉ subseqSums a)
    (g : ZMod n × ZMod n) (miss : g ∉ insert 0 (subseqSums a))
    (different : g+g ≠ ∑ i, a i) :
    n*(n-1) ≤ (insert 0 (subseqSums a)).card := by
  let u := -g
  let v := g - ∑ i, a i
  have ne : u ≠ v := by
    intro e
    apply different
    unfold u v at e
    rw [eq_sub_iff_add_eq] at e
    rw [← (show ∑ i, a i = g+g by
      calc
        _ = g + (-g + ∑ i, a i) := by abel
        _ = g+g := by rw [e])]
  have absent (s : Finset (Fin l)) : ∑ i ∈ s, a i ≠ g := by
    intro h
    apply miss
    rcases s.eq_empty_or_nonempty with h0|h0
    · rw [h0,sum_empty] at h
      exact mem_insert.mpr (.inl h.symm)
    · exact mem_insert_of_mem ((mem_subseqSums _ _).mpr ⟨_,h0,h⟩)
  have au (s : Finset (Fin l)) : u + ∑ i ∈ s, a i ≠ 0 :=
    fun h => absent s (neg_add_eq_zero.mp h).symm
  have av (s : Finset (Fin l)) : v + ∑ i ∈ s, a i ≠ 0 := by
    intro h
    apply absent sᶜ
    have e := sum_add_sum_compl s a
    unfold v at h
    rw [← e] at h
    exact sub_eq_zero.mp (show (∑ i ∈ sᶜ, a i) - g = 0 by
      rw [← neg_eq_zero]; exact Eq.trans (by abel) h)
  obtain ⟨x,hx⟩ := B n l (by omega) len a u v free (by unfold u v; abel) au av
  let I := univ.filter fun i => a i = x
  have same (i : Fin l) (hi : i ∈ I) : a i = x := (mem_filter.mp hi).2
  have get (d : ℕ) (hd : d ≤ I.card) :
      ∃ U ⊆ I, U.card = d ∧ ∑ i ∈ U, a i = d • x := by
    obtain ⟨U,us,uc⟩ := exists_subset_card_eq hd
    exact ⟨U,us,uc,by rw [sum_congr (s₂ := U) rfl (fun i hi => same i (us hi)),sum_const,uc]⟩
  have lt : I.card < n := by
    by_contra! h
    obtain ⟨U,_,uc,e⟩ := get n h
    apply free
    exact (mem_subseqSums _ _).mpr ⟨U,card_pos.mp (by omega),by rw [e]; ext <;> simp [nsmul_eq_mul]⟩
  change n-1 ≤ I.card + (if u=x then 1 else 0) + (if v=x then 1 else 0) at hx
  have low : n-2 ≤ I.card := by split_ifs at hx <;> grind
  have enough : n*(n-1) ≤ (I.card+1)*(Iᶜ.card+1) := by
    rw [card_compl,Fintype.card_fin]
    rcases (show I.card+1 = n ∧ l-I.card+1 = n-1 ∨ I.card+1 = n-1 ∧ l-I.card+1 = n by omega)
      with ⟨e,f⟩|⟨e,f⟩ <;> simp [e,f,Nat.mul_comm]
  apply enough.trans (rows a x I same lt ?_)
  intro K dis d hd e
  by_cases small : d ≤ I.card
  · obtain ⟨U,us,uc,eq⟩ := get d small
    have s : U ∪ K = ∅ := by
      by_contra h
      exact free ((mem_subseqSums _ _).mpr ⟨_,nonempty_iff_ne_empty.mpr h,
        by rw [sum_union (dis.mono_left us),eq,e]⟩)
    simp only [union_eq_empty] at s
    exact ⟨uc.symm.trans (by simp [s.1]),s.2⟩
  · have eq : d = I.card+1 := by omega
    have sum : ∑ i ∈ I, a i = I.card • x := by
      rw [sum_congr (s₂ := I) rfl same, sum_const]
    have z : x + ∑ i ∈ I ∪ K, a i = 0 := by
      rw [sum_union dis,sum]
      rw [eq,add_nsmul,one_nsmul] at e
      exact Eq.trans (by abel) e
    by_cases h : u = x
    · exact (au _ (h.symm ▸ z)).elim
    · have h' : v = x := by by_contra h'; rw [if_neg h,if_neg h'] at hx; omega
      exact (av _ (h'.symm ▸ z)).elim

theorem main : H1 → H2 → OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1.H3 := by
  intro D B n t hn hlo hhi a free
  letI : NeZero n := ⟨by omega⟩
  let S := insert 0 (subseqSums a)
  have size : S.card = (subseqSums a).card + 1 := card_insert_of_notMem free
  have total : S.card + Sᶜ.card = n*n := by
    rw [add_comm,card_compl_add_card]
    simp [Fintype.card_prod,ZMod.card]
  by_cases full : t = n-1
  · have all : Sᶜ = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro g h
      exact maximal D hn (by omega) a free g (mem_compl.mp h)
    rw [all,card_empty] at total
    rw [show t+1 = n by omega]
    omega
  have tt : t+1 = n-1 := by omega
  rw [tt]
  by_cases two : n = 2
  · have := length_le_card a free
    subst n
    omega
  by_cases fixed : ∀ g ∈ Sᶜ, g+g = ∑ i, a i
  · have small := few_fixed (by omega) Sᶜ _ fixed
    rw [Nat.mul_sub,Nat.mul_one]
    omega
  push Not at fixed
  obtain ⟨g,hg,hne⟩ := fixed
  have bound : n*(n-1) ≤ S.card :=
    rectangle B (by omega) (by omega) a free g (mem_compl.mp hg) hne
  omega

end OMA.R_opg_limiting_subsequence_sums_in_z_n_x_z_n_R1_H3_R2
