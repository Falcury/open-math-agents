import OMAReductions.R_Erdos40_erdos_40_variants_weaker_R1
import Mathlib

-- Reduction Erdos40.erdos_40.variants.weaker.R1.H1.R1 of step Erdos40.erdos_40.variants.weaker.R1.H1
-- Credit: @Falcury

namespace OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R1


/-
In the absence of a density dip, every sufficiently large W admits
linearly many distinct short differences, each realized at least k
times with both endpoints between M W and C W. Here k and M can
be chosen arbitrarily before C. The residual problems no longer
assume prefix lower bounds.
-/

open Finset AdditiveCombinatorics
open scoped Classical

lemma bucket {α : Type} (B : Finset α) (f : α → ℕ) (S : Finset ℕ)
    (h : ∀ b ∈ B, f b ∈ S) :
    B.card ^ 2 ≤ S.card * ((B ×ˢ B).filter (fun p ↦ f p.1 = f p.2)).card := by
  let F (i : ℕ) := B.filter (fun b ↦ f b = i)
  have he : B.card = ∑ i ∈ S, (F i).card := card_eq_sum_card_fiberwise h
  have hh : ∑ i ∈ S, (F i).card ^ 2 ≤
      ((B ×ˢ B).filter (fun p ↦ f p.1 = f p.2)).card := by
    simp_rw [sq, ← card_product]
    have dis : Set.PairwiseDisjoint S (fun i ↦ F i ×ˢ F i) := by
      intro i _ j _ ne
      apply disjoint_left.mpr
      intro p hi hj
      exact ne (((mem_filter.mp (mem_product.mp hi).1).2).symm.trans
        (mem_filter.mp (mem_product.mp hj).1).2)
    rw [← card_disjiUnion _ _ dis]
    apply card_le_card
    intro p hp
    obtain ⟨i,_,hi⟩ := mem_disjiUnion.mp hp
    obtain ⟨a,b⟩ := mem_product.mp hi
    obtain ⟨ha,e⟩ := mem_filter.mp a
    obtain ⟨hb,g⟩ := mem_filter.mp b
    exact mem_filter.mpr ⟨mem_product.mpr ⟨ha,hb⟩,e.trans g.symm⟩
  rw [he]
  refine le_trans ?_ (Nat.mul_le_mul_left _ hh)
  simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) S 1 (fun i ↦ (F i).card)

lemma size_bound (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4)
    (B : Finset ℕ) (N : ℕ) (h : ∀ x ∈ B, x ∈ A ∧ x ≤ N) :
    B.card ^ 2 ≤ 4 * (2*N+1) := by
  rw [sq, ← card_product, ← card_range (2*N+1)]
  refine card_le_mul_card_image_of_maps_to (f:=fun p : ℕ × ℕ ↦ p.1+p.2) ?_ 4 ?_
  · intro p hp
    obtain ⟨a,b⟩ := mem_product.mp hp
    exact mem_range.mpr (Nat.lt_succ_of_le (by
      have := (h _ a).2
      have := (h _ b).2
      omega))
  · intro n _
    refine le_trans (card_le_card ?_) (show ((_root_.Finset.HasAntidiagonal.antidiagonal n).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card ≤ 4 by simpa only [sumRep_def] using cap n)
    intro p hp
    obtain ⟨ab,e⟩ := mem_filter.mp hp
    obtain ⟨a,b⟩ := mem_product.mp ab
    exact mem_filter.mpr ⟨mem_antidiagonal.mpr e,(h _ a).1,(h _ b).1⟩

lemma gap_upper (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4)
    (B : Finset ℕ) (h : ∀ x ∈ B, x ∈ A)
    (P : Finset (ℕ × ℕ)) (hp : ∀ x ∈ P, x.1 ∈ B ∧ x.2 ∈ B ∧ x.1 ≤ x.2) :
    P.card ^ 2 ≤ (P.image (fun x ↦ x.2-x.1)).card * (4 * B.card^2) := by
  let g (x : ℕ × ℕ) := x.2 - x.1
  refine (bucket P g (P.image g) (fun x hx ↦ mem_image_of_mem g hx)).trans ?_
  apply Nat.mul_le_mul_left
  rw [sq, ← card_product]
  refine card_le_mul_card_image_of_maps_to (f:=fun z ↦ (z.1.1,z.2.2)) ?_ 4 ?_
  · intro z hz
    obtain ⟨hx,hy⟩ := mem_product.mp (mem_filter.mp hz).1
    exact mem_product.mpr ⟨(hp _ hx).1,(hp _ hy).2.1⟩
  · intro r _
    refine le_trans ?_ (show ((_root_.Finset.HasAntidiagonal.antidiagonal (r.1+r.2)).filter
        (fun p ↦ p.1 ∈ A ∧ p.2 ∈ A)).card ≤ 4 by simpa only [sumRep_def] using cap _)
    apply card_le_card_of_injOn (fun z ↦ (z.1.2,z.2.1))
    · intro z hz
      obtain ⟨hz,eq⟩ := mem_filter.mp hz
      obtain ⟨hz,eg⟩ := mem_filter.mp hz
      obtain ⟨hx,hy⟩ := mem_product.mp hz
      obtain ⟨_,x,ex⟩ := hp _ hx
      obtain ⟨y,_,ey⟩ := hp _ hy
      change (z.1.1,z.2.2) = r at eq
      subst r
      unfold g at eg
      exact mem_filter.mpr ⟨mem_antidiagonal.mpr (by dsimp; omega),h _ x,h _ y⟩
    · intro z hz w hw eq
      have ez := (mem_filter.mp hz).2
      have ew := (mem_filter.mp hw).2
      obtain ⟨e1,e2⟩ := Prod.mk.inj (ez.trans ew.symm)
      obtain ⟨e3,e4⟩ := Prod.mk.inj eq
      exact Prod.ext (Prod.ext e1 e3) (Prod.ext e4 e2)

lemma close_count (B : Finset ℕ) (W S : ℕ) (hw : 0 < W) (hs : 0 < S)
    (bound : ∀ b ∈ B, b ≤ S * W) :
    B.card ^ 2 ≤ 4 * S *
      ((B ×ˢ B).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2 - p.1 < W)).card := by
  let P := (B ×ˢ B).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2 - p.1 < W)
  let f (x : ℕ) := x / W
  have hf (x : ℕ) (hx : x ∈ B) : f x ∈ range (S+1) := by
    rw [mem_range,Nat.div_lt_iff_lt_mul hw,add_mul,one_mul]
    have := bound x hx
    omega
  have near (x y : ℕ) (e : f x = f y) : y - x < W := by
    unfold f at e
    have := Nat.mod_add_div y W
    have := Nat.mod_lt y hw
    have h := Nat.mul_div_le x W
    rw [e] at h
    omega
  have sub : ((B ×ˢ B).filter (fun p ↦ f p.1 = f p.2)) ⊆ P ∪ P.image Prod.swap := by
    rintro ⟨x,y⟩ hp
    obtain ⟨hp,e⟩ := mem_filter.mp hp
    apply mem_union.mpr
    rcases le_total x y with h|h
    · exact Or.inl (mem_filter.mpr ⟨hp,h,near x y e⟩)
    · obtain ⟨a,b⟩ := mem_product.mp hp
      exact Or.inr (mem_image.mpr ⟨(y,x),mem_filter.mpr
        ⟨mem_product.mpr ⟨b,a⟩,h,near y x e.symm⟩,rfl⟩)
  have hc : (P ∪ P.image Prod.swap).card ≤ 2 * P.card :=
    (card_union_le _ _).trans (by rw [two_mul]; exact Nat.add_le_add_left card_image_le _)
  have h := (bucket B f _ hf).trans
    (Nat.mul_le_mul (show (range (S+1)).card ≤ 2*S by rw [card_range]; omega)
      ((card_le_card sub).trans hc))
  exact h.trans (by change 2*S*(2*P.card) ≤ 4*S*P.card; exact le_of_eq (by ring))

lemma one_shell (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4)
    (D M W S : ℕ) (hw : 0 < W) (hs : 48*D*(M+1) < S)
    (low : S*W ≤ D * ((Ioc 0 (S*W)).filter (· ∈ A)).card^2) :
    let B := (Ioc (M*W) (S*W)).filter (· ∈ A)
    W ≤ 16 * D * ((B ×ˢ B).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2 - p.1 < W)).card := by
  intro B
  let X := (Ioc 0 (M*W)).filter (· ∈ A)
  have ub := size_bound A cap X (M*W) (by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    exact ⟨b,(mem_Ioc.mp a).2⟩)
  have sub : ((Ioc 0 (S*W)).filter (· ∈ A)) ⊆ X ∪ B := by
    intro x hx
    obtain ⟨a,b⟩ := mem_filter.mp hx
    obtain ⟨l,r⟩ := mem_Ioc.mp a
    apply mem_union.mpr
    rcases le_or_gt x (M*W) with h|h
    · exact Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,h⟩,b⟩)
    · exact Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,r⟩,b⟩)
  have h1 := (card_le_card sub).trans (card_union_le X B)
  have h2 := low.trans (Nat.mul_le_mul_left D (Nat.pow_le_pow_left h1 2))
  have h3 : 4 * D * X.card ^ 2 ≤ S*W := by
    refine (Nat.mul_le_mul_left (4*D) ub).trans ?_
    have h : 4*(2*(M*W)+1) ≤ 12*(M+1)*W := by nlinarith
    exact (Nat.mul_le_mul_left (4*D) h).trans (by
      rw [show 4*D*(12*(M+1)*W) = 48*D*(M+1)*W by ring]
      exact Nat.mul_le_mul_right W hs.le)
  have h4 : S*W ≤ 4*D*B.card^2 := by
    have h : (X.card + B.card)^2 ≤ 2*X.card^2 + 2*B.card^2 := by
      nlinarith [sq_nonneg ((X.card:ℤ) - (B.card:ℤ))]
    linarith only [h2.trans (Nat.mul_le_mul_left D h), h3]
  have sp : 0 < S := by omega
  have h5 := close_count B W S hw sp (fun _ hx ↦ (mem_Ioc.mp (mem_filter.mp hx).1).2)
  apply Nat.le_of_mul_le_mul_left _ sp
  exact h4.trans ((Nat.mul_le_mul_left (4*D) h5).trans (le_of_eq (by ring)))

lemma shells (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4)
    (D M L : ℕ) (low : ∀ n ≥ L, n ≤ D * ((Ioc 0 n).filter (· ∈ A)).card^2)
    (J : ℕ) :
    ∃ C : ℕ, M ≤ C ∧ C+1 ≤ (M+1)*(48*D+2)^J ∧ ∀ W > L,
      let B := (Ioc (M*W) (C*W)).filter (· ∈ A)
      J*W ≤ 16*D*((B ×ˢ B).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2-p.1 < W)).card := by
  induction J with
  | zero => exact ⟨M, le_rfl, by simp, fun W _ ↦ by simp⟩
  | succ J ih =>
    obtain ⟨R,r,bd,ih⟩ := ih
    let C := 48*D*(R+1)+R+1
    have sc : 48*D*(R+1) < C := by unfold C; omega
    have rc : R ≤ C := by unfold C; omega
    refine ⟨C,r.trans rc,?_,?_⟩
    · rw [pow_succ,← mul_assoc]
      exact le_trans (show C+1 ≤ (R+1)*(48*D+2) by unfold C; nlinarith)
        (Nat.mul_le_mul_right _ bd)
    intro W hW B
    let X := (Ioc (M*W) (R*W)).filter (· ∈ A)
    let Y := (Ioc (R*W) (C*W)).filter (· ∈ A)
    let P (Z : Finset ℕ) := (Z ×ˢ Z).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2-p.1 < W)
    have j : J*W ≤ 16*D*(P X).card := ih W hW
    have k : W ≤ 16*D*(P Y).card :=
      one_shell A cap D R W C (by omega) sc
        (low _ (hW.le.trans (Nat.le_mul_of_pos_left W (by omega))))
    have dis : Disjoint (P X) (P Y) := by
      apply disjoint_left.mpr
      intro p a b
      have u := (mem_Ioc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp a).1).1).1).2
      have v := (mem_Ioc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp b).1).1).1).1
      exact (not_lt.mpr u) v
    have lift (Z : Finset ℕ) (sub : Z ⊆ B) : P Z ⊆ P B := by
      intro p hp
      obtain ⟨ab,h⟩ := mem_filter.mp hp
      obtain ⟨a,b⟩ := mem_product.mp ab
      exact mem_filter.mpr ⟨mem_product.mpr ⟨sub a,sub b⟩,h⟩
    have sub : P X ∪ P Y ⊆ P B := by
      apply union_subset
      · apply lift
        exact filter_subset_filter _ (Ioc_subset_Ioc le_rfl (Nat.mul_le_mul_right W rc))
      · apply lift
        exact filter_subset_filter _ (Ioc_subset_Ioc (Nat.mul_le_mul_right W r) le_rfl)
    rw [Nat.succ_mul]
    refine (Nat.add_le_add j k).trans ?_
    rw [← Nat.mul_add,← card_union_of_disjoint dis]
    exact Nat.mul_le_mul_left _ (card_le_card sub)

lemma heavy (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4)
    (B : Finset ℕ) (W C k : ℕ)
    (sub : ∀ b ∈ B, b ∈ A ∧ b ≤ C*W) (hw : 12*(C+1) ≤ W)
    (mass : (k+2)*W ≤ ((B ×ˢ B).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2-p.1 < W)).card) :
    W ≤ 48*(C+1)*((Ico 1 W).filter (fun t ↦
      k ≤ (B.filter (fun x ↦ x+t ∈ B)).card)).card := by
  let P := (B ×ˢ B).filter (fun p ↦ p.1 ≤ p.2 ∧ p.2-p.1 < W)
  let g (p : ℕ × ℕ) := p.2-p.1
  let T := (Ico 1 W).filter (fun t ↦ k ≤ (B.filter (fun x ↦ x+t ∈ B)).card)
  let H := P.filter (fun p ↦ g p ∈ T)
  let Z := P.filter (fun p ↦ p.1 = p.2)
  let R := P.filter (fun p ↦ 0 < g p ∧ g p ∉ T)
  have wp : 0 < W := by omega
  have ub : B.card^2 ≤ 12*(C+1)*W := (size_bound A cap B (C*W) sub).trans (by nlinarith)
  have z : Z.card ≤ W := by
    have u : B.card ≤ W := by
      have h := ub.trans (Nat.mul_le_mul_right W hw)
      nlinarith
    refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) u
    · exact fun _ hp ↦ (mem_product.mp (mem_filter.mp (mem_filter.mp hp).1).1).1
    · intro p hp q hq e
      exact Prod.ext e ((mem_filter.mp hp).2.symm.trans (e.trans (mem_filter.mp hq).2))
  have r : R.card ≤ k * W := by
    conv_rhs => rw [← card_range W]
    refine card_le_mul_card_image_of_maps_to (f:=g) ?_ k ?_
    · exact fun p hp ↦ mem_range.mpr (mem_filter.mp (mem_filter.mp hp).1).2.2
    · intro t ht
      by_cases good : k ≤ (B.filter (fun x ↦ x+t ∈ B)).card
      · have : (R.filter (fun p ↦ g p = t)) = ∅ := by
          apply filter_eq_empty_iff.mpr
          intro p hp e
          obtain ⟨_,pos,no⟩ := mem_filter.mp hp
          apply no
          rw [e]
          exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,mem_range.mp ht⟩,good⟩
        rw [this,card_empty]
        omega
      refine le_trans (card_le_card_of_injOn Prod.fst ?_ ?_) (lt_of_not_ge good).le
      · intro p hp
        obtain ⟨hr,e⟩ := mem_filter.mp hp
        obtain ⟨ab,l,_⟩ := mem_filter.mp (mem_filter.mp hr).1
        obtain ⟨a,b⟩ := mem_product.mp ab
        exact mem_filter.mpr ⟨a,by rw [← e]; unfold g; rwa [Nat.add_sub_of_le l]⟩
      · intro p hp q hq e
        obtain ⟨a,b⟩ := mem_filter.mp hp
        obtain ⟨a',b'⟩ := mem_filter.mp hq
        have l := (mem_filter.mp (mem_filter.mp a).1).2.1
        have l' := (mem_filter.mp (mem_filter.mp a').1).2.1
        unfold g at b b'
        exact Prod.ext e (by omega)
  have cover : P ⊆ Z ∪ R ∪ H := by
    intro p hp
    rw [mem_union,mem_union]
    by_cases h : g p ∈ T
    · exact Or.inr (mem_filter.mpr ⟨hp,h⟩)
    left
    rcases (mem_filter.mp hp).2.1.eq_or_lt with e|e
    · exact Or.inl (mem_filter.mpr ⟨hp,e⟩)
    · exact Or.inr (mem_filter.mpr ⟨hp,Nat.sub_pos_of_lt e,h⟩)
  have big : W ≤ H.card := by
    have h := (card_le_card cover).trans ((card_union_le _ _).trans
      (Nat.add_le_add_right (card_union_le _ _) _))
    change (k+2)*W ≤ P.card at mass
    rw [add_mul] at mass
    omega
  have u := gap_upper A cap B (fun x hx ↦ (sub x hx).1) H (by
    intro p hp
    obtain ⟨ab,l,_⟩ := mem_filter.mp (mem_filter.mp hp).1
    exact ⟨(mem_product.mp ab).1,(mem_product.mp ab).2,l⟩)
  have im : H.image g ⊆ T := by
    intro t ht
    obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
    exact (mem_filter.mp hp).2
  apply Nat.le_of_mul_le_mul_right _ wp
  rw [← sq]
  exact ((Nat.pow_le_pow_left big 2).trans u).trans
    ((Nat.mul_le_mul (card_le_card im) (Nat.mul_le_mul_left 4 ub)).trans
      (by change T.card*(4*(12*(C+1)*W)) ≤ 48*(C+1)*T.card*W; exact le_of_eq (by ring)))

lemma separate (A : Set ℕ) (R : ℕ) :
    ∃ B : Set ℕ, B ⊆ A ∧
      (∀ x ∈ B, ∀ t : ℕ, 0 < t → t ≤ R → x+t ∉ B) ∧
      ∀ n : ℕ, ((Ioc 0 n).filter (· ∈ A)).card ≤
        (R+1) * ((Ioc 0 n).filter (· ∈ B)).card := by
  let F : ∀ x : ℕ, (∀ y : ℕ, y < x → Prop) → Prop :=
    fun x P ↦ x ∈ A ∧ 0 < x ∧ ∀ (y : ℕ) (l : y < x), x ≤ y+R → ¬P y l
  let B : Set ℕ := {x | Nat.lt_wfRel.wf.fix F x}
  have eq (x : ℕ) : x ∈ B ↔
      x ∈ A ∧ 0 < x ∧ ∀ y < x, x ≤ y+R → y ∉ B := by
    change Nat.lt_wfRel.wf.fix F x ↔ _
    rw [WellFounded.fix_eq]
    rfl
  refine ⟨B,fun x hx ↦ ((eq x).mp hx).1,?_,?_⟩
  · intro x hx t ht tr hy
    exact ((eq _).mp hy).2.2 x (by omega) (by omega) hx
  · intro n
    let T := (Ioc 0 n).filter (· ∈ B)
    have sub : ((Ioc 0 n).filter (· ∈ A)) ⊆
        ((range (R+1)) ×ˢ T).image (fun p ↦ p.2+p.1) := by
      intro x hx
      obtain ⟨a,b⟩ := mem_filter.mp hx
      obtain ⟨l,r⟩ := mem_Ioc.mp a
      by_cases good : x ∈ B
      · exact mem_image.mpr ⟨(0,x),mem_product.mpr ⟨mem_range.mpr (by omega),
          mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,r⟩,good⟩⟩,Nat.add_zero _⟩
      rw [eq] at good
      push Not at good
      obtain ⟨y,hy,yr,by'⟩ := good b l
      exact mem_image.mpr ⟨(x-y,y),mem_product.mpr ⟨mem_range.mpr (by omega),
        mem_filter.mpr ⟨mem_Ioc.mpr ⟨((eq y).mp by').2.1,by omega⟩,by'⟩⟩,
        Nat.add_sub_of_le hy.le⟩
    exact (card_le_card sub).trans (card_image_le.trans (by rw [card_product,card_range]))

open OMA.R_Erdos40_erdos_40_variants_weaker_R1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c89e022f396be9d0ba248a86df11574fa167be25/reductions/Erdos40.erdos_40.variants.weaker.R1.lean (via LTS Wiki)
-- Credit: @NicholasWierenga
-- Separate the representation cap from the density parameter.
open Set Real in
theorem independent_window (k d L : ℕ)
    (hbad : ∀ A : Set ℕ, (∀ n, sumRep A n ≤ k) → ∀ l : ℕ,
      ∃ n, l ≤ n ∧ (d : ℝ)^2 * ((A ∩ Set.Icc 1 n).ncard : ℝ) < Real.sqrt (n : ℝ)) :
    ∃ U : ℕ, ∀ A : Set ℕ, (∀ n, sumRep A n ≤ k) →
      ∃ n, L ≤ n ∧ n ≤ U ∧
        (d : ℝ)^2 * ((A ∩ Set.Icc 1 n).ncard : ℝ) < Real.sqrt (n : ℝ) := by
  classical
  let K : Set (ℕ → Bool) := {f | ∀ n, sumRep (({i : ℕ | f i = true} : Set ℕ)) n ≤ k}
  have hK : IsCompact K := by
    apply IsClosed.isCompact
    have he : K = ⋂ n : ℕ, {f | sumRep (({i : ℕ | f i = true} : Set ℕ)) n ≤ k} := by
      ext f
      simp only [K, Set.mem_ofPred_eq, Set.mem_iInter]
    rw [he]
    apply isClosed_iInter
    intro n
    apply isOpen_compl_iff.mp
    exact isOpen_prefix n fun f g h ↦ by
      change (¬ sumRep (({i : ℕ | f i = true} : Set ℕ)) n ≤ k) ↔ (¬ sumRep (({i : ℕ | g i = true} : Set ℕ)) n ≤ k)
      rw [sumRep_decode_congr h]
  let V : {n : ℕ // L ≤ n} → Set (ℕ → Bool) := fun n ↦
    {f | (d : ℝ)^2 * ((({i : ℕ | f i = true} : Set ℕ) ∩ Set.Icc 1 n.val).ncard : ℝ) < Real.sqrt (n.val : ℝ)}
  have hV : ∀ n, IsOpen (V n) := by
    intro n
    apply isOpen_prefix n.val
    intro f g h
    rw [count_decode_congr h]
  have hcover : K ⊆ ⋃ n, V n := by
    intro f hf
    change ∀ n, sumRep (({i : ℕ | f i = true} : Set ℕ)) n ≤ k at hf
    obtain ⟨n, hn, hfail⟩ := hbad (({i : ℕ | f i = true} : Set ℕ)) hf L
    exact Set.mem_iUnion.mpr ⟨⟨n, hn⟩, hfail⟩
  obtain ⟨s, hs⟩ := hK.elim_finite_subcover V hV hcover
  refine ⟨s.sup Subtype.val, ?_⟩
  intro A hA
  let f : ℕ → Bool := fun i ↦ decide (i ∈ A)
  have hf : ({i : ℕ | f i = true} : Set ℕ) = A := by
    ext i
    exact decide_eq_true_iff
  have hfK : f ∈ K := by
    change ∀ n, sumRep (({i : ℕ | f i = true} : Set ℕ)) n ≤ k
    simpa only [hf] using hA
  obtain ⟨n, hn, hfail⟩ := Set.mem_iUnion₂.mp (hs hfK)
  refine ⟨n.val, n.property, Finset.le_sup (f := Subtype.val) hn, ?_⟩
  change (d : ℝ)^2 * ((({i : ℕ | f i = true} : Set ℕ) ∩ Set.Icc 1 n.val).ncard : ℝ) < Real.sqrt (n.val : ℝ) at hfail
  simpa only [hf] using hfail

lemma popular (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4)
    (D L : ℕ) (hd : 0 < D)
    (low : ∀ n ≥ L, n ≤ D * ((Ioc 0 n).filter (· ∈ A)).card^2) :
    ∃ D : ℕ, ∀ k M : ℕ, ∃ C N : ℕ,
      M ≤ C ∧ C+1 ≤ (M+1)*(48*D+2)^(16*D*(k+2)) ∧ ∀ W > N,
        let B := (Ioc (M*W) (C*W)).filter (· ∈ A)
        W ≤ 48*(C+1)*((Ico 1 W).filter (fun t ↦
          k ≤ (B.filter (fun x ↦ x+t ∈ B)).card)).card := by
  refine ⟨D,?_⟩
  intro k M
  obtain ⟨C,mc,bd,h⟩ := shells A cap D M L low (16*D*(k+2))
  refine ⟨C,L+12*(C+1),mc,bd,?_⟩
  intro W hw B
  apply heavy A cap B W C k _ (by omega)
  · apply Nat.le_of_mul_le_mul_left _ (show 0 < 16*D by omega)
    rw [← mul_assoc]
    exact h W (by omega)
  · intro b hb
    obtain ⟨u,v⟩ := mem_filter.mp hb
    exact ⟨v,(mem_Ioc.mp u).2⟩

/-- Finitely many occurrences of each positive gap. -/
def H1 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) →
    (∀ t : ℕ, 0 < t → ∃ N : ℕ, ∀ x ≥ N, x ∈ A → x+t ∉ A) →
    ¬ (∃ D : ℕ, ∀ k M : ℕ, ∃ C N : ℕ,
      M ≤ C ∧ C+1 ≤ (M+1)*(48*D+2)^(16*D*(k+2)) ∧ ∀ W > N,
        let B := (Ioc (M*W) (C*W)).filter (· ∈ A)
        W ≤ 48*(C+1)*((Ico 1 W).filter (fun t ↦
          k ≤ (B.filter (fun x ↦ x+t ∈ B)).card)).card)

/-- Arbitrarily large gaps each occurring infinitely often. -/
def H2 : Prop :=
  ∀ A : Set ℕ, (∀ n, sumRep A n ≤ 4) →
    (∀ R : ℕ, ∃ t > R, ∀ N : ℕ, ∃ x ≥ N, x ∈ A ∧ x+t ∈ A) →
    ¬ (∃ D : ℕ, ∀ k M : ℕ, ∃ C N : ℕ,
      M ≤ C ∧ C+1 ≤ (M+1)*(48*D+2)^(16*D*(k+2)) ∧ ∀ W > N,
        let B := (Ioc (M*W) (C*W)).filter (· ∈ A)
        W ≤ 48*(C+1)*((Ico 1 W).filter (fun t ↦
          k ≤ (B.filter (fun x ↦ x+t ∈ B)).card)).card)

theorem main : H1 → H2 → OMA.R_Erdos40_erdos_40_variants_weaker_R1.H1 := by
  intro h₁ h₂ d L hd
  have dips (A : Set ℕ) (cap : ∀ n, sumRep A n ≤ 4) (l : ℕ) :
      ∃ n, l ≤ n ∧ (d : ℝ)^2 * ((A ∩ Set.Icc 1 n).ncard : ℝ) < Real.sqrt (n : ℝ) := by
    by_contra! h
    let D := (d^2)^2
    have low (n : ℕ) (hn : l ≤ n) : n ≤ D * ((Ioc 0 n).filter (· ∈ A)).card^2 := by
      have count : (A ∩ Set.Icc 1 n).ncard = ((Ioc 0 n).filter (· ∈ A)).card := by
        have eq : A ∩ Set.Icc 1 n = (↑((Ioc 0 n).filter (· ∈ A)) : Set ℕ) := by
          ext x
          simp only [Set.mem_inter_iff,Set.mem_Icc,mem_coe,mem_filter,mem_Ioc]
          exact and_comm
        rw [eq,Set.ncard_coe_finset]
      have g := not_lt.mpr (h n hn)
      rw [sqrt_bound_iff_nat, count, mul_pow] at g
      exact le_of_not_gt g
    have pos : 0 < D := by unfold D; positivity
    by_cases inf : ∀ R : ℕ, ∃ t > R, ∀ N : ℕ, ∃ x ≥ N, x ∈ A ∧ x+t ∈ A
    · exact h₂ A cap inf (popular A cap D l pos low)
    push Not at inf
    obtain ⟨R,hr⟩ := inf
    obtain ⟨B,ba,sep,cnt⟩ := separate A R
    have bc (n : ℕ) := (sumRep_mono_set ba n).trans (cap n)
    have rare (t : ℕ) (ht : 0 < t) : ∃ N : ℕ, ∀ x ≥ N, x ∈ B → x+t ∉ B := by
      rcases le_or_gt t R with small|big
      · exact ⟨0,fun x _ hx ↦ sep x hx t ht small⟩
      obtain ⟨N,hn⟩ := hr t big
      exact ⟨N,fun x hx b b' ↦ hn x hx (ba b) (ba b')⟩
    apply h₁ B bc rare
    apply popular B bc (D*(R+1)^2) l (by positivity)
    intro n hn
    rw [mul_assoc, ← mul_pow]
    exact (low n hn).trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (cnt n) 2))
  obtain ⟨U, hU⟩ := independent_window 4 d L dips
  refine ⟨U, fun B hB hcap ↦ ?_⟩
  have hBU : (B : Set ℕ) ⊆ Set.Iic U := fun n hn ↦
    Nat.le_of_lt_succ (mem_range.mp ((mem_powerset.mp hB) hn))
  have hglobal (s : ℕ) : sumRep (B : Set ℕ) s ≤ 4 := by
    by_cases hs : s ≤ 2 * U
    · simpa only [sumRep_def, mem_coe] using hcap s (mem_range.mpr (Nat.lt_succ_of_le hs))
    · rw [sumRep_trunc_zero hBU (lt_of_not_ge hs)]
      exact Nat.zero_le _
  obtain ⟨n, hnL, hnU, hsmall⟩ := hU (B : Set ℕ) hglobal
  rw [finite_prefix_count] at hsmall
  exact ⟨n, mem_Icc.mpr ⟨hnL, hnU⟩, (sqrt_bound_iff_nat _ _ _).mp hsmall⟩

end OMA.R_Erdos40_erdos_40_variants_weaker_R1_H1_R1
