import OMAReductions.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1
import Mathlib

-- Reduction wp-give-a-combinatorial-interpretation-of-the-kronecker-coefficients.R1.H2.R1 of step wp-give-a-combinatorial-interpretation-of-the-kronecker-coefficients.R1.H2
-- Credit: @Falcury

namespace OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1_H2_R1

/- Read a table by layers (k,j) in lexicographic order. Row i is a
lattice path from height n-1-p(i) to the shifted part of lam. A horizontal
segment has the table entry as length. At the last layer with a collision,
switch the two prefixes at the first offending adjacent pair of rows.
This preserves each (j,k) mass. The starting permutation changes sign.
Nonintersecting paths force identity starts and the horizontal-strip tests.

H1 asks for the second cancellation, preserving the first strip condition.
H2 asks for a positive rule with just the third sign left. No efficient
matching is required, so matchSigns recovers one from the signed count.
The two tests are related to the integral-matrix crystal operations of
M. van Leeuwen, Double crystals of binary and integral matrices, section 3.
See also E. Vallejo and P. D. Sánchez Salazar on column-row polytopes
(arXiv:2510.16278).

The margins, signs and encoding below are from @zxcipo753 (#284996),
with the original definitions by @flash631. -/

open Finset
open scoped Classical
open OMA.S_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients

/- The signed count determines an abstract pairing. No complexity
hypothesis on the matching itself occurs in the problem. -/
theorem matchSigns {X W : Type} [DecidableEq X] (s : Finset X) (words : Finset W)
    (w : X → ℚ) (signs : ∀ x ∈ s, w x = 1 ∨ w x = -1)
    (count : ∑ x ∈ s, w x = (words.card : ℚ)) :
    ∃ flip : X → X, (∀ x ∈ s, flip x ∈ s) ∧
      (∀ x ∈ s, flip (flip x) = x) ∧
      (∀ x ∈ s, flip x ≠ x → w x + w (flip x) = 0) ∧
      (∀ x ∈ s, flip x = x → w x = 1) ∧
      Nonempty (↥words ≃ ↥(s.filter fun x => flip x = x)) := by
  classical
  let P := s.filter (fun x => w x = 1)
  let N := s.filter (fun x => ¬ w x = 1)
  have neg (x) (hx : x ∈ N) : w x = -1 :=
    (signs x (mem_filter.mp hx).1).resolve_left (mem_filter.mp hx).2
  have bal : P.card = N.card + words.card := by
    have e : (P.card : ℚ) + -(N.card : ℚ) = (words.card : ℚ) := by
      have u := sum_filter_add_sum_filter_not s (fun x => w x = 1) w
      change ∑ x ∈ P, w x + ∑ x ∈ N, w x = _ at u
      rw [sum_congr (s₂ := P) (g := fun _ => (1 : ℚ)) rfl (fun x h => (mem_filter.mp h).2),
        sum_congr (s₂ := N) (g := fun _ => (-1 : ℚ)) rfl neg, count] at u
      simpa using u
    exact_mod_cast (show (P.card : ℚ) = N.card + (words.card : ℚ) by linarith)
  obtain ⟨Q,hQ,size⟩ := exists_subset_card_eq (s := P) (n := N.card) (by omega)
  let e : ↥N ≃ ↥Q := Fintype.equivOfCardEq (by simpa using size.symm)
  let f (x : X) := if h : x ∈ N then (e ⟨x,h⟩).val
    else if k : x ∈ Q then (e.symm ⟨x,k⟩).val else x
  have pos (x) (h : x ∈ Q) := (mem_filter.mp (hQ h)).2
  have out (x) (h : x ∈ Q) : x ∉ N := fun hx => (mem_filter.mp hx).2 (pos x h)
  have onN (x) (h : x ∈ N) : f x = (e ⟨x,h⟩).val := dif_pos h
  have onQ (x) (h : x ∈ Q) : f x = (e.symm ⟨x,h⟩).val := by
    simp only [f,dif_neg (out x h),dif_pos h]
  have data (x) (hx : x ∈ s) :
      f x ∈ s ∧ f (f x) = x ∧ (f x ≠ x → w x + w (f x) = 0) ∧
        (f x = x ↔ x ∈ P \ Q) := by
    by_cases h : x ∈ N
    · have hq : f x ∈ Q := by rw [onN x h]; exact Subtype.property _
      have ne : f x ≠ x := fun a => out x (a ▸ hq) h
      have back : f (f x) = x := by rw [onN x h, onQ _ (Subtype.property _), e.symm_apply_apply]
      refine ⟨(mem_filter.mp (hQ hq)).1,back,fun _ => by rw [neg x h,pos _ hq]; norm_num,?_⟩
      exact iff_of_false ne (fun a => (mem_filter.mp h).2 (mem_filter.mp (mem_sdiff.mp a).1).2)
    by_cases k : x ∈ Q
    · have hn : f x ∈ N := by rw [onQ x k]; exact Subtype.property _
      have ne : f x ≠ x := fun a => h (a ▸ hn)
      have back : f (f x) = x := by rw [onQ x k, onN _ (Subtype.property _), e.apply_symm_apply]
      refine ⟨(mem_filter.mp hn).1,back,fun _ => by rw [pos x k,neg _ hn]; norm_num,?_⟩
      exact iff_of_false ne (fun a => (mem_sdiff.mp a).2 k)
    have ef : f x = x := by simp [f,h,k]
    have pm : x ∈ P := mem_filter.mpr ⟨hx,by by_contra v; exact h (mem_filter.mpr ⟨hx,v⟩)⟩
    exact ⟨ef.symm ▸ hx, by rw [ef,ef], fun ne => (ne ef).elim,
      iff_of_true ef (mem_sdiff.mpr ⟨pm,k⟩)⟩
  refine ⟨f,fun x h => (data x h).1,fun x h => (data x h).2.1,
    fun x h => (data x h).2.2.1,fun x h he =>
      (mem_filter.mp (mem_sdiff.mp ((data x h).2.2.2.mp he)).1).2,?_⟩
  have fixed : s.filter (fun x => f x = x) = P \ Q := by
    ext x
    rw [mem_filter]
    exact ⟨fun h => (data x h.1).2.2.2.mp h.2, fun h => by
      have hx := (mem_filter.mp (mem_sdiff.mp h).1).1
      exact ⟨hx,(data x hx).2.2.2.mpr h⟩⟩
  refine ⟨Fintype.equivOfCardEq ?_⟩
  simp only [Fintype.card_coe,fixed,card_sdiff_of_subset hQ]
  omega

theorem paddedBound (l : List ℕ) (n : ℕ) :
    (∑ i : Fin n, l[i.val]?.getD 0) ≤ l.sum := by
  induction n generalizing l with
  | zero => simp
  | succ n ih =>
    cases l with
    | nil => simp
    | cons a t =>
      rw [Fin.sum_univ_succ]
      simp only [Fin.val_zero, List.getElem?_cons_zero, Option.getD_some,
        Fin.val_succ,List.getElem?_cons_succ,List.sum_cons]
      exact Nat.add_le_add_left (ih t) _

theorem shiftedData {n : ℕ} (lam : Nat.Partition n) :
    StrictAnti (fun i => shiftedExponents lam i) ∧
    ∑ i, shiftedExponents lam i ≤ n + ∑ i : Fin n, (n-1-i.val) := by
  let l := lam.parts.sort (· ≥ ·)
  have h (i : Fin n) : shiftedExponents lam i = l[i.val]?.getD 0 + (n-1-i.val) := rfl
  constructor
  · intro i j ij
    have le : l[j.val]?.getD 0 ≤ l[i.val]?.getD 0 := by
      by_cases hj : j.val < l.length
      · have hi : i.val < l.length := lt_trans ij hj
        rw [List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj]
        exact List.pairwise_iff_get.mp (show l.Pairwise (· ≥ ·) from Multiset.pairwise_sort _ _)
          ⟨_,hi⟩ ⟨_,hj⟩ ij
      · simp [List.getElem?_eq_none (by omega : l.length ≤ j.val)]
    simp only [h]; omega
  · simp only [h,sum_add_distrib]
    have b := paddedBound l n
    have z : l.sum = n := by
      rw [← Multiset.sum_coe,show (↑l : Multiset ℕ) = lam.parts from Multiset.sort_eq _ _,lam.parts_sum]
    omega

/-- Process the tests in descending order. An involution on the first failure
can ignore all subsequent tests. -/
theorem prune {X D A : Type} [LinearOrder A] (s : Finset X) (w : X → ℚ)
    (rank : D → A) (pass : X → D → Prop) (tests : Finset D)
    (step : ∀ d ∈ tests, ∃ f : X → X, ∀ x ∈ s, ¬ pass x d →
      (∀ e ∈ tests, rank d < rank e → pass x e) →
      f x ∈ s ∧ ¬ pass (f x) d ∧ (∀ e ∈ tests, rank d < rank e → pass (f x) e) ∧
        w x + w (f x) = 0 ∧ f (f x) = x)
    (inj : Set.InjOn rank ↑tests) :
    ∑ x ∈ s, w x = ∑ x ∈ s.filter (fun x => ∀ d ∈ tests, pass x d), w x := by
  classical
  induction tests using Finset.induction_on_min_value rank with
  | empty => simp
  | insert d rest fresh lt ih =>
    have inc : rest ⊆ insert d rest := subset_insert _ _
    have more (e : D) (he : e ∈ rest) : rank d < rank e :=
      lt_of_le_of_ne (lt e he) (fun eq => fresh ((inj (mem_insert_self _ _) (inc he) eq).symm ▸ he))
    have ih' := ih (by
      intro c hc
      obtain ⟨g,hg⟩ := step c (inc hc)
      refine ⟨g,fun x hx fail ok => ?_⟩
      have a := hg x hx fail (by
        intro e he hm
        rcases mem_insert.mp he with rfl | m
        · exact (not_lt_of_ge (more c hc).le hm).elim
        · exact ok e m hm)
      exact ⟨a.1,a.2.1,fun e h => a.2.2.1 e (inc h),a.2.2.2⟩)
      (fun _ hx _ hy => inj (inc hx) (inc hy))
    obtain ⟨f,h⟩ := step d (mem_insert_self _ _)
    let T := s.filter (fun x => ∀ e ∈ rest, pass x e)
    let B := T.filter (fun x => ¬ pass x d)
    have pair (x) (hx : x ∈ B) : f x ∈ B ∧ w x + w (f x) = 0 ∧ f (f x) = x := by
      obtain ⟨ht,b⟩ := mem_filter.mp hx
      obtain ⟨m,ok⟩ := mem_filter.mp ht
      have a := h x m b (by
        intro e he higher
        rcases mem_insert.mp he with rfl | e'
        · exact (lt_irrefl _ higher).elim
        · exact ok e e')
      exact ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨a.1,fun e he =>
        a.2.2.1 e (inc he) (more e he)⟩,a.2.1⟩,a.2.2.2⟩
    have zero : ∑ x ∈ B, w x = 0 := by
      apply sum_involution (fun x _ => f x) (fun x hx => (pair x hx).2.1) _
        (fun x hx => (pair x hx).1) (fun x hx => (pair x hx).2.2)
      intro x hx ne eq
      have q := (pair x hx).2.1
      rw [eq] at q
      exact ne (by linarith)
    have eq : s.filter (fun x => ∀ e ∈ insert d rest, pass x e) = T.filter (fun x => pass x d) := by
      ext x
      simp only [T,mem_filter,forall_mem_insert]
      tauto
    rw [eq,ih',← sum_filter_add_sum_filter_not T (fun x => pass x d),zero,add_zero]

/-- At each layer, lower and upper are the horizontal segment endpoints.
Pass compares the start in one row with the end in the next. -/
theorem boundary {L : Type} [LinearOrder L] [Fintype L] (a b : L → ℕ) (u v : ℕ)
    (endpoints : v + ∑ l, b l < u + ∑ l, a l)
    (S : Finset L) (final : ∀ l ∈ S, ∀ t, l < t → t ∈ S)
    (clear : ∀ l ∈ S, v + (∑ t ∈ univ.filter (· < l), b t) + b l <
       u + ∑ t ∈ univ.filter (· < l), a t) :
    v + (∑ t ∈ Sᶜ, b t) < u + ∑ t ∈ Sᶜ, a t := by
  classical
  by_cases h : S.Nonempty
  · let r := S.min' h
    have hr : r ∈ S := S.min'_mem h
    have q : Sᶜ = univ.filter (· < r) := by
      ext t
      simp only [mem_compl,mem_filter,mem_univ,true_and]
      refine ⟨fun no => lt_of_not_ge (fun ge => no ?_),fun lt ht => not_le.mpr lt (min'_le _ _ ht)⟩
      rcases ge.eq_or_lt with e|e
      · exact e ▸ hr
      · exact final r hr t e
    rw [q]
    exact lt_of_le_of_lt (Nat.le_add_right _ _) (clear r hr)
  · simpa [not_nonempty_iff_eq_empty.mp h] using endpoints

theorem splitLayer {L : Type} [LinearOrder L] [Fintype L] (a : L → ℕ) (r : L) :
    (∑ t, a t) = (∑ t ∈ univ.filter (· < r), a t) + a r +
      (∑ t ∈ univ.filter (r < ·), a t) := by
  classical
  have E : univ.filter (fun t => ¬ t < r) = insert r (univ.filter (r < ·)) := by
    ext t
    simp only [mem_filter,mem_insert,mem_univ,true_and,not_lt]
    exact le_iff_eq_or_lt.trans (or_congr eq_comm Iff.rfl)
  rw [← sum_filter_add_sum_filter_not univ (· < r),E,sum_insert (by simp),add_assoc]

theorem adjacentMono {n : ℕ} (p : Equiv.Perm (Fin n))
    (adj : ∀ i j : Fin n, j.val = i.val+1 → p i < p j) : StrictMono p := by
  cases n with
  | zero => intro i; exact Fin.elim0 i
  | succ n => exact Fin.strictMono_iff_lt_succ.mpr (fun i => adj _ _ rfl)

set_option maxHeartbeats 2600000 in
theorem oneAxis {n : ℕ} {L X Y : Type} [LinearOrder L] [Fintype L]
    (s : Finset X) (w : X → ℚ) (p : X → Equiv.Perm (Fin n))
    (a : X → Fin n → L → ℕ) (rest : X → Y) (target : Fin n → ℕ)
    (anti : StrictAnti target)
    (ends : ∀ x ∈ s, ∀ i, (n-1-(p x i).val) + (∑ t, a x i t) = target i)
    (det : ∀ x y, p x = p y → a x = a y → rest x = rest y → x = y)
    (edit : X → Equiv.Perm (Fin n) → (Fin n → L → ℕ) → X)
    (liftEdit : ∀ x ∈ s, ∀ i j : Fin n, i ≠ j → ∀ b : Fin n → L → ℕ,
      (∀ r, n-1-(p x (Equiv.swap i j r)).val + (∑ t, b r t) = target r) →
      (∀ t, ∑ r, b r t = ∑ r, a x r t) →
      let y := edit x (p x * Equiv.swap i j) b
      y ∈ s ∧ p y = p x * Equiv.swap i j ∧ a y = b ∧ rest y = rest x ∧ w x + w y = 0) :
    ∑ x ∈ s, w x = ∑ x ∈ s.filter (fun x => p x = 1 ∧
      ∀ t : L, ∀ i j : Fin n, j.val = i.val+1 →
        (∑ u ∈ univ.filter (· < t), a x j u) + a x j t ≤
          ∑ u ∈ univ.filter (· < t), a x i u), w x := by
  classical
  let D := L × Fin n × Fin n
  let tests : Finset D := univ.filter (fun d => d.2.2.val = d.2.1.val + 1)
  let rank (d : D) : L ×ₗ (Fin n)ᵒᵈ := toLex (d.1,OrderDual.toDual d.2.1)
  let lo (x : X) (i : Fin n) (t : L) :=
    n-1-(p x i).val + ∑ u ∈ univ.filter (· < t), a x i u
  let hi (x : X) (i : Fin n) (t : L) := lo x i t + a x i t
  let pass (x : X) (d : D) := hi x d.2.2 d.1 < lo x d.2.1 d.1
  have before (t u : L) (i j k l : Fin n) :
      rank (t,i,j) < rank (u,k,l) ↔ t < u ∨ t = u ∧ k < i :=
    Prod.Lex.toLex_lt_toLex
  have cut (x) (hx : x ∈ s) (i : Fin n) (t : L) :
      hi x i t + (∑ u ∈ univ.filter (t < ·), a x i u) = target i := by
    have e := ends x hx i
    rw [splitLayer _ t] at e
    unfold hi lo
    omega
  have finish (x) (hx : x ∈ s) (good : ∀ d ∈ tests, pass x d) : p x = 1 := by
    have inc : StrictMono (p x) := by
      have adj (i j : Fin n) (eq : j.val=i.val+1) : p x i < p x j := by
        have h' := boundary (a x i) (a x j) (n-1-(p x i).val) (n-1-(p x j).val)
          (by rw [ends x hx,ends x hx]; exact anti (by omega)) univ
          (by simp) (fun t _ => good (t,i,j) (mem_filter.mpr ⟨mem_univ _,eq⟩))
        simp only [compl_univ,sum_empty,add_zero] at h'
        omega
      exact adjacentMono (p x) adj
    have back : StrictMono (p x).symm := by
      intro i j ij
      exact inc.lt_iff_lt.mp (by simpa using ij)
    ext i
    exact le_antisymm (by simpa using back.id_le (p x i)) (inc.id_le i)
  have filterEq : s.filter (fun x => ∀ d ∈ tests, pass x d) =
      s.filter (fun x => p x = 1 ∧ ∀ t : L, ∀ i j : Fin n, j.val = i.val+1 →
        (∑ u ∈ univ.filter (· < t), a x j u) + a x j t ≤
          ∑ u ∈ univ.filter (· < t), a x i u) := by
    ext x
    simp only [mem_filter]
    refine and_congr_right (fun hx => ?_)
    constructor
    · intro ok
      have e := finish x hx ok
      refine ⟨e,fun t i j eq => ?_⟩
      have q := ok (t,i,j) (mem_filter.mpr ⟨mem_univ _,eq⟩)
      simp only [pass,hi,lo,e,Equiv.Perm.one_apply] at q
      omega
    · rintro ⟨e,ok⟩ ⟨t,i,j⟩ h
      have eq : j.val = i.val+1 := (mem_filter.mp h).2
      have q := ok t i j eq
      simp only [pass,hi,lo,e,Equiv.Perm.one_apply]
      omega
  rw [← filterEq]
  refine (prune s w rank pass tests ?_ ?_).trans ?_
  · rintro ⟨t,i,j⟩ ht
    have adj : j.val = i.val+1 := (mem_filter.mp ht).2
    have ij : i < j := by omega
    let τ := Equiv.swap i j
    let new (x : X) (r : Fin n) (u : L) :=
      if u < t then a x (τ r) u else
      if u = t then hi x r t - lo x (τ r) t else a x r u
    let f (x : X) := edit x (p x * τ) (new x)
    let first (x : X) := x ∈ s ∧ ¬ pass x (t,i,j) ∧
      ∀ e ∈ tests, rank (t,i,j) < rank e → pass x e
    have act (x) (hx : first x) :
        first (f x) ∧ p (f x) = p x * τ ∧ a (f x) = new x ∧
        rest (f x) = rest x ∧ w x + w (f x) = 0 ∧
        (∀ r, lo (f x) r t = lo x (τ r) t) ∧ (∀ r, hi (f x) r t = hi x r t) := by
      have above : hi x j t < hi x i t := by
        have z := boundary (a x i) (a x j) (n-1-(p x i).val) (n-1-(p x j).val)
          (by rw [ends x hx.1,ends x hx.1]; exact anti ij)
          (univ.filter (t < ·)) (fun l hl r lr =>
            mem_filter.mpr ⟨mem_univ _,lt_trans (mem_filter.mp hl).2 lr⟩)
          (fun l hl => hx.2.2 (l,i,j) (mem_filter.mpr ⟨mem_univ _,adj⟩)
            ((before _ _ _ _ _ _).mpr (Or.inl (mem_filter.mp hl).2)))
        have zi := sum_add_sum_compl (univ.filter (t < ·)) (a x i)
        have zj := sum_add_sum_compl (univ.filter (t < ·)) (a x j)
        have ci := cut x hx.1 i t
        have cj := cut x hx.1 j t
        have ei := ends x hx.1 i
        have ej := ends x hx.1 j
        omega
      have fits (r) : lo x (τ r) t ≤ hi x r t := by
        by_cases ri : r = i
        · subst r
          rw [show τ i = j from Equiv.swap_apply_left i j]
          exact le_trans (Nat.le_add_right _ _) above.le
        by_cases rj : r = j
        · subst r
          rw [show τ j = i from Equiv.swap_apply_right i j]
          exact le_of_not_gt hx.2.1
        rw [show τ r = r from Equiv.swap_apply_of_ne_of_ne ri rj]
        exact Nat.le_add_right _ _
      have firstEq (r) : (∑ u ∈ univ.filter (· < t), new x r u) =
          ∑ u ∈ univ.filter (· < t), a x (τ r) u :=
        sum_congr rfl (fun u hu => if_pos (mem_filter.mp hu).2)
      have late (r u) (h : t < u) : new x r u = a x r u :=
        by simp only [new,if_neg (not_lt.mpr h.le),if_neg h.ne']
      have atCut (r) : lo x (τ r) t + new x r t = hi x r t := by
        simp only [new,lt_irrefl,↓reduceIte,Nat.add_sub_of_le (fits r)]
      have totals (r) : n-1-(p x (τ r)).val + (∑ u, new x r u) = target r := by
        rw [splitLayer _ t,firstEq, sum_congr (s₂ := univ.filter (t < ·)) (g := a x r) rfl
          (fun u hu => late r u (mem_filter.mp hu).2)]
        have l := atCut r
        unfold lo at l
        rw [← Nat.add_assoc,← Nat.add_assoc,l]
        exact cut x hx.1 r t
      have layers (u) : ∑ r, new x r u = ∑ r, a x r u := by
        rcases lt_trichotomy u t with l|rfl|l
        · exact Fintype.sum_equiv τ _ _ (fun r => if_pos l)
        · have e := sum_congr (s₁ := univ) rfl (fun r _ => atCut r)
          simp only [hi,sum_add_distrib] at e
          rw [Fintype.sum_equiv τ _ (fun r => lo x r u) (fun r => rfl)] at e
          exact Nat.add_left_cancel e
        · exact sum_congr rfl (fun r _ => late r u l)
      obtain ⟨mem,perm,arr,unchanged,wt⟩ :
          f x ∈ s ∧ p (f x) = p x * τ ∧ a (f x) = new x ∧ rest (f x) = rest x ∧
            w x + w (f x) = 0 := liftEdit x hx.1 i j ij.ne (new x) totals layers
      have low (r) : lo (f x) r t = lo x (τ r) t := by
        simp only [lo,perm,Equiv.Perm.mul_apply,arr,firstEq]
      have high (r) : hi (f x) r t = hi x r t := by
        change lo (f x) r t + a (f x) r t = _
        rw [low,arr,atCut]
      refine ⟨⟨mem,?_,?_⟩,perm,arr,unchanged,wt,low,high⟩
      · change ¬ hi (f x) j t < lo (f x) i t
        rw [low,high,show τ i = j from Equiv.swap_apply_left i j]
        exact not_lt.mpr (Nat.le_add_right _ _)
      · rintro ⟨v,k,l⟩ he higher
        have ok : hi x l v < lo x k v := hx.2.2 _ he higher
        change hi (f x) l v < lo (f x) k v
        rcases (before _ _ _ _ _ _).mp higher with h|⟨rfl,h⟩
        · have fixed (r) : hi (f x) r v = hi x r v := by
            have c := cut (f x) mem r v
            rw [arr,sum_congr (s₂ := univ.filter (v < ·)) (g := a x r) rfl
              (fun u hu => late r u (h.trans (mem_filter.mp hu).2))] at c
            exact Nat.add_right_cancel (c.trans (cut x hx.1 r v).symm)
          have b := fixed k
          unfold hi at b
          rw [arr,late k v h] at b
          rw [fixed, Nat.add_right_cancel b]
          exact ok
        · rw [high,low,show τ k = k from Equiv.swap_apply_of_ne_of_ne h.ne (h.trans ij).ne]
          exact ok
    refine ⟨f, fun x m bad previous => ?_⟩
    obtain ⟨m',pe,ae,re,wt,low,high⟩ := act x ⟨m,bad,previous⟩
    obtain ⟨_,pe',ae',re',_⟩ := act (f x) m'
    refine ⟨m'.1,m'.2.1,m'.2.2,wt,det _ _ ?_ ?_ (re'.trans re)⟩
    · rw [pe',pe]
      ext r
      simp [τ]
    · rw [ae']
      funext r u
      rcases lt_trichotomy u t with l|rfl|l
      · simp only [new,if_pos l,ae,τ,Equiv.swap_apply_self]
      · simp only [new,lt_irrefl,↓reduceIte,high,low,τ,Equiv.swap_apply_self]
        exact Nat.add_sub_cancel_left _ _
      · simp only [new,if_neg (not_lt.mpr l.le),if_neg l.ne',ae]
  · rintro ⟨t,i,j⟩ h ⟨v,k,l⟩ h' eq
    have a₁ : j.val = i.val+1 := (mem_filter.mp h).2
    have a₂ : l.val = k.val+1 := (mem_filter.mp h').2
    have et : t = v := congrArg (fun z => (ofLex z).1) eq
    have ei : i = k := congrArg (fun z : L ×ₗ (Fin n)ᵒᵈ => OrderDual.ofDual ((ofLex z).2 : (Fin n)ᵒᵈ)) eq
    have ej : j = l := by omega
    rw [et,ei,ej]
  · apply sum_congr _ (fun _ _ => rfl)
    ext; simp only [mem_filter]

theorem layer_sum {n : ℕ} (a : Fin n → Fin n → ℕ) :
    (∑ t : Fin n ×ₗ Fin n, a (ofLex t).2 (ofLex t).1) = ∑ j, ∑ k, a j k := by
  rw [← sum_comm,← Fintype.sum_prod_type (fun x : Fin n × Fin n => a x.2 x.1)]
  exact Fintype.sum_equiv ofLex _ _ (fun _ => rfl)

set_option maxHeartbeats 1500000 in
theorem firstAxis (n : ℕ) (lam μ ν : Nat.Partition n) :
    let P := Equiv.Perm (Fin n)
    let A := Fin n → Fin n → Fin n → Fin (n + 1)
    let X := P × P × P × A
    let w := fun x : X =>
      ((↑(Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 * Equiv.Perm.sign x.2.2.1) : ℤ) : ℚ)
    let tables := Finset.univ.filter fun x : X =>
      let a := x.2.2.2
      (∀ i, (∑ j, ∑ k, (a i j k).val) + (n - 1 - (x.1 i).val) = shiftedExponents lam i) ∧
      (∀ j, (∑ i, ∑ k, (a i j k).val) + (n - 1 - (x.2.1 j).val) = shiftedExponents μ j) ∧
      (∀ k, (∑ i, ∑ j, (a i j k).val) + (n - 1 - (x.2.2.1 k).val) = shiftedExponents ν k)
    let clear := fun a : A => ∀ t : Fin n ×ₗ Fin n, ∀ i j : Fin n, j.val = i.val+1 →
      (∑ u ∈ univ.filter (· < t), (a j (ofLex u).2 (ofLex u).1).val) +
        (a j (ofLex t).2 (ofLex t).1).val ≤
      ∑ u ∈ univ.filter (· < t), (a i (ofLex u).2 (ofLex u).1).val
    let R := tables.filter (fun x => x.1 = 1 ∧ clear x.2.2.2)
    ∑ x ∈ tables, w x = ∑ x ∈ R, w x := by
  intro P A X w tables clear R
  let L := Fin n ×ₗ Fin n
  let a (x : X) (i : Fin n) (t : L) := (x.2.2.2 i (ofLex t).2 (ofLex t).1).val
  let p (x : X) := x.1
  let rest (x : X) := (x.2.1, x.2.2.1)
  let edit (x : X) (q : P) (b : Fin n → L → ℕ) : X :=
    (q,x.2.1,x.2.2.1,fun i j k => ⟨min (b i (toLex (k,j))) n,by omega⟩)
  have ends (x) (hx : x ∈ tables) (i : Fin n) :
      n-1-(p x i).val + (∑ t, a x i t) = shiftedExponents lam i := by
    have e := (mem_filter.mp hx).2.1 i
    rw [add_comm,show (∑ t, a x i t) = ∑ j, ∑ k, (x.2.2.2 i j k).val from
      layer_sum (fun j k => (x.2.2.2 i j k).val)]
    exact e
  have cap (x) (hx : x ∈ tables) (t) : (∑ i, a x i t) ≤ n := by
    have bound := (shiftedData lam).2
    have total := sum_congr (s₁ := univ) rfl (fun i _ => ends x hx i)
    rw [sum_add_distrib,Equiv.sum_comp (p x) (fun i : Fin n => n-1-i.val)] at total
    have le : (∑ i, a x i t) ≤ ∑ i, ∑ u, a x i u :=
      sum_le_sum (fun i _ => single_le_sum (f := a x i) (fun _ _ => Nat.zero_le _) (mem_univ t))
    have h := total.le.trans bound
    omega
  have det (x y : X) (pe : p x = p y) (ae : a x = a y) (re : rest x = rest y) : x = y := by
    refine Prod.ext pe (Prod.ext (Prod.mk.inj re).1 (Prod.ext (Prod.mk.inj re).2 ?_))
    funext i j k
    exact Fin.ext (congrFun (congrFun ae i) (toLex (k,j)))
  refine (oneAxis tables w p a rest _ (shiftedData lam).1 ends det edit ?_).trans ?_
  · intro x hx i j ne b row mass
    let y := edit x (p x * Equiv.swap i j) b
    have byeq (r : Fin n) (t : L) : a y r t = b r t := by
      have h := (single_le_sum (f := fun z => b z t) (fun _ _ => Nat.zero_le _) (mem_univ r))
      rw [mass] at h
      exact min_eq_left (le_trans h (cap x hx t))
    have same (u v : Fin n) : (∑ r, (y.2.2.2 r u v).val) =
        ∑ r, (x.2.2.2 r u v).val :=
      (sum_congr rfl (fun r _ => byeq r (toLex (v,u)))).trans (mass (toLex (v,u)))
    have data := (mem_filter.mp hx).2
    refine ⟨mem_filter.mpr ⟨mem_univ _,?_,?_,?_⟩,rfl,funext (fun r => funext (byeq r)),rfl,?_⟩
    · intro r
      have z := row r
      rw [← show (∑ t, a y r t) = ∑ u, ∑ v, (y.2.2.2 r u v).val from
        layer_sum (fun u v => (y.2.2.2 r u v).val),add_comm]
      simp_rw [byeq]
      exact z
    · intro u
      rw [sum_comm]
      rw [sum_congr (s₁ := univ) rfl (fun v _ => same u v),sum_comm]
      exact data.2.1 u
    · intro v
      rw [sum_comm]
      rw [sum_congr (s₁ := univ) rfl (fun u _ => same u v),sum_comm]
      exact data.2.2 v
    · simp [w,edit,p,map_mul,Equiv.Perm.sign_swap ne]
  · apply sum_congr _ (fun _ _ => rfl)
    ext x
    simp only [R,mem_filter,clear,a,p,L]

def H1 : Prop :=
  ∀ (n : ℕ) (lam μ ν : Nat.Partition n),
    let P := Equiv.Perm (Fin n)
    let A := Fin n → Fin n → Fin n → Fin (n + 1)
    let X := P × P × P × A
    let w := fun x : X =>
      ((↑(Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 * Equiv.Perm.sign x.2.2.1) : ℤ) : ℚ)
    let tables := Finset.univ.filter fun x : X =>
      let a := x.2.2.2
      (∀ i, (∑ j, ∑ k, (a i j k).val) + (n - 1 - (x.1 i).val) = shiftedExponents lam i) ∧
      (∀ j, (∑ i, ∑ k, (a i j k).val) + (n - 1 - (x.2.1 j).val) = shiftedExponents μ j) ∧
      (∀ k, (∑ i, ∑ j, (a i j k).val) + (n - 1 - (x.2.2.1 k).val) = shiftedExponents ν k)
    let clear := fun a : A => ∀ t : Fin n ×ₗ Fin n, ∀ i j : Fin n, j.val = i.val+1 →
      (∑ u ∈ univ.filter (· < t), (a j (ofLex u).2 (ofLex u).1).val) +
        (a j (ofLex t).2 (ofLex t).1).val ≤
      ∑ u ∈ univ.filter (· < t), (a i (ofLex u).2 (ofLex u).1).val
    let R := tables.filter (fun x => x.1 = 1 ∧ clear x.2.2.2)
    let C := R.filter (fun x => x.2.1 = 1 ∧ clear (fun i j k => x.2.2.2 j i k))
    ∑ x ∈ R, w x = ∑ x ∈ C, w x

def H2 : Prop :=
  ∃ (bound : Polynomial ℕ) (verify : (List Bool × List Bool) → Bool),
    IsPolyTimeVerifier verify ∧
    ∀ (n : ℕ) (lam μ ν : Nat.Partition n),
    let P := Equiv.Perm (Fin n)
    let A := Fin n → Fin n → Fin n → Fin (n + 1)
    let X := P × P × P × A
    let w := fun x : X =>
      ((↑(Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 * Equiv.Perm.sign x.2.2.1) : ℤ) : ℚ)
    let tables := Finset.univ.filter fun x : X =>
      let a := x.2.2.2
      (∀ i, (∑ j, ∑ k, (a i j k).val) + (n - 1 - (x.1 i).val) = shiftedExponents lam i) ∧
      (∀ j, (∑ i, ∑ k, (a i j k).val) + (n - 1 - (x.2.1 j).val) = shiftedExponents μ j) ∧
      (∀ k, (∑ i, ∑ j, (a i j k).val) + (n - 1 - (x.2.2.1 k).val) = shiftedExponents ν k)
    let clear := fun a : A => ∀ t : Fin n ×ₗ Fin n, ∀ i j : Fin n, j.val = i.val+1 →
      (∑ u ∈ univ.filter (· < t), (a j (ofLex u).2 (ofLex u).1).val) +
        (a j (ofLex t).2 (ofLex t).1).val ≤
      ∑ u ∈ univ.filter (· < t), (a i (ofLex u).2 (ofLex u).1).val
    let R := tables.filter (fun x => x.1 = 1 ∧ clear x.2.2.2)
    let C := R.filter (fun x => x.2.1 = 1 ∧ clear (fun i j k => x.2.2.2 j i k))
    let input := encodePartitions (lam.parts.sort (· ≥ ·))
      (μ.parts.sort (· ≥ ·)) (ν.parts.sort (· ≥ ·))
    ∑ x ∈ C, w x = (acceptedCertificateCount bound verify input : ℚ)

theorem main : H1 → H2 → OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1.H2 := by
  rintro hC ⟨bound,verify,poly,hV⟩
  refine ⟨bound,verify,poly,?_⟩
  intro n lam μ ν P X w tables input words
  apply matchSigns tables words w
  · intro x _
    rcases Int.units_eq_one_or (Equiv.Perm.sign x.1 * Equiv.Perm.sign x.2.1 *
        Equiv.Perm.sign x.2.2.1) with h|h <;> simp only [w,h] <;> norm_num
  · exact (firstAxis n lam μ ν).trans ((hC n lam μ ν).trans (hV n lam μ ν))

end OMA.R_wp_give_a_combinatorial_interpretation_of_the_kronecker_coefficients_R1_H2_R1
