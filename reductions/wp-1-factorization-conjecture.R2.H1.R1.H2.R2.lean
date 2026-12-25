import OMAReductions.R_wp_1_factorization_conjecture_R2_H1_R1
import Mathlib

-- Credit: @Falcury
/-!
# Extending a coloring across two nonadjacent vertices

Remove two nonadjacent vertices with neighborhoods X and Y. In a balanced
edge coloring of the remaining graph every color misses two surviving
vertices. Write M i for those vertices. At a vertex v the number of missing
colors equals the number of the two removed stars incident with v.

To restore the X-star, assign each color a distinct neighbor in X that
misses it. Its other missing vertex is then forced on the Y-star. Hall
deficits on X for S are exactly the deficits on Y for the complement of S.
Thus checking both sides through half the colors suffices. In particular
if the two neighborhoods differ by at most one vertex on either side,
there is no obstruction at all.

The remaining problems are to obtain a balanced coloring and, when needed,
to repair the first level at which a small Hall test fails.
-/
namespace OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R2

open Finset SimpleGraph
open scoped Classical

section

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

lemma hole_count (M : Fin n → Finset V) (S : Finset (Fin n))
    (two : ∀ i, (M i).card = 2) :
    (∑ v : V, (S.filter fun i => v ∈ M i).card) = 2 * S.card := by
  calc
    _ = ∑ i ∈ S, (univ.filter fun v => v ∈ M i).card := by
      simp only [card_filter]
      rw [sum_comm]
    _ = ∑ _ ∈ S, 2 := by simp [two]
    _ = _ := by simp [mul_comm]

lemma complementary (M : Fin n → Finset V) (X Y : Finset V)
    (two : ∀ i, (M i).card = 2)
    (cap : ∀ v, (univ.filter fun i => v ∈ M i).card =
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
    (S : Finset (Fin n)) :
    (X ∩ S.biUnion M).card + Y.card = 2 * S.card + (Y ∩ Sᶜ.biUnion M).card := by
  have point (v : V) :
      (if v ∈ X ∩ S.biUnion M then 1 else 0 : ℕ) + (if v ∈ Y then 1 else 0) =
      (S.filter fun i => v ∈ M i).card + (if v ∈ Y ∩ Sᶜ.biUnion M then 1 else 0) := by
    have part : (S.filter fun i => v ∈ M i).card +
        (Sᶜ.filter fun i => v ∈ M i).card = (univ.filter fun i => v ∈ M i).card := by
      have h := Finset.card_filter_add_card_filter_not
        (s := univ.filter fun i => v ∈ M i) (fun i => i ∈ S)
      rw [show (S.filter fun i => v ∈ M i) =
        (univ.filter fun i => v ∈ M i).filter (fun i => i ∈ S) by ext; simp [and_comm],
        show (Sᶜ.filter fun i => v ∈ M i) =
        (univ.filter fun i => v ∈ M i).filter (fun i => i ∉ S) by ext; simp [and_comm]]
      exact h
    have hit (T : Finset (Fin n)) :
        v ∈ T.biUnion M ↔ 0 < (T.filter fun i => v ∈ M i).card := by
      simp [Finset.card_pos, Finset.Nonempty]
    rw [cap] at part
    simp only [mem_inter,hit]
    by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;>
      simp only [hx,hy, if_true, if_false, true_and, false_and] at part ⊢ <;> (try split_ifs) <;> omega
  have aggregate := Finset.sum_congr (s₁ := univ) rfl (fun v _ => point v)
  have size (Z : Finset V) : (∑ v : V, if v ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
  rw [sum_add_distrib,sum_add_distrib,size,size,size,hole_count M S two] at aggregate
  exact aggregate

theorem half_hall (M : Fin n → Finset V) (X Y : Finset V)
    (cy : Y.card = n) (two : ∀ i, (M i).card = 2)
    (cap : ∀ v, (univ.filter fun i => v ∈ M i).card =
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
    (small : ∀ S : Finset (Fin n), 2 * S.card ≤ n →
      S.card ≤ (X ∩ S.biUnion M).card ∧ S.card ≤ (Y ∩ S.biUnion M).card) :
    ∃ g : Fin n → V, Function.Injective g ∧ ∀ i, g i ∈ X ∩ M i := by
  apply (Finset.all_card_le_biUnion_card_iff_exists_injective (fun i => X ∩ M i)).mp
  intro S
  rw [show S.biUnion (fun i => X ∩ M i) = X ∩ S.biUnion M by
    ext v; simp only [mem_inter,mem_biUnion]; aesop]
  by_cases h : 2 * S.card ≤ n
  · exact (small S h).1
  have size := Finset.card_compl S
  rw [Fintype.card_fin] at size
  have := (small Sᶜ (by omega)).2
  have := complementary M X Y two cap S
  omega

end

section

variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ}

lemma nearly_equal (M : Fin n → Finset V) (X Y : Finset V)
    (two : ∀ i, (M i).card = 2)
    (cap : ∀ v, (univ.filter fun i => v ∈ M i).card =
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
    (near : (Y \ X).card ≤ 1) (S : Finset (Fin n)) :
    S.card ≤ (X ∩ S.biUnion M).card := by
  have point (v : V) :
      (S.filter fun i => v ∈ M i).card ≤
        2 * (if v ∈ X ∩ S.biUnion M then 1 else 0) +
        (if v ∈ Y \ X then 1 else 0) := by
    have le := (card_le_card (filter_subset_filter (fun i => v ∈ M i)
      (subset_univ S))).trans_eq (cap v)
    have hit : v ∈ S.biUnion M ↔ 0 < (S.filter fun i => v ∈ M i).card := by
      simp [Finset.card_pos, Finset.Nonempty]
    simp only [mem_sdiff,mem_inter,hit]
    by_cases hx : v ∈ X <;> by_cases hy : v ∈ Y <;>
      simp only [hx,hy, if_true, if_false, true_and, false_and, not_true_eq_false, not_false_eq_true, and_true, and_false] at le ⊢ <;> (try split_ifs) <;> omega
  have agg := Finset.sum_le_sum (s := univ) (fun v _ => point v)
  have size (Z : Finset V) : (∑ v : V, if v ∈ Z then 1 else 0 : ℕ) = Z.card := by simp
  rw [hole_count M S two,sum_add_distrib,← Finset.mul_sum,size,size] at agg
  omega

omit [Fintype V] in
lemma other_star (M : Fin n → Finset V) (X Y : Finset V) (cx : X.card = n)
    (two : ∀ i, (M i).card = 2)
    (cap : ∀ v, (univ.filter fun i => v ∈ M i).card =
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
    (g : Fin n → V) (inj : Function.Injective g) (pick : ∀ i, g i ∈ X ∩ M i) :
    univ.image g = X ∧ ∃ h : Fin n → V, Function.Injective h ∧ univ.image h = Y ∧
      ∀ i, h i ∈ M i ∧ g i ≠ h i := by
  have img : univ.image g = X := by
    refine eq_of_subset_of_card_le ?_ ?_
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact (mem_inter.mp (pick i)).1
    rw [card_image_of_injective _ inj,card_univ,Fintype.card_fin,cx]
  have rest (i : Fin n) : ∃ v, (M i).erase (g i) = {v} :=
    card_eq_one.mp (by rw [card_erase_of_mem (mem_inter.mp (pick i)).2,two])
  choose h hh using rest
  have hmem (i) : h i ∈ M i ∧ g i ≠ h i := by
    have h' : h i ∈ (M i).erase (g i) := by rw [hh]; simp
    exact ⟨(mem_erase.mp h').2,(mem_erase.mp h').1.symm⟩
  have count (v : V) : (univ.filter fun i => h i = v).card = if v ∈ Y then 1 else 0 := by
    have gcount : (univ.filter fun i => g i = v).card = if v ∈ X then 1 else 0 := by
      rw [← img]
      split
      · rename_i hv
        obtain ⟨i,_,rfl⟩ := mem_image.mp hv
        exact card_eq_one.mpr ⟨i, by ext; simp [inj.eq_iff]⟩
      rename_i hv
      exact card_eq_zero.mpr (eq_empty_of_forall_notMem fun i hi =>
        hv (mem_image.mpr ⟨i,mem_filter.mp hi⟩))
    have eq : (univ.filter fun i => v ∈ M i) =
        (univ.filter fun i => g i = v) ∪ (univ.filter fun i => h i = v) := by
      ext i
      simp only [mem_union,mem_filter,mem_univ,true_and]
      constructor
      · intro hv
        by_cases q : g i = v
        · exact .inl q
        have hv' : v ∈ (M i).erase (g i) := mem_erase.mpr ⟨Ne.symm q,hv⟩
        rw [hh,mem_singleton] at hv'
        exact .inr hv'.symm
      rintro (rfl | rfl)
      · exact (mem_inter.mp (pick i)).2
      exact (hmem i).1
    have dis : Disjoint (univ.filter fun i => g i = v) (univ.filter fun i => h i = v) :=
      disjoint_left.mpr fun i hi hi' =>
        (hmem i).2 ((mem_filter.mp hi).2.trans (mem_filter.mp hi').2.symm)
    have c := cap v
    rw [eq,card_union_of_disjoint dis,gcount] at c
    exact Nat.add_left_cancel c
  refine ⟨img,h,?_,?_,hmem⟩
  · intro i j e
    have bound : (univ.filter fun k => h k = h j).card ≤ 1 := by rw [count]; split <;> simp
    exact Finset.card_le_one.mp bound i (mem_filter.mpr ⟨mem_univ _,e⟩) j
      (mem_filter.mpr ⟨mem_univ _,rfl⟩)
  ext v
  have eq : v ∈ univ.image h ↔ 0 < (univ.filter fun i => h i = v).card := by
    simp [Finset.card_pos, Finset.Nonempty]
  rw [eq,count]
  by_cases hv : v ∈ Y <;> simp [hv]

end

section
variable {V : Type} [Fintype V] [DecidableEq V] {n : ℕ} [NeZero n]

lemma paint_stars (G : SimpleGraph V) [DecidableRel G.Adj]
    (x y : V) (ne : x ≠ y) (nonedge : ¬ G.Adj x y)
    (M : Fin n → Finset V) (f : V → V → Fin n)
    (sym : ∀ a b, f a b = f b a)
    (proper : ∀ a b c, a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x → c ≠ y →
      G.Adj a b → G.Adj a c → f a b = f a c → b = c)
    (miss : ∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → a ∉ M (f a b))
    (g h : Fin n → V) (ig : Function.Injective g) (ih : Function.Injective h)
    (gx : univ.image g = G.neighborFinset x) (hy : univ.image h = G.neighborFinset y)
    (gm : ∀ i, g i ∈ M i) (hm : ∀ i, h i ∈ M i ∧ g i ≠ h i) :
    Nonempty (G.lineGraph.Coloring (Fin n)) := by
  let p := Function.invFun g
  let q := Function.invFun h
  have gp (a : V) (ha : G.Adj x a) : g (p a) = a := by
    have mem : a ∈ univ.image g := by rw [gx,mem_neighborFinset]; exact ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    rw [show p (g i) = i from Function.leftInverse_invFun ig i]
  have hq (a : V) (ha : G.Adj y a) : h (q a) = a := by
    have mem : a ∈ univ.image h := by rw [hy,mem_neighborFinset]; exact ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp mem
    rw [show q (h i) = i from Function.leftInverse_invFun ih i]
  let c (a b : V) := if a = x then p b else if b = x then p a else
    if a = y then q b else if b = y then q a else f a b
  have cs (a b : V) : c a b = c b a := by
    unfold c
    split_ifs <;> first | exact sym _ _ | rfl | grind
  apply OMA.R_wp_1_factorization_conjecture_R2.coloring_of_pair G c cs
  intro a b d ab ad eq
  by_cases ax : a = x
  · subst a
    have e : p b = p d := by simpa [c] using eq
    exact (gp b ab).symm.trans ((congrArg g e).trans (gp d ad))
  by_cases ay : a = y
  · subst a
    have bx : b ≠ x := fun e => nonedge (e ▸ ab.symm)
    have dx : d ≠ x := fun e => nonedge (e ▸ ad.symm)
    have e : q b = q d := by simpa [c,ne.symm,bx,dx] using eq
    exact (hq b ab).symm.trans ((congrArg h e).trans (hq d ad))
  have distinct (ax' : G.Adj a x) (ay' : G.Adj a y) : p a ≠ q a := by
    intro e
    apply (hm (p a)).2
    rw [gp a ax'.symm,e,hq a ay'.symm]
  have freshX (w : V) (wx : w ≠ x) (wy : w ≠ y) (aw : G.Adj a w) (ax' : G.Adj a x) :
      p a ≠ f a w := by
    intro e
    apply miss a w ax ay wx wy aw
    rw [← e]
    simpa only [gp a ax'.symm] using gm (p a)
  have freshY (w : V) (wx : w ≠ x) (wy : w ≠ y) (aw : G.Adj a w) (ay' : G.Adj a y) :
      q a ≠ f a w := by
    intro e
    apply miss a w ax ay wx wy aw
    rw [← e]
    simpa only [hq a ay'.symm] using (hm (q a)).1
  by_cases bx : b = x
  · subst b
    by_cases dx : d = x
    · exact dx.symm
    by_cases dy : d = y
    · subst d
      exact (distinct ab ad (by simpa [c,ax,ay,ne.symm] using eq)).elim
    exact (freshX d dx dy ad ab (by simpa [c,ax,ay,dx,dy] using eq)).elim
  by_cases by' : b = y
  · subst b
    by_cases dx : d = x
    · subst d
      exact (distinct ad ab (by simpa [c,ax,ay,ne.symm] using eq.symm)).elim
    by_cases dy : d = y
    · exact dy.symm
    exact (freshY d dx dy ad ab (by simpa [c,ax,ay,ne.symm,dx,dy] using eq)).elim
  by_cases dx : d = x
  · subst d
    exact (freshX b bx by' ab ad (by simpa [c,ax,ay,bx,by'] using eq.symm)).elim
  by_cases dy : d = y
  · subst d
    exact (freshY b bx by' ab ad (by simpa [c,ax,ay,ne.symm,bx,by'] using eq.symm)).elim
  exact proper a b d ax ay bx by' dx dy ab ad (by simpa [c,ax,ay,bx,by',dx,dy] using eq)

end

/-- Color the graph on the surviving vertices, leaving two holes per color.
The capacity equation records how many edges were removed at each vertex. -/
def H1 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      ∃ x y, x ≠ y ∧ ¬ G.Adj x y ∧
        let X := G.neighborFinset x
        let Y := G.neighborFinset y
        let Balanced := fun (f : Fin (2*n) → Fin (2*n) → Fin n) (M : Fin n → Finset (Fin (2*n))) =>
          (∀ a b, f a b = f b a) ∧
          (∀ a b c, a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x → c ≠ y →
            G.Adj a b → G.Adj a c → f a b = f a c → b = c) ∧
          (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → a ∉ M (f a b)) ∧
          (∀ i, (M i).card = 2) ∧
          (∀ v, (univ.filter fun i => v ∈ M i).card =
            (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
        ∃ f M, Balanced f M

/-- Eliminate a smallest Hall obstruction on at most half the colors, preserving
the tests on all smaller sets. Only partial colorings occur in this question. -/
def H2 : Prop :=
  ∀ n : ℕ, Odd n → 3 ≤ n →
    ∀ (G : SimpleGraph (Fin (2 * n))) [DecidableRel G.Adj], G.IsRegularOfDegree n →
      (∀ A : Finset (Fin (2 * n)), A.card = n →
        3 * n - 3 < 2 * ((A ×ˢ Aᶜ).filter (fun p => G.Adj p.1 p.2)).card) →
      ∀ x y, x ≠ y → ¬ G.Adj x y →
        let X := G.neighborFinset x
        let Y := G.neighborFinset y
        let Balanced := fun (f : Fin (2*n) → Fin (2*n) → Fin n) (M : Fin n → Finset (Fin (2*n))) =>
          (∀ a b, f a b = f b a) ∧
          (∀ a b c, a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x → c ≠ y →
            G.Adj a b → G.Adj a c → f a b = f a c → b = c) ∧
          (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → a ∉ M (f a b)) ∧
          (∀ i, (M i).card = 2) ∧
          (∀ v, (univ.filter fun i => v ∈ M i).card =
            (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
        let Good := fun (M : Fin n → Finset (Fin (2*n))) (S : Finset (Fin n)) =>
          S.card ≤ (X ∩ S.biUnion M).card ∧ S.card ≤ (Y ∩ S.biUnion M).card
        (1 < (Y \ X).card ∨ 1 < (X \ Y).card) →
        ∀ f M, Balanced f M → ∀ C : Finset (Fin n), 2 * C.card ≤ n →
          (∀ T : Finset (Fin n), T.card < C.card → Good M T) → ¬ Good M C →
          ∃ f' M', Balanced f' M' ∧ ∀ T : Finset (Fin n), T.card ≤ C.card → Good M' T

theorem main : H1 → H2 → OMA.R_wp_1_factorization_conjecture_R2_H1_R1.H2 := by
  intro seed repair n odd hn G dec reg cut
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x,y,ne,na,f₀,M₀,h₀⟩ := seed n odd hn G reg cut
  let X := G.neighborFinset x
  let Y := G.neighborFinset y
  let Balanced := fun (f : Fin (2*n) → Fin (2*n) → Fin n) (M : Fin n → Finset (Fin (2*n))) =>
    (∀ a b, f a b = f b a) ∧
    (∀ a b c, a ≠ x → a ≠ y → b ≠ x → b ≠ y → c ≠ x → c ≠ y →
      G.Adj a b → G.Adj a c → f a b = f a c → b = c) ∧
    (∀ a b, a ≠ x → a ≠ y → b ≠ x → b ≠ y → G.Adj a b → a ∉ M (f a b)) ∧
    (∀ i, (M i).card = 2) ∧
    (∀ v, (univ.filter fun i => v ∈ M i).card =
      (if v ∈ X then 1 else 0) + (if v ∈ Y then 1 else 0))
  let Good := fun (M : Fin n → Finset (Fin (2*n))) (S : Finset (Fin n)) =>
    S.card ≤ (X ∩ S.biUnion M).card ∧ S.card ≤ (Y ∩ S.biUnion M).card
  have cx : X.card = n := (G.card_neighborFinset_eq_degree x).trans (reg x)
  have cy : Y.card = n := (G.card_neighborFinset_eq_degree y).trans (reg y)
  have start : Balanced f₀ M₀ := h₀
  have build (d : ℕ) (hd : 2 * d ≤ n) :
      ∃ f M, Balanced f M ∧ ∀ S : Finset (Fin n), S.card ≤ d → Good M S := by
    induction d with
    | zero =>
      refine ⟨f₀,M₀,start,?_⟩
      intro S hs
      unfold Good
      constructor <;> omega
    | succ d ih =>
      obtain ⟨f,M,bal,prev⟩ := ih (by omega)
      by_cases works : ∀ S : Finset (Fin n), S.card ≤ d+1 → Good M S
      · exact ⟨f,M,bal,works⟩
      push Not at works
      obtain ⟨C,hC,bad⟩ := works
      have eq : C.card = d+1 := by
        have h : ¬ C.card ≤ d := fun hc => bad (prev C hc)
        omega
      have far : 1 < (Y \ X).card ∨ 1 < (X \ Y).card := by
        by_contra! near
        apply bad
        obtain ⟨_,_,_,two,cap⟩ := bal
        exact ⟨nearly_equal M X Y two cap near.1 C,
          nearly_equal M Y X two (fun v => (cap v).trans (add_comm _ _)) near.2 C⟩
      obtain ⟨f',M',bal',ok⟩ := repair n odd hn G reg cut x y ne na far f M bal C
        (by omega) (fun T ht => prev T (by omega)) bad
      exact ⟨f',M',bal',fun T ht => ok T (by omega)⟩
  obtain ⟨f,M,⟨sym,proper,miss,two,cap⟩,good⟩ := build (n/2) (by omega)
  obtain ⟨g,inj,pick⟩ := half_hall M X Y cy two cap (fun S hs => good S (by omega))
  obtain ⟨img,h,ih,hy,hm⟩ := other_star M X Y cx two cap g inj pick
  exact paint_stars G x y ne na M f sym proper miss g h inj ih img hy
    (fun i => (mem_inter.mp (pick i)).2) hm

end OMA.R_wp_1_factorization_conjecture_R2_H1_R1_H2_R2
