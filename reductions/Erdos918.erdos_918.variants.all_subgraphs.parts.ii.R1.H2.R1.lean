import OMAReductions.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1
import Mathlib

/-!
Credit: @Falcury. Two routes to the eventual-disagreement array.

The first route works outright given a family of earlier-neighbor sets
which can hit every countable list of cofinal sets simultaneously, arbitrarily
late. On bounded prefixes assume that finite deletions in each row make
the family point-finite. Orient deleted incidences down and all others up.
This is inspired by the color stabilization argument in A. Rinot's
exposition of Shelah's construction (https://blog.assafrinot.com/?p=1738).
We do not assume that such a family exists in ZFC.

When no such family exists, the remaining task concerns a finite counting
test. A vertex with budget b offers b slots. Every finite family of edges
must have at least its cardinality in endpoint slots. The test only counts
slots, with no agreement condition between different finite tests. Allow
a preliminary countable partition and test only edges inside its cells.
H1 asks for the Hall and coloring argument that makes this criterion work.
H2 asks for a failure of compactness for this finite test in the remaining
case. The hypotheses do not presume square, diamond or cardinal arithmetic.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4437932473f5f04a53213bb5c0d51b567dde292/proofs/Erdos1067.erdos_1067.variants.infinite_edge_connectivity.lean#L590-L698 (via LTS Wiki)


namespace ThomassenOrientColor

open SimpleGraph Set Relation

variable {V : Type*}

/-- A countable set can be indexed injectively by natural numbers. -/
theorem countable_codes {S : Set V} (hS : S.Countable) : ∃ f : V → ℕ, InjOn f S := by
  classical
  have : Countable S := hS.to_subtype
  obtain ⟨f,hf⟩ := Countable.exists_injective_nat S
  refine ⟨fun v => if h : v ∈ S then f ⟨v,h⟩ else 0, ?_⟩
  intro x hx y hy he
  simp only [dif_pos hx, dif_pos hy] at he
  exact congrArg Subtype.val (hf he)

private lemma q44 (o : V → V → Prop)
    (hOut : ∀ v, {w | o v w}.Finite) (v : V) : {w | ReflTransGen o v w}.Countable := by
  let step (S : Set V) := S ∪ ⋃ x ∈ S, {y | o x y}
  let s : ℕ → Set V := Nat.rec {v} (fun _ S => step S)
  have hC (n : ℕ) : (s n).Countable := by
    induction n with
    | zero => exact countable_singleton v
    | succ n ih => exact ih.union (ih.biUnion fun x _ => (hOut x).countable)
  refine (countable_iUnion hC).mono ?_
  intro w hw
  induction hw with
  | refl => exact mem_iUnion.mpr ⟨0,rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨n,hn⟩ := mem_iUnion.mp ih
    exact mem_iUnion.mpr ⟨n + 1,Or.inr (mem_iUnion₂.mpr ⟨b,hn,hbc⟩)⟩

private lemma q25 {G : SimpleGraph V} {A : Type*}
    [LinearOrder A] [WellFoundedLT A] (tag : V → A) (hinj : Function.Injective tag)
    (hFinite : ∀ v, {w | G.Adj v w ∧ tag w < tag v}.Finite) :
    Nonempty (G.Coloring ℕ) := by
  let before (w v : V) := tag w < tag v
  have hW : WellFounded before := InvImage.wf tag wellFounded_lt
  have existsColor (v : V) (recColor : ∀ w, before w v → ℕ) :
      ∃ c, ∀ w (h : before w v), G.Adj v w → recColor w h ≠ c := by
    let neighbors : Set V := {w | G.Adj v w ∧ before w v}
    have : Finite neighbors := (hFinite v).to_subtype
    let f (w : neighbors) := recColor w.val w.property.2
    obtain ⟨c,hc⟩ := (finite_range f).exists_notMem
    exact ⟨c,fun w h ha he => hc ⟨⟨w,ha,h⟩,he⟩⟩
  let chooseColor (v : V) (recColor : ∀ w, before w v → ℕ) :=
    Classical.choose (existsColor v recColor)
  let color : V → ℕ := hW.fix chooseColor
  have good {v w : V} (h : before w v) (ha : G.Adj v w) : color w ≠ color v := by
    have he : color v = chooseColor v (fun x _ => color x) := hW.fix_eq chooseColor v
    rw [he]
    exact Classical.choose_spec (existsColor v (fun x _ => color x)) w h ha
  refine ⟨Coloring.mk color ?_⟩
  intro v w ha
  rcases lt_or_gt_of_ne (fun h => ha.ne (hinj h)) with h | h
  · exact good h ha.symm
  · exact (good h ha).symm

private lemma q59 [LinearOrder V] [WellFoundedLT V] (G : SimpleGraph V)
    (o : V → V → Prop) (hDir : ∀ ⦃x y⦄, G.Adj x y → o x y ∨ o y x)
    (hOut : ∀ v, {w | o v w}.Finite) : Nonempty (G.Coloring ℕ) := by
  classical
  let pred (v : V) : Set V := {w | ReflTransGen o w v}
  have hPred (v : V) : (pred v).Nonempty := ⟨v,ReflTransGen.refl⟩
  let owner (v : V) := wellFounded_lt.min (pred v) (hPred v)
  have hOwn (v : V) : ReflTransGen o (owner v) v := wellFounded_lt.min_mem (pred v) (hPred v)
  have hMin {u v : V} (h : ReflTransGen o u v) : owner v ≤ u :=
    le_of_not_gt (wellFounded_lt.not_lt_min (pred v) (x := u) h)
  have hDirOwner {v w : V} (h : o v w) : owner w ≤ owner v := hMin ((hOwn v).tail h)
  let fiber (u : V) : Set V := {v | owner v = u}
  have hFiber (u : V) : (fiber u).Countable := by
    apply (q44 o hOut u).mono
    intro v hv
    exact hv ▸ hOwn v
  have hCodes (u : V) : ∃ f : V → ℕ, InjOn f (fiber u) := countable_codes (hFiber u)
  choose codeFor hCodeFor using hCodes
  let code (v : V) := codeFor (owner v) v
  have hCode {v w : V} (h : owner v = owner w) (hc : code v = code w) : v = w :=
    hCodeFor (owner w) h rfl (by simpa only [code,h] using hc)
  let tag (v : V) : V ×ₗ ℕ := toLex (owner v,code v)
  have hInj : Function.Injective tag := by
    intro v w h
    have he : (owner v,code v) = (owner w,code w) := congrArg ofLex h
    exact hCode (congrArg Prod.fst he) (congrArg Prod.snd he)
  apply q25 tag hInj
  intro v
  have hEarly : {w | owner w = owner v ∧ code w < code v}.Finite := by
    apply (finite_Iio (code v)).of_injOn (f := code)
    · intro w hw
      exact hw.2
    · intro x hx y hy he
      exact hCode (hx.1.trans hy.1.symm) he
  apply ((hOut v).union hEarly).subset
  intro w hw
  rcases hDir hw.1 with ho | ho
  · exact Or.inl ho
  · obtain ⟨hle,hc⟩ := Prod.Lex.toLex_lt_toLex'.mp hw.2
    have he := hle.antisymm (hDirOwner ho)
    exact Or.inr ⟨he,hc he⟩

/-- A graph with a finite-outdegree orientation has a countable proper vertex coloring. -/
theorem countable_coloring (G : SimpleGraph V) (o : V → V → Prop)
    (hDir : ∀ ⦃x y⦄, G.Adj x y → o x y ∨ o y x)
    (hOut : ∀ v, {w | o v w}.Finite) : Nonempty (G.Coloring ℕ) := by
  obtain ⟨ord,hWell⟩ := exists_wellFoundedLT V
  exact @q59 V ord hWell G o hDir hOut

end ThomassenOrientColor

open Cardinal
open scoped Ordinal Classical
namespace OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1_H2_R1

/-- Finite endpoint budgets suffice for a countable coloring. -/
def H1 : Prop :=
  ∀ (V : Type) [DecidableEq V] (R : V → V → Prop), (∀ x y, R x y → x ≠ y) →
    ∀ w : V → ℕ,
    (∀ s : Finset {e : V × V // R e.1 e.2}, s.card ≤
      (s.biUnion fun e ↦
        ({e.val.1} ×ˢ Finset.range (w e.val.1)) ∪
        ({e.val.2} ×ˢ Finset.range (w e.val.2))).card) →
    ∃ c : V → ℕ, ∀ x y, R x y → c x ≠ c y

/-- Compactness failure for finite allocations, needed only in the
absence of a locally trimmable simultaneous guessing family. -/
def H2 : Prop :=
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  (¬ ∃ A : I → Set I, (∀ x y, y ∈ A x → y < x) ∧
    (∀ X : ℕ → Set I, (∀ n, IsCofinal (X n)) → ∀ b : I, ∃ x, b ≤ x ∧
      ∀ n, ∃ y ∈ A x, y ∈ X n) ∧
    (∀ i : I, ∃ D : I → Set I, (∀ x, (D x).Finite) ∧
      ∀ y, {x | x ≤ i ∧ y ∈ A x ∧ y ∉ D x}.Finite)) →
  ∃ R : I → I → Prop, (∀ x y, R x y → y < x) ∧
    (∀ i : I, ∃ d w : I → ℕ,
      ∀ s : Finset {e : I × I // R e.1 e.2 ∧ e.1 ≤ i ∧ d e.1 = d e.2}, s.card ≤
        (s.biUnion fun e ↦
          ({e.val.1} ×ˢ Finset.range (w e.val.1)) ∪
          ({e.val.2} ×ˢ Finset.range (w e.val.2))).card) ∧
    (∀ d w : I → ℕ,
      ∃ s : Finset {e : I × I // R e.1 e.2 ∧ d e.1 = d e.2},
        (s.biUnion fun e ↦
          ({e.val.1} ×ˢ Finset.range (w e.val.1)) ∪
          ({e.val.2} ×ˢ Finset.range (w e.val.2))).card < s.card)

lemma hit_same_label
    (A : (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType → Set (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType)
    (hit : ∀ X : ℕ → Set (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType,
      (∀ n, IsCofinal (X n)) → ∀ b, ∃ x, b ≤ x ∧ ∀ n, ∃ y ∈ A x, y ∈ X n)
    (c : (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType → ℕ) :
    ∃ x y, c x = c y ∧ y ∈ A x := by
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  let S : ℕ → Set I := fun n ↦ {x | c x = n}
  obtain ⟨z⟩ : Nonempty I := Cardinal.nonempty_ord_toType (Cardinal.aleph_pos _).ne'
  have bound (n : ℕ) : ∃ t : I, ∀ y ∈ S n, ¬ IsCofinal (S n) → y < t := by
    by_cases h : IsCofinal (S n)
    · exact ⟨z,fun _ _ hn ↦ (hn h).elim⟩
    obtain ⟨t,ht⟩ := not_isCofinal_iff.mp h
    exact ⟨t,fun y hy _ ↦ ht y hy⟩
  choose t ht using bound
  obtain ⟨b,hb⟩ := OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1.column_bound
    (W := ℕ) (by rw [Cardinal.mk_nat]; exact Cardinal.aleph0_le_aleph _) t
  let X : ℕ → Set I := fun n ↦ if IsCofinal (S n) then S n else Set.univ
  have hc (n : ℕ) : IsCofinal (X n) := by
    unfold X
    split
    · assumption
    · exact fun a ↦ ⟨a,Set.mem_univ _,le_rfl⟩
  obtain ⟨x,hx,h⟩ := hit X hc b
  have hu : IsCofinal (S (c x)) := by
    by_contra hn
    exact (ht (c x) x rfl hn).not_ge ((hb (c x)).le.trans hx)
  obtain ⟨y,hy,hy'⟩ := h (c x)
  rw [show X (c x) = S (c x) from if_pos hu] at hy'
  exact ⟨x,y,Eq.symm hy',hy⟩

lemma trim_color {V : Type} [LinearOrder V] (A D : V → Set V) (i : V)
    (down : ∀ x y, y ∈ A x → y < x) (hD : ∀ x, (D x).Finite)
    (hT : ∀ y, {x | x ≤ i ∧ y ∈ A x ∧ y ∉ D x}.Finite) :
    ∃ c : V → ℕ, ∀ x y, x ≤ i → y ∈ A x → c x ≠ c y := by
  let o : V → V → Prop := fun x y ↦
    (x ≤ i ∧ y ∈ A x ∧ y ∈ D x) ∨ (y ≤ i ∧ x ∈ A y ∧ x ∉ D y)
  let G : SimpleGraph V := {
    Adj := fun x y ↦ (x ≤ i ∧ y ∈ A x) ∨ (y ≤ i ∧ x ∈ A y)
    symm := ⟨fun _ _ h ↦ h.symm⟩
    loopless := ⟨fun x h ↦ (lt_irrefl x) (down x x (h.elim And.right And.right))⟩ }
  have dir : ∀ ⦃x y⦄, G.Adj x y → o x y ∨ o y x := by
    intro x y h
    rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
    · by_cases he : y ∈ D x
      · exact .inl (.inl ⟨h1,h2,he⟩)
      · exact .inr (.inr ⟨h1,h2,he⟩)
    · by_cases he : x ∈ D y
      · exact .inr (.inl ⟨h1,h2,he⟩)
      · exact .inl (.inr ⟨h1,h2,he⟩)
  have out (x : V) : {y | o x y}.Finite := by
    apply ((hD x).union (hT x)).subset
    exact fun _ h ↦ Or.imp (fun e ↦ e.2.2) id h
  obtain ⟨c⟩ := ThomassenOrientColor.countable_coloring G o dir out
  exact ⟨c,fun x y hx hy ↦ c.valid (show G.Adj x y from Or.inl ⟨hx,hy⟩)⟩

theorem main : H1 → H2 → OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1.H2 := by
  intro hall fallback
  let I := (ℵ_ (ω + 1) : Cardinal.{0}).ord.ToType
  by_cases guess : ∃ A : I → Set I, (∀ x y, y ∈ A x → y < x) ∧
    (∀ X : ℕ → Set I, (∀ n, IsCofinal (X n)) → ∀ b : I, ∃ x, b ≤ x ∧
      ∀ n, ∃ y ∈ A x, y ∈ X n) ∧
    (∀ i : I, ∃ D : I → Set I, (∀ x, (D x).Finite) ∧
      ∀ y, {x | x ≤ i ∧ y ∈ A x ∧ y ∉ D x}.Finite)
  · obtain ⟨A,down,hit,trim⟩ := guess
    have localColor (i : I) : ∃ c : I → ℕ, ∀ x y, x ≤ i → y ∈ A x → c x ≠ c y := by
      obtain ⟨D,hD,hT⟩ := trim i
      exact trim_color A D i down hD hT
    choose g hg using localColor
    refine ⟨fun x k ↦ g k x,fun c ↦ ?_⟩
    obtain ⟨x,y,he,ha⟩ := hit_same_label A hit c
    exact ⟨x,y,he,x,fun k hk ↦ hg k x y hk ha⟩
  obtain ⟨R,down,loc,bad⟩ := fallback guess
  have localColor (i : I) : ∃ c : I → ℕ, ∀ x y, x ≤ i → R x y → c x ≠ c y := by
    obtain ⟨d,w,hs⟩ := loc i
    obtain ⟨g,hg⟩ := hall I (fun x y ↦ R x y ∧ x ≤ i ∧ d x = d y)
      (fun x y h ↦ (down x y h.1).ne') w hs
    obtain ⟨f,hf⟩ := Countable.exists_injective_nat (ℕ × ℕ)
    refine ⟨fun x ↦ f (d x,g x),fun x y hx hr he ↦ ?_⟩
    have h := hf he
    exact hg x y ⟨hr,hx,congrArg Prod.fst h⟩ (congrArg Prod.snd h)
  choose g hg using localColor
  refine ⟨fun x k ↦ g k x,fun c ↦ ?_⟩
  obtain ⟨s,hs⟩ := bad c (fun _ ↦ 0)
  obtain ⟨e,_⟩ := Finset.card_pos.mp (Nat.zero_le _ |>.trans_lt hs)
  exact ⟨e.val.1,e.val.2,e.property.2,e.val.1,fun k hk ↦ hg k _ _ hk e.property.1⟩

end OMA.R_Erdos918_erdos_918_variants_all_subgraphs_parts_ii_R1_H2_R1

