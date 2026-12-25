import OMAReductions.R_arxiv_2001_06995_R1_H2_R1
import Mathlib

-- Credit: @Falcury
/-!
# A half-size symmetric transversal by one-for-two exchanges

Represent each pair of opposite nonzero points by a label. A color is
a translation orbit. A placement is a triple avoiding 0 and opposites.
For a largest partial transversal R write W for the missing colors and
Z for the occupied labels. Every placement of a missing color meets Z.
Count placements meeting Z just once, grouped by the block of R hit.

If one label of a block has more than 18 such placements, its other
labels have none. Indeed a placement at a second label excludes at most
6 of the first by color and 3·4 by intersection. Otherwise that block
can be replaced with two. This bounds the number of single hits at a
block by 6|W| when |W| ≥ 9. Counting all incidences then gives 2|R| ≥ m
for m colors, even without the fractional matching theorem.

The residual problems ask for augmentation for the middle range and
the last few colors. The argument for the lower bound is independent
of whether the order is prime.
-/
namespace OMA.R_arxiv_2001_06995_R1_H2_R1_H2_R1

open Finset
open scoped Classical

section

variable {X Y A : Type} [DecidableEq X] [DecidableEq Y]

lemma fiber_bound (F : Finset A) (V : Finset Y) (K : A → Y) (n : ℕ)
    (hk : ∀ e ∈ F, K e ∈ V)
    (hc : ∀ c ∈ V, (F.filter fun e => K e = c).card ≤ n) :
    F.card ≤ V.card * n := by
  have h := Finset.sum_fiberwise_of_maps_to hk (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact (Finset.sum_le_sum hc).trans_eq (by simp)

lemma count_hits (F : Finset A) (Z : Finset X) (P : A → Finset X) :
    (∑ e ∈ F, (P e ∩ Z).card) = ∑ i ∈ Z, (F.filter fun e => i ∈ P e).card := by
  have eq (e : A) : P e ∩ Z = Z.filter fun i => i ∈ P e := by
    ext x; simp [and_comm]
  simp only [eq, Finset.card_filter]
  rw [sum_comm]

lemma singles (F : Finset A) (Z : Finset X) (P : A → Finset X)
    (touch : ∀ e ∈ F, (P e ∩ Z).Nonempty) :
    2 * F.card ≤ (∑ i ∈ Z, (F.filter fun e => i ∈ P e).card) +
      ∑ i ∈ Z, (F.filter fun e => P e ∩ Z = {i}).card := by
  rw [← count_hits]
  have h : (∑ i ∈ Z, (F.filter fun e => P e ∩ Z = {i}).card) =
      ∑ e ∈ F, (Z.filter fun i => P e ∩ Z = {i}).card := by
    simp only [Finset.card_filter]
    rw [sum_comm]
  rw [h, ← sum_add_distrib, mul_comm, ← Nat.nsmul_eq_mul, ← Finset.sum_const]
  apply Finset.sum_le_sum
  intro e he
  have hh := Finset.card_pos.mpr (touch e he)
  by_cases small : (P e ∩ Z).card = 1
  · obtain ⟨i,hi⟩ := Finset.card_eq_one.mp small
    have mem : i ∈ P e ∩ Z := by rw [hi]; simp
    have : 0 < (Z.filter fun j => P e ∩ Z = {j}).card :=
      Finset.card_pos.mpr ⟨i,mem_filter.mpr ⟨(mem_inter.mp mem).2,hi⟩⟩
    omega
  omega

end

section
variable {X Y A : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {E : Finset A} {U : Finset X} {V : Finset Y} {P : A → Finset X} {K : A → Y}

omit [DecidableEq X] in
lemma add_one {R : Finset A} {e : A}
    (hr : R ⊆ E ∧ Set.InjOn K R ∧ (∀ b ∈ R, ∀ c ∈ R, b ≠ c → Disjoint (P b) (P c)))
    (he : e ∈ E) (hk : K e ∉ R.image K)
    (hp : ∀ b ∈ R, Disjoint (P e) (P b)) :
    insert e R ⊆ E ∧ Set.InjOn K (insert e R : Finset A) ∧
      (∀ b ∈ insert e R, ∀ c ∈ insert e R, b ≠ c → Disjoint (P b) (P c)) := by
  refine ⟨insert_subset he hr.1,?_,?_⟩
  · intro b hb c hc eq
    rcases mem_insert.mp hb with rfl|hb' <;> rcases mem_insert.mp hc with rfl|hc'
    · rfl
    · exact (hk (mem_image.mpr ⟨_,hc',eq.symm⟩)).elim
    · exact (hk (mem_image.mpr ⟨_,hb',eq⟩)).elim
    exact hr.2.1 hb' hc' eq
  intro b hb c hc ne
  rcases mem_insert.mp hb with rfl|hb' <;> rcases mem_insert.mp hc with rfl|hc'
  · exact (ne rfl).elim
  · exact hp _ hc'
  · exact (hp _ hb').symm
  exact hr.2.2 _ hb' _ hc' ne

lemma no_exchange (R : Finset A)
    (hr : R ⊆ E ∧ Set.InjOn K R ∧ (∀ b ∈ R, ∀ c ∈ R, b ≠ c → Disjoint (P b) (P c)))
    (best : ∀ S : Finset A, S ⊆ E ∧ Set.InjOn K S ∧
      (∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (P b) (P c)) → S.card ≤ R.card)
    {b : A} (hb : b ∈ R) {e f : A} (he : e ∈ E) (hf : f ∈ E)
    (ke : K e ∉ R.image K) (kf : K f ∉ R.image K)
    (pe : P e ∩ R.biUnion P ⊆ P b) (pf : P f ∩ R.biUnion P ⊆ P b) :
    K e = K f ∨ ¬ Disjoint (P e) (P f) := by
  by_contra! h
  have rest : R.erase b ⊆ R := erase_subset _ _
  have small : R.erase b ⊆ E ∧ Set.InjOn K (R.erase b : Finset A) ∧
      (∀ u ∈ R.erase b, ∀ w ∈ R.erase b, u ≠ w → Disjoint (P u) (P w)) :=
    ⟨rest.trans hr.1,fun _ hu _ hw => hr.2.1 (rest hu) (rest hw),
      fun u hu w hw => hr.2.2 _ (rest hu) _ (rest hw)⟩
  have free (g : A) (pg : P g ∩ R.biUnion P ⊆ P b) (u : A) (hu : u ∈ R.erase b) :
      Disjoint (P g) (P u) := by
    refine Finset.disjoint_left.mpr fun i hi iu => ?_
    have ib := pg (mem_inter.mpr ⟨hi,mem_biUnion.mpr ⟨u,rest hu,iu⟩⟩)
    exact Finset.disjoint_left.mp (hr.2.2 u (rest hu) b hb (mem_erase.mp hu).1) iu ib
  have kf' : K f ∉ (R.erase b).image K := fun h => kf (image_subset_image rest h)
  have ke' : K e ∉ (insert f (R.erase b)).image K := by
    rw [image_insert,mem_insert]
    exact not_or.mpr ⟨h.1,fun h => ke (image_subset_image rest h)⟩
  have d : ∀ u ∈ insert f (R.erase b), Disjoint (P e) (P u) := by
    intro u hu
    rcases mem_insert.mp hu with rfl|hu
    · exact h.2
    exact free _ pe _ hu
  have le := best _ (add_one (add_one small hf kf' (free _ pf)) he ke' d)
  rw [card_insert_of_notMem (fun he => ke' (mem_image_of_mem _ he)),
    card_insert_of_notMem (fun hf => kf' (mem_image_of_mem _ hf)),card_erase_of_mem hb] at le
  omega

end

section
variable {X Y A : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    {E : Finset A} {U : Finset X} {V : Finset Y} {P : A → Finset X} {K : A → Y}

omit [DecidableEq A] in
lemma restricted_bound {F : Finset A} (sub : F ⊆ E) (i : X) (c : Y)
    (d : ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6) :
    ((F.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6 :=
  (card_le_card (filter_subset_filter _ (filter_subset_filter _ sub))).trans d

lemma single_block (F : Finset A) (Z : Finset X) (W : Finset Y)
    (sub : F ⊆ E) (many : 9 ≤ W.card)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (hu : ∀ e ∈ E, P e ⊆ U)
    (hk : ∀ e ∈ F, K e ∈ W)
    (hd : ∀ i ∈ U, ∀ c ∈ W,
      ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card ≤ 4)
    (b : A) (hb : b ∈ E)
    (stop : ∀ e ∈ F, ∀ f ∈ F, P e ∩ Z ⊆ P b → P f ∩ Z ⊆ P b →
      K e = K f ∨ ¬ Disjoint (P e) (P f)) :
    (∑ i ∈ P b, (F.filter fun e => P e ∩ Z = {i}).card) ≤ 6 * W.card := by
  let S := fun i : X => F.filter fun e => P e ∩ Z = {i}
  have inside (i : X) {e : A} (he : e ∈ S i) : i ∈ P e := by
    have mem : i ∈ P e ∩ Z := by rw [(mem_filter.mp he).2]; simp
    exact (mem_inter.mp mem).1
  have bound (i : X) (hi : i ∈ P b) :
      (F.filter fun e => i ∈ P e).card ≤ 6 * W.card := by
    rw [mul_comm]
    exact fiber_bound _ _ K _ (fun e he => hk e (mem_filter.mp he).1)
      (fun c hcw => restricted_bound sub _ _ (hd i (hu b hb hi) c hcw))
  change (∑ i ∈ P b, (S i).card) ≤ _
  by_cases small : ∀ i ∈ P b, (S i).card ≤ 18
  · have h := Finset.sum_le_sum small
    rw [sum_const, hp b hb, smul_eq_mul] at h
    omega
  push Not at small
  obtain ⟨i,hi,big⟩ := small
  have iu := hu b hb hi
  rw [Finset.sum_eq_single_of_mem i hi]
  · exact (card_le_card (show S i ⊆ F.filter fun e => i ∈ P e from
      fun _ he => mem_filter.mpr ⟨(mem_filter.mp he).1,inside i he⟩)).trans (bound i hi)
  intro j hj ne
  apply Finset.card_eq_zero.mpr
  by_contra hn
  obtain ⟨f,hf⟩ := Finset.nonempty_iff_ne_empty.mpr hn
  obtain ⟨ff,jf⟩ := mem_filter.mp hf
  have fe := sub ff
  have ni : i ∉ P f := by
    intro fi
    have iz : i ∈ Z := by
      obtain ⟨e,he⟩ := card_pos.mp (show 0 < (S i).card by omega)
      have : i ∈ P e ∩ Z := by rw [(mem_filter.mp he).2]; simp
      exact (mem_inter.mp this).2
    exact ne (mem_singleton.mp (jf ▸ (show i ∈ P f ∩ Z from mem_inter.mpr ⟨fi,iz⟩))).symm
  let G := E.filter fun e => i ∈ P e
  let T := fun x => G.filter fun e => x ∈ P e
  have incl : S i ⊆ (G.filter fun e => K e = K f) ∪ (P f).biUnion T := by
    intro e he
    obtain ⟨ef,ie⟩ := mem_filter.mp he
    have eg : e ∈ G := mem_filter.mpr ⟨sub ef,inside i he⟩
    rcases stop e ef f ff (by rw [ie]; exact singleton_subset_iff.mpr hi)
        (by rw [jf]; exact singleton_subset_iff.mpr hj) with eq|hit
    · exact mem_union_left _ (mem_filter.mpr ⟨eg,eq⟩)
    obtain ⟨x,xe,xf⟩ := Finset.not_disjoint_iff.mp hit
    exact mem_union_right _ (mem_biUnion.mpr ⟨x,xf,mem_filter.mpr ⟨eg,xe⟩⟩)
  have bd : ((P f).biUnion T).card ≤ 3 * 4 := by
    apply card_biUnion_le.trans
    have h : ∀ x ∈ P f, (T x).card ≤ 4 :=
      fun x hx => hc i iu x (hu f fe hx) (fun eq => ni (eq.symm ▸ hx))
    exact (Finset.sum_le_sum h).trans_eq (by rw [sum_const,hp f fe,smul_eq_mul])
  have le := (card_le_card incl).trans (card_union_le _ _)
  have col : (G.filter fun e => K e = K f).card ≤ 6 := hd i iu _ (hk f ff)
  omega

end

/-- A largest rainbow matching in this incidence range covers at least
half the colors. The proof only needs single insertions and one-for-two
exchanges to be blocked. -/
theorem half_bound {X Y A : Type} [DecidableEq X] [DecidableEq Y] [DecidableEq A]
    (E : Finset A) (U : Finset X) (V : Finset Y) (P : A → Finset X) (K : A → Y)
    (m : 18 ≤ V.card)
    (hv : ∀ e ∈ E, K e ∈ V)
    (hu : ∀ e ∈ E, P e ⊆ U)
    (hp : ∀ e ∈ E, (P e).card = 3)
    (hq : ∀ c ∈ V, 6 * V.card ≤ (E.filter fun e => K e = c).card + 5)
    (hd : ∀ i ∈ U, ∀ c ∈ V, ((E.filter fun e => i ∈ P e).filter fun e => K e = c).card ≤ 6)
    (hc : ∀ i ∈ U, ∀ j ∈ U, i ≠ j →
      ((E.filter fun e => i ∈ P e).filter fun e => j ∈ P e).card ≤ 4)
    (R : Finset A)
    (hr : R ⊆ E ∧ Set.InjOn K R ∧ (∀ b ∈ R, ∀ c ∈ R, b ≠ c → Disjoint (P b) (P c)))
    (best : ∀ S : Finset A, S ⊆ E ∧ Set.InjOn K S ∧
      (∀ b ∈ S, ∀ c ∈ S, b ≠ c → Disjoint (P b) (P c)) → S.card ≤ R.card) :
    V.card ≤ 2 * R.card := by
  by_contra! less
  let W := V \ R.image K
  let Z := R.biUnion P
  let F := E.filter fun e => K e ∈ W
  have sub : F ⊆ E := filter_subset _ _
  have wv : W ⊆ V := sdiff_subset
  have many : 9 ≤ W.card := by
    have le : R.image K ⊆ V := by
      intro c h
      obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact hv e (hr.1 he)
    unfold W
    rw [card_sdiff_of_subset le,card_image_iff.mpr hr.2.1]
    omega
  have hk (e) (he : e ∈ F) : K e ∈ W := (mem_filter.mp he).2
  have fresh (e) (he : e ∈ F) : K e ∉ R.image K := (mem_sdiff.mp (hk e he)).2
  have touch (e) (he : e ∈ F) : (P e ∩ Z).Nonempty := by
    by_contra hn
    have d : ∀ b ∈ R, Disjoint (P e) (P b) := by
      intro b hb
      exact disjoint_left.mpr fun x hx xb =>
        hn ⟨x,mem_inter.mpr ⟨hx,mem_biUnion.mpr ⟨b,hb,xb⟩⟩⟩
    have le := best _ (add_one hr (sub he) (fresh e he) d)
    rw [card_insert_of_notMem (fun eh => fresh e he (mem_image_of_mem _ eh))] at le
    omega
  have pair : (R : Set A).PairwiseDisjoint P := fun b hb c hc => hr.2.2 b hb c hc
  have size : Z.card = R.card * 3 := by
    rw [show Z = R.biUnion P by rfl,card_biUnion pair]
    exact (sum_congr rfl fun e he => hp e (hr.1 he)).trans (by simp)
  have hits (i) (hi : i ∈ Z) : (F.filter fun e => i ∈ P e).card ≤ W.card * 6 := by
    obtain ⟨b,hb,ib⟩ := mem_biUnion.mp hi
    exact fiber_bound _ _ K _ (fun e he => hk e (mem_filter.mp he).1)
      (fun c hcw => restricted_bound sub _ _ (hd i (hu b (hr.1 hb) ib) c (wv hcw)))
  have total : (∑ i ∈ Z, (F.filter fun e => i ∈ P e).card) ≤ R.card * 3 * (W.card * 6) :=
    (sum_le_sum hits).trans_eq (by rw [sum_const,size,smul_eq_mul])
  have single : (∑ i ∈ Z, (F.filter fun e => P e ∩ Z = {i}).card) ≤ R.card * (6 * W.card) := by
    unfold Z
    rw [sum_biUnion pair]
    have lim (b) (hb : b ∈ R) := single_block F Z W sub many hp hu hk
      (fun i hi c hcw => hd i hi c (wv hcw)) hc b (hr.1 hb)
      (fun e he f hf => no_exchange R hr best hb (sub he) (sub hf) (fresh e he) (fresh f hf))
    exact (sum_le_sum lim).trans_eq (by rw [sum_const,smul_eq_mul])
  have lower : W.card * (6 * V.card - 5) ≤ F.card := by
    have bound (c) (hw : c ∈ W) : 6 * V.card - 5 ≤ (F.filter fun e => K e = c).card := by
      have inc : E.filter (fun e => K e = c) ⊆ F.filter (fun e => K e = c) := by
        intro e he
        obtain ⟨he,eq⟩ := mem_filter.mp he
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨he,eq.symm ▸ hw⟩,eq⟩
      exact (Nat.sub_le_iff_le_add.mpr (hq c (wv hw))).trans (card_le_card inc)
    have h := Finset.sum_fiberwise_of_maps_to hk (fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
    rw [← h]
    exact (show W.card * (6 * V.card - 5) = ∑ _ ∈ W, (6 * V.card - 5) by simp).trans_le
      (sum_le_sum bound)
  have inequality : 2 * (6 * V.card - 5) * W.card ≤ 24 * R.card * W.card := by
    calc
      _ = 2 * (W.card * (6 * V.card - 5)) := by ring
      _ ≤ 2 * F.card := Nat.mul_le_mul_left _ lower
      _ ≤ _ := (singles F Z P touch).trans (Nat.add_le_add total single)
      _ = _ := by ring
  have := Nat.le_of_mul_le_mul_right inequality (by omega)
  omega

open OMA.S_arxiv_2001_06995

-- The orbit counts and signed incidence lemmas below are by @Cameron-Lyons.
-- Credit: @Cameron-Lyons
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a48c9e20c4f0790fa74ad0dd993801d5cb2d97c/reductions/arxiv-2001.06995.R3.lean#L475-L894 (via LTS Wiki)
section

variable {v : ℕ} {B C : Finset (ZMod v)}

theorem cancel_units (hv : v % 6 = 1) :
    (∀ x y : ZMod v, 2 * x = 2 * y → x = y) ∧
    (∀ x y : ZMod v, 3 * x = 3 * y → x = y) := by
  have h : 6 * ((v / 6 : ℕ) : ZMod v) + 1 = 0 := by
    have hv' : 6 * (v / 6) + 1 = v := by omega
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, ZMod.natCast_self]
      using congrArg (fun n : ℕ => (n : ZMod v)) hv'
  constructor
  · intro x y hxy
    have h' : (-3 * ((v / 6 : ℕ) : ZMod v)) * 2 = 1 := by linear_combination -h
    calc
      x = (-3 * ((v / 6 : ℕ) : ZMod v)) * (2 * x) := by rw [← mul_assoc, h', one_mul]
      _ = y := by rw [hxy, ← mul_assoc, h', one_mul]
  · intro x y hxy
    have h' : (-2 * ((v / 6 : ℕ) : ZMod v)) * 3 = 1 := by linear_combination -h
    calc
      x = (-2 * ((v / 6 : ℕ) : ZMod v)) * (3 * x) := by rw [← mul_assoc, h', one_mul]
      _ = y := by rw [hxy, ← mul_assoc, h', one_mul]

theorem sign_ne (hv : v % 6 = 1) {x : ZMod v} (hx : x ≠ 0) : -x ≠ x := by
  intro h
  exact hx ((cancel_units hv).1 x 0 (by linear_combination -h))

theorem mem_shift {t x : ZMod v} : x ∈ S_arxiv_2001_06995.translate t B ↔ ∃ y ∈ B, y + t = x := by
  exact Finset.mem_map

theorem mem_add_shift {x : ZMod v} (hx : x ∈ B) (t : ZMod v) : x + t ∈ S_arxiv_2001_06995.translate t B :=
  mem_shift.mpr ⟨x,hx,rfl⟩

theorem shift_eq (t : ZMod v) (x : ZMod v) : x ∈ S_arxiv_2001_06995.translate t B ↔ x - t ∈ B := by
  simp [mem_shift, ← eq_sub_iff_add_eq]

theorem shift_zero (B : Finset (ZMod v)) : S_arxiv_2001_06995.translate 0 B = B := by
  ext x
  rw [shift_eq, sub_zero]

theorem shift_add (s t : ZMod v) (B : Finset (ZMod v)) :
    S_arxiv_2001_06995.translate s (S_arxiv_2001_06995.translate t B) = S_arxiv_2001_06995.translate (t + s) B := by
  ext x
  rw [shift_eq, shift_eq, shift_eq, sub_sub, add_comm s]

theorem shift_sum (t : ZMod v) (hB : B.card = 3) :
    ∑ x ∈ S_arxiv_2001_06995.translate t B, x = (∑ x ∈ B, x) + 3 * t := by
  simp [S_arxiv_2001_06995.translate, Finset.sum_add_distrib, hB, nsmul_eq_mul]

theorem shift_injective (hv : v % 6 = 1) (hB : B.card = 3) :
    Function.Injective (fun t => S_arxiv_2001_06995.translate t B) := by
  intro s t h
  have hst := congrArg (fun T : Finset (ZMod v) => ∑ i ∈ T, i) h
  change (∑ i ∈ S_arxiv_2001_06995.translate s B, i) = ∑ i ∈ S_arxiv_2001_06995.translate t B, i at hst
  rw [shift_sum s hB, shift_sum t hB] at hst
  exact (cancel_units hv).2 _ _ (add_left_cancel hst)

variable [NeZero v]

theorem same_color :
    (univ.image fun t => S_arxiv_2001_06995.translate t B) = (univ.image fun t => S_arxiv_2001_06995.translate t C) ↔
      ∃ t, S_arxiv_2001_06995.translate t B = C := by
  constructor
  · intro h
    have hc : C ∈ univ.image (fun t => S_arxiv_2001_06995.translate t B) := h.symm ▸
      mem_image.mpr ⟨0,mem_univ _,shift_zero C⟩
    obtain ⟨t,_,ht⟩ := mem_image.mp hc
    exact ⟨t,ht⟩
  · rintro ⟨a,rfl⟩
    ext T
    simp only [mem_image, mem_univ, true_and, shift_add]
    constructor
    · rintro ⟨b,rfl⟩
      exact ⟨b - a,by rw [add_sub_cancel]⟩
    · rintro ⟨b,rfl⟩
      exact ⟨a + b,rfl⟩

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))} {B : Finset (ZMod v)}

/-- Each signed point lies on exactly three blocks per orbit. -/
theorem through_color (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) (x : ZMod v) :
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B).card = 3 := by
  intro K
  let F := fun y => S_arxiv_2001_06995.translate (x - y) B
  have hf : Function.Injective F := by
    intro y z hyz
    exact sub_right_injective (shift_injective hv (h.1 B hB) hyz)
  have he : ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B) = B.image F := by
    ext T
    constructor
    · intro ht
      obtain ⟨ht,hk⟩ := mem_filter.mp ht
      obtain ⟨t,rfl⟩ := same_color.mp hk.symm
      exact mem_image.mpr ⟨x - t,(shift_eq _ _).mp (mem_filter.mp ht).2,by
        unfold F
        rw [sub_sub_cancel]⟩
    · intro ht
      obtain ⟨y,hy,rfl⟩ := mem_image.mp ht
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨h.2.2 B hB (x - y),?_⟩,?_⟩
      · unfold F
        rwa [shift_eq, sub_sub_cancel]
      exact (same_color.mpr ⟨x - y,rfl⟩).symm
  rw [he, card_image_of_injective _ hf, h.1 B hB]

theorem fiber_count {A Y : Type} [DecidableEq Y] (F : Finset A) (V : Finset Y) (K : A → Y)
    (k : ℕ) (hk : ∀ e ∈ F, K e ∈ V)
    (hc : ∀ c ∈ V, (F.filter fun e => K e = c).card = k) :
    F.card = V.card * k := by
  have h := Finset.sum_fiberwise_of_maps_to hk (fun _ => (1 : ℕ))
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h]
  exact (Finset.sum_congr rfl hc).trans (by simp)

theorem through_all (h : IsCyclicSteinerTripleSystem 𝓑) (x : ZMod v) :
    2 * (𝓑.filter fun B => x ∈ B).card = v - 1 := by
  let F := 𝓑.filter fun B => x ∈ B
  let U := (univ : Finset (ZMod v)).erase x
  have hc (y : ZMod v) (hy : y ∈ U) :
      (F.filter fun T => y ∈ T).card = 1 := by
    obtain ⟨T,⟨ht,hx,hy'⟩,hu⟩ := h.2.1 x y (mem_erase.mp hy).1.symm
    apply Finset.card_eq_one.mpr
    refine ⟨T,?_⟩
    ext R
    rw [mem_singleton]
    constructor
    · intro hr
      obtain ⟨hr,hy''⟩ := mem_filter.mp hr
      exact hu R ⟨(mem_filter.mp hr).1,(mem_filter.mp hr).2,hy''⟩
    rintro rfl
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨ht,hx⟩,hy'⟩
  have hf (T : Finset (ZMod v)) (ht : T ∈ F) : (U.filter fun y => y ∈ T).card = 2 := by
    have h' : (U.filter fun y => y ∈ T) = T.erase x := by
      ext y
      simp [U]
    rw [h',card_erase_of_mem (mem_filter.mp ht).2,h.1 _ (mem_filter.mp ht).1]
  calc
    _ = ∑ _T ∈ F, (2 : ℕ) := by simp [F,mul_comm]
    _ = ∑ T ∈ F, ∑ y ∈ U, if y ∈ T then (1 : ℕ) else 0 := by
      refine Finset.sum_congr rfl fun T ht => ?_
      rw [← Finset.sum_filter]
      simpa using (hf T ht).symm
    _ = ∑ _y ∈ U, (1 : ℕ) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_filter]
      simpa using hc y hy
    _ = v - 1 := by simp [U, ZMod.card]

theorem colors_card (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑) :
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    6 * (𝓑.image K).card + 1 = v := by
  intro K
  have hc := fiber_count (𝓑.filter fun T => 0 ∈ T) (𝓑.image K) K 3
    (fun e he => mem_image_of_mem _ (mem_filter.mp he).1) (by
      intro c hc
      obtain ⟨B,hB,rfl⟩ := mem_image.mp hc
      exact through_color hv h hB 0)
  have ht := through_all h 0
  rw [hc] at ht
  omega

end

section

variable {v : ℕ} {B : Finset (ZMod v)} {x y : ZMod v}

theorem sign_class : ({x,-x} : Finset (ZMod v)) = {y,-y} ↔ x = y ∨ x = -y := by
  constructor
  · intro h
    have h' : x ∈ ({y,-y} : Finset (ZMod v)) := h ▸ mem_insert_self x _
    simpa using h'
  rintro (rfl|rfl)
  · rfl
  ext a
  simp [or_comm]

theorem sign_hit :
    ({x,-x} : Finset (ZMod v)) ∈ B.image (fun z => ({z,-z} : Finset (ZMod v))) ↔
      x ∈ B ∨ -x ∈ B := by
  simp only [mem_image, sign_class]
  constructor
  · rintro ⟨z,hz,rfl|rfl⟩
    · exact .inl hz
    exact .inr hz
  rintro (hx|hx)
  · exact ⟨x,hx,.inl rfl⟩
  exact ⟨-x,hx,.inr rfl⟩

theorem valid_card (hB : B.card = 3) (h : ∀ x ∈ B, -x ∉ B) :
    (B.image fun z => ({z,-z} : Finset (ZMod v))).card = 3 := by
  refine (card_image_iff.mpr ?_).trans hB
  intro x hx y hy he
  exact (sign_class.mp he).resolve_right fun h' => h y hy (h' ▸ hx)

end

section

variable {v : ℕ} {𝓑 : Finset (Finset (ZMod v))} {B C : Finset (ZMod v)} {x y : ZMod v}

theorem share_two (h : IsCyclicSteinerTripleSystem 𝓑) (hB : B ∈ 𝓑) (hC : C ∈ 𝓑)
    (hxy : x ≠ y) (h1 : x ∈ B) (h2 : y ∈ B) (h3 : x ∈ C) (h4 : y ∈ C) : B = C :=
  (h.2.1 x y hxy).unique ⟨hB,h1,h2⟩ ⟨hC,h3,h4⟩

theorem third_point (hB : B.card = 3) (hx : x ∈ B) (hy : y ∈ B) (hne : x ≠ y) :
    let z := (∑ i ∈ B, i) - x - y
    z ∈ B ∧ ∀ i ∈ B, i = x ∨ i = y ∨ i = z := by
  have hy' : y ∈ B.erase x := mem_erase.mpr ⟨hne.symm,hy⟩
  obtain ⟨z,hz⟩ := card_eq_one.mp (show ((B.erase x).erase y).card = 1 by
    rw [card_erase_of_mem hy',card_erase_of_mem hx,hB])
  have hsum : (∑ i ∈ B, i) = x + (y + z) := by
    rw [← add_sum_erase B _ hx, ← add_sum_erase _ _ hy', hz, sum_singleton]
  dsimp only
  rw [hsum, add_sub_cancel_left, add_sub_cancel_left]
  constructor
  · have hx' : z ∈ (B.erase x).erase y := by rw [hz]; simp
    exact mem_of_mem_erase (mem_of_mem_erase hx')
  intro i hi
  by_cases hix : i = x
  · exact .inl hix
  by_cases hiy : i = y
  · exact .inr (.inl hiy)
  have hi' : i ∈ (B.erase x).erase y := mem_erase.mpr ⟨hiy,mem_erase.mpr ⟨hix,hi⟩⟩
  rw [hz, mem_singleton] at hi'
  exact .inr (.inr hi')

theorem opposite_sum (hv : v % 6 = 1) (hB : B.card = 3) (h0 : (0 : ZMod v) ∉ B)
    (hb : ¬ ∀ y ∈ B, -y ∉ B) :
    (∑ z ∈ B, z) ∈ B ∧ ∀ i ∈ B, -i ∉ B → (∑ z ∈ B, z) = i := by
  push Not at hb
  obtain ⟨t,ht,ht'⟩ := hb
  have t0 : t ≠ 0 := fun h => h0 (h ▸ ht)
  obtain ⟨a,b⟩ := third_point hB ht ht' (sign_ne hv t0).symm
  simp only [sub_neg_eq_add,sub_add_cancel] at a b
  refine ⟨a,?_⟩
  intro i hi hn
  rcases b i hi with rfl | rfl | he
  · exact False.elim (hn ht')
  · exact False.elim (hn (by simpa using ht))
  exact he.symm

end

section

theorem union_bound {A : Type} {T : Finset A} (F G : Finset A)
    (h : ∀ e ∈ T, e ∈ F ∨ e ∈ G) :
    T.card ≤ F.card + G.card := by
  classical
  exact (card_le_card (show T ⊆ F ∪ G from fun e he => mem_union.mpr (h e he))).trans
    (card_union_le _ _)

variable {v : ℕ} {𝓑 : Finset (Finset (ZMod v))} {B : Finset (ZMod v)} {x y : ZMod v}

theorem pair_bound (h : IsCyclicSteinerTripleSystem 𝓑) (hxy : x ≠ y) :
    (𝓑.filter fun B => x ∈ B ∧ y ∈ B).card ≤ 1 := by
  refine card_le_one.mpr ?_
  intro B hb C hc
  obtain ⟨hb,hx,hy⟩ := mem_filter.mp hb
  obtain ⟨hc,hx',hy'⟩ := mem_filter.mp hc
  exact share_two h hb hc hxy hx hy hx' hy'

theorem signed_pair_bound (h : IsCyclicSteinerTripleSystem 𝓑) (hxy : x ≠ y) (hxy' : -x ≠ y) :
    (𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ y ∈ B).card ≤ 2 := by
  refine (union_bound (𝓑.filter fun B => x ∈ B ∧ y ∈ B)
    (𝓑.filter fun B => -x ∈ B ∧ y ∈ B) ?_).trans
      (Nat.add_le_add (pair_bound h hxy) (pair_bound h hxy'))
  intro B hb
  obtain ⟨hb,hx,hy⟩ := mem_filter.mp hb
  exact hx.imp (fun a => mem_filter.mpr ⟨hb,a,hy⟩) (fun a => mem_filter.mpr ⟨hb,a,hy⟩)

theorem sign_codegree (h : IsCyclicSteinerTripleSystem 𝓑)
    (hxy : ({x,-x} : Finset (ZMod v)) ≠ {y,-y})
    {E : Finset (Finset (ZMod v))} (he : E ⊆ 𝓑) :
    let P := fun B : Finset (ZMod v) => B.image fun z => ({z,-z} : Finset (ZMod v))
    ((E.filter fun B => ({x,-x} : Finset (ZMod v)) ∈ P B).filter
      fun B => ({y,-y} : Finset (ZMod v)) ∈ P B).card ≤ 4 := by
  intro P
  have ha : x ≠ y := fun e => hxy (sign_class.mpr (.inl e))
  have hb : x ≠ -y := fun e => hxy (sign_class.mpr (.inr e))
  have hc : -x ≠ y := fun e => hb (by rw [← e,neg_neg])
  have hd : -x ≠ -y := fun e => ha (neg_injective e)
  refine (union_bound (𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ y ∈ B)
    (𝓑.filter fun B => (x ∈ B ∨ -x ∈ B) ∧ -y ∈ B) ?_).trans
      (Nat.add_le_add (signed_pair_bound h ha hc) (signed_pair_bound h hb hd))
  intro B hB
  obtain ⟨hB,hy⟩ := mem_filter.mp hB
  obtain ⟨hB,hx⟩ := mem_filter.mp hB
  exact (sign_hit.mp hy).imp
    (fun a => mem_filter.mpr ⟨he hB,sign_hit.mp hx,a⟩)
    (fun a => mem_filter.mpr ⟨he hB,sign_hit.mp hx,a⟩)

variable [NeZero v]

theorem sign_degree_upper (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) (x : ZMod v) {E : Finset (Finset (ZMod v))} (he : E ⊆ 𝓑) :
    let P := fun B : Finset (ZMod v) => B.image fun z => ({z,-z} : Finset (ZMod v))
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    ((E.filter fun T => ({x,-x} : Finset (ZMod v)) ∈ P T).filter
      fun T => K T = K B).card ≤ 6 := by
  intro P K
  have hc (x : ZMod v) : ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B).card ≤ 3 :=
    (through_color hv h hB x).le
  refine (union_bound ((𝓑.filter fun T => x ∈ T).filter fun T => K T = K B)
    ((𝓑.filter fun T => -x ∈ T).filter fun T => K T = K B) ?_).trans
      (Nat.add_le_add (hc x) (hc (-x)))
  intro T ht
  obtain ⟨ht,hk⟩ := mem_filter.mp ht
  obtain ⟨ht,hx⟩ := mem_filter.mp ht
  exact (sign_hit.mp hx).imp
    (fun hx => mem_filter.mpr ⟨mem_filter.mpr ⟨he ht,hx⟩,hk⟩)
    (fun hx => mem_filter.mpr ⟨mem_filter.mpr ⟨he ht,hx⟩,hk⟩)

end

section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))} {B : Finset (ZMod v)}

/-- In one orbit, at most six shifts are forbidden. A shift t carrying
an antipodal pair and avoiding zero forces sum B + 2t to lie in B. -/
theorem color_supply (hv : v % 6 = 1) (h : IsCyclicSteinerTripleSystem 𝓑)
    (hB : B ∈ 𝓑) :
    let E := 𝓑.filter fun T => (0 : ZMod v) ∉ T ∧ ∀ x ∈ T, -x ∉ T
    let K := fun A : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t A
    v ≤ (E.filter fun T => K T = K B).card + 6 := by
  intro E K
  let S := E.filter fun T => K T = K B
  let D := (𝓑.filter fun T => 0 ∈ T).filter fun T => K T = K B
  let f (t : ZMod v) := (∑ i ∈ B, i) + 2 * t
  let A := univ.filter fun t => f t ∈ B
  let R := A.image fun t => S_arxiv_2001_06995.translate t B
  have hc : (K B).card = v := by
    unfold K
    rw [card_image_of_injective _ (shift_injective hv (h.1 _ hB)),card_univ,ZMod.card]
  have hd : D.card = 3 := through_color hv h hB 0
  have hr : R.card ≤ 3 := by
    have hf : Function.Injective f := fun i j hij =>
      (cancel_units hv).1 _ _ (add_left_cancel hij)
    have hif : A.image f ⊆ B := by
      intro z hz
      obtain ⟨t,ht,rfl⟩ := mem_image.mp hz
      exact (mem_filter.mp ht).2
    have ha := card_le_card hif
    rw [card_image_of_injective _ hf,h.1 _ hB] at ha
    exact card_image_le.trans ha
  have hs : (K B).card ≤ S.card + (D ∪ R).card := by
    apply union_bound
    intro T ht
    obtain ⟨t,_,rfl⟩ := mem_image.mp ht
    have ht := h.2.2 _ hB t
    have hk : K (S_arxiv_2001_06995.translate t B) = K B := (same_color.mpr ⟨t,rfl⟩).symm
    by_cases h0 : (0 : ZMod v) ∈ S_arxiv_2001_06995.translate t B
    · exact .inr (mem_union_left _ (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,h0⟩,hk⟩))
    by_cases hy : ∀ y ∈ S_arxiv_2001_06995.translate t B, -y ∉ S_arxiv_2001_06995.translate t B
    · exact .inl (mem_filter.mpr ⟨mem_filter.mpr ⟨ht,h0,hy⟩,hk⟩)
    have hh := (opposite_sum hv (h.1 _ ht) h0 hy).1
    rw [shift_sum t (h.1 _ hB), shift_eq] at hh
    have hf : f t ∈ B := by
      rwa [show (∑ i ∈ B, i) + 3 * t - t = f t by unfold f; ring] at hh
    exact .inr (mem_union_right _ (mem_image.mpr ⟨t,mem_filter.mpr ⟨mem_univ _,hf⟩,rfl⟩))
  have hl := card_union_le D R
  change v ≤ S.card + 6
  omega

end

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a48c9e20c4f0790fa74ad0dd993801d5cb2d97c/reductions/arxiv-2001.06995.R3.lean#L1228-L1255 (via LTS Wiki)
section

variable {v : ℕ} [NeZero v] {𝓑 : Finset (Finset (ZMod v))}

theorem lift_complete (R : Finset (Finset (ZMod v))) :
    let K := fun T : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t T
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    R ⊆ E → R.image K = 𝓑.image K → Set.InjOn K R →
    (∀ B ∈ R, ∀ T ∈ R, B ≠ T → ∀ x ∈ B, x ∉ T ∧ -x ∉ T) →
    IsSymmetricRepresentativeFamily 𝓑 R := by
  intro K E he hi hk hp
  refine ⟨fun B hb => (mem_filter.mp (he hb)).1,?_,?_,fun B hb =>
    (mem_filter.mp (he hb)).2.1,?_⟩
  · intro B hb
    have hm : K B ∈ R.image K := by rw [hi]; exact mem_image_of_mem _ hb
    obtain ⟨T,ht,htb⟩ := mem_image.mp hm
    refine ⟨T,⟨ht,same_color.mp htb⟩,?_⟩
    rintro C ⟨hc,hct⟩
    exact hk hc ht ((same_color.mpr hct).trans htb.symm)
  · intro B hb T ht hne
    exact Finset.disjoint_left.mpr fun x hx => (hp B hb T ht hne x hx).1
  intro B hb T ht x hx
  by_cases h : B = T
  · subst T
    exact (mem_filter.mp (he hb)).2.2 x hx
  exact (hp B hb T ht h x hx).2

end

-- Signed placement notation and final lift adapted from @Cameron-Lyons.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a48c9e20c4f0790fa74ad0dd993801d5cb2d97c/reductions/arxiv-2001.06995.R3.lean#L1565-L1614 (via LTS Wiki)
/-- Augment from half coverage until fewer than nine colors remain. -/
def H1 : Prop :=
  ∀ (v : ℕ) [NeZero v], 313 < v → v % 6 = 1 → ¬ v.Prime →
    ∀ 𝓑 : Finset (Finset (ZMod v)), IsCyclicSteinerTripleSystem 𝓑 →
    let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
    let P := fun B : Finset (ZMod v) => B.image L
    let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
    let V := 𝓑.image K
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    let Match := fun R : Finset (Finset (ZMod v)) =>
      R ⊆ E ∧ Set.InjOn K R ∧ (∀ B ∈ R, ∀ T ∈ R, B ≠ T → Disjoint (P B) (P T))
    ∀ R, Match R → V.card ≤ 2 * R.card → R.card + 9 ≤ V.card →
      ∃ S, Match S ∧ R.card < S.card

/-- Augment when between one and eight colors remain. -/
def H2 : Prop :=
  ∀ (v : ℕ) [NeZero v], 313 < v → v % 6 = 1 → ¬ v.Prime →
    ∀ 𝓑 : Finset (Finset (ZMod v)), IsCyclicSteinerTripleSystem 𝓑 →
    let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
    let P := fun B : Finset (ZMod v) => B.image L
    let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
    let V := 𝓑.image K
    let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
    let Match := fun R : Finset (Finset (ZMod v)) =>
      R ⊆ E ∧ Set.InjOn K R ∧ (∀ B ∈ R, ∀ T ∈ R, B ≠ T → Disjoint (P B) (P T))
    ∀ R, Match R → R.card < V.card → V.card < R.card + 9 →
      ∃ S, Match S ∧ R.card < S.card

/-- The matching bound applied to signed triples of any cyclic system. -/
theorem half_novak {v : ℕ} [NeZero v] (hv : v % 6 = 1) (large : 109 ≤ v)
    (𝓑 : Finset (Finset (ZMod v))) (h : IsCyclicSteinerTripleSystem 𝓑) :
  let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
  let P := fun B : Finset (ZMod v) => B.image L
  let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
  let V := 𝓑.image K
  let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
  let Match := fun R : Finset (Finset (ZMod v)) =>
    R ⊆ E ∧ Set.InjOn K R ∧ (∀ B ∈ R, ∀ T ∈ R, B ≠ T → Disjoint (P B) (P T))
  ∀ R, Match R → (∀ S, Match S → S.card ≤ R.card) → V.card ≤ 2 * R.card := by
  intro L P K V E Match R hr best
  let U := (univ : Finset (ZMod v)).image L
  have hc : 6 * V.card + 1 = v := colors_card hv h
  have he : E ⊆ 𝓑 := filter_subset _ _
  refine half_bound E U V P K (by omega) (fun e he' => mem_image_of_mem _ (he he'))
    (fun e _ => image_subset_image (subset_univ e))
    (fun e he' => valid_card (h.1 _ (he he')) (mem_filter.mp he').2.2)
    ?_ ?_ ?_ R hr best
  · intro c hcv
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hcv
    have ha : v ≤ (E.filter fun T => K T = K B).card + 6 := color_supply hv h hb
    omega
  · intro i hi c hcv
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨B,hb,rfl⟩ := mem_image.mp hcv
    exact sign_degree_upper hv h hb x he
  · intro i hi j hj hij
    obtain ⟨x,_,rfl⟩ := mem_image.mp hi
    obtain ⟨y,_,rfl⟩ := mem_image.mp hj
    exact sign_codegree h hij he

theorem main : H1 → H2 → OMA.R_arxiv_2001_06995_R1_H2_R1.H2 := by
  intro middle last v large hv comp 𝓑 h
  let : NeZero v := ⟨by omega⟩
  let L := fun z : ZMod v => ({z,-z} : Finset (ZMod v))
  let P := fun B : Finset (ZMod v) => B.image L
  let K := fun B : Finset (ZMod v) => univ.image fun t => S_arxiv_2001_06995.translate t B
  let V := 𝓑.image K
  let E := 𝓑.filter fun B => (0 : ZMod v) ∉ B ∧ ∀ x ∈ B, -x ∉ B
  let Match := fun R : Finset (Finset (ZMod v)) =>
    R ⊆ E ∧ Set.InjOn K R ∧ (∀ B ∈ R, ∀ T ∈ R, B ≠ T → Disjoint (P B) (P T))
  have he : E ⊆ 𝓑 := filter_subset _ _
  classical
  let F := E.powerset.filter Match
  have hf (R : Finset (Finset (ZMod v))) : R ∈ F ↔ Match R :=
    ⟨fun h => (mem_filter.mp h).2,fun h => mem_filter.mpr ⟨mem_powerset.mpr h.1,h⟩⟩
  have empty : Match ∅ := by simp [Match]
  obtain ⟨R,hR,hmax⟩ := Finset.exists_max_image F Finset.card ⟨∅,(hf _).mpr empty⟩
  have hr := (hf R).mp hR
  have best : ∀ S, Match S → S.card ≤ R.card := fun S hs => hmax S ((hf S).mpr hs)
  have half : V.card ≤ 2 * R.card := half_novak hv (by omega) 𝓑 h R hr best
  have hmax' : V.card ≤ R.card := by
    by_contra! hn
    by_cases hw : R.card + 9 ≤ V.card
    · obtain ⟨S,hS,hs⟩ := middle v large hv comp 𝓑 h R hr half hw
      exact hs.not_ge (best S hS)
    obtain ⟨S,hS,hs⟩ := last v large hv comp 𝓑 h R hr hn (lt_of_not_ge hw)
    exact hs.not_ge (best S hS)
  have him : R.image K = V :=
    eq_of_subset_of_card_le (image_subset_image (hr.1.trans he)) (by
      rw [card_image_iff.mpr hr.2.1]; exact hmax')
  refine ⟨R,lift_complete R hr.1 him hr.2.1 ?_⟩
  intro B hb T ht hne x hx
  have ho : L x ∉ P T :=
    Finset.disjoint_left.mp (hr.2.2 B hb T ht hne) (mem_image_of_mem L hx)
  exact not_or.mp (fun hx' => ho (sign_hit.mpr hx'))

end OMA.R_arxiv_2001_06995_R1_H2_R1_H2_R1
