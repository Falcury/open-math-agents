import OMAReductions.R_opg_wide_partition_conjecture_R2_H1_R1

-- Reduction opg-wide-partition-conjecture.R2.H1.R1.H2.R2 of step opg-wide-partition-conjecture.R2.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_opg_wide_partition_conjecture_R2_H1_R1_H2_R2

/-!
Coarsen rows by length and columns and symbols by their incidence sets.
An integral table on these classes can be expanded one coordinate at a time
by a single bipartite splitting principle, without a three-way rounding step.
-/
open OMA.S_opg_wide_partition_conjecture Finset

lemma expand_axis (splitter : ∀ (A B S : Finset ℕ) (D : ℕ → ℕ → ℕ) (p q : ℕ → ℕ) (tight : Prop),
      (∀ a ∈ A, ∑ b ∈ B, D a b = S.card * p a) →
      (∀ b ∈ B, ∑ a ∈ A, D a b ≤ S.card * q b) →
      (tight → ∀ b ∈ B, ∑ a ∈ A, D a b = S.card * q b) →
      ∃ E : ℕ → ℕ → ℕ → ℕ,
        (∀ a ∈ A, ∀ b ∈ B, ∑ i ∈ S, E i a b = D a b) ∧
        (∀ i ∈ S, ∀ a ∈ A, ∑ b ∈ B, E i a b = p a) ∧
        (∀ i ∈ S, ∀ b ∈ B, ∑ a ∈ A, E i a b ≤ q b) ∧
        (tight → ∀ i ∈ S, ∀ b ∈ B, ∑ a ∈ A, E i a b = q b))
    (K I A B : Finset ℕ) (f : ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ)
    (p q : ℕ → ℕ → ℕ) (tight : Prop) (map : ∀ i ∈ I, f i ∈ K)
    (left : ∀ k ∈ K, ∀ a ∈ A, ∑ b ∈ B, D k a b = (I.filter fun i => f i = k).card * p k a)
    (right : ∀ k ∈ K, ∀ b ∈ B, ∑ a ∈ A, D k a b ≤ (I.filter fun i => f i = k).card * q k b)
    (full : tight → ∀ k ∈ K, ∀ b ∈ B, ∑ a ∈ A, D k a b = (I.filter fun i => f i = k).card * q k b) :
    ∃ U : ℕ → ℕ → ℕ → ℕ,
      (∀ a ∈ A, ∀ b ∈ B, ∑ i ∈ I, U i a b = ∑ k ∈ K, D k a b) ∧
      (∀ i ∈ I, ∀ a ∈ A, ∑ b ∈ B, U i a b = p (f i) a) ∧
      (∀ i ∈ I, ∀ b ∈ B, ∑ a ∈ A, U i a b ≤ q (f i) b) ∧
      (tight → ∀ i ∈ I, ∀ b ∈ B, ∑ a ∈ A, U i a b = q (f i) b) := by
  classical
  have det := fun k (hk : k ∈ K) =>
    splitter A B (I.filter fun i => f i = k) (D k) (p k) (q k) tight
      (left k hk) (right k hk) (fun h => full h k hk)
  choose! E hE using det
  refine ⟨fun i => E (f i) i, ?_, ?_, ?_, ?_⟩
  · intro a ha b hb
    rw [← sum_fiberwise_of_maps_to map]
    refine sum_congr rfl fun k hk => ?_
    rw [← (hE k hk).1 a ha b hb]
    exact sum_congr rfl fun i hi => by simp only [(mem_filter.mp hi).2]
  · intro i hi
    exact (hE _ (map i hi)).2.1 i (mem_filter.mpr ⟨hi, rfl⟩)
  · intro i hi
    exact (hE _ (map i hi)).2.2.1 i (mem_filter.mpr ⟨hi, rfl⟩)
  · intro h i hi
    exact (hE _ (map i hi)).2.2.2 h i (mem_filter.mpr ⟨hi, rfl⟩)

lemma unique_entry {S : Finset ℕ} (u : ℕ → ℕ) (bound : ∑ i ∈ S, u i ≤ 1)
    {x y : ℕ} (hx : x ∈ S) (hy : y ∈ S) (px : u x ≠ 0) (py : u y ≠ 0) : x = y := by
  by_contra h
  have lower := single_le_sum (f := u) (fun _ _ => Nat.zero_le _)
    (show y ∈ S.erase x from mem_erase.mpr ⟨Ne.symm h, hy⟩)
  rw [← add_sum_erase S u hx] at bound
  omega

lemma extract_latin (m : Multiset ℕ) (I J : Finset ℕ) (U : ℕ → ℕ → ℕ → ℕ)
    (cover : ∀ i j, j < rowLen m i → i ∈ I ∧ j ∈ J)
    (one : ∀ i ∈ I, ∀ j ∈ J, ∑ s ∈ J, U i j s = if j < rowLen m i then 1 else 0)
    (row : ∀ i ∈ I, ∀ s ∈ J, ∑ j ∈ J, U i j s = if s < rowLen m i then 1 else 0)
    (col : ∀ j ∈ J, ∀ s ∈ J, ∑ i ∈ I, U i j s ≤ 1) : IsLatin m := by
  classical
  have pick : ∀ i j, j < rowLen m i → ∃ s ∈ J, U i j s ≠ 0 ∧ s < rowLen m i := by
    intro i j hj
    obtain ⟨hi, hj'⟩ := cover i j hj
    obtain ⟨s, hs, nz⟩ := exists_ne_zero_of_sum_ne_zero
      (show ∑ s ∈ J, U i j s ≠ 0 by rw [one i hi j hj', if_pos hj]; decide)
    refine ⟨s, hs, nz, ?_⟩
    by_contra h
    have le := single_le_sum (f := fun b => U i b s) (fun _ _ => Nat.zero_le _) hj'
    rw [row i hi s hs, if_neg h] at le
    exact nz (Nat.eq_zero_of_le_zero le)
  choose! T hT using pick
  refine ⟨fun i j => T i j + 1, ?_, ?_⟩
  · intro i
    constructor
    · intro j hj
      exact mem_Icc.mpr ⟨Nat.succ_pos (T i j), (hT i j hj).2.2⟩
    · intro j hj k hk he
      change j < rowLen m i at hj
      change k < rowLen m i at hk
      have et : T i j = T i k := Nat.add_right_cancel he
      have nz := (hT i k hk).2.1
      rw [← et] at nz
      exact unique_entry (fun b => U i b (T i j))
        (by rw [row i (cover i j hj).1 _ (hT i j hj).1, if_pos (hT i j hj).2.2])
        (cover i j hj).2 (cover i k hk).2 (hT i j hj).2.1 nz
  · intro i k j ne hj hk he
    have et : T i j = T k j := Nat.add_right_cancel he
    have nz := (hT k j hk).2.1
    rw [← et] at nz
    exact ne (unique_entry (fun b => U b j (T i j))
      (col j (cover i j hj).2 _ (hT i j hj).1)
      (cover i j hj).1 (cover k j hk).1 (hT i j hj).2.1 nz)

/-- The arithmetic problem on q distinct lengths. Both column and symbol
classes use the least length strictly greater than their zero-based index. -/
def H1 : Prop :=
  ∀ (n : ℕ) (lam : Nat.Partition n),
    (∃ a b, a ≠ b ∧ 2 ≤ lam.parts.count a ∧ 2 ≤ lam.parts.count b) →
    ¬ (∀ a ∈ lam.parts, a = lam.parts.sup) →
    IsWide lam.parts →
    let I := range lam.parts.card
    let J := range lam.parts.sup
    let K := lam.parts.toFinset
    let L := rowLen lam.parts
    (∀ i ∈ I, L i ∈ K) ∧ (∀ i j, j < L i → i ∈ I ∧ j ∈ J) ∧
    ∃ (g : ℕ → ℕ) (D : ℕ → ℕ → ℕ → ℕ),
      (∀ j ∈ J, g j ∈ K) ∧ (∀ j ∈ J, ∀ k ∈ K, g j ≤ k ↔ j < k) ∧
      let r := fun k => (I.filter fun i => L i = k).card
      let c := fun k => (J.filter fun j => g j = k).card
      let p := fun k a => if a ≤ k then c a else 0
      (∀ k ∈ K, ∀ a ∈ K, ∑ b ∈ K, D k a b = r k * p k a) ∧
      (∀ k ∈ K, ∀ b ∈ K, ∑ a ∈ K, D k a b = r k * p k b) ∧
      (∀ a ∈ K, ∀ b ∈ K, ∑ k ∈ K, D k a b ≤ c a * c b)

/-- A bipartite multigraph can be split into equally bounded layers.
Use equality in the second margin as well when the total saturates it. -/
def H2 : Prop :=
  ∀ (A B S : Finset ℕ) (D : ℕ → ℕ → ℕ) (p q : ℕ → ℕ) (tight : Prop),
      (∀ a ∈ A, ∑ b ∈ B, D a b = S.card * p a) →
      (∀ b ∈ B, ∑ a ∈ A, D a b ≤ S.card * q b) →
      (tight → ∀ b ∈ B, ∑ a ∈ A, D a b = S.card * q b) →
      ∃ E : ℕ → ℕ → ℕ → ℕ,
        (∀ a ∈ A, ∀ b ∈ B, ∑ i ∈ S, E i a b = D a b) ∧
        (∀ i ∈ S, ∀ a ∈ A, ∑ b ∈ B, E i a b = p a) ∧
        (∀ i ∈ S, ∀ b ∈ B, ∑ a ∈ A, E i a b ≤ q b) ∧
        (tight → ∀ i ∈ S, ∀ b ∈ B, ∑ a ∈ A, E i a b = q b)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_opg_wide_partition_conjecture_R2_H1_R1.H2 := by
  intro coarse splitGraph n lam twice nonrect hw
  let I := range lam.parts.card
  let J := range lam.parts.sup
  let K := lam.parts.toFinset
  let L := rowLen lam.parts
  obtain ⟨hl, cover, g, D, hg, order, dl, dr, cap⟩ := coarse n lam twice nonrect hw
  let c := fun k => (J.filter fun j => g j = k).card
  let p := fun k a => if a ≤ k then c a else 0
  let mark := fun a i => if a ≤ L i then 1 else 0
  obtain ⟨U, us, ul, _, ur⟩ := expand_axis splitGraph K I K K L D p p True hl
    dl (fun k hk b hb => (dr k hk b hb).le) (fun _ => dr)
  have factor (a i : ℕ) : p (L i) a = c a * mark a i := by
    simp only [p, mark]
    split <;> simp
  obtain ⟨V, vs, vl, vr, _⟩ := expand_axis splitGraph K J I K g
    (fun a i b => U i a b) mark (fun _ => c) False hg
    (fun a ha i hi => (ul i hi a ha).trans (factor a i))
    (fun a ha b hb => (us a ha b hb).trans_le (cap a ha b hb))
    (fun h => h.elim)
  obtain ⟨W, ws, wl, wr, _⟩ := expand_axis splitGraph K J I J g
    (fun b i j => V j i b) mark (fun _ _ => 1) False hg
    (fun b hb i hi => (vs i hi b hb).trans ((ur trivial i hi b hb).trans (factor b i)))
    (fun b hb j hj => by rw [mul_one]; exact vr j hj b hb)
    (fun h => h.elim)
  have indicator (i j : ℕ) (hi : i ∈ I) (hj : j ∈ J) :
      mark (g j) i = if j < rowLen lam.parts i then 1 else 0 := by
    unfold mark
    simp only [order j hj (L i) (hl i hi)]
    rfl
  exact extract_latin lam.parts I J (fun i j s => W s i j) cover
    (fun i hi j hj => (ws i hi j hj).trans ((vl j hj i hi).trans (indicator i j hi hj)))
    (fun i hi s hs => (wl s hs i hi).trans (indicator i s hi hs))
    (fun j hj s hs => wr s hs j hj)

end OMA.R_opg_wide_partition_conjecture_R2_H1_R1_H2_R2
