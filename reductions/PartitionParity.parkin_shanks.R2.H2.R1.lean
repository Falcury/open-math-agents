import OMAReductions.R_PartitionParity_parkin_shanks_R2
import Mathlib

-- Reduction PartitionParity.parkin_shanks.R2.H2.R1
-- Credit: @Falcury

/-
For m rows at stride W=2^m, compare pairs of columns, including diagonal
pairs. Work entirely over F₂ to compute the column words. The change
from the generating function of p to Euler's pentagonal series raised to
W−1 is an invertible triangular operation, identical in every column.
Thus it preserves *all prefix collisions*, not just full-word collisions.

At each additional row twice the new collision count equals the old
count plus the signed correlation within the old classes. These two
statistics give short-prefix and late-row estimates to study on the
Euler powers alone. The discrepancy bound uses orthogonality on the
entire binary cube, even when the actual words have repetitions.
-/

namespace OMA.R_PartitionParity_parkin_shanks_R2_H2_R1

open PowerSeries PowerSeries.WithPiTopology Finset
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1cb82683417be7b6dd0a1ed085d2d62957562d6a/proofs/PartitionParity.kolberg.lean#L46-L61 (via LTS Wiki)
theorem pe :
    (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) * pentagonalSeries (ZMod 2) = 1 := by
  let _ : TopologicalSpace (ZMod 2) := ⊥
  have _ : DiscreteTopology (ZMod 2) := ⟨rfl⟩
  have h1 : (PowerSeries.mk fun n => (Nat.partitionNumber n : ZMod 2)) =
      ∏' i, ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧) := by
    simpa [Nat.Partition.restricted, Nat.partitionNumber] using
      Nat.Partition.powerSeriesMk_card_restricted_eq_tprod (ZMod 2) (fun _ => True)
  have hm : Multipliable (fun i : ℕ => ∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) := by
    simpa using Nat.Partition.multipliable_powerSeriesMk_card_restricted (ZMod 2) (fun _ => True)
  rw [← tprod_one_sub_X_pow, h1, ← hm.tprod_mul (multipliable_one_sub_X_pow _)]
  have h2 : ∀ i : ℕ, (∑' j : ℕ, (X ^ ((i + 1) * j) : (ZMod 2)⟦X⟧)) * (1 - X ^ (i + 1)) = 1 := fun i => by
    simpa [pow_mul] using tsum_pow_mul_one_sub_of_constantCoeff_eq_zero (R := ZMod 2)
      (f := (X ^ (i+1) : (ZMod 2)⟦X⟧)) (by simp)
  simp_rw [h2]
  exact tprod_one

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L32-L33 (via LTS Wiki)
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L164-L225 (via LTS Wiki)
private lemma coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let S := HasAntidiagonal.antidiagonal n
  let Slt := S.filter fun x : ℕ × ℕ => x.1 < x.2
  let Sgt := S.filter fun x : ℕ × ℕ => x.2 < x.1
  let Seq := S.filter fun x : ℕ × ℕ => x.1 = x.2
  have hun : S = Slt ∪ Sgt ∪ Seq := by
    ext x
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  rw [show HasAntidiagonal.antidiagonal n = S from rfl, hun,
    Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : (∑ x ∈ Sgt, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f) =
      ∑ x ∈ Slt, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Slt, Sgt, S, Finset.mem_filter] at hx ⊢
      have hsum : x.1 + x.2 = n := by simpa using hx.1
      exact ⟨by simpa using (by omega : x.2 + x.1 = n), hx.2⟩
    · intro x₁ _ x₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro y hy
      simp only [Slt, Sgt, S, Finset.mem_filter] at hy ⊢
      have hsum : y.1 + y.2 = n := by simpa using hy.1
      exact ⟨(y.2, y.1), ⟨by simpa using (by omega : y.2 + y.1 = n), hy.2⟩, rfl⟩
    · intro x _; ring
  rw [hswap, zmod2_add_self, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have hseq : Seq = {(n / 2, n / 2)} := by
      ext x
      simp only [Seq, S, Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hx, heq⟩
        have hsum : x.1 + x.2 = n := by simpa using hx
        omega
      · rintro ⟨h1, h2'⟩
        refine ⟨by simpa using (by omega : x.1 + x.2 = n), by omega⟩
    rw [hseq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      ext x
      simp only [Seq, S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx heq
      have hsum : x.1 + x.2 = n := by simpa using hx
      exact h2 ⟨x.1, by omega⟩
    rw [hseq, Finset.sum_empty]


private lemma sparse (f : PowerSeries (ZMod 2)) (m n : ℕ) (h : ¬ 2 ^ m ∣ n) :
    coeff n (f ^ (2 ^ m : ℕ)) = 0 := by
  induction m generalizing n with
  | zero => simp at h
  | succ m ih =>
    rw [pow_succ, pow_mul, coeff_sq]
    split
    · rename_i hn
      apply ih
      intro hd
      apply h
      rw [pow_succ]
      have hh := Nat.mul_dvd_mul_right hd 2
      rwa [Nat.div_mul_cancel hn] at hh
    · rfl

/-- A series supported on multiples of W acts separately, by the same
lower triangular matrix, on each residue class. -/
private lemma slice_mul (A B : PowerSeries (ZMod 2)) (w : ℕ) (hw : 0 < w)
    (hs : ∀ i, ¬w ∣ i → coeff i B = 0) (r : Fin w) (i : ℕ) :
    coeff (w*i + r.val) (B*A) =
      ∑ j ∈ range (i+1), coeff (w*j) B * coeff (w*(i-j)+r.val) A := by
  rw [coeff_mul,Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← sum_filter_of_ne (p := fun j => w ∣ j)]
  · symm
    apply sum_bij (fun j _ => w*j)
    · intro j hj
      have h := Nat.mul_le_mul_left w (show j ≤ i by simpa using hj)
      exact mem_filter.mpr ⟨mem_range.mpr (by omega),dvd_mul_right _ _⟩
    · intro j _ k _ he
      exact Nat.eq_of_mul_eq_mul_left hw he
    · intro j hj
      obtain ⟨hj,k,rfl⟩ := mem_filter.mp hj
      refine ⟨k,mem_range.mpr ?_,rfl⟩
      have hh := mem_range.mp hj
      by_contra! h
      have hle := Nat.mul_le_mul_left w h
      rw [Nat.mul_succ] at hle
      omega
    · intro j hj
      have h := Nat.mul_le_mul_left w (show j ≤ i by simpa using hj)
      rw [Nat.mul_sub_left_distrib, show w*i-w*j+r.val = w*i+r.val-w*j by omega]
  · intro j _ hn
    by_contra hnd
    exact hn (by rw [hs j hnd, zero_mul])

theorem collisions_iff (m l : ℕ) (r s : Fin (2^m)) :
    (∀ i < l, (Nat.partitionNumber (2^m*i+r.val) : ZMod 2) =
      (Nat.partitionNumber (2^m*i+s.val) : ZMod 2)) ↔
    (∀ i < l, coeff (2^m*i+r.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ)) =
      coeff (2^m*i+s.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ))) := by
  let P := PowerSeries.mk fun i => (Nat.partitionNumber i : ZMod 2)
  let E := pentagonalSeries (ZMod 2)
  have he : P*E = 1 := pe
  have hw : 0 < (2:ℕ)^m := by positivity
  have aux (A B : PowerSeries (ZMod 2))
      (h : ∀ i < l, coeff (2^m*i+r.val) A = coeff (2^m*i+s.val) A) :
      ∀ i < l, coeff (2^m*i+r.val) (B^(2^m : ℕ) * A) =
        coeff (2^m*i+s.val) (B^(2^m : ℕ) * A) := by
    intro i hi
    rw [slice_mul _ _ _ hw (sparse B m), slice_mul _ _ _ hw (sparse B m)]
    exact sum_congr rfl fun j _ => by rw [h (i-j) (by omega)]
  have he1 : E^(2^m : ℕ) * P = E^(2^m-1 : ℕ) := by
    conv_lhs => rw [← Nat.sub_add_cancel hw, pow_succ]
    rw [mul_assoc, mul_comm E P, he, mul_one]
  have he2 : P^(2^m : ℕ) * E^(2^m-1 : ℕ) = P := by
    rw [← he1, ← mul_assoc, ← mul_pow, he, one_pow, one_mul]
  constructor
  · intro h
    have hh := aux P E (by simpa only [P, coeff_mk] using h)
    rw [he1] at hh
    exact hh
  · intro h
    have hh := aux _ P h
    change ∀ i < l, coeff (2^m*i+r.val) (P^(2^m : ℕ) * E^(2^m-1 : ℕ)) =
      coeff (2^m*i+s.val) (P^(2^m : ℕ) * E^(2^m-1 : ℕ)) at hh
    rw [he2] at hh
    simpa only [P,coeff_mk] using hh

/-- Coordinate signs are orthogonal under the uniform measure on binary words. -/
private lemma orthog {m : ℕ} (i j : Fin m) :
    (∑ x : Fin m → ZMod 2, (if x i = 0 then (1:ℤ) else -1) *
      (if x j = 0 then 1 else -1)) = if i = j then (2:ℤ)^m else 0 := by
  let s (z : ZMod 2) := if z = 0 then (1:ℤ) else -1
  change (∑ x : Fin m → ZMod 2, s (x i) * s (x j)) = _
  by_cases h : i = j
  · subst j
    have hs (z : ZMod 2) : s z * s z = 1 := by unfold s; split <;> norm_num
    simp [hs, ZMod.card]
  rw [if_neg h]
  let e := Equiv.addRight (fun t : Fin m => if t = i then (1:ZMod 2) else 0)
  have he (x : Fin m → ZMod 2) : s (e x i) * s (e x j) = -(s (x i) * s (x j)) := by
    have hs (z : ZMod 2) : s (z + 1) = -s z := by fin_cases z <;> decide
    simp [e,Ne.symm h,hs]
  have hsum := Equiv.sum_comp e (fun x => s (x i) * s (x j))
  simp only [he,sum_neg_distrib] at hsum
  omega

private lemma cube_energy {m : ℕ} (A : Finset (Fin m)) :
    (∑ x : Fin m → ZMod 2, (∑ i ∈ A, if x i = 0 then (1:ℤ) else -1)^2) =
      (A.card : ℤ) * 2^m := by
  simp only [sq, sum_mul_sum]
  rw [sum_comm]
  calc
    _ = ∑ i ∈ A, ∑ j ∈ A, if i = j then (2:ℤ)^m else 0 := by
      refine sum_congr rfl fun i _ => ?_
      rw [sum_comm]
      exact sum_congr rfl fun j _ => orthog i j
    _ = _ := by
      simp only [sum_ite_eq]
      rw [sum_congr rfl (fun i (hi : i ∈ A) => if_pos hi)]
      simp

private lemma grouped {ι α : Type} [Fintype ι] [Fintype α] [DecidableEq α]
    (x : ι → α) (F : α → ℤ) :
    (∑ a, (∑ i, if x i = a then (1:ℤ) else 0) * F a) = ∑ i, F (x i) := by
  simp only [sum_mul]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => by simp [ite_mul]

/-- An arithmetic progression selects equal or disjoint row sets in
different columns. Thus the same cube estimate works uniformly for
every residue class, with no factor for the number of classes. -/
private lemma mask_bound {m : ℕ} (x : Fin (2^m) → Fin m → ZMod 2)
    (A : Fin (2^m) → Finset (Fin m))
    (hA : ∀ r s, A r = A s ∨ Disjoint (A r) (A s)) :
    (∑ r, ∑ i ∈ A r, if x r i = 0 then (1:ℤ) else -1)^2 ≤
      (∑ r, ∑ s, if x r = x s then (1:ℤ) else 0) * ((m : ℤ) * 2^m) := by
  let cnt (a : Fin m → ZMod 2) := ∑ r, if x r = a then (1:ℤ) else 0
  let G (a : Fin m → ZMod 2) (S : Finset (Fin m)) :=
    ∑ i ∈ S, if a i = 0 then (1:ℤ) else -1
  let D := univ.image A
  have hn : D.Nonempty := by
    have hh : 0 < (2:ℕ)^m := by positivity
    exact ⟨A ⟨0,hh⟩,mem_image_of_mem _ (mem_univ _)⟩
  have hdis : Set.PairwiseDisjoint (D : Set (Finset (Fin m))) id := by
    intro S hS T hT hne
    obtain ⟨r,_,rfl⟩ := mem_image.mp hS
    obtain ⟨s,_,rfl⟩ := mem_image.mp hT
    exact (hA r s).resolve_left hne
  have hd : (∑ S ∈ D, (S.card : ℤ)) ≤ m := by
    have hh := card_le_univ (D.biUnion id)
    rw [card_biUnion hdis, Fintype.card_fin] at hh
    exact_mod_cast hh
  choose M hM hmax using fun a => exists_max_image D (fun S => |G a S|) hn
  let F (a : Fin m → ZMod 2) := |G a (M a)|
  have hc : ∑ a, cnt a ^ 2 = ∑ r, ∑ s, if x r = x s then (1:ℤ) else 0 := by
    calc
      _ = ∑ a, cnt a * cnt a := by simp only [sq]
      _ = ∑ r, cnt (x r) := grouped x cnt
      _ = _ := by dsimp only [cnt]; rw [sum_comm]
  have hE : ∑ a, F a ^ 2 ≤ (m : ℤ) * 2^m := by
    calc
      _ ≤ ∑ a, ∑ S ∈ D, G a S ^ 2 := by
        refine sum_le_sum fun a _ => ?_
        dsimp only [F]
        rw [sq_abs]
        exact single_le_sum (f := fun S => G a S ^ 2) (fun _ _ => sq_nonneg _) (hM a)
      _ = (∑ S ∈ D, (S.card : ℤ)) * 2^m := by
        rw [sum_comm, sum_mul]
        exact sum_congr rfl fun S _ => cube_energy S
      _ ≤ _ := mul_le_mul_of_nonneg_right hd (by positivity)
  have ht : |∑ r, G (x r) (A r)| ≤ ∑ a, cnt a * F a := by
    rw [show ∑ a, cnt a * F a = ∑ r, F (x r) from grouped x F]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun r _ =>
      hmax (x r) (A r) (mem_image_of_mem _ (mem_univ r)))
  have hb := pow_le_pow_left₀ (abs_nonneg _) ht 2
  rw [sq_abs] at hb
  refine (hb.trans (sum_mul_sq_le_sq_mul_sq univ cnt F)).trans ?_
  rw [← hc]
  exact mul_le_mul_of_nonneg_left hE (sum_nonneg fun _ _ => sq_nonneg _)

private lemma rectangle (f : ℕ → ℤ) (w r : ℕ) :
    ∑ n ∈ range (w*r), f n = ∑ i ∈ range r, ∑ j ∈ range w, f (w*i+j) := by
  induction r with
  | zero => simp
  | succ r ih => rw [Nat.mul_succ, sum_range_add, ih, sum_range_succ]

private lemma partial_rows (f : ℕ → ℤ) {w m r : ℕ} (hr : r ≤ m) :
    ∑ n ∈ range (w*r), f n =
      ∑ j : Fin w, ∑ i ∈ univ.filter (fun i : Fin m => i.val < r), f (w*i.val+j.val) := by
  rw [rectangle,sum_comm]
  refine Eq.trans (Fin.sum_univ_eq_sum_range
    (fun j => ∑ i ∈ range r, f (w*i+j)) w).symm ?_
  refine sum_congr rfl fun j _ => ?_
  symm
  apply sum_bij (fun i _ => i.val)
  · intro i hi
    exact mem_range.mpr (mem_filter.mp hi).2
  · intro i _ k _ h
    exact Fin.ext h
  · intro i hi
    have := mem_range.mp hi
    exact ⟨⟨i, by omega⟩,mem_filter.mpr ⟨mem_univ _,this⟩,rfl⟩
  · intro i _
    rfl

/-- Count equal prefixes of a prescribed length by summing indicators.
The row extension is a signed sum: equal next bits contribute 1 and
unequal next bits contribute −1. -/
private lemma extension {w : ℕ} (F : ℕ → Fin w → ZMod 2) (j : ℕ) :
    let C (l : ℕ) := ∑ r : Fin w, ∑ s : Fin w,
      if ∀ i < l, F i r = F i s then (1:ℤ) else 0
    2 * C (j+1) = C j + ∑ r : Fin w, ∑ s : Fin w,
      if ∀ i < j, F i r = F i s then (if F j r = F j s then (1:ℤ) else -1) else 0 := by
  intro C
  simp only [C,mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun r _ => sum_congr rfl fun s _ => ?_
  have hh : (∀ i < j+1, F i r = F i s) ↔ (∀ i < j, F i r = F i s) ∧ F j r = F j s :=
    Nat.forall_lt_succ_right
  by_cases h : ∀ i < j, F i r = F i s
  · by_cases hi : F j r = F j s
    · rw [if_pos (hh.mpr ⟨h,hi⟩), if_pos h, if_pos h, if_pos hi]
      norm_num
    · rw [if_neg (fun ht => hi (hh.mp ht).2), if_pos h, if_pos h, if_neg hi]
      norm_num
  · rw [if_neg (fun ht => h (hh.mp ht).1), if_neg h, if_neg h]
    norm_num

private lemma propagate {m : ℕ} (F : ℕ → Fin (2^m) → ZMod 2) (A B : ℕ) :
    let C (l : ℕ) := ∑ r : Fin (2^m), ∑ s : Fin (2^m),
      if ∀ i < l, F i r = F i s then (1:ℤ) else 0
    C (m/2) ≤ A * (2:ℤ)^(m-m/2) * 2^m →
    (∀ j, m/2 ≤ j → j < m → (∑ r : Fin (2^m), ∑ s : Fin (2^m),
      if ∀ i < j, F i r = F i s then (if F j r = F j s then (1:ℤ) else -1) else 0) ≤
        B * (2:ℤ)^m) →
    C m ≤ ((A:ℤ) + B) * 2^m := by
  intro C hA hB
  have aux (l : ℕ) (hl : m/2 ≤ l) (hu : l ≤ m) :
      C l ≤ A * (2:ℤ)^(m-l) * 2^m + B * 2^m := by
    induction l,hl using Nat.le_induction with
    | base => exact le_add_of_le_of_nonneg hA (by positivity)
    | succ j hj ih =>
      have he := extension F j
      change 2 * C (j+1) = C j + _ at he
      have hh := ih (by omega)
      rw [show m-j = m-(j+1)+1 by omega, pow_succ] at hh
      linarith only [he,hh,hB j hj hu]
  simpa [add_mul] using aux m (by omega) le_rfl

/-- A collision bound at height m controls every initial segment up to
m·2^m. Only the last, possibly incomplete, row is lost. -/
theorem finite_discrepancy (d a m b K : ℕ) (hb : b ≤ 2^m*m)
    (hC : (∑ r : Fin (2^m), ∑ s : Fin (2^m),
      if ∀ i < m, coeff (2^m*i+r.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ)) =
        coeff (2^m*i+s.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ)) then (1:ℤ) else 0)
          ≤ K * (2:ℤ)^m) :
    (∑ n ∈ range b, if n ≡ a [MOD d] then (if (Nat.partitionNumber n : ZMod 2) = 0 then (1:ℤ) else -1) else 0)^2 ≤
      2 * ((K:ℤ)*m+1) * ((2:ℤ)^m)^2 := by
  let w := 2^m
  let r := b / w
  have hw : 0 < w := by unfold w; positivity
  have hr : r ≤ m := Nat.div_le_of_le_mul hb
  let f (n : ℕ) := if n ≡ a [MOD d] then (if (Nat.partitionNumber n : ZMod 2) = 0 then (1:ℤ) else -1) else 0
  let x (t : Fin (2^m)) (i : Fin m) := (Nat.partitionNumber (2^m*i.val+t.val) : ZMod 2)
  let A := univ.filter (fun i : Fin m => i.val < r)
  have hc : (∑ r, ∑ s, if x r = x s then (1:ℤ) else 0) ≤ K * (2:ℤ)^m := by
    refine le_trans (sum_le_sum fun r _ => sum_le_sum fun s _ => ?_) hC
    split
    · rename_i h
      rw [if_pos ((collisions_iff m m r s).mp
        (fun i hi => congrFun h (⟨i,hi⟩ : Fin m)))]
    · split <;> norm_num
  have hfull : (∑ i ∈ range (w*r), f i)^2 ≤
      ((K:ℤ)*m)*((2:ℤ)^m)^2 := by
    rw [partial_rows f hr]
    let U (t : Fin (2^m)) := A.filter fun i => w*i.val + t.val ≡ a [MOD d]
    have hU (t s : Fin (2^m)) : U t = U s ∨ Disjoint (U t) (U s) := by
      by_cases he : t.val ≡ s.val [MOD d]
      · left
        ext i
        simp only [U,mem_filter]
        exact and_congr_right fun _ => ⟨fun h => (he.add_left _).symm.trans h,
          fun h => (he.add_left _).trans h⟩
      right
      exact disjoint_left.mpr fun i hi hj => he (Nat.ModEq.add_left_cancel' (w*i.val)
        ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm))
    have hmask := mask_bound x U hU
    simp only [U,sum_filter] at hmask
    refine hmask.trans ?_
    calc
      _ ≤ K * (2:ℤ)^m * (m * (2:ℤ)^m) :=
        mul_le_mul_of_nonneg_right hc (by positivity)
      _ = _ := by ring
  have htail : |∑ j ∈ range (b%w), f (w*r+j)| ≤ (2:ℤ)^m := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    have ht (i : ℕ) : |f i| ≤ 1 := by unfold f; split_ifs <;> norm_num
    refine (sum_le_sum (fun j _ => ht (w*r+j))).trans ?_
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact_mod_cast (Nat.mod_lt b hw).le
  have hsq : (∑ j ∈ range (b%w), f (w*r+j))^2 ≤ ((2:ℤ)^m)^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) htail 2
  change (∑ i ∈ range b, f i)^2 ≤ _
  have hsum : ∑ i ∈ range b, f i =
      (∑ i ∈ range (w*r), f i) + ∑ j ∈ range (b%w), f (w*r+j) := by
    rw [← sum_range_add,show w*r + b%w = b from Nat.div_add_mod b w]
  rw [hsum]
  nlinarith only [hfull,hsq,sq_nonneg ((∑ i ∈ range (w*r), f i) - ∑ j ∈ range (b%w), f (w*r+j))]

private lemma count_diff (P : ℕ → Prop) [DecidablePred P] (b : ℕ) :
    2 * ((({n | P n} ∩ Set.Iio b).ncard : ℕ) : ℤ) - 1 * (b : ℤ) =
      ∑ n ∈ range b, if P n then (1:ℤ) else -1 := by
  have he : {n | P n} ∩ Set.Iio b = (↑((range b).filter P) : Set ℕ) := by
    ext n
    simp [and_comm]
  rw [he,Set.ncard_coe_finset,← sum_boole P, mul_sum]
  have hb : (1:ℤ) * b = ∑ _n ∈ range b, (1:ℤ) := by simp
  rw [hb, ← sum_sub_distrib]
  exact sum_congr rfl fun n _ => by split <;> norm_num

private lemma dyadic_cover (M b : ℕ) (hM : 2 ≤ M) (hb : M * 2^M < b) :
    ∃ m : ℕ, M < m ∧ b ≤ 2^m*m ∧ m*2^m ≤ 4*b := by
  have hex : ∃ m : ℕ, b ≤ 2^m*m := ⟨b, Nat.le_mul_of_pos_left _ (by positivity)⟩
  let m := Nat.find hex
  have hu : b ≤ 2^m*m := Nat.find_spec hex
  have hm : M < m := by
    by_contra! h
    have := Nat.mul_le_mul (Nat.pow_le_pow_right (by decide : 0 < 2) h) h
    rw [Nat.mul_comm (2^M) M] at this
    omega
  have ht : 2^(m-1)*(m-1) < b := lt_of_not_ge (Nat.find_min hex (show m-1 < m by omega))
  refine ⟨m,hm,hu,?_⟩
  have he : (2:ℕ)^m = 2^(m-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hh := Nat.mul_le_mul_right (2^(m-1)) (show m ≤ 2*(m-1) by omega)
  rw [he]
  nlinarith only [ht,hh]

private lemma shrink (k K m w b : ℕ) (D : ℤ)
    (hm : 8*(k+1)^2*(K+1)+2 < m) (hw : 0 < w) (hb : m*w ≤ 4*b)
    (hD : D^2 ≤ 2 * ((K:ℤ)*m+1) * (w:ℤ)^2) :
    ((k:ℤ)+1)*|D| < 2*(b:ℤ) := by
  have ha : 8*((k:ℤ)+1)^2*(K+1) < m := by exact_mod_cast (show 8*(k+1)^2*(K+1) < m by omega)
  have hc : (m:ℤ)*w ≤ 4*b := by exact_mod_cast hb
  have hp : (K:ℤ)*m + 1 ≤ (K+1:ℤ)*m := by
    rw [add_mul,one_mul]
    omega
  have hm0 : 0 < (m:ℤ) := by omega
  have hsq : 4 * (((k:ℤ)+1)*|D|)^2 < (4*(b:ℤ))^2 := by
    calc
      _ = 4*((k:ℤ)+1)^2 * D^2 := by rw [mul_pow,sq_abs,mul_assoc]
      _ ≤ 4*((k:ℤ)+1)^2 * (2 * ((K:ℤ)*m+1) * (w:ℤ)^2) :=
        mul_le_mul_of_nonneg_left hD (by positivity)
      _ ≤ 4*((k:ℤ)+1)^2 * (2 * (((K:ℤ)+1)*m) * (w:ℤ)^2) := by gcongr
      _ = (8*((k:ℤ)+1)^2*(K+1))*((m:ℤ)*w^2) := by ring
      _ < (m:ℤ)*((m:ℤ)*w^2) := mul_lt_mul_of_pos_right ha (by positivity)
      _ = ((m:ℤ)*w)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (by positivity) hc 2
  by_contra! h
  have hx := pow_le_pow_left₀ (show (0:ℤ) ≤ 2*b by positivity) h 2
  nlinarith only [hx,hsq]

/-- Under a linear full-column collision bound, progression discrepancy
is o(b) uniformly over all residue classes and moduli. For a fixed
positive modulus this gives relative density one half in each class. -/
theorem uniform_discrepancy (K : ℕ)
    (hC : ∀ m : ℕ, (∑ r : Fin (2^m), ∑ s : Fin (2^m),
      if ∀ i < m, coeff (2^m*i+r.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ)) =
        coeff (2^m*i+s.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ)) then (1:ℤ) else 0)
          ≤ K * (2:ℤ)^m) :
    ∀ k : ℕ, ∃ N : ℕ, ∀ b ≥ N, ∀ d a : ℕ, ((k:ℤ)+1) *
      |∑ n ∈ range b, if n ≡ a [MOD d] then
        (if (Nat.partitionNumber n : ZMod 2) = 0 then (1:ℤ) else -1) else 0| < 2*(b:ℤ) := by
  intro k
  let M := 8*(k+1)^2*(K+1)+2
  refine ⟨M*2^M+1,?_⟩
  intro b hb d a
  obtain ⟨m,hm,hu,hl⟩ := dyadic_cover M b (by unfold M; omega) hb
  have hD := finite_discrepancy d a m b K hu (hC m)
  apply shrink k K m (2^m) b _ hm (by positivity) hl
  push_cast
  exact hD

/-- Coarse estimate on matches after half the rows, up to a constant
times the count for independent uniform words. -/
def H1 : Prop :=
  ∃ A : ℕ, ∀ m : ℕ,
    let F (i : ℕ) (r : Fin (2^m)) :=
      coeff (2^m*i+r.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ))
    (∑ r : Fin (2^m), ∑ s : Fin (2^m),
      if ∀ i < m/2, F i r = F i s then (1:ℤ) else 0) ≤ A * (2:ℤ)^(m-m/2) * 2^m

/-- Within equal-prefix classes, bound the next-bit correlation.
Equivalently this sums the squares of the two-child count differences.
Diagonal pairs are included, so the scale on the right is the width. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ,
    let F (i : ℕ) (r : Fin (2^m)) :=
      coeff (2^m*i+r.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ))
    ∀ j, m/2 ≤ j → j < m → (∑ r : Fin (2^m), ∑ s : Fin (2^m),
      if ∀ i < j, F i r = F i s then (if F j r = F j s then (1:ℤ) else -1) else 0) ≤
        B * (2:ℤ)^m

theorem main : H1 → H2 → OMA.R_PartitionParity_parkin_shanks_R2.H2 := by
  rintro ⟨A,hA⟩ ⟨B,hB⟩
  let f (n : ℕ) := if (Nat.partitionNumber n : ZMod 2) = 0 then (1:ℤ) else -1
  have hu := uniform_discrepancy (A+B) (by
    intro m
    let F (i : ℕ) (r : Fin (2^m)) :=
      coeff (2^m*i+r.val) (pentagonalSeries (ZMod 2) ^ (2^m-1 : ℕ))
    rw [Nat.cast_add]
    exact propagate F A B (hA m) (hB m))
  have h (k : ℕ) : ∃ N : ℕ, ∀ b ≥ N, ((k:ℤ)+1)*|∑ n ∈ range b, f n| < 2*(b:ℤ) := by
    obtain ⟨N,hN⟩ := hu k
    exact ⟨N, fun b hb => by simpa only [Nat.ModEq, Nat.mod_one, if_true, f] using hN b hb 1 0⟩
  have he (n : ℕ) : (if Even (Nat.partitionNumber n) then (1:ℤ) else -1) = f n := by
    simp only [f,ZMod.natCast_eq_zero_iff,even_iff_two_dvd]
  have ho (n : ℕ) : (if Odd (Nat.partitionNumber n) then (1:ℤ) else -1) = -f n := by
    rw [← he]
    simp only [← Nat.not_even_iff_odd]
    by_cases h : Even (Nat.partitionNumber n) <;> simp [h]
  constructor
  · intro k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun b hb => ?_⟩
    rw [count_diff (fun n => Even (Nat.partitionNumber n))]
    simp_rw [he]
    exact hN b hb
  · intro k
    obtain ⟨N,hN⟩ := h k
    refine ⟨N,fun b hb => ?_⟩
    rw [count_diff (fun n => Odd (Nat.partitionNumber n))]
    simp_rw [ho,sum_neg_distrib,abs_neg]
    exact hN b hb

end OMA.R_PartitionParity_parkin_shanks_R2_H2_R1
