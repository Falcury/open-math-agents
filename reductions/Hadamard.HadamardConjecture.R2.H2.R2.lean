import OMAReductions.R_Hadamard_HadamardConjecture_R2

-- Reduction Hadamard.HadamardConjecture.R2.H2.R2 of step Hadamard.HadamardConjecture.R2.H2
-- Credit: @Falcury

namespace OMA.R_Hadamard_HadamardConjecture_R2_H2_R2

-- Three-column completion, a case of Hall's completion theorem.
-- Background: https://thesis.caltech.edu/2899/
-- The proof below derives a four-class partition from the residual Gram
-- matrix. No Hadamard construction from the parent is used.

open Finset
open scoped Classical

/-- A row of odd length can have its product normalized to +1. -/
private lemma signs {J : Type} (s : Finset J) (f : J → ℤ)
    (hf : ∀ i, f i = 1 ∨ f i = -1) :
    ((∏ i ∈ s, f i) = 1 ∨ (∏ i ∈ s, f i) = -1) ∧
      (∑ i ∈ s, f i) % 4 = ((s.card : ℤ) - 1 + ∏ i ∈ s, f i) % 4 := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i t hi ih =>
    rw [prod_insert hi, sum_insert hi, card_insert_of_notMem hi, Nat.cast_add, Nat.cast_one]
    obtain ⟨h, he⟩ := ih
    rcases hf i with e | e <;> rcases h with h | h <;> rw [e, h] <;> rw [h] at he <;>
      norm_num <;> omega

/-- Distinct residual rows have inner product -n. Equal rows have
inner product 3n. Each equal-row class has size exactly n/4. -/
private lemma classes {I : Type} [Fintype I] (p : ℕ) (hp : 0 < p)
    (hc : Fintype.card I = 4 * p) (R : I → I → ℤ)
    (sym : ∀ i j, R i j = R j i) (diag : ∀ i, R i i = 3)
    (sq : ∀ i j, ∑ k, R i k * R j k = (4 * p : ℤ) * R i j)
    (res : ∀ i j, R i j % 4 = 3) :
    ∃ c : I → Fin 4, ∀ i j, R i j = if c i = c j then 3 else -1 := by
  classical
  have norm (i : I) : ∑ k, R i k * R i k = (4 * p : ℤ) * 3 := by rw [sq, diag]
  have dif (i j : I) : ∑ k, (R i k - R j k)^2 = (4 * p : ℤ) * (6 - 2 * R i j) := by
    simp_rw [sub_sq, pow_two, mul_assoc (2 : ℤ)]
    rw [sum_add_distrib, sum_sub_distrib, norm, norm, ← mul_sum, sq]
    ring
  have val (i j : I) : R i j = 3 ∨ R i j = -1 := by
    have dn := (show 0 ≤ ∑ k, (R i k - R j k)^2 from sum_nonneg fun k _ => sq_nonneg _)
    rw [dif] at dn
    have sn : 0 ≤ ∑ k, (R i k + R j k)^2 := sum_nonneg fun k _ => sq_nonneg _
    simp_rw [add_sq, pow_two, mul_assoc (2 : ℤ)] at sn
    rw [sum_add_distrib, sum_add_distrib, norm, norm, ← mul_sum, sq] at sn
    have hi : 0 < (4 * p : ℤ) := by positivity
    have hu : R i j ≤ 3 := by
      by_contra! h
      nlinarith
    have hl : -3 ≤ R i j := by
      by_contra! h
      nlinarith
    have := res i j
    omega
  have eq (i j : I) : R i j = 3 ↔ R i = R j := by
    constructor
    · intro h
      have hz := dif i j
      rw [h] at hz
      norm_num at hz
      funext k
      have hk := (sum_eq_zero_iff_of_nonneg (fun a _ => sq_nonneg (R i a - R j a))).mp hz k
        (mem_univ k)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hk)
    · intro h
      rw [h, diag]
  have size (i : I) : (univ.filter fun k => R k = R i).card = p := by
    have hsum : ∑ k, R i k * R i k = ∑ k, ((1 : ℤ) + if R k = R i then 8 else 0) := by
      refine sum_congr rfl fun k _ => ?_
      have hk : R k = R i ↔ R i k = 3 := by rw [← eq, sym k i]
      simp only [hk]
      rcases val i k with h | h <;> norm_num [h]
    rw [norm, sum_add_distrib, sum_const, card_univ, hc, ← sum_filter, sum_const] at hsum
    simp only [nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat] at hsum
    omega
  let S := univ.image R
  have hs : S.card = 4 := by
    have hcard : (univ : Finset I).card = ∑ r ∈ S, (univ.filter fun k => R k = r).card :=
      card_eq_sum_card_fiberwise (fun i _ => mem_image_of_mem R (mem_univ i))
    have ht : ∑ r ∈ S, (univ.filter fun k => R k = r).card = ∑ _r ∈ S, p := by
      refine sum_congr rfl fun r hr => ?_
      obtain ⟨i, _, rfl⟩ := mem_image.mp hr
      exact size i
    rw [ht, sum_const, smul_eq_mul, card_univ, hc] at hcard
    exact Nat.eq_of_mul_eq_mul_right hp hcard.symm
  let e : S ≃ Fin 4 := Fintype.equivFinOfCardEq (by simpa using hs)
  let c := fun i => e ⟨R i, mem_image_of_mem R (mem_univ i)⟩
  refine ⟨c, fun i j => ?_⟩
  have he : c i = c j ↔ R i = R j := by simp [c]
  simp only [he, ← eq i j]
  rcases val i j with h | h <;> norm_num [h]

open Matrix

private lemma gram {I J : Type} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (p : ℕ) (hp : 0 < p) (hi : Fintype.card I = 4 * p) (hj : Fintype.card J + 3 = 4 * p)
    (A : Matrix I J ℤ) (hs : ∀ i j, A i j = 1 ∨ A i j = -1)
    (hn : ∀ i, ∏ k, A i k = 1)
    (ho : Aᵀ * A = (4 * p : ℤ) • (1 : Matrix J J ℤ)) :
    ∃ c : I → Fin 4, ∀ i j,
      (∑ k, A i k * A j k) + (if c i = c j then 3 else -1) =
        if i = j then (4 * p : ℤ) else 0 := by
  let n : ℤ := 4 * p
  let R : Matrix I I ℤ := n • (1 : Matrix I I ℤ) - A * Aᵀ
  have tr : Rᵀ = R := by simp [R]
  have sym (i j) : R i j = R j i := congrArg (fun M : Matrix I I ℤ => M j i) tr
  have r2 : R * R = n • R := by
    have hh : A * Aᵀ * (A * Aᵀ) = n • (A * Aᵀ) := by
      rw [← Matrix.mul_assoc, Matrix.mul_assoc A Aᵀ A, ho, Matrix.mul_smul, Matrix.mul_one,
        Matrix.smul_mul]
    unfold R
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, hh]
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_one, Matrix.one_mul,
      smul_sub, sub_self, sub_zero]
  have sqr (i j) : ∑ k, R i k * R j k = (4 * p : ℤ) * R i j := by
    change (R * Rᵀ) i j = (n • R) i j
    rw [tr, r2]
  have card : (Fintype.card J : ℤ) + 3 = n := by unfold n; exact_mod_cast hj
  have entry (i j) : R i j = (if i = j then n else 0) - ∑ k, A i k * A j k := by
    simp only [R, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.one_apply,
      Matrix.mul_apply, Matrix.transpose_apply, mul_ite, mul_one, mul_zero]
  have diag (i) : R i i = 3 := by
    have hu (k) : A i k * A i k = 1 := by rcases hs i k with h | h <;> simp [h]
    simp only [entry, if_true, hu, sum_const, card_univ, nsmul_eq_mul, mul_one]
    omega
  have res (i j) : R i j % 4 = 3 := by
    have hit (k) : A i k * A j k = 1 ∨ A i k * A j k = -1 := by
      rcases hs i k with h | h <;> rcases hs j k with g | g <;> simp [h,g]
    have hh := (signs univ _ hit).2
    rw [prod_mul_distrib, hn, hn, card_univ] at hh
    rw [entry]
    unfold n at *
    split <;> omega
  obtain ⟨c, hc⟩ := classes p hp hi R sym diag sqr res
  refine ⟨c, fun i j => ?_⟩
  rw [← hc, entry]
  unfold n
  ring

private lemma complete {p : ℕ} (hp : 0 < p)
    (F : Matrix (Fin (4*p)) (Fin (4*p-3)) ℤ) (hs : ∀ i j, F i j = 1 ∨ F i j = -1)
    (ho : Fᵀ * F = (4 * p : ℤ) • (1 : Matrix (Fin (4*p-3)) (Fin (4*p-3)) ℤ)) :
    ∃ M, Hadamard.IsHadamard' (n := 4*p) M := by
  let s := fun i => ∏ k, F i k
  have sig (i) : s i = 1 ∨ s i = -1 := (signs univ (F i) (hs i)).1
  let A : Matrix (Fin (4*p)) (Fin (4*p-3)) ℤ := Matrix.of fun i j => s i * F i j
  have sa (i j) : A i j = 1 ∨ A i j = -1 := by
    rcases sig i with h | h <;> rcases hs i j with g | g <;> simp [A,h,g]
  have na (i) : ∏ k, A i k = 1 := by
    simp only [A, of_apply, prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    change s i ^ (4*p-3) * s i = 1
    rw [← pow_succ, show 4*p-3+1 = 2 * (2*p-1) by omega, pow_mul]
    rcases sig i with h | h <;> simp [h]
  have oa : Aᵀ * A = (4 * p : ℤ) • (1 : Matrix (Fin (4*p-3)) (Fin (4*p-3)) ℤ) := by
    rw [← ho]
    ext i j
    simp only [Matrix.mul_apply, transpose_apply]
    refine sum_congr rfl fun k _ => ?_
    rcases sig k with h | h <;> simp [A, h]
  obtain ⟨c, hc⟩ := gram p hp (Fintype.card_fin _) (by simp; omega) A sa na oa
  let D : Fin 4 → Fin 3 → ℤ := ![![1,1,1], ![1,-1,-1], ![-1,1,-1], ![-1,-1,1]]
  have sd : ∀ i j, D i j = 1 ∨ D i j = -1 := by decide
  have dd : ∀ a b, ∑ k, D a k * D b k = if a = b then 3 else -1 := by decide
  let e : Fin (4*p) ≃ Fin (4*p-3) ⊕ Fin 3 :=
    Fintype.equivOfCardEq (by simp; omega)
  let B := fun i => Sum.elim (A i) (D (c i))
  have sb (i k) : B i k = 1 ∨ B i k = -1 := by
    cases k with
    | inl j => exact sa i j
    | inr j => exact sd _ j
  let M : Matrix (Fin (4*p)) (Fin (4*p)) ℝ := Matrix.of fun k i => (B i (e k) : ℝ)
  refine ⟨M, ?_, ?_⟩
  · intro k i
    rcases sb i (e k) with h | h <;> simp [M, h]
  · ext i j
    have hh : ∑ k, B i (e k) * B j (e k) = if i = j then (4 * p : ℤ) else 0 := by
      rw [Equiv.sum_comp e (fun t => B i t * B j t), Fintype.sum_sum_type]
      simp only [B, Sum.elim_inl, Sum.elim_inr, dd]
      exact hc i j
    simp only [Matrix.mul_apply, transpose_apply, M, of_apply, Matrix.natCast_apply]
    split <;> rename_i h <;> simp only [h, if_true, if_false] at hh ⊢ <;> exact_mod_cast hh

/-- Adjoin a constant column to the sign vectors of a family of half-sets.
Only four fewer blocks than the size of the ground set are needed. -/
private lemma ofBlocks {p : ℕ} (hp : 0 < p) (S : Fin (4*p-4) → Finset (Fin (4*p)))
    (hs : ∀ i, (S i).card = 2*p)
    (ht : ∀ i j, i ≠ j → (S i ∩ S j).card = p) :
    ∃ M, Hadamard.IsHadamard' (n := 4*p) M := by
  let v := fun i x => if x ∈ S i then (1 : ℤ) else 0
  have sm (i) : ∑ x, v i x = 2 * (p : ℤ) := by
    simp [v, hs]
  have dot (i j) : ∑ x, v i x * v j x =
      if i = j then 2 * (p : ℤ) else p := by
    have eq (x) : v i x * v j x = if x ∈ S i ∩ S j then 1 else 0 := by
      by_cases h : x ∈ S i <;> by_cases g : x ∈ S j <;> simp [v,h,g]
    simp_rw [eq]
    by_cases h : i = j
    · subst j; simp [hs]
    · have hset : (univ.filter fun x => x ∈ S i ∧ x ∈ S j) = S i ∩ S j := by
        ext x
        simp
      simp [h, hset, ht i j h]
  let F : Option (Fin (4*p-4)) → Fin (4*p) → ℤ :=
    fun a x => a.elim 1 (fun i => 1 - 2 * v i x)
  have fsign (a x) : F a x = 1 ∨ F a x = -1 := by
    cases a with
    | none => exact Or.inl rfl
    | some i => by_cases h : x ∈ S i <;> norm_num [F,v,h]
  have fsum (i) : ∑ x, (1 - 2 * v i x) = 0 := by
    rw [sum_sub_distrib, ← mul_sum, sm]
    simp
    ring
  have fo (a b) : ∑ x, F a x * F b x = if a = b then (4 * p : ℤ) else 0 := by
    cases a with
    | none =>
      cases b with
      | none => simp [F]
      | some j => simpa [F] using fsum j
    | some i =>
      cases b with
      | none => simpa [F] using fsum i
      | some j =>
        have he (x) : F (some i) x * F (some j) x =
            1 - 2 * v i x - 2 * v j x + 4 * (v i x * v j x) := by
          change (1 - 2 * v i x) * (1 - 2 * v j x) = _
          ring
        simp_rw [he]
        rw [sum_add_distrib, sum_sub_distrib, fsum, ← mul_sum, ← mul_sum, sm, dot]
        by_cases h : i = j <;> simp [h] <;> ring
  let e : Fin (4*p-3) ≃ Option (Fin (4*p-4)) := Fintype.equivOfCardEq (by simp; omega)
  apply complete hp (Matrix.of fun x i => F (e i) x) (fun x i => fsign _ _)
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, of_apply, fo, Equiv.apply_eq_iff_eq,
    Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]

/-- Constant-intersection families for the residual primes 3 modulo eight. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 3 → ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (∀ j : ℕ, j < p → ∃ M, Hadamard.IsHadamard' (n := 4 * j) M) →
    ∃ S : Fin (4*p-4) → Finset (Fin (4*p)), (∀ i, (S i).card = 2*p) ∧
      ∀ i j, i ≠ j → (S i ∩ S j).card = p

/-- Constant-intersection families for the residual primes 7 modulo eight. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p % 8 = 7 → ¬ IsPrimePow (4 * p - 1) → ¬ IsPrimePow (2 * p - 1) →
    (∀ j : ℕ, j < p → ∃ M, Hadamard.IsHadamard' (n := 4 * j) M) →
    ∃ S : Fin (4*p-4) → Finset (Fin (4*p)), (∀ i, (S i).card = 2*p) ∧
      ∀ i j, i ≠ j → (S i ∩ S j).card = p

theorem main : H1 → H2 → OMA.R_Hadamard_HadamardConjecture_R2.H2 := by
  intro h1 h2 p hp hr ha hb ih
  rcases (show p % 8 = 3 ∨ p % 8 = 7 by omega) with h | h
  · obtain ⟨S, hs, ht⟩ := h1 p hp h ha hb ih
    exact ofBlocks hp.pos S hs ht
  · obtain ⟨S, hs, ht⟩ := h2 p hp h ha hb ih
    exact ofBlocks hp.pos S hs ht

end OMA.R_Hadamard_HadamardConjecture_R2_H2_R2
