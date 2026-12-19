import OMAReductions.R_OeisA228591_conjecture_R1
import Mathlib

-- Credit: @Falcury
/-!
# Coupling the two unbalanced windows by one recurrence

At a regular order d fit the unique scaled orthogonal polynomial c for
the unshifted odd-composite moments. Test two scalars, its next discrepancy
and its constant term. Either may vanish if c(1) vanishes as well.

For a requested size k use the last regular d ≤ k. A triangular argument
forces c to fit all k starting positions, even through a long singular gap.
If c(1) = 0, the constant sequence satisfies the recurrence, so the first d
columns interpolate a nonzero constant through index k. This rules out both
types of unbalanced relation. Otherwise d = k and c(0) is nonzero, so a
shifted relation extends backwards and regularity finishes the proof.
-/
namespace OMA.R_OeisA228591_conjecture_R1_H2_R2

open Matrix Finset

/-- At a regular order only, a zero next discrepancy forces c(1) = 0. -/
def H1 : Prop :=
  let f (t : ℕ) : ℤ := if Nat.Prime (2*(t+1)+1) then 0 else 1
  ∀ d ≥ 8, (Matrix.of fun i j : Fin d => f (i.val+j.val)).det ≠ 0 →
    ∀ c : Fin (d+1) → ℤ, c (Fin.last d) ≠ 0 →
      (∀ i < d, ∑ j, c j * f (i+j.val) = 0) →
      (∑ j, c j * f (d+j.val)) = 0 → ∑ j, c j = 0

/-- At a regular order only, a root at zero forces a root at one. -/
def H2 : Prop :=
  let f (t : ℕ) : ℤ := if Nat.Prime (2*(t+1)+1) then 0 else 1
  ∀ d ≥ 8, (Matrix.of fun i j : Fin d => f (i.val+j.val)).det ≠ 0 →
    ∀ c : Fin (d+1) → ℤ, c (Fin.last d) ≠ 0 →
      (∀ i < d, ∑ j, c j * f (i+j.val) = 0) →
      c 0 = 0 → ∑ j, c j = 0

theorem initial :
    let f (t : ℕ) : ℤ := if Nat.Prime (2*(t+1)+1) then 0 else 1
    (Matrix.of fun i j : Fin 8 => f (i.val+j.val)).det ≠ 0 := by
  intro f h
  obtain ⟨b,hb,hk⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h
  have row (i : Fin 8) : ∑ j : Fin 8, f (i.val+j.val) * b j = 0 := congrFun hk i
  have r0 := row 0
  have r1 := row 1
  have r2 := row 2
  have r3 := row 3
  have r4 := row 4
  have r5 := row 5
  have r6 := row 6
  have r7 := row 7
  norm_num [Fin.sum_univ_succ, f] at r0 r1 r2 r3 r4 r5 r6 r7
  change b 3 + b 6 = 0 at r0
  change b 2 + b 5 = 0 at r1
  change b 1 + (b 4 + b 7) = 0 at r2
  change b 0 + (b 3 + b 6) = 0 at r3
  change b 2 + (b 5 + b 7) = 0 at r4
  change b 1 + (b 4 + (b 6 + b 7)) = 0 at r5
  change b 0 + (b 3 + (b 5 + b 6)) = 0 at r6
  change b 2 + (b 4 + b 5) = 0 at r7
  apply hb
  funext i
  fin_cases i <;> simp <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10362ba2cd65363e49f7c40cb51e2937c2b1b191/reductions/OeisA228591.conjecture.R1.lean#L212-L296 (via LTS Wiki)
-- Adapt the parent's fit and recover (from OeisA24356.conjecture.R1.H2.R1)
-- to integer coefficients and stop at the last regular order before k.
theorem fit_through (f : ℕ → ℤ) (k : ℕ) (hk : 8 ≤ k)
    (start : (Matrix.of fun i j : Fin 8 => f (i.val+j.val)).det ≠ 0) :
    ∃ d : ℕ, 8 ≤ d ∧ d ≤ k ∧ (Matrix.of fun i j : Fin d => f (i.val+j.val)).det ≠ 0 ∧
      ∃ c : Fin (d+1) → ℤ, c (Fin.last d) ≠ 0 ∧ ∀ i < k, ∑ j, c j * f (i+j.val) = 0 := by
  classical
  let hankel (f : ℕ → ℤ) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
    Matrix.of fun i j => f (i.val + j.val)
  let residual {d : ℕ} (f : ℕ → ℤ) (c : Fin (d + 1) → ℤ) (i : ℕ) : ℤ :=
    ∑ k, c k * f (i + k.val)
  /- The adjugate fits a recurrence over the integers to the first d rows. -/
  have fit (f : ℕ → ℤ) (d : ℕ) :
      ∃ c : Fin (d + 1) → ℤ, c (Fin.last d) = (hankel f d).det ∧
        ∀ i < d, residual f c i = 0 := by
    let A := hankel f d
    let b (i : Fin d) := f (i.val + d)
    let v := A.adjugate *ᵥ b
    let c : Fin (d + 1) → ℤ := Fin.lastCases A.det (fun i => -v i)
    refine ⟨c, by simp [c, A], ?_⟩
    intro i hi
    have h := congrFun (show A *ᵥ v = A.det • b by
      rw [show v = A.adjugate *ᵥ b from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec]) (⟨i, hi⟩ : Fin d)
    change (∑ j : Fin d, f (i + j.val) * v j) = A.det * f (i + d) at h
    simp only [residual, Fin.sum_univ_castSucc, c, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.val_last, Fin.val_castSucc, neg_mul, Finset.sum_neg_distrib]
    rw [← h]
    simp [mul_comm]

  /- If the first failed window starts at d + r−1, order d + r is a
  nonsingular leading Hankel minor. Reverse the transformed final columns
  to expose a triangular block with the discrepancy on its diagonal. -/
  have recover (f : ℕ → ℤ) (d r : ℕ) (c : Fin (d + 1) → ℤ)
      (initial : (hankel f d).det ≠ 0)
      (good : ∀ t < d + r - 1, residual f c t = 0)
      (failure : residual f c (d + r - 1) ≠ 0) : (hankel f (d + r)).det ≠ 0 := by
    classical
    let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
    let A := (hankel f (d + r)).submatrix e e
    let shift (j : Fin r) (k : Fin (d + 1)) : Fin (d + r) := ⟨j.rev.val + k.val, by
      have := j.rev.isLt; have := k.isLt; omega⟩
    let col : Fin d ⊕ Fin r → (Fin d ⊕ Fin r → ℤ) :=
      Sum.elim (fun j => Pi.single (.inl j) 1)
        (fun j => ∑ k, c k • Pi.single (e.symm (shift j k)) (1 : ℤ))
    let T : Matrix (Fin d ⊕ Fin r) (Fin d ⊕ Fin r) ℤ := Matrix.of fun i j => col j i
    have left (i) (j : Fin d) : (A * T) i (.inl j) = A i (.inl j) := by
      change (A *ᵥ Pi.single (.inl j) 1) i = _
      rw [Matrix.mulVec_single_one]; rfl
    have right (i) (j : Fin r) : (A * T) i (.inr j) = residual f c ((e i).val + j.rev.val) := by
      change (A *ᵥ ∑ k, c k • Pi.single (e.symm (shift j k)) (1 : ℤ)) i = _
      rw [Matrix.mulVec_sum]
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro k _
      rw [Matrix.mulVec_smul A (c k), Matrix.mulVec_single_one]
      change c k * f ((e i).val + (e (e.symm (shift j k))).val) = _
      simp [shift, Nat.add_assoc]
    let D : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j => residual f c (d + i.val + j.rev.val)
    let C : Matrix (Fin r) (Fin d) ℤ := Matrix.of fun i j => f (d + i.val + j.val)
    have eq : A * T = Matrix.fromBlocks (hankel f d) 0 C D := by
      ext i j
      cases i with
      | inl i =>
        cases j with
        | inl j => simpa [A, e, hankel] using left (.inl i) j
        | inr j =>
          rw [right]
          apply good
          change i.val + j.rev.val < d + r - 1
          have := i.isLt; have := j.rev.isLt; omega
      | inr i =>
        cases j with
        | inl j => simpa [A, C, e, hankel] using left (.inr i) j
        | inr j => exact right (.inr i) j
    have triangular : D.IsLowerTriangular := by
      intro i j h
      apply good
      change d + i.val + (r - (j.val + 1)) < d + r - 1
      change i.val < j.val at h
      have := j.isLt; omega
    have nonzero : D.det ≠ 0 := by
      rw [Matrix.det_of_isLowerTriangular D triangular]
      apply Finset.prod_ne_zero_iff.mpr
      intro i _
      change residual f c (d + i.val + (r - (i.val + 1))) ≠ 0
      rwa [show d + i.val + (r - (i.val + 1)) = d + r - 1 by have := i.isLt; omega]
    intro zero
    have zz : (A * T).det = 0 := by
      rw [Matrix.det_mul, show A.det = _ from Matrix.det_submatrix_equiv_self e _, zero, zero_mul]
    rw [eq, Matrix.det_fromBlocks_zero₁₂] at zz
    exact (mul_ne_zero initial nonzero) zz

  let good := (range (k+1)).filter fun n => (hankel f n).det ≠ 0
  have h8 : 8 ∈ good := mem_filter.mpr ⟨mem_range.mpr (by omega),start⟩
  let d := good.max' ⟨8,h8⟩
  have hd : 8 ≤ d := le_max' good _ h8
  have hd' : d ∈ good := max'_mem _ _
  obtain ⟨le,reg⟩ := mem_filter.mp hd'
  have dk : d ≤ k := Nat.le_of_lt_succ (mem_range.mp le)
  obtain ⟨c,last,first⟩ := fit f d
  refine ⟨d,hd,dk,reg,c,last.symm ▸ reg,?_⟩
  intro i hi
  by_contra fail
  have bad : ∃ t, residual f c t ≠ 0 := ⟨i,fail⟩
  let t := Nat.find bad
  have ht : t ≤ i := Nat.find_min' bad fail
  have err : residual f c t ≠ 0 := Nat.find_spec bad
  have dt : d ≤ t := le_of_not_gt (fun h => err (first t h))
  have before (j : ℕ) (lt : j < t) : residual f c j = 0 :=
    not_not.mp (Nat.find_min bad lt)
  have he : d + (t+1-d) = t+1 := by omega
  have hn := recover f d (t+1-d) c reg (by simpa only [he,Nat.add_sub_cancel] using before)
    (by simpa only [he,Nat.add_sub_cancel] using err)
  rw [he] at hn
  have hm : t+1 ∈ good := mem_filter.mpr ⟨mem_range.mpr (by omega),hn⟩
  have : t+1 ≤ d := le_max' good _ hm
  omega

/-- Exchange two moment combinations at any offset. -/
theorem pair_rows {d k : ℕ} (f : ℕ → ℤ) (t : ℕ) (u : Fin d → ℤ) (v : Fin k → ℤ) :
    (∑ i, u i * ∑ j, v j * f (t+i.val+j.val)) =
    ∑ j, v j * ∑ i, u i * f (t+j.val+i.val) := by
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro i _
  rw [show t+i.val+j.val = t+j.val+i.val by omega]
  ring

/-- A fitted recurrence vanishing at one gives a scaled constant interpolant,
including the extra endpoint needed by the shifted Hankel matrix. -/
theorem interpolate {k d : ℕ} (f : ℕ → ℤ)
    (reg : (Matrix.of fun i j : Fin d => f (i.val+j.val)).det ≠ 0)
    (c : Fin (d+1) → ℤ) (last : c (Fin.last d) ≠ 0)
    (fits : ∀ i < k, ∑ j, c j * f (i+j.val) = 0)
    (vanish : ∑ j, c j = 0) :
    ∃ (v : Fin d → ℤ) (a : ℤ), a ≠ 0 ∧ ∀ i ≤ k, ∑ j, v j * f (i+j.val) = a := by
  let A := Matrix.of fun i j : Fin d => f (i.val+j.val)
  let e : Fin d → ℤ := fun _ => 1
  let v := A.adjugate *ᵥ e
  let g (i : ℕ) := ∑ j, v j * f (i+j.val)
  have he : A *ᵥ v = A.det • e := by
    rw [show v = A.adjugate *ᵥ e from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
        Matrix.smul_mulVec, Matrix.one_mulVec]
  have init (i : ℕ) (hi : i < d) : g i = A.det := by
    have h := congrFun he (⟨i,hi⟩ : Fin d)
    change (∑ j, f (i+j.val) * v j) = A.det * 1 at h
    simpa [g,mul_comm] using h
  refine ⟨v,A.det,reg,?_⟩
  intro i hi
  change g i = A.det
  induction i using Nat.strong_induction_on with
  | h i ih =>
    by_cases small : i < d
    · exact init i small
    let t := i-d
    have ti : t+d = i := by dsimp [t]; omega
    have step : ∑ j, c j * g (t+j.val) = 0 := by
      unfold g
      rw [pair_rows]
      apply Finset.sum_eq_zero
      intro j _
      rw [fits _ (by have := j.isLt; omega),mul_zero]
    have same : ∑ j, c j * A.det = 0 := by rw [← Finset.sum_mul, vanish, zero_mul]
    rw [Fin.sum_univ_castSucc] at step same
    have prior (j : Fin d) : g (t+j.castSucc.val) = A.det :=
      ih _ (by simp only [Fin.val_castSucc]; omega) (by simp only [Fin.val_castSucc]; omega)
    simp_rw [prior, Fin.val_last, ti] at step
    exact mul_left_cancel₀ last (add_left_cancel (step.trans same.symm))

theorem main : H1 → H2 → OMA.R_OeisA228591_conjecture_R1.H2 := by
  intro next root s k hs hk b mass rows
  let f (t : ℕ) : ℤ := if Nat.Prime (2*(t+1)+1) then 0 else 1
  let w (i : ℕ) := ∑ j, b j * f (i+j.val)
  simp only [mem_insert, mem_singleton] at hs
  have zero (i : ℕ) (hi : i < k) : w (s-1+i) = 0 := by
    have he : (∑ j, if Nat.Prime (2*(i+j.val+s)+1) then b j else 0) +
        w (s-1+i) = ∑ j, b j := by
      unfold w
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [f, show s-1+i+j.val+1 = i+j.val+s by omega]
      split <;> simp
    rw [rows i hi] at he
    exact add_left_cancel (he.trans (add_zero _).symm)
  obtain ⟨d,hd,dk,reg,c,last,fits⟩ := fit_through f k hk initial
  have first (i : ℕ) (hi : i < d) : ∑ j, c j * f (i+j.val) = 0 := fits i (by omega)
  exfalso
  by_cases vanish : ∑ j, c j = 0
  · obtain ⟨v,a,ha,flat⟩ := interpolate f reg c last fits vanish
    have key := pair_rows f (s-1) v b
    change (∑ i, v i * w (s-1+i.val)) = _ at key
    have l (i : Fin d) : w (s-1+i.val) = 0 := zero _ (by omega)
    have r (j : Fin k) : ∑ i, v i * f (s-1+j.val+i.val) = a := flat _ (by omega)
    simp_rw [l,mul_zero,r] at key
    rw [Finset.sum_const_zero, ← Finset.sum_mul] at key
    exact (mul_ne_zero mass ha) key.symm
  have eq : d = k := by
    by_contra ne
    exact vanish (next d hd reg c last first (fits d (by omega)))
  subst d
  have nz : c 0 ≠ 0 := fun h => vanish (root k hd reg c last first h)
  have unshifted (i : Fin k) : w i.val = 0 := by
    rcases hs with rfl | rfl
    · simpa using zero i.val i.isLt
    have tail (j : Fin k) : w j.succ.val = 0 := by
      simpa [Nat.add_comm] using zero j.val j.isLt
    by_cases pos : i.val = 0
    · have cross : ∑ j, c j * w j.val = 0 := by
        have h := pair_rows f 0 c b
        simp only [zero_add] at h
        unfold w
        rw [h]
        apply Finset.sum_eq_zero
        intro j _
        rw [fits _ j.isLt,mul_zero]
      rw [Fin.sum_univ_succ] at cross
      simp_rw [tail,mul_zero] at cross
      simp only [Fin.val_zero, Finset.sum_const_zero,add_zero] at cross
      rw [pos]
      exact (mul_eq_zero.mp cross).resolve_left nz
    · have h := zero (i.val-1) (by omega)
      rwa [show 2-1+(i.val-1) = i.val by omega] at h
  have hb : b = 0 := by
    apply Matrix.eq_zero_of_mulVec_eq_zero reg
    funext i
    change (∑ j, f (i.val+j.val) * b j) = 0
    simpa [w,mul_comm] using unshifted i
  exact mass (by simp [hb])

end OMA.R_OeisA228591_conjecture_R1_H2_R2
