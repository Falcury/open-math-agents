import OMAReductions.R_oeis_a356490_R1

/-!
# A356490. A test independent of the last entry

For a symmetric Toeplitz matrix with first coefficient 2, write D(n) for
its determinant and A(m), S(m) for the determinants of the antisymmetric
and centered symmetric blocks at order 2m+1. Then

  D(2m+2) = A(m) S(m+1) + S(m) A(m+1).

Compare the linear terms as the two endpoint diagonal entries vary.
No determinants need to be nonzero. Since D(2m+3) = 2 A(m+1) S(m+1),
a value ±2 forces D(2m+2) = ±A(m) ± S(m), which does not use the last
coefficient. The test works for every integral completion of the prefix.
When the previous blocks are coprime the test is also sufficient for
some completion. See PrimeBorder.border, prefix_test and completion.
-/

namespace OMA.R_oeis_a356490_R1_H1_R3
namespace PrimeBorder
open Matrix

lemma perturb {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ)
    (i j : ι) (t : ℤ) :
    (A + single i j t).det = A.det + t * A.adjugate j i := by
  have e : A + single i j t = A.updateRow i (A i + t • Pi.single j (1 : ℤ)) := by
    ext x y
    by_cases h : i = x
    · subst x
      by_cases g : j = y
      · subst y; simp
      simp [g,Ne.symm g]
    simp [h,updateRow_ne (Ne.symm h)]
  rw [e,det_updateRow_add,updateRow_eq_self,det_updateRow_smul,adjugate_apply]

lemma central {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℤ) (i j : ι) :
    (A + single i i 1 + single j j 1).det -
    (A + single i i (-1) + single j j (-1)).det =
    2 * (A.adjugate i i + A.adjugate j j) := by
  have a : (A + single i i 1 + single j j 1).det +
      (A + single i i (-1) + single j j 1).det = 2 * (A + single j j 1).det := by
    rw [add_right_comm A _ (single j j 1),add_right_comm A (single i i (-1)),
      perturb _ i i,perturb _ i i]
    ring
  have b : (A + single i i (-1) + single j j 1).det +
      (A + single i i (-1) + single j j (-1)).det = 2 * (A + single i i (-1)).det := by
    rw [perturb _ j j,perturb _ j j]
    ring
  rw [perturb A] at a b
  linarith

lemma adj_first {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    A.adjugate 0 0 = (A.submatrix Fin.succ Fin.succ).det := by
  simp [adjugate_fin_succ_eq_det_submatrix]

lemma adj_last {m : ℕ} (A : Matrix (Fin (m+1)) (Fin (m+1)) ℤ) :
    A.adjugate (Fin.last m) (Fin.last m) = (A.submatrix Fin.castSucc Fin.castSucc).det := by
  simp only [adjugate_fin_succ_eq_det_submatrix,Fin.val_last,Fin.succAbove_last,
    ← two_mul,pow_mul]
  norm_num

-- Block conjugation and centering by @William7743, following @magnusbjorklof and @nijv.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/reductions/oeis-a356490.R1.H1.R2.lean#L62-L123 (via LTS Wiki)
theorem det_centrosymm_blocks {m : ℕ}
    (A B : Matrix (Fin m) (Fin m) ℤ) (u : Matrix (Fin m) (Fin 1) ℤ)
    (v : Matrix (Fin 1) (Fin m) ℤ) (c : Matrix (Fin 1) (Fin 1) ℤ) :
    (fromBlocks (fromBlocks A u v c) (fromRows B v) (fromCols B u) A).det =
      (A - B).det * (fromBlocks (A + B) u (v + v) c).det := by
  let E := fromCols (1 : Matrix (Fin m) (Fin m) ℤ) (0 : Matrix (Fin m) (Fin 1) ℤ)
  let T := fromBlocks (1 : Matrix (Fin m ⊕ Fin 1) (Fin m ⊕ Fin 1) ℤ) 0 E (1 : Matrix (Fin m) (Fin m) ℤ)
  let M := fromBlocks (fromBlocks A u v c) (fromRows B v) (fromCols B u) A
  let D := fromBlocks (fromBlocks (A + B) u (v + v) c) (fromRows B v) 0 (A - B)
  have h : M * T = T * D := by
    dsimp only [M, T, D]
    rw [fromBlocks_multiply, fromBlocks_multiply, fromBlocks_inj]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [mul_one, one_mul]
      apply Matrix.ext
      intro i j
      cases i <;> cases j <;>
        simp [E]
    · simp
    · apply Matrix.ext
      intro i j
      cases j <;>
        simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
          ite_mul, add_comm]
    · apply Matrix.ext
      intro i j
      simp [E, Matrix.mul_apply, Fintype.sum_sum_type, Matrix.one_apply,
        ite_mul]
  have hT : T.det = 1 := by
    simp [T]
  have hd := congrArg Matrix.det h
  rw [det_mul, det_mul, hT, mul_one, one_mul] at hd
  change M.det = _
  rw [hd]
  simp [D, mul_comm]


theorem centered_det (m : ℕ) (A : Matrix (Fin m) (Fin m) ℤ)
    (u : Matrix (Fin m) (Fin 1) ℤ) :
    (fromBlocks A u (uᵀ + uᵀ) (fun _ _ => (2 : ℤ))).det =
      2 * (A - u * uᵀ).det := by
  let c : Matrix (Fin 1) (Fin 1) ℤ := 1 + 1
  have hc : c = fun _ _ => (2 : ℤ) := by
    ext i j
    have hij : i = j := Subsingleton.elim _ _
    subst j
    simp [c, Matrix.add_apply]
  have h :
      fromBlocks (1 : Matrix (Fin m) (Fin m) ℤ) 0 0 c *
        fromBlocks A u uᵀ (1 : Matrix (Fin 1) (Fin 1) ℤ) =
      fromBlocks A u (uᵀ + uᵀ) (fun _ _ => (2 : ℤ)) := by
    rw [fromBlocks_multiply]
    simp [c, Matrix.add_mul, ← hc]
  rw [← h, det_mul, det_fromBlocks_zero₂₁, det_one, one_mul, det_fromBlocks_one₂₂]
  rw [Matrix.det_fin_one]
  simp [hc]



private def toe (a : ℕ → ℤ) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  of fun i j => a ((i : ℤ) - j).natAbs

private def hank (a : ℕ → ℤ) (m : ℕ) : Matrix (Fin m) (Fin m) ℤ :=
  of fun i j => a (2*m-i.val-j.val)

private def side (a : ℕ → ℤ) (m : ℕ) : Matrix (Fin m) (Fin 1) ℤ :=
  of fun i _ => a (m-i.val)

private def minus (a : ℕ → ℤ) (m : ℕ) := toe a m - hank a m
private def plus (a : ℕ → ℤ) (m : ℕ) := toe a m + hank a m - side a m * (side a m)ᵀ

lemma toe_inner (a : ℕ → ℤ) (m : ℕ) :
    (toe a (m+1)).submatrix Fin.succ Fin.succ = toe a m := by
  ext i j
  simp [toe]

lemma minus_inner (a : ℕ → ℤ) (m : ℕ) :
    (minus a (m+1)).submatrix Fin.succ Fin.succ = minus a m := by
  have hh (i j : Fin m) : 2*(m+1)-(i.val+1)-(j.val+1) = 2*m-i.val-j.val := by omega
  ext i j
  simp [minus,toe,hank,hh]

lemma plus_inner (a : ℕ → ℤ) (m : ℕ) :
    (plus a (m+1)).submatrix Fin.succ Fin.succ = plus a m := by
  have hh (i j : Fin m) : 2*(m+1)-(i.val+1)-(j.val+1) = 2*m-i.val-j.val := by omega
  ext i j
  simp [plus,toe,hank,side,mul_apply,hh]

lemma central_toe (a : ℕ → ℤ) (m : ℕ) :
    let A := toe a (m+1)
    (A + single 0 0 1 + single (Fin.last m) (Fin.last m) 1).det -
    (A + single 0 0 (-1) + single (Fin.last m) (Fin.last m) (-1)).det =
    4 * (toe a m).det := by
  have l : (toe a (m+1)).submatrix Fin.castSucc Fin.castSucc = toe a m := by
    ext; simp [toe]
  dsimp only
  rw [central,adj_first,adj_last,l,toe_inner]
  ring


-- The reindexing follows @William7743, loc. cit., lines 23–55.
-- Here the entries are arbitrary and both endpoint diagonals can vary.
set_option maxHeartbeats 1300000 in
lemma reflect (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ) [NeZero m] (t : ℤ) :
    let A := toe a (2*m+1)
    let z := Fin.last (2*m)
    (A + single 0 0 t + single z z t).det =
      2 * (minus a m + single 0 0 t).det * (plus a m + single 0 0 t).det := by
  let e : (Fin m ⊕ Fin 1) ⊕ Fin m ≃ Fin (2*m+1) :=
    ((Equiv.sumCongr finSumFinEquiv Fin.revPerm).trans finSumFinEquiv).trans
      (finCongr (by omega))
  have left (i : Fin m) : (e (.inl (.inl i)) : ℕ) = i := rfl
  have center (i : Fin 1) : (e (.inl (.inr i)) : ℕ) = m := by
    change m + (i : ℕ) = m
    omega
  have right (i : Fin m) : (e (.inr i) : ℕ) = 2*m - (i : ℕ) := by
    change m + 1 + (m - ((i : ℕ) + 1)) = _
    omega
  have ez : e (.inl (.inl 0)) = 0 := Fin.ext (by rw [left]; rfl)
  have el : e (.inr 0) = Fin.last (2*m) := Fin.ext (by simp [right])
  let D := toe a m + single 0 0 t
  let B := hank a m
  let u := side a m
  dsimp only
  calc
    _ = (fromBlocks (fromBlocks D u uᵀ (fun _ _ => 2))
          (fromRows B uᵀ) (fromCols B u) D).det := by
      rw [← det_submatrix_equiv_self e]
      congr 1
      ext i j
      simp only [submatrix_apply,Matrix.add_apply,single_apply,← ez,← el,Equiv.apply_eq_iff_eq]
      rcases i with (i | i) | i <;> rcases j with (j | j) | j <;>
        simp [D,B,u,fromBlocks,fromRows,fromCols,Sum.elim,toe,hank,side,left,center,right,
          single_apply,ha]
      all_goals
        first | omega | (congr 1; omega)
    _ = _ := by
      rw [det_centrosymm_blocks D B u uᵀ (fun _ _ => (2 : ℤ)),centered_det m (D+B) u]
      have h : D - B = minus a m + single 0 0 t := by unfold D B minus; abel
      have g : D + B - u * uᵀ = plus a m + single 0 0 t := by unfold D B u plus; abel
      rw [h,g]; ring


lemma reflection (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ) [NeZero m] :
    (toe a (2*m+1)).det = 2 * (minus a m).det * (plus a m).det := by
  simpa using reflect a ha m 0

/-- The determinant one order down, in terms of consecutive reflection blocks. -/
theorem border (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ) :
    (toe a (2*(m+1))).det =
      (minus a m).det * (plus a (m+1)).det + (plus a m).det * (minus a (m+1)).det := by
  have h := central_toe a (2*(m+1))
  dsimp only at h
  have r (t : ℤ) := reflect a ha (m+1) t
  dsimp only at r
  rw [r 1, r (-1)] at h
  simp only [perturb,adj_first,minus_inner,plus_inner] at h
  linarith only [h]

theorem obstruction (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ)
    (tiny : (toe a (2*(m+1)+1)).det.natAbs = 2) :
    (toe a (2*(m+1))).det.natAbs = ((minus a m).det + (plus a m).det).natAbs ∨
    (toe a (2*(m+1))).det.natAbs = ((minus a m).det - (plus a m).det).natAbs := by
  rw [reflection a ha,Int.natAbs_mul,Int.natAbs_mul] at tiny
  have eq : (minus a (m+1)).det.natAbs * (plus a (m+1)).det.natAbs = 1 := by
    rw [mul_assoc,show (2:ℤ).natAbs = 2 from rfl] at tiny
    omega
  have u' := Nat.eq_one_of_mul_eq_one_left eq
  have v' := Nat.eq_one_of_mul_eq_one_right eq
  have u : (minus a (m+1)).det = 1 ∨ (minus a (m+1)).det = -1 := by omega
  have v : (plus a (m+1)).det = 1 ∨ (plus a (m+1)).det = -1 := by omega
  rw [border a ha]
  rcases u with h|h <;> rcases v with g|g <;> simp only [h,g,mul_one,mul_neg]
  · exact Or.inl trivial
  · right
    rw [← Int.natAbs_neg ((minus a m).det - (plus a m).det)]
    congr 1; ring
  · right
    rw [sub_eq_add_neg]
  left
  rw [← Int.natAbs_neg ((minus a m).det + (plus a m).det)]
  congr 1; ring


private def changeEnd (a : ℕ → ℤ) (m : ℕ) (t : ℤ) (i : ℕ) :=
  if i = 2*(m+1) then a i + t else a i

lemma change_zero (a : ℕ → ℤ) (m : ℕ) (t : ℤ) :
    changeEnd a m t 0 = a 0 := if_neg (by omega)

lemma change_toe (a : ℕ → ℤ) (m : ℕ) (t : ℤ) :
    toe (changeEnd a m t) (m+1) = toe a (m+1) := by
  ext i j
  exact if_neg (by omega : ((i : ℤ) - j).natAbs ≠ 2*(m+1))

lemma change_side (a : ℕ → ℤ) (m : ℕ) (t : ℤ) :
    side (changeEnd a m t) (m+1) = side a (m+1) := by
  ext i j
  exact if_neg (by omega : m+1-i.val ≠ 2*(m+1))

lemma change_hank (a : ℕ → ℤ) (m : ℕ) (t : ℤ) :
    hank (changeEnd a m t) (m+1) = hank a (m+1) + single 0 0 t := by
  ext i j
  have eq : 2*(m+1)-i.val-j.val = 2*(m+1) ↔ 0 = i ∧ 0 = j := by
    rw [Fin.ext_iff,Fin.ext_iff]
    simp only [Fin.val_zero]
    omega
  simp only [Matrix.add_apply,single_apply,hank,of_apply,changeEnd,eq]
  split <;> simp

/-- The determinant as a polynomial of degree at most two in the change to
the final Toeplitz coefficient. No invertibility conditions. -/
theorem corner (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ) (t : ℤ) :
    (toe (changeEnd a m t) (2*(m+1)+1)).det =
      2 * ((minus a (m+1)).det - t * (minus a m).det) *
        ((plus a (m+1)).det + t * (plus a m).det) := by
  have h : minus (changeEnd a m t) (m+1) = minus a (m+1) + single 0 0 (-t) := by
    unfold minus
    rw [change_toe,change_hank,← single_neg]; abel
  have g : plus (changeEnd a m t) (m+1) = plus a (m+1) + single 0 0 t := by
    unfold plus
    rw [change_toe,change_hank,change_side]; abel
  rw [reflection _ ((change_zero a m t).trans ha),h,g,perturb,perturb,adj_first,adj_first,
    minus_inner,plus_inner]
  ring


/-- A converse: for coprime preceding blocks the signed sum test detects
exactly when *some* integral value in the final two corners gives a prescribed
pair of block determinants. -/
theorem prescribe (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ)
    (cop : IsCoprime (minus a m).det (plus a m).det) (r s : ℤ) :
    (∃ t : ℤ, (minus a (m+1)).det - t * (minus a m).det = r ∧
        (plus a (m+1)).det + t * (plus a m).det = s) ↔
    (toe a (2*(m+1))).det = (minus a m).det * s + (plus a m).det * r := by
  rw [border a ha]
  constructor
  · rintro ⟨t,rfl,rfl⟩
    ring
  intro h
  obtain ⟨x,y,hxy⟩ := cop
  refine ⟨x*((minus a (m+1)).det-r) - y*((plus a (m+1)).det-s),?_,?_⟩
  · linear_combination y*h - ((minus a (m+1)).det-r)*hxy
  · linear_combination x*h - ((plus a (m+1)).det-s)*hxy

theorem completion (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ)
    (cop : IsCoprime (minus a m).det (plus a m).det) :
    (∃ t : ℤ, (toe (changeEnd a m t) (2*(m+1)+1)).det.natAbs = 2) ↔
    ∃ r s : ℤ, r.natAbs = 1 ∧ s.natAbs = 1 ∧
      (toe a (2*(m+1))).det = (minus a m).det*s + (plus a m).det*r := by
  constructor
  · rintro ⟨t,ht⟩
    rw [corner a ha,Int.natAbs_mul,Int.natAbs_mul,mul_assoc,show (2:ℤ).natAbs = 2 from rfl] at ht
    let r := (minus a (m+1)).det - t * (minus a m).det
    let s := (plus a (m+1)).det + t * (plus a m).det
    have e : r.natAbs*s.natAbs = 1 := by unfold r s; omega
    exact ⟨r,s,Nat.eq_one_of_mul_eq_one_right e,Nat.eq_one_of_mul_eq_one_left e,
      (prescribe a ha m cop r s).mp ⟨t,rfl,rfl⟩⟩
  rintro ⟨r,s,hr,hs,h⟩
  obtain ⟨t,et,ft⟩ := (prescribe a ha m cop r s).mpr h
  refine ⟨t,?_⟩
  rw [corner a ha,et,ft,Int.natAbs_mul,Int.natAbs_mul,hr,hs]
  norm_num


/-- The test applies to *all* completions of the prefix. -/
theorem prefix_test (a : ℕ → ℤ) (ha : a 0 = 2) (m : ℕ) (t : ℤ)
    (tiny : (toe (changeEnd a m t) (2*(m+1)+1)).det.natAbs = 2) :
    (toe a (2*(m+1))).det.natAbs = ((minus a m).det + (plus a m).det).natAbs ∨
    (toe a (2*(m+1))).det.natAbs = ((minus a m).det - (plus a m).det).natAbs := by
  have h := obstruction _ ((change_zero a m t).trans ha) m tiny
  have t0 : toe (changeEnd a m t) (2*(m+1)) = toe a (2*(m+1)) := by
    ext i j
    exact if_neg (by omega : ((i : ℤ) - j).natAbs ≠ 2*(m+1))
  have t1 : toe (changeEnd a m t) m = toe a m := by
    ext i j
    exact if_neg (by omega : ((i : ℤ) - j).natAbs ≠ 2*(m+1))
  have h1 : hank (changeEnd a m t) m = hank a m := by
    ext i j
    exact if_neg (by omega : 2*m-i.val-j.val ≠ 2*(m+1))
  have s1 : side (changeEnd a m t) m = side a m := by
    ext i j
    exact if_neg (by omega : m-i.val ≠ 2*(m+1))
  simpa only [minus,plus,t0,t1,h1,s1] using h

end PrimeBorder

open OMA.S_oeis_a356490 Matrix

def H1 : Prop := ∀ m : ℕ, Odd m →
  let B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => (Nat.nth Nat.Prime (2*m-i.val-j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ :=
    Matrix.of fun i _ => (Nat.nth Nat.Prime (m-i.val) : ℤ)
  (M (2*(m+1))).det.natAbs ≠ ((M m - B).det + (M m + B - u*uᵀ).det).natAbs

def H2 : Prop := ∀ m : ℕ, Odd m →
  let B : Matrix (Fin m) (Fin m) ℤ :=
    Matrix.of fun i j => (Nat.nth Nat.Prime (2*m-i.val-j.val) : ℤ)
  let u : Matrix (Fin m) (Fin 1) ℤ :=
    Matrix.of fun i _ => (Nat.nth Nat.Prime (m-i.val) : ℤ)
  (M (2*(m+1))).det.natAbs ≠ ((M m - B).det - (M m + B - u*uᵀ).det).natAbs

theorem main : H1 → H2 → OMA.R_oeis_a356490_R1.H1 := by
  intro add sub n hn hmod
  obtain ⟨m,hm,rfl⟩ : ∃ m : ℕ, Odd m ∧ n = 2*(m+1)+1 :=
    ⟨2*(n/4-1)+1,⟨n/4-1,rfl⟩,by omega⟩
  let a := fun i => (Nat.nth Nat.Prime i : ℤ)
  have h : a 0 = 2 := by simp [a]
  intro tiny
  exact (PrimeBorder.obstruction a h m tiny).elim (add m hm) (sub m hm)

end OMA.R_oeis_a356490_R1_H1_R3
