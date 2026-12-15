import OMAReductions.R_mo_401719_R1
import Mathlib

/-! Rational powers and density of generators of a fixed simple field. -/

-- Reduction mo-401719.R1.H2.R1 of step mo-401719.R1.H2
-- Credit: @Falcury

namespace OMA.R_mo_401719_R1_H2_R1

open IntermediateField Real
open scoped IntermediateField.algebraAdjoinAdjoin

-- The real rational-base case of Gelfond-Schneider (see also the proof
-- of ColossallyAbundantNumber.alaoglu_erdos_prime_powers_rational_conjecture.R1.H1.R1.H1).
def H1 : Prop :=
  ∀ t z : ℝ, 0 < z → Irrational t → IsAlgebraic ℚ t →
    ¬ Irrational (Real.exp z) → Irrational (Real.exp (t*z))

-- Just one open rectangle, depending on the field. The first coordinate
-- is the logarithm of the base. Both coordinates may be restricted to (0,1).
def H2 : Prop :=
  ∀ t : ℝ, Transcendental ℚ t →
    IsAlgebraic (↥(IntermediateField.adjoin ℚ ({t} : Set ℝ))) (Real.exp 1) →
    ∃ a b c d : ℝ, 0 < a ∧ a < b ∧ b < 1 ∧ 0 < c ∧ c < d ∧ d < 1 ∧
      ∀ z ∈ Set.Ioo a b, ∀ s ∈ Set.Ioo c d,
        IntermediateField.adjoin ℚ ({s} : Set ℝ) = IntermediateField.adjoin ℚ ({t} : Set ℝ) →
        Irrational (Real.exp z) ∨ Irrational (Real.exp (s*z))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30773b93d728e710f61444eab157900a0a71f290/reductions/PartitionParity.ono_swaminathan.quadratic.R2.H2.R1.lean#L869-L886 (via LTS Wiki)
private theorem exchange {K L : Type*} [Field K] [Field L] [Algebra K L] {x y : L}
    (hx : ¬ IsAlgebraic K x) (h : IsAlgebraic (IntermediateField.adjoin K {y}) x) :
    IsAlgebraic (IntermediateField.adjoin K {x}) y := by
  let M := AlgebraicIndependent.matroid K L
  have hnot : x ∉ M.closure ∅ := by
    change x ∉ (AlgebraicIndependent.matroid K L).closure ∅
    rw [AlgebraicIndependent.matroid_closure_eq, SetLike.mem_coe,
      Subalgebra.mem_algebraicClosure, Algebra.adjoin_empty,
      Subalgebra.isAlgebraic_bot_iff (FaithfulSMul.algebraMap_injective K L)]
    exact hx
  have hmem : x ∈ M.closure (insert y ∅) := by
    simpa [M, AlgebraicIndependent.matroid_closure_eq, Subalgebra.mem_algebraicClosure] using
      (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K {y})
        (IntermediateField.adjoin K {y}) L).mpr h
  have hy := Matroid.mem_closure_insert hnot hmem
  exact (IsFractionRing.isAlgebraic_iff (Algebra.adjoin K {x})
    (IntermediateField.adjoin K {x}) L).mp (by
      simpa [M, AlgebraicIndependent.matroid_closure_eq, Subalgebra.mem_algebraicClosure] using hy)

-- The odd coset guarantees that the coefficient of t is nonzero,
-- including for intervals that contain integers.
lemma odd_affine {t a b : ℝ} (ht : Irrational t) (hab : a < b) :
    ∃ m n : ℤ, m ≠ 0 ∧ (m : ℝ)*t + n ∈ Set.Ioo a b := by
  have dense : Dense (AddSubgroup.closure ({t,1} : Set ℝ) : Set ℝ) :=
    dense_addSubgroupClosure_pair_iff.mpr (by simpa using ht)
  obtain ⟨z,hz,hlo,hhi⟩ := dense.exists_between
    (by linarith : (a-t)/2 < (b-t)/2)
  obtain ⟨m,n,rfl⟩ := AddSubgroup.mem_closure_pair.mp hz
  simp only [zsmul_eq_mul, mul_one] at hlo hhi
  refine ⟨2*m+1, 2*n, by omega, ?_⟩
  constructor <;> push_cast <;> linarith

lemma exp_zpow {x : ℝ} (hx : ¬ Irrational (Real.exp x)) (m : ℤ) :
    ∃ q : ℚ, (q : ℝ) = Real.exp ((m : ℝ)*x) := by
  obtain ⟨q,hq⟩ := not_not.mp hx
  refine ⟨q^m, ?_⟩
  rw [Rat.cast_zpow, hq, ← Real.exp_log (zpow_pos (Real.exp_pos x) m), Real.log_zpow,
    Real.log_exp]

lemma affine {t z a b : ℝ} (ht : Irrational t) (hz : ¬ Irrational (Real.exp z))
    (htz : ¬ Irrational (Real.exp (t*z))) (hab : a < b) :
    ∃ u ∈ Set.Ioo a b, Irrational u ∧ ℚ⟮u⟯ = ℚ⟮t⟯ ∧ ¬ Irrational (Real.exp (u*z)) := by
  obtain ⟨m,n,hm,hu⟩ := odd_affine ht hab
  refine ⟨_,hu,(ht.intCast_mul hm).add_intCast n, ?_, ?_⟩
  · apply le_antisymm
    · exact adjoin_simple_le_iff.mpr ((ℚ⟮t⟯).add_mem
        ((ℚ⟮t⟯).mul_mem ((ℚ⟮t⟯).intCast_mem m) (mem_adjoin_simple_self ℚ t))
        ((ℚ⟮t⟯).intCast_mem n))
    · let F := ℚ⟮(m : ℝ)*t+n⟯
      have h := F.div_mem (F.sub_mem (mem_adjoin_simple_self ℚ ((m : ℝ)*t+n))
        (F.intCast_mem n)) (F.intCast_mem m)
      rw [add_sub_cancel_right, mul_div_cancel_left₀ _ (by exact_mod_cast hm : (m : ℝ) ≠ 0)] at h
      exact adjoin_simple_le_iff.mpr h
  · obtain ⟨p,hp⟩ := exp_zpow htz m
    obtain ⟨q,hq⟩ := exp_zpow hz n
    intro bad
    apply bad
    refine ⟨p*q, ?_⟩
    rw [Rat.cast_mul, hp, hq, ← Real.exp_add]
    congr 1
    ring

-- A single example fills every rectangle. First move the base and invert
-- the exponent to recover the original base, then move the exponent.
lemma rectangle {t z : ℝ} (ht : Irrational t) (hz : 0 < z)
    (hy : ¬ Irrational (Real.exp z)) (hx : ¬ Irrational (Real.exp (t*z)))
    {a b c d : ℝ} (ha : 0 < a) (hab : a < b) (hcd : c < d) :
    ∃ w ∈ Set.Ioo a b, ∃ s ∈ Set.Ioo c d, ℚ⟮s⟯ = ℚ⟮t⟯ ∧
      ¬ Irrational (Real.exp w) ∧ ¬ Irrational (Real.exp (s*w)) := by
  obtain ⟨u,hu,iu,fu,ru⟩ := affine ht hy hx (div_lt_div_of_pos_right hab hz)
  have hw : u*z ∈ Set.Ioo a b := ⟨(div_lt_iff₀ hz).mp hu.1, (lt_div_iff₀ hz).mp hu.2⟩
  have up : u ≠ 0 := by
    intro h
    have := hw.1
    rw [h, zero_mul] at this
    exact ha.not_gt this
  have inv : ¬ Irrational (Real.exp (u⁻¹*(u*z))) := by rwa [inv_mul_cancel_left₀ up]
  obtain ⟨s,hs,_,fs,rs⟩ := affine iu.inv ru inv hcd
  have eq : ℚ⟮u⁻¹⟯ = ℚ⟮u⟯ := by
    apply le_antisymm
    · exact adjoin_simple_le_iff.mpr ((ℚ⟮u⟯).inv_mem (mem_adjoin_simple_self ℚ u))
    · apply adjoin_simple_le_iff.mpr
      simpa only [inv_inv] using (ℚ⟮u⁻¹⟯).inv_mem (mem_adjoin_simple_self ℚ u⁻¹)
  exact ⟨_,hw,_,hs,fs.trans (eq.trans fu),ru,rs⟩

theorem main : H1 → H2 → OMA.R_mo_401719_R1.H2 := by
  intro gs gap x y hx hxy ind
  have xp : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by linarith)
  have yp : (1 : ℝ) < y := by exact_mod_cast hx.trans hxy
  let z := Real.log (y : ℝ)
  let t := Real.log (x : ℝ) / z
  have hz : 0 < z := Real.log_pos yp
  have rel : t*z = Real.log (x : ℝ) := div_mul_cancel₀ _ hz.ne'
  have hy : ¬ Irrational (Real.exp z) := fun h =>
    h ⟨y,(Real.exp_log (by linarith : (0 : ℝ) < y)).symm⟩
  have htx : ¬ Irrational (Real.exp (t*z)) := by
    rw [rel, Real.exp_log xp]
    exact fun h => h ⟨x,rfl⟩
  have irr : Irrational t := by
    rintro ⟨q,hq⟩
    have h := (Fintype.linearIndependent_iff.mp ind) ![0,1,-q] (by
      rw [Fin.sum_univ_three]
      change (0 : ℚ) • (1 : ℝ) + (1 : ℚ) • Real.log (x : ℝ) + (-q) • z = 0
      rw [zero_smul, one_smul, Rat.smul_def, Rat.cast_neg]
      rw [hq, neg_mul, rel]
      ring) 1
    simp at h
  have tr : Transcendental ℚ t := fun alg => htx (gs t z hz irr alg hy)
  intro alg
  obtain ⟨a,b,c,d,ha,hab,_,_,hcd,_,avoid⟩ := gap t tr (exchange tr alg)
  obtain ⟨w,hw,s,hs,eq,hwq,hsq⟩ := rectangle irr hz hy htx ha hab hcd
  exact (avoid w hw s hs eq).elim hwq hsq

end OMA.R_mo_401719_R1_H2_R1
