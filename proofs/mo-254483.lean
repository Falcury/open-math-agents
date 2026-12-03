import OMAStatements.S_mo_254483

/-! At q=x and z=1 each residue class is a singleton. The prime terms alone
contribute more than any constant times x along an unbounded sequence. -/

namespace QuasiprimeDiagonal
open Finset Real OMA.S_mo_254483

lemma prime_weight {p : ℕ} (hp : p.Prime) : quasiLambda 1 p = - Real.log p := by
  unfold quasiLambda
  rw [hp.divisors,Finset.filter_insert]
  simp [Finset.filter_singleton,hp.one_lt,ArithmeticFunction.moebius_apply_prime hp]

lemma diagonal_lower (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, (Real.log p)^2 ≤ residueMoment (n+1) (n+1) 1 := by
  let row (r : ℕ) := (∑ j ∈ (Icc 1 (n+1)).filter (fun j => j%(n+1)=r), quasiLambda 1 j)^2
  have eq (p : ℕ) (hp : p ∈ Nat.primesLE n) : row p = (Real.log p)^2 := by
    obtain ⟨le,prime⟩ := Nat.mem_primesLE.mp hp
    have pos := prime.pos
    have singleton : (Icc 1 (n+1)).filter (fun j => j%(n+1)=p) = {p} := by
      ext j
      simp only [mem_filter, mem_Icc, mem_singleton]
      constructor
      · rintro ⟨⟨lo,hi⟩,h⟩
        rcases hi.lt_or_eq with lt | rfl
        · simpa [Nat.mod_eq_of_lt lt] using h
        · simp at h
          omega
      · rintro rfl
        exact ⟨⟨by omega,by omega⟩, Nat.mod_eq_of_lt (by omega)⟩
    simp [row,singleton,prime_weight prime]
  calc
    _ = ∑ p ∈ Nat.primesLE n, row p := sum_congr rfl fun p hp => (eq p hp).symm
    _ ≤ ∑ r ∈ range (n+1), row r := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_mem_primesLE hp))
      · intro i _ _
        exact sq_nonneg _
    _ = _ := rfl

lemma theta_fourth (t : ℕ) (ht : 100 ≤ t) :
    ((t:ℝ)^4)/4 ≤ Chebyshev.theta (t^4 : ℕ) := by
  have hundred : (100:ℝ) ≤ t := by exact_mod_cast ht
  have pt : 0 < (t:ℝ) := by linarith
  have one : 1 ≤ (t:ℝ)^4 := one_le_pow₀ (by linarith : (1:ℝ) ≤ t)
  have sr : Real.sqrt ((t:ℝ)^4) = (t:ℝ)^2 := by
    rw [show (t:ℝ)^4 = ((t:ℝ)^2)^2 by ring, Real.sqrt_sq (sq_nonneg _)]
  have lsmall := Real.log_le_sub_one_of_pos pt
  have lplus : Real.log ((t:ℝ)^4+1) ≤ Real.log 2 + 4*Real.log t := by
    calc
      _ ≤ Real.log (2*(t:ℝ)^4) := Real.log_le_log (by positivity) (by linarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; norm_num
  have low := Chebyshev.theta_ge (t^4)
  push_cast at low ⊢
  rw [sr,Real.log_pow] at low
  have ltwo : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
  have utwo : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have big := mul_nonneg (sub_nonneg.mpr hundred) (show 0 ≤ (t:ℝ)^3 by positivity)
  have h2 := mul_nonneg (sq_nonneg (t:ℝ)) (sub_nonneg.mpr lsmall)
  have h3 := mul_nonneg (show 0 ≤ (t:ℝ)^4 by positivity) (sub_nonneg.mpr ltwo)
  have p3 : 0 ≤ (t:ℝ)^3 := by positivity
  have tcube : (t:ℝ) ≤ (t:ℝ)^3 := by
    have tsq : (1:ℝ) ≤ (t:ℝ)^2 := one_le_pow₀ (by linarith : (1:ℝ) ≤ t)
    nlinarith only [mul_nonneg pt.le (sub_nonneg.mpr tsq)]
  have err1 : Real.log ((t:ℝ)^4+1) ≤ 5*t := by linarith
  have err2 : 2*(t:ℝ)^2*(4*Real.log t) ≤ 8*(t:ℝ)^3 := by
    nlinarith only [h2,sq_nonneg (t:ℝ)]
  have room : 5*(t:ℝ)+8*(t:ℝ)^3 ≤ (t:ℝ)^4/4 := by nlinarith only [big,tcube,p3]
  have half : (t:ℝ)^4/2 ≤ (t:ℝ)^4*Real.log 2 := by nlinarith only [h3]
  norm_num at low
  linarith only [low,err1,err2,room,half]

lemma weighted_tail (B n : ℕ) (Bn : B ≤ n) (L : ℝ) (threshold : Real.exp L ≤ B) :
    L*(Chebyshev.theta n-Chebyshev.theta B) ≤ residueMoment (n+1) (n+1) 1 := by
  let D := Nat.primesLE n \ Nat.primesLE B
  have sub := Nat.primesLE_mono Bn
  have ds : (∑ p ∈ D, Real.log p) = Chebyshev.theta n - Chebyshev.theta B := by
    rw [Chebyshev.theta_eq_sum_primesLE_log,Chebyshev.theta_eq_sum_primesLE_log]
    exact eq_sub_of_add_eq (sum_sdiff sub)
  rw [← ds,mul_sum]
  calc
    _ ≤ ∑ p ∈ D, (Real.log p)^2 := by
      apply sum_le_sum
      intro p hp
      obtain ⟨inn,out⟩ := mem_sdiff.mp hp
      have prime := Nat.prime_of_mem_primesLE inn
      have bp : B < p := by
        by_contra! h
        exact out (Nat.mem_primesLE.mpr ⟨h,prime⟩)
      have pp : (0:ℝ)<p := by exact_mod_cast prime.pos
      have lp : L ≤ Real.log p := (Real.le_log_iff_exp_le pp).mpr
        (threshold.trans (by exact_mod_cast bp.le))
      have pos : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast prime.one_le)
      nlinarith [mul_nonneg pos (sub_nonneg.mpr lp)]
    _ ≤ ∑ p ∈ Nat.primesLE n, (Real.log p)^2 :=
      sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := diagonal_lower n

theorem no_uniform_diagonal_bound (C X : ℝ) (hC : 0 < C) :
    ∃ x : ℕ, X ≤ x ∧ 0 < x ∧ C*x < residueMoment x x 1 := by
  let L := 8*(C+1)
  obtain ⟨B,hB⟩ := exists_nat_gt (Real.exp L)
  obtain ⟨t,ht⟩ := exists_nat_gt (max 100 (max (B:ℝ) (max X (8*Chebyshev.theta B+8))))
  have hb : (B:ℝ) < t := lt_of_le_of_lt (le_trans (le_max_left ..) (le_max_right ..)) ht
  have hx : X < t := lt_of_le_of_lt (le_trans (le_max_left ..) (le_trans (le_max_right ..) (le_max_right ..))) ht
  have htheta : 8*Chebyshev.theta B+8 < t := lt_of_le_of_lt
    (le_trans (le_max_right ..) (le_trans (le_max_right ..) (le_max_right ..))) ht
  have ht100 : (100:ℝ) < t := lt_of_le_of_lt (le_max_left ..) ht
  have htN : 100 ≤ t := by exact_mod_cast ht100.le
  let n := t^4
  have tn : t ≤ n := Nat.le_self_pow (by decide) _
  have tr : (t:ℝ) ≤ n := by exact_mod_cast tn
  have growth : (n:ℝ)/4 ≤ Chebyshev.theta n := by simpa [n] using theta_fourth t htN
  have sum := weighted_tail B n ((by exact_mod_cast hb.le : B ≤ t).trans tn) L hB.le
  refine ⟨n+1,by push_cast; linarith,by omega,?_⟩
  push_cast
  calc
    C*((n:ℝ)+1) < (C+1)*((n:ℝ)+1) := by linarith
    _ = L * (((n:ℝ)+1)/8) := by dsimp [L]; ring
    _ ≤ L*(Chebyshev.theta n-Chebyshev.theta B) :=
      mul_le_mul_of_nonneg_left (by linarith) (by dsimp [L]; positivity)
    _ ≤ _ := sum

end QuasiprimeDiagonal

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_254483.main) := by
  rintro ⟨C,hC,X,bound⟩
  obtain ⟨x,hX,hx,bad⟩ := QuasiprimeDiagonal.no_uniform_diagonal_bound C X hC
  have pos : (0:ℝ)<x := by exact_mod_cast hx
  have upper := bound x x 1 hX pos hx (by simp [pos.ne']) (by exact_mod_cast hx)
  rw [OMA.S_mo_254483.residueMomentAtReal,Nat.floor_natCast] at upper
  have eq : C*(x:ℝ)^2/x = C*x := by field_simp
  linarith [eq]
