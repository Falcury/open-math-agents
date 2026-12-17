import OMAReductions.R_oeis_a000009_R8
import Mathlib

-- Reduction oeis-a000009.R8.H3.R2 of step oeis-a000009.R8.H3
-- Credit: @Falcury

/-!
For Sun's divisibility problem use a packed certificate for *both* tables,
and a separate mod-eight obstruction from the reciprocal theta series.
The two modular products certify the packed candidate. The digit bounds
ensure coefficient recovery even though the Euler factor has signed digits.
-/

namespace OMA.R_oeis_a000009_R8_H3_R2

open OMA.S_oeis_a000009 PowerSeries Filter
open scoped PowerSeries.WithPiTopology
namespace SunResidue

/-- Multiplication of signed coefficient tables only needs the low slots. -/
lemma eval_mul (B N : ℕ) (f g : PowerSeries ℤ) :
    (trunc N (f*g)).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) =
      (trunc N f).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) *
      (trunc N g).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) := by
  let T := trunc N f * trunc N g
  have div : Polynomial.X^N ∣ (T - trunc N (f*g)) := by
    rw [Polynomial.X_pow_dvd_iff]
    intro i hi
    have e : trunc N (f*g) = trunc N (T : PowerSeries ℤ) := by
      unfold T; rw [Polynomial.coe_mul,trunc_trunc_mul_trunc]
    rw [Polynomial.coeff_sub,e,coeff_trunc,if_pos hi,Polynomial.coeff_coe,sub_self]
  obtain ⟨p,hp⟩ := div
  let h := Polynomial.eval₂RingHom (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N))
  have he := congrArg h hp
  have h0 : h Polynomial.X ^ N = 0 := by
    simp [h,← Nat.cast_pow]
  rw [map_sub,map_mul h (Polynomial.X^N),map_pow,h0,zero_mul,sub_eq_zero] at he
  exact he.symm.trans (map_mul h _ _)

lemma small_zero (B N : ℕ) (bp : 1 < B) (f : PowerSeries ℤ)
    (bound : ∀ i < N, |coeff i f| < (B:ℤ))
    (van : (trunc N f).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) = 0) :
    ∀ i < N, coeff i f = 0 := by
  rw [eval₂_trunc_eq_sum_range] at van
  have dvd : (B:ℤ)^N ∣ ∑ i ∈ Finset.range N, coeff i f * (B:ℤ)^i := by
    rw [← Nat.cast_pow,← ZMod.intCast_zmod_eq_zero_iff_dvd]
    simpa using van
  intro i hi
  induction i using Nat.strong_induction_on with
  | h i ih =>
    have sm : ∑ j ∈ Finset.range i, coeff j f * (B:ℤ)^j = 0 := by
      apply Finset.sum_eq_zero
      intro j hj
      rw [ih j (Finset.mem_range.mp hj) (by grind),zero_mul]
    have big : (B:ℤ)^(i+1) ∣ ∑ j ∈ Finset.range (i+1), coeff j f * (B:ℤ)^j := by
      have h := (pow_dvd_pow (B:ℤ) hi).trans dvd
      rw [← Finset.sum_range_add_sum_Ico _ hi] at h
      exact (dvd_add_left (Finset.dvd_sum fun j hj =>
        dvd_mul_of_dvd_right (pow_dvd_pow _ (Finset.mem_Ico.mp hj).1) _)).mp h
    rw [Finset.sum_range_succ,sm,zero_add,pow_succ',mul_dvd_mul_iff_right (by positivity)] at big
    exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs big (by
      rw [← Int.ofNat_lt,Int.natCast_natAbs,Int.natCast_natAbs,abs_of_nonneg (Int.natCast_nonneg B)]
      exact bound i hi)


lemma recover (B N : ℕ) (bp : 1 < B)
    (E T A P : PowerSeries ℤ) (inv : P*E = 1)
    (hE : ∀ i, |coeff i E| ≤ 1) (hT : ∀ i, |coeff i T| ≤ 1)
    (small : ∀ i < N, (N:ℤ)*|coeff i A| + 1 < B)
    (idn : (trunc N E).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) *
        (trunc N A).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) =
        (trunc N T).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N))) :
    ∀ i < N, coeff i A = coeff i (P*T) := by
  let L : ℕ → ℤ := fun i => |coeff i A|
  have bound (i) (hi : i < N) : |coeff i (E*A-T)| < (B:ℤ) := by
    obtain ⟨k,hk,hmax⟩ := Finset.exists_max_image (Finset.range N) L
      ⟨i,Finset.mem_range.mpr hi⟩
    rw [map_sub,coeff_mul]
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    apply lt_of_le_of_lt (add_le_add (Finset.abs_sum_le_sum_abs _ _) (hT i))
    have sum : ∑ p ∈ Finset.HasAntidiagonal.antidiagonal i, |coeff p.1 E * coeff p.2 A| ≤
        ∑ _p ∈ Finset.HasAntidiagonal.antidiagonal i, L k := by
      apply Finset.sum_le_sum
      intro p hp
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (hE _)).trans (hmax _ (Finset.mem_range.mpr
        ((show p.2 ≤ i by simp at hp; omega).trans_lt hi)))
    rw [Finset.sum_const,Finset.Nat.card_antidiagonal,nsmul_eq_mul] at sum
    exact lt_of_le_of_lt (add_le_add_left (sum.trans (mul_le_mul_of_nonneg_right
      (by exact_mod_cast (show i + 1 ≤ N from hi)) (show 0 ≤ L k from abs_nonneg _))) 1)
        (small k (Finset.mem_range.mp hk))
  have vanish : (trunc N (E*A-T)).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) = 0 := by
    rw [map_sub,Polynomial.eval₂_sub,eval_mul,idn,sub_self]
  have zero := small_zero B N bp _ bound vanish
  have eq : trunc N (E*A) = trunc N T := by
    ext i
    rw [coeff_trunc,coeff_trunc]
    split
    · rename_i h; simpa only [map_sub,sub_eq_zero] using zero i h
    rfl
  have e : trunc N A = trunc N (P*T) := by
    calc
      _ = trunc N (P*(E*A)) := by rw [← mul_assoc,inv,one_mul]
      _ = _ := by rw [← trunc_mul_trunc,eq,trunc_mul_trunc]
  intro i hi
  simpa only [coeff_trunc,if_pos hi] using congrArg (fun p : Polynomial ℤ => p.coeff i) e

lemma pent_small (i : ℕ) : |coeff i (pentagonalSeries ℤ)| ≤ 1 := by
  by_cases h : i ∈ Set.range pentagonal
  · obtain ⟨j,rfl⟩ := h
    rw [coeff_pentagonalSeries_pentagonal]
    rcases Int.units_eq_one_or j.negOnePow with u|u <;> simp [u]
  simp [coeff_pentagonalSeries_eq_zero _ h]

-- Product identifications adapted from A000009.TruncatedPentagonal.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/oeis-a000009.R8.H2.R1.H2.R1.H1.lean#L30-L80 (via LTS Wiki)
lemma series :
    let P := PowerSeries.mk fun n => (partitionCount n : ℤ)
    P * pentagonalSeries ℤ = 1 ∧
    P * (PowerSeries.expand 2 (by decide)) (pentagonalSeries ℤ) =
      PowerSeries.mk fun n => (strictPartitionCount n : ℤ) := by
  intro P
  let G (i : ℕ) := 1 + ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))
  have gp : HasProd G P := by
    have h := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
    have hg : Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = P := by
      ext n
      simp [P,partitionCount,Finsupp.prod]
    simpa only [hg,PowerSeries.smul_eq_C_mul,map_one,one_mul,G] using h
  have inv (i : ℕ) : G i * (1 - X ^ (i + 1)) = 1 := by
    let f := (X : PowerSeries ℤ) ^ (i + 1)
    have hc : f.constantCoeff = 0 := by simp [f]
    have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
    have he := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
    have e : G i = ∑' j : ℕ, f ^ j := by
      rw [hs.tsum_eq_zero_add]; simp [G,f,pow_mul]
    rw [e]; exact he
  constructor
  · have h := gp.mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)
    simp only [inv] at h
    exact h.unique hasProd_one
  let f := PowerSeries.expand (R := ℤ) 2 (by decide)
  have cont : Continuous f := by
    rw [continuous_iff_continuousAt]
    intro a
    apply (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mpr
    intro d
    by_cases hd : 2 ∣ d
    · simpa only [f,PowerSeries.coeff_expand,if_pos hd,ContinuousAt] using
        (WithPiTopology.continuous_coeff ℤ (d / 2)).continuousAt (x := a)
    simp only [f,PowerSeries.coeff_expand,if_neg hd]
    exact tendsto_const_nhds
  have he := (WithPiTopology.hasProd_one_sub_X_pow ℤ).map f.toMonoidHom cont
  have he' : HasProd (fun i : ℕ => (1 : PowerSeries ℤ) - X ^ (2 * (i + 1)))
      (f (pentagonalSeries ℤ)) := by
    simpa [Function.comp_def,f,PowerSeries.expand_X,pow_mul] using he
  have mul (i : ℕ) : G i * (1 - X^(2*(i+1))) = 1 + X^(i+1) := by
    rw [Nat.mul_comm 2,pow_mul,show (1:PowerSeries ℤ) - (X^(i+1))^2 =
      (1-X^(i+1))*(1+X^(i+1)) by ring,← mul_assoc,inv,one_mul]
  have h := gp.mul he'
  simp only [mul] at h
  apply h.unique
  simpa [strictPartitionCount,Nat.Partition.countRestricted_two,Finset.sum_range_succ]
    using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)

lemma sparse (w N R d : ℕ) (size : N ≤ R^2) (dp : 0 < d)
    (E : PowerSeries ℤ)
    (atp : ∀ j : ℤ, coeff (d*pentagonal j) E = (j.negOnePow : ℤ))
    (off : ∀ i, (¬ ∃ j, d*pentagonal j = i) → coeff i E = 0) :
    let B := 2^w
    let z := ((List.range (2*R+1)).map (fun i : ℕ =>
      let j : ℤ := (i:ℤ) - R
      let g := d * pentagonal j
      if g < N then (if j%2 = 0 then (1:ℤ) else -1) *
        ((1 <<< (w*g) : ℕ) : ℤ) else 0)).sum
    (((z % ((B^N : ℕ):ℤ)).toNat : ℕ) : ZMod (B^N)) =
      (trunc N E).eval₂ (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) := by
  intro B z
  have Bp : 0 < B := by unfold B; positivity
  have first : (((z % ((B^N : ℕ):ℤ)).toNat : ℕ) : ZMod (B^N)) =
      (z : ZMod (B^N)) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (Int.emod_nonneg _ (by positivity)),ZMod.intCast_mod]
  rw [first,eval₂_trunc_eq_sum_range]
  let a := fun i : ℕ => d * pentagonal ((i:ℤ)-R)
  have ainj : Function.Injective a := by
    intro i j h
    have := pentagonal_injective (Nat.eq_of_mul_eq_mul_left dp h)
    omega
  let s := (Finset.range (2*R+1)).filter (fun i => a i < N)
  let v (i : ℕ) := (Int.castRingHom (ZMod (B^N))) (coeff i E) * (B:ZMod (B^N))^i
  have eq : ∑ i ∈ s.image a, v i = ∑ i ∈ Finset.range N, v i := by
    apply Finset.sum_subset
    · intro i hi
      obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
      exact Finset.mem_range.mpr (Finset.mem_filter.mp hj).2
    intro i hi no
    have h : ¬ ∃ j, d*pentagonal j = i := by
      rintro ⟨j,rfl⟩
      have l := Finset.mem_range.mp hi
      have lim : pentagonal j < R^2 := lt_of_le_of_lt (Nat.le_mul_of_pos_left _ dp) (l.trans_le size)
      have js : j^2 < (R:ℤ)^2 := by
        have sq : j^2 ≤ (pentagonal j : ℤ) := by
          have jl : j ≤ 0 ∨ 1 ≤ j := by omega
          rcases jl with h|h <;> nlinarith [two_mul_natCast_pentagonal j]
        exact sq.trans_lt (by exact_mod_cast lim)
      have lo : -(R:ℤ) ≤ j := by nlinarith
      have up : j ≤ (R:ℤ) := by nlinarith
      have e : a (j + R).toNat = d * pentagonal j := by
        simp [a,Int.toNat_of_nonneg (show 0 ≤ j + R by omega)]
      exact no (Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega : (j + R).toNat < 2*R+1),by rw [e]; exact l⟩,e⟩)
    simp [v,off i h]
  change (z : ZMod (B^N)) = ∑ i ∈ Finset.range N, v i
  rw [← eq,Finset.sum_image ainj.injOn]
  unfold z s
  rw [← List.sum_toFinset _ List.nodup_range,List.toFinset_range,Finset.sum_filter,Int.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  dsimp only [v,a]
  by_cases h : d * pentagonal ((i:ℤ)-R) < N
  · rw [if_pos h,if_pos h,atp,Nat.shiftLeft_eq,one_mul,pow_mul]
    have sign (j : ℤ) : (if j%2 = 0 then (1:ℤ) else -1) = j.negOnePow := by
      split
      · rename_i e; rw [Int.negOnePow_even j (Int.even_iff.mpr e)]; rfl
      rename_i e
      rw [Int.negOnePow_odd j (Int.not_even_iff_odd.mp (mt Int.even_iff.mp e))]; rfl
    rw [sign]
    simp [B]
  simp [h]

lemma digits (B N x : ℕ) :
    (trunc N (PowerSeries.mk fun i => Int.ofNat (x / B^i % B))).eval₂
      (Int.castRingHom (ZMod (B^N))) (B : ZMod (B^N)) = (x : ZMod (B^N)) := by
  have unpack (n : ℕ) :
      ∑ i ∈ Finset.range n, x / B^i % B * B^i = x % B^n := by
    induction n with
    | zero => simp [Nat.mod_one]
    | succ n ih =>
      rw [Finset.sum_range_succ,ih,pow_succ,← Nat.mod_mul_right_div_self]
      have h := Nat.mod_add_div (x % (B^n*B)) (B^n)
      rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _),mul_comm (B^n)] at h
      exact h
  rw [eval₂_trunc_eq_sum_range]
  have h := congrArg (fun t : ℕ => (t : ZMod (B^N))) (unpack N)
  have cv (a : ℕ) : Int.castRingHom (ZMod (B^N)) (Int.ofNat a) = (a : ZMod (B^N)) :=
    Int.cast_natCast a
  simp only [coeff_mk,cv]
  simpa using h

lemma verify (w N : ℕ) (np : 0 < N) :
    let test := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
      (fun s a b => decide (N * a + 1 < (1 <<< w)) &&
        decide (N * b + 1 < (1 <<< w)) &&
        (decide (s < 8) || (decide (2 ≤ a % b) && decide (a % b + 2 ≤ b))))
      (fun i t s a b =>
        let v := w*(1 <<< i)
        let m := (1 <<< v)-1
        t s (a &&& m) (b &&& m) && t (s+(1 <<< i)) (a >>> v) (b >>> v))
    ∀ k s x y, test k s x y = true → ∀ i < 2^k,
      let a := x / (2^w)^i % (2^w)
      let b := y / (2^w)^i % (2^w)
      N*a+1 < 2^w ∧ N*b+1 < 2^w ∧ (8 ≤ s+i → 2 ≤ a%b ∧ a%b + 2 ≤ b) := by
  intro test k
  induction k with
  | zero =>
    intro s x y h i hi
    have iz : i = 0 := by simpa using hi
    change (decide (N*x+1 < (1 <<< w)) && decide (N*y+1 < (1 <<< w)) &&
      (decide (s < 8) || (decide (2 ≤ x%y) && decide (x%y+2 ≤ y)))) = true at h
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at h
    obtain ⟨⟨a,b⟩,c⟩ := h
    have xl : x < 2^w := by nlinarith
    have yl : y < 2^w := by nlinarith
    simp only [iz,pow_zero,Nat.div_one,Nat.add_zero,Nat.mod_eq_of_lt xl,Nat.mod_eq_of_lt yl]
    exact ⟨a,b,fun t => c.resolve_left (by omega)⟩
  | succ k ih =>
    intro s x y h i hi
    change (test k s (x &&& ((1 <<< (w*(1 <<< k)))-1)) (y &&& ((1 <<< (w*(1 <<< k)))-1)) &&
      test k (s+(1 <<< k)) (x >>> (w*(1 <<< k))) (y >>> (w*(1 <<< k)))) = true at h
    simp only [Bool.and_eq_true,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow] at h
    simp only [pow_mul] at h
    by_cases small : i < 2^k
    · have red (a : ℕ) : a % (2^w)^(2^k) / (2^w)^i % (2^w) = a / (2^w)^i % (2^w) := by
        rw [← Nat.mod_mul_right_div_self,← pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ small),
          pow_succ,Nat.mod_mul_right_div_self]
      have h' := ih _ _ _ h.1 i small
      dsimp only at h' ⊢
      rwa [red,red] at h'
    rw [pow_succ] at hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    have h' := ih _ _ _ h.2 j (by omega)
    dsimp only at h' ⊢
    rw [pow_add,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,← add_assoc]
    exact h'

lemma mask (w N x y : ℕ) (h : x &&& ((1 <<< (w*N))-1) = y) :
    (x : ZMod ((2^w)^N)) = (y : ZMod ((2^w)^N)) := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul] at h
  rw [← h,ZMod.natCast_mod]

lemma table (w N d e x y : ℕ) (wp : 0 < w) (np : 0 < N)
    (hD : (d : ZMod ((2^w)^N)) = (trunc N (pentagonalSeries ℤ)).eval₂
      (Int.castRingHom (ZMod ((2^w)^N))) ((2^w : ℕ) : ZMod ((2^w)^N)))
    (hE : (e : ZMod ((2^w)^N)) = (trunc N ((PowerSeries.expand 2 (by decide)) (pentagonalSeries ℤ))).eval₂
      (Int.castRingHom (ZMod ((2^w)^N))) ((2^w : ℕ) : ZMod ((2^w)^N)))
    (xd : (x*d) &&& ((1 <<< (w*N))-1) = 1) (yd : (y*d) &&& ((1 <<< (w*N))-1) = e)
    (safe : ∀ i < N,
      let a := x / (2^w)^i % (2^w)
      let b := y / (2^w)^i % (2^w)
      N*a+1 < 2^w ∧ N*b+1 < 2^w ∧ (8 ≤ i → 2 ≤ a%b ∧ a%b + 2 ≤ b)) :
    ∀ n : ℕ, 8 ≤ n → n < N → 2 ≤ partitionCount n % strictPartitionCount n ∧
        partitionCount n % strictPartitionCount n + 2 ≤ strictPartitionCount n := by
  let B := 2^w
  have bp : 1 < B := one_lt_pow₀ (by decide) wp.ne'
  let P := PowerSeries.mk fun n => (partitionCount n : ℤ)
  let A (t : ℕ) := PowerSeries.mk fun i => Int.ofNat (t / B^i % B)
  have bd (t : ℕ) (h : ∀ i < N, N * (t / B^i % B) + 1 < B) (i) (hi : i < N) :
      (N : ℤ) * |coeff i (A t)| + 1 < B := by
    rw [show coeff i (A t) = ((t / B^i % B : ℕ) : ℤ) from coeff_mk _ _,abs_of_nonneg (by positivity)]
    exact_mod_cast h i hi
  have h1 := mask w N _ _ xd
  have h2 := mask w N _ _ yd
  rw [Nat.cast_mul,mul_comm,hD,Nat.cast_one] at h1
  rw [Nat.cast_mul,mul_comm,hD,hE] at h2
  have cx := recover B N bp (pentagonalSeries ℤ) 1 (A x) P series.1 pent_small
    (by intro i; simp [coeff_one]; split <;> norm_num)
    (bd x (fun i hi => (safe i hi).1)) (by
      have u : trunc N (1 : PowerSeries ℤ) = 1 := by
        cases N with
        | zero => omega
        | succ n => exact trunc_one n
      unfold A; rw [digits,u,Polynomial.eval₂_one]; exact h1)
  have cy := recover B N bp (pentagonalSeries ℤ) ((PowerSeries.expand 2 (by decide))
      (pentagonalSeries ℤ)) (A y) P series.1 pent_small (by
        intro i; rw [coeff_expand]; split
        · apply pent_small
        · simp)
    (bd y (fun i hi => (safe i hi).2.1)) (by unfold A; rw [digits]; exact h2)
  intro n hn lt
  have a := cx n lt
  have b := cy n lt
  unfold P A at a b
  rw [mul_one,coeff_mk,coeff_mk] at a
  rw [series.2,coeff_mk,coeff_mk] at b
  rw [← show x/B^n%B = partitionCount n from Int.ofNat_injective a,
      ← show y/B^n%B = strictPartitionCount n from Int.ofNat_injective b]
  exact (safe n lt).2.2 hn

lemma certificate (w k R : ℕ) (wp : 0 < w) (size : 2^k ≤ R^2) :
  let N := 2^k
  let M := 1 <<< (w*N)
  let D (d : ℕ) :=
    let z := ((List.range (2*R+1)).map (fun i : ℕ =>
      let j : ℤ := (i:ℤ) - R
      let g := d * pentagonal j
      if g < N then (if j%2 = 0 then (1:ℤ) else -1) *
        ((1 <<< (w*g) : ℕ) : ℤ) else 0)).sum
    (z % (M:ℤ)).toNat
  let d := D 1
  let e := D 2
  let x := (List.range k).foldl (fun x i =>
    let m := 1 <<< (w*(2 <<< i))
    (x*(m+2-((x*(d &&& (m-1))) &&& (m-1)))) &&& (m-1)) 1
  let y := (x*e) &&& (M-1)
  let test := Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → Bool)
    (fun s a b => decide (N * a + 1 < (1 <<< w)) &&
      decide (N * b + 1 < (1 <<< w)) &&
      (decide (s < 8) || (decide (2 ≤ a % b) && decide (a % b + 2 ≤ b))))
    (fun i t s a b =>
      let v := w*(1 <<< i)
      let m := (1 <<< v)-1
      t s (a &&& m) (b &&& m) && t (s+(1 <<< i)) (a >>> v) (b >>> v)) k
  (decide ((x*d &&& (M-1)) = 1) && decide ((y*d &&& (M-1)) = e) && test 0 x y ) = true →
  ∀ n : ℕ, 8 ≤ n → n < N → 2 ≤ partitionCount n % strictPartitionCount n ∧
        partitionCount n % strictPartitionCount n + 2 ≤ strictPartitionCount n := by
  intro N M D d e x y test h
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  have hp : 0 < N := by unfold N; positivity
  apply table w N d e x y wp hp _ _ h.1.1 h.1.2
  · intro i hi
    have := verify w N hp k 0 x y h.2 i hi
    simpa only [zero_add] using this
  · have aux := sparse w N R 1 size (by decide) (pentagonalSeries ℤ)
      (by intro j; rw [one_mul,coeff_pentagonalSeries_pentagonal,Int.cast_id]) (by intro i he; exact coeff_pentagonalSeries_eq_zero _ (by simpa [Set.mem_range] using he))
    have me : M = (2^w)^N := by simp [M,Nat.shiftLeft_eq,pow_mul]
    unfold d D
    rw [me]
    exact aux
  · have aux := sparse w N R 2 size (by decide)
      ((PowerSeries.expand 2 (by decide)) (pentagonalSeries ℤ)) (by
        intro j; rw [coeff_expand,if_pos (dvd_mul_right _ _),Nat.mul_div_cancel_left _ (by decide),
          coeff_pentagonalSeries_pentagonal,Int.cast_id]) (by
        intro i he
        rw [coeff_expand]
        split
        · rename_i hi
          apply coeff_pentagonalSeries_eq_zero
          rintro ⟨j,hj⟩
          exact he ⟨j,by rw [hj,Nat.mul_div_cancel' hi]⟩
        rfl)
    have me : M = (2^w)^N := by simp [M,Nat.shiftLeft_eq,pow_mul]
    unfold e D
    rw [me]
    exact aux

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked : ∀ n : ℕ, 8 ≤ n → n < 16384 →
    2 ≤ partitionCount n % strictPartitionCount n ∧
    partitionCount n % strictPartitionCount n + 2 ≤ strictPartitionCount n :=
  certificate 512 14 128 (by decide) (by decide) (by decide +kernel)

-- Credit: @Qwert-ly. Finite Gauss identity and Euler product splitting, adapted.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/oeis-a003273.R1.H1.lean#L11-L634 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/oeis-a003273.R1.H1.lean#L958-L1026 (via LTS Wiki)
lemma mem_anti {n : ℕ} {p : ℕ × ℕ} : p ∈ Finset.HasAntidiagonal.antidiagonal n ↔ p.1 + p.2 = n :=
  Finset.HasAntidiagonal.mem_antidiagonal

/-! ### Part 1: Congruence of power series up to degree d -/

lemma eqLe_refl (d : ℕ) (f : (PowerSeries ℤ)) : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d f f := fun _ _ => rfl

lemma eqLe_symm {d : ℕ} {f g : (PowerSeries ℤ)} (h : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d f g) : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d g f :=
  fun m hm => (h m hm).symm

lemma eqLe_trans {d : ℕ} {f g h : (PowerSeries ℤ)} (h1 : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d f g) (h2 : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d g h) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d f h :=
  fun m hm => (h1 m hm).trans (h2 m hm)

lemma eqLe_mono {d₁ d₂ : ℕ} {f g : (PowerSeries ℤ)} (hd : d₁ ≤ d₂) (h : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d₂ f g) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d₁ f g :=
  fun m hm => h m (le_trans hm hd)

lemma eqLe_sum {ι : Type*} (s : Finset ι) (d : ℕ) (f g : ι → (PowerSeries ℤ))
    (h : ∀ i ∈ s, (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (f i) (g i)) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  intro m hm
  simp only [map_sum]
  exact Finset.sum_congr rfl (fun i hi => h i hi m hm)

lemma eqLe_mul {d : ℕ} {f₁ f₂ g₁ g₂ : (PowerSeries ℤ)}
    (hf : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d f₁ f₂) (hg : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d g₁ g₂) : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (f₁ * g₁) (f₂ * g₂) := by
  intro m hm
  simp only [PowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun p hp => ?_
  have hsum : p.1 + p.2 = m := mem_anti.mp hp
  rw [hf p.1 (by omega), hg p.2 (by omega)]

lemma eqLe_prod {ι : Type*} (s : Finset ι) (d : ℕ) (f g : ι → (PowerSeries ℤ))
    (h : ∀ i ∈ s, (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (f i) (g i)) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (∏ i ∈ s, f i) (∏ i ∈ s, g i) := by
  classical
  induction s using Finset.induction with
  | empty => exact eqLe_refl d 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact eqLe_mul (h a (Finset.mem_insert_self _ _))
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

lemma eqLe_one_add_X_pow (d e : ℕ) (c : ℤ) (he : d < e) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (1 + PowerSeries.C c * (PowerSeries.X : PowerSeries ℤ) ^ e) 1 := by
  intro m hm
  rw [map_add, PowerSeries.coeff_C_mul_X_pow]
  have hne : m ≠ e := by omega
  simp [hne]

lemma eqLe_one_sub_X_pow (d e : ℕ) (he : d < e) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (1 - (PowerSeries.X : PowerSeries ℤ) ^ e) 1 := by
  have h : (1 : (PowerSeries ℤ)) - (PowerSeries.X : PowerSeries ℤ) ^ e = 1 + PowerSeries.C (-1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ e := by
    simp [sub_eq_add_neg]
  rw [h]
  exact eqLe_one_add_X_pow d e (-1) he

lemma eqLe_one_add_X_pow_one (d e : ℕ) (he : d < e) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (1 + (PowerSeries.X : PowerSeries ℤ) ^ e) 1 := by
  have h : (1 : (PowerSeries ℤ)) + (PowerSeries.X : PowerSeries ℤ) ^ e = 1 + PowerSeries.C (1 : ℤ) * (PowerSeries.X : PowerSeries ℤ) ^ e := by simp
  rw [h]
  exact eqLe_one_add_X_pow d e 1 he

lemma eqLe_prod_one_eq_one {ι : Type*} (s : Finset ι) (d : ℕ) (f : ι → (PowerSeries ℤ))
    (h : ∀ i ∈ s, (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (f i) 1) : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (∏ i ∈ s, f i) 1 := by
  simpa using eqLe_prod s d f (fun _ => 1) h

lemma eqLe_mul_X_pow {d k : ℕ} {f g : (PowerSeries ℤ)} (h : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (d - k) f g) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d ((PowerSeries.X : PowerSeries ℤ) ^ k * f) ((PowerSeries.X : PowerSeries ℤ) ^ k * g) := by
  intro m hm
  rw [mul_comm ((PowerSeries.X : PowerSeries ℤ) ^ k) f, mul_comm ((PowerSeries.X : PowerSeries ℤ) ^ k) g,
    PowerSeries.coeff_mul_X_pow', PowerSeries.coeff_mul_X_pow']
  split_ifs with hkm
  · exact h (m - k) (by omega)
  · rfl

lemma eqLe_mul_left_cancel {d : ℕ} {u f g : (PowerSeries ℤ)}
    (hu : PowerSeries.constantCoeff u = 1) (h : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d (u * f) (u * g)) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d f g := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm
    have hmul := h m hm
    simp only [PowerSeries.coeff_mul] at hmul
    have hmem : (0, m) ∈ Finset.HasAntidiagonal.antidiagonal m := mem_anti.mpr (zero_add m)
    change ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 f =
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal m, PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 g at hmul
    rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem] at hmul
    have hsum : ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 f =
      ∑ p ∈ (Finset.HasAntidiagonal.antidiagonal m).erase (0, m),
        PowerSeries.coeff p.1 u * PowerSeries.coeff p.2 g := by
      refine Finset.sum_congr rfl fun p hp => ?_
      have hne : p ≠ (0, m) := (Finset.mem_erase.mp hp).1
      have hsum_eq : p.1 + p.2 = m := mem_anti.mp (Finset.mem_erase.mp hp).2
      have hp2 : p.2 < m := by
        by_contra hge
        have hp2eq : p.2 = m := by omega
        have hp1eq : p.1 = 0 := by omega
        exact hne (Prod.ext hp1eq hp2eq)
      rw [ih p.2 hp2 (le_trans (le_of_lt hp2) hm)]
    rw [hsum] at hmul
    have h0 : PowerSeries.coeff 0 u = 1 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, hu]
    rw [h0, one_mul, one_mul] at hmul
    exact add_right_cancel hmul

lemma constantCoeff_prod_one_sub {ι : Type*} (s : Finset ι) (e : ι → ℕ)
    (he : ∀ i ∈ s, 0 < e i) :
    PowerSeries.constantCoeff (∏ i ∈ s, ((1 : (PowerSeries ℤ)) - (PowerSeries.X : PowerSeries ℤ) ^ (e i))) = 1 := by
  rw [map_prod]
  refine Finset.prod_eq_one fun i hi => ?_
  rw [map_sub, map_one, map_pow, PowerSeries.constantCoeff_X, zero_pow (Nat.ne_of_gt (he i hi)),
    sub_zero]

/-! ### Part 2: Finite Cauchy Jacobi triple product in Polynomial (PowerSeries ℤ) -/

lemma poly_coeff_mul_X (f : Polynomial (PowerSeries ℤ)) (m : ℕ) :
    (f * Polynomial.X).coeff m = if 1 ≤ m then f.coeff (m - 1) else 0 := by
  cases m with
  | zero => simp
  | succ k => simp [Polynomial.coeff_mul_X]

lemma poly_coeff_X_mul (f : Polynomial (PowerSeries ℤ)) (m : ℕ) :
    (Polynomial.X * f).coeff m = if 1 ≤ m then f.coeff (m - 1) else 0 := by
  rw [mul_comm]
  exact poly_coeff_mul_X f m

lemma factor_eq_quad (n : ℕ) :
    ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) = Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X ^ 2 +
      Polynomial.C (1 + (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2)) * Polynomial.X +
      Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) := by
  have hpow : (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1) * (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1) = (PowerSeries.X : PowerSeries ℤ) ^ (4 * n + 2) := by
    rw [← pow_add]
    congr 1
    omega
  rw [map_add, map_one, ← hpow, map_mul]
  ring

lemma P_coeff_eq_zero_of_gt : ∀ (N j : ℕ), 2 * N < j → ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j = 0
  | 0, j, hj => by
    simp only [Finset.range_zero, Finset.prod_empty]
    rw [Polynomial.coeff_one]
    have : j ≠ 0 := by omega
    simp [this]
  | N + 1, j, hj => by
    rw [Finset.prod_range_succ, factor_eq_quad]
    have hj0 : 2 * N < j := by omega
    have hj1 : 2 * N < j - 1 := by omega
    have hj2 : 2 * N < j - 2 := by omega
    have h1 : 1 ≤ j := by omega
    have h2 : 2 ≤ j := by omega
    rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have t1 : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)) * Polynomial.X ^ 2)).coeff j = 0 := by
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow', if_pos h2,
        Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (j - 2) hj2, zero_mul]
    have t2 : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * (Polynomial.C (1 + (PowerSeries.X : PowerSeries ℤ) ^ (4 * N + 2)) * Polynomial.X)).coeff j = 0 := by
      rw [← mul_assoc, poly_coeff_mul_X, if_pos h1,
        Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (j - 1) hj1, zero_mul]
    have t3 : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1))).coeff j = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N j hj0, zero_mul]
    rw [t1, t2, t3, add_zero, add_zero]

lemma P_coeff_top : ∀ N : ℕ, ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N) = (PowerSeries.X : PowerSeries ℤ) ^ (N ^ 2)
  | 0 => by simp
  | N + 1 => by
    rw [Finset.prod_range_succ, factor_eq_quad]
    rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add]
    have t1 : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)) * Polynomial.X ^ 2)).coeff (2 * (N + 1)) =
        (PowerSeries.X : PowerSeries ℤ) ^ ((N + 1) ^ 2) := by
      rw [← mul_assoc, Polynomial.coeff_mul_X_pow', if_pos (by omega : 2 ≤ 2 * (N + 1)),
        show 2 * (N + 1) - 2 = 2 * N by omega, Polynomial.coeff_mul_C, P_coeff_top N, ← pow_add]
      congr 1
      ring
    have t2 : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * (Polynomial.C (1 + (PowerSeries.X : PowerSeries ℤ) ^ (4 * N + 2)) * Polynomial.X)).coeff (2 * (N + 1)) = 0 := by
      rw [← mul_assoc, poly_coeff_mul_X, if_pos (by omega : 1 ≤ 2 * (N + 1)),
        Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (2 * (N + 1) - 1) (by omega), zero_mul]
    have t3 : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1))).coeff (2 * (N + 1)) = 0 := by
      rw [Polynomial.coeff_mul_C, P_coeff_eq_zero_of_gt N (2 * (N + 1)) (by omega), zero_mul]
    rw [t1, t2, t3, add_zero, add_zero]

lemma P_coeff_symm : ∀ (N j : ℕ), j ≤ 2 * N → ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - j) = ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j
  | 0, j, hj => by
    have : j = 0 := by omega
    subst this
    rfl
  | N + 1, j, hj => by
    rw [Finset.prod_range_succ, factor_eq_quad]
    set c1 : (PowerSeries ℤ) := (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)
    set c2 : (PowerSeries ℤ) := 1 + (PowerSeries.X : PowerSeries ℤ) ^ (4 * N + 2)
    have expand (m : ℕ) :
        ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) * (Polynomial.C c1 * Polynomial.X ^ 2 + Polynomial.C c2 * Polynomial.X + Polynomial.C c1)).coeff m =
        (if 2 ≤ m then ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (m - 2) * c1 else 0) +
        (if 1 ≤ m then ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (m - 1) * c2 else 0) +
        ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff m * c1 := by
      rw [mul_add, mul_add, Polynomial.coeff_add, Polynomial.coeff_add,
        ← mul_assoc, Polynomial.coeff_mul_X_pow', ← mul_assoc, poly_coeff_mul_X,
        Polynomial.coeff_mul_C, Polynomial.coeff_mul_C, Polynomial.coeff_mul_C]
    rw [expand (2 * (N + 1) - j), expand j]
    have termA : (if 2 ≤ 2 * (N + 1) - j then ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * (N + 1) - j - 2) * c1 else 0) =
        ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j * c1 := by
      by_cases h : j ≤ 2 * N
      · rw [if_pos (by omega : 2 ≤ 2 * (N + 1) - j)]
        have heq : 2 * (N + 1) - j - 2 = 2 * N - j := by omega
        rw [heq, P_coeff_symm N j h]
      · rw [if_neg (by omega : ¬ 2 ≤ 2 * (N + 1) - j), P_coeff_eq_zero_of_gt N j (by omega),
          zero_mul]
    have termC : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * (N + 1) - j) * c1 =
        (if 2 ≤ j then ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (j - 2) * c1 else 0) := by
      by_cases h : 2 ≤ j
      · rw [if_pos h]
        have heq : 2 * (N + 1) - j = 2 * N - (j - 2) := by omega
        rw [heq, P_coeff_symm N (j - 2) (by omega)]
      · rw [if_neg h, P_coeff_eq_zero_of_gt N (2 * (N + 1) - j) (by omega), zero_mul]
    have termB : (if 1 ≤ 2 * (N + 1) - j then ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * (N + 1) - j - 1) * c2 else 0) =
        (if 1 ≤ j then ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (j - 1) * c2 else 0) := by
      by_cases h0 : j = 0
      · subst h0
        rw [if_pos (by omega), if_neg (by omega),
          P_coeff_eq_zero_of_gt N (2 * (N + 1) - 0 - 1) (by omega), zero_mul]
      · by_cases htop : j = 2 * (N + 1)
        · subst htop
          rw [if_neg (by omega), if_pos (by omega),
            P_coeff_eq_zero_of_gt N (2 * (N + 1) - 1) (by omega), zero_mul]
        · rw [if_pos (by omega), if_pos (by omega)]
          have heq : 2 * (N + 1) - j - 1 = 2 * N - (j - 1) := by omega
          rw [heq, P_coeff_symm N (j - 1) (by omega)]
    rw [termA, termB, termC]
    ring

lemma P_func_eq (N : ℕ) (hN : 1 ≤ N) :
    (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1))) *
      ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).comp (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X) =
    Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1)) *
      (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)) * Polynomial.X) * (∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_add_of_le' hN
  have hcomp_prod : ((∏ n ∈ Finset.range (M + 1), ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).comp (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X) =
      (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) * Polynomial.X)) *
      (∏ n ∈ Finset.range (M + 1),
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) := by
    rw [Finset.prod_mul_distrib, Polynomial.mul_comp, Polynomial.prod_comp, Polynomial.prod_comp]
    congr 1
    · refine Finset.prod_congr rfl fun n _ => ?_
      simp only [Polynomial.add_comp, Polynomial.one_comp, Polynomial.mul_comp,
        Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← map_mul, ← pow_add]
    · refine Finset.prod_congr rfl fun n _ => ?_
      simp only [Polynomial.add_comp, Polynomial.C_comp, Polynomial.X_comp]
  rw [hcomp_prod]
  have hprod1 :
      (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) * Polynomial.X)) *
        (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 1) * Polynomial.X) =
      (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1) + 1)) * Polynomial.X) *
        (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X)) := by
    have hshift : ∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) * Polynomial.X) =
        ∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1) + 1)) * Polynomial.X) := by
      refine Finset.prod_congr rfl fun n _ => ?_
      have : 2 * n + 3 = 2 * (n + 1) + 1 := by omega
      rw [this]
    rw [hshift]
    have hL := Finset.prod_range_succ'
      (fun n => 1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) (M + 1)
    have hR := Finset.prod_range_succ
      (fun n => 1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) (M + 1)
    have h0 : 2 * 0 + 1 = 1 := rfl
    rw [h0] at hL
    have heq := hL.symm.trans hR
    rw [mul_comm (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1) + 1)) * Polynomial.X)]
    exact heq
  have hprod2 :
      (∏ n ∈ Finset.range (M + 1),
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) =
      Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)) * (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 1) * Polynomial.X) *
        (∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) := by
    rw [Finset.prod_range_succ']
    have h0 : Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * 0 + 1)) =
        Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 1) * (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 1) * Polynomial.X) := by
      have hx2 : ((PowerSeries.X : PowerSeries ℤ) ^ 2 : (PowerSeries ℤ)) = (PowerSeries.X : PowerSeries ℤ) ^ 1 * (PowerSeries.X : PowerSeries ℤ) ^ 1 := by ring
      rw [hx2, map_mul]
      ring
    have hrest : ∏ n ∈ Finset.range M,
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1) + 1))) =
        Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M)) *
          ∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) := by
      have hfac : ∀ n ∈ Finset.range M,
          Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1) + 1)) =
          Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) := by
        intro n _
        have hexp : (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1) + 1) = (PowerSeries.X : PowerSeries ℤ) ^ 2 * (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [hexp, map_mul]
        ring
      rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
        ← map_pow, ← pow_mul]
    rw [h0, hrest]
    have hexp : (PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1) = (PowerSeries.X : PowerSeries ℤ) ^ 1 * (PowerSeries.X : PowerSeries ℤ) ^ (2 * M) := by
      rw [← pow_add]; congr 1; omega
    rw [hexp, map_mul]
    ring
  rw [hprod2]
  have hPsplit : (∏ n ∈ Finset.range (M + 1), ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) =
      (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X)) *
      ((∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) *
        (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)))) := by
    rw [Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_range_succ (fun n => Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) M
  rw [hPsplit]
  have h2m : 2 * (M + 1) - 1 = 2 * M + 1 := by omega
  rw [h2m]
  calc
    (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1))) *
      ((∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) * Polynomial.X)) *
        (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)) * (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 1) * Polynomial.X) *
          ∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))
      = Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)) *
        ((∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 3)) * Polynomial.X)) *
          (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 1) * Polynomial.X)) *
        ((∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) *
          (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)))) := by ring
    _ = Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)) *
        ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * (M + 1) + 1)) * Polynomial.X) *
          (∏ n ∈ Finset.range (M + 1), (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X))) *
        ((∏ n ∈ Finset.range M, (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))) *
          (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * M + 1)))) := by rw [hprod1]
    _ = _ := by ring

lemma coeff_comp_C_mul_X (f : Polynomial (PowerSeries ℤ)) (c : (PowerSeries ℤ)) (j : ℕ) :
    (f.comp (Polynomial.C c * Polynomial.X)).coeff j = f.coeff j * c ^ j := by
  induction f using Polynomial.induction_on' with
  | add p q ihp ihq =>
    rw [Polynomial.add_comp, Polynomial.coeff_add, Polynomial.coeff_add, ihp, ihq, add_mul]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
      Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      Polynomial.C_mul_X_pow_eq_monomial, Polynomial.C_mul_X_pow_eq_monomial,
      Polynomial.coeff_monomial, Polynomial.coeff_monomial]
    split_ifs with h
    · subst h; rfl
    · simp

lemma P_coeff_rec (N k : ℕ) (hk1 : 1 ≤ k) (hkN : k ≤ N) :
    (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * k)) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k) =
      (PowerSeries.X : PowerSeries ℤ) ^ (2 * k - 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 2 * k + 2)) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k - 1) := by
  have hN : 1 ≤ N := le_trans hk1 hkN
  have hfe := congrArg (fun q => q.coeff (N + k)) (P_func_eq N hN)
  have hL :
      ((Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1))) *
        ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).comp (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ 2) * Polynomial.X)).coeff (N + k) =
      ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k - 1) * ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (N + k - 1) +
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1) * (((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k) * ((PowerSeries.X : PowerSeries ℤ) ^ 2) ^ (N + k)) := by
    rw [add_mul, Polynomial.coeff_add, poly_coeff_X_mul,
      if_pos (by omega : 1 ≤ N + k), Polynomial.coeff_C_mul,
      coeff_comp_C_mul_X, coeff_comp_C_mul_X]
  have hR :
      (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1)) *
        (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)) * Polynomial.X) * (∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k) =
      (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k) +
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1) * ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k - 1)) := by
    have hrew : Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1)) *
        (1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)) * Polynomial.X) * (∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) =
        Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1)) * (∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) +
        Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1)) * (Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1)) * (Polynomial.X * (∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))))) := by
      ring
    rw [hrew, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C_mul,
      Polynomial.coeff_C_mul, poly_coeff_X_mul, if_pos (by omega : 1 ≤ N + k)]
  rw [hL, hR] at hfe
  have hpow1 : ((PowerSeries.X : PowerSeries ℤ) ^ 2 : (PowerSeries ℤ)) ^ (N + k) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * k) := by
    rw [← pow_mul]; congr 1; omega
  have hpow2 : ((PowerSeries.X : PowerSeries ℤ) ^ 2 : (PowerSeries ℤ)) ^ (N + k - 1) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1) * (PowerSeries.X : PowerSeries ℤ) ^ (2 * k - 1) := by
    rw [← pow_mul, ← pow_add]; congr 1; omega
  have hpow3 : ((PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 1) : (PowerSeries ℤ)) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * k - 1) * (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 2 * k + 2) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow1, hpow2, hpow3] at hfe
  have hfact : (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1) * ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * k)) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k)) =
      (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 1) * ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k - 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N - 2 * k + 2)) *
        ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k - 1)) := by
    linear_combination -hfe
  have hXne : ((PowerSeries.X : PowerSeries ℤ) : (PowerSeries ℤ)) ^ (2 * N - 1) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
  exact mul_left_cancel₀ hXne hfact

lemma P_coeff_formula (N : ℕ) :
    ∀ m ≤ N,
      (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - m) =
        (PowerSeries.X : PowerSeries ℤ) ^ ((N - m) ^ 2) *
          ∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (N - m + i + 1))) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [Finset.range_zero, Finset.prod_empty, one_mul, mul_one, Nat.sub_zero]
    exact P_coeff_top N
  | succ m ih =>
    intro hm
    have hmle : m ≤ N := Nat.le_of_succ_le hm
    have hih := ih hmle
    set k : ℕ := N - (m + 1)
    have hk1 : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hkN : k + 1 ≤ N := by omega
    have hrec := P_coeff_rec N (k + 1) hk1 hkN
    have hidx2 : N + (k + 1) - 1 = 2 * N - (m + 1) := by omega
    have hidx1 : N + (k + 1) = 2 * N - m := by omega
    have hidx3 : 2 * N - 2 * (k + 1) + 2 = 2 * (m + 1) := by omega
    have hidx4 : N - m = k + 1 := by omega
    have hidx5 : 2 * (k + 1) - 1 = 2 * k + 1 := by omega
    rw [hidx2, hidx1, hidx3, hidx5] at hrec
    rw [hidx4] at hih
    have hmul : (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - m)) =
        (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
          ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - (m + 1))) :=
      congrArg _ hrec
    have hL : (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
        ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - m)) =
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * ((PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) *
          ∏ i ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + i + 1)))) := by
      have hre : (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
          ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - m)) =
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) *
            ((∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - m)) := by ring
      rw [hre, hih]
      have hprod_shift :
          (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) *
            (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1 + i + 1)))) =
          ∏ i ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + i + 1))) := by
        conv_rhs => rw [Finset.prod_range_succ', mul_comm]
        refine congrArg₂ (· * ·) (by congr 3) (Finset.prod_congr rfl fun i _ => ?_)
        congr 3
        omega
      have hsq : (PowerSeries.X : PowerSeries ℤ) ^ ((k + 1) ^ 2) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * (PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) := by
        rw [← pow_add]; congr 1; ring
      rw [hsq]
      calc
        (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) *
          ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * (PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) *
            ∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1 + i + 1))))
          = (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * ((PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) *
            ((1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1))) *
              ∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + 1 + i + 1))))) := by ring
        _ = (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * ((PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) *
            ∏ i ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + i + 1)))) := by
            rw [hprod_shift]
    have hR : (∏ i ∈ Finset.range m, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
        ((PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (m + 1))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - (m + 1))) =
        (PowerSeries.X : PowerSeries ℤ) ^ (2 * k + 1) *
          ((∏ i ∈ Finset.range (m + 1), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
            ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (2 * N - (m + 1))) := by
      rw [Finset.prod_range_succ]
      ring
    rw [hL, hR] at hmul
    have hXne : ((PowerSeries.X : PowerSeries ℤ) : (PowerSeries ℤ)) ^ (2 * k + 1) ≠ 0 := pow_ne_zero _ PowerSeries.X_ne_zero
    exact (mul_left_cancel₀ hXne hmul).symm

lemma P_coeff_eqLe (N j : ℕ) (hj : j ≤ 2 * N) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (2 * N)
      ((∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j)
      ((PowerSeries.X : PowerSeries ℤ) ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2)) := by
  have hge : ∀ k ≤ N,
      (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (2 * N)
        ((∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) * ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff (N + k))
        ((PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2)) := by
    intro k hk
    have hform := P_coeff_formula N (N - k) (Nat.sub_le N k)
    have h1 : 2 * N - (N - k) = N + k := by omega
    have h2 : N - (N - k) = k := by omega
    rw [h1, h2] at hform
    have hsplit : ∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1))) =
        (∏ i ∈ Finset.range (N - k), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
        (∏ i ∈ Finset.range k, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (N - k + i + 1)))) := by
      have hN : N = (N - k) + k := by omega
      conv_lhs => rw [hN, Finset.prod_range_add]
    rw [hsplit, mul_assoc, mul_comm (∏ i ∈ Finset.range k, _), ← mul_assoc, hform]
    have hre : (PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) * (∏ i ∈ Finset.range (N - k), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + i + 1)))) *
        (∏ i ∈ Finset.range k, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (N - k + i + 1)))) =
        (PowerSeries.X : PowerSeries ℤ) ^ (k ^ 2) *
          ((∏ i ∈ Finset.range (N - k), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + i + 1)))) *
            (∏ i ∈ Finset.range k, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (N - k + i + 1))))) := by ring
    rw [hre]
    have hprod_eq1 : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (2 * N - k ^ 2)
        ((∏ i ∈ Finset.range (N - k), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * N + 2 * (k + i + 1)))) *
          (∏ i ∈ Finset.range k, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (N - k + i + 1))))) 1 := by
      conv_rhs => rw [← mul_one (1 : (PowerSeries ℤ))]
      refine eqLe_mul ?_ ?_
      · refine eqLe_prod_one_eq_one _ _ _ fun i _ => eqLe_one_sub_X_pow _ _ ?_
        have hsq : 0 ≤ k ^ 2 := Nat.zero_le _
        omega
      · refine eqLe_prod_one_eq_one _ _ _ fun i _ => eqLe_one_sub_X_pow _ _ ?_
        have hquad : (k : ℤ) ^ 2 + 2 * ((N : ℤ) - k + i + 1) > 2 * (N : ℤ) := by nlinarith
        have hquadN : 2 * N < k ^ 2 + 2 * (N - k + i + 1) := by
          zify [hk]
          linarith
        omega
    simpa [mul_one] using eqLe_mul_X_pow (d := 2 * N) (k := k ^ 2) hprod_eq1
  by_cases hNj : N ≤ j
  · have hk : j - N ≤ N := by omega
    have hsub : j = N + (j - N) := by omega
    have habs : Int.natAbs ((j : ℤ) - (N : ℤ)) = j - N := by omega
    rw [habs]
    conv_lhs => rw [hsub]
    exact hge (j - N) hk
  · have hsym := P_coeff_symm N j hj
    have hk : (2 * N - j) - N ≤ N := by omega
    have hsub : 2 * N - j = N + ((2 * N - j) - N) := by omega
    have habs : Int.natAbs ((j : ℤ) - (N : ℤ)) = (2 * N - j) - N := by omega
    rw [← hsym, habs]
    conv_lhs => rw [hsub]
    exact hge ((2 * N - j) - N) hk

/-! ### Part 3: The two Gauss theta identities and Euler's identity -/

lemma eval_P_eq_sum (N : ℕ) (z : (PowerSeries ℤ)) :
    ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).eval z = ∑ j ∈ Finset.range (2 * N + 1), ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j * z ^ j := by
  rw [Polynomial.eval_eq_sum_range' (n := 2 * N + 1)]
  by_contra h
  have hle : 2 * N + 1 ≤ ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).natDegree := by omega
  have hne : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).leadingCoeff ≠ 0 := by
    intro h0
    have hP0 : (∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))) = 0 := Polynomial.leadingCoeff_eq_zero.mp h0
    rw [hP0, Polynomial.natDegree_zero] at hle
    omega
  have htop : ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).natDegree = 0 :=
    P_coeff_eq_zero_of_gt N ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).natDegree (by omega)
  exact hne htop

lemma P_eval_neg_one (N : ℕ) :
    ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).eval (-1) = (-1 : (PowerSeries ℤ)) ^ N * ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) ^ 2 := by
  rw [Polynomial.eval_prod]
  have hfac : ∀ n ∈ Finset.range N,
      ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) *
        (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))).eval (-1) =
      (-1 : (PowerSeries ℤ)) * (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) ^ 2 := by
    intro n _
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_one,
      Polynomial.eval_C, Polynomial.eval_X]
    ring
  rw [Finset.prod_congr rfl hfac, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]

lemma gauss_phi_neg (N : ℕ) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (2 * N)
      ((∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
        (∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) ^ 2))
      (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
        PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * (PowerSeries.X : PowerSeries ℤ) ^ (z.natAbs ^ 2)) := by
  have heval := P_eval_neg_one N
  rw [eval_P_eq_sum] at heval
  have hmul : (∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
      (∑ j ∈ Finset.range (2 * N + 1), ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j * (-1 : (PowerSeries ℤ)) ^ j) =
      (-1 : (PowerSeries ℤ)) ^ N *
        ((∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
          ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) ^ 2) := by
    rw [heval]
    ring
  have hsum_eq : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (2 * N)
      ((∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
        ∑ j ∈ Finset.range (2 * N + 1), ((∏ n ∈ Finset.range N, ((1 + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) * Polynomial.X) * (Polynomial.X + Polynomial.C ((PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))))).coeff j * (-1 : (PowerSeries ℤ)) ^ j)
      (∑ j ∈ Finset.range (2 * N + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2) * (-1 : (PowerSeries ℤ)) ^ j) := by
    rw [Finset.mul_sum]
    refine eqLe_sum _ _ _ _ fun j hj => ?_
    rw [← mul_assoc]
    exact eqLe_mul (P_coeff_eqLe N j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
      (eqLe_refl _ _)
  rw [hmul] at hsum_eq
  have hreindex :
      (∑ j ∈ Finset.range (2 * N + 1),
        (PowerSeries.X : PowerSeries ℤ) ^ ((Int.natAbs ((j : ℤ) - (N : ℤ))) ^ 2) * (-1 : (PowerSeries ℤ)) ^ j) =
      (-1 : (PowerSeries ℤ)) ^ N *
        ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * (PowerSeries.X : PowerSeries ℤ) ^ (z.natAbs ^ 2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun j _ => (j : ℤ) - (N : ℤ)) ?_ ?_ ?_ ?_
    · intro j hj
      have hj' := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    · intro j₁ _ j₂ _ h
      omega
    · intro z hz
      obtain ⟨hlo, hhi⟩ := Finset.mem_Icc.mp hz
      refine ⟨Int.toNat (z + N), Finset.mem_range.mpr (by omega), ?_⟩
      omega
    · intro j _
      have hsign : (-1 : (PowerSeries ℤ)) ^ j =
          (-1 : (PowerSeries ℤ)) ^ N * PowerSeries.C ((-1 : ℤ) ^ Int.natAbs ((j : ℤ) - N)) := by
        rw [map_pow, map_neg, map_one, ← pow_add]
        by_cases hj2 : j % 2 = 0
        · have h1 : Even j := Nat.even_iff.mpr hj2
          have h2 : Even (N + Int.natAbs ((j : ℤ) - N)) := Nat.even_iff.mpr (by omega)
          rw [h1.neg_one_pow, h2.neg_one_pow]
        · have h1 : Odd j := Nat.odd_iff.mpr (by omega)
          have h2 : Odd (N + Int.natAbs ((j : ℤ) - N)) := Nat.odd_iff.mpr (by omega)
          rw [h1.neg_one_pow, h2.neg_one_pow]
      rw [hsign]
      ring
  rw [hreindex] at hsum_eq
  have hcancel : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) (2 * N)
      ((-1 : (PowerSeries ℤ)) ^ N * ((-1 : (PowerSeries ℤ)) ^ N *
        ((∏ i ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (i + 1)))) *
          ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)) ^ 2)))
      ((-1 : (PowerSeries ℤ)) ^ N * ((-1 : (PowerSeries ℤ)) ^ N *
        ∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          PowerSeries.C ((-1 : ℤ) ^ z.natAbs) * (PowerSeries.X : PowerSeries ℤ) ^ (z.natAbs ^ 2))) :=
    eqLe_mul (eqLe_refl _ _) hsum_eq
  have hsq : (-1 : (PowerSeries ℤ)) ^ N * (-1 : (PowerSeries ℤ)) ^ N = 1 := by
    rw [← mul_pow]; norm_num
  simpa [← mul_assoc, hsq] using hcancel

lemma prod_one_sub_split (M : ℕ) :
    (∏ n ∈ Finset.range (2 * M), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) =
    (∏ n ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) *
      (∏ n ∈ Finset.range M, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have h2 : 2 * (M + 1) = (2 * M + 1) + 1 := by omega
    rw [h2, Finset.prod_range_succ, Finset.prod_range_succ, ih,
      Finset.prod_range_succ, Finset.prod_range_succ]
    have e1 : 2 * M + 1 + 1 = 2 * (M + 1) := by omega
    rw [e1]
    ring

lemma euler_odd_distinct (d N : ℕ) (hN : d < N) :
    (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d
      ((∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
        ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1)))
      1 := by
  have hprod_split := prod_one_sub_split N
  have hprod_diff :
      (∏ n ∈ Finset.range (2 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
        (∏ n ∈ Finset.range (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) =
      ∏ n ∈ Finset.range (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1))) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun n _ => ?_
    have : ((PowerSeries.X : PowerSeries ℤ) : (PowerSeries ℤ)) ^ (n + 1) * (PowerSeries.X : PowerSeries ℤ) ^ (n + 1) = (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)) := by
      rw [← pow_add]; congr 1; omega
    linear_combination -this
  have htail_plus : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d
      (∏ n ∈ Finset.range (2 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1)))
      (∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) := by
    have h2 : 2 * N = N + N := by omega
    rw [h2, Finset.prod_range_add]
    simpa [mul_one] using eqLe_mul (eqLe_refl d _)
      (eqLe_prod_one_eq_one (Finset.range N) d _ fun i _ =>
        eqLe_one_add_X_pow_one d (N + i + 1) (by omega))
  have htail_even : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d
      (∏ n ∈ Finset.range (2 * N), (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1))))
      (∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) := by
    have h2 : 2 * N = N + N := by omega
    rw [h2, Finset.prod_range_add]
    simpa [mul_one] using eqLe_mul (eqLe_refl d _)
      (eqLe_prod_one_eq_one (Finset.range N) d _ fun i _ =>
        eqLe_one_sub_X_pow d (2 * (N + i + 1)) (by omega))
  have hcomb : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d
      ((∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) *
        ((∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
          ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))
      ((∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) * 1) := by
    have hre1 : (fun (d : ℕ) (f g : (PowerSeries ℤ)) => ∀ m ≤ d, PowerSeries.coeff m f = PowerSeries.coeff m g) d
        ((∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) *
          ((∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
            ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))))
        ((∏ n ∈ Finset.range (2 * N), (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
          ((∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) *
            ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1))))) := by
      have hcomm : (∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) *
          ((∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
            ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) =
          (∏ n ∈ Finset.range N, (1 + (PowerSeries.X : PowerSeries ℤ) ^ (n + 1))) *
            ((∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * n + 1))) *
              ∏ n ∈ Finset.range N, (1 - (PowerSeries.X : PowerSeries ℤ) ^ (2 * (n + 1)))) := by ring
      rw [hcomm]
      exact eqLe_mul (eqLe_symm htail_plus) (eqLe_refl _ _)
    rw [← hprod_split, hprod_diff] at hre1
    simpa [mul_one] using eqLe_trans hre1 htail_even
  exact eqLe_mul_left_cancel
    (constantCoeff_prod_one_sub _ _ fun i _ => by omega) hcomb



lemma symm_theta (N : ℕ) :
    (∑ z ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
      C ((-1 : ℤ)^z.natAbs) * X^(z.natAbs^2)) =
    1 + C (2 : ℤ) * ∑ j ∈ Finset.Icc 1 N, C ((-1 : ℤ)^j) * X^(j^2) := by
  induction N with
  | zero => simp
  | succ N ih =>
    have e : Finset.Icc (-((N+1 : ℕ) : ℤ)) ((N+1 : ℕ) : ℤ) =
        insert (-((N+1 : ℕ) : ℤ)) (insert ((N+1 : ℕ) : ℤ) (Finset.Icc (-(N:ℤ)) (N:ℤ))) := by
      ext z; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
    have e' : Finset.Icc 1 (N+1) = insert (N+1) (Finset.Icc 1 N) := by
      ext j; simp only [Finset.mem_insert,Finset.mem_Icc]; omega
    rw [e,e',Finset.sum_insert (by simp only [Finset.mem_insert,Finset.mem_Icc]; omega),
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),ih,
      Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
    simp only [Int.natAbs_neg,Int.natAbs_natCast,map_ofNat]
    ring

lemma theta (d : ℕ) : ∃ N : ℕ,
    ∀ m ≤ d, coeff m ((PowerSeries.mk fun i => (strictPartitionCount i : ℤ)) *
      (1 + C (2 : ℤ) * ∑ j ∈ Finset.Icc 1 N, C ((-1 : ℤ)^j) * X^(j^2))) =
      coeff m (pentagonalSeries ℤ) := by
  let Q := PowerSeries.mk fun i => (strictPartitionCount i : ℤ)
  have hp : HasProd (fun i : ℕ => 1 + (X : PowerSeries ℤ)^(i+1)) Q := by
    simpa [Q,strictPartitionCount,Nat.Partition.countRestricted_two,Finset.sum_range_succ]
      using Nat.Partition.hasProd_powerSeriesMk_card_countRestricted ℤ (m := 2) (by decide)
  have stable (f : ℕ → PowerSeries ℤ) (a : PowerSeries ℤ) (h : HasProd f a) :
      ∀ᶠ N in atTop, ∀ m ≤ d, coeff m (∏ i ∈ Finset.range N, f i) = coeff m a := by
    have hh := (WithPiTopology.tendsto_iff_coeff_tendsto ℤ _ _ _).mp h.tendsto_prod_nat
    have hh' (m : ℕ) : ∀ᶠ N in atTop, coeff m (∏ i ∈ Finset.range N, f i) = coeff m a := by
      simpa using hh m
    induction d with
    | zero =>
      filter_upwards [hh' 0] with N hN m hm
      obtain rfl : m = 0 := by omega
      exact hN
    | succ d ih =>
      filter_upwards [ih,hh' (d+1)] with N hu hv m hm
      rcases Nat.eq_or_lt_of_le hm with rfl | hl
      · exact hv
      exact hu m (by omega)
  have two : Tendsto (fun N : ℕ => 2*N) atTop atTop :=
    tendsto_atTop_mono (fun n => show n ≤ 2*n by omega) tendsto_id
  obtain ⟨N,hn,hp',he⟩ := ((eventually_gt_atTop d).and ((stable _ _ hp).and
    (two.eventually (stable _ _ (WithPiTopology.hasProd_one_sub_X_pow ℤ))))).exists
  refine ⟨N, ?_⟩
  have g := eqLe_mono (show d ≤ 2*N by omega) (gauss_phi_neg N)
  rw [symm_theta, Finset.prod_pow] at g
  have gg := eqLe_mul (eqLe_symm hp') (eqLe_symm g)
  intro m hm
  rw [gg m hm,← he m hm,prod_one_sub_split]
  let a := ∏ i ∈ Finset.range N, (1 + (X : PowerSeries ℤ)^(i+1))
  let b := ∏ i ∈ Finset.range N, (1 - (X : PowerSeries ℤ)^(2*i+1))
  let c := ∏ i ∈ Finset.range N, (1 - (X : PowerSeries ℤ)^(2*(i+1)))
  change coeff m (a * (c * b^2)) = coeff m (b*c)
  rw [show a * (c * b^2) = a*b*(b*c) by ring]
  simpa only [one_mul] using eqLe_mul (euler_odd_distinct d N hn) (eqLe_refl d (b*c)) m hm

/-- Outside two binary quadratic forms the strict partition number vanishes mod 8.
Expand the reciprocal of the theta factor to second order. The off-diagonal
terms in the square come in pairs, and the diagonal produces twice a square. -/
theorem eight (n : ℕ) (h : ¬ ∃ j : ℤ, ∃ t : ℕ,
    n = pentagonal j + t^2 ∨ n = pentagonal j + 2*t^2) :
    8 ∣ strictPartitionCount n := by
  let E := pentagonalSeries ℤ
  let Q := PowerSeries.mk fun i => (strictPartitionCount i : ℤ)
  let v (i : ℕ) := C ((-1 : ℤ)^i) * X^(i^2)
  have hz (k : ℕ) (a : ℤ) (hk : ∀ j : ℤ, n ≠ pentagonal j + k) :
      coeff n (E * (C a * X^k)) = 0 := by
    rw [← mul_assoc,coeff_mul_X_pow']
    split
    · rename_i hl
      rw [coeff_mul_C,show coeff (n-k) E = 0 from coeff_pentagonalSeries_eq_zero _ (by
        rintro ⟨j,hj⟩
        exact hk j (by omega)),zero_mul]
    rfl
  have he : coeff n E = 0 := by
    apply coeff_pentagonalSeries_eq_zero
    rintro ⟨j,hj⟩
    exact h ⟨j,0,Or.inl (by simpa using hj.symm)⟩
  have hinv (s : Finset ℕ) :
      coeff n (E * ∑ i ∈ s, v i) = 0 ∧ 2 ∣ coeff n (E * (∑ i ∈ s, v i)^2) := by
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      have ha : coeff n (E * v i) = 0 :=
        hz _ _ (fun j hj => h ⟨j,i,Or.inl hj⟩)
      have hb : coeff n (E * v i ^ 2) = 0 := by
        dsimp only [v]
        rw [mul_pow,← map_pow,← pow_mul (X : PowerSeries ℤ),mul_comm (i^2) 2]
        exact hz _ _ (fun j hj => h ⟨j,i,Or.inr hj⟩)
      rw [Finset.sum_insert hi]
      let V := ∑ j ∈ s, v j
      constructor
      · rw [mul_add,map_add,ha,ih.1,add_zero]
      rw [show E * (v i + V)^2 =
        E * v i^2 + E * V^2 + C (2 : ℤ) * (E * v i * V) by rw [map_ofNat]; ring,
        map_add,map_add,hb,zero_add,coeff_C_mul]
      exact dvd_add ih.2 (dvd_mul_right _ _)
  obtain ⟨N,ht⟩ := theta n
  let U := ∑ i ∈ Finset.Icc 1 N, v i
  have hs : ∀ m ≤ n, coeff m (Q * (1 + C (2 : ℤ) * U)) = coeff m E := ht
  let W := (1 : PowerSeries ℤ) - C (2 : ℤ) * U + C (4 : ℤ) * U^2
  have hc := eqLe_mul hs (eqLe_refl n W) n le_rfl
  have h1 : Q * (1 + C (2 : ℤ) * U) * W = Q + C (8 : ℤ) * (Q * U^3) := by
    dsimp only [W]; simp only [map_ofNat]; ring
  have h2 : E * W = E - C (2 : ℤ) * (E * U) + C (4 : ℤ) * (E * U^2) := by
    dsimp only [W]; ring
  have hu : coeff n (E*U) = 0 ∧ 2 ∣ coeff n (E * U^2) := hinv _
  rw [h1,h2,map_add,map_add,map_sub,he,coeff_C_mul,coeff_C_mul,coeff_C_mul,hu.1] at hc
  rw [show coeff n Q = (strictPartitionCount n : ℤ) by simp [Q]] at hc
  obtain ⟨k,hk⟩ := hu.2
  omega

theorem eight_of_17 (n : ℕ) (h : 17 ∣ 24*n+1) (hn : ¬ 289 ∣ 24*n+1) :
    8 ∣ strictPartitionCount n := by
  apply eight
  rintro ⟨j,t,ht⟩
  have aux (c : ℤ) (hc : c = 24 ∨ c = 48)
      (e : 24*(n:ℤ)+1 = (6*j-1)^2 + c*(t:ℤ)^2) : False := by
    have test : ∀ a b : ZMod 17, a^2 + 24*b^2 = 0 ∨ a^2 + 48*b^2 = 0 →
        a = 0 ∧ b = 0 := by decide +kernel
    have hz : ((24*(n:ℤ)+1 : ℤ) : ZMod 17) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      exact_mod_cast h
    rw [e] at hz
    push_cast at hz
    have pair := test ((6*j-1 : ℤ) : ZMod 17) (t : ZMod 17) (by
      push_cast
      rcases hc with rfl | rfl
      · left; exact_mod_cast hz
      · right; exact_mod_cast hz)
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd,ZMod.natCast_eq_zero_iff] at pair
    obtain ⟨a,ha⟩ := pair.1
    obtain ⟨b,hb⟩ := pair.2
    have dd : (289 : ℤ) ∣ 24*(n:ℤ)+1 := by
      refine ⟨a^2+c*b^2,?_⟩
      rw [e,ha,hb]
      push_cast
      ring
    exact hn (by exact_mod_cast dd)
  rcases ht with rfl | rfl
  · apply aux 24 (Or.inl rfl)
    push_cast
    linear_combination 12 * two_mul_natCast_pentagonal j
  apply aux 48 (Or.inr rfl)
  push_cast
  linear_combination 12 * two_mul_natCast_pentagonal j

theorem window (p q : ℕ) (hq : 8 ∣ q) (hq' : 0 < q) (hp : p % 8 = 3 ∨ p % 8 = 5) :
    2 ≤ p % q ∧ p % q + 2 ≤ q := by
  have hm := Nat.mod_mod_of_dvd p hq
  have := Nat.mod_lt p hq'
  omega

end SunResidue

open OMA.S_oeis_a000009 OMA.R_oeis_a000009_R8

/-- Only indices represented by one of two quadratic forms need the original test. -/
def H1 : Prop :=
  ∀ n : ℕ, 16384 ≤ n → (n ∈ Set.range pentagonal ∨ partitionCount n % 2 = 1) →
    (∃ j : ℤ, ∃ t : ℕ, n = pentagonal j + t^2 ∨ n = pentagonal j + 2*t^2) →
    2 ≤ partitionCount n % strictPartitionCount n ∧
      partitionCount n % strictPartitionCount n + 2 ≤ strictPartitionCount n

/-- On the complement only one signed test survives. Strip a factor of eight. -/
def H2 : Prop :=
  ∀ n : ℕ, 16384 ≤ n →
    (¬ ∃ j : ℤ, ∃ t : ℕ, n = pentagonal j + t^2 ∨ n = pentagonal j + 2*t^2) →
    ∀ a ∈ ({1,7} : Finset ℕ), partitionCount n % 8 = a →
      ¬ strictPartitionCount n / 8 ∣ (partitionCount n + a / 7) / 8

theorem main : H1 → H2 → OMA.R_oeis_a000009_R8.H3 := by
  intro h1 h2 n hn hw
  by_cases small : n < 16384
  · exact SunResidue.checked n (by omega) small
  by_cases rep : ∃ j : ℤ, ∃ t : ℕ, n = pentagonal j + t^2 ∨ n = pentagonal j + 2*t^2
  · exact h1 n (by omega) hw rep
  have hp : partitionCount n % 2 = 1 := hw.resolve_left (by
    rintro ⟨j,hj⟩
    exact rep ⟨j,0,Or.inl (by simpa using hj.symm)⟩)
  have hq := SunResidue.eight n rep
  have big := three_le_strictPartitionCount n (by omega)
  by_cases easy : partitionCount n % 8 = 3 ∨ partitionCount n % 8 = 5
  · exact SunResidue.window _ _ hq (by omega) easy
  have strip (x : ℕ) (hx : strictPartitionCount n ∣ x) :
      strictPartitionCount n / 8 ∣ x / 8 := by
    obtain ⟨k,rfl⟩ := hx
    refine ⟨k,?_⟩
    rw [mul_comm, Nat.mul_div_assoc _ hq, mul_comm]
  apply (three_iff_mod _ _ (partitionCount_pos n) big).mp
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · have := dvd_trans hq h
    omega
  · have := dvd_trans hq h
    apply h2 n (by omega) rep 1 (by simp) (by omega)
    convert strip _ h using 1
    omega
  have := dvd_trans hq h
  exact h2 n (by omega) rep 7 (by simp) (by omega) (strip _ h)

end OMA.R_oeis_a000009_R8_H3_R2
