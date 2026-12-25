import OMAReductions.R_oeis_a234567_R1_H3_R1
import Mathlib

-- Step oeis-a234567.R1.H3.R1.H1
-- Credit: @Falcury

/-
A234567(i) on 728..14304. Eleven prime values of p suffice.
The partition counts come from a single inverse of Euler's pentagonal
series in base 2^384, with coefficient bounds checked after inversion.
Lucas certificates give primality. For each n the data records a suggested
k in a 14-bit slot, least significant slot first. The checker reconstructs
both summands and their totients, checks the sum and recovers p.
Proper divisors independently certify the sharp starting point a(727)=0.
-/

namespace OMA.Range234567

def countPart := OMA.S_oeis_a234567.P

open PowerSeries Filter
open scoped PowerSeries.WithPiTopology
-- Packed Euler certificate by @Falcury, adapted from my proof for A000009.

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
    let P := PowerSeries.mk fun n => (countPart n : ℤ)
    P * pentagonalSeries ℤ = 1 := by
  intro P
  let G (i : ℕ) := 1 + ∑' j : ℕ, (X : PowerSeries ℤ) ^ ((i + 1) * (j + 1))
  have gp : HasProd G P := by
    have h := Nat.Partition.hasProd_genFun (fun _ _ => (1 : ℤ))
    have hg : Nat.Partition.genFun (fun _ _ => (1 : ℤ)) = P := by
      ext n
      simp [P,countPart,OMA.S_oeis_a234567.P,Finsupp.prod]
    simpa only [hg,PowerSeries.smul_eq_C_mul,map_one,one_mul,G] using h
  have inv (i : ℕ) : G i * (1 - X ^ (i + 1)) = 1 := by
    let f := (X : PowerSeries ℤ) ^ (i + 1)
    have hc : f.constantCoeff = 0 := by simp [f]
    have hs := WithPiTopology.summable_pow_of_constantCoeff_eq_zero hc
    have he := WithPiTopology.tsum_pow_mul_one_sub_of_constantCoeff_eq_zero hc
    have e : G i = ∑' j : ℕ, f ^ j := by
      rw [hs.tsum_eq_zero_add]; simp [G,f,pow_mul]
    rw [e]; exact he
  have h := gp.mul (WithPiTopology.hasProd_one_sub_X_pow ℤ)
  simp only [inv] at h
  exact h.unique hasProd_one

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

def safe (w N : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (N*x+1 < (1 <<< w))
  | k+1, x =>
    let v := w*(1 <<< k)
    safe w N k (x &&& ((1 <<< v)-1)) && safe w N k (x >>> v)

lemma verify (w N : ℕ) (np : 0 < N) : ∀ k x, safe w N k x = true → ∀ i < 2^k,
    N*(x / (2^w)^i % (2^w))+1 < 2^w := by
  intro k
  induction k with
  | zero =>
    intro x h i hi
    have iz : i = 0 := by simpa using hi
    simp only [safe,decide_eq_true_eq,Nat.shiftLeft_eq,one_mul] at h
    have xl : x < 2^w := by nlinarith
    simpa only [iz,pow_zero,Nat.div_one,Nat.mod_eq_of_lt xl] using h
  | succ k ih =>
    intro x h i hi
    simp only [safe,Bool.and_eq_true,Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,
      Nat.shiftRight_eq_div_pow] at h
    simp only [pow_mul] at h
    by_cases small : i < 2^k
    · have red (a : ℕ) : a % (2^w)^(2^k) / (2^w)^i % (2^w) = a / (2^w)^i % (2^w) := by
        rw [← Nat.mod_mul_right_div_self,← pow_succ,Nat.mod_mod_of_dvd _ (pow_dvd_pow _ small),
          pow_succ,Nat.mod_mul_right_div_self]
      simpa only [red] using ih _ h.1 i small
    rw [pow_succ] at hi
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt small)
    rw [pow_add,← Nat.div_div_eq_div_mul]
    exact ih _ h.2 j (by omega)

lemma mask (w N x y : ℕ) (h : x &&& ((1 <<< (w*N))-1) = y) :
    (x : ZMod ((2^w)^N)) = (y : ZMod ((2^w)^N)) := by
  rw [Nat.shiftLeft_eq,one_mul,Nat.and_two_pow_sub_one_eq_mod,pow_mul] at h
  rw [← h,ZMod.natCast_mod]

def euler (w N R : ℕ) : ℕ :=
  let z := ((List.range (2*R+1)).map (fun i : ℕ =>
    let j : ℤ := (i:ℤ) - R
    let g := 1 * pentagonal j
    if g < N then (if j%2 = 0 then (1:ℤ) else -1) *
      ((1 <<< (w*g) : ℕ) : ℤ) else 0)).sum
  (z % (((2^w)^N : ℕ):ℤ)).toNat

def packed (w k R : ℕ) : ℕ :=
  let d := euler w (2^k) R
  (List.range k).foldl (fun x i =>
    let m := 1 <<< (w*(2 <<< i))
    (x*(m+2-((x*(d &&& (m-1))) &&& (m-1)))) &&& (m-1)) 1

lemma readTable (w k R x : ℕ) (wp : 0 < w) (size : 2^k ≤ R^2)
    (check : (x * euler w (2^k) R) &&& ((1 <<< (w*2^k))-1) = 1)
    (hs : safe w (2^k) k x = true) (n : ℕ) (hn : n < 2^k) :
    countPart n = x / (2^w)^n % (2^w) := by
  let N := 2^k
  have np : 0 < N := by unfold N; positivity
  have hD := sparse w N R 1 size (by decide) (pentagonalSeries ℤ)
    (by intro j; rw [one_mul,coeff_pentagonalSeries_pentagonal,Int.cast_id])
    (by intro i he; exact coeff_pentagonalSeries_eq_zero _ (by simpa [Set.mem_range] using he))
  let B := 2^w
  have bp : 1 < B := one_lt_pow₀ (by decide) wp.ne'
  let P := PowerSeries.mk fun n => (countPart n : ℤ)
  let A (t : ℕ) := PowerSeries.mk fun i => Int.ofNat (t / B^i % B)
  have bd (t : ℕ) (h : ∀ i < N, N * (t / B^i % B) + 1 < B) (i) (hi : i < N) :
      (N : ℤ) * |coeff i (A t)| + 1 < B := by
    rw [show coeff i (A t) = ((t / B^i % B : ℕ) : ℤ) from coeff_mk _ _,abs_of_nonneg (by positivity)]
    exact_mod_cast h i hi
  have h1 := mask w N _ _ check
  change (euler w N R : ZMod ((2^w)^N)) = _ at hD
  rw [Nat.cast_mul,mul_comm,hD,Nat.cast_one] at h1
  have cx := recover B N bp (pentagonalSeries ℤ) 1 (A x) P series pent_small
    (by intro i; simp [coeff_one]; split <;> norm_num)
    (bd x (verify w N np k x hs)) (by
      have u : trunc N (1 : PowerSeries ℤ) = 1 := by
        have ht : trunc (N-1+1) (1 : PowerSeries ℤ) = 1 := trunc_one (N-1)
        rwa [Nat.sub_add_cancel np] at ht
      unfold A; rw [digits,u,Polynomial.eval₂_one]; exact h1)
  have a := cx n hn
  unfold P A at a
  rw [mul_one,coeff_mk,coeff_mk] at a
  exact (Int.ofNat_injective a).symm

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem readCount (i : ℕ) (hi : i < 8192) :
    countPart i = packed 384 13 91 / (2^384)^i % (2^384) :=
  readTable 384 13 91 _ (by decide) (by decide) (by decide +kernel) (by decide +kernel) i hi

-- Earlier binary checker used as a reference for the base-128 variant.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/532f0fd383ae07d61aa92e09a48d7f1e619ec669/proofs/oeis-a236439.R1.H1.lean
-- Credit: @Qwer2077 (earlier checker), @Falcury (base 128, witness search, interval proof)

def small (m : ℕ) : Bool :=
  if m ≤ 46 then decide m.Prime
  else if m ≤ 2048 then m.gcd (Nat.factorial 46) == 1
  else decide (m < 4194304) && (m.gcd (Nat.factorial 2048) == 1)

theorem by_factorial {m b : ℕ} (hm : 1 < m) (hlim : m < b*b)
    (hg : m.gcd (Nat.factorial b) = 1) : m.Prime := by
  have low := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp
    (show m.Coprime (Nat.factorial b) from hg)
  by_contra hn
  have high := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  rw [pow_two] at high
  exact (not_le_of_gt hlim) ((Nat.mul_le_mul low.le low.le).trans high)

theorem small_sound (m : ℕ) (h : small m = true) : m.Prime := by
  unfold small at h
  split_ifs at h
  · exact of_decide_eq_true h
  · exact by_factorial (b := 46) (by omega) (by omega) (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact by_factorial (b := 2048) (by omega) h.1 h.2

-- Adapted from @Coglizer's Lucas checker for A234567 H1.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8c54f13ed2e2d47430b6ee2940f9b766ae1cdb5/proofs/oeis-a234567.R1.H1.lean (via LTS Wiki)
-- Credit: @Coglizer
-- Lucas certificate helpers adapted from @kimihiro64, with credit to @i-kacba.
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a350132.R1.H1.R1.lean
-- https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a253176.R1.lean

private def modPower (a n m : ℕ) : ℕ :=
  Nat.binaryRec (motive := fun _ => ℕ) (1 % m)
    (fun b _ t => (if b then a * (t * t) else t * t) % m) n

private theorem cast_modPower (a n m : ℕ) :
    (modPower a n m : ZMod m) = (a : ZMod m) ^ n := by
  induction n using Nat.binaryRec with
  | zero => simp [modPower, ZMod.natCast_mod]
  | bit b n ih =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    change (((if b then a * (modPower a n m * modPower a n m)
      else modPower a n m * modPower a n m) % m : ℕ) : ZMod m) =
      (a : ZMod m) ^ (n.bit b)
    rw [ZMod.natCast_mod]
    cases b
    · simp [Nat.bit, two_mul, pow_add, ih]
    · simp [Nat.bit, pow_add, ih, mul_comm, pow_mul, pow_two]

private theorem modPower_lt (a n m : ℕ) (hm : 0 < m) : modPower a n m < m := by
  induction n using Nat.binaryRec with
  | zero => exact Nat.mod_lt _ hm
  | bit b n _ =>
    unfold modPower
    rw [Nat.binaryRec_eq b n (Or.inl (by
      change ((1 % m) * (1 % m)) % m = 1 % m
      simpa only [one_mul] using (Nat.mul_mod 1 1 m).symm))]
    exact Nat.mod_lt _ hm

private theorem mem_prime_factors {q : ℕ} (hq : q.Prime) (factors : List ℕ)
    (hf : ∀ d ∈ factors, Nat.Prime d) (h : q ∣ factors.prod) : q ∈ factors := by
  induction factors with
  | nil => exact (hq.not_dvd_one h).elim
  | cons d ds ih =>
    rcases hq.dvd_mul.mp (show q ∣ d * ds.prod from h) with hd | hd
    · exact List.mem_cons.mpr (Or.inl
        ((Nat.prime_dvd_prime_iff_eq hq (hf d (by simp))).mp hd))
    · exact List.mem_cons.mpr (Or.inr (ih (fun x hx => hf x (by simp [hx])) hd))

private theorem prime_from_factors (N a : ℕ) (factors : List ℕ) (hN : 1 < N)
    (hprod : factors.prod = N - 1) (hf : ∀ d ∈ factors, Nat.Prime d)
    (hfirst : modPower a (N - 1) N = 1)
    (hrest : ∀ d ∈ factors, modPower a ((N - 1) / d) N ≠ 1) : N.Prime := by
  apply lucas_primality N (a : ZMod N)
  · simpa only [hfirst, Nat.cast_one] using (cast_modPower a (N - 1) N).symm
  · intro q hq hd hpow
    have hmem := mem_prime_factors hq factors hf (hprod.symm ▸ hd)
    have hcast : (modPower a ((N - 1) / q) N : ZMod N) = (1 : ℕ) := by
      rw [cast_modPower, Nat.cast_one, hpow]
    have hcong := (ZMod.natCast_eq_natCast_iff _ _ _).mp hcast
    have hlt : modPower a ((N - 1) / q) N < N := modPower_lt a _ N (by omega)
    exact hrest q hmem (by
      simpa only [Nat.ModEq, Nat.mod_eq_of_lt hlt,
        Nat.mod_eq_of_lt hN] using hcong)

private theorem primePacked (N b : ℕ) (fs : List ℕ) (hN : 1<N)
    (hprod : fs.prod=N-1) (hprime : ∀ q ∈ fs, q.Prime)
    (hfirst : modPower b (N-1) N=1)
    (hrest : fs.all (fun q => decide (modPower b ((N-1)/q) N ≠ 1)) = true) : N.Prime := by
  apply prime_from_factors N b fs hN hprod hprime hfirst
  intro q hq
  exact of_decide_eq_true ((List.all_eq_true.mp hrest) q hq)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime7935913663 : Nat.Prime 7935913663 := by
  apply primePacked 7935913663 3 [2, 3, 3701, 357377] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 3701, 357377] : List ℕ) := by
      have h : ([2, 3, 3701, 357377] : List ℕ).all (fun t => ([2, 3, 3701, 357377] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime190461927913 : Nat.Prime 190461927913 := by
  apply primePacked 190461927913 5 [2, 2, 2, 3, 7935913663] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 7935913663] : List ℕ) := by
      have h : ([2, 2, 2, 3, 7935913663] : List ℕ).all (fun t => ([2, 3, 7935913663] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime7935913663
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime790738119649411319 : Nat.Prime 790738119649411319 := by
  apply primePacked 790738119649411319 7 [2, 7, 11, 26959, 190461927913] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 7, 11, 26959, 190461927913] : List ℕ) := by
      have h : ([2, 7, 11, 26959, 190461927913] : List ℕ).all (fun t => ([2, 7, 11, 26959, 190461927913] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime190461927913
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime4784593081 : Nat.Prime 4784593081 := by
  apply primePacked 4784593081 13 [2, 2, 2, 3, 5, 103, 521, 743] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 103, 521, 743] : List ℕ) := by
      have h : ([2, 2, 2, 3, 5, 103, 521, 743] : List ℕ).all (fun t => ([2, 3, 5, 103, 521, 743] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime2058791472042884901563 : Nat.Prime 2058791472042884901563 := by
  apply primePacked 2058791472042884901563 2 [2, 47, 59, 67, 1158011, 4784593081] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 47, 59, 67, 1158011, 4784593081] : List ℕ) := by
      have h : ([2, 47, 59, 67, 1158011, 4784593081] : List ℕ).all (fun t => ([2, 47, 59, 67, 1158011, 4784593081] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime4784593081
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime31858219 : Nat.Prime 31858219 := by
  apply primePacked 31858219 2 [2, 3, 3, 3, 7, 271, 311] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 7, 271, 311] : List ℕ) := by
      have h : ([2, 3, 3, 3, 7, 271, 311] : List ℕ).all (fun t => ([2, 3, 7, 271, 311] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime318582191 : Nat.Prime 318582191 := by
  apply primePacked 318582191 13 [2, 5, 31858219] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 31858219] : List ℕ) := by
      have h : ([2, 5, 31858219] : List ℕ).all (fun t => ([2, 5, 31858219] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime31858219
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime27833079238879849385687 : Nat.Prime 27833079238879849385687 := by
  apply primePacked 27833079238879849385687 5 [2, 109, 109, 181, 457, 44449, 318582191] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 109, 181, 457, 44449, 318582191] : List ℕ) := by
      have h : ([2, 109, 109, 181, 457, 44449, 318582191] : List ℕ).all (fun t => ([2, 109, 181, 457, 44449, 318582191] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime318582191
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime860851091 : Nat.Prime 860851091 := by
  apply primePacked 860851091 7 [2, 5, 11, 31, 252449] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 11, 31, 252449] : List ℕ) := by
      have h : ([2, 5, 11, 31, 252449] : List ℕ).all (fun t => ([2, 5, 11, 31, 252449] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime3932119858573793 : Nat.Prime 3932119858573793 := by
  apply primePacked 3932119858573793 3 [2, 2, 2, 2, 2, 349, 409, 860851091] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 349, 409, 860851091] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 349, 409, 860851091] : List ℕ).all (fun t => ([2, 349, 409, 860851091] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime860851091
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime8121368081058512888507057 : Nat.Prime 8121368081058512888507057 := by
  apply primePacked 8121368081058512888507057 3 [2, 2, 2, 2, 601, 214787, 3932119858573793] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 601, 214787, 3932119858573793] : List ℕ) := by
      have h : ([2, 2, 2, 2, 601, 214787, 3932119858573793] : List ℕ).all (fun t => ([2, 601, 214787, 3932119858573793] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime3932119858573793
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime15327601 : Nat.Prime 15327601 := by
  apply primePacked 15327601 17 [2, 2, 2, 2, 3, 5, 5, 53, 241] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 53, 241] : List ℕ) := by
      have h : ([2, 2, 2, 2, 3, 5, 5, 53, 241] : List ℕ).all (fun t => ([2, 3, 5, 53, 241] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime25606964587 : Nat.Prime 25606964587 := by
  apply primePacked 25606964587 2 [2, 3, 7, 7, 199, 437681] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 7, 199, 437681] : List ℕ) := by
      have h : ([2, 3, 7, 7, 199, 437681] : List ℕ).all (fun t => ([2, 3, 7, 199, 437681] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime59561799629363 : Nat.Prime 59561799629363 := by
  apply primePacked 59561799629363 2 [2, 1163, 25606964587] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 1163, 25606964587] : List ℕ) := by
      have h : ([2, 1163, 25606964587] : List ℕ).all (fun t => ([2, 1163, 25606964587] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime25606964587
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime811231710951924061 : Nat.Prime 811231710951924061 := by
  apply primePacked 811231710951924061 2 [2, 2, 3, 5, 227, 59561799629363] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 227, 59561799629363] : List ℕ) := by
      have h : ([2, 2, 3, 5, 227, 59561799629363] : List ℕ).all (fun t => ([2, 3, 5, 227, 59561799629363] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime59561799629363
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime675004412390512738195023734124239 : Nat.Prime 675004412390512738195023734124239 := by
  apply primePacked 675004412390512738195023734124239 7 [2, 1069, 25391, 15327601, 811231710951924061] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 1069, 25391, 15327601, 811231710951924061] : List ℕ) := by
      have h : ([2, 1069, 25391, 15327601, 811231710951924061] : List ℕ).all (fun t => ([2, 1069, 25391, 15327601, 811231710951924061] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime15327601
    · exact prime811231710951924061
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime104489153 : Nat.Prime 104489153 := by
  apply primePacked 104489153 3 [2, 2, 2, 2, 2, 2, 157, 10399] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 157, 10399] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 2, 157, 10399] : List ℕ).all (fun t => ([2, 157, 10399] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime52453913 : Nat.Prime 52453913 := by
  apply primePacked 52453913 3 [2, 2, 2, 7, 7, 133811] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 7, 133811] : List ℕ) := by
      have h : ([2, 2, 2, 7, 7, 133811] : List ℕ).all (fun t => ([2, 7, 133811] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime71163550392719465977 : Nat.Prime 71163550392719465977 := by
  apply primePacked 71163550392719465977 10 [2, 2, 2, 3, 541, 52453913, 104489153] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 541, 52453913, 104489153] : List ℕ) := by
      have h : ([2, 2, 2, 3, 541, 52453913, 104489153] : List ℕ).all (fun t => ([2, 3, 541, 52453913, 104489153] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime52453913
    · exact prime104489153
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime445219909 : Nat.Prime 445219909 := by
  apply primePacked 445219909 6 [2, 2, 3, 7, 47, 112771] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 7, 47, 112771] : List ℕ) := by
      have h : ([2, 2, 3, 7, 47, 112771] : List ℕ).all (fun t => ([2, 3, 7, 47, 112771] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime4452199091 : Nat.Prime 4452199091 := by
  apply primePacked 4452199091 2 [2, 5, 445219909] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 445219909] : List ℕ) := by
      have h : ([2, 5, 445219909] : List ℕ).all (fun t => ([2, 5, 445219909] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime445219909
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime1398703012615213588677365804960180341 : Nat.Prime 1398703012615213588677365804960180341 := by
  apply primePacked 1398703012615213588677365804960180341 6 [2, 2, 3, 5, 7, 23, 457, 4452199091, 71163550392719465977] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 7, 23, 457, 4452199091, 71163550392719465977] : List ℕ) := by
      have h : ([2, 2, 3, 5, 7, 23, 457, 4452199091, 71163550392719465977] : List ℕ).all (fun t => ([2, 3, 5, 7, 23, 457, 4452199091, 71163550392719465977] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime4452199091
    · exact prime71163550392719465977
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime5394986083 : Nat.Prime 5394986083 := by
  apply primePacked 5394986083 2 [2, 3, 3, 3539, 84691] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 3539, 84691] : List ℕ) := by
      have h : ([2, 3, 3, 3539, 84691] : List ℕ).all (fun t => ([2, 3, 3539, 84691] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime87439075090640011 : Nat.Prime 87439075090640011 := by
  apply primePacked 87439075090640011 7 [2, 3, 3, 5, 101, 1783, 5394986083] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 101, 1783, 5394986083] : List ℕ) := by
      have h : ([2, 3, 3, 5, 101, 1783, 5394986083] : List ℕ).all (fun t => ([2, 3, 5, 101, 1783, 5394986083] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime5394986083
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime21951263 : Nat.Prime 21951263 := by
  apply primePacked 21951263 5 [2, 383, 28657] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 383, 28657] : List ℕ) := by
      have h : ([2, 383, 28657] : List ℕ).all (fun t => ([2, 383, 28657] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime25551270133 : Nat.Prime 25551270133 := by
  apply primePacked 25551270133 2 [2, 2, 3, 97, 21951263] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 97, 21951263] : List ℕ) := by
      have h : ([2, 2, 3, 97, 21951263] : List ℕ).all (fun t => ([2, 3, 97, 21951263] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime21951263
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime16193798232344933888778097136641377589301 : Nat.Prime 16193798232344933888778097136641377589301 := by
  apply primePacked 16193798232344933888778097136641377589301 2 [2, 2, 5, 5, 47, 1607, 959659, 25551270133, 87439075090640011] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 47, 1607, 959659, 25551270133, 87439075090640011] : List ℕ) := by
      have h : ([2, 2, 5, 5, 47, 1607, 959659, 25551270133, 87439075090640011] : List ℕ).all (fun t => ([2, 5, 47, 1607, 959659, 25551270133, 87439075090640011] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime25551270133
    · exact prime87439075090640011
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime3569539 : Nat.Prime 3569539 := by
  apply primePacked 3569539 3 [2, 3, 7, 37, 2297] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 7, 37, 2297] : List ℕ) := by
      have h : ([2, 3, 7, 37, 2297] : List ℕ).all (fun t => ([2, 3, 7, 37, 2297] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime86078275343 : Nat.Prime 86078275343 := by
  apply primePacked 86078275343 5 [2, 181, 281, 593, 1427] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 181, 281, 593, 1427] : List ℕ) := by
      have h : ([2, 181, 281, 593, 1427] : List ℕ).all (fun t => ([2, 181, 281, 593, 1427] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime174738898946291 : Nat.Prime 174738898946291 := by
  apply primePacked 174738898946291 2 [2, 5, 7, 29, 86078275343] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 7, 29, 86078275343] : List ℕ) := by
      have h : ([2, 5, 7, 29, 86078275343] : List ℕ).all (fun t => ([2, 5, 7, 29, 86078275343] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime86078275343
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime95451915624414925786151647 : Nat.Prime 95451915624414925786151647 := by
  apply primePacked 95451915624414925786151647 5 [2, 3, 19, 34847, 137507, 174738898946291] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 19, 34847, 137507, 174738898946291] : List ℕ) := by
      have h : ([2, 3, 19, 34847, 137507, 174738898946291] : List ℕ).all (fun t => ([2, 3, 19, 34847, 137507, 174738898946291] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime174738898946291
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime527380621 : Nat.Prime 527380621 := by
  apply primePacked 527380621 7 [2, 2, 3, 5, 13, 676129] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 13, 676129] : List ℕ) := by
      have h : ([2, 2, 3, 5, 13, 676129] : List ℕ).all (fun t => ([2, 3, 5, 13, 676129] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime9397922666221 : Nat.Prime 9397922666221 := by
  apply primePacked 9397922666221 6 [2, 2, 3, 3, 3, 3, 5, 11, 527380621] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 11, 527380621] : List ℕ) := by
      have h : ([2, 2, 3, 3, 3, 3, 5, 11, 527380621] : List ℕ).all (fun t => ([2, 3, 5, 11, 527380621] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime527380621
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime204931453786129197483756438132982529754356479553 : Nat.Prime 204931453786129197483756438132982529754356479553 := by
  apply primePacked 204931453786129197483756438132982529754356479553 3 [2, 2, 2, 2, 2, 2, 3569539, 9397922666221, 95451915624414925786151647] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3569539, 9397922666221, 95451915624414925786151647] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 2, 3569539, 9397922666221, 95451915624414925786151647] : List ℕ).all (fun t => ([2, 3569539, 9397922666221, 95451915624414925786151647] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact prime3569539
    · exact prime9397922666221
    · exact prime95451915624414925786151647
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime1238210873 : Nat.Prime 1238210873 := by
  apply primePacked 1238210873 3 [2, 2, 2, 151, 1025009] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 151, 1025009] : List ℕ) := by
      have h : ([2, 2, 2, 151, 1025009] : List ℕ).all (fun t => ([2, 151, 1025009] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime2476421747 : Nat.Prime 2476421747 := by
  apply primePacked 2476421747 2 [2, 1238210873] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 1238210873] : List ℕ) := by
      have h : ([2, 1238210873] : List ℕ).all (fun t => ([2, 1238210873] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact prime1238210873
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime361557575063 : Nat.Prime 361557575063 := by
  apply primePacked 361557575063 5 [2, 73, 2476421747] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 73, 2476421747] : List ℕ) := by
      have h : ([2, 73, 2476421747] : List ℕ).all (fun t => ([2, 73, 2476421747] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime2476421747
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime260099732513 : Nat.Prime 260099732513 := by
  apply primePacked 260099732513 3 [2, 2, 2, 2, 2, 31, 257, 1020223] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 31, 257, 1020223] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 31, 257, 1020223] : List ℕ).all (fun t => ([2, 31, 257, 1020223] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime6134880109 : Nat.Prime 6134880109 := by
  apply primePacked 6134880109 2 [2, 2, 3, 7, 47, 149, 10429] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 7, 47, 149, 10429] : List ℕ) := by
      have h : ([2, 2, 3, 7, 47, 149, 10429] : List ℕ).all (fun t => ([2, 3, 7, 47, 149, 10429] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime571230956709209 : Nat.Prime 571230956709209 := by
  apply primePacked 571230956709209 3 [2, 2, 2, 103, 113, 6134880109] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 103, 113, 6134880109] : List ℕ) := by
      have h : ([2, 2, 2, 103, 113, 6134880109] : List ℕ).all (fun t => ([2, 103, 113, 6134880109] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime6134880109
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime3019564607799532159016586951616642980389816614848623 : Nat.Prime 3019564607799532159016586951616642980389816614848623 := by
  apply primePacked 3019564607799532159016586951616642980389816614848623 5 [2, 11, 311, 20483, 401087, 260099732513, 361557575063, 571230956709209] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 11, 311, 20483, 401087, 260099732513, 361557575063, 571230956709209] : List ℕ) := by
      have h : ([2, 11, 311, 20483, 401087, 260099732513, 361557575063, 571230956709209] : List ℕ).all (fun t => ([2, 11, 311, 20483, 401087, 260099732513, 361557575063, 571230956709209] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime260099732513
    · exact prime361557575063
    · exact prime571230956709209
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime246170383801 : Nat.Prime 246170383801 := by
  apply primePacked 246170383801 17 [2, 2, 2, 3, 5, 5, 11, 271, 137633] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 5, 11, 271, 137633] : List ℕ) := by
      have h : ([2, 2, 2, 3, 5, 5, 11, 271, 137633] : List ℕ).all (fun t => ([2, 3, 5, 11, 271, 137633] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime8676749689 : Nat.Prime 8676749689 := by
  apply primePacked 8676749689 7 [2, 2, 2, 3, 239, 1512683] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 239, 1512683] : List ℕ) := by
      have h : ([2, 2, 2, 3, 239, 1512683] : List ℕ).all (fun t => ([2, 3, 239, 1512683] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime1640806268077150722681066659724347 : Nat.Prime 1640806268077150722681066659724347 := by
  apply primePacked 1640806268077150722681066659724347 2 [2, 131, 131, 2099, 10663, 8676749689, 246170383801] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 131, 2099, 10663, 8676749689, 246170383801] : List ℕ) := by
      have h : ([2, 131, 131, 2099, 10663, 8676749689, 246170383801] : List ℕ).all (fun t => ([2, 131, 2099, 10663, 8676749689, 246170383801] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime8676749689
    · exact prime246170383801
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime9844837608462904336086399958346083 : Nat.Prime 9844837608462904336086399958346083 := by
  apply primePacked 9844837608462904336086399958346083 2 [2, 3, 1640806268077150722681066659724347] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 1640806268077150722681066659724347] : List ℕ) := by
      have h : ([2, 3, 1640806268077150722681066659724347] : List ℕ).all (fun t => ([2, 3, 1640806268077150722681066659724347] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime1640806268077150722681066659724347
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime8328732616759617068329094364760786219 : Nat.Prime 8328732616759617068329094364760786219 := by
  apply primePacked 8328732616759617068329094364760786219 2 [2, 3, 3, 47, 9844837608462904336086399958346083] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 47, 9844837608462904336086399958346083] : List ℕ) := by
      have h : ([2, 3, 3, 47, 9844837608462904336086399958346083] : List ℕ).all (fun t => ([2, 3, 47, 9844837608462904336086399958346083] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime9844837608462904336086399958346083
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime487713924572209656287215107811662119412203 : Nat.Prime 487713924572209656287215107811662119412203 := by
  apply primePacked 487713924572209656287215107811662119412203 2 [2, 19, 23, 67, 8328732616759617068329094364760786219] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 19, 23, 67, 8328732616759617068329094364760786219] : List ℕ) := by
      have h : ([2, 19, 23, 67, 8328732616759617068329094364760786219] : List ℕ).all (fun t => ([2, 19, 23, 67, 8328732616759617068329094364760786219] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime8328732616759617068329094364760786219
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime246783245833538086081330844552701032422574719 : Nat.Prime 246783245833538086081330844552701032422574719 := by
  apply primePacked 246783245833538086081330844552701032422574719 7 [2, 11, 23, 487713924572209656287215107811662119412203] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 11, 23, 487713924572209656287215107811662119412203] : List ℕ) := by
      have h : ([2, 11, 23, 487713924572209656287215107811662119412203] : List ℕ).all (fun t => ([2, 11, 23, 487713924572209656287215107811662119412203] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime487713924572209656287215107811662119412203
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime84885503 : Nat.Prime 84885503 := by
  apply primePacked 84885503 15 [2, 13, 19, 23, 31, 241] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 13, 19, 23, 31, 241] : List ℕ) := by
      have h : ([2, 13, 19, 23, 31, 241] : List ℕ).all (fun t => ([2, 13, 19, 23, 31, 241] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime1078734573992480956821414895441907729656949308800686938161281 : Nat.Prime 1078734573992480956821414895441907729656949308800686938161281 := by
  apply primePacked 1078734573992480956821414895441907729656949308800686938161281 3 [2, 2, 2, 2, 2, 2, 2, 5, 17, 4733, 84885503, 246783245833538086081330844552701032422574719] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 17, 4733, 84885503, 246783245833538086081330844552701032422574719] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 2, 2, 5, 17, 4733, 84885503, 246783245833538086081330844552701032422574719] : List ℕ).all (fun t => ([2, 5, 17, 4733, 84885503, 246783245833538086081330844552701032422574719] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime84885503
    · exact prime246783245833538086081330844552701032422574719
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime267846499649 : Nat.Prime 267846499649 := by
  apply primePacked 267846499649 3 [2, 2, 2, 2, 2, 2, 7, 13, 19, 89, 27197] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 7, 13, 19, 89, 27197] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 2, 7, 13, 19, 89, 27197] : List ℕ).all (fun t => ([2, 7, 13, 19, 89, 27197] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime11346464329 : Nat.Prime 11346464329 := by
  apply primePacked 11346464329 13 [2, 2, 2, 3, 23, 1307, 15727] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 23, 1307, 15727] : List ℕ) := by
      have h : ([2, 2, 2, 3, 23, 1307, 15727] : List ℕ).all (fun t => ([2, 3, 23, 1307, 15727] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime15763243 : Nat.Prime 15763243 := by
  apply primePacked 15763243 11 [2, 3, 11, 238837] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 11, 238837] : List ℕ) := by
      have h : ([2, 3, 11, 238837] : List ℕ).all (fun t => ([2, 3, 11, 238837] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime2049221591 : Nat.Prime 2049221591 := by
  apply primePacked 2049221591 7 [2, 5, 13, 15763243] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 5, 13, 15763243] : List ℕ) := by
      have h : ([2, 5, 13, 15763243] : List ℕ).all (fun t => ([2, 5, 13, 15763243] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime15763243
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime382888857391987 : Nat.Prime 382888857391987 := by
  apply primePacked 382888857391987 5 [2, 3, 11, 19, 149, 2049221591] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 11, 19, 149, 2049221591] : List ℕ) := by
      have h : ([2, 3, 11, 19, 149, 2049221591] : List ℕ).all (fun t => ([2, 3, 11, 19, 149, 2049221591] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime2049221591
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime3404517816461123309786537 : Nat.Prime 3404517816461123309786537 := by
  apply primePacked 3404517816461123309786537 3 [2, 2, 2, 13633, 81527, 382888857391987] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 13633, 81527, 382888857391987] : List ℕ) := by
      have h : ([2, 2, 2, 13633, 81527, 382888857391987] : List ℕ).all (fun t => ([2, 13633, 81527, 382888857391987] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime382888857391987
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime4044567165955814492026405957 : Nat.Prime 4044567165955814492026405957 := by
  apply primePacked 4044567165955814492026405957 2 [2, 2, 3, 3, 3, 11, 3404517816461123309786537] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 11, 3404517816461123309786537] : List ℕ) := by
      have h : ([2, 2, 3, 3, 3, 11, 3404517816461123309786537] : List ℕ).all (fun t => ([2, 3, 11, 3404517816461123309786537] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime3404517816461123309786537
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime73280373113791292128428170123602617778309 : Nat.Prime 73280373113791292128428170123602617778309 := by
  apply primePacked 73280373113791292128428170123602617778309 10 [2, 2, 3, 3, 3, 13, 61, 491, 430861, 4044567165955814492026405957] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 3, 13, 61, 491, 430861, 4044567165955814492026405957] : List ℕ) := by
      have h : ([2, 2, 3, 3, 3, 13, 61, 491, 430861, 4044567165955814492026405957] : List ℕ).all (fun t => ([2, 3, 13, 61, 491, 430861, 4044567165955814492026405957] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime4044567165955814492026405957
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime1968928394457818336075716006938203076667286978705117249 : Nat.Prime 1968928394457818336075716006938203076667286978705117249 := by
  apply primePacked 1968928394457818336075716006938203076667286978705117249 3 [2, 2, 2, 2, 2, 2, 37, 11346464329, 73280373113791292128428170123602617778309] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 37, 11346464329, 73280373113791292128428170123602617778309] : List ℕ) := by
      have h : ([2, 2, 2, 2, 2, 2, 37, 11346464329, 73280373113791292128428170123602617778309] : List ℕ).all (fun t => ([2, 37, 11346464329, 73280373113791292128428170123602617778309] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime11346464329
    · exact prime73280373113791292128428170123602617778309
  · decide +kernel
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1400000 in
private theorem prime7434870415905205527891043423943159402159619835420803608778413508282899 : Nat.Prime 7434870415905205527891043423943159402159619835420803608778413508282899 := by
  apply primePacked 7434870415905205527891043423943159402159619835420803608778413508282899 2 [2, 7, 19, 53, 267846499649, 1968928394457818336075716006938203076667286978705117249] (by decide) (by decide)
  · intro q hq
    have mem : q ∈ ([2, 7, 19, 53, 267846499649, 1968928394457818336075716006938203076667286978705117249] : List ℕ) := by
      have h : ([2, 7, 19, 53, 267846499649, 1968928394457818336075716006938203076667286978705117249] : List ℕ).all (fun t => ([2, 7, 19, 53, 267846499649, 1968928394457818336075716006938203076667286978705117249] : List ℕ).contains t) = true := by decide
      exact List.contains_iff_mem.mp (List.all_eq_true.mp h q hq)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact small_sound _ (by decide +kernel)
    · exact prime267846499649
    · exact prime1968928394457818336075716006938203076667286978705117249
  · decide +kernel
  · decide +kernel

def choices : List ℕ := [367, 499, 547, 659, 1087, 1297, 1579, 2137, 2503, 3343, 4457]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem choices_ok (p : ℕ) (hp : p ∈ choices) : p.Prime ∧ (countPart (p-1)).Prime := by
  have hc : choices.all (fun q => small q && decide (q-1 < 8192)) = true := by decide +kernel
  have h := List.all_eq_true.mp hc _ hp
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨small_sound _ h.1, ?_⟩
  rw [readCount (p-1) h.2]
  let readAt := fun q : ℕ => packed 384 13 91 / (2^384)^(q-1) % (2^384)
  have he : choices.map readAt = [790738119649411319, 2058791472042884901563, 27833079238879849385687, 8121368081058512888507057, 675004412390512738195023734124239, 1398703012615213588677365804960180341, 16193798232344933888778097136641377589301, 204931453786129197483756438132982529754356479553, 3019564607799532159016586951616642980389816614848623, 1078734573992480956821414895441907729656949308800686938161281, 7434870415905205527891043423943159402159619835420803608778413508282899] := by decide +kernel
  have hm := List.mem_map_of_mem (f := readAt) hp
  rw [he] at hm
  change (readAt p).Prime
  generalize readAt p = z at hm ⊢
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime790738119649411319
  · exact prime2058791472042884901563
  · exact prime27833079238879849385687
  · exact prime8121368081058512888507057
  · exact prime675004412390512738195023734124239
  · exact prime1398703012615213588677365804960180341
  · exact prime16193798232344933888778097136641377589301
  · exact prime204931453786129197483756438132982529754356479553
  · exact prime3019564607799532159016586951616642980389816614848623
  · exact prime1078734573992480956821414895441907729656949308800686938161281
  · exact prime7434870415905205527891043423943159402159619835420803608778413508282899

-- The factor-pair argument was used in H2 through 5190. Here we compute
-- the factors on demand from a single suggested summand.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8c54f13ed2e2d47430b6ee2940f9b766ae1cdb5/proofs/oeis-a234567.R1.H2.lean (via LTS Wiki)
-- Credit: @Coglizer
-- Factor certificates and interval lemmas adapted from @physbuzz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5bdfc4663a2d1dfe1cd46e8f1427a55410e451eb/proofs/OeisA236097.conjecture.R1.H1.lean (via LTS Wiki)

/-- Suggested factor. Primality is checked separately. -/
def factor (n : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => n
  | j+1, d =>
    if d*d > n then n else if n % d = 0 then d else factor n j (d+1)

/-- Reconstruct the integer and its totient in tandem. Invalid hints
are harmless since we also check the sum of the reconstructed inputs. -/
def reconstruct : ℕ → ℕ → ℕ × ℕ
  | 0, _ => (1,1)
  | j+1, n =>
    if n ≤ 1 then (1,1) else
    let p := if n > 122 ∧ n.gcd (Nat.factorial 122) = 1 then n else factor n 122 2
    let r := reconstruct j (n/p)
    if small p then (p*r.1, (if r.1 % p = 0 then p else p-1)*r.2) else (1,1)

theorem reconstruct_ok (j n : ℕ) : (reconstruct j n).1.totient = (reconstruct j n).2 := by
  induction j generalizing n with
  | zero => simp [reconstruct]
  | succ j ih =>
    rw [reconstruct]
    by_cases h : n ≤ 1
    · simp [h]
    rw [if_neg h]
    let p := if n > 122 ∧ n.gcd (Nat.factorial 122) = 1 then n else factor n 122 2
    let r := reconstruct j (n/p)
    have hr : r.1.totient = r.2 := ih (n/p)
    change (if small p then (p*r.1, (if r.1 % p = 0 then p else p-1)*r.2) else (1,1)).1.totient =
      (if small p then (p*r.1, (if r.1 % p = 0 then p else p-1)*r.2) else (1,1)).2
    by_cases hp : small p = true
    · have hpr := small_sound p hp
      simp only [hp,if_true]
      by_cases hd : r.1 % p = 0
      · rw [if_pos hd,Nat.totient_mul_of_prime_of_dvd hpr (Nat.dvd_of_mod_eq_zero hd), hr]
      · rw [if_neg hd,Nat.totient_mul_of_prime_of_not_dvd hpr
          (fun hdiv => hd (Nat.mod_eq_zero_of_dvd hdiv)), hr]
    · simp [hp]

def matchAt (n k : ℕ) : Bool :=
  let v := reconstruct 14 k
  let w := reconstruct 14 (n-k)
  decide (0 < v.1 ∧ 3 ≤ w.1 ∧ v.1 + w.1 = n) &&
    choices.contains (v.2 + w.2/2 + 1)

def scanPairs : ℕ → ℕ → ℕ → Bool
  | 0, _, _ => true
  | l+1, n, z => matchAt n (z % 16384) && scanPairs l (n+1) (z / 16384)

def HasPair (n : ℕ) : Prop := ∃ k m p : ℕ, 0 < k ∧ 3 ≤ m ∧ k + m = n ∧
  p = Nat.totient k + Nat.totient m / 2 + 1 ∧ p.Prime ∧ (countPart (p-1)).Prime

theorem matchAt_sound {n k : ℕ} (h : matchAt n k = true) : HasPair n := by
  simp only [matchAt, Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at h
  obtain ⟨⟨hv,hw,he⟩,hp⟩ := h
  refine ⟨_,_,_,hv,hw,he,?_,choices_ok _ hp⟩
  rw [reconstruct_ok,reconstruct_ok]

theorem segment (l n z : ℕ) (h : scanPairs l n z = true) :
    ∀ x : ℕ, n ≤ x → x < n+l → HasPair x := by
  induction l generalizing n z with
  | zero => omega
  | succ l ih =>
    rw [scanPairs, Bool.and_eq_true] at h
    intro x h1 h2
    by_cases e : x = n
    · subst x; exact matchAt_sound h.1
    exact ih _ _ h.2 x (by omega) (by omega)

theorem combine {u v w : ℕ}
    (a : ∀ n : ℕ, u ≤ n → n < v → HasPair n)
    (b : ∀ n : ℕ, v ≤ n → n < w → HasPair n) :
    ∀ n : ℕ, u ≤ n → n < w → HasPair n := by
  intro n hl hu
  by_cases h : n < v
  · exact a n hl h
  · exact b n (by omega) hu

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part728 : ∀ n : ℕ, 728 ≤ n → n < 1048 → HasPair n :=
  segment 320 728
    0x37401f01f009901e801f03d41b405c81be03801e306240f304780c30278025017804106b8063045c02b025c1c603400630048200025c1c6003805d03c81ca033800902180070288097026004d065803b0274067027404d032c09303e011d05a40a703d009903b003d028c266093013b031c02f028c266061808103f8043029c1f601f80e1076809703f81f604b80990458266036428601c82e6034821e064c07701b011d05d004f02b420e05a009f02882600abc05b004804305602f20038310038c1ef0d74009082000706180b702d009702d4051054026600480af012816b00380cf005822a0c84009018800700b803f021806702e800b027003902fc09b015826606b827802fc29600f80d5024007904d808f023001702382b007ec02507c01050728356020829605400ed02682b0031c0a104540ed04601690478051038c01f01f826601882a2093802b057032e04f006900f81d101c807f01580f504c81d101b00c701e804300f010b01f816d02780d705482df0450326037c2b400c02df01c808b03d00cb0b2c01f004806307740d70038047008805d008000900480070718097003802b009815f0258009018800702e8011004809d038c01b00381e3017809d013000901f800702100c3030803d03f814703b80df06d003f01c802505f818103a403901b018b02681d103800b701b801f00f00cf054804f09980af05540c9019003100a802500c017b043c02b009002f077409900a018f08dc04300700c300680ed008016909840150ad404b
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part1048 : ∀ n : ℕ, 1048 ≤ n → n < 1368 → HasPair n :=
  segment 320 1048
    0xf815c0e70118037c118009407400941620c901460a102d200c4076106807c019c07a00a420801440e605180860e10252124812e013c01f04d408e0144152015c0f200bc08e018c09e018c12e0f0002f01740ee01741da026c1da03b44d8018809e069013c11d00e003240e000480a6013417e003831800480b801dc009003800700d80b20f7800900f400700f41ea0630152015807f03f0246030c0c200980c2010c24001ac17c01fc0f2010c1ba028401b10a0031011c0d6020413a0218013011c0d603040f302782e803780e8111038e013c03103600e2031c1a0033802b0048200026414e0038396013c30603b4009027800700481ae034c1ae003826c014c2fa02f8009047800701f81840f0018202d818e01e42bc04ec1be028837801c819601dc196041435401b0112091805100f8043093036c0d20128025c188093012403b41520260152048036002501be024804f01683ba046042603f812e015021e0130087012801f013813c053813c021813a012021e011803f018804f054022a060403901e414602d014e032c06f00e0067075014e00d03d40b4017002a02ae03b802d0278025004805f03c4027003805b01f80230460009038000702e822a036c189056406700780bd0ea03d40048031006038200381a6005002b0ab8009004000700c8043035c17e07a80c30098182021823e026823c00f82e400f8292026801b00f818e0c081e4013006901280130130266004821e038025a00381a804d803f022c009022c00701f003901e801f
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part1368 : ∀ n : ℕ, 1368 ≤ n → n < 1688 → HasPair n :=
  segment 320 1368
    0xbc00e025c08602c41480024216001c0b402dc1c0033c26400ac1ae004c12e02bc5be01fc0a8126021401e438401442b001c42f601e45be007c09c04ec1160144206026c19600bc012043c03e124800e0b400c6007008c00241ae001c12e025c08e04d0012033c0ba028400e028c012032403c002400e001c09e010c12e002409e001c056044403004782be11580ea073801201a4028027400e007c1a4038c0220024020004813a01fc05e003803605281880594009028400700a813a0044248010c01200c418e01fc00e02fc03e00ac186002407c001c07a01040be006c28e013c18c01fc1be025c0b6004c07e025404c03bc04a16f80ce049830200bc330018c072007c16800fc316017405a06303a200e4248156005401fc24c02fc03e027804e01e00940134092033804803b4046022c15e00941c000a8192021c2e80fc0062004804c0798038003808613b00340070009007c007106813800b405e03d40fe0a2c132009c3f0010c31e008c30c037008600f81860098186026813401881da017c012025c069009400e14a002a01441180024014001c01604d8010003c03000ac07e025c01c012401a004802800bc34e0038032013c02202a40090144007003402e13b014201fc0c602fc0c6006c324008415000440a201ac06e004c0ba004803a082803e003803e005c06403d0009077000701e404c028c04c032c04a034c05800ec12e019c056142805200fc0d000fc24c007409a00e409a007c18e007c05e031c09e030c120013c12001781ae
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part1688 : ∀ n : ℕ, 1688 ≤ n → n < 2008 → HasPair n :=
  segment 320 1688
    0x1e780e000c4076004c2300b7c0ce00ac166015809a00ec09e00c4126007c0d0014401800ac16810b414e16f809e0204132003c07c014407a01fc01a01fc0da004c0fe0054276021407c014405e03cc150003402c014402e01fc102006c118018c086013c1160084050017408600ec1c201b40ba018c12e02cc138039c03e017409e01d8132013408e005c04c01fc04a013c2fa1d1012e023c11e013401200bc10200f400e01580ee007409e002423a001c118007c09e00f434801dc2a0013c0e0019c13e00380c413b022a037c18c00940b61c9809e010c08600980d000c4076010c21c00c407a00ac0f2063c3de00ac0ac030c01203cc174014400e00bc0ce025c16e0024098001c12e013c05e018c0a2019c0e001fc6ba017409e024c15e01fc1f8021c0a419980fe029c19e034c0d001341e6013c24c028c01202640b8013c00e01d4043030c07e0024180001c0ce00f40ce07a8016010c24602bc07200bc1d4019c136025c06c002c11e02180ce016c0ca04a405e01dc6b407980d4025c1aa02040d6011c0f204cc03e195011e02640f2023c02e027815407080e2014404c021804a013c106046c20a013c17e00480f4019c20400fc3900684012005c1da007c00e031c20800bc3fc0024142001c0a203841da03840f4027c10c041405e04ec0a200940fe007003e0068012039c2da018400e009811c03840fe0024056001c00d019c1de019c20402c40d20344036019c3a2045816c0c300fe02dc39c007c1ea019405e02683a2019c01203fc18e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part2008 : ∀ n : ℕ, 2008 ≤ n → n < 2328 → HasPair n :=
  segment 320 2008
    0x24026001c03e006c056017804e074409e00c450a006c086051c1c200ac0fc022c01a0144426006c07e00541c0001c09e013c038004c1ba00340b4007c07200bc1c006f816a00b406c00c41ba01fc0f2009c0de00ac1e603cc0ce025c0d803cc06e079809c013c09e026409603cc2b6013c08620d003e1ae809004cc05a056c04c00c404a028c01203b40be010c00e025c04e007c18400240b6001c048012c04600e40fe01dc01203d4184007c00e01fc070059431e0024038001c31201a403400dc0ce009401204a417a00b400e03d4834058405e0024062001c1a4008c19e00d81a6028c0ce010c2b6021c056012c012013c0121ef000e028c00e009801200240860024018001c01201d4014019c186029c016003c1a60024378001c01320d002601e44fe002c14420d02ca00c4378017c1e6006c03e00ac03602cc026048c16e004c168022c090010c05620d00d2006c1b4048c02601243600218036004c02c024c1ae028c02e006c236007c150069803e00840fe004c07e010c086014401200640b400fc00e06540fe00c407200241c6001c03e007c06c004c03e1d8813e014c132038406c007c03e00ec09c00dc156009423601fc03e020443818603c603b4090060c1e6013c08c007c186037404c007c04a00100a2022c08200bc062007c0c61d8809e00fc05600c40a2007c10200e406200ac0c6022c07002bc528019c168018808601a405603580ba025c0f8051c246009403e0158012010c240013c00e00bc1161e7812e0024150001c09a
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part2328 : ∀ n : ℕ, 2328 ≤ n → n < 2648 → HasPair n :=
  segment 320 2328
    0x22c174006c05e004c03e007c16e02cc026004c15e013c30c15301360204134025c34e006c0561bc810a03cc01200241a2004c00e037c19e150802600241a6001c116005409e07141a6013c086006c16600340fc013c08600bc13603cc0ce022c01200ac2b600ec00e019c2e802701360024134001c01202cc0d601fc00e04541e6056c11e00240f8001c2ca03d40f4011c0fe025c2d0162811e03cc052022c2ca046405e039c012034c1e6012c00e02f403609300860024024001c120025c076010c1460414036025c036010c0f4013c0620054012032c142020c00e0d701e600340360024026001c2a00ab0102038411605ec1e600bc062006c15200bc026035c098004c03e004c31e018c05e0308062006c0ee035c1ec1e780a2019c22e004c13c045c05600c4026026c1ea02c411600ac34e01ac10c02dc0ba007c270023c03600ec26c02bc012004c26802dc00e01e426400981a60024116001c02600bc1e6013c18e00c45be026c292041409e00ac01202cc013222000e034c240004c03e002412e001c24602cc08601241be013c076023c1ae025403e005c00e004c0fe033c1be0024474001c07a03b4230034c2be01cc40c007c12e034c012035c0a2065400e014c0a2020c9060024086001c2ac032c07e083409e027c056017420824183a2022c4440218072035406201fc05e028406c0850146013c444044c146010c056022c28e080803607bc09e241828802501a200f409e006c04a00c405e07bc012022c026002400e001c04c00fc10e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part2648 : ∀ n : ℕ, 2648 ≤ n → n < 2968 → HasPair n :=
  segment 320 2648
    0x29401401fc02a00ec01c003c01a010c02a1c801360054134010c024020c01c11a801a0034036088c01c005401a034c042011c25800541460034086001c11e03cc02600340d2010c0d001ec036013c0780ad02b6006c02c013c19e014c036030c0c2004c24c0c20026008403e013c07e0b78014132c10a0064026006c00603cc0f8007c072005c0f4004c09e006c06c041c23205c40500e102be004c5de039c18e007c09c177031603840440b78012010c040088c00e0038090035c142002408c001c016038c03600cc04a028c1a1032c0822418062002c0a2009803600fc062022c02601dc23200e40560e500c60e4807002dc056006c288000c14201a4068010c0ba004c05e027c33e009412c0e481ea020c0fe013c012004c10602ac00e010c1e6026c27a0024086001c12603bc08602f807f00c4012023c09a00ec00e00ac1ce010414b002412e001c108038c1ea0934074028c1c200bc10c03fc166021424c03bc1ea01440861a700f6022c07c014407a03c438407080860c080860b781ce0084006015c004022c38411182fe03240c0069017a004805e018c086010c55802cc0120174086019c08603ec2b6069c1160024012001c1ae068400e022c01601340a60024348001c14603ec0fe03241a6022c156004c0c4038c11600f4174102019603cc09e03bc16e00bc346024c09e010c1440268196029409e031c26a020c0ac09ac03e082818c03581ea0204188010c3c6028400608cc25a010c174010c0260b0c036005c16e006c298024c076
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part2968 : ∀ n : ℕ, 2968 ≤ n → n < 3288 → HasPair n :=
  segment 320 2968
    0xd7416602a006e028c0160e7815a01681dc086c012022403600a800e002c012102c15a0024146001c012014c058002400e010c02400680460024026001c03602b4016012c116006c2dc009817e005408600d062e002c0340080026003424c02fc09a006c06200dc05a006c17e006c023004c036008ca3a004c056004c03600a408606dc039033404802780460414026025c0d2038002e05fc02603344be0218482006c03802ec02503d4034006c182004c0b4027802b03cc056004c051005c166009c03e010c0b4008c18a01748f0034c01203084be0a9400e06580a8035c57e0024086001c08a013407603cc1a6034c09c032c20e010c062007c34e01ac1a80b2c09e00ac090054808215f8036010c0c602cc26811dc11609140a6056008203cc181013c02a04b802600bc12e04f0024038c04f01a4068022c1ce006c01c0a8801a028c0ba056026e005408600c41c200ec1c6048c0fe00340c902b409a011408610d80b70344106088c64c00ec16803bc09a0bd4016007c126010409a014411600741e606f82b6002c086013c38a00c407c063c07a02d415000ac1962eb8116025c0f6010c07c02d8036010c18c071007c02cc07a0c4010202fc1de018c1a6010c036013c02601740860d141320374076018c086010c174006c856018c0260bc816e013408e004c33e0bc80120860086006c03e019c6660134166002409e001c086013408b0534026022c01208a866e051c00e00f4036038c0750024116001c02a03140c409c40d7007c02411f01f6
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part3288 : ∀ n : ℕ, 3288 ≤ n → n < 3608 → HasPair n :=
  segment 320 3288
    0x4c1e607ec0b203cc0e0034c0c604b80d610688e2012425804cc1f604ac2fe0acc0ba014c0d01ff82fe04f401200f834a04e000e010c47c014c036002408e001c478075c07601440860f0041a0c441c6165031c00ec02601ac09a048008601cc01202780d6142800e006c1e6014c0a3002469a001c3da004c0d60f785de09b421000f85de0264b700c60076016407c00a007a028c21004541660d3835e050c2ca01640e8052c299010c4be00ec0e20d086b803b8012038c01f018c00e010c03601dc1db002442a001c1da01ac09705540fe010c036064c00705bc0260abc01601341060e8809e018400603bc004006c026002c252038c10615fc086004c2040188112006c388089431e00380360798062004c00901580070318146019c02a01ac10625b005628c80242a001ea02e81b8010c22e01ac01c126001a006c1e601c815a00541160cc0036004c1c604dc19a00342640b641120bb808605fc5b615541900d6802600c43d005bc54e0690b3a010c1e601c4190006c09e23283ce33c04460130146004c24604b87fc05e403e09dc24002cc1ae23b808601f035a01e816f0618116096c01203f806103cc00e01fc2be052c160002412e001c27c06f8196020c026007c063020c0a60930c94010c1e602cc1c6006c188010c5cc020c0360348086004c0090a5800703480860a0c096000c14e11dccde0a0c0260c081de0540656013c012020c16600ec00e010c08405744160024086001c4ea004c04f02d00862808006038c004000c158022c4be
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part3608 : ∀ n : ℕ, 3608 ≤ n → n < 3928 → HasPair n :=
  segment 320 3608
    0x6ce1c001c012002c2d803d400e004c036040c1d00024086001ca4a083401600ec062045c03003dc1c400540263840036002c028025c05600341ca0038022006c02002f831606540a035d0026004c1f007bc0d6004872c03bc41600441c6006c1de00c4009020c007079872000ac096007408800485b200c40f0014c03a029c08600ac00904b81062850542010c1e6036405e073c64804d42e602cc0a603446420168340057c16f0e3408605ac21800745780e34086044c0f0036014e00486f0012032c007406403cc1a601540c002d400702fc0a6088c44601580581ef006203741a400bc0520288086088c036054c166012c056010c0cc0b0c1c602fc33a387001202cc026189c00e078c03601ac05e00246c0001c186006c031006c566010c35604cc02b004c026004c0ea00a4076031c06200c403608ac076006c08000ac0360638076040c056004c0d801ac75c2958026028c3e200bc1c603dc026010c27400bc076006c32e0a4832e020c07c006c07a004c036049c0be037c062004c31a05180a609a80b600c41140ab817e05e402600ac58600d41c6018c086034c13800ec08e006c146084c13200ec39e00487e6004c2a2003872a038c098047c0090134094038c092010c12000ec0d603bc89400c44d006f80a6021c0e600ac036029c36e03a45ae071c0a2038c1c60048086010c03600380a601d4026022c009014c00701bc2d4089415c0b0c0a6006c026010c0f3014c0a61c2089a004c076011c0b2006c056016c37602cc0b827308ee
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part3928 : ∀ n : ℕ, 3928 ≤ n → n < 4248 → HasPair n :=
  segment 320 3928
    0xed815c012006a004c1be009401600bc02606d0036063401600c416e073c07c002c07a006c4c801ac0e6002c09e00ac026004c086038c15e00bc08e0144146015c076006c116097c094018c09200480ee004c43600380a6026c0fa0850036021c00700d40a607300e0011c22e023c2be013415203f8498025c0260c1c01201d4134073c00e40f82ae01bc43e00241ea001c51209140d63a2013c004c0c2014c30201b011e017c11e00ec0f2016c0ca09c4af80818076011c0d601c022a02cc23039c028e02fc32c01a01be01240e803cc9960ba801601f80860524460052c0ec028c2dc0264006002c004000c0f4079c0fe01cc0df014c1ae00401cc05f072c0ffc062039c208039c32401fc08603841ca038434e357005605b02bc00ec5b2004819603b499602cc16639c01120130036027800701f436c022c01200f839e0f1800e06541b2014c1520024026010c1e601ac16603ac09e00c412e02dc166006c1a200ac21e02440a602bc3ae004c13c038001f01ac08602fc24401fc14601e4702010c1c004cc45c026c02f026c1ba037c01605bc4fe049003602a417001c42b0023c24e002c26c08884da06842680274106340802639c0262020c04f061843e05340060564004006cf18051c3d401fc1ab328833a004c15f05901ee04cc026013c1fa07b84b60438062010c0f00618016006c29e393023e014c166020c056004c036002c07f23281e40b6848a03cc0160ffc19c05fcc6003380a602240260414012002c01616c800e04040cc037c1a6
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part4248 : ∀ n : ℕ, 4248 ≤ n → n < 4568 → HasPair n :=
  segment 320 4248
    0x97c09e036826605586180a187e600ec0160e4c4d61180326037c326013c0b9013005e002c0a601c801203d403606f802e01b0524010c23e00240a6001c0120264c78021c00e00ac0260c5803e014c0ce001c32803bc0fe005c01f006c168035c26e01d406c05d0062004c8a001bc1ce0d7424c00bc0fe092049801dc05606643d4007c1c206d8150017c039013c0a6016c60e0c2484c155419e037c04c0b9804a01845be004860e08940fe02cc016012413800fc009014c0070f7813200c41f0002c31e07984ec00ac056014c0a63b100cb04d82fe04280d60e7012001ac05e009418c05bc20a069411805f007f04ac20405b43e607448700b1c08608449c00a8c05e019c34805b08a600c410409d855e0a9012e00ac16e00487bc0f281ea014c1063de04fe05b4009013c00701fc32200bc09e01fc1811248142050c29603e00d601f823406dc3da02cc0e00d683de085035c00bc1e6013c1c70bc80bd014c0d20b6449206dc0d0043c076069030c010c34c07b80120b6413606dc00e030c0c206040120024036001c00e3de0012022502c01ac00e001c08601300d60024030001c02606dc17e04e8048055c0281030196007c166006c0220b64020013c026037c0fc004c038026418801c802e006c3d400ec09000440ae00b408c004c0a200480ba009c0f8003803e008c05e0b4c0090380106005c04c073c03601ac06201fc0d801dc18e020c05603f0070010c1950128056016802600e409a025c08e007c05e07240360308120006c13e047c0be
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part4568 : ∀ n : ℕ, 4568 ≤ n → n < 4888 → HasPair n :=
  segment 320 4568
    0x12012006dc036025c0160540148052c118057c09e01e036e03cc0ee002c18103a8026029c4c0057c14602a0384094c02d0534104006c34a0544036051c16401800f4004cdb606740a6090c4da05440d0051c2060240026039c0ee0140146039026a03840fe030c0c2006c0b902083ce01100e00b6420a004c18202d8586007c01203b81a601fc01601fc17e097c0d0002450a001c36e02e48d6002c1a4013c2f805bc195030c0c20cc036e02dc1ea0264478040c1f00574b2802bc48a09c031c029c1be0c082e403d4aaa0ccc087065c07609b436e064c1c6014c2d8026c04105bc05e02600a60b6408601dc71a026406c023c392045c714037c48a004839e065471a0038168025c90605c800902ec0070184012079c1ae06540a605e8012048cf78002400e001c04c01dc04a0024150001c39200bc9cc00ec03605bc2e800fc19601fc1be028c2e200e412e075441e01842dc072c02603ac03e0558310010c774036401601f839e006ca3e009404943082fe05d4036002c6d6028c13c04c013a044008601b010e051c2bc04a00a2007c02606dc2ae05fc01209fc4f606dc00e02d4076006c0fc0024786014c1580bdc34e004c10405bc39e05d03c005ec21e012809e05b80ea0d1419c030494208e80e409a097205fc0760f3c0de0754a80042828a06040d80c40cc609f40a60544086070000e034c016010c3ce00247aa001c04f08702b003b41be002c21e007c0d0096c0be037c06241a03ce0144268022c0b6025c1a4030c0c204d005610687ee
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part4888 : ∀ n : ℕ, 4888 ≤ n → n < 5208 → HasPair n :=
  segment 320 4888
    0x5240a623a0296043c1dc01b40900ca82d2030c0a605242b014702a237c8292082400c071400a05bc8ca007c0fe00142a2043c07c072c07a013c4be073c55e001c01a0604326055c8ca00540a8037c2de011c55e013c03200340720454036018c0160a14374055ca3201740c6004444604541a0002c0440ab0026079c58e004c0fe004c2ba01345d001a520c006c2de046c0d6014c04a02fc070004c5c406540fe00f43e6014c5d600fc1140750070055c5b800fc0fe0a2009a06dc09a00e4340072036e09885b20744106021436e01045a601fc01200943aa034000e03041d400942de00245d6001c0fe01042de047c07c030807601b403607945b20554024483039e08f8ac808f01c201fc01c020c01a018c02602e42ea005403e018c0b00a3830805bc0d000340b40a8c0fa063c12e037c47e004c0b9052c5e2030c0a8013418604cc17e01d436a0b041a401ad2de007c09c084c41a05c820d00ec3e201fc0a205b003e016c09048303ce017c08c05c4aaa016c1680654ae6010c0f201fc082079c0060124004000c36e02047fe04dc16601fc0d6052c036007c0560b6407005341be07882c4084c12401a4068020c3b201b0026026415e036d2de013c3de01dc1e801cc278006c13804c014e02f431c0604132004c98404a001600c41500490310027c30000ac106013011d002c4960104120020c130030434205bc136073c118024401608941380a1465a4b78152087c132052c17e002c1520150160097c71a013c104013811e4b78714024448a
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part5208 : ∀ n : ℕ, 5208 ≤ n → n < 5528 → HasPair n :=
  segment 320 5208
    0x8bc0e00a140fe06b407e04cc07004a40b4054c09005bc4e001a408c05b82ae08340980a140a8007c14e04d4744045c1d415f03d4030c426057804212e42ae05bc0fe098416e01dc21e034c5b204ec01e0bd039c034c45c01a401805a021e034c726098404a028c012003c112018400e05c42ae037c44a00242fe001c36e037c0fe0064012017c21e055c00e016c072069c0a20024708001c06c0684012079c09e07e400e009422a047848c0024012001c6f00e3800e0da403e078c22a0024480001c2aa08e836e06b417c06bc2220e70236037c04a02642aa037c0f005345ee038c17c01fc0be00fc05e03e0186007c0c000e44da036c1be087018c039520c047c07e0b6435c06e82ae03bc4740a2007e01dc0f80094076172835c01ac6ba01fc06c0cb429604ec6b4013c156062406c06dc4b60524270018413000bc2f202ac1040d680d0021c4aa038025c029c17a03c4036037c0aa055426606dc06201fc25c043c36e01d44d4060804a085802600fc05603dc138075017e055c0c300ec33a006c29602dc05e00e4310069c156004c088016c03006842e20e744fe009426e069c02800bcd200f50086068402202f44f200c40c2026c21c03b411e00ac2f209d82f40a4c09905140d200443b402ac1040cbc2f20b6430600bc1be0c0809e0b7c0c605bc2a2047426c0154276059417c08182760b7c0ba042c09e04ac3ca05a0296052c08e01843640b641a406dc63002140a80b8920c0a145d6039c3b8010c356043c03e010c09c054029605b009a
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part5528 : ∀ n : ℕ, 5528 ≤ n → n < 5848 → HasPair n :=
  segment 320 5528
    0x1fc186022c22001d435e0124240025c2e801bc1b003b4170063c12e048c3d41554266023c2dc074410a0414164017c2e4063c43e016c1680654202086c17c05643c604cc50a03d417e03ac16a025c11e057c35a03cc13605bc50a0d5c2bc06d82ae0b8c0da06b41a4041479e025c17c053456a037422e04c47e6035c0da04141be025c26c03d417e069c36e02a41be032c0f8068418e02f40f402fc2441554924027430201842ac0abc18e052c09e02f454602d028a02ac324035c1dc04a436e079c4c205f0318042c0f4037c5b4035c16801fc194055c34e05fc0d2045c49a028c242032c0120c3026c038400e0184268024021c00245a0001c26215541be08d4342029c24205dc1a6037c498040c01602141a604740220ac402005141a60694498002c2920b641be01c0362052413246c80280044069013c09e01b423c052c03602bc04a0784012036423803dc00e0b402ae033c8ca00240c2001c026032431000e4522026c1be047c38a066c150006c39e08ac0460bd8146023c1be004c38a0a7c0a604bc3ce02d47bc059403808342de01a44e602fc1de06cc1ca05f454000b429e04d40ee0a1426c009c23a03c4072008c4ea044c21e070806c004452e07841f0013c0b4055c20603b40fe11041e806b491202fc22c01041e205bc0db069c0d812842de055c2b006843480c94296031c4140c8404a074413204041be048c1a401842de031c41400fc0d209900be0814426014c386063036e072c408060403e069023a05bc118066c1f60e0409c
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part5848 : ∀ n : ℕ, 5848 ≤ n → n < 6168 → HasPair n :=
  segment 320 5848
    0x1740d006182de02640e805e420601dc0fe09cc2b204ec0d0030c0c2037c24c040c4d80ccc0d2013c41a0878246030c0c2055c6d2018412805a02de013c124065c1b801dc130076cb5e047428a04e42460544128014c2ac05e426601f424c009413602640fe06dc1aa02fc0d602440f2065424c0f18142013c2e2028c35c092426c0d5c0720194190023411e04e006c04ec20a0a8813c04c813a019c20401dc054024413001c41da0aac04e0b942ae05bc08201dc04804800ec06ac208036c288027c174018404c08841ea09540f8057c20a06540f4042403c018403e001c068096c0fe037c25200e407e039c03001fc204065c394038412e043c3a21a100720da407e070c39c08840ce009439603b832c007c10602e436e09341640b7c1ea03b406c004422e01ac3960b94296037c0fe057c1ae026c12e036c5be034c49202dc11601e404a079426c03240fc02bc5be05340fe0c2421c055c04c0308196107411c00e406200981320c240ea08745b2026c1ae02e412e078435a00e417e00d80de05bc690023c1ae10742de05ec09e02841c2054412e02a423e064c19600942ae05d425e09bc1cc08e805e027430204141960f3c188037c26a00c413c019c13a01fc2a200ac01209fc18803d400e05fc22c088822a00247a4001c144035411805ec78606d409003dc174042c31801d418c0f3c1460a140e0020c09800bc1b2025c2b806d42260e1c0120e8c34e01fc00e0884302017c24800241a2001c15805bc34207bc0fe0a440ee01a4068063c192
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part6168 : ∀ n : ℕ, 6168 ≤ n → n < 6488 → HasPair n :=
  segment 320 6168
    0x64c2a40cbc128005402606c400a072c008099c0fe00342f2047402a006c03e06ac0360264024098412e004c054044403c0f24056031c04e0524276077402601fc048013c046075c3a807440d20034020006c028007c0ee0a6407e0714038004c07e05b40340a140a800440b401a407200b409e00c407205b406c009c03e00ac06c008c138018408206b45b200e4132128404004540a8048c08c0a8c39c018c5d0030c0ae098407000cc09c04640c6009408c007c04a09bc04c0ad404a0a9c090050c0820a2c062055c070029c16800fc05600e41a401a408200e405606c40a20a640700b940d8037c2f202640de01a406801fc186009405e010412e0094200013c0aa01a4068023c18600bc21607a435a00c40be049412005e42ac00c40e005540b607a40be00ac16807ec1320ad42ae025c07a010421c01440d005bc168051439203040740afc10400bc17e00bc21e030c150022c03e0ccc118018c09401fc2fe04c42de0174150075c1c801442de0904092021c1f8015c1b0013c138006c1bc01340c4021c13209ec1b6007c0860a9c13801d41b0015409e026413200f408e0ce429601d41200a14302111c0ac01bc1da0884118084c474025c12005e42a0016c32a0a9c72c01b4118017c09e053468a016c12201dc10405bc13e01b41bc012409e067017204f41b6022c104030c0fe01240a60894154020418c01840ee0690172010c19e0394072135c16c08bc0e205340ee08940e0013c192011c09e03cc204013c1740a6426408940e00a9c16e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part6488 : ∀ n : ℕ, 6488 ≤ n → n < 6808 → HasPair n :=
  segment 320 6488
    0x184088031c23e05b423c03742000d6c0800a64220054c104037c26a05783c009cc120013c44a04d029206b42a00f1011805e4cd605c424800c443e03040ee10bc09e00ac42607b82020514112037c32c050c104060c0e00514128015406205f4124040c302021807e08ac1c8025c5e809bc0d0096c2de06040ee04c407205b41a4044444a00c406c030c0c2047c1f007bc0e005c421e03d03d4047c2e206e42ae061001204c42dc078c00e002c5b2083c5be0024186001c81605e432a0e1c04c07840c6030c0c2050c1f8013c5d0023031e026403e00fc0ba045822c03c40ce00e44da0884238111c2de039461e010c17c060c01205bc28609ec00e060c1be05440120024250001c00e007c16c01dc09a00240fe001c4aa042c2f402e41c803944b6047c310092424805bc4bc09d452208941bc018420805b426002241380c942a2034c07c08ac07a01dc8e80d7025c06044a0078425000c42f208ac030037c01204ec2740c6c00e097c02805c4300002409e001c0220a6402001740fe06ac4d4050c19c087c2de04b4124089c3d4066c0fe019c68a0134104155426609ac534065c17c114c2c0064c5580444532072c16800f4172071c29a051423e055c0ee071c276069c36e61f84fe040428e06843560c404fe153814e05e415004c4012053c32c0e1c00e01fc09e04ac1a000241bc001c012071c1a40b7c00e013c534050c57c0024138001c012030c0c2080400e083402a04ec03e00240b4001c02404ac17a111c03e006c130065c01c155401a
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part6808 : ∀ n : ℕ, 6808 ≤ n → n < 7128 → HasPair n :=
  segment 320 6808
    0x52413205941dc0f284c2047c1a201dc0fe070055e08841ba03b41e8076c3f002e412005f41be04ec0f402e415a03cc03e06642e801841c0063c13006c42e2039c05e03b414609040120384286042c00e064c02812801b4002416a001c02205b4020072c0b4007c330071c4f603cc16a037c3f00e34184048c0a800441dc06542bc041426c07fc262063c268065409c025c0e000bc262063c21e064c2fa03d418402bc2de0274324050c03c05940d004b433c0884268051c13802a408203d40300abc1be01fc0c2089c23c04a40280274390035c22203cc03e023c020057c21c04a41be064c1a001a4068045c2d801fc11803745c200440fe028c396053423e045c12e0a9c390032c19c02e42e8007c01202fc0d2051c00e16d818208341f800242dc001c34218204c208343a801041a40f501b4077434805140ee04e8532075c09e03dc37808ec0b401dc12e05941f007bc0e0083408603642bc02b40a807bc1be028c18603441e206541a403640d0018409c063c1e206c44a403440f006541be07844e6030c09007bc1ca040c01209d41de074400e02d416803741b00024082001c408022c2d404bc25a037c6120a64384083425a05bc4e60c440cc07441be048c150037429e057c09e007c06802640c006b403c01fc654044c2f8057c482041c6540cb026c07bc030040c13805cc5ca057c1e80304132006c35a06b415003dc0220770020051c1be025c414022c2560104062093412015e06ae074427600444080e4811806e4056075435c05c42d4
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part7128 : ∀ n : ℕ, 7128 ≤ n → n < 7448 → HasPair n :=
  segment 320 7128
    0x1fc1b617c00ea030c0e00124162022c0e407bc0e001242b201a00de024c16801240a207ac0d802641e206041f805b41a404ec36203c419e05ec0d0030c12e070c10401e8130030c15007fc19211f0136030c12e11e03de01fc124051c30209740b601dc18604740ee013c1d4088414e0da409e07cc1d4050c0e2044413203dc0e0002416c02640d401841c801dc39402640da05140980644168026409401fc092055417202f42be07fc1180b4c0e801443c2021c01204c417e08ac00e07643a201dc15000242ac001c39c01dc10407bc0fe01fc1da01dc142039c1ce01bc1ec010c17202ac1e2018420a01f413805c41c201840ee0a28132017c17c013c32a016c12404ec17c05bc25218b00e0047414606dc204019412006541be04e42640124172044411802140d009b016c02dc28a01b401206ec10c01dc00e02bc35a030c0c2002435c001c1046c481d4044418c01b424604041300918362025c1e601841c8072c2de037c28e071c1a404ec03e0a0c288023c1bc04ec174070c24601c41b604ec16e05440e002641b0044412806042be029c130053409e040c01200ac186033c00e007c2be080c1240024176001c318046c196047412e030c0c202e413c044415201dc2ac06d4310044414603c429a0644168087c0ce021c2e80cb02140da42dc07fc13602e4134018413a073c2dc028417e0564172051429a0a9c1500abc16c02642e802fc2a4083414606340120a641ee036c00e040c23004c431c00241b2001c2fa02e4138036c1a4028c3a8
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part7448 : ∀ n : ℕ, 7448 ≤ n → n < 7768 → HasPair n :=
  segment 320 7448
    0x24380001c012047c08204ec00e007c02a05e40340024014001c02402e4010003c1d401b40d201dc01c009c01a0a0c012008c124005400e04b427602e402800240f8001c036052c02200e4020013c07e0680184044410a03c40b41c70082039c02606d0072004416c038402c00940120cc81cc006c00e013c07e010407000240fe001c07206081b401a405000640720a6448a072c3860be406c071c490057c0ce0b680b402e404c07bc04a00ec09c075408202dc2de09580a8218417c00fc26c02bc09001b404c00e404a05bc09c010404c08940fe05bc0e40aac08200fc06209ec090026c12400fc0fe037c10e02e40d200e405601ac0c6023c08202ac1ee17c4012094c38e01a400e00940ba0e4823e002423c001c0ba05e407006b4302090c0ea01040b401a406805ec0ea04ec1cc063c12800c40ea05b40a8014420600ac0e4090809a047405a0c400de010409a09180fe019c03605fc1a4044404e01fc1680474090036c04801b404601040be0e100260f28150044407c021c07a0bc8150050c038006c07a065c012080c03c022c00e004c12000b42bc0024062001c138009c030018c1e8008c06806940dc018c05601fc138065c0940174022040c020017c09401bc098007c1200134094021c0920514120013411800440e01360120017c118021c1a400f415609e015001040fe00c423a02e410e01d410400ac13e13100c401d4104012414400e016c01bc09e02e415c017c0fc0534186016c16e017c132051c0fe010c1e6017c0ee077431e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part7768 : ∀ n : ℕ, 7768 ≤ n → n < 8088 → HasPair n :=
  segment 320 7768
    0x6cc0d0063c0da06102f4050c2b0072c5a6046c276071c04c030c03e007c1f8022c2f804ec2a2046c32a050c11200fc16803dc23a008013000e40fe05141f803ac23e051c12801fc1a4053405e0a80206007c498051c1b402ac150009422204c421802645f005ac21c05e4578044417007cc1c80d703ac05341ee0524186047c310051c13804cc1bc05b42b006541be05ec1c8054c260083422c02141b000bc33209c02a2037c22205e4532098409e054416805b42f807503c201fc11806a436407ec1ca01842760cb01f0036c3f203c43a2050c38e0b7c1e8052c150054810407381e201c01d4088405e057c2d805441f801a03e0077417c040c1ce050c1fc074414f09ac13802e4172053434403dc03c024816c065417c01fc27602240e0063c50607fc030004c172084c260052c120046c0280900276013c0d000bc02206b40fe0b0c1c805442500f2409e097c35a030c0c20924230078422200442b0091810405c821c05e453204ec44c002418c001c2bc057c2a2047c3a204fc130004c17c052c23a062c0ee04ec128060429a05d417205341be05c8174026416c04740e003dc16e057805605c412806c40d205cc12404444d00f3c21c07ec0d0047415e053c012013c3dc02f400e052c3de06fc2d400240c2001c45605e417205f4164088c0b404a016c02ac1dc07245be04d02ea04ec09e05140a806744b2018426c08ec05a08181360ad403e05a40540680262036c1f8037c04e04c4124026409e01fc00c04fc00a047400802142dc001411e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part8088 : ∀ n : ℕ, 8088 ≤ n → n < 8408 → HasPair n :=
  segment 320 8088
    0x2bc120018c02806e403808ec1bc01740220b0c02006041b6021c0d000b45b4040c012026c286009c00e039427600440700024104001c384023c20201a406804d42ac00c4130036c260051413800ac0c2060c152040c132048c0ee0ec4260017c29a038c2da047426c03dc2b204c41c005f403e020412001cc13c026413a05140120104118092400e16a451c047c0d00024248001c0d2026416c09c0266085437204c472c030c104007c5a009f411606241ee02f410e01dc23e0b9423c039c1a4047c0fe08ac29603840b402e40ee072c24201dc0fc071c184036c18201840a8022c25c01f40e0046c414155412802643ae09ac0d203ec2860d5c14604b40e404740d003b4242054409002dc214059408c03c40d802e4124030c0c204440f00244082047420609240b401dc25006841ba0a2c3c605e4206044422404d80a80a6407007bc50c07cc07e0ffc21401a41be018409c071c2e6063c1e208ac01e040426c0264206037c01804ac02608ac014090c0c0071c010003c03202a4138006c082048c02c07cc13203dc09403cc092027427601042bc00840fe098434801dc04c021c04a006412003e00a001a406803883a8057c11800fc296065c50a050c18e00e42d20184012022c2a401bc00e070039602e40880024104001c23a022c21402a0080009479e017c2b0065428a016c07e0104172063c1a40a1401203740ee0b7c00e060407205b444200240fe001c06c05b4310072c03e028c39c071c27405c426c04542220eac2680654186015421c
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part8408 : ∀ n : ℕ, 8408 ≤ n → n < 8728 → HasPair n :=
  segment 320 8408
    0x1541a001241c200940ee0654182046c23a006c156063c35c0ffc44407ac2bc02dc0e001fc36c035c31005340d002bc1560094184059418202741ce032c0d004a428a030c21c0cb08ac045c18e1164144026c26a030c0c213fc23a12fc2f2045c136078418c023c38e059432c060434e11cc21406300da0c403a212b42680b7c0fe030422202dc26205c420602641740a641a8051c368030c07e0abc31002641be0dac23a03e021402f426c040c07206042680d5c10a06c406c00b42622c7020603dc1d4034423e02ac23c036422202442f20a740f405141a401dc276048c3e6052c16e05ec40c16f81ee039c1bc02cc04c0b7c04a02d427604c413626b815e01841b00a9c1c600fc0da021418604d029e00e42e40d54012047c1b4083400e03dc1c8037411e00242d8001c3a8037438e0a2036a00941bc0a883dc02f4284046c168000413627f013409ac1a402bc1f008341d003041d4037438e02ac17c01fc23a088404805040f803c41500eac11e002c02204ac2be03e016c0b9435c03d003c02141f0039c0360304222129c2800384302031c03002a422007241e2021406c07b8028008c17c042431e01b4022057c02001c40d2006c0f407442a209ac1a400fc16c06b42d801b43de0044118039c20007841f800e404c038404a034c150040c130057c5f002bc0b400dc40c00fc104052c18603dc12400e4260034c05a0a6417204743fe05ec054026c16c051c1be060403c015c0ee04ec3d40094048023c04602dc248037c030018c13005c408c
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part8728 : ∀ n : ℕ, 8728 ≤ n → n < 9048 → HasPair n :=
  segment 320 8728
    0x39c10004ec0380bd4246038403413bc4d6040c03c071408200b403e129c2d0135c124009c12803dc030008c04c047404a09ac14401dc02804740f805641bc069402200fc0200c9c1b60b2c16c00e43fe007c1b002dc0f402ac0f801841e600440f4038423616a407e02241b4039c08200942a00770208036c09e02bc072064c2dc03840fe019c06c01043dc042c1160a78270009c10003fc10a021411605e404e04ec116070026411cc10c036c17c05447e002e41301b9c3c202bc3a20a1004c02dc04a0424270081816c0b9428a02bc012063c05600fc00e022c10e02e41ae0024128001c24002e412404440da0ec4384026c1c0047412e023c0fc026c1ba057c230013c174023c1960444230061016e023c26200c4206057c0ea119407e02f418883400e4057c04a051c15e034c0de0b4813019ec23007cc0d800fc06c02ac0fe05ec5be00e4124036c26810cc2f40a6423e047423c01fc456024c1840a4418201fc16802840be04441b2135c3f001a41360d5c0fe00bc3180204208013c1b2021449802e41a2085403000fc150022c11605941dc022c2ac038411e02bc302040c00a02e41b4083409801b431805d40940ccc09203dc012009406c016400e0044132144c1c000241dc001c156057c1ba0630302015c27605e41f007bc0f80da412002dc0f401d41e802dc144053411801bc1e201c447402bc1c0039c1a0025c2e802e41ba038421200fc2e2017c32a0744104016c2dc11942bc026c24201fc17a03d412017c432c023c456019c184
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part9048 : ∀ n : ℕ, 9048 ≤ n → n < 9368 → HasPair n :=
  segment 320 9048
    0x1fc132017c3102364098016c16803640941d6409206040a8050c1200344104037412000fc1b4021c0c2012409c00e4118036c05610cc1500e0c2f2123c04a078c23a0af40ee01d4062007c1bc02d45be01bc10400e41b615fc08206540e000c41380abc214063c03400ac132017c1320264056016c23a00940ee25bc2060514522198c15201a406816a41200abc076030c0e0012422208dc118072c08600c422204c435c129c1ee00ac27601dc0d0090410e00c41f8107c054057c10400ac168047c04e030c0c2147c2be010417289d0046018426005c416c02642f6022c07e022c0ee051c0b6052c1f8040c3de081012209ac07200ec40c0a140e000b406c03dc0c60984086009c1c806641b4026432c03c423a01dc0d01b2409807a81d40544094051421209ac276006c054030c0c2030c1c800ec04c098409e018422205b4130065404604c421c01dc3dc00fc128046c1bc116c0e800e409e040c1b6137c0e20474034010c1b007ac1cc0294104018463c1a042f202643c20094348017c0b4020407c016c1f8050c092834017c010423a189c0ee0b7c1160b8c2a001ac172057c3e6012432a068411202a40e0018c30c01dc72001ec17c013c0d201d4136053417c013c21c01bc172051c10a0cc45340a14172036c15e01841c8018416c030c0c2013c30c0e542b0016c1a602440b400f4214090007009d405a105c13604ec2a201a40540f8c4420124206019c04e02e41300234110127c048056004607241280bd406c01c412404ec30207cc090
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part9368 : ∀ n : ℕ, 9368 ≤ n → n < 9688 → HasPair n :=
  segment 320 9368
    0x72403809dc090013c03402bc08c05ec1ee0abc28600b44c20e8c5ca0efc082009c0ce02f4222008c13015fc17c038403c098405a108c128022c414039c070134431002ac030038416c01a4068022c4080d0402804fc260047409c152c0220444020075c078048428e0af8116022c0900bfc250018c08c02dc1b600447440924248010c06602140820ab02dc046c06001041dc008c26608ec0d2013436c04ec3240a8c2ac10f4070026c05006540a801b413001a406800f40c40b24118036c044054409c05a40400a2018e00340b400c413a0474296019c09000ac63c00cc08c080c0a80414396044434e10541b002cc082165c2d809cc09c010416c15fc23c03d410e0b6c0ee02e43b2057c090024c070063008c05ec3c8155428a01a406806d40fc04d4082176429e05341840204182029c13c035c1a40fa40d005d0214031c0ea057c070036c17c032c0e40f6c26c01a40fe082c0de03b4172072c408022c0d8010416c063400e046c10e051c0160024128001d52a04e4124071c35c05ec01202e41f0047400e010c0fc055c0be00241e8001c132010418602640b6001c1862f30020072407404d80ea04d0214003c35c046c0e402a428404ec29e00440de03dc118015020600340d80274130005409804781a401dc094015c09200347840e24124027410402bc666105c1ce021c1ee90d813800e00be036c02c018415005b431004440b608ec186026c0ee01d49b40d5c1f803e0c1201bc3d40064120010c07208ac0e0007c13807bc1180a9c3e6
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part9688 : ∀ n : ℕ, 9688 ≤ n → n < 10008 → HasPair n :=
  segment 320 9688
    0x9c06c04ec174046c1d8057c2c60ac416e01841d20e6c1301734062057c2760d340ee107412805142860534124053c05604d4db0051cb0a04740e0010c04a03dc4a61d34206051c3a804c4754044447600fc3de040c0d0110404800e401c009c01a063011607cc396047c260030c0c200c43900d3438e003417000ac034009439603044800bd423a00b42b005d016405e4202009c06c05b8a14008c3780abc09005642a209642760b900de036c2f6022c22205780d802640ba03c403c040c1ce03dc0260a1439c08ac21c1b3c062014403003dc1b40a140700b442320c4402811c4056004c06802e402218fc020010c38401dc2ac0bfc3de04d81f804d04740f84532046c238004417a06542be078c23a009429a063c2f601843d40924248162c2ca00c407c10dc07a042c09400ac0920ac418c105c26a034c07e0c9c510049c6d4021c21c16341560fcc2f60964072018c1340fe4204022c06c017408602bc3a201d41bc03e00d6057c2a001bc1b6072c1bc058c11601341b00d742f8140416e026c1f80b7c1b0053411617200e1016c04c051c04a022c3560ac415e02742e411442740cbc27200fc11603a431801242da00e42d8037c3a8027c0f8174c270052c0d20e3445609041360d9c61216dc1da010c17c00941c8039c2520ca835a022c390038417213141da0f6c2220d4c16c0c7803e052c05a072c43812e416c071c0540f0c1e619ec09b040c04e09b479e053c18e05b40480b8404616bc08f03dc09c01ac5461bb4930007c0d202dc346
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part10008 : ∀ n : ℕ, 10008 ≤ n → n < 10328 → HasPair n :=
  segment 320 10008
    0x1849e406542ac16a4246039c0b4063c1c011dc24001f4112006c1ba046428a0d3c0a8018429a0da40c4023c2f20f7c230036c13c132409c04ec28e0d44214019418606641160ffc1a004ec0900b7c408128408c05ec20609bc2680244112046c40803ec08212842c4044413c02e413a0854124022c03c098c1840724182024c1ee04440700da40540ab4030051c7c601a406801c420610bc0280ffc048004c1500b7c022023c02010cc21c0824182059413c09ec13a0adc0380e343d403b403400441dc0dbc36c050c13800b45a01164594057c132010446e0f18296008c492036c33c116408605641f80a1452c0a7c924025c12003b44920834560082c1ba0c44118040c300022415a0b243240e34476022c1a412bc20603dc22c02e422a0654336048c104063c1d4063c1f007bc3f6181c2be02a424e022c1e803b41c80a141ee19ec1e2089c18602740ee02241b4080c1bc048c71412b48e8010c1b60dac18207440e0063c1b0096424e02a4a44042c29a040c3ba1464698046c168057c0d0027452e065428e03dc3ae146435c063c2880594438030c0c2046cb1c03742a806b41da051c150051c4c20e640620e384ec02a427e162c1b4057c4060c44574132c17c14c82da02742d814ac69c030413809d417290602f60534132065416c026432c057c5be063c3d21b9c11606041d00da44981944086063c12012ec45c030431000c41d8048c11805c418c00ac1d208e43100eac58a0ba441a01dc44a073841606cc28400b40721be41040904238
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part10328 : ∀ n : ℕ, 10328 ≤ n → n < 10648 → HasPair n :=
  segment 320 10328
    0x3dc6b40e4c0220034020105c15e0db494e087c07e0f6c13c06dc13a0adc06e040c0a8004422211d40720bac084013c03c01dc06c03dc09c0d9c91200fc13817c411605ec03000e4132053c09007dc18c0b0c0280c3c1340184074012c022195c0200d741680c440c6009404c07241f80f140fc0e0411808a4174004411e00dc11600fc16e297816804ac32a00e4150012c068105c2d0019c38414140e4177c15e022c918078c0de0e0423a13241d400940d800dc09a046c13808541c20f6c0f80a9c132083c0f4105c02600a450a07343d4111c11601041bc09ec1f6039c0be01441209d801360384134004c1b0069811811642f6015cf18085428810bc13609f4134083c12014ac548030c2700e1c11e162c104018c45402a418c0c841f8017426408542f40cfc4d6048c09202741f802dc4b8022c0e6083c0ee013402602bc0b80a7c17413bc17c03844c2091416e006c0e0026424600f417210bc3e6004c240026c16c0cfc2ac01bc0fa089c0d0039c0f4022c0e0023c69c03842300e344ea203c1c8030c0c2039ccae016c12201dc0b20384498089c1bc0c9c1b0109c9de02bc0f803742f4030c2e801241260f2402610cc2e201842f404ec23609642dc039c208006c054022c4c00384130026404e004c140081c28e023c12802dc0460c3c12410143c00164a6802bc102047427002640e8026c2bc0cfc57e018c03401cc28e044426401740d201dc288026c1dc071c16c009c2be119412e008c0f892103c602bc0f4127c1100c4461801644da
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part10648 : ∀ n : ℕ, 10648 ≤ n → n < 10968 → HasPair n :=
  segment 320 10648
    0x8541ee25bc3e008bc4d0039cf0a19ec22c18689e40244706111c18c0cdc4c40d7c0d205e46f0010ca5605a456e09e4236022c786080c254129c3e005ec21403384de036c15c100c972143c3d001c416e06641a4040c0b403dc6d2075428402dc3c40abc406069c1b403dc0a802bc3f8010c214080c4de0a4433c0a9c82802e409c0a44062057c1860bfc2060e4c7fe026c55406d409014f405605ec08c065407e080c324023c810063c1220d74082051c1360bfc0720e4c60e0f1c1680dac06c06ac4d410cc39281607781d64062112c9de086c7720eac3e600c40680adc69413bc05600ac150107c55e064c3f806647f202cc8e605e4236002404a057c5e617c45ea085c7e68f109a60abc60e046c138033805a0d7439600e41320654054010408600c40f4063c04e155442a00ac4b401440480abc0461ca4120009452c25bc41e181c82e03841181d34378066403806540ae194403427e456e063c7a80e1c36c00b496c0d345e614f4104009ca3e08fc418008c360078c1ce057c41219ec03007fcf180a2c5741554a3e127c1c202dc0ee0b1c54e010c022053402002bc32a06944b8051c4d402440e007843e0057c1a403dc08600440740bb4284126c94e026c2760e0c0d0019c0620f3c33805346dc0e3409e023c332051c1ce030c0c201c444e0b0c186102c562015c18c08541c2105c348072489a083c586150c07e06c4990073c02a0b4c03c06c41ce0dac0240b4c0ce0b2c1741634168040c2f600c416e0a7c0ae026408400ac1a40bcc4c0
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part10968 : ∀ n : ℕ, 10968 ≤ n → n < 11288 → HasPair n :=
  segment 320 10968
    0xbbc09c05e416c0bf432a04e403c0a7c40c08942fa01040900ac440c087c08c0bbc03005a4344084c0f4185432c05a402813a4116100c222116c0220894020039c21c04f4514022433803842a2083c07013bc31a010c64e00443c601a40682f1c98419b83dc162c116022c84c025c13008948661eac1ae10245d0087c1280a141f8144c124089432a022c0360d9429a04742f202dc214052c87e0a5c31e0f8c196010428e04440260d9c67e0cdc28805443320b7c33805e4188006c1c209841d41dfc5a6026c2be004c7ec080c4f0105c31e0ea41c80f8c1ee023c4c4109c5960e0c15c0b4c11405441bc00c034c15fc4ec076c1b606741a6105c3e005441b009ec394036c1160224b5e065c1580f6c45206ac5780d4c3d0090c18c55602a20ad47060c6c288022cca20b484d4090c368094c7ec065c0e61194368064c1b402e47de090c17406ac122098c33c0d5c0860a146de0efc4780d5c17c022cfb403384783c642ac057471a0a2c172105c116064c714065416c16bc2be072471a063c4b409b429a0654012098c41e0ccc00e063c03609cc4e400242ac001c774041437c096c072000c71a107c3380954026034c13609ec05a0c0c0e203d41ee0794054006c474010c714080c04e04ec28e004c756057c0480c240461d3411e0bfc1300c24086057c04c07941660ffc128035c03805341240eac034022ccf000fc41e047472000b477400e420612842f6009c80491b03d004444440d9c76808940f80b941b41c9c0f4087c3c40094086016475c
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part11288 : ∀ n : ℕ, 11288 ≤ n → n < 11608 → HasPair n :=
  segment 320 11288
    0xb7c056008c2f203044081b6c086063c55e1d4021809b4272050c6302b34104069c256a3984fe0b7c634068421409046e4053c076071418c0acc4f2053c2f2072c0d800c40ee04ac27a072c08600ac888071c2f216a43560b2c52204580e00b7c174057c2760404604110416e1d7c1ee078c3640b7c344022c0d004ac28c09e4326010c510080c15e055c44a051c218030c0c2111c0621f0c85e00ec32e0a1443e147c8ca0d3460406fc05621a8c120bcc2b00714086058c55e0b0c3b807ec344010c5d005240d661082a20b1423a08fc13407141b413245c402641ce098405a109c55e05b432e07ec05400c45b805b41c2077404e00ac2220464338075c048052c21c040c31e111c4d406545a60c442d40a148e801dc5c403dc03807743800454034086c562075c116010c5d000b44c010bc2ba0b2c3d4009c0f801842f4008c1f80a7c4060ad40d27ff85c40d6418c0984380127c5b8039c3d00f3c09e0e5c5b803845e60a8c374057c80a07c42d40ad470e053c5a60554174132c0b40b5c1d401ac16e1b6c112053432c97e03b60a8c116051c1c8055462207a42be063415e05543400ad411613dc1bc02dc2be135c88e04ac1b60ac434002bc09006641b0018808c0a8c1161fa495a259c2ac105c2eaa8000d205cc31e0a8c29a026c9ae04ec44209cc136013c134103429a053c28e023c07009ec36a0cfc288aaa079201a40680a2c20a067c0b4040c288120c08604e475004743e209cc17c022c0a803dc2f4081c33204cc6480bb417204ac338
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part11608 : ∀ n : ℕ, 11608 ≤ n → n < 11928 → HasPair n :=
  segment 320 11608
    0xbfc3f4ab484e8109c3ba09bc5be057c6d4394c1b4079c29e04d428410d0168036c1d807bc2360bec036080c1d205341e809dc79e1c2c238051c1e20afc4a405e4232057c026029c15003742ac07cc2840304666063c260006c1b402e4666028c2f80534866004c540098c29a03d4324041c138052432a078c1c00304132092428e12841ba0544414031431e105c2e4031c0360d0401606b4218022c120080c220035c0ae0a9c63c002c118108c026040c1a008ac292032c27e110445c0d04030006c56a03dc43e05345742b14104004c744051c2f414ac022145c0200c5c66410d418406041820f143241554296057c45c10dc0ee004427e034c4e0053c31605c42180e7445c0c5c0740ffc0e0053444a0e7831c128435c05944e019007de0abc3320f1c44a0e240d00e4c22413245e8113c2be078c1a40b6443e015c232030c0c210544c80b6c50a040c062051463003382ac1194214049c29e072c25c03dc056071c5ca05e422c078c1860f1c20604c429a00482600b2c4d4053c2321824236290448603a428e0264392048c4d4047c28809242480fcc1ee3270310092416800c44da03dc4061fa432c00ac48c0d3479e162c062010c48604ac4d80bdc7640e7440601dc2a408ac0569ed06ba0c4432c08ac05a0a842560c8c310062405403c44b60ac48b62bec04e018457c05a42a40b7c0480664046053c25c13bc13205b4284080c25c03741c200c44d40dac0381f2c27800ac0340c44274069c062009c5b800b441406843b60cdc118009c4b4
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part11928 : ∀ n : ℕ, 11928 ≤ n → n < 12248 → HasPair n :=
  segment 320 11928
    0x1b7c246021c21404741a009642400e0c31e04441520abc29a053413c0444152022c69001d44f010bc12e02dc2ac01bc1c0135c2b4097428802bc13c041413a1b7c3c602e413c063c13a017c318083c2b0016c58a0c1c44403d42f4026c1f801fc28e050c30c0f9c146088428802242080124302022c2c40bcc1ba036ca0c08ec2b8104c1a2089414c08ec4aa035c586053c1dc040c50a02e4184057c1160b642e8032c55e03b41a0022c2e202e41b403dc1c809f42c402e415a05341dc10bc8e825801c003b41bc022c33c0b0c2d003b41b60a6c4c20bc42ca09841b009643f006d429e048c16a05443f0071c1c0063c1ea0fcc33008781ba03cc1a00c9479e053c178111c896076c33c0a7c28e05942842e004c2ad7028803e420602a449805542a00b7c1a0063454609a418410bc182025c33c095c17c79e04c202a433c04ac42a048c24e02a4172080c24414bc206027416c294818404a405a0274324037418a0594054109c34e01fc5be051c04e0664354095c270045c0484180046065c268048c196028c39605b42640594284022c3900d340382af81ca109c03405e032a06fcfc209943f600b41b40fe44b8020c342009c31e120c1a6008c13003742460a14392146436c0b48128141c23c0914124050c436048c116335836004741ee065421403641a402b477e063c27e030415803443c4114c1d003ac20603742f4048c5b406644140adc5b0068428423bc3ba1ebc1d806541d0072418610f41d2083433202d41ee48f0280078c20805ec4e6
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part12248 : ∀ n : ℕ, 12248 ≤ n → n < 12568 → HasPair n :=
  segment 320 12248
    0x18c0561324114055c0c401745b602bc132044c36a098415e00f417a017c05a0e4c098016c23a01340540ffc0921ac8120026c04e0d742361a5013e0374048021c04600c4156023c69a046c2b400ac222098c0b815540e606a40380dac0b201d403407241449d8020801bc00600b415c053c1ce129c134009c144001c574008c3d421881d4017c0ee0abc116016c17409bc5c8116415e1aec17409d40fa468c0e01d80174067c0b814f4264012416e04ac0b2024c0ce005c1f8071c0d0128415e0f7c1b005e46ac092410a01cc2ca080c0f4030c0c21d081d40f5c136ba1810a082c2643a9818c039c24015541d403380ca03840d403941d40164136039c134082c1c8053c136038413405441c864501740e1c13403cc1bc06f416e02640da01cc1bc007c11e0b4c1ee09dc1b60dac11e181c0da058c15e08e40e802dc23007242d004ac0e2378c10e02bc2ca016407e02f4182217c1da01dc4c0155411602bc1da05a407202f40fc019c2a0026c06c02ac0f804fc24601f40f4081c136022c134026c0f402ac0ea06643a2014416c039c06200bc2a0023c172039c0de18345d0019417203840561aec04a071c11201fc0fe0214246046412402dc71c00fc22e0a7c7c604742f600e45b80654286063c1dc02440be063c31002dc23001b42f42ea00b602dc11600c40f800940ce02dc0f400ac4923c9813004ec31e02bc264023c1c004ec116039c24601c4130690011c0384240026c098047423a0724094026c092057c152046c2ac023c1240474230
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part12568 : ∀ n : ℕ, 12568 ≤ n → n < 12888 → HasPair n :=
  segment 320 12568
    0xb9c04602dc08c023c36c089c1b4053411602bc3f00374082051c03806c43600e0c0340fb44d010b84d404d431000b403e0e5c55e026c070009c4c4145c214008c68801a406803041ce023c256063c1a0024472c05d41360c9c13406dc1c202d4208120c684007c348b6d047600ac47c0374414089c4780f3c1160a5c5be06ec11e0b7c18208a440801043c4078c35c040c01204245ce133c00e09dc02a12083c60024014001c024079401c003c01a1bdc04e0f0001c005401abf40030080c04600540f8003409609ec028051c794003405a06dc0221194020109c0540338034039c3d418e804e0adc1ba00b42a207240480044046009c2c61bf807e008c42a0abc674022c07e053c2da4d08038127c072019c034078c1a006bc072065406400b408c05d406c063c394009c392073c0b4008c05802dc32a16fc09c037c0520d7408c02bc0a804ac184012c06e08bc090074c04c041c04a03dc0c6089c04c01a404a06840e4026c08200fc338022c0ba09ec05800fc08c06640d8023c05200e40680c940c600a4082012c2ce53100a2053c33c01a406800940ba0534286078c7be00940fc010409a11947a800dc18608dc3c401a406819cc50a0adc324145c0f802a40ea00a40f426f43e00cdc0e404ac09a042c07402740de010407c039c07a05440d8080c3d003840980f1c2760adc094048c092079c18c010423205242d8079c1ce089c07c018c07a079c1500ec40be01742ac22f01c2053c3c80144062100c102031c40601d408600b81ce013438e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part12888 : ∀ n : ℕ, 12888 ≤ n → n < 13208 → HasPair n :=
  segment 320 12888
    0xf1c30c5eb00e801a406801d42f4103c0e20654230132428803d40c4063c1c205bc8880b0c136039c134024c82e0fc8214038439e06644920f8c2080e1c15201cc4d4098c0ac0a2c20602041ce010411e0f1cb36022caaa0124208057c074109c1c2032c13c0e3411617742d00164514024c1ee05ec2caa75834002dc18c05ec3c607884c6051c0f802bc2ac02f40f4015c0f8172049806f80f4051c31e02444560dac3be039c17417f429a026c1b4039c16e1aec8b205e41c0038418208e018c023c1ba0a442ea084030c174815e057c116072443801c41c01d5433209645a6019c1ba06542f4109c174034c29e03b41a012ec16e04444c002dc206040c8b205e431002dc3d402bc60c046c586065415e02bc136033c134063c28410cc15c08541840e1c18203dc264026c622355c57809dc2d0026c2f219046980ad811e023c184057c18205447e0023c4908d187ee05d43f0036c1360594134022c2461d244c0048c2ac02a4240b130256057c66e040c33c09ec29e059447c02741ce1ec811e020c12203dc0f408841b405349920e5c1c20bfc214051c28e1b7c324039c05a0a5c28809f419c038405416142060e7c444059404e194420e09dc05a08fc0480654046022c054080c0f4048c48206ac04e8010622135c1ee1bdc0480374046039c034040c6f012680e803843d400b40b402dc0e20a14038009c4ec02a4034008c3321d200a8089c42a00b44d0030405a09ec72c009c1dc094c054008c41e057c4c4026c04e0e6c3200cfc28408bc048
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part13208 : ∀ n : ℕ, 13208 ≤ n → n < 13528 → HasPair n :=
  segment 320 13208
    0x1c0560de8156053d3560c782f604cc6c001046261d403b00664ba603cc11e117c15e0724144080c0ce03b43e004cc4d41ad425c019c32c06541d4105c3e2147c86600c42ac04ac3d0069c6e600ac1c8053c2f206840740e5c05a080c3c4084c0f8014405402241360abc13403bc04e043c1cc0b7c3fe14bc04800f8046039c3140cdc288077c13c015c10a0f1c31e04ac11e0cdc038057c2be0024034001d0be02a430c025c44e00b44ee04ec2ca1dd4460009c75202742ac008c1030b7c130051c1ce08fc2b00b4c4fa3ef8ec4052c4f602dc0f80b2c1c206040f4096c0da02bc6ba1928172095471c072428e052416c039c2ea04442a0022c13c038413a076d2de026c1ae00c03f8052c2d003382b002f417006642ca023c00e1194086079c93000248b6001c06207242d00dac19602ac3441b7c18c040c634056405605a41ce00544b402dc188045405a03dc214098436e02bc054006c1300a147c405a404e0084214004412800b404805540460abc4fa021406c026c4f6047420600c40d20bfc5b003b403800ac2f4023c0340444116010c246007c40600b415801b4126075805c009c0e606ac8e8008c04c035c04a03280b4048c3ca0304230109c18c059c21400fc4fa07540a8065c13600e4122066427003c43b8105c2060c1c09c0adc4060cfc332014417400ac5b0036c578009409008180b817ec08c02a424605540b20b4c15e163c2400de8082079c15e0274aaa08541da23ac1da021c246083c60415542300bfc0ae02e4070041454e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part13528 : ∀ n : ℕ, 13528 ≤ n → n < 13848 → HasPair n :=
  segment 320 13528
    0x50c2f4120c5540b9c57c0e78dea083447c05445fa080c0ee0a5c28402a48ca03745cea75843402dc7bc2d6c53e09c00e00274516065c0f4057c1dc064c18c05b41f007bc21806ac7e00adc0d0039c1e8030438ac82840603841e216fc79e287c2be030c0c2022c174065c1c0023c338064c16e36b01ba074433209dc8342c7c2ac09006382044414053c634441015e094c10e2c7c8a4072c3560cdc05a071c29a02dc1a0000c054041c4d8026489602bc04e0cdc28e06b44d0104804811400460abc52413fc59404ad068251c4c406640ea026c1360c6c038040c0e4098c03415902bc005c0de01dc3ce00b435603940d8031ca32009c3d40a0c4a4008c11e213c66e0604954082c394059439201842b2053c68006fc4b8055c1ce135c0be05c42180e7c58e1a54a14ade80b6043c1c207702d2078c3321b7c4d405b43d0120c0f8109c0d205a40f4308447c082c27604ac47808dd1c2045454005a4dfe039c09805a47082378094038409205147ec0bfc754043c4fa1bdc0b4bb084f6021c262186479e050c5fe0abc214181c0a804c422c94e022a2c3432a06811b201d471c046c09c053c11201bc1520cdc32a047c4f602dc26406d0090080c31c037c08c02bc16e017c4ba0abc35c016c1ee00c40820a8c13a10186c00bfc2aa07a415e1f2c222026c1c8010c246012421c1f1007007a42de09e817a023c1bc01a406803c418c24680a20d74cfe066432a28ec3940f6c35c08341da08004f6221406205a40ae08ec1360a8c13403041740024454
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part13848 : ∀ n : ℕ, 13848 ≤ n → n < 14168 → HasPair n :=
  segment 320 13848
    0x31c05a073c02808e82b40e1c054035c022048c0200b6404e0cdd20ccf301a00adc048032c0460a1433815bc94e00441c003b41160b5c1da062c04c06540383c2829a13dc034063c86c05a46e42e8818400b418203e830c28d4250009c2d20b64288008c13c05340740b5c318062c2d4051c09c44b033c2af83980f6c2e600946300b9c12e059457806644d4037408c0a8c1dc109c67e05cc184015c182031c3240d345fe0ad50d202a48e8b46041a105c380098c3d203981fc0534dee02742d001fc1c0051c37404e407e01a41ba05949a6031c2dc6902922aaa02f00964072037c25009cd0be040c06c1a1829203b460e0e5cb2206c429e048c1a003dc1c212804060880bd817bc0d20bcc2bc1f8cf2601042a0cb7016e09cc2d2060c4d4160c04c08ac04a022c5d0c9181840b041820b9c3240b1840600fed84040c0b4013ccd600e4206040c88e071c13c0c3013a03dc05a05f1bba0ca821e034c05405e4394059428a009404e0acc30e08941ee05b00480374046087c1360274090086056e06e408c2320174007c29e0cfc03805a416ec8280340bf426c06dc1500a7c26800b4116030461e18bc262009c15e037c246008c070105c2844efc2400374d1e01a4068037c138093821e060c33805a4132071c32a03b423000a0342041c586060c21800888ca05b423e05f423c030412012841361bf0134055c1ce05e4118031c5240cdc9e40104256065402a03841c2123aeec063c6740964498019c11e105c104076c5f421043940624392cf3070e
    (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem part14168 : ∀ n : ℕ, 14168 ≤ n → n < 14305 → HasPair n :=
  segment 137 14168
    0x264237c3b404442d204fc71a023c3ae02dc23019fc5ac0a7446003cc15802bc7fe080c2f80ffc1a014bc2a01b802b0048c4340938246135c0ce18901ee05a41da026c5741ecc2e419dc31e0464214135c72e4018546023c208d20023002a469c09f8364036c2064df83a2019c0fe0828152027439c01b88a20b7c3560748270029c19cbb09e5a0f1c4d47ad032e05941ee0cdc2640bbc13c07ec13a0c1c38402e4208075c1dc028cb5203745740414d7614bc4f806f8d7e09841be1aec5be080c32e0a0c67433d024603d42b00774326082c03c26d81c006541a6030434813dc1ba063c2a2048c03014842860e34230
    (by decide +kernel)

theorem full_range : ∀ n : ℕ, 728 ≤ n → n < 14305 → HasPair n :=
  (combine (combine (combine (combine (combine part728 part1048) (combine part1368 (combine part1688 part2008))) (combine (combine part2328 part2648) (combine part2968 (combine part3288 part3608)))) (combine (combine (combine part3928 part4248) (combine part4568 (combine part4888 part5208))) (combine (combine part5528 (combine part5848 part6168)) (combine part6488 (combine part6808 part7128))))) (combine (combine (combine (combine part7448 part7768) (combine part8088 (combine part8408 part8728))) (combine (combine part9048 (combine part9368 part9688)) (combine part10008 (combine part10328 part10648)))) (combine (combine (combine part10968 part11288) (combine part11608 (combine part11928 part12248))) (combine (combine part12568 (combine part12888 part13208)) (combine part13528 (combine part13848 part14168))))))

/-- Proper divisors for excluding the last missing index. -/
def rejects (v d : ℕ) := decide (1 < d ∧ d < v ∧ d ∣ v)

lemma rejects_sound {v d : ℕ} (h : rejects v d = true) : ¬ v.Prime := by
  intro hp
  obtain ⟨hl,hu,hd⟩ := of_decide_eq_true h
  rcases hp.eq_one_or_self_of_dvd d hd with hh|hh <;> omega

def rejectAt (k d : ℕ) : Bool :=
  let v := reconstruct 14 k
  let w := reconstruct 14 (727-k)
  let q := v.2+w.2/2+1
  decide (v.1 = k ∧ w.1 = 727-k) && (rejects q d ||
    (decide (q-1 < 8192) && rejects (packed 384 13 91 / (2^384)^(q-1) % (2^384)) d))

lemma reject_sound {k d : ℕ} (h : rejectAt k d = true) :
    ¬ OMA.S_oeis_a234567.Good 727 k := by
  rintro ⟨-,hp,hP⟩
  simp only [rejectAt, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  have v := reconstruct_ok 14 k
  have w := reconstruct_ok 14 (727-k)
  rw [h.1.1] at v
  rw [h.1.2] at w
  rw [v,w] at hp hP
  rcases h.2 with hh | ⟨hu,hh⟩
  · exact rejects_sound hh hp
  · rw [← readCount _ hu] at hh
    exact rejects_sound hh hP

def divisors727 : List ℕ :=
  [2, 2, 3, 3, 2, 3, 3, 2, 2, 3, 3, 5, 2, 2, 5, 3, 463, 19, 3, 3, 3, 3, 3, 3,
   3, 3, 3, 5, 7, 7, 11, 2, 2, 3, 3, 2, 5, 3, 23, 5, 2, 3, 11, 2, 5, 3, 5, 5,
   5, 2, 3, 5, 13, 5, 2, 5, 13, 3, 3, 5, 13, 13, 3, 3, 2, 3, 3, 2, 3, 3, 3, 3,
   2, 3, 7, 7, 2, 3, 11, 2, 2, 11, 5, 2, 3, 3, 5, 3, 2, 167, 3, 3, 3, 2, 2, 2,
   13, 3, 7, 13, 2, 2, 2, 7, 2, 3, 3, 2, 5, 2, 23, 11, 2, 7, 5, 3, 23, 3, 3, 2,
   5, 2, 3, 7, 3, 2, 3, 2, 7, 13, 3, 3, 2, 3, 7, 3, 11, 3, 3, 2, 3, 5, 5, 3,
   11, 11, 3, 5, 3, 7, 13, 2, 7, 3, 3, 2, 2, 3, 5, 3, 2, 3, 3, 2, 13, 3, 2, 7,
   13, 7, 13, 2, 2, 3, 11, 3, 7, 2, 3, 2, 11, 17, 3, 2, 2, 3, 3, 3, 3, 3, 17, 167,
   2, 2, 5, 7, 7, 2, 3, 3, 2, 13, 13, 2, 5, 3, 2, 2, 17, 3, 5, 3, 2, 2, 3, 17,
   5, 3, 3, 3, 3, 3, 5, 2, 2, 3, 3, 2, 2, 13, 3, 3, 11, 3, 5, 2, 3, 7, 2, 2,
   2, 3, 3, 11, 17, 3, 2, 2, 2, 2, 7, 11, 13, 2, 5, 3, 2, 2, 17, 2, 3, 3, 3, 2,
   2, 3, 5, 167, 3, 7, 7, 3, 2, 7, 7, 17, 2, 3, 167, 5, 2, 2, 5, 2, 3, 13, 3, 2,
   3, 2, 7, 2, 3, 7, 5, 2, 5, 2, 7, 3, 17, 2, 5, 2, 2, 5, 5, 2, 5, 7, 11, 3,
   5, 3, 13, 2, 3, 3, 3, 3, 3, 3, 2, 17, 5, 3, 3, 2, 2, 3, 17, 3, 3, 3, 2, 3,
   5, 3, 3, 3, 3, 2, 2, 2, 2, 13, 7, 2, 13, 17, 3, 3, 3, 3, 11, 3, 5, 13, 3, 2,
   13, 5, 2, 3, 5, 2, 5, 2, 2, 3, 2, 3, 2, 2, 2, 2, 3, 2, 3, 2, 3, 3, 3, 2,
   5, 7, 3, 5, 3, 5, 2, 7, 2, 5, 5, 2, 19, 2, 3, 2, 2, 11, 5, 3, 2, 5, 5, 2,
   3, 11, 3, 167, 7, 17, 13, 2, 2, 2, 2, 2, 7, 3, 2, 3, 2, 3, 2, 3, 3, 7, 7, 3,
   5, 3, 3, 7, 3, 2, 13, 2, 7, 5, 3, 2, 3, 3, 3, 2, 2, 7, 5, 5, 3, 13, 2, 2,
   17, 3, 5, 5, 5, 3, 7, 2, 2, 3, 5, 11, 903500267, 7, 13, 3, 2, 3, 3, 2, 3, 3, 7, 3,
   11, 5, 5, 2, 2, 2, 3, 2, 2, 13, 3, 11, 5, 3, 3, 7, 3, 3, 5, 2, 2, 2, 19, 2,
   19, 3, 2, 5, 2, 3, 7, 11, 2, 3, 3, 2, 5, 5, 3, 7, 2, 3, 3, 3, 3, 7, 2, 2,
   3, 5, 17, 5, 23, 3, 2, 2, 3, 17, 3, 3, 2, 7, 3, 3, 7, 5, 2, 2, 3, 7, 5, 3,
   7, 3, 3, 3, 19, 7, 23, 2, 2, 3, 3, 2, 2, 2, 3, 3, 2, 3, 5, 7, 3, 17, 3, 2,
   3, 7, 23, 3, 23, 3, 5, 2, 2, 3, 13, 2, 2, 7, 5, 5, 2, 5, 3, 2, 23, 5, 17, 2,
   2, 3, 7, 11, 3, 2, 7, 2, 2, 167, 7, 3, 17, 3, 3, 167, 7, 7, 7, 2, 3, 5, 7, 2,
   11, 3, 3, 7, 2, 23, 2, 2, 2, 7, 17, 5, 11, 5, 3, 3, 2, 5, 5, 2, 3, 2, 3, 2,
   23, 3, 5, 3, 11, 11, 13, 2, 5, 13, 3, 2, 11, 5, 2, 7, 2, 13, 5, 2, 3, 2, 5, 3,
   2, 3, 2, 7, 3, 2, 3, 2, 2, 7, 3, 2, 19, 3, 3, 2, 2, 3, 17, 3, 3, 3, 3, 2,
   3, 3, 3, 2, 7, 3, 3, 2, 2, 2, 5, 2, 2, 17, 11, 3, 2, 2, 3, 2, 2, 2, 7, 2,
   2, 3, 2, 2]

def rejectScan : ℕ → List ℕ → Bool
  | _, [] => true
  | k, d::ds => rejectAt k d && rejectScan (k+1) ds

theorem rejectScan_sound {k : ℕ} {ds : List ℕ} (h : rejectScan k ds = true)
    (j : ℕ) (hl : k ≤ j) (hu : j < k + ds.length) : ¬ OMA.S_oeis_a234567.Good 727 j := by
  induction ds generalizing k with
  | nil => simp at hu; omega
  | cons d ds ih =>
    rw [rejectScan, Bool.and_eq_true] at h
    rw [List.length_cons] at hu
    by_cases hj : j = k
    · subst j; exact reject_sound h.1
    exact ih h.2 (by omega) (by omega)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem reject_check : rejectScan 1 divisors727 = true ∧ divisors727.length = 724 := by
  decide +kernel

theorem boundary : OMA.S_oeis_a234567.a 727 = 0 := by
  classical
  unfold OMA.S_oeis_a234567.a
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro k hk
  obtain ⟨hkk, hg⟩ := Finset.mem_filter.mp hk
  obtain ⟨hl, hu⟩ := Finset.mem_Ioo.mp hkk
  by_cases h : k ≤ 724
  · exact rejectScan_sound reject_check.1 k hl (by rw [reject_check.2]; omega) hg
  · obtain h | h : k = 725 ∨ k = 726 := by omega
    · exact (by subst k; decide : ¬2 ∣ (727-k).totient) hg.1
    · exact (by subst k; decide : ¬2 ∣ (727-k).totient) hg.1

theorem positive_range (n : ℕ) (hl : 727 < n) (hu : n ≤ 14304) :
    0 < OMA.S_oeis_a234567.a n := by
  obtain ⟨k,m,p,hk,hm,he,ht,hp,hP⟩ := full_range n hl (by omega)
  exact OMA.R_oeis_a234567_R1.a_pos_of_witness hk hm he ht hp hP

end OMA.Range234567

theorem OMA.solution : OMA.R_oeis_a234567_R1_H3_R1.H1 := by
  intro n hl hu
  exact OMA.Range234567.full_range n (by omega) (by omega)
