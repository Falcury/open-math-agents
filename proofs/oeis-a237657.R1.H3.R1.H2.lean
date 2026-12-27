import OMAReductions.R_oeis_a237657_R1_H3_R1

-- Credit: @Falcury
/-!
The prime count grows by at least a fifth on doubling. For n ≥ 8192, estimate the
central binomial coefficient, charging the small prime factors only once each
at log(2n) and bounding the middle range by Chebyshev's theta. Below 8192,
monotonicity reduces the task to exact counts at interval endpoints.
-/
open Finset
namespace Doubled
open Real

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/oeis-a354159.lean#L507-L545
-- Credit: @FahadSirafy
lemma pi_simple (n : ℕ) : 3 * n.primeCounting ≤ n + 9 := by
  have h : Nat.primeCounting 6 = 3 := by decide
  by_cases h6 : n < 6
  · have := Nat.monotone_primeCounting h6.le
    omega
  have h' := Nat.primeCounting_add_le (a:=6) (k:=6) (by decide) le_rfl (n-6)
  rw [show 6 + (n - 6) = n by omega, h, show Nat.totient 6 = 2 by decide] at h'
  omega

lemma pi_integral (y : ℝ) (hy : 2 ≤ y) :
    (∫ t in (2:ℝ)..y, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) ≤ y/3 + 3 * log y := by
  have hpos (t : ℝ) (ht : t ∈ Set.uIcc 2 y) : 0 < t := by
    rw [Set.uIcc_of_le hy] at ht
    linarith [ht.1]
  have hi : ContinuousOn (fun t : ℝ => t⁻¹) (Set.uIcc 2 y) :=
    continuousOn_id.inv₀ (fun t ht => (hpos t ht).ne')
  have hm : Monotone (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ)) :=
    fun _ _ h => Nat.cast_le.mpr (Nat.monotone_primeCounting (Nat.floor_mono h))
  have hp : IntervalIntegrable (fun t : ℝ => (Nat.primeCounting ⌊t⌋₊ : ℝ) / t)
      MeasureTheory.volume 2 y := by
    simp_rw [div_eq_mul_inv]
    exact hm.intervalIntegrable.mul_continuousOn hi
  have hh : IntervalIntegrable (fun t : ℝ => 3 * t⁻¹) MeasureTheory.volume 2 y :=
    (continuousOn_const.mul hi).intervalIntegrable
  have maj : (∫ t in (2:ℝ)..y, (Nat.primeCounting ⌊t⌋₊ : ℝ) / t) ≤
      ∫ t in (2:ℝ)..y, (1:ℝ)/3 + 3 * t⁻¹ := by
    refine intervalIntegral.integral_mono_on hy hp (intervalIntegrable_const.add hh) ?_
    intro t ht
    have ht' : 0 < t := by linarith [ht.1]
    have h : 3 * (Nat.primeCounting ⌊t⌋₊ : ℝ) ≤ (⌊t⌋₊ : ℝ) + 9 := by
      exact_mod_cast pi_simple ⌊t⌋₊
    have hf := Nat.floor_le ht'.le
    change (Nat.primeCounting ⌊t⌋₊ : ℝ)/t ≤ (1:ℝ)/3 + 3 * t⁻¹
    field_simp
    linarith
  rw [intervalIntegral.integral_add intervalIntegrable_const hh, intervalIntegral.integral_const,
      intervalIntegral.integral_const_mul, integral_inv (by
        rw [Set.uIcc_of_le hy]; simp), smul_eq_mul, Real.log_div (by linarith) (by norm_num)] at maj
  linarith [Real.log_two_gt_d9]


-- Adapted from the proof of A204814, counting only primes in the small range.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8f28ef159670fc0b6fca72fc12a84ca132752313/proofs/oeis-a204814.R1.H2.lean#L63-L113 (via LTS Wiki)
section
open Nat Finset
/-- Refines the prime-factor split in mathlib's proof of Bertrand's postulate.
The small-prime estimates are those of Patrick Stevens and Bolton Bailey,
Mathlib/NumberTheory/Bertrand.lean, copyright 2020, Apache-2.0. -/
theorem centralBinom_with_count (t : ℕ) (ht : 2 < t) :
    centralBinom t ≤ (2*t) ^ (primeCounting (2*t).sqrt) * 4^(2*t/3) *
      (2*t) ^ (primeCounting (2*t) - primeCounting t) := by
  let f := fun p : ℕ => p ^ (centralBinom t).factorization p
  have hpos : 0 < 2*t := by omega
  have hall : centralBinom t = ∏ p ∈ primesLE (2*t), f p := by
    rw [← t.prod_pow_factorization_centralBinom, primesLE_eq_filter_range]
    symm
    apply Finset.prod_filter_of_ne
    intro p _ h
    contrapose h
    simp [f, Nat.factorization_eq_zero_of_not_prime _ h]
  have hbody : ∏ p ∈ primesLE t, f p = ∏ p ∈ primesLE (2*t/3), f p := by
    symm
    apply Finset.prod_subset (primesLE_mono (by omega))
    intro p hp hnot
    have hle := Nat.le_of_mem_primesLE hp
    have hprime := Nat.prime_of_mem_primesLE hp
    have hl : 2*t/3 < p := by
      by_contra! hn
      exact hnot (Nat.mem_primesLE.mpr ⟨hn, hprime⟩)
    have hh : 2*t < 3*p := by omega
    simp [f, Nat.factorization_centralBinom_of_two_mul_self_lt_three_mul ht hle hh]
  have hsmall : ∏ p ∈ primesLE t, f p ≤ (2*t) ^ (primeCounting (2*t).sqrt) * 4^(2*t/3) := by
    rw [hbody, ← Finset.prod_filter_mul_prod_filter_not (primesLE (2*t/3)) (· ≤ (2*t).sqrt)]
    apply mul_le_mul'
    · refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
      rw [Finset.prod_const]
      apply pow_right_mono₀ hpos
      rw [← primesLE_card_eq_primeCounting]
      refine Finset.card_le_card ?_
      intro p hp
      obtain ⟨hp, hle⟩ := Finset.mem_filter.mp hp
      exact mem_primesLE.mpr ⟨hle, prime_of_mem_primesLE hp⟩
    · apply le_trans _ (primorial_le_four_pow (2*t/3))
      refine (Finset.prod_le_prod' fun p hp => (show f p ≤ p from ?_)).trans ?_
      · obtain ⟨hpp, hlarge⟩ := Finset.mem_filter.mp hp
        refine (pow_right_mono₀ (one_lt_of_mem_primesLE hpp).le ?_).trans (pow_one p).le
        exact Nat.factorization_choose_le_one (Nat.sqrt_lt'.mp (lt_of_not_ge hlarge))
      · apply Finset.prod_le_prod_of_subset_of_one_le' (Finset.filter_subset _ _)
        intro p hp _
        exact (prime_of_mem_primesLE hp).one_lt.le
  have hsub : primesLE t ⊆ primesLE (2*t) := primesLE_mono (by omega)
  have htail : ∏ p ∈ primesLE (2*t) \ primesLE t, f p ≤
      (2*t)^(primeCounting (2*t) - primeCounting t) := by
    refine (Finset.prod_le_prod' fun p _ => (show f p ≤ 2*t from Nat.pow_factorization_choose_le hpos)).trans ?_
    rw [Finset.prod_const, Finset.card_sdiff_of_subset hsub, primesLE_card_eq_primeCounting, primesLE_card_eq_primeCounting]
  rw [hall, ← Finset.prod_sdiff hsub, mul_comm]
  exact Nat.mul_le_mul hsmall htail


end

lemma small_cost {n : ℕ} (hn : 8192 ≤ n) :
    let L := Real.log (2*n)
    0 < L ∧ L ≤ (n:ℝ)/800 ∧
      ((Nat.primeCounting (2*n).sqrt : ℝ) + 1) * L ≤ 0.058 * n := by
  let s := Real.sqrt (2*n)
  have nx : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have hs : 128 ≤ s := Real.le_sqrt_of_sq_le (by linarith)
  have sq : s^2 = 2*n := Real.sq_sqrt (by positivity)
  have Lpos := Real.log_pos (show (1:ℝ) < 2*n by linarith)
  have sp : 0 < s := by linarith
  have le : Real.log (2*n) ≤ 10*s/128 := by
    have h := Real.log_le_sub_one_of_pos (show 0 < s/128 by positivity)
    rw [Real.log_div sp.ne' (by norm_num), show (128:ℝ) = 2^7 by norm_num,
      Real.log_pow] at h
    rw [← sq,Real.log_pow]
    norm_num at h ⊢
    linarith [Real.log_two_lt_d9]
  have small : (Nat.sqrt (2*n):ℝ) ≤ s := by
    unfold s
    exact_mod_cast Real.nat_sqrt_le_real_sqrt
  have cnt : 3 * (Nat.primeCounting (2*n).sqrt:ℝ) ≤ (Nat.sqrt (2*n) : ℝ) + 9 := by
    exact_mod_cast pi_simple (2*n).sqrt
  refine ⟨Lpos,by nlinarith [mul_le_mul_of_nonneg_right hs sp.le],?_⟩
  have coeff : (Nat.primeCounting (2*n).sqrt:ℝ) + 1 ≤ 0.37 * s := by linarith
  exact (mul_le_mul coeff le Lpos.le (by positivity)).trans (by nlinarith)

lemma upper {n : ℕ} (hn : 8192 ≤ n) :
    (Nat.primeCounting n : ℝ) * Real.log (2*n) < 2*n := by
  have nx : (8192:ℝ) ≤ n := by exact_mod_cast hn
  have h : (2:ℝ) ≤ n := by linarith
  have hθ := Chebyshev.theta_eq_primeCounting_mul_log_sub_integral h
  rw [Nat.floor_natCast] at hθ
  have hθ' := Chebyshev.theta_le_log4_mul_x (by positivity : (0:ℝ) ≤ n)
  rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow] at hθ'
  norm_num at hθ'
  have p := pi_integral n h
  have b : 3 * (n.primeCounting:ℝ) ≤ (n:ℝ) + 9 := by exact_mod_cast pi_simple n
  have s := (small_cost hn).2.1
  have le := Real.log_le_log (by linarith : 0 < (n:ℝ)) (by linarith : (n:ℝ) ≤ 2*n)
  rw [Real.log_mul (by norm_num) (by linarith)]
  linarith only [nx,b,s,le,p,hθ,hθ',mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) n),mul_le_mul_of_nonneg_right Real.log_two_lt_d9.le
    (Nat.cast_nonneg (α := ℝ) n.primeCounting)]

end Doubled
namespace Doubled

/-- Keeping the exact prime count below the square root bounds the cost of
the small factors by 0.058 n. The middle factors cost at most two thirds
of the log of 4^n, leaving more than 0.4 n in the doubled interval. -/
theorem mass {n : ℕ} (hn : 8192 ≤ n) :
    0.4 * (n:ℝ) < ((Nat.primeCounting (2*n) - Nat.primeCounting n : ℕ) : ℝ) *
      Real.log (2*n) := by
  let t := (2*n).sqrt.primeCounting
  let d := Nat.primeCounting (2*n) - Nat.primeCounting n
  let q := 2*n/3
  have ht : 4^n < n * ((2*n)^t * 4^q * (2*n)^d) :=
    (Nat.four_pow_lt_mul_centralBinom n (by omega)).trans_le
      (Nat.mul_le_mul_left n (centralBinom_with_count n (by omega)))
  have ht' : (4:ℝ)^n < (n:ℝ) * ((2*n : ℝ)^t * 4^q * (2*n:ℝ)^d) := by
    exact_mod_cast ht
  have np : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have lh := Real.log_lt_log (by positivity) ht'
  rw [Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_pow] at lh
  have le : 3 * (q:ℝ) ≤ 2*n := by
    exact_mod_cast (show 3 * q ≤ 2*n by unfold q;omega)
  have four : (1.38 : ℝ) < Real.log 4 := by
    rw [show (4:ℝ) = 2^2 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  have ls := Real.log_le_log np (show (n:ℝ) ≤ 2*n by linarith)
  have cost : ((t:ℝ)+1) * Real.log (2*n) ≤ 0.058*n := (small_cost hn).2.2
  change _ < (d:ℝ) * _
  linarith only [lh,ls,cost,np,mul_le_mul_of_nonneg_right le
    (show 0 ≤ Real.log 4 by linarith),mul_lt_mul_of_pos_right four np]

theorem tail {n : ℕ} (hn : 8192 ≤ n) :
    6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  have pos := (small_cost hn).1
  have h : (n.primeCounting:ℝ) <
      5 * ((Nat.primeCounting (2*n) - Nat.primeCounting n : ℕ) : ℝ) := by
    apply lt_of_mul_lt_mul_right _ pos.le
    linarith only [upper hn,mass hn]
  have h' : n.primeCounting < 5 * (Nat.primeCounting (2*n) - Nat.primeCounting n) := by
    exact_mod_cast h
  omega
end Doubled
namespace Doubled

def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | k+1, d => decide (n < d*d) || (!(n % d == 0) && trial n k (d+1))

lemma trial_spec (n k d : ℕ) : trial n k d = true ↔
    ∀ q, d ≤ q → q < d+k → q*q ≤ n → ¬ q ∣ n := by
  induction k generalizing d with
  | zero =>
    rw [trial,eq_self_iff_true,true_iff]
    intro q hq hq'
    omega
  | succ k ih =>
    rw [trial,Bool.or_eq_true,decide_eq_true_eq,Bool.and_eq_true,Bool.not_eq_true',ih]
    simp only [beq_eq_false_iff_ne,← Nat.dvd_iff_mod_eq_zero,ne_eq]
    constructor
    · rintro (lt|⟨h,hs⟩) q hq hu b
      · exact (lt.not_ge ((Nat.mul_le_mul hq hq).trans b)).elim
      rcases eq_or_lt_of_le hq with rfl|e
      · exact h
      · exact hs q e (by omega) b
    · intro h
      rcases lt_or_ge n (d*d) with lt|le
      · exact Or.inl lt
      exact Or.inr ⟨h d le_rfl (by omega) le,fun q hq hu => h q (by omega) (by omega)⟩

lemma prime_test {n : ℕ} (h : 2 ≤ n) (u : n ≤ 16384) :
    trial n 128 2 = true ↔ n.Prime := by
  rw [trial_spec]
  constructor
  · intro test
    by_contra hn
    have le := Nat.minFac_sq_le_self (by omega : 0 < n) hn
    have b : n.minFac < 2+128 := by nlinarith
    exact test _ (Nat.minFac_prime (by omega : n ≠ 1)).two_le b (by simpa only [sq] using le) (Nat.minFac_dvd n)
  · intro hp q hq _ hsq dvd
    rcases (Nat.dvd_prime hp).mp dvd with rfl|rfl <;> nlinarith

/-- Count primes in (a, min b (a+2^d)] by a balanced recursion. -/
def scan (b : ℕ) : ℕ → ℕ → ℕ
  | 0, a => if a < b && 1 ≤ a && trial (a+1) 128 2 then 1 else 0
  | d+1, a => if b ≤ a then 0 else scan b d a + scan b d (a+2^d)

lemma scan_spec (b : ℕ) (hb : b ≤ 16384) (d a : ℕ) :
    Nat.primeCounting (min b (a+2^d)) = Nat.primeCounting (min b a) + scan b d a := by
  induction d generalizing a with
  | zero =>
    rw [pow_zero,scan]
    by_cases h : a < b
    · rw [min_eq_right h,min_eq_right h.le]
      by_cases ha : 1 ≤ a
      · have ht := prime_test (n := a+1) (by omega) (by omega)
        rw [Nat.primeCounting_eq_primeCounting'_succ,Nat.primeCounting_eq_primeCounting'_succ]
        change Nat.count Nat.Prime (a+1+1) = Nat.count Nat.Prime (a+1) + _
        rw [Nat.count_succ]
        simp [h,ha,ht]
      · have := show a = 0 by omega
        subst a
        simp
    · rw [min_eq_left (by omega),min_eq_left (by omega)]
      simp [h]
  | succ d ih =>
    rw [scan]
    split_ifs with h
    · rw [min_eq_left (h.trans (Nat.le_add_right _ _)),min_eq_left h,Nat.add_zero]
    · rw [← Nat.add_assoc,← ih,← ih, pow_succ]
      congr 2
      omega


lemma block {a b prev val : ℕ} (p : a.primeCounting = prev)
    (bounds : a ≤ b ∧ b ≤ a + 2^10 ∧ b ≤ 16384)
    (test : prev + scan b 10 a = val) : b.primeCounting = val := by
  obtain ⟨le,upper,hb⟩ := bounds
  have t := scan_spec b hb 10 a
  rw [min_eq_left upper,min_eq_right le,p,test] at t
  exact t

lemma cover (n a b : ℕ) {u v : ℕ} (lo : a ≤ n) (hi : n ≤ b)
    (low : Nat.primeCounting (2*a) = u) (high : Nat.primeCounting b = v)
    (test : 6 * v ≤ 5 * u) : 6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  have := Nat.monotone_primeCounting hi
  have := Nat.monotone_primeCounting (Nat.mul_le_mul_left 2 lo)
  omega


lemma c0 : Nat.primeCounting 0 = 0 := Nat.primeCounting_zero
lemma c2 : Nat.primeCounting 2 = 1 :=
  block c0 (by decide) (by decide +kernel)
lemma c4 : Nat.primeCounting 4 = 2 :=
  block c2 (by decide) (by decide +kernel)
lemma c6 : Nat.primeCounting 6 = 3 :=
  block c4 (by decide) (by decide +kernel)
lemma c10 : Nat.primeCounting 10 = 4 :=
  block c6 (by decide) (by decide +kernel)
lemma c12 : Nat.primeCounting 12 = 5 :=
  block c10 (by decide) (by decide +kernel)
lemma c14 : Nat.primeCounting 14 = 6 :=
  block c12 (by decide) (by decide +kernel)
lemma c18 : Nat.primeCounting 18 = 7 :=
  block c14 (by decide) (by decide +kernel)
lemma c26 : Nat.primeCounting 26 = 9 :=
  block c18 (by decide) (by decide +kernel)
lemma c30 : Nat.primeCounting 30 = 10 :=
  block c26 (by decide) (by decide +kernel)
lemma c38 : Nat.primeCounting 38 = 12 :=
  block c30 (by decide) (by decide +kernel)
lemma c52 : Nat.primeCounting 52 = 15 :=
  block c38 (by decide) (by decide +kernel)
lemma c62 : Nat.primeCounting 62 = 18 :=
  block c52 (by decide) (by decide +kernel)
lemma c82 : Nat.primeCounting 82 = 22 :=
  block c62 (by decide) (by decide +kernel)
lemma c106 : Nat.primeCounting 106 = 27 :=
  block c82 (by decide) (by decide +kernel)
lemma c130 : Nat.primeCounting 130 = 31 :=
  block c106 (by decide) (by decide +kernel)
lemma c166 : Nat.primeCounting 166 = 38 :=
  block c130 (by decide) (by decide +kernel)
lemma c198 : Nat.primeCounting 198 = 45 :=
  block c166 (by decide) (by decide +kernel)
lemma c262 : Nat.primeCounting 262 = 55 :=
  block c198 (by decide) (by decide +kernel)
lemma c316 : Nat.primeCounting 316 = 65 :=
  block c262 (by decide) (by decide +kernel)
lemma c398 : Nat.primeCounting 398 = 78 :=
  block c316 (by decide) (by decide +kernel)
lemma c502 : Nat.primeCounting 502 = 95 :=
  block c398 (by decide) (by decide +kernel)
lemma c634 : Nat.primeCounting 634 = 115 :=
  block c502 (by decide) (by decide +kernel)
lemma c810 : Nat.primeCounting 810 = 140 :=
  block c634 (by decide) (by decide +kernel)
lemma c1006 : Nat.primeCounting 1006 = 168 :=
  block c810 (by decide) (by decide +kernel)
lemma c1318 : Nat.primeCounting 1318 = 214 :=
  block c1006 (by decide) (by decide +kernel)
lemma c1622 : Nat.primeCounting 1622 = 257 :=
  block c1318 (by decide) (by decide +kernel)
lemma c2112 : Nat.primeCounting 2112 = 318 :=
  block c1622 (by decide) (by decide +kernel)
lemma c2638 : Nat.primeCounting 2638 = 382 :=
  block c2112 (by decide) (by decide +kernel)
lemma c3406 : Nat.primeCounting 3406 = 478 :=
  block c2638 (by decide) (by decide +kernel)
lemma c3448 : Nat.primeCounting 3448 = 481 :=
  block c3406 (by decide) (by decide +kernel)
lemma c4216 : Nat.primeCounting 4216 = 576 :=
  block c3448 (by decide) (by decide +kernel)
lemma c4226 : Nat.primeCounting 4226 = 578 :=
  block c4216 (by decide) (by decide +kernel)
lemma c4994 : Nat.primeCounting 4994 = 668 :=
  block c4226 (by decide) (by decide +kernel)
lemma c5622 : Nat.primeCounting 5622 = 738 :=
  block c4994 (by decide) (by decide +kernel)
lemma c6390 : Nat.primeCounting 6390 = 833 :=
  block c5622 (by decide) (by decide +kernel)
lemma c6898 : Nat.primeCounting 6898 = 886 :=
  block c6390 (by decide) (by decide +kernel)
lemma c7666 : Nat.primeCounting 7666 = 971 :=
  block c6898 (by decide) (by decide +kernel)
lemma c8192 : Nat.primeCounting 8192 = 1028 :=
  block c7666 (by decide) (by decide +kernel)
lemma c8960 : Nat.primeCounting 8960 = 1113 :=
  block c8192 (by decide) (by decide +kernel)
lemma c9728 : Nat.primeCounting 9728 = 1199 :=
  block c8960 (by decide) (by decide +kernel)
lemma c10496 : Nat.primeCounting 10496 = 1283 :=
  block c9728 (by decide) (by decide +kernel)
lemma c11246 : Nat.primeCounting 11246 = 1359 :=
  block c10496 (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
lemma initial (n : ℕ) (h : 2 ≤ n) (u : n < 8192) :
    6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  by_cases h2 : n ≤ 2
  · exact cover n 2 2 (by omega) (by omega) c4 c2 (by decide)
  by_cases h4 : n ≤ 4
  · exact cover n 3 4 (by omega) (by omega) c6 c4 (by decide)
  by_cases h6 : n ≤ 6
  · exact cover n 5 6 (by omega) (by omega) c10 c6 (by decide)
  by_cases h12 : n ≤ 12
  · exact cover n 7 12 (by omega) (by omega) c14 c12 (by decide)
  by_cases h18 : n ≤ 18
  · exact cover n 13 18 (by omega) (by omega) c26 c18 (by decide)
  by_cases h30 : n ≤ 30
  · exact cover n 19 30 (by omega) (by omega) c38 c30 (by decide)
  by_cases h52 : n ≤ 52
  · exact cover n 31 52 (by omega) (by omega) c62 c52 (by decide)
  by_cases h82 : n ≤ 82
  · exact cover n 53 82 (by omega) (by omega) c106 c82 (by decide)
  by_cases h130 : n ≤ 130
  · exact cover n 83 130 (by omega) (by omega) c166 c130 (by decide)
  by_cases h198 : n ≤ 198
  · exact cover n 131 198 (by omega) (by omega) c262 c198 (by decide)
  by_cases h316 : n ≤ 316
  · exact cover n 199 316 (by omega) (by omega) c398 c316 (by decide)
  by_cases h502 : n ≤ 502
  · exact cover n 317 502 (by omega) (by omega) c634 c502 (by decide)
  by_cases h810 : n ≤ 810
  · exact cover n 503 810 (by omega) (by omega) c1006 c810 (by decide)
  by_cases h1318 : n ≤ 1318
  · exact cover n 811 1318 (by omega) (by omega) c1622 c1318 (by decide)
  by_cases h2112 : n ≤ 2112
  · exact cover n 1319 2112 (by omega) (by omega) c2638 c2112 (by decide)
  by_cases h3448 : n ≤ 3448
  · exact cover n 2113 3448 (by omega) (by omega) c4226 c3448 (by decide)
  by_cases h5622 : n ≤ 5622
  · exact cover n 3449 5622 (by omega) (by omega) c6898 c5622 (by decide)
  exact cover n 5623 8192 (by omega) (by omega) c11246 c8192 (by decide)

end Doubled

theorem Doubled.all (n : ℕ) : 6 * n.primeCounting ≤ 5 * (2*n).primeCounting := by
  by_cases hn : 8192 ≤ n
  · exact Doubled.tail hn
  by_cases lo : 2 ≤ n
  · exact Doubled.initial n lo (by omega)
  rw [Nat.primeCounting_eq_zero_iff.mpr (by omega : n ≤ 1)]
  omega

theorem OMA.solution : OMA.R_oeis_a237657_R1_H3_R1.H2 := by
  intro n _
  exact Doubled.all n
