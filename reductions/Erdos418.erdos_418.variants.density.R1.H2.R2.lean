import OMAReductions.R_Erdos418_erdos_418_variants_density_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP

-- Reduction Erdos418.erdos_418.variants.density.R1.H2.R2 of step Erdos418.erdos_418.variants.density.R1.H2
-- Credit: @Falcury

namespace OMA.R_Erdos418_erdos_418_variants_density_R1_H2_R2

/-!
# A cubic sieve for the density of non-cototients

Test targets 6, 12, …, 12X against inputs 6, 12, …, 18X. If ordered
pair and triple counts satisfy the two eventual estimates below, at least
2X/25 targets have no match. The prime progression sieve loses at most
X/25 targets to other inputs. This gives a reciprocal density bound of
1/600 after rounding, without assuming independence or a limiting law.
-/

open Finset Filter

/-- Ordered collision pairs of distinct inputs among the multiples of six.
We ask for 96% of the square of the mean, on average. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let r := fun i : ℕ => ((Icc 1 (3 * X)).filter fun j =>
      6 * j - (6 * j).totient = 6 * (i+1)).card
    24 * (∑ i ∈ range (2 * X), r i) ^ 2 ≤
      25 * (2 * X) * ∑ i ∈ range (2 * X), r i * (r i - 1)

/-- Ordered triples of distinct inputs are at most twice as numerous as pairs. -/
def H2 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let r := fun i : ℕ => ((Icc 1 (3 * X)).filter fun j =>
      6 * j - (6 * j).totient = 6 * (i+1)).card
    (∑ i ∈ range (2 * X), r i * (r i - 1) * (r i - 2)) ≤
      2 * ∑ i ∈ range (2 * X), r i * (r i - 1)

/-- A cubic lower bound on the indicator of an empty fiber.
After clearing denominators the polynomial is (1-r)(3-r)(4-r). -/
lemma cubic (r : ℕ) :
    12 + 5 * (r * (r - 1)) ≤ 12 * (if r = 0 then 1 else 0) +
      12 * r + r * (r - 1) * (r - 2) := by
  by_cases h : r ≤ 4
  · interval_cases r <;> decide
  · obtain ⟨k, rfl⟩ : ∃ k, r = k + 5 := ⟨r - 5, by omega⟩
    simp only [show k + 5 ≠ 0 by omega, if_false, show k + 5 - 1 = k + 4 by omega,
      show k + 5 - 2 = k + 3 by omega]
    nlinarith [Nat.zero_le (k^3)]

lemma emptyFibers {X : ℕ} (hX : 0 < X) (r : ℕ → ℕ)
    (ht : (∑ i ∈ range (2 * X), r i) ≤ 3 * X)
    (hp : 24 * (∑ i ∈ range (2 * X), r i) ^ 2 ≤
      25 * (2 * X) * ∑ i ∈ range (2 * X), r i * (r i - 1))
    (hq : (∑ i ∈ range (2 * X), r i * (r i - 1) * (r i - 2)) ≤
      2 * ∑ i ∈ range (2 * X), r i * (r i - 1)) :
    2 * X ≤ 25 * ((range (2 * X)).filter fun i => r i = 0).card := by
  have hc := sum_le_sum (s := range (2 * X)) (fun i _ => cubic (r i))
  simp only [sum_add_distrib, ← mul_sum, sum_const, card_range, smul_eq_mul,
    ← sum_filter] at hc
  let T := ∑ i ∈ range (2 * X), r i
  let B := ∑ i ∈ range (2 * X), r i * (r i - 1)
  let Z := ((range (2 * X)).filter fun i => r i = 0).card
  have h : 8 * X + B ≤ 4 * Z + 4 * T := by unfold B Z T; omega
  have hmul := Nat.mul_le_mul_left (50 * X) h
  have hpos : 24 * T ^ 2 + 384 * X ^ 2 ≥ 200 * X * T := by
    change T ≤ 3 * X at ht
    have h₁ := Nat.mul_le_mul_right (128 * X - 24 * T) ht
    have h₂ : 128 * X - 24 * T + 24 * T = 128 * X := by omega
    nlinarith [congrArg (T * ·) h₂, congrArg (3 * X * ·) h₂]
  change 24 * T ^ 2 ≤ 25 * (2 * X) * B at hp
  change 2 * X ≤ 25 * Z
  apply Nat.le_of_mul_le_mul_left _ hX
  nlinarith

open Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/483b0db70365d2834ac2bb0ab6309a02da24be73/proofs/oeis-a346509.lean#L9-L101 (via LTS Wiki)
private lemma not_summable_prime_recip_mod {q : ℕ} [NeZero q] {a : ZMod q} (ha : IsUnit a) :
    ¬ Summable (fun n : ℕ => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0) := by
  intro hs
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod q) = a then (1 : ℝ) / (n : ℝ) else 0
  have hq_pos : (0 : ℝ) < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (NeZero.pos q)
  let ε : ℝ := (2 * (q.totient : ℝ))⁻¹
  have hε : 0 < ε := by positivity
  obtain ⟨N, hN⟩ := (hs.hasSum.tendsto_sum_nat.eventually (Ioi_mem_nhds (by linarith : ∑' n, f n - ε < ∑' n, f n))).exists
  have htail : ∑' n, f (n + N) < ε := by have := hs.sum_add_tsum_nat_add N; linarith
  have hnp_sum := ArithmeticFunction.vonMangoldt.summable_residueClass_non_primes_div a
  let C_np : ℝ := ∑' n : ℕ, (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ)
  let B_N : ℝ := ∑ n ∈ Finset.range N, ArithmeticFunction.vonMangoldt.residueClass a n
  obtain ⟨C, hC⟩ := ArithmeticFunction.vonMangoldt.LSeries_residueClass_lower_bound ha
  have hbound : ∀ x ∈ Set.Ioc (1 : ℝ) 2, (q.totient : ℝ)⁻¹ / (x - 1) - C ≤ C_np + B_N + ε / (x - 1) := by
    intro x hx
    have hx1 : 1 < x := hx.1
    have hsum_all : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x) :=
      LSeries.summable_real_of_abscissaOfAbsConv_lt <|
        (ArithmeticFunction.vonMangoldt.abscissaOfAbsConv_residueClass_le_one a).trans_lt (by exact_mod_cast hx1)
    let g_np : ℕ → ℝ := fun n => (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) ^ x
    let g_p : ℕ → ℝ := fun n => (if n.Prime then ArithmeticFunction.vonMangoldt.residueClass a n else 0) / (n : ℝ) ^ x
    have hgnp_le : ∀ n, g_np n ≤ (if n.Prime then 0 else ArithmeticFunction.vonMangoldt.residueClass a n) / (n : ℝ) := by
      intro n; dsimp only [g_np]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp
      · refine div_le_div_of_nonneg_left (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity) ?_
        simpa using Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n) hx1.le
    have hgnp_sum : Summable g_np := hnp_sum.of_nonneg_of_le (fun n => by
      dsimp only [g_np]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity) hgnp_le
    have hgp_sum : Summable g_p := hsum_all.of_nonneg_of_le
      (fun n => by dsimp only [g_p]; have := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n; split_ifs <;> positivity)
      (fun n => div_le_div_of_nonneg_right (by split_ifs; exact le_rfl; exact ArithmeticFunction.vonMangoldt.residueClass_nonneg a n) (by positivity))
    have hsplit : ∑' n, ArithmeticFunction.vonMangoldt.residueClass a n / (n : ℝ) ^ x = (∑' n, g_np n) + (∑' n, g_p n) := by
      rw [← hgnp_sum.tsum_add hgp_sum]
      refine tsum_congr fun n => ?_
      dsimp only [g_np, g_p]; rw [← add_div]; split_ifs <;> simp
    have h1 : ∑' n, g_np n ≤ C_np := hgnp_sum.tsum_le_tsum hgnp_le hnp_sum
    have h2 : ∑' n, g_p n = (∑ n ∈ Finset.range N, g_p n) + ∑' n, g_p (n + N) := (hgp_sum.sum_add_tsum_nat_add N).symm
    have h2a : ∑ n ∈ Finset.range N, g_p n ≤ B_N := Finset.sum_le_sum fun n _ => by
      dsimp only [g_p]
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ArithmeticFunction.vonMangoldt.residueClass_apply_zero]
      · have hnn := ArithmeticFunction.vonMangoldt.residueClass_nonneg a n
        split_ifs
        · exact div_le_self hnn (Real.one_le_rpow (by exact_mod_cast hn) (by linarith))
        · rw [zero_div]; exact hnn
    have h2b_le : ∀ n, g_p (n + N) ≤ (x - 1)⁻¹ * f (n + N) := fun n => by
      dsimp only [g_p, f]
      by_cases hpr : (n + N).Prime
      · by_cases hmod : ((n + N : ℕ) : ZMod q) = a
        · rw [if_pos hpr, if_pos ⟨hpr, hmod⟩]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = Real.log (n + N : ℕ) := by
            simp [ArithmeticFunction.vonMangoldt.residueClass, hmod, ArithmeticFunction.vonMangoldt_apply_prime hpr]
          rw [hrc]
          have hm : (0 : ℝ) < (n + N : ℕ) := by exact_mod_cast hpr.pos
          have hlog : (x - 1) * Real.log (n + N : ℕ) ≤ ((n + N : ℕ) : ℝ) ^ (x - 1) := by
            rw [← Real.log_rpow hm]; linarith [Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hm (x - 1))]
          have hrpow : ((n + N : ℕ) : ℝ) ^ x = ((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ) := by
            conv_lhs => rw [show x = (x - 1) + 1 by ring]
            rw [Real.rpow_add hm, Real.rpow_one]
          rw [hrpow, one_div, inv_mul_eq_div, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (((n + N : ℕ) : ℝ)⁻¹ * (((n + N : ℕ) : ℝ) ^ (x - 1) * ((n + N : ℕ) : ℝ))) = ((n + N : ℕ) : ℝ) ^ (x - 1) := by field_simp
          linarith
        · rw [if_pos hpr, if_neg (fun h => hmod h.2), mul_zero]
          have hrc : ArithmeticFunction.vonMangoldt.residueClass a (n + N) = 0 := by
            rw [ArithmeticFunction.vonMangoldt.residueClass, Set.indicator_of_notMem]; simpa using hmod
          rw [hrc, zero_div]
      · rw [if_neg hpr, if_neg (fun h => hpr h.1), zero_div, mul_zero]
    have h2b : ∑' n, g_p (n + N) ≤ ε / (x - 1) := by
      have hs_tail : Summable (fun n => f (n + N)) := (summable_nat_add_iff N).mpr hs
      have hgp_tail : Summable (fun n => g_p (n + N)) := (summable_nat_add_iff N).mpr hgp_sum
      calc ∑' n, g_p (n + N) ≤ ∑' n, (x - 1)⁻¹ * f (n + N) := hgp_tail.tsum_le_tsum h2b_le (hs_tail.mul_left _)
        _ = (x - 1)⁻¹ * ∑' n, f (n + N) := tsum_mul_left
        _ ≤ (x - 1)⁻¹ * ε := mul_le_mul_of_nonneg_left htail.le (by positivity)
        _ = ε / (x - 1) := by rw [div_eq_inv_mul]
    have hlow := hC hx
    linarith
  let K : ℝ := max 1 (C + C_np + B_N)
  have hK : 1 ≤ K := le_max_left _ _
  let x0 : ℝ := 1 + min 1 (ε / (2 * K))
  have hx0 : x0 ∈ Set.Ioc (1 : ℝ) 2 := ⟨by dsimp only [x0]; linarith [lt_min one_pos (show 0 < ε / (2 * K) by positivity)],
    by dsimp only [x0]; linarith [min_le_left (1 : ℝ) (ε / (2 * K))]⟩
  have hb := hbound x0 hx0
  have hsub : (q.totient : ℝ)⁻¹ - ε = ε := by dsimp only [ε]; field_simp; ring
  have hpos : 0 < x0 - 1 := sub_pos.mpr hx0.1
  have hle : x0 - 1 ≤ ε / (2 * K) := by rw [show x0 - 1 = min 1 (ε / (2 * K)) by dsimp only [x0]; ring]; exact min_le_right _ _
  have h1 : ε / (x0 - 1) ≤ K := by
    have : (q.totient : ℝ)⁻¹ / (x0 - 1) - ε / (x0 - 1) ≤ C + C_np + B_N := by linarith
    rw [← sub_div, hsub] at this
    exact this.trans (le_max_right _ _)
  have h2 : 2 * K ≤ ε / (x0 - 1) := (le_div_iff₀ hpos).mpr (by
    have := (le_div_iff₀ (show (0 : ℝ) < 2 * K by positivity)).mp hle; linarith)
  linarith

-- Adapted to modulus three.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/483b0db70365d2834ac2bb0ab6309a02da24be73/proofs/oeis-a346509.lean#L103-L134 (via LTS Wiki)
private lemma exists_finset_prod_lt (d : ℕ) (hd : d.Coprime 3) (hdlt : d < 3) (δ : ℝ) (hδ : 0 < δ) :
    ∃ P : Finset ℕ, (∀ p ∈ P, p.Prime ∧ p % 3 = d) ∧
      ∏ p ∈ P, (1 - (1 : ℝ) / p) < δ := by
  let f : ℕ → ℝ := fun n => if n.Prime ∧ (n : ZMod 3) = (d : ZMod 3) then (1 : ℝ) / (n : ℝ) else 0
  have hunit : IsUnit (d : ZMod 3) := (ZMod.isUnit_iff_coprime d 3).mpr hd
  have hns : ¬ Summable f := not_summable_prime_recip_mod hunit
  have htend : Tendsto (fun N => ∑ n ∈ Finset.range N, f n) atTop atTop :=
    (not_summable_iff_tendsto_nat_atTop_of_nonneg (fun n => by dsimp only [f]; split_ifs <;> positivity)).mp hns
  obtain ⟨N, hN⟩ := (htend.eventually_gt_atTop (Real.log (1 / δ))).exists
  let P := (Finset.range N).filter (fun n => n.Prime ∧ n % 3 = d)
  refine ⟨P, fun p hp => (Finset.mem_filter.mp hp).2, ?_⟩
  have hsum_eq : ∑ p ∈ P, (1 : ℝ) / p = ∑ n ∈ Finset.range N, f n := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun n _ => ?_
    dsimp only [f]
    have hiff : (n : ZMod 3) = (d : ZMod 3) ↔ n % 3 = d := by
      rw [ZMod.natCast_eq_natCast_iff, Nat.ModEq, Nat.mod_eq_of_lt hdlt]
    simp [hiff]
  have hprod_le : ∏ p ∈ P, (1 - (1 : ℝ) / p) ≤ Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) := by
    rw [← Finset.sum_neg_distrib, Real.exp_sum]
    refine Finset.prod_le_prod (fun p hp => ?_) (fun p _ => ?_)
    · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (Finset.mem_filter.mp hp).2.1.one_le
      have : (1 : ℝ) / p ≤ 1 := div_le_one_of_le₀ hp1 (by positivity)
      linarith
    · linarith [Real.add_one_le_exp (-(1 / (p : ℝ)))]
  have hexp_lt : Real.exp (-(∑ p ∈ P, (1 : ℝ) / p)) < δ := by
    rw [← Real.exp_log hδ]
    apply Real.exp_lt_exp.mpr
    rw [hsum_eq]
    have hlog : Real.log (1 / δ) = -Real.log δ := by rw [one_div, Real.log_inv]
    linarith
  exact hprod_le.trans_lt hexp_lt

lemma sieveModulus :
    ∃ M : ℕ, 0 < M ∧ 625 * M.totient ≤ M ∧
      ∀ p : ℕ, p.Prime → p ∣ M → 3 ∣ p - 1 := by
  obtain ⟨P, hp, hs⟩ := exists_finset_prod_lt 1 (by decide) (by decide) (1/625) (by norm_num)
  let M := ∏ p ∈ P, p
  have hm : 0 < M := prod_pos fun p h => (hp p h).1.pos
  have hfac : M.primeFactors = P := Nat.primeFactors_prod fun p h => (hp p h).1
  refine ⟨M, hm, ?_, ?_⟩
  · have hf : (M.totient : ℝ) = (M : ℝ) * ∏ p ∈ P, (1 - (1 : ℝ) / p) := by
      have h := congrArg (fun q : ℚ => (q : ℝ)) (Nat.totient_eq_mul_prod_factors M)
      rw [hfac] at h
      push_cast at h
      simpa only [one_div] using h
    have hu := mul_lt_mul_of_pos_left hs (show (0 : ℝ) < M by positivity)
    rw [← hf] at hu
    exact_mod_cast (show (625 : ℝ) * M.totient ≤ M by linarith)
  · intro p hprime hdiv
    have hmem : p ∈ M.primeFactors := Nat.mem_primeFactors.mpr ⟨hprime, hdiv, hm.ne'⟩
    rw [hfac] at hmem
    have := (hp p hmem).2
    omega

/-- Quotient and residue modulo M count the exceptional inputs.
A common prime factor of M and n would force three to divide φ(n). -/
lemma exceptional {X M : ℕ} (hm : 0 < M) (hX : M ≤ X) (hsmall : 625 * M.totient ≤ M)
    (hpr : ∀ p : ℕ, p.Prime → p ∣ M → 3 ∣ p - 1) :
    25 * ((range (24 * X + 1)).filter fun n => ¬ 3 ∣ n.totient).card ≤ X := by
  let E := (range (24 * X + 1)).filter fun n => ¬ 3 ∣ n.totient
  let T := (range (24 * X / M + 1)) ×ˢ ((range M).filter fun r => M.Coprime r)
  have hc : E.card ≤ T.card := by
    refine card_le_card_of_injOn (fun n => (n / M, n % M)) ?_ ?_
    · intro n hn
      obtain ⟨hl, he⟩ := mem_filter.mp hn
      have hmn : M.Coprime n := by
        by_contra h
        obtain ⟨p, hp, hd, hn'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
        have hpp := Nat.totient_dvd_of_dvd hn'
        rw [Nat.totient_prime hp] at hpp
        exact he ((hpr p hp hd).trans hpp)
      refine mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (Nat.le_of_lt_succ (mem_range.mp hl)))),
        mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n hm), ?_⟩⟩
      change M.Coprime (n % M)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hmn
    · intro u _ v _ h
      obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
      calc
        u = u % M + M * (u / M) := (Nat.mod_add_div u M).symm
        _ = v % M + M * (v / M) := by rw [h₁, h₂]
        _ = v := Nat.mod_add_div v M
  unfold T at hc
  rw [card_product, card_range, ← Nat.totient_eq_card_coprime] at hc
  have ha := Nat.mul_le_mul_left (24 * X / M + 1) hsmall
  have hb := Nat.div_mul_le_self (24 * X) M
  change 25 * E.card ≤ X
  nlinarith

/-- Projection modulo a gives at most b lifts of each unit. -/
lemma phiBound (a b : ℕ) (ha : 0 < a) : (a * b).totient ≤ a.totient * b := by
  let B := ((range a).filter fun r => a.Coprime r) ×ˢ range b
  have hb : B.card = a.totient * b := by unfold B; rw [card_product, card_range, Nat.totient_eq_card_coprime]
  rw [Nat.totient_eq_card_coprime, ← hb]
  refine card_le_card_of_injOn (fun n => (n % a, n / a)) ?_ ?_
  · intro n hn
    obtain ⟨hl, hc⟩ := mem_filter.mp hn
    refine mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt n ha), ?_⟩,
      mem_range.mpr ((Nat.div_lt_iff_lt_mul ha).2 ?_)⟩
    · change a.Coprime (n % a)
      rw [Nat.coprime_iff_gcd_eq_one, Nat.gcd_comm, ← Nat.gcd_rec]
      exact hc.of_dvd_left (dvd_mul_right a b)
    · rw [mul_comm b]
      exact mem_range.mp hl
  · intro u _ v _ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    calc
      u = u % a + a * (u / a) := (Nat.mod_add_div u a).symm
      _ = v % a + a * (v / a) := by rw [h₁, h₂]
      _ = v := Nat.mod_add_div v a

/-- All preimages of 6(i+1) are even, hence at most twice their target.
Those with totient divisible by three are multiples of six and need
only one and a half times the target. -/
lemma boundPreimage {X i n : ℕ} (hi : i < 2 * X)
    (h : n - n.totient = 6 * (i+1)) :
    n ≤ 24 * X ∧ (3 ∣ n.totient →
      ∃ j ∈ Icc 1 (3 * X), 6 * j - (6 * j).totient = 6 * (i+1)) := by
  have ht := Nat.totient_le n
  have hn : 2 < n := by omega
  have he := (Nat.totient_even hn).two_dvd
  constructor
  · obtain ⟨u, hu⟩ : 2 ∣ n := by omega
    have hu' := phiBound 2 u (by decide)
    rw [Nat.totient_two, one_mul, ← hu] at hu'
    omega
  · intro hd
    obtain ⟨j, hj⟩ : 6 ∣ n := by omega
    have hj' := phiBound 6 j (by decide)
    rw [show Nat.totient 6 = 2 by decide, ← hj] at hj'
    refine ⟨j, mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    rwa [← hj]

lemma totalMass (X : ℕ) :
    (∑ i ∈ range (2 * X), ((Icc 1 (3 * X)).filter fun j =>
      6 * j - (6 * j).totient = 6 * (i+1)).card) ≤ 3 * X := by
  let F := fun i : ℕ => (Icc 1 (3 * X)).filter fun j =>
    6 * j - (6 * j).totient = 6 * (i+1)
  have hd : (↑(range (2 * X)) : Set ℕ).PairwiseDisjoint F := by
    intro i _ j _ hij
    rw [Function.onFun, Finset.disjoint_left]
    intro k hi hj
    have h₁ := (mem_filter.mp hi).2
    have h₂ := (mem_filter.mp hj).2
    omega
  change (∑ i ∈ range (2 * X), (F i).card) ≤ 3 * X
  rw [← card_biUnion hd]
  have hsub : (range (2 * X)).biUnion F ⊆ Icc 1 (3 * X) := by
    intro j hj
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp hj
    exact (mem_filter.mp hi).1
  have h := card_le_card hsub
  rw [Nat.card_Icc] at h
  omega

/-- Charge every empty fiber either to an actual missing target or to an
exceptional input. The image of the exceptions is counted only once. -/
lemma transfer {N X : ℕ} (hN : 12 * X < N) :
    let r := fun i : ℕ => ((Icc 1 (3 * X)).filter fun j =>
      6 * j - (6 * j).totient = 6 * (i+1)).card
    ((range (2 * X)).filter fun i => r i = 0).card ≤
      ((Ico 2 N).filter (fun k => ∀ n ≤ k * k, n - n.totient ≠ k)).card +
      ((range (24 * X + 1)).filter fun n => ¬ 3 ∣ n.totient).card := by
  intro r
  let Z := (range (2 * X)).filter fun i => r i = 0
  let U := (Ico 2 N).filter (fun k => ∀ n ≤ k * k, n - n.totient ≠ k)
  let E := (range (24 * X + 1)).filter fun n => ¬ 3 ∣ n.totient
  let f := fun i : ℕ => 6 * (i+1)
  let g := fun n : ℕ => n - n.totient
  have hf : Function.Injective f := by intro i j h; unfold f at h; omega
  have hs : Z.image f ⊆ U ∪ E.image g := by
    intro k hk
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hk
    obtain ⟨hir, hz⟩ := mem_filter.mp hi
    have hi' := mem_range.mp hir
    rw [mem_union]
    by_cases h : ∀ n ≤ f i * f i, n - n.totient ≠ f i
    · exact Or.inl (mem_filter.mpr ⟨mem_Ico.mpr (by unfold f; omega), h⟩)
    push Not at h
    obtain ⟨n, _, he⟩ := h
    obtain ⟨hb, h₁⟩ := boundPreimage hi' he
    refine Or.inr (mem_image.mpr ⟨n, mem_filter.mpr ⟨mem_range.mpr (by omega), ?_⟩, he⟩)
    intro hd
    obtain ⟨j, hj, hj'⟩ := h₁ hd
    have hpos : 0 < r i := card_pos.mpr ⟨j, mem_filter.mpr ⟨hj, hj'⟩⟩
    exact hpos.ne' hz
  have hc := (card_le_card hs).trans (card_union_le U (E.image g))
  rw [card_image_of_injective _ hf] at hc
  exact hc.trans (Nat.add_le_add le_rfl card_image_le)

theorem main : H1 → H2 → OMA.R_Erdos418_erdos_418_variants_density_R1.H2 := by
  intro h₂ h₃
  obtain ⟨M, hm, hsmall, hpr⟩ := sieveModulus
  obtain ⟨L, hL⟩ := eventually_atTop.1 (Filter.Eventually.and h₂ h₃)
  refine ⟨600, 12 * (L + M) + 1, by decide, ?_⟩
  intro N hN
  let X := (N - 1) / 12
  have hx : M ≤ X := by unfold X; omega
  have hxl : L ≤ X := by unfold X; omega
  have hxN : 12 * X < N := by unfold X; omega
  have hnx : N ≤ 24 * X := by unfold X; omega
  let r := fun i : ℕ => ((Icc 1 (3 * X)).filter fun j =>
      6 * j - (6 * j).totient = 6 * (i+1)).card
  have hz := emptyFibers (hm.trans_le hx) r (totalMass X) (hL X hxl).1 (hL X hxl).2
  have he := exceptional hm hx hsmall hpr
  have ht := transfer hxN
  dsimp only at ht
  unfold r at hz
  omega

end OMA.R_Erdos418_erdos_418_variants_density_R1_H2_R2
