import OMAReductions.R_oeis_a152522_R1
import Mathlib

-- Reduction oeis-a152522.R1.H2.R1 of step oeis-a152522.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a152522_R1_H2_R1

/-!
Separate a short-interval lower bound from a sampling problem. At width
128 log² n log log n, the sampled shifts have expected relative density
about 1 / (2 log log n). Only a one-sided comparison with factor 6 is used.
The square-root cap makes the prime-power error uniform at all n.

The fixed-exponent spacing and counting lemmas below are taken from the
merged Oppermann.oppermann_conjecture.ferreira_large_x.R2 reduction, which
credits @Raimo33 and @connoranderson for the Legendre ingredients.
-/

open Filter Finset ArithmeticFunction Real OMA.S_oeis_a152522
open scoped Classical

private lemma fixedExponent {a b w p q k : ℕ} (hs : (w - 1) ^ 2 ≤ a)
    (hw : b ≤ a + w) (hk : 2 ≤ k) (hpq : p < q)
    (hp : p ^ k ∈ Ioo a b) (hq : q ^ k ∈ Ioo a b) : False := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 2 := ⟨k - 2, by omega⟩
  obtain ⟨hap, _⟩ := mem_Ioo.mp hp
  obtain ⟨haq, hqb⟩ := mem_Ioo.mp hq
  have hsq : q ^ (j + 2) ≤ (q ^ (j + 1)) ^ 2 := by
    rw [← pow_mul]
    exact Nat.pow_le_pow_right (by omega) (by omega)
  have hscale : w ≤ q ^ (j + 1) := by
    by_contra! h
    have hle : q ^ (j + 1) ≤ w - 1 := by omega
    have := Nat.pow_le_pow_left hle 2
    omega
  have hsep : p ^ (j + 2) + q ^ (j + 1) ≤ q ^ (j + 2) := calc
    p ^ (j + 2) + q ^ (j + 1) = p * p ^ (j + 1) + q ^ (j + 1) := by
      rw [pow_succ' p (j + 1)]
    _ ≤ p * q ^ (j + 1) + q ^ (j + 1) := by gcongr
    _ = (p + 1) * q ^ (j + 1) := by ring
    _ ≤ q * q ^ (j + 1) := Nat.mul_le_mul_right _ hpq
    _ = q ^ (j + 2) := (pow_succ' q (j + 1)).symm
  omega

private lemma exponentOfPower {p k : ℕ} (hp : p.Prime) (hk : k ≠ 0) :
    (p ^ k).factorization (p ^ k).minFac = k := by
  rw [Nat.pow_minFac hk, hp.minFac_eq, hp.factorization_pow]
  simp

private lemma properPowerCount {a b w : ℕ} (hs : (w - 1) ^ 2 ≤ a) (hw : b ≤ a + w) :
    ((Ioo a b).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)).card ≤ Nat.log 2 b := by
  classical
  let S := (Ioo a b).filter (fun m => IsPrimePow m ∧ ¬ m.Prime)
  have repr (m : ℕ) (hm : m ∈ S) : ∃ p k, p.Prime ∧ 2 ≤ k ∧ p ^ k = m := by
    obtain ⟨_, hpow, hnp⟩ := mem_filter.mp hm
    obtain ⟨p, k, hp, hk, rfl⟩ := (isPrimePow_nat_iff m).mp hpow
    refine ⟨p, k, hp, ?_, rfl⟩
    by_contra! h
    obtain rfl : k = 1 := by omega
    exact hnp (by simpa using hp)
  calc
    S.card ≤ (Icc 1 (Nat.log 2 b)).card := by
      apply card_le_card_of_injOn (fun m : ℕ => m.factorization m.minFac)
      · intro m hm
        obtain ⟨p, k, hp, hk, rfl⟩ := repr m hm
        have hm' := (mem_Ioo.mp (mem_filter.mp hm).1).2
        change (p ^ k).factorization (p ^ k).minFac ∈ Icc 1 (Nat.log 2 b)
        rw [mem_Icc, exponentOfPower hp (by omega)]
        exact ⟨by omega, Nat.le_log_of_pow_le (by decide)
          ((Nat.pow_le_pow_left hp.two_le k).trans hm'.le)⟩
      · intro m hm n hn he
        obtain ⟨p, k, hp, hk, rfl⟩ := repr m hm
        obtain ⟨q, l, hq, hl, rfl⟩ := repr n hn
        change (p ^ k).factorization (p ^ k).minFac =
          (q ^ l).factorization (q ^ l).minFac at he
        rw [exponentOfPower hp (by omega), exponentOfPower hq (by omega)] at he
        subst l
        rcases lt_trichotomy p q with hpq | rfl | hqp
        · exact (fixedExponent hs hw hk hpq (mem_filter.mp hm).1 (mem_filter.mp hn).1).elim
        · rfl
        · exact (fixedExponent hs hw hk hqp (mem_filter.mp hn).1 (mem_filter.mp hm).1).elim
    _ = _ := by simp

/-- No assumption on how the subset of shifts is selected. -/
private lemma power_error {n w : ℕ} (hw : w ^ 2 ≤ n) (S : Finset ℕ)
    (hs : S ⊆ Ioo (n - w) n) (hnp : ∀ m ∈ S, ¬ Nat.Prime m) :
    ∑ m ∈ S, vonMangoldt m ≤ 2 * (Real.log n) ^ 2 := by
  let T := S.filter IsPrimePow
  have hc : T.card ≤ Nat.log 2 n := by
    have hg : (w - 1) ^ 2 ≤ n - w := by
      cases w with
      | zero => simp
      | succ k =>
        simp only [Nat.succ_sub_one]
        exact Nat.le_sub_of_add_le (by nlinarith)
    refine le_trans (card_le_card ?_) (properPowerCount hg (by omega : n ≤ n - w + w))
    intro m hm
    obtain ⟨hm, hp⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨hs hm, hp, hnp m hm⟩
  have hlog : (Nat.log 2 n : ℝ) ≤ 2 * Real.log n := by
    refine le_trans (Real.natLog_le_logb n 2) ?_
    rw [Real.logb, Nat.cast_ofNat, div_le_iff₀ (by linarith [Real.log_two_gt_d9] : 0 < Real.log 2)]
    nlinarith [Real.log_natCast_nonneg n, Real.log_two_gt_d9]
  calc
    (∑ m ∈ S, vonMangoldt m) = ∑ m ∈ T, vonMangoldt m := by
      symm
      apply sum_subset (filter_subset _ _)
      intro m hm ho
      exact vonMangoldt_eq_zero_iff.mpr (fun hp => ho (mem_filter.mpr ⟨hm, hp⟩))
    _ ≤ ∑ _m ∈ T, Real.log n := by
      apply sum_le_sum
      intro m hm
      obtain ⟨hlo, hhi⟩ := mem_Ioo.mp (hs (mem_filter.mp hm).1)
      exact vonMangoldt_le_log.trans (Real.log_le_log
        (by exact_mod_cast (show 0 < m by omega)) (by exact_mod_cast hhi.le))
    _ = (T.card : ℝ) * Real.log n := by simp
    _ ≤ (2 * Real.log n) * Real.log n := by
      exact mul_le_mul_of_nonneg_right ((Nat.cast_le.mpr hc).trans hlog) (log_natCast_nonneg n)
    _ = _ := by ring

/-- The window captures at least one eighth of its predicted mass. -/
def H1 : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  let w := min n.sqrt ⌊128 * (Real.log n) ^ 2 * Real.log (Real.log n)⌋₊
  16 * (Real.log n) ^ 2 * Real.log (Real.log n) < ∑ m ∈ Ioo (n - w) n, vonMangoldt m

/-- Prime shifts sample at least a 1/(6 log log n) fraction of the window's mass. -/
def H2 : Prop := ∀ᶠ n : ℕ in atTop, Even n →
  let w := min n.sqrt ⌊128 * (Real.log n) ^ 2 * Real.log (Real.log n)⌋₊
  (∑ m ∈ Ioo (n - w) n, vonMangoldt m) ≤
    6 * Real.log (Real.log n) * ∑ m ∈ (Ioo (n - w) n).filter (fun m => Nat.Prime (n - m)), vonMangoldt m

theorem main : H1 → H2 → OMA.R_oeis_a152522_R1.H2 := by
  intro h₁ h₂
  refine ⟨128, by norm_num, eventually_atTop.1 ?_⟩
  filter_upwards [h₁, h₂, eventually_ge_atTop 4] with n hl hu hn
  intro he
  let w := min n.sqrt ⌊128 * (Real.log n) ^ 2 * Real.log (Real.log n)⌋₊
  let S := (Ioo (n - w) n).filter (fun m => Nat.Prime (n - m))
  have hw : w ^ 2 ≤ n :=
    (Nat.pow_le_pow_left (min_le_left _ _) 2).trans (by simpa [sq] using Nat.sqrt_le n)
  have hl₂ : 0 ≤ Real.log (Real.log n) := by
    apply Real.log_nonneg
    apply (Real.le_log_iff_exp_le (by positivity : 0 < (n : ℝ))).mpr
    linarith [Real.exp_one_lt_d9, (show (4 : ℝ) ≤ n by exact_mod_cast hn)]
  have hex : ∃ m ∈ S, Nat.Prime m := by
    by_contra! hnone
    have hb := power_error hw S (filter_subset _ _) hnone
    have hlt : 16 * (Real.log n) ^ 2 * Real.log (Real.log n) <
        6 * Real.log (Real.log n) * (2 * (Real.log n) ^ 2) :=
      (lt_of_lt_of_le (hl he) (hu he)).trans_le
        (mul_le_mul_of_nonneg_left hb (by positivity))
    nlinarith [mul_nonneg (sq_nonneg (Real.log n)) hl₂]
  obtain ⟨m, hm, hp⟩ := hex
  obtain ⟨hm, hq⟩ := mem_filter.mp hm
  obtain ⟨ha, hb⟩ := mem_Ioo.mp hm
  refine ⟨n - m, ⟨by omega, hq, by rwa [Nat.sub_sub_self hb.le]⟩, ?_⟩
  have hmw : n - m ≤ w := by omega
  have hfl : 0 ≤ 128 * (Real.log n) ^ 2 * Real.log (Real.log n) := by positivity
  exact (Nat.cast_le.mpr (hmw.trans (min_le_right _ _))).trans (Nat.floor_le hfl)

end OMA.R_oeis_a152522_R1_H2_R1
