import OMAReductions.R_Erdos159_erdos_159_R2
import Mathlib

/-!
# An independence bound around a star, and a reduction to arrays of matchings

For a triangle-free and four-cycle-free graph with α ≤ d+k and a vertex of
degree d, let r count vertices outside its closed neighborhood. We prove

    √r (log(√r/h) − 1) ≤ k + d/h    for every positive integer h,
    √r (log(r/(d+√r)) − 2) ≤ k,
    r ≤ 16d + k² + 16k.

An outside vertex has at most one neighbor in the star's leaf set. Give a
whole branch one color, with unassigned vertices colored separately.
Some assignment keeps at most 1/h of the outside edges monochromatic.
An independent set for those edges has size at most d + hk by extending
each color class with the unused leaves. The Moore bound and Shearer's
independence estimate give the inequalities. See trade, log_bound,
quadratic_deficit, rooted and optimized in StarRamsey.

For the remaining power saving, greedy deletion would leave a core of
minimum degree at least s+1 if the order exceeded n(s+1). The second
neighborhood of any vertex in that core contains an s by s array whose
rows are independent and between any two rows the edges form a matching.
The two open cases distinguish whether there are two disjoint anticomplete
sets, each of size at least s^(3/2). No high-degree assumption is needed
for the implication from the array estimates.
-/

-- Shearer induction adapted under Apache 2.0 from @NOELOO6 and @TheWaler.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8c20811c8ce5ade0fe2ae39104b9980b3e080105/proofs/Erdos165.erdos_165.variants.conjecture.R2.H2.R1.H1.lean#L22-L546
namespace StarRamsey

open Filter MeasureTheory

open scoped Classical

private noncomputable def shearerF (d : ℝ) : ℝ :=
  if d = 0 then 1 else ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + d * t)

private noncomputable def shearerP (d : ℝ) : ℝ :=
  -∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2

lemma denom_pos {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    0 < 1 - t + d * t := by
  by_cases h1 : t = 1
  · subst h1
    linarith
  · have hlt : t < 1 := lt_of_le_of_ne ht.2 h1
    have hdt : 0 ≤ d * t := mul_nonneg hd.le ht.1
    linarith

lemma denom_ne_zero {d t : ℝ} (hd : 0 < d) (ht : t ∈ Set.uIcc (0 : ℝ) 1) :
    1 - t + d * t ≠ 0 := by
  rw [Set.uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] at ht
  exact (denom_pos hd ht).ne'

lemma shearerF_integrable {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => (1 - t) / (1 - t + d * t)) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn ?_ (fun t ht =>
    denom_ne_zero hd ht)
  exact ((continuous_const.sub continuous_id).add (continuous_const.mul continuous_id)).continuousOn

lemma shearerP_integrable {d : ℝ} (hd : 0 < d) :
    IntervalIntegrable (fun t : ℝ => t * (1 - t) / (1 - t + d * t) ^ 2) volume 0 1 := by
  refine ContinuousOn.intervalIntegrable ?_
  refine ContinuousOn.div (continuous_id.mul (continuous_const.sub continuous_id)).continuousOn ?_
    (fun t ht => pow_ne_zero 2 (denom_ne_zero hd ht))
  exact (((continuous_const.sub continuous_id).add
    (continuous_const.mul continuous_id)).pow 2).continuousOn

lemma shearerF_zero : shearerF 0 = 1 := if_pos rfl

lemma shearerF_of_pos {d : ℝ} (hd : 0 < d) :
    shearerF d = ∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + d * t) :=
  if_neg hd.ne'

lemma shearerP_nonpos (d : ℝ) : shearerP d ≤ 0 := by
  dsimp only [shearerP]
  have hnonneg : 0 ≤ ∫ t in (0 : ℝ)..1, t * (1 - t) / (1 - t + d * t) ^ 2 := by
    refine intervalIntegral.integral_nonneg (by norm_num : (0 : ℝ) ≤ 1) ?_
    intro t ht
    exact div_nonneg (mul_nonneg ht.1 (by linarith [ht.2])) (sq_nonneg _)
  linarith

lemma shearerF_antitone {d₁ d₂ : ℝ} (hd₁ : 0 ≤ d₁) (hle : d₁ ≤ d₂) :
    shearerF d₂ ≤ shearerF d₁ := by
  by_cases h0 : d₁ = 0
  · subst h0
    rw [shearerF_zero]
    by_cases h2 : d₂ = 0
    · subst h2
      rw [shearerF_zero]
    · have hd₂ : 0 < d₂ := lt_of_le_of_ne hle (Ne.symm h2)
      rw [shearerF_of_pos hd₂]
      calc
        (∫ t in (0 : ℝ)..1, (1 - t) / (1 - t + d₂ * t))
            ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
              refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
                (shearerF_integrable hd₂) intervalIntegrable_const ?_
              intro t ht
              have hden : 0 < 1 - t + d₂ * t := denom_pos hd₂ ht
              rw [div_le_iff₀ hden]
              have hdt : 0 ≤ d₂ * t := mul_nonneg hd₂.le ht.1
              linarith
        _ = 1 := by simp
  · have hd₁' : 0 < d₁ := lt_of_le_of_ne hd₁ (Ne.symm h0)
    have hd₂' : 0 < d₂ := lt_of_lt_of_le hd₁' hle
    rw [shearerF_of_pos hd₁', shearerF_of_pos hd₂']
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      (shearerF_integrable hd₂') (shearerF_integrable hd₁') ?_
    intro t ht
    have hden1 : 0 < 1 - t + d₁ * t := denom_pos hd₁' ht
    have hden_le : 1 - t + d₁ * t ≤ 1 - t + d₂ * t := by
      have : d₁ * t ≤ d₂ * t := mul_le_mul_of_nonneg_right hle ht.1
      linarith
    exact div_le_div_of_nonneg_left (by linarith [ht.2]) hden1 hden_le

lemma shearerF_supporting {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y) :
    shearerF d + shearerP d * (y - d) ≤ shearerF y := by
  have hintF := shearerF_integrable hd
  have hintP := shearerP_integrable hd
  have hcomb : shearerF d + shearerP d * (y - d) =
      ∫ t in (0 : ℝ)..1,
        ((1 - t) / (1 - t + d * t) - (y - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)) := by
    rw [shearerF_of_pos hd, shearerP]
    rw [intervalIntegral.integral_sub hintF (hintP.const_mul (y - d)),
      intervalIntegral.integral_const_mul]
    ring
  have hintL : IntervalIntegrable
      (fun t : ℝ => (1 - t) / (1 - t + d * t) - (y - d) * (t * (1 - t) / (1 - t + d * t) ^ 2))
      volume 0 1 :=
    hintF.sub (hintP.const_mul (y - d))
  rw [hcomb]
  by_cases hy0 : y = 0
  · subst hy0
    rw [shearerF_zero]
    calc
      (∫ t in (0 : ℝ)..1,
          ((1 - t) / (1 - t + d * t) - (0 - d) * (t * (1 - t) / (1 - t + d * t) ^ 2)))
          ≤ ∫ _t in (0 : ℝ)..1, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
              hintL intervalIntegrable_const ?_
            intro t ht
            have hA : 0 < 1 - t + d * t := denom_pos hd ht
            set A : ℝ := 1 - t + d * t
            have hA' : A ≠ 0 := hA.ne'
            have hdiff : (1 : ℝ) -
                ((1 - t) / A - (0 - d) * (t * (1 - t) / A ^ 2)) =
                (d * t) ^ 2 / A ^ 2 := by
              field_simp [hA']
              dsimp only [A]
              ring
            have hge : 0 ≤ (d * t) ^ 2 / A ^ 2 := div_nonneg (sq_nonneg _) (sq_nonneg _)
            linarith
      _ = 1 := by simp
  · have hy_pos : 0 < y := lt_of_le_of_ne hy (Ne.symm hy0)
    rw [shearerF_of_pos hy_pos]
    refine intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 1)
      hintL (shearerF_integrable hy_pos) ?_
    intro t ht
    have hA : 0 < 1 - t + d * t := denom_pos hd ht
    have hB : 0 < 1 - t + y * t := denom_pos hy_pos ht
    set A : ℝ := 1 - t + d * t
    set B : ℝ := 1 - t + y * t
    have hA' : A ≠ 0 := hA.ne'
    have hB' : B ≠ 0 := hB.ne'
    have hdiff : (1 - t) / B -
        ((1 - t) / A - (y - d) * (t * (1 - t) / A ^ 2)) =
        (1 - t) * (t * (y - d)) ^ 2 / (A ^ 2 * B) := by
      field_simp [hA', hB']
      dsimp only [A, B]
      ring
    have hge : 0 ≤ (1 - t) * (t * (y - d)) ^ 2 / (A ^ 2 * B) :=
      div_nonneg (mul_nonneg (by linarith [ht.2]) (sq_nonneg _)) (mul_nonneg (sq_nonneg _) hB.le)
    linarith

lemma shearer_ode {d : ℝ} (hd : 0 < d) :
    (d + 1) * shearerF d - (d - d ^ 2) * shearerP d = 1 := by
  have hintF := shearerF_integrable hd
  have hintP := shearerP_integrable hd
  have hlhs : (d + 1) * shearerF d - (d - d ^ 2) * shearerP d =
      ∫ t in (0 : ℝ)..1,
        ((d + 1) * ((1 - t) / (1 - t + d * t)) +
          (d - d ^ 2) * (t * (1 - t) / (1 - t + d * t) ^ 2)) := by
    rw [shearerF_of_pos hd, shearerP]
    rw [intervalIntegral.integral_add (hintF.const_mul (d + 1)) (hintP.const_mul (d - d ^ 2)),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    ring
  rw [hlhs]
  let H : ℝ → ℝ := fun t => t * (1 + d - t) / (1 - t + d * t)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt H ((d + 1) * ((1 - t) / (1 - t + d * t)) +
        (d - d ^ 2) * (t * (1 - t) / (1 - t + d * t) ^ 2)) t := by
    intro t ht
    have hden : 1 - t + d * t ≠ 0 := denom_ne_zero hd ht
    have hnum : HasDerivAt (fun x : ℝ => x * (1 + d - x))
        (1 * (1 + d - t) + t * (0 - 1)) t :=
      (hasDerivAt_id t).mul ((hasDerivAt_const t (1 + d)).sub (hasDerivAt_id t))
    have hdenom : HasDerivAt (fun x : ℝ => 1 - x + d * x) (0 - 1 + d * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_id t).const_mul d)
    have hq := hnum.div hdenom hden
    refine hq.congr_deriv ?_
    field_simp [hden]
    ring
  have hintH : IntervalIntegrable
      (fun t : ℝ => (d + 1) * ((1 - t) / (1 - t + d * t)) +
        (d - d ^ 2) * (t * (1 - t) / (1 - t + d * t) ^ 2)) volume 0 1 :=
    (hintF.const_mul (d + 1)).add (hintP.const_mul (d - d ^ 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hintH]
  dsimp only [H]
  field_simp [hd.ne']
  ring

lemma shearerF_formula {d : ℝ} (hd : 1 < d) :
    shearerF d = (d * Real.log d - d + 1) / (d - 1) ^ 2 := by
  have hd0 : 0 < d := by linarith
  have hd1 : d - 1 ≠ 0 := by linarith
  rw [shearerF_of_pos hd0]
  let F : ℝ → ℝ := fun t => d / (d - 1) ^ 2 * Real.log (1 - t + d * t) - t / (d - 1)
  have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F ((1 - t) / (1 - t + d * t)) t := by
    intro t ht
    have hden : 1 - t + d * t ≠ 0 := denom_ne_zero hd0 ht
    have hdenom : HasDerivAt (fun x : ℝ => 1 - x + d * x) (0 - 1 + d * 1) t :=
      ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).add
        ((hasDerivAt_id t).const_mul d)
    have hlog : HasDerivAt (fun x : ℝ => Real.log (1 - x + d * x))
        ((0 - 1 + d * 1) / (1 - t + d * t)) t :=
      hdenom.log hden
    have hF : HasDerivAt F
        (d / (d - 1) ^ 2 * ((0 - 1 + d * 1) / (1 - t + d * t)) - 1 / (d - 1)) t :=
      (hlog.const_mul (d / (d - 1) ^ 2)).sub ((hasDerivAt_id t).div_const (d - 1))
    refine hF.congr_deriv ?_
    field_simp [hden, hd1]
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (shearerF_integrable hd0)]
  dsimp only [F]
  have h1 : (1 : ℝ) - 1 + d * 1 = d := by ring
  have h0 : (1 : ℝ) - 0 + d * 0 = 1 := by ring
  rw [h1, h0, Real.log_one]
  field_simp [hd1]
  ring

private def IsIndep {V : Type*} (G : SimpleGraph V) (I : Finset V) : Prop :=
  ∀ u ∈ I, ∀ w ∈ I, ¬ G.Adj u w

private noncomputable def degIn {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) : ℕ :=
  (S.filter (G.Adj v)).card

private noncomputable def edgeSum {V : Type*} (G : SimpleGraph V) (S : Finset V) : ℕ :=
  ∑ v ∈ S, degIn G S v

lemma degIn_eq_sum {V : Type*} (G : SimpleGraph V) (S : Finset V) (v : V) :
    degIn G S v = ∑ w ∈ S, if G.Adj v w then 1 else 0 := by
  rw [degIn, Finset.card_filter]

lemma edgeSum_eq_sum {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    edgeSum G S = ∑ a ∈ S, ∑ b ∈ S, if G.Adj a b then 1 else 0 := by
  simp [edgeSum, degIn_eq_sum]

lemma edgeSum_sub_closedNbr {V : Type*} (G : SimpleGraph V)
    (htf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c))
    (S : Finset V) {v : V} (hv : v ∈ S) :
    edgeSum G (S \ insert v (S.filter (G.Adj v))) +
        2 * ∑ u ∈ S.filter (G.Adj v), degIn G S u =
      edgeSum G S := by
  let N : Finset V := S.filter (G.Adj v)
  let D : Finset V := insert v N
  let Sv : Finset V := S \ D
  let f : V → V → ℕ := fun a b => if G.Adj a b then 1 else 0
  have hv_not_N : v ∉ N := by
    simp only [N, Finset.mem_filter, not_and]
    exact fun _ h => G.loopless.irrefl v h
  have hD_sub : D ⊆ S := by
    intro x hx
    simp only [D, N, Finset.mem_insert, Finset.mem_filter] at hx
    rcases hx with rfl | ⟨hxS, _⟩
    · exact hv
    · exact hxS
  have hdisj : Disjoint Sv D := Finset.sdiff_disjoint
  have hunion : Sv ∪ D = S := Finset.sdiff_union_of_subset hD_sub
  have hf_symm : ∀ a b, f a b = f b a := by
    intro a b
    simp only [f]
    by_cases h : G.Adj a b
    · simp [h, h.symm]
    · have h' : ¬ G.Adj b a := fun hba => h hba.symm
      simp [h, h']
  have hSvD_eq : (∑ a ∈ Sv, ∑ b ∈ D, f a b) = ∑ a ∈ D, ∑ b ∈ Sv, f a b := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => hf_symm b a
  have hDD : (∑ a ∈ D, ∑ b ∈ D, f a b) = 2 * degIn G S v := by
    have hD_split : ∀ g : V → ℕ, ∑ x ∈ D, g x = g v + ∑ x ∈ N, g x :=
      fun g => Finset.sum_insert hv_not_N
    rw [hD_split]
    have hvv : f v v = 0 := by simp [f]
    have hvN : (∑ b ∈ N, f v b) = degIn G S v := by
      have : ∀ b ∈ N, f v b = 1 := fun b hb => by
        simp [f, (Finset.mem_filter.mp hb).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have hNv : (∑ a ∈ N, f a v) = degIn G S v := by
      have : ∀ a ∈ N, f a v = 1 := fun a ha => by
        simp [f, (Finset.mem_filter.mp ha).2.symm]
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]
      rfl
    have hNN : (∑ a ∈ N, ∑ b ∈ N, f a b) = 0 := by
      refine Finset.sum_eq_zero fun a ha => Finset.sum_eq_zero fun b hb => ?_
      have hva : G.Adj v a := (Finset.mem_filter.mp ha).2
      have hvb : G.Adj v b := (Finset.mem_filter.mp hb).2
      have hnab : ¬ G.Adj a b := fun hab => htf v a b ⟨hva, hab, hvb⟩
      simp [f, hnab]
    calc
      (∑ b ∈ D, f v b) + ∑ a ∈ N, ∑ b ∈ D, f a b
          = (f v v + ∑ b ∈ N, f v b) + ∑ a ∈ N, (f a v + ∑ b ∈ N, f a b) := by
            rw [hD_split]
            congr 1
            exact Finset.sum_congr rfl fun a _ => hD_split (f a)
      _ = (0 + degIn G S v) + ((∑ a ∈ N, f a v) + ∑ a ∈ N, ∑ b ∈ N, f a b) := by
            rw [hvv, hvN, Finset.sum_add_distrib]
      _ = 2 * degIn G S v := by rw [hNv, hNN]; omega
  have hDS : (∑ a ∈ D, ∑ b ∈ S, f a b) = degIn G S v + ∑ u ∈ N, degIn G S u := by
    have : ∀ a ∈ D, (∑ b ∈ S, f a b) = degIn G S a := fun a _ => (degIn_eq_sum G S a).symm
    rw [Finset.sum_congr rfl this, Finset.sum_insert hv_not_N]
  have hDS_split : (∑ a ∈ D, ∑ b ∈ S, f a b) =
      (∑ a ∈ D, ∑ b ∈ Sv, f a b) + ∑ a ∈ D, ∑ b ∈ D, f a b := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_union hdisj, hunion]
  have hSS_split : edgeSum G S = edgeSum G Sv + (∑ a ∈ Sv, ∑ b ∈ D, f a b) +
      (∑ a ∈ D, ∑ b ∈ Sv, f a b) + ∑ a ∈ D, ∑ b ∈ D, f a b := by
    have hS_eq : edgeSum G S = ∑ a ∈ S, ∑ b ∈ S, f a b := edgeSum_eq_sum G S
    have hSv_eq : edgeSum G Sv = ∑ a ∈ Sv, ∑ b ∈ Sv, f a b := edgeSum_eq_sum G Sv
    rw [hS_eq, hSv_eq, ← hunion, Finset.sum_union hdisj]
    have h1 : (∑ a ∈ Sv, ∑ b ∈ Sv ∪ D, f a b) =
        (∑ a ∈ Sv, ∑ b ∈ Sv, f a b) + ∑ a ∈ Sv, ∑ b ∈ D, f a b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hdisj
    have h2 : (∑ a ∈ D, ∑ b ∈ Sv ∪ D, f a b) =
        (∑ a ∈ D, ∑ b ∈ Sv, f a b) + ∑ a ∈ D, ∑ b ∈ D, f a b := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_union hdisj
    rw [h1, h2]
    omega
  change edgeSum G Sv + 2 * ∑ u ∈ N, degIn G S u = edgeSum G S
  omega

lemma sum_nbr_degIn_eq_sum_sq {V : Type*} (G : SimpleGraph V) (S : Finset V) :
    (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), degIn G S u) = ∑ u ∈ S, (degIn G S u) ^ 2 := by
  calc
    (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), degIn G S u)
        = ∑ v ∈ S, ∑ u ∈ S, if G.Adj v u then degIn G S u else 0 := by
          refine Finset.sum_congr rfl fun v _ => ?_
          rw [Finset.sum_filter]
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj v u then degIn G S u else 0 := Finset.sum_comm
    _ = ∑ u ∈ S, ∑ v ∈ S, if G.Adj u v then degIn G S u else 0 := by
          refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
          by_cases h : G.Adj v u
          · simp [h, h.symm]
          · have h' : ¬ G.Adj u v := fun huv => h huv.symm
            simp [h, h']
    _ = ∑ u ∈ S, (degIn G S u) ^ 2 := by
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, sq]
          rfl

lemma shearer_indep {V : Type*} (G : SimpleGraph V)
    (htf : ∀ a b c : V, ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c)) :
    ∀ (m : ℕ) (S : Finset V), S.card = m → S.Nonempty →
      ∃ I ⊆ S, IsIndep G I ∧
        (S.card : ℝ) * shearerF ((edgeSum G S : ℝ) / (S.card : ℝ)) ≤ (I.card : ℝ) := by
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro S hcard hne
    have hn_pos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hne.card_pos
    set n : ℝ := (S.card : ℝ)
    set d : ℝ := (edgeSum G S : ℝ) / n
    by_cases hd0 : edgeSum G S = 0
    · have hS_indep : IsIndep G S := by
        intro u hu w hw hadj
        have hzero : degIn G S u = 0 :=
          (Finset.sum_eq_zero_iff.mp hd0) u hu
        have hpos : 0 < degIn G S u :=
          Finset.card_pos.mpr ⟨w, Finset.mem_filter.mpr ⟨hw, hadj⟩⟩
        omega
      refine ⟨S, Finset.Subset.refl S, hS_indep, ?_⟩
      have hd_zero : d = 0 := by
        dsimp only [d]
        rw [hd0, Nat.cast_zero, zero_div]
      rw [hd_zero, shearerF_zero, mul_one]
    · have hd_pos : 0 < d := div_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd0)) hn_pos
      have hedg_eq : (edgeSum G S : ℝ) = n * d := by
        dsimp only [d]
        field_simp [hn_pos.ne']
      let indepSets : Finset (Finset V) := S.powerset.filter (IsIndep G)
      have hEmpty_mem : (∅ : Finset V) ∈ indepSets := by
        simp [indepSets, IsIndep]
      have hcard_ne : (indepSets.image Finset.card).Nonempty :=
        ⟨0, Finset.mem_image.mpr ⟨∅, hEmpty_mem, Finset.card_empty⟩⟩
      let α : ℕ := (indepSets.image Finset.card).max' hcard_ne
      obtain ⟨Imax, hImax_mem, hImax_card⟩ :=
        Finset.mem_image.mp (Finset.max'_mem _ hcard_ne)
      have hImax_sub : Imax ⊆ S := Finset.mem_powerset.mp (Finset.mem_filter.mp hImax_mem).1
      have hImax_indep : IsIndep G Imax := (Finset.mem_filter.mp hImax_mem).2
      have hα_ge : ∀ I : Finset V, I ⊆ S → IsIndep G I → I.card ≤ α := fun I hIsub hIind =>
        Finset.le_max' _ _ (Finset.mem_image.mpr ⟨I,
          Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr hIsub, hIind⟩, rfl⟩)
      have hvertex : ∀ v ∈ S,
          1 + (n - 1 - (degIn G S v : ℝ)) * shearerF d +
            shearerP d * ((1 + (degIn G S v : ℝ)) * d -
              2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) ≤ (α : ℝ) := by
        intro v hv
        let N : Finset V := S.filter (G.Adj v)
        let D : Finset V := insert v N
        let Sv : Finset V := S \ D
        have hv_not_N : v ∉ N := by
          simp only [N, Finset.mem_filter, not_and]
          exact fun _ h => G.loopless.irrefl v h
        have hD_sub : D ⊆ S := by
          intro x hx
          simp only [D, N, Finset.mem_insert, Finset.mem_filter] at hx
          rcases hx with rfl | ⟨hxS, _⟩
          · exact hv
          · exact hxS
        have hD_card : D.card = 1 + degIn G S v := by
          rw [Finset.card_insert_of_notMem hv_not_N]
          dsimp only [N, degIn]
          omega
        have hSv_card_nat : Sv.card + (1 + degIn G S v) = S.card := by
          have := Finset.card_sdiff_add_card_eq_card hD_sub
          rw [hD_card] at this
          exact this
        have hSv_card_real : (Sv.card : ℝ) = n - 1 - (degIn G S v : ℝ) := by
          have : (Sv.card : ℝ) + (1 + (degIn G S v : ℝ)) = (S.card : ℝ) := by
            exact_mod_cast hSv_card_nat
          linarith
        have hSv_edg_nat := edgeSum_sub_closedNbr G htf S hv
        have hSv_edg_real : (edgeSum G Sv : ℝ) =
            n * d - 2 * ∑ u ∈ N, (degIn G S u : ℝ) := by
          have hcast : (edgeSum G Sv : ℝ) + 2 * ∑ u ∈ N, (degIn G S u : ℝ) =
              (edgeSum G S : ℝ) := by
            have := congrArg (Nat.cast (R := ℝ)) hSv_edg_nat
            push_cast at this
            exact this
          linarith [hedg_eq]
        have hdiff_eq : (edgeSum G Sv : ℝ) - (Sv.card : ℝ) * d =
            (1 + (degIn G S v : ℝ)) * d - 2 * ∑ u ∈ N, (degIn G S u : ℝ) := by
          rw [hSv_edg_real, hSv_card_real]
          ring
        by_cases hSv_ne : Sv.Nonempty
        · have hSv_lt : Sv.card < m := by omega
          obtain ⟨Iv, hIv_sub, hIv_indep, hIv_bound⟩ := ih Sv.card hSv_lt Sv rfl hSv_ne
          have hv_not_Iv : v ∉ Iv := fun hvIv => by
            have := hIv_sub hvIv
            simp [Sv, D] at this
          have hIv_ins_sub : insert v Iv ⊆ S := by
            intro x hx
            rcases Finset.mem_insert.mp hx with rfl | hxIv
            · exact hv
            · exact (Finset.mem_sdiff.mp (hIv_sub hxIv)).1
          have hIv_ins_indep : IsIndep G (insert v Iv) := by
            intro a ha b hb hab
            rcases Finset.mem_insert.mp ha with rfl | haIv <;>
            rcases Finset.mem_insert.mp hb with rfl | hbIv
            · exact G.loopless.irrefl _ hab
            · have hbSv := Finset.mem_sdiff.mp (hIv_sub hbIv)
              exact hbSv.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hbSv.1, hab⟩))
            · have haSv := Finset.mem_sdiff.mp (hIv_sub haIv)
              exact haSv.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨haSv.1, hab.symm⟩))
            · exact hIv_indep a haIv b hbIv hab
          have hα_Iv : (1 : ℝ) + (Iv.card : ℝ) ≤ (α : ℝ) := by
            have hle_nat := hα_ge (insert v Iv) hIv_ins_sub hIv_ins_indep
            rw [Finset.card_insert_of_notMem hv_not_Iv] at hle_nat
            have : (Iv.card : ℝ) + 1 ≤ (α : ℝ) := by exact_mod_cast hle_nat
            linarith
          have hSv_pos : (0 : ℝ) < (Sv.card : ℝ) := Nat.cast_pos.mpr hSv_ne.card_pos
          have hdv_nonneg : 0 ≤ (edgeSum G Sv : ℝ) / (Sv.card : ℝ) :=
            div_nonneg (Nat.cast_nonneg _) hSv_pos.le
          have hsupp := shearerF_supporting hd_pos hdv_nonneg
          have hmul := mul_le_mul_of_nonneg_left hsupp hSv_pos.le
          have hdiv : (Sv.card : ℝ) * ((edgeSum G Sv : ℝ) / (Sv.card : ℝ)) = (edgeSum G Sv : ℝ) :=
            mul_div_cancel₀ _ hSv_pos.ne'
          have hlin : (Sv.card : ℝ) * (shearerF d + shearerP d * ((edgeSum G Sv : ℝ) / (Sv.card : ℝ) - d)) =
              (Sv.card : ℝ) * shearerF d + shearerP d * ((edgeSum G Sv : ℝ) - (Sv.card : ℝ) * d) := by
            linear_combination shearerP d * hdiv
          have hle1 : (Sv.card : ℝ) * shearerF d +
              shearerP d * ((edgeSum G Sv : ℝ) - (Sv.card : ℝ) * d) ≤ (Iv.card : ℝ) := by
            linarith [hmul, hlin, hIv_bound]
          rw [hdiff_eq, hSv_card_real] at hle1
          linarith
        · rw [Finset.not_nonempty_iff_eq_empty] at hSv_ne
          have hSv_card0 : (Sv.card : ℝ) = 0 := by simp [hSv_ne]
          have hSv_edg0 : (edgeSum G Sv : ℝ) = 0 := by simp [hSv_ne, edgeSum]
          have h1_le_α : (1 : ℝ) ≤ (α : ℝ) := by
            have hsing_sub : ({v} : Finset V) ⊆ S := Finset.singleton_subset_iff.mpr hv
            have hsing_indep : IsIndep G ({v} : Finset V) := by
              intro a ha b hb hab
              rw [Finset.mem_singleton] at ha hb
              subst ha; subst hb
              exact G.loopless.irrefl _ hab
            have := hα_ge {v} hsing_sub hsing_indep
            simp only [Finset.card_singleton] at this
            exact_mod_cast this
          rw [← hSv_card_real, ← hdiff_eq, hSv_card0, hSv_edg0]
          linarith
      have hsum_ineq := Finset.sum_le_sum hvertex
      have hsum_rhs : (∑ _v ∈ S, (α : ℝ)) = n * (α : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      have hsum_deg : (∑ v ∈ S, (degIn G S v : ℝ)) = n * d := by
        have : (∑ v ∈ S, (degIn G S v : ℝ)) = (edgeSum G S : ℝ) := by
          dsimp only [edgeSum]
          push_cast
          rfl
        rw [this, hedg_eq]
      have hsum_sq_nat := sum_nbr_degIn_eq_sum_sq G S
      have hsum_nbr : (∑ v ∈ S, ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)) =
          ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        have := congrArg (Nat.cast (R := ℝ)) hsum_sq_nat
        push_cast at this
        exact this
      have hcs : (n * d) ^ 2 ≤ n * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        rw [← hsum_deg]
        simpa [n] using sq_sum_le_card_mul_sum_sq (s := S) (f := fun u => (degIn G S u : ℝ))
      have hsq_ge : n * d ^ 2 ≤ ∑ u ∈ S, (degIn G S u : ℝ) ^ 2 := by
        nlinarith
      have hsum_lhs : (∑ v ∈ S, (1 + (n - 1 - (degIn G S v : ℝ)) * shearerF d +
          shearerP d * ((1 + (degIn G S v : ℝ)) * d -
            2 * ∑ u ∈ S.filter (G.Adj v), (degIn G S u : ℝ)))) =
          n + (n * (n - 1) - n * d) * shearerF d +
            shearerP d * ((n + n * d) * d - 2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
          ← Finset.mul_sum, ← Finset.sum_mul, hsum_deg, hsum_nbr]
        ring
      rw [hsum_lhs, hsum_rhs] at hsum_ineq
      have hP_nonpos := shearerP_nonpos d
      have hP_cs : shearerP d * (-2 * (n * d ^ 2)) ≤
          shearerP d * (-2 * ∑ u ∈ S, (degIn G S u : ℝ) ^ 2) := by
        nlinarith
      have hode := shearer_ode hd_pos
      have hfinal : n * (n * shearerF d) ≤ n * (α : ℝ) := by
        have hstep1 : n + (n * (n - 1) - n * d) * shearerF d +
            shearerP d * ((n + n * d) * d - 2 * (n * d ^ 2)) ≤ n * (α : ℝ) := by
          linarith
        have hident : n + (n * (n - 1) - n * d) * shearerF d +
            shearerP d * ((n + n * d) * d - 2 * (n * d ^ 2)) =
            n * (n * shearerF d) +
              n * (1 - ((d + 1) * shearerF d - (d - d ^ 2) * shearerP d)) := by
          ring
        rw [hident, hode] at hstep1
        linarith
      have hα_bound : n * shearerF d ≤ (α : ℝ) := by nlinarith
      refine ⟨Imax, hImax_sub, hImax_indep, ?_⟩
      rw [hImax_card]
      exact hα_bound

open Finset SimpleGraph Real

lemma shearer_bound {V : Type*} (G : SimpleGraph V) (hf : G.CliqueFree 3)
    (S : Finset V) {D : ℝ} (hd : 1 < D)
    (hedge : (edgeSum G S : ℝ) ≤ S.card * D) :
    ∃ I ⊆ S, G.IsIndepSet (I : Set V) ∧ (S.card : ℝ) * (log D - 1) ≤ I.card * D := by
  by_cases h : log D ≤ 1
  · refine ⟨∅, empty_subset _, by simp, ?_⟩
    rw [card_empty,Nat.cast_zero,zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)
  rcases S.eq_empty_or_nonempty with h0|hne
  · subst S; exact ⟨∅, empty_subset _, by simp, by simp⟩
  have ht (a b c : V) : ¬ (G.Adj a b ∧ G.Adj b c ∧ G.Adj a c) :=
    fun h => hf {a,b,c} (SimpleGraph.is3Clique_triple_iff.mpr ⟨h.1,h.2.2,h.2.1⟩)
  obtain ⟨I,hi,hI,hb⟩ := shearer_indep G ht _ S rfl hne
  have hp : (0:ℝ) < S.card := by exact_mod_cast hne.card_pos
  have hd0 : 0 < D := by linarith
  have hl : (log D - 1)/D ≤ shearerF D := by
    rw [shearerF_formula hd, div_le_div_iff₀ hd0 (sq_pos_of_pos (by linarith))]
    nlinarith [mul_le_mul_of_nonneg_left (show (D-1)^2 ≤ D^2 by nlinarith)
      (show 0 ≤ log D - 1 by linarith)]
  have he : (edgeSum G S : ℝ) / S.card ≤ D := (div_le_iff₀ hp).mpr (by linarith)
  have hh := (mul_le_mul_of_nonneg_left (hl.trans (shearerF_antitone (by positivity) he)) hp.le).trans hb
  rw [← mul_div_assoc, div_le_iff₀ hd0] at hh
  exact ⟨I,hi,fun a ha b hb _ => hI a ha b hb,hh⟩

open Finset SimpleGraph Real
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V] [DecidableEq V]

lemma equal_colors {h : ℕ} [NeZero h] {a b : V} (hab : a ≠ b) :
    h * (∑ f : V → ZMod h, if f a = f b then 1 else 0 : ℕ) =
      Fintype.card (V → ZMod h) := by
  let w (f : V → ZMod h) := if f a = f b then (1:ℕ) else 0
  let e (j : ZMod h) := Equiv.addRight (fun v : V => if v = a then j else 0)
  have he (f : V → ZMod h) : (∑ j, w (e j f)) = 1 := by
    have hh (j : ZMod h) : w (e j f) = if j = f b - f a then 1 else 0 := by
      simp only [w, e, Equiv.coe_addRight, Pi.add_apply, ite_true, if_neg hab.symm, add_zero]
      simp only [eq_sub_iff_add_eq, add_comm (f a)]
    simp_rw [hh]
    simp
  calc
    _ = ∑ _j : ZMod h, ∑ f, w f := by simp only [sum_const,card_univ,ZMod.card,smul_eq_mul]; rfl
    _ = ∑ j : ZMod h, ∑ f, w (e j f) := sum_congr rfl fun j _ => (Equiv.sum_comp (e j) w).symm
    _ = _ := by rw [sum_comm]; simp [he]

private def monoGraph (G : SimpleGraph V) {h : ℕ} (f : V → ZMod h) : SimpleGraph V where
  Adj a b := G.Adj a b ∧ f a = f b
  symm := ⟨fun _ _ h => ⟨h.1.symm,h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1.ne rfl⟩

lemma group_edges {h : ℕ} [NeZero h] (G : SimpleGraph V) (W : Finset V)
    (label : V → V) (hl : ∀ a ∈ W, ∀ b ∈ W, G.Adj a b → label a ≠ label b) :
    ∃ f : V → ZMod h, h * edgeSum (monoGraph G (f ∘ label)) W ≤ edgeSum G W := by
  let c := Fintype.card (V → ZMod h)
  let F (a b : V) (f : V → ZMod h) :=
    if (monoGraph G (f ∘ label)).Adj a b then (1:ℕ) else 0
  have pair (a : V) (ha : a ∈ W) (b : V) (hb : b ∈ W) :
      h * (∑ f, F a b f) = c * (if G.Adj a b then 1 else 0) := by
    by_cases hab : G.Adj a b
    · have hF (f : V → ZMod h) : F a b f = if f (label a) = f (label b) then 1 else 0 := by
        unfold F
        split_ifs with h1 h2 h2
        · rfl
        · exact (h2 h1.2).elim
        · exact (h1 ⟨hab,h2⟩).elim
        · rfl
      simp_rw [hF, if_pos hab, mul_one]
      exact equal_colors (hl a ha b hb hab)
    · have hF (f : V → ZMod h) : F a b f = 0 := if_neg fun h => hab h.1
      simp [hF,hab]
  have avg : ∑ f : V → ZMod h, h * edgeSum (monoGraph G (f ∘ label)) W = c * edgeSum G W := by
    simp_rw [edgeSum_eq_sum, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a ha => ?_
    rw [sum_comm]
    refine sum_congr rfl fun b hb => ?_
    rw [← mul_sum]
    exact pair a ha b hb
  by_contra! hno
  have hlt := sum_lt_sum_of_nonempty (univ_nonempty (α := V → ZMod h)) (fun f _ => hno f)
  rw [avg, sum_const, card_univ, smul_eq_mul] at hlt
  exact (lt_irrefl _) hlt

/- The two-step walks from x cannot collide, after replacing each
immediate return by its middle vertex. -/
omit [Fintype V] in
lemma radius_two (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) (W : Finset V) {x : V} (hx : x ∈ W) :
    (∑ u ∈ W.filter (G.Adj x), degIn G W u) ≤ W.card := by
  let B (u : V) := insert u ((W.filter (G.Adj u)).erase x)
  let N := W.filter (G.Adj x)
  have he (u : V) (hu : u ∈ N) : (B u).card = degIn G W u := by
    have hh : x ∈ W.filter (G.Adj u) := mem_filter.mpr ⟨hx, (mem_filter.mp hu).2.symm⟩
    unfold B degIn
    rw [card_insert_of_notMem (by simp),card_erase_add_one hh]
  have hsub : N.biUnion B ⊆ W := by
    intro w hw
    obtain ⟨u,hu,hw⟩ := mem_biUnion.mp hw
    rcases mem_insert.mp hw with hh|hh
    · exact hh.symm ▸ (mem_filter.mp hu).1
    · exact (mem_filter.mp (mem_of_mem_erase hh)).1
  have hd : (N : Set V).PairwiseDisjoint B := by
    intro u hu v hv hne
    have hxu := (mem_filter.mp hu).2
    have hxv := (mem_filter.mp hv).2
    have huv : ¬G.Adj u v := fun h =>
      ht {x,u,v} (SimpleGraph.is3Clique_triple_iff.mpr ⟨hxu,hxv,h⟩)
    change Disjoint (B u) (B v)
    rw [Finset.disjoint_left]
    intro w hwu hwv
    rcases mem_insert.mp hwu with h|h <;> rcases mem_insert.mp hwv with h'|h'
    · exact hne (h.symm.trans h')
    · subst w; exact huv (mem_filter.mp (mem_of_mem_erase h')).2.symm
    · subst w; exact huv (mem_filter.mp (mem_of_mem_erase h)).2
    · have hwu' := (mem_filter.mp (mem_of_mem_erase h)).2
      have hwv' := (mem_filter.mp (mem_of_mem_erase h')).2
      exact hne (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hc
        (mem_erase.mp h).1 hwu'.symm hxu hwv'.symm hxv)
  exact (le_of_eq (sum_congr rfl fun u hu => (he u hu).symm)).trans
    ((card_biUnion hd).ge.trans (card_le_card hsub))

lemma moore (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) (W : Finset V) :
    (edgeSum G W : ℝ) ≤ W.card * √(W.card : ℝ) := by
  have hsq : ∑ u ∈ W, (degIn G W u)^2 ≤ W.card*W.card := by
    rw [← sum_nbr_degIn_eq_sum_sq, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum fun u hu => radius_two G hc ht W hu
  have h : (edgeSum G W)^2 ≤ W.card * (W.card*W.card) :=
    (sq_sum_le_card_mul_sum_sq (s := W) (f := degIn G W)).trans (Nat.mul_le_mul_left _ hsq)
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),sq (W.card:ℝ),mul_assoc]
  exact_mod_cast h

lemma nbhd_free (G : SimpleGraph V) (ht : G.CliqueFree 3) (v : V) :
    G.IsIndepSet ((univ.filter (G.Adj v) : Finset V) : Set V) := by
  intro x hx y hy _ h
  exact ht {v,x,y} (is3Clique_triple_iff.mpr ⟨(mem_filter.mp hx).2,(mem_filter.mp hy).2,h⟩)

lemma labels (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) (v : V) (W : Finset V) (hw : ∀ a ∈ W, a ≠ v ∧ ¬G.Adj v a) :
    ∃ label : V → V, (∀ a ∈ W, ∀ b ∈ W, G.Adj a b → label a ≠ label b) ∧
      ∀ a ∈ W, ∀ u, G.Adj v u → G.Adj a u → label a = u := by
  let label (a : V) := if h : ∃ u, G.Adj v u ∧ G.Adj a u then h.choose else a
  have ha (a : V) (h : a ∈ W) (u : V) (hvu : G.Adj v u) (hau : G.Adj a u) : label a = u := by
    have hex : ∃ u, G.Adj v u ∧ G.Adj a u := ⟨_,hvu,hau⟩
    rw [show label a = hex.choose by simp [label,hex]]
    exact OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hc (hw a h).1
      hex.choose_spec.2 hex.choose_spec.1 hau hvu
  have pairs (a : V) : label a = a ∨ (G.Adj v (label a) ∧ G.Adj a (label a)) := by
    unfold label
    split
    · rename_i h; exact Or.inr h.choose_spec
    · exact Or.inl rfl
  refine ⟨label,?_,ha⟩
  intro a ha b hb hab he
  have aa := pairs a
  rw [he] at aa
  rcases aa with aa|aa <;> rcases pairs b with bb|bb
  · exact hab.ne (aa.symm.trans bb)
  · exact (hw a ha).2 (aa ▸ bb.1)
  · exact (hw b hb).2 (bb ▸ aa.1)
  · exact ht {a,b,label b} (is3Clique_triple_iff.mpr ⟨hab,aa.2,bb.2⟩)

omit [Fintype V] in
lemma mono_budget {h : ℕ} [NeZero h] (G : SimpleGraph V) (W N : Finset V)
    (hN : G.IsIndepSet (N : Set V)) (hw : Disjoint W N) (g f : V → ZMod h)
    (hf : ∀ a ∈ W, ∀ u ∈ N, G.Adj a u → f a = g u)
    {k : ℕ} (hi : ∀ J : Finset V, G.IsIndepSet (J : Set V) → J.card ≤ N.card + k)
    {I : Finset V} (hI : I ⊆ W) (hfree : (monoGraph G f).IsIndepSet (I : Set V)) :
    I.card ≤ N.card + h*k := by
  have aux (j : ZMod h) :
      (I.filter fun a => f a = j).card ≤ (N.filter fun u => g u = j).card + k := by
    let A := I.filter fun a => f a = j
    let B := N.filter fun u => ¬g u = j
    have hd : Disjoint A B := hw.mono ((filter_subset _ _).trans hI) (filter_subset _ _)
    have hcross (a : V) (ha : a ∈ A) (b : V) (hb : b ∈ B) : ¬ G.Adj a b := by
      obtain ⟨ha,haj⟩ := mem_filter.mp ha
      obtain ⟨hb,hbj⟩ := mem_filter.mp hb
      exact fun he => hbj ((hf a (hI ha) b hb he).symm.trans haj)
    have hs : G.IsIndepSet ((A ∪ B : Finset V) : Set V) := by
      intro a ha b hb hne hab
      rcases mem_union.mp ha with ha|ha <;> rcases mem_union.mp hb with hb|hb
      · obtain ⟨ha,haj⟩ := mem_filter.mp ha
        obtain ⟨hb,hbj⟩ := mem_filter.mp hb
        exact hfree ha hb hne ⟨hab,haj.trans hbj.symm⟩
      · exact hcross _ ha _ hb hab
      · exact hcross _ hb _ ha hab.symm
      · exact hN (mem_filter.mp ha).1 (mem_filter.mp hb).1 hne hab
    have hu := hi _ hs
    rw [card_union_of_disjoint hd] at hu
    have hh := card_filter_add_card_filter_not (s := N) (fun u => g u = j)
    unfold A B at hu
    omega
  have count (f : V → ZMod h) (U : Finset V) : ∑ j : ZMod h, (U.filter fun a => f a = j).card = U.card := by
    simp_rw [card_filter]
    rw [sum_comm]
    simp
  have hb := sum_le_sum (s := univ) (fun j _ => aux j)
  rwa [count, sum_add_distrib, count, sum_const,card_univ,ZMod.card,smul_eq_mul] at hb

private def rim (G : SimpleGraph V) (v : V) := univ \ insert v (univ.filter (G.Adj v))

lemma rim_card (G : SimpleGraph V) (v : V) :
    (rim G v).card + (univ.filter (G.Adj v)).card + 1 = Fintype.card V := by
  rw [add_assoc, ← card_insert_of_notMem (show v ∉ univ.filter (G.Adj v) by simp)]
  exact (card_sdiff_add_card_eq_card (subset_univ _)).trans (card_univ)

theorem trade (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) (v : V) {k : ℕ}
    (hi : ∀ J : Finset V, G.IsIndepSet (J : Set V) →
      J.card ≤ (univ.filter (G.Adj v)).card + k)
    {h : ℕ} (hh : 0 < h) {D : ℝ} (hd : 1 < D)
    (hD : √((rim G v).card : ℝ) ≤ h*D) :
    ((rim G v).card : ℝ) * (log D - 1) ≤
      ((univ.filter (G.Adj v)).card + (h:ℝ)*k) * D := by
  have : NeZero h := ⟨hh.ne'⟩
  let W := rim G v
  let N := univ.filter (G.Adj v)
  have hw (a : V) (ha : a ∈ W) : a ≠ v ∧ ¬G.Adj v a := by
    have hu := (Finset.mem_sdiff.mp ha).2
    simpa using hu
  obtain ⟨L,hl,hL⟩ := labels G hc ht v W hw
  obtain ⟨f,hf⟩ := group_edges (h := h) G W L hl
  let H := monoGraph G (f ∘ L)
  have hf' : (h:ℝ) * edgeSum H W ≤ (edgeSum G W : ℝ) := by exact_mod_cast hf
  have hm := moore G hc ht W
  have hD' : √(W.card : ℝ) ≤ h*D := hD
  have hb : (edgeSum H W : ℝ) ≤ W.card * D := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < h by exact_mod_cast hh)
    exact hf'.trans (hm.trans ((mul_le_mul_of_nonneg_left hD' (by positivity)).trans (le_of_eq (by ring))))
  have hH : H.CliqueFree 3 := fun S h => ht S (IsNClique.mono (show H ≤ G from fun _ _ h => h.1) h)
  obtain ⟨I,hI,hfree,hb'⟩ := shearer_bound H hH W hd hb
  have hcolor (a : V) (ha : a ∈ W) (u : V) (hu : u ∈ N) (heu : G.Adj a u) :
      (f ∘ L) a = f u := congrArg f (hL a ha u (mem_filter.mp hu).2 heu)
  have hwN : Disjoint W N := Finset.disjoint_left.mpr fun _ h h' => (hw _ h).2 (mem_filter.mp h').2
  have hcap : I.card ≤ N.card + h*k := by
    exact mono_budget G W N (nbhd_free G ht v) hwN f (f ∘ L) hcolor hi hI hfree
  exact hb'.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcap) (by linarith))

/-- Grouping the neighbors improves the bound when the independence
budget above a star is small. Here r counts vertices outside the closed
neighborhood and k is the spare independence budget. -/
theorem log_bound (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) (v : V) {k : ℕ}
    (hi : ∀ J : Finset V, G.IsIndepSet (J : Set V) →
      J.card ≤ (univ.filter (G.Adj v)).card + k)
    (h : ℕ) (hh : 0 < h) :
    let r : ℝ := (rim G v).card
    √r * (log (√r / h) - 1) ≤ k + ((univ.filter (G.Adj v)).card:ℝ) / h := by
  intro r
  let d : ℝ := (univ.filter (G.Adj v)).card
  have hp : (0:ℝ) < h := by exact_mod_cast hh
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  by_cases hu : 1 < √r / h
  · have hs : 0 < √r := by have := (lt_div_iff₀ hp).mp hu; linarith
    have H := trade G hc ht v hi hh hu (by rw [mul_div_cancel₀ _ hp.ne'])
    change r * (log (√r / h) - 1) ≤ (d + h*(k:ℝ)) * (√r / h) at H
    apply le_of_mul_le_mul_left _ hs
    rw [← mul_assoc,Real.mul_self_sqrt hr]
    exact H.trans (le_of_eq (by unfold d; field_simp; ring))
  · have ha : log (√r / h) ≤ 0 := log_nonpos (by positivity) (le_of_not_gt hu)
    exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith)) (by positivity)

theorem quadratic_deficit (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) (v : V) {k : ℕ}
    (hi : ∀ J : Finset V, G.IsIndepSet (J : Set V) →
      J.card ≤ (univ.filter (G.Adj v)).card + k) :
    (rim G v).card ≤ 16 * (univ.filter (G.Adj v)).card + k^2 + 16*k := by
  let r : ℝ := (rim G v).card
  let d : ℝ := (univ.filter (G.Adj v)).card
  have hr : 0 ≤ r := by unfold r; positivity
  have hd : 0 ≤ d := by unfold d; positivity
  have he : 2 ≤ log 8 := by
    rw [show (8:ℝ) = 2^3 by norm_num,Real.log_pow]
    norm_num
    linarith [Real.log_two_gt_d9]
  let h := ⌊√r / 8⌋₊+1
  have hup : (h:ℝ) ≤ √r / 8 + 1 := by
    unfold h; push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hlo : √r ≤ (h:ℝ) * 8 := by
    unfold h; push_cast; linarith [Nat.lt_floor_add_one (√r/8)]
  have H := trade G hc ht v hi (show 0 < h by unfold h; omega) (by norm_num : (1:ℝ) < 8) hlo
  change r * (log 8-1) ≤ (d+h*(k:ℝ))*8 at H
  have H' : r ≤ 16*d+(k:ℝ)^2 +16*k := by
    nlinarith [mul_le_mul_of_nonneg_left he hr, mul_le_mul_of_nonneg_right hup (Nat.cast_nonneg k),
      sq_nonneg (√r - k), Real.sq_sqrt hr]
  unfold r d at H'
  exact_mod_cast H'

-- Adapted from @mucoucah's parent reduction R2, lines 47–101 and 198–211.
omit [Fintype V] in
lemma indep_budget_after_neighborhood (G : SimpleGraph V) {r : ℕ} {S : Finset V}
    {x : V} (hx : x ∈ S)
    (hind : ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card ≤ r + 1)
    (I : Finset V) (hIR : I ⊆ S \ insert x (S.filter (G.Adj x)))
    (hI : G.IsIndepSet (I : Set V)) : I.card ≤ r := by
  classical
  have hRsub : S \ insert x (S.filter (G.Adj x)) ⊆ S := Finset.sdiff_subset
  have hxN : x ∈ insert x (S.filter (G.Adj x)) := Finset.mem_insert_self _ _
  have hxI : x ∉ I := fun h => (Finset.mem_sdiff.mp (hIR h)).2 hxN
  have hi : G.IsIndepSet (↑(insert x I) : Set V) := by
    rw [Finset.coe_insert, isIndepSet_iff, Set.pairwise_insert_of_notMem hxI]
    refine ⟨hI, ?_⟩
    intro y hy
    have hyR := Finset.mem_sdiff.mp (hIR hy)
    have hxy : ¬ G.Adj x y := fun h =>
      hyR.2 (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨hyR.1, h⟩))
    exact ⟨hxy, fun hyx => hxy hyx.symm⟩
  have hiBound := hind (insert x I) (Finset.insert_subset hx (hIR.trans hRsub)) hi
  rw [Finset.card_insert_of_notMem hxI] at hiBound
  omega

/- A low-degree vertex and its neighbours cost at most `d` vertices and one
unit of the independence budget. -/
omit [Fintype V] in
lemma minimum_degree_core (G : SimpleGraph V) (d r : ℕ) (S : Finset V)
    (hind : ∀ I ⊆ S, G.IsIndepSet (I : Set V) → I.card ≤ r) :
    ∃ U ⊆ S, S.card ≤ U.card + r * d ∧
      ∀ x ∈ U, d ≤ (U.filter (G.Adj x)).card := by
  classical
  induction r generalizing S with
  | zero =>
    have hempty : S = ∅ := by
      apply Finset.not_nonempty_iff_eq_empty.mp
      intro hs
      obtain ⟨x, hx⟩ := hs
      have hc := hind {x} (Finset.singleton_subset_iff.mpr hx) (by simp)
      simp at hc
    subst S
    exact ⟨∅, by simp, by simp, by simp⟩
  | succ r ih =>
    by_cases hmin : ∀ x ∈ S, d ≤ (S.filter (G.Adj x)).card
    · exact ⟨S, le_rfl, Nat.le_add_right _ _, hmin⟩
    push Not at hmin
    obtain ⟨x, hx, hdeg⟩ := hmin
    let N := insert x (S.filter (G.Adj x))
    let R := S \ N
    have hRsub : R ⊆ S := Finset.sdiff_subset
    have hR : ∀ I ⊆ R, G.IsIndepSet (I : Set V) → I.card ≤ r :=
      indep_budget_after_neighborhood G hx hind
    obtain ⟨U, hUR, hcard, hU⟩ := ih R hR
    have hN : N.card ≤ d := (Finset.card_insert_le _ _).trans (by omega)
    have hS : S.card ≤ R.card + N.card := Finset.card_le_card_sdiff_add_card
    refine ⟨U, hUR.trans hRsub, ?_, hU⟩
    rw [Nat.succ_mul]
    omega
lemma indep_card_le {m n : ℕ} {G : SimpleGraph (Fin m)}
    (hbad : (¬ (cycleGraph 4).IsContained G ∧ ¬ (completeGraph (Fin n)).IsContained Gᶜ)) (I : Finset (Fin m)) (hI : G.IsIndepSet (I : Set (Fin m))) :
    I.card ≤ n - 1 := by
  classical
  have hlt : I.card < n := by
    by_contra! hge
    obtain ⟨J, hJI, hJ⟩ := Finset.exists_subset_card_eq hge
    apply hbad.2
    apply ((Gᶜ).not_cliqueFree_iff_top_isContained n).mp
    intro hfree
    have hclique : Gᶜ.IsClique (I : Set (Fin m)) := by
      simpa only [isClique_compl] using hI
    exact hfree J ⟨hclique.subset hJI, hJ⟩
  omega

omit [Fintype V] [DecidableEq V] in
lemma pick {s : ℕ} (U : Finset V) (hu : s ≤ U.card) :
    ∃ f : Fin s ↪ V, ∀ i, f i ∈ U := by
  obtain ⟨S,hS,hc⟩ := Finset.exists_subset_card_eq hu
  let e := (Fintype.equivFinOfCardEq (α := ↥S) (by simpa using hc : Fintype.card ↥S = s)).symm
  exact ⟨e.toEmbedding.trans (Function.Embedding.subtype _),fun i => hS (e i).2⟩

/-- Each row lies in one branch at distance two. Each vertex sees at
most one vertex in any specified row. -/
theorem square_grid (G : SimpleGraph V) (hc : ¬ (cycleGraph 4).IsContained G)
    (ht : G.CliqueFree 3) {s : ℕ} {U : Finset V} (hu : U.Nonempty)
    (hdeg : ∀ a ∈ U, s+1 ≤ (U.filter (G.Adj a)).card) :
    ∃ f : Fin s × Fin s ↪ V, (∀ a, f a ∈ U) ∧
      (∀ a b, a.1 = b.1 → ¬G.Adj (f a) (f b)) ∧
      ∀ a b c, b.1 = c.1 → G.Adj (f a) (f b) → G.Adj (f a) (f c) → b = c := by
  obtain ⟨v,hv⟩ := hu
  obtain ⟨u,hu⟩ := pick (s := s) _ ((Nat.le_succ s).trans (hdeg v hv))
  have vu (i : Fin s) := (mem_filter.mp (hu i)).2
  have aux (i : Fin s) : s ≤ ((U.filter (G.Adj (u i))).erase v).card := by
    have hh := hdeg _ (mem_filter.mp (hu i)).1
    have he := card_erase_add_one (mem_filter.mpr ⟨hv,(vu i).symm⟩ : v ∈ U.filter (G.Adj (u i)))
    omega
  choose t ht' using fun i => pick _ (aux i)
  let F (a : Fin s × Fin s) := t a.1 a.2
  have away (a : Fin s × Fin s) : F a ≠ v := (mem_erase.mp (ht' _ _)).1
  have edge (a : Fin s × Fin s) : G.Adj (u a.1) (F a) :=
    (mem_filter.mp (mem_of_mem_erase (ht' _ _))).2
  have far (a : Fin s × Fin s) : ¬G.Adj v (F a) := fun h =>
    ht {v,u a.1,F a} (is3Clique_triple_iff.mpr ⟨vu _,h,edge a⟩)
  have hinj : Function.Injective F := by
    rintro ⟨i,j⟩ ⟨l,r⟩ h
    have he : i = l := u.injective (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hc
      (away (i,j)) (edge (i,j)).symm (vu i)
      (by rw [h]; exact (edge (l,r)).symm) (vu l))
    subst l
    exact Prod.ext rfl ((t i).injective h)
  refine ⟨⟨F,hinj⟩,fun a => (mem_filter.mp (mem_of_mem_erase (ht' _ _))).1,?_,?_⟩
  · intro a b hab he
    have hb : G.Adj (u a.1) (F b) := by rw [hab]; exact edge _
    exact ht {u a.1,F a,F b} (is3Clique_triple_iff.mpr ⟨edge a,hb,he⟩)
  · intro a b c hbc hab hac
    have hne : F a ≠ u b.1 := by intro h; exact far a (h.symm ▸ vu _)
    have huc : G.Adj (u b.1) (F c) := by rw [hbc]; exact edge _
    exact hinj (OMA.R_Erdos159_erdos_159_R2.common_neighbor_unique G hc hne hab (edge b) hac huc)

/-- If greedy deletion at threshold s+1 cannot exhaust the graph, one
second neighborhood contains an entire s by s array. -/
theorem obstruction {n m s : ℕ} (G : SimpleGraph (Fin m))
    (hc : ¬ (cycleGraph 4).IsContained G) (ht : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ)
    (hm : n * (s+1) < m) :
    ∃ H : SimpleGraph (Fin s × Fin s), ¬ (cycleGraph 4).IsContained H ∧ H.CliqueFree 3 ∧
      (∀ a b : Fin s × Fin s, a.1 = b.1 → ¬H.Adj a b) ∧
      (∀ a b c : Fin s × Fin s, b.1 = c.1 → H.Adj a b → H.Adj a c → b = c) ∧
      ∀ I : Finset (Fin s × Fin s), H.IsIndepSet (I : Set (Fin s × Fin s)) → I.card ≤ n := by
  have hb (I : Finset (Fin m)) (hI : G.IsIndepSet (I : Set (Fin m))) : I.card ≤ n :=
    (indep_card_le ⟨hc,hi⟩ I hI).trans (Nat.sub_le _ _)
  obtain ⟨U,_,hs,hU⟩ := minimum_degree_core G (s+1) n univ (fun I _ h => hb I h)
  rw [card_univ, Fintype.card_fin] at hs
  obtain ⟨f,_,hr,hmatch⟩ := square_grid G hc ht (card_pos.mp (by omega : 0 < U.card)) hU
  have he : G.comap f ⊑ G := (SimpleGraph.Embedding.comap f G).isContained
  refine ⟨G.comap f,fun h => hc (h.trans he),ht.comap he,hr,hmatch,?_⟩
  intro I hI
  rw [← card_map f]
  apply hb
  intro a ha b hb' hne hab
  obtain ⟨x,hx,rfl⟩ := mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := mem_map.mp hb'
  exact hI hx hy (fun e => hne (congrArg f e)) hab

theorem rooted {n m : ℕ} (G : SimpleGraph (Fin m))
    (hc : ¬ (cycleGraph 4).IsContained G) (ht : G.CliqueFree 3)
    (hi : ¬ (completeGraph (Fin n)).IsContained Gᶜ) (v : Fin m) :
    let d := (univ.filter (G.Adj v)).card
    let k := n-1-d
    let r : ℝ := (m-1-d : ℕ)
    m ≤ 1 + 17*d + k^2 + 16*k ∧
      ∀ h : ℕ, 0 < h → √r * (log (√r / h) - 1) ≤ k + (d:ℝ) / h := by
  intro d k r
  have hN : d ≤ n-1 := indep_card_le ⟨hc,hi⟩ _ (nbhd_free G ht v)
  have he : (rim G v).card + d + 1 = m := (rim_card G v).trans (Fintype.card_fin _)
  have hb (J : Finset (Fin m)) (hJ : G.IsIndepSet (J : Set (Fin m))) : J.card ≤ d+k :=
    (indep_card_le ⟨hc,hi⟩ _ hJ).trans (by unfold k; omega)
  constructor
  · have hh := quadratic_deficit G hc ht v hb
    change (rim G v).card ≤ 16*d + k^2 + 16*k at hh
    omega
  · have hrr : r = ((rim G v).card : ℝ) := by unfold r; congr 1; omega
    rw [hrr]
    exact log_bound G hc ht v hb

/-- No tuning parameter remains. For r vertices beyond the closed star,
the spare independence budget must dominate a logarithm of r/(d+√r). -/
theorem optimized {d k r : ℝ} (hd : 0 ≤ d) (hk : 0 ≤ k) (hr : 0 ≤ r)
    (bound : ∀ h : ℕ, 0 < h → √r * (log (√r / h) - 1) ≤ k + d / h) :
    √r * (log (r / (d+√r)) - 2) ≤ k := by
  rcases hr.eq_or_lt with he|hr
  · subst r; simpa using hk
  let h := ⌊d / √r⌋₊+1
  have hh : 0 < h := Nat.succ_pos _
  have hh' : (0:ℝ) < h := by exact_mod_cast hh
  have hs : 0 < √r := sqrt_pos.2 hr
  have hl : d / (h:ℝ) ≤ √r := by
    have hu : d/√r < (h:ℝ) := by simpa [h] using Nat.lt_floor_add_one (d/√r)
    rw [div_le_iff₀ hh', mul_comm]
    exact ((div_lt_iff₀ hs).mp hu).le
  have hu : (h:ℝ) ≤ d/√r + 1 := by
    unfold h; push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hq : r / (d+√r) ≤ √r / h := by
    rw [div_le_div_iff₀ (by positivity) hh']
    calc
      _ ≤ r * (d / √r + 1) := by gcongr
      _ = √r * (d+√r) := by
        rw [mul_add,mul_one,mul_add,Real.mul_self_sqrt hr.le]
        congr 1
        rw [← mul_div_assoc,div_eq_iff hs.ne']
        calc
          _ = √r * √r * d := by rw [Real.mul_self_sqrt hr.le]
          _ = _ := by ring
  have he := mul_le_mul_of_nonneg_left (log_le_log (by positivity) hq) hs.le
  linarith [bound h hh]

end
end StarRamsey

namespace OMA.R_Erdos159_erdos_159_R2_H2_R2

open SimpleGraph StarRamsey
open scoped Classical

/-- Arrays with no two anticomplete sets of size at least s^(3/2). -/
def H1 : Prop :=
  ∃ δ A : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n s : ℕ) (H : SimpleGraph (Fin s × Fin s)), 1 ≤ n → 1 ≤ s →
      ¬ (cycleGraph 4).IsContained H → H.CliqueFree 3 →
      (∀ a b : Fin s × Fin s, a.1 = b.1 → ¬H.Adj a b) →
      (∀ a b c : Fin s × Fin s, b.1 = c.1 → H.Adj a b → H.Adj a c → b = c) →
      (∀ I : Finset (Fin s × Fin s), H.IsIndepSet (I : Set (Fin s × Fin s)) → I.card ≤ n) →
      ¬ (∃ P Q : Finset (Fin s × Fin s), Disjoint P Q ∧ s^3 ≤ P.card^2 ∧
        s^3 ≤ Q.card^2 ∧ ∀ x ∈ P, ∀ y ∈ Q, ¬H.Adj x y) →
      (s : ℝ) ≤ A * (n : ℝ) ^ (1-δ)

/-- Arrays with a large balanced bipartite hole. -/
def H2 : Prop :=
  ∃ δ A : ℝ, 0 < δ ∧ δ ≤ 1 ∧ 1 ≤ A ∧
    ∀ (n s : ℕ) (H : SimpleGraph (Fin s × Fin s)), 1 ≤ n → 1 ≤ s →
      ¬ (cycleGraph 4).IsContained H → H.CliqueFree 3 →
      (∀ a b : Fin s × Fin s, a.1 = b.1 → ¬H.Adj a b) →
      (∀ a b c : Fin s × Fin s, b.1 = c.1 → H.Adj a b → H.Adj a c → b = c) →
      (∀ I : Finset (Fin s × Fin s), H.IsIndepSet (I : Set (Fin s × Fin s)) → I.card ≤ n) →
      (∃ P Q : Finset (Fin s × Fin s), Disjoint P Q ∧ s^3 ≤ P.card^2 ∧
        s^3 ≤ Q.card^2 ∧ ∀ x ∈ P, ∀ y ∈ Q, ¬H.Adj x y) →
      (s : ℝ) ≤ A * (n : ℝ) ^ (1-δ)

theorem main : H1 → H2 → OMA.R_Erdos159_erdos_159_R2.H2 := by
  rintro ⟨e,A,he,he',ha,hex⟩ ⟨f,B,hf,hf',hb,hbx⟩
  let δ := min e f
  let L := max A B
  have hd : 0 < δ := lt_min he hf
  have hd' : δ ≤ 1 := (min_le_left _ _).trans he'
  have hl : 1 ≤ L := ha.trans (le_max_left _ _)
  refine ⟨δ,L+2,hd,by linarith,?_⟩
  intro n m G hn hc ht hi _
  have hx : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hx0 : (0:ℝ) < n := by linarith
  let x := (n:ℝ) ^ (1-δ)
  have hx1 : 1 ≤ x := Real.one_le_rpow hx (by linarith)
  let s := ⌊L*x⌋₊+1
  have hl0 : 0 < L := by linarith
  have hfloor : (s:ℝ) ≤ L*x+1 := by
    unfold s; push_cast
    exact add_le_add_left (Nat.floor_le (by positivity)) _
  have hs : L*x < (s:ℝ) := by simpa [s] using Nat.lt_floor_add_one (L*x)
  have hm : m ≤ n*(s+1) := by
    by_contra! h
    obtain ⟨H,hc',ht',hr,hm,hu⟩ := obstruction G hc ht hi h
    have hs' : 1 ≤ s := Nat.succ_pos _
    by_cases hh : (∃ P Q : Finset (Fin s × Fin s), Disjoint P Q ∧ s^3 ≤ P.card^2 ∧
        s^3 ≤ Q.card^2 ∧ ∀ x ∈ P, ∀ y ∈ Q, ¬H.Adj x y)
    · have hq := hbx n s H hn hs' hc' ht' hr hm hu hh
      exact hs.not_ge (hq.trans (mul_le_mul (le_max_right _ _)
        (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_right e f) _))
        (by positivity) (by linarith)))
    · have hq := hex n s H hn hs' hc' ht' hr hm hu hh
      exact hs.not_ge (hq.trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_le hx (sub_le_sub_left (min_le_left e f) _))
        (by positivity) (by linarith)))
  have heq : (n:ℝ) ^ (2-δ) = n*x := by
    unfold x
    rw [show 2-δ = 1+(1-δ) by ring, Real.rpow_add hx0,Real.rpow_one]
  rw [heq]
  calc
    _ ≤ (n:ℝ)*(s+1 : ℝ) := by exact_mod_cast hm
    _ ≤ (n:ℝ)*((L+2)*x) := mul_le_mul_of_nonneg_left (by linarith) hx0.le
    _ = _ := by ring

end OMA.R_Erdos159_erdos_159_R2_H2_R2
