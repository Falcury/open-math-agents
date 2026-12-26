import OMAReductions.R_wpc_lang_trotter_conjecture_R2
import Mathlib

-- Reduction wpc-lang-trotter-conjecture.R2.H3.R1 of step wpc-lang-trotter-conjecture.R2.H3
-- Credit: @Falcury

/-
One-sided moment criteria for the horizontal estimate.
For a fixed level and grid endpoint T, write g(u) for the weighted
count and d for the finite-level coefficient. A lower bound on ∫u g(u)
and an upper bound on ∫g(u)² imply an upper bound on ∫(g(u)−du)².
The loss in passing to the mean is a square root. No upper estimate
on the first moment or lower estimate on the second is required.
The lower bound need only hold at cofinally many levels, while the
upper bound is requested at all sufficiently large levels.
Both number-theoretic estimates remain hypotheses.

All analytic inequalities are proved for arbitrary functions.
The interval integrability of powers of the weighted count uses the
finite range of the integer cutoff, without assumptions on ncard.
-/

namespace OMA.R_wpc_lang_trotter_conjecture_R2_H3_R1
open OMA.S_wpc_lang_trotter_conjecture
open Filter MeasureTheory

lemma cutoff_integrable (f : ℕ → ℝ) (t : ℝ) (ht : 0 ≤ t) :
    IntervalIntegrable (fun u : ℝ => f ⌊(max u 1)^2⌋₊) volume 0 t := by
  let m := ⌊(max t 1)^2⌋₊
  let b := ∑ k ∈ Finset.range (m+1), ‖f k‖
  have hf : Measurable f := measurable_of_countable f
  have hmeas : Measurable (fun u : ℝ => f ⌊(max u 1)^2⌋₊) :=
    hf.comp (show Measurable (fun u : ℝ => (max u 1)^2) by fun_prop).nat_floor
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le ht]
  apply IntegrableOn.of_bound measure_Icc_lt_top hmeas.aestronglyMeasurable b
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Icc (a := 0) (b := t))] with u hu
  have hle : ⌊(max u 1)^2⌋₊ ≤ m := Nat.floor_mono
    (pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _)) (max_le_max hu.2 le_rfl) 2)
  exact Finset.single_le_sum (f := fun k => ‖f k‖) (fun _ _ => norm_nonneg _)
    (Finset.mem_range.mpr (Nat.lt_succ_of_le hle))

lemma moment_integrable {α : Type} (S : Set α) (size : α → ℕ) (t : ℝ) (ht : 0 ≤ t) (k : ℕ) :
    IntervalIntegrable (fun u : ℝ =>
      (({v ∈ S | (size v : ℝ) ≤ (max u 1)^2}.ncard : ℝ) * Real.log ((max u 1)^2))^k)
      volume 0 t := by
  let f := fun m : ℕ => ({v ∈ S | size v ≤ m}.ncard : ℝ)^k
  have hlog : Continuous (fun u : ℝ => Real.log ((max u 1)^2)) := by
    refine Continuous.log (by fun_prop) ?_
    intro u
    exact pow_ne_zero _ (ne_of_gt (lt_of_lt_of_le zero_lt_one (le_max_right u _)))
  have eq : ∀ u : ℝ, {v ∈ S | (size v : ℝ) ≤ (max u 1)^2} =
      {v ∈ S | size v ≤ ⌊(max u 1)^2⌋₊} := by
    intro u
    ext v
    simp only [Set.mem_ofPred_eq,Nat.le_floor_iff (sq_nonneg (max u 1))]
  simp_rw [eq,mul_pow]
  exact (cutoff_integrable f t ht).mul_continuousOn (hlog.pow k).continuousOn

set_option maxHeartbeats 1500000 in
lemma square_test (g : ℝ → ℝ) (t d c : ℝ) (ht : 0 ≤ t)
    (hg : IntervalIntegrable g volume 0 t)
    (h2 : IntervalIntegrable (fun u => g u ^ 2) volume 0 t) :
    0 ≤ (∫ u in (0:ℝ)..t, g u ^ 2) - 2*d*(∫ u in (0:ℝ)..t, u*g u) + d^2*t^3/3 +
        2*c*((∫ u in (0:ℝ)..t, g u) - d*t^2/2) + c^2*t := by
  have h1 : IntervalIntegrable (fun u : ℝ => u) volume 0 t :=
    continuous_id.intervalIntegrable _ _
  have hx : IntervalIntegrable (fun u : ℝ => u^2) volume 0 t :=
    (continuous_id.pow 2).intervalIntegrable _ _
  have hxg : IntervalIntegrable (fun u : ℝ => u*g u) volume 0 t :=
    hg.continuousOn_mul continuousOn_id
  have hA := h2.sub (hxg.const_mul (2*d))
  have hB := hA.add (hx.const_mul (d^2))
  have hD := hg.sub (h1.const_mul d)
  have hF := hB.add (hD.const_mul (2*c))
  have h : 0 ≤ ∫ u in (0:ℝ)..t, (g u ^ 2 - 2*d*(u*g u) + d^2*u^2 +
      2*c*(g u - d*u) + c^2) := by
    refine intervalIntegral.integral_nonneg_of_forall ht (fun u => ?_)
    nlinarith only [sq_nonneg (g u - d*u + c)]
  rw [intervalIntegral.integral_add hF intervalIntegrable_const,
    intervalIntegral.integral_add hB (hD.const_mul _),
    intervalIntegral.integral_add hA (hx.const_mul _),
    intervalIntegral.integral_sub h2 (hxg.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub hg (h1.const_mul _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const,
    integral_pow,integral_id] at h
  norm_num at h
  linarith only [h]

lemma mean_square (g : ℝ → ℝ) (t d : ℝ) (ht : 0 < t)
    (hg : IntervalIntegrable g volume 0 t)
    (h2 : IntervalIntegrable (fun u => g u ^ 2) volume 0 t) :
    ((∫ u in (0:ℝ)..t, g u) - d*t^2/2)^2 ≤
      t * ((∫ u in (0:ℝ)..t, g u ^ 2) - 2*d*(∫ u in (0:ℝ)..t, u*g u) + d^2*t^3/3) := by
  have h := square_test g t d (-((∫ u in (0:ℝ)..t, g u) - d*t^2/2)/t) ht.le hg h2
  field_simp at h
  nlinarith only [h]

lemma from_moments (g : ℝ → ℝ) (t d ε : ℝ) (ht : 0 < t) (hd : 0 ≤ d) (he : 0 ≤ ε)
    (hg : IntervalIntegrable g volume 0 t)
    (h2 : IntervalIntegrable (fun u => g u ^ 2) volume 0 t)
    (lo : (1-ε^2)*d*t^3 ≤ 3*(∫ u in (0:ℝ)..t, u*g u))
    (hi : 3*(∫ u in (0:ℝ)..t, g u ^ 2) ≤ (1+ε^2)*d^2*t^3) :
    let z := 2*(∫ u in (0:ℝ)..t, g u)/t^2
    (1-2*ε)*d ≤ z ∧ z ≤ (1+2*ε)*d := by
  have hvar : (∫ u in (0:ℝ)..t, g u ^ 2) - 2*d*(∫ u in (0:ℝ)..t, u*g u) + d^2*t^3/3
      ≤ ε^2*d^2*t^3 := by
    linarith only [mul_le_mul_of_nonneg_left lo hd,hi]
  have hs : ((∫ u in (0:ℝ)..t, g u) - d*t^2/2)^2 ≤ (ε*d*t^2)^2 := calc
    _ ≤ _ := mean_square g t d ht hg h2
    _ ≤ t*(ε^2*d^2*t^3) := mul_le_mul_of_nonneg_left hvar ht.le
    _ = _ := by ring
  have ha := abs_le.mp (show |(∫ u in (0:ℝ)..t, g u) - d*t^2/2| ≤ ε*d*t^2 by
    apply le_of_sq_le_sq _ (by positivity)
    rwa [sq_abs])
  dsimp only
  rw [le_div_iff₀ (by positivity),div_le_iff₀ (by positivity)]
  constructor <;> linarith only [ha.1,ha.2]

/-- A lower bound for the count weighted by u on cofinally many grids. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, ∃ᶠ n : ℕ in atTop, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      (∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)) →
      ∀ᶠ i : ℕ in atTop,
        let d := (2 / Real.pi) * traceDensity c r
        let t := (1 + 1 / (n:ℝ))^i
        let g := fun u : ℝ =>
          ({v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ (max u 1)^2}.ncard : ℝ) *
            Real.log ((max u 1)^2)
        (1 - (1/(n:ℝ))^2)*d*t^3 ≤ 3*(∫ u in (0:ℝ)..t, u*g u)

/-- An upper bound for the second moment on all sufficiently fine grids. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmInvariants →
    ∀ r : ℤ, ∀ᶠ n : ℕ in atTop, ∀ c : torsion E n.factorial ≃+ (Fin 2 → ZMod n.factorial),
      (∃ M ∈ galoisImage c, M.trace = (r : ZMod n.factorial)) →
      ∀ᶠ i : ℕ in atTop,
        let d := (2 / Real.pi) * traceDensity c r
        let t := (1 + 1 / (n:ℝ))^i
        let g := fun u : ℝ =>
          ({v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ (max u 1)^2}.ncard : ℝ) *
            Real.log ((max u 1)^2)
        3*(∫ u in (0:ℝ)..t, g u ^ 2) ≤ (1 + (1/(n:ℝ))^2)*d^2*t^3

theorem main : H1 → H2 → OMA.R_wpc_lang_trotter_conjecture_R2.H3 := by
  intro lower upper E _ hj r
  refine ((lower E hj r).and_eventually (upper E hj r)).mono ?_
  intro n hn c hc
  filter_upwards [hn.1 c hc,hn.2 c hc] with i hl hu
  let d := (2 / Real.pi) * traceDensity c r
  let t := (1 + 1 / (n:ℝ))^i
  let g := fun u : ℝ =>
    ({v ∈ goodPlacesWithTrace E r | (residueSize v : ℝ) ≤ (max u 1)^2}.ncard : ℝ) *
      Real.log ((max u 1)^2)
  have ht : 0 < t := by unfold t; positivity
  have hd : 0 ≤ d := by
    unfold d traceDensity
    dsimp only
    positivity
  have hg : IntervalIntegrable g volume 0 t := by
    simpa only [pow_one] using moment_integrable (goodPlacesWithTrace E r) residueSize t ht.le 1
  have h := from_moments g t d (1/(n:ℝ)) ht hd (by positivity) hg
    (moment_integrable (goodPlacesWithTrace E r) residueSize t ht.le 2) hl hu
  rw [show (2:ℝ)*(1/(n:ℝ)) = 2/(n:ℝ) by ring] at h
  exact h

end OMA.R_wpc_lang_trotter_conjecture_R2_H3_R1
