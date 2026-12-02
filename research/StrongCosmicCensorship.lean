import Mathlib

/-!
Coordinate regularity for Christodoulou's strong cosmic censorship formulation.
See LeFloch–Mardare, https://arxiv.org/abs/0712.0122 and
https://web.math.princeton.edu/~dafermos/research/structure-of-singularities/strong-cosmic-censorship.html .
-/
noncomputable section
namespace CensorshipChart
open MeasureTheory Set Filter
open scoped Matrix Topology Manifold ContDiff

abbrev Idx := Fin 4
abbrev Coord := Idx → ℝ
abbrev Coeff := Matrix Idx Idx ℝ

def minkowski : Coeff := Matrix.diagonal (fun i => if i = 0 then -1 else 1)

/-- Inertia consisting of one negative and three positive directions. -/
def LorentzSignature (g : Coeff) : Prop :=
  ∃ A : Coeff, IsUnit A.det ∧ g = A.transpose * minkowski * A

/-- The derivative acts on smooth test functions of compact support inside the chart. -/
def WeakPartialOn (U : Set Coord) (f df : Coord → ℝ) (i : Idx) : Prop :=
  LocallyIntegrableOn f U ∧ LocallyIntegrableOn df U ∧
  ∀ φ : Coord → ℝ, ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ U →
    IntegrableOn (fun x => f x * fderiv ℝ φ x (Pi.single i 1)) U ∧
    IntegrableOn (fun x => df x * φ x) U ∧
    (∫ x in U, f x * fderiv ℝ φ x (Pi.single i 1)) = -(∫ x in U, df x * φ x)

/-- The locally integrable weak derivative is unique almost everywhere on an open chart. -/
theorem weak_partial_unique {U : Set Coord} (hU : IsOpen U) {f d₁ d₂ : Coord → ℝ} {i : Idx}
    (h₁ : WeakPartialOn U f d₁ i) (h₂ : WeakPartialOn U f d₂ i) :
    ∀ᵐ x ∂(volume : Measure Coord), x ∈ U → d₁ x = d₂ x := by
  have zero := hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero (h₁.2.1.sub h₂.2.1) (by
    intro φ hφ hc hs
    obtain ⟨_, hi, he⟩ := h₁.2.2 φ hφ hc hs
    obtain ⟨_, hj, hf⟩ := h₂.2.2 φ hφ hc hs
    have eq := neg_injective (he.symm.trans hf)
    let F : Coord → ℝ := fun x => (d₁ x - d₂ x) * φ x
    have vanish : ∀ x ∉ U, F x = 0 := by
      intro x hx
      simp [F, image_eq_zero_of_notMem_tsupport (fun h => hx (hs h))]
    have reduce : (∫ x, F x) = ∫ x in U, F x :=
      (setIntegral_eq_integral_of_forall_compl_eq_zero vanish).symm
    change (∫ x, φ x • (d₁ x - d₂ x)) = 0
    simp only [smul_eq_mul, mul_comm (φ _) _]
    change (∫ x, F x) = 0
    rw [reduce]
    simp only [F, sub_mul, integral_sub hi hj, eq, sub_self])
  filter_upwards [zero] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

/-- Every point has a neighborhood on which the coordinate function belongs to L². -/
def LocallyL2 (U : Set Coord) (f : Coord → ℝ) : Prop :=
  ∀ x ∈ U, ∃ V ∈ 𝓝 x, MemLp f 2 (volume.restrict (V ∩ U))

/-- The coordinate Levi-Civita formula evaluated using weak metric derivatives. -/
def christoffel (g : Coord → Coeff) (dg : Idx → Idx → Idx → Coord → ℝ)
    (a i j : Idx) (x : Coord) : ℝ :=
  (∑ b, (g x)⁻¹ a b * (dg i j b x + dg j i b x - dg b i j x)) / 2

/-- Choosing different representatives of the weak derivatives gives the same
Christoffel symbols almost everywhere in the chart. -/
theorem christoffel_ae_unique {U : Set Coord} (hU : IsOpen U) (g : Coord → Coeff)
    {d₁ d₂ : Idx → Idx → Idx → Coord → ℝ}
    (h₁ : ∀ i j k, WeakPartialOn U (fun x => g x j k) (d₁ i j k) i)
    (h₂ : ∀ i j k, WeakPartialOn U (fun x => g x j k) (d₂ i j k) i) :
    ∀ᵐ x ∂(volume : Measure Coord), x ∈ U →
      ∀ a i j, christoffel g d₁ a i j x = christoffel g d₂ a i j x := by
  have hd : ∀ᵐ x ∂(volume : Measure Coord), ∀ i j k, x ∈ U → d₁ i j k x = d₂ i j k x := by
    exact ae_all_iff.2 (fun i => ae_all_iff.2 (fun j => ae_all_iff.2
      (fun k => weak_partial_unique hU (h₁ i j k) (h₂ i j k))))
  filter_upwards [hd] with x hx hmem a i j
  simp only [christoffel, fun i j k => hx i j k hmem]

def RegularChart (U : Set Coord) (g : Coord → Coeff) : Prop :=
  IsOpen U ∧ ContinuousOn g U ∧ (∀ x ∈ U, LorentzSignature (g x)) ∧
  ∃ dg : Idx → Idx → Idx → Coord → ℝ,
    (∀ i j k, WeakPartialOn U (fun x => g x j k) (dg i j k) i) ∧
    ∀ a i j, LocallyL2 U (christoffel g dg a i j)

theorem constant_weak_partial (c : ℝ) (i : Idx) :
    WeakPartialOn univ (fun _ => c) (fun _ => 0) i := by
  refine ⟨locallyIntegrableOn_const c, locallyIntegrableOn_const 0, ?_⟩
  intro φ hφ hc _
  let v : Coord := Pi.single i 1
  have hd : Continuous (fun x => fderiv ℝ φ x v) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have ihd : Integrable (fun x => fderiv ℝ φ x v) :=
    hd.integrable_of_hasCompactSupport (hc.fderiv_apply ℝ v)
  have ihφ : Integrable φ := hφ.continuous.integrable_of_hasCompactSupport hc
  refine ⟨(ihd.const_mul c).integrableOn, by simp [IntegrableOn], ?_⟩
  have ibp := integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable
    (μ := volume) (f := fun _ : Coord => c) (g := φ) (v := v)
    (by simp) (ihd.const_mul c) (ihφ.const_mul c)
    (fun _ _ => differentiableAt_const _) (fun _ _ => (hφ.differentiable (by simp)).differentiableAt)
  simpa [v] using ibp

/-- Flat spacetime satisfies the extension regularity condition in its global chart. -/
theorem flat_regular : RegularChart univ (fun _ => minkowski) := by
  refine ⟨isOpen_univ, continuousOn_const, fun _ _ => ⟨1, by simp, by simp⟩, ?_⟩
  refine ⟨fun _ _ _ _ => 0, fun i j k => constant_weak_partial (minkowski j k) i, ?_⟩
  intro a i j x _
  refine ⟨univ, univ_mem, ?_⟩
  have hz : christoffel (fun _ => minkowski) (fun _ _ _ _ => 0) a i j = fun _ => 0 := by
    funext y
    simp [christoffel]
  rw [hz]
  exact MemLp.zero'

/-- Column j of the Jacobian is the directional derivative along coordinate axis j. -/
def jacobian (f : Coord → Coord) (x : Coord) : Coeff :=
  fun i j => fderiv ℝ f x (Pi.single j 1) i

def pullback (g A : Coeff) : Coeff := A.transpose * g * A

theorem signature_pullback {g A : Coeff} (hg : LorentzSignature g) (hA : IsUnit A.det) :
    LorentzSignature (pullback g A) := by
  obtain ⟨B,hB,rfl⟩ := hg
  exact ⟨B*A, by simpa [Matrix.det_mul] using hB.mul hA,
    by simp [pullback, Matrix.transpose_mul, Matrix.mul_assoc]⟩

/-- Coordinate tensors on a smooth four-manifold, with the overlap pullback law. -/
structure Metric (M : Type*) [TopologicalSpace M] [ChartedSpace Coord M] where
  components : OpenPartialHomeomorph M Coord → Coord → Coeff
  overlap : ∀ e ∈ atlas Coord M, ∀ e' ∈ atlas Coord M, ∀ p ∈ e.source, p ∈ e'.source →
    components e (e p) =
      pullback (components e' (e' p)) (jacobian (fun x => e' (e.symm x)) (e p))

/-- The extension regularity condition in every chart of the smooth atlas. -/
def Metric.Regular {M : Type*} [TopologicalSpace M] [ChartedSpace Coord M]
    (g : Metric M) : Prop :=
  ∀ e ∈ atlas Coord M, RegularChart e.target (g.components e)

/-- A proper isometric extension into a connected four-manifold of Christodoulou regularity. -/
def IsRegularExtension {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
    [ChartedSpace Coord M] [ChartedSpace Coord N] [T2Space M] [T2Space N]
    [SecondCountableTopology M] [SecondCountableTopology N] [ConnectedSpace M] [ConnectedSpace N]
    [IsManifold 𝓘(ℝ, Coord) ∞ M] [IsManifold 𝓘(ℝ, Coord) ∞ N]
    (g : Metric M) (h : Metric N) (ι : M → N) : Prop :=
  h.Regular ∧ Topology.IsOpenEmbedding ι ∧ ¬ Function.Surjective ι ∧
  ContMDiff 𝓘(ℝ, Coord) 𝓘(ℝ, Coord) ∞ ι ∧
  ∀ e ∈ atlas Coord M, ∀ e' ∈ atlas Coord N, ∀ p ∈ e.source, ι p ∈ e'.source →
    g.components e (e p) =
      pullback (h.components e' (e' (ι p))) (jacobian (fun x => e' (ι (e.symm x))) (e p))

/-- Ordinary coordinate partials on an open chart of a smooth spacetime. -/
def coordinatePartial (i : Idx) (f : Coord → ℝ) (x : Coord) : ℝ :=
  fderiv ℝ f x (Pi.single i 1)

def metricDerivative (g : Coord → Coeff) (i j k : Idx) : Coord → ℝ :=
  coordinatePartial i (fun x => g x j k)

def smoothChristoffel (g : Coord → Coeff) := christoffel g (metricDerivative g)

/-- Ricci curvature in smooth coordinates, with zero cosmological constant. -/
def ricci (g : Coord → Coeff) (i j : Idx) (x : Coord) : ℝ :=
  ∑ a, (coordinatePartial a (smoothChristoffel g a i j) x -
    coordinatePartial j (smoothChristoffel g a i a) x +
    ∑ b, (smoothChristoffel g a a b x * smoothChristoffel g b i j x -
          smoothChristoffel g a j b x * smoothChristoffel g b i a x))

def Metric.Vacuum {M : Type*} [TopologicalSpace M] [ChartedSpace Coord M]
    (g : Metric M) : Prop :=
  ∀ e ∈ atlas Coord M, (∀ i j, ContDiffOn ℝ ∞ (fun x => g.components e x i j) e.target) ∧
    ∀ x ∈ e.target, LorentzSignature (g.components e x) ∧
      ∀ i j, ricci (g.components e) i j x = 0

/-- The constant Minkowski metric satisfies all sixteen coordinate vacuum equations. -/
theorem flat_ricci (i j : Idx) (x : Coord) : ricci (fun _ => minkowski) i j x = 0 := by
  have hz (a b c : Idx) : smoothChristoffel (fun _ => minkowski) a b c = fun _ => 0 := by
    funext y
    simp [smoothChristoffel, christoffel, metricDerivative, coordinatePartial]
  simp [ricci, hz, coordinatePartial]

end CensorshipChart
#print axioms CensorshipChart.flat_regular
#print axioms CensorshipChart.flat_ricci
#print axioms CensorshipChart.signature_pullback

#print axioms CensorshipChart.weak_partial_unique

#print axioms CensorshipChart.christoffel_ae_unique
