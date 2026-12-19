import OMAReductions.R_mo_199606_R1

-- Reduction mo-199606.R1.H2.R1 of step mo-199606.R1.H2
-- Credit: @Falcury

namespace OMA.R_mo_199606_R1_H2_R1

open MvPolynomial
open OMA.S_mo_199606 (zeroSet projImage)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07bdf2e553413c7e5d7d3a51d80f0886a5b523d5/reductions/mo-199606.R1.lean#L72-L86 (via LTS Wiki)
private theorem homogeneous_eval_smul {n d : ℕ} {f : MvPolynomial (Fin n) ℂ}
    (hf : f.IsHomogeneous d) (a : ℂ) (v : Fin n → ℂ) :
    eval (a • v) f = a ^ d * eval v f := by
  rw [eval_eq, eval_eq, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro m hm
  have hd : m.degree = d := by
    rw [Finsupp.degree_eq_weight_one]
    exact hf (mem_support_iff.mp hm)
  calc
    _ = f.coeff m * ((∏ i ∈ m.support, a ^ m i) * ∏ i ∈ m.support, v i ^ m i) := by
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib]
    _ = _ := by
      rw [Finset.prod_pow_eq_pow_sum, ← Finsupp.degree_apply, hd]
      ring

/-- Restrict to the affine complements. We do not pass to lines here. -/
private theorem restrictToCompl {X : Type} [TopologicalSpace X] {A B : Set X}
    (h : X ≃ₜ X) (hh : h '' A = B) :
    ∃ e : ↥Aᶜ ≃ₜ ↥Bᶜ, ∀ x, (e x).val = h x.val := by
  subst B
  have fw (x : ↥Aᶜ) : h x ∈ (h '' A)ᶜ := by
    rintro ⟨y, hy, he⟩
    exact x.property (h.injective he ▸ hy)
  have bw (y : ↥(h '' A)ᶜ) : h.symm y ∈ Aᶜ :=
    fun hy => y.2 ⟨_, hy, h.apply_symm_apply _⟩
  let e : ↥Aᶜ ≃ₜ ↥(h '' A)ᶜ := {
    toFun := fun x => ⟨h x, fw x⟩
    invFun := fun y => ⟨h.symm y, bw y⟩
    left_inv := fun _ => Subtype.ext (h.symm_apply_apply _)
    right_inv := fun _ => Subtype.ext (h.apply_symm_apply _)
    continuous_toFun := (h.continuous.comp continuous_subtype_val).subtype_mk fw
    continuous_invFun := (h.symm.continuous.comp continuous_subtype_val).subtype_mk bw }
  exact ⟨e, fun _ => rfl⟩

/-- Scalar orbits written in arbitrary homeomorphic coordinates. -/
private theorem orbit {n d : ℕ} {f : MvPolynomial (Fin n) ℂ} (hf : f.IsHomogeneous d)
    {Z : Type} [TopologicalSpace Z] (e : Z ≃ₜ ↥(zeroSet f)ᶜ) (x : Z) :
    ∃ u : C(ℂˣ, Z), u 1 = x ∧ ∀ z, (e (u z)).val = (z : ℂ) • (e x).val := by
  have hn (z : ℂˣ) : (z : ℂ) • (e x).val ∈ (zeroSet f)ᶜ := by
    change eval _ f ≠ 0
    rw [homogeneous_eval_smul hf]
    exact mul_ne_zero (pow_ne_zero _ z.ne_zero) (e x).property
  let v : C(ℂˣ, ↥(zeroSet f)ᶜ) :=
    ⟨fun z => ⟨_, hn z⟩, (Units.continuous_val.smul continuous_const).subtype_mk _⟩
  refine ⟨⟨fun z => e.symm (v z), e.symm.continuous.comp v.continuous⟩, ?_, ?_⟩
  · change e.symm (v 1) = x
    have hv : v 1 = e x := Subtype.ext (one_smul ℂ _)
    rw [hv, e.symm_apply_apply]
  · intro z
    change (e (e.symm (v z))).val = _
    rw [e.apply_symm_apply]
    rfl

/-- Compare the two quotients after changing the marking on G. -/
private theorem descend {G A B : Type} [Group G] [Group A] [Group B]
    (φ : G →* A) (ψ : G →* B) (hφ : Function.Surjective φ) (hψ : Function.Surjective ψ)
    (α : G ≃* G) (h : ∀ a, a ∈ φ.ker ↔ α a ∈ ψ.ker) :
    Nonempty (A ≃* B) := by
  let χ := ψ.comp α.toMonoidHom
  have hc : Function.Surjective χ := hψ.comp α.surjective
  have he : φ.ker = χ.ker := Subgroup.ext h
  exact ⟨(QuotientGroup.quotientKerEquivOfSurjective φ hφ).symm.trans
    ((QuotientGroup.quotientMulEquivOfEq he).trans
      (QuotientGroup.quotientKerEquivOfSurjective χ hc))⟩

/-- The expected exactness for one scalar bundle. The space Z permits a
change of coordinates on the total space. The image of π₁(ℂˣ) should
be the kernel of the surjection to the projective complement group. -/
def H1 : Prop := ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ), Irreducible f →
    (∃ d, f.IsHomogeneous d) →
    ∀ (Z : Type) [TopologicalSpace Z] (e : Z ≃ₜ ↥(zeroSet f)ᶜ) (x : Z)
      (u : C(ℂˣ, Z)) (hu : u 1 = x),
      (∀ z, (e (u z)).val = (z : ℂ) • (e x).val) →
      ∃ (y : ↥(projImage (zeroSet f))ᶜ)
        (φ : FundamentalGroup Z x →* FundamentalGroup ↥(projImage (zeroSet f))ᶜ y),
        Function.Surjective φ ∧ φ.ker = (FundamentalGroup.mapOfEq u hu).range

/-- The paired problem lives entirely on the affine complement of f.
The scalar orbit u and the pullback v of the other scalar orbit should
give subgroups in the same automorphism orbit. No pointwise commutation
of h with scalar multiplication is required. -/
def H2 : Prop := ∀ (n : ℕ) (f g : MvPolynomial (Fin n) ℂ),
    Irreducible f → Irreducible g →
    (∃ d, f.IsHomogeneous d) → (∃ d, g.IsHomogeneous d) →
    ∀ h : (Fin n → ℂ) ≃ₜ (Fin n → ℂ), h '' zeroSet f = zeroSet g → h 0 = 0 →
    (¬ ∃ L : (Fin n → ℂ) ≃ₗ[ℂ] (Fin n → ℂ), L '' zeroSet f = zeroSet g) →
    ∀ (x : ↥(zeroSet f)ᶜ) (u v : C(ℂˣ, ↥(zeroSet f)ᶜ)) (hu : u 1 = x) (hv : v 1 = x),
      (∀ z, (u z).val = (z : ℂ) • x.val) →
      (∀ z, h (v z).val = (z : ℂ) • h x.val) →
      ∃ α : FundamentalGroup ↥(zeroSet f)ᶜ x ≃* FundamentalGroup ↥(zeroSet f)ᶜ x,
        ∀ a, a ∈ (FundamentalGroup.mapOfEq u hu).range ↔
          α a ∈ (FundamentalGroup.mapOfEq v hv).range

theorem main : H1 → H2 → OMA.R_mo_199606_R1.H2 := by
  intro exactness paired n f g fi gi hf hg hh hL
  obtain ⟨h, him, h0⟩ := hh
  obtain ⟨d, hd⟩ := hf
  obtain ⟨d', hd'⟩ := hg
  have hex : ∃ w, eval w f ≠ 0 := by
    by_contra! hzero
    exact fi.ne_zero (hd.eq_zero_of_forall_eval_eq_zero hzero)
  obtain ⟨w, hw⟩ := hex
  let x : ↥(zeroSet f)ᶜ := ⟨w, hw⟩
  let idX := Homeomorph.refl ↥(zeroSet f)ᶜ
  obtain ⟨e, he⟩ := restrictToCompl h him
  obtain ⟨u, hu, hsu⟩ := orbit hd idX x
  obtain ⟨v, hv, hsv⟩ := orbit hd' e x
  obtain ⟨a, φ, hφ, kφ⟩ := exactness n f fi ⟨_, hd⟩ _ idX x u hu hsu
  obtain ⟨b, ψ, hψ, kψ⟩ := exactness n g gi ⟨_, hd'⟩ _ e x v hv hsv
  obtain ⟨α, hα⟩ := paired n f g fi gi ⟨_, hd⟩ ⟨_, hd'⟩ h him h0 hL x u v hu hv hsu
    (by intro z; simpa only [he] using hsv z)
  refine ⟨a, b, descend φ ψ hφ hψ α ?_⟩
  rw [kφ, kψ]
  exact hα

end OMA.R_mo_199606_R1_H2_R1
