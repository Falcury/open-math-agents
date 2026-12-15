import OMAReductions.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3

-- Reduction SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3.H3.R1 of step SpectralSetProduct.isSpectral_right_of_product_of_convexBody.R3.H3
-- Credit: @Falcury

namespace OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H3_R1

open MeasureTheory SpectralSetProduct
open scoped InnerProductSpace

/-- Partial integration against the conjugate of the character at t.
The range is dense since tensors with that left character give every
right-side function after rescaling by the volume of A. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
    Bornology.IsBounded A → MeasurableSet A → Bornology.IsBounded B → MeasurableSet B →
    0 < volume (productSet A B) →
    ∀ hP : volume (productSet A B) ≠ ⊤,
    0 < volume B ∧ ∃ hB : volume B ≠ ⊤,
      ∀ t : Fin n → ℝ,
      ∃ T : Lp ℂ 2 (volume.restrict (productSet A B)) →L[ℂ] Lp ℂ 2 (volume.restrict B),
        DenseRange T ∧ ∀ ξ : Fin (n+m) → ℝ,
          T ((exponentialCharacter_memLp hP ξ).toLp (exponentialCharacter ξ)) =
          (∫ x in A, exponentialCharacter ((fun i => ξ (Fin.castAdd m i)) - t) x) •
            ((exponentialCharacter_memLp hB (fun j => ξ (Fin.natAdd n j))).toLp
              (exponentialCharacter (fun j => ξ (Fin.natAdd n j))))

/-- Factorisation of the inner product of two product characters. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (A : Set (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
    Bornology.IsBounded A → MeasurableSet A → Bornology.IsBounded B → MeasurableSet B →
    ∀ (hP : volume (productSet A B) ≠ ⊤) (hB : volume B ≠ ⊤) (ξ η : Fin (n+m) → ℝ),
    let p := fun u => (exponentialCharacter_memLp hP u).toLp (exponentialCharacter u)
    let b := fun u => (exponentialCharacter_memLp hB u).toLp (exponentialCharacter u)
    ⟪p ξ, p η⟫_ℂ =
      (∫ x in A, exponentialCharacter ((fun i => η (Fin.castAdd m i)) -
        (fun i => ξ (Fin.castAdd m i))) x) *
        ⟪b (fun j => ξ (Fin.natAdd n j)), b (fun j => η (Fin.natAdd n j))⟫_ℂ

/-- Structural input. Some product spectrum has a left test frequency t
such that the left characters correlating with t are pairwise nonorthogonal.
This only concerns the zero set of the Fourier transform of the left body
and the left projection of the spectrum. -/
def H3 : Prop :=
  ∀ (n m : ℕ), 4 ≤ n → 0 < m →
    ∀ (A : ConvexBody (Fin n → ℝ)) (B : Set (Fin m → ℝ)),
      (interior (A : Set (Fin n → ℝ))).Nonempty → Bornology.IsBounded B → MeasurableSet B →
      (¬ ∃ (k l : ℕ) (e : (Fin n → ℝ) ≃L[ℝ] (Fin (k + l) → ℝ))
        (K : ConvexBody (Fin k → ℝ)) (L : ConvexBody (Fin l → ℝ)),
        0 < k ∧ 0 < l ∧ k + l = n ∧
        (interior (K : Set (Fin k → ℝ))).Nonempty ∧ (interior (L : Set (Fin l → ℝ))).Nonempty ∧
        e '' (A : Set (Fin n → ℝ)) = productSet (K : Set (Fin k → ℝ)) (L : Set (Fin l → ℝ))) →
      isSpectral (productSet (A : Set (Fin n → ℝ)) B) →
      ∃ (Λ : Set (Fin (n+m) → ℝ)) (t : Fin n → ℝ),
        spectralPair (productSet (A : Set (Fin n → ℝ)) B) Λ ∧
        let F := fun u : Fin n → ℝ => ∫ x in (A : Set (Fin n → ℝ)), exponentialCharacter u x
        let L := fun ξ : Fin (n+m) → ℝ => fun i => ξ (Fin.castAdd m i)
        ∀ ξ ∈ Λ, ∀ η ∈ Λ, F (L ξ - t) ≠ 0 → F (L η - t) ≠ 0 → F (L η - L ξ) ≠ 0

/-- A dense range operator sends a total family to a total family, even
after discarding vectors on which it is zero. -/
lemma total_image {E F ι : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] (T : E →L[ℂ] F) (ht : DenseRange T)
    (u : ι → E) (hd : (Submodule.span ℂ (Set.range u)).topologicalClosure = ⊤)
    (V : Submodule ℂ F) (hu : ∀ i, T (u i) ∈ V) :
    V.topologicalClosure = ⊤ := by
  let W := V.topologicalClosure.comap T.toLinearMap
  have hw : IsClosed (W : Set E) := V.isClosed_topologicalClosure.preimage T.continuous
  have hs : Submodule.span ℂ (Set.range u) ≤ W := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact V.le_topologicalClosure (hu i)
  have he := (Submodule.span ℂ (Set.range u)).topologicalClosure_minimal hs hw
  rw [hd] at he
  refine top_unique fun y _ => ?_
  exact ht.induction_on (p := fun y => y ∈ V.topologicalClosure) y
    V.isClosed_topologicalClosure (fun x => he (show x ∈ (⊤ : Submodule ℂ E) from trivial))

theorem main : H1 → H2 → H3 →
    OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3.H3 := by
  intro hslice hfactor hstruct n m hn hm A B hi hb hmeas hirr hspec
  obtain ⟨Λ, t, ⟨_, hp, hP, horth, hd⟩, hclique⟩ :=
    hstruct n m hn hm A B hi hb hmeas hirr hspec
  let U := (A : Set (Fin n → ℝ))
  have ha : Bornology.IsBounded U := A.isCompact.isBounded
  have hma : MeasurableSet U := A.isCompact.measurableSet
  obtain ⟨hpos, hB, hs⟩ := hslice n m U B ha hma hb hmeas hp hP
  obtain ⟨T, ht, hT⟩ := hs t
  let F := fun u : Fin n → ℝ => ∫ x in U, exponentialCharacter u x
  let L := fun ξ : Fin (n+m) → ℝ => fun i => ξ (Fin.castAdd m i)
  let R := fun ξ : Fin (n+m) → ℝ => fun j => ξ (Fin.natAdd n j)
  let Γ := R '' {ξ | ξ ∈ Λ ∧ F (L ξ - t) ≠ 0}
  let p := fun u => (exponentialCharacter_memLp hP u).toLp (exponentialCharacter u)
  let b := fun u => (exponentialCharacter_memLp hB u).toLp (exponentialCharacter u)
  refine ⟨Γ, hmeas.nullMeasurableSet, hpos, hB, ?_, ?_⟩
  · rintro _ ⟨ξ, ⟨hξ, hx⟩, rfl⟩ _ ⟨η, ⟨hη, hy⟩, rfl⟩ hne
    have hz : ⟪p ξ, p η⟫_ℂ = 0 := horth ξ hξ η hη (fun he => hne (congrArg R he))
    have he : ⟪p ξ, p η⟫_ℂ = F (L η - L ξ) * ⟪b (R ξ), b (R η)⟫_ℂ :=
      hfactor n m U B ha hma hb hmeas hP hB ξ η
    rw [he] at hz
    exact (mul_eq_zero.mp hz).resolve_left (hclique ξ hξ η hη hx hy)
  · let V := Submodule.span ℂ (Set.range fun y : Γ => b y.val)
    apply total_image T ht (fun ξ : Λ => p ξ.val) hd V
    intro ξ
    change T (p ξ.val) ∈ V
    have he : T (p ξ.val) = F (L ξ.val - t) • b (R ξ.val) := hT _
    rw [he]
    by_cases hz : F (L ξ.val - t) = 0
    · rw [hz, zero_smul]
      exact V.zero_mem
    · apply V.smul_mem
      exact Submodule.subset_span ⟨⟨R ξ.val, ξ.val, ⟨ξ.property, hz⟩, rfl⟩, rfl⟩

end OMA.R_SpectralSetProduct_isSpectral_right_of_product_of_convexBody_R3_H3_R1
