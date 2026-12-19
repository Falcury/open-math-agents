import OMAReductions.R_oeis_a362938_R1

-- Reduction oeis-a362938.R1.H1.R1 of step oeis-a362938.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a362938_R1_H1_R1

open Set Metric OMA.S_oeis_a362938

/-- The convex tiling vertex bound, in finite form. For a polygon not generated
by six or fewer points, some disk is too large to cover by a finite packing. -/
def H1 : Prop :=
  ∀ T : Set ℂ, IsPolygon T → Convex ℝ T →
    (∀ R : ℝ, ∃ C : Set (Set ℂ), C.Finite ∧ closedBall 0 R ⊆ ⋃₀ C ∧
      (∀ U ∈ C, ∃ g : ℂ ≃ᵢ ℂ, g '' T = U) ∧
      C.Pairwise (fun U V => Disjoint (interior U) (interior V))) →
    ∃ V : Finset ℂ, V.card ≤ 6 ∧ T = convexHull ℝ (V : Set ℂ)

/-- A pure dissection bound for the small convex hulls. This sufficient
condition asks for no tiling and allows arbitrary curved cuts. -/
def H2 : Prop :=
  ∀ (t k : ℕ), 2 ≤ t → ∀ (V : Finset ℂ), V.card ≤ 6 →
    ∀ (P : Fin k → Set ℂ) (g : Fin k → ℂ ≃ᵢ ℂ), (∀ i, IsPiece (P i)) →
      Partitions P (regularPolygon (2 * t)) →
      Partitions (fun i => g i '' P i) (convexHull ℝ (V : Set ℂ)) →
      t ≤ 2 * k + 1

/-- For nonconvex reassemblies with too few pieces, find a finite obstruction.
The radius can depend on the dissection. No consistency across radii is assumed. -/
def H3 : Prop :=
  ∀ (t k : ℕ), 2 ≤ t → 2 * k + 1 < t →
    ∀ (T : Set ℂ) (P : Fin k → Set ℂ) (g : Fin k → ℂ ≃ᵢ ℂ),
      IsPolygon T → ¬ Convex ℝ T → (∀ i, IsPiece (P i)) →
      Partitions P (regularPolygon (2 * t)) → Partitions (fun i => g i '' P i) T →
      ∃ R : ℝ, ∀ C : Set (Set ℂ), C.Finite →
        (∀ U ∈ C, ∃ f : ℂ ≃ᵢ ℂ, f '' T = U) →
        C.Pairwise (fun U V => Disjoint (interior U) (interior V)) →
        ¬ closedBall 0 R ⊆ ⋃₀ C

/-- Keep exactly the copies meeting a given disk. Mark a fixed interior ball in each
copy. Its center lies in an enlarged disk, so one of finitely many test points
is in the interior of that copy. No test point can serve two different copies. -/
lemma finiteNeighbours {T : Set ℂ} (ht : IsPolygon T) {C : Set (Set ℂ)}
    (hc : ∀ U ∈ C, ∃ g : ℂ ≃ᵢ ℂ, g '' T = U)
    (hd : C.Pairwise (fun U V => Disjoint (interior U) (interior V))) (R : ℝ) :
    {U ∈ C | (U ∩ closedBall 0 R).Nonempty}.Finite := by
  obtain ⟨z, hz⟩ := ht.2.1.nonempty
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp isOpen_interior z hz
  obtain ⟨D, hD⟩ := ht.1.isBounded.subset_closedBall z
  obtain ⟨s, _, hs, hnet⟩ :=
    finite_cover_balls_of_compact (isCompact_closedBall (0 : ℂ) (D + R)) hr
  let hit := fun w : ℂ => {U ∈ C | w ∈ interior U}
  have hf : ∀ w ∈ s, (hit w).Finite := by
    intro w _
    have hu : (hit w).Subsingleton := by
      intro U hU V hV
      by_contra hne
      exact Set.disjoint_left.mp (hd hU.1 hV.1 hne) hU.2 hV.2
    exact hu.finite
  apply (hs.biUnion hf).subset
  rintro U ⟨hu, y, hy, hyR⟩
  obtain ⟨g, rfl⟩ := hc U hu
  obtain ⟨x, hx, rfl⟩ := hy
  have hz' : g z ∈ closedBall (0 : ℂ) (D + R) := by
    rw [mem_closedBall]
    refine le_trans (dist_triangle _ (g x) _) (add_le_add ?_ (mem_closedBall.mp hyR))
    rw [g.dist_eq, dist_comm]
    exact mem_closedBall.mp (hD hx)
  obtain ⟨w, hw, hwz⟩ := mem_iUnion₂.mp (hnet hz')
  refine mem_iUnion₂.mpr ⟨w, hw, hu, ?_⟩
  have hw' : w ∈ g '' ball z r := by
    rw [g.image_ball, mem_ball, dist_comm]
    exact mem_ball.mp hwz
  have hmap : g '' interior T = interior (g '' T) := g.toHomeomorph.image_interior T
  rw [← hmap]
  exact image_mono hball hw'

theorem main : H1 → H2 → H3 → OMA.R_oeis_a362938_R1.H1 := by
  rintro h₁ h₂ h₃ t ht k ⟨T, P, g, hT, ⟨A, hA, hc, hd⟩, hp, hsrc, htgt⟩
  have patches : ∀ R : ℝ, ∃ C : Set (Set ℂ), C.Finite ∧ closedBall 0 R ⊆ ⋃₀ C ∧
      (∀ U ∈ C, ∃ f : ℂ ≃ᵢ ℂ, f '' T = U) ∧
      C.Pairwise (fun U V => Disjoint (interior U) (interior V)) := by
    intro R
    refine ⟨{U ∈ A | (U ∩ closedBall 0 R).Nonempty},
      finiteNeighbours hT hc hd R, ?_, fun U hU => hc U hU.1,
      fun _ hU _ hV => hd hU.1 hV.1⟩
    intro x hx
    have hxA : x ∈ ⋃₀ A := hA.symm ▸ (mem_univ x)
    obtain ⟨U, hU, h⟩ := mem_sUnion.mp hxA
    exact mem_sUnion.mpr ⟨U, ⟨hU, x, h, hx⟩, h⟩
  by_cases hv : Convex ℝ T
  · obtain ⟨V, hV, heq⟩ := h₁ T hT hv patches
    rw [heq] at htgt
    have := h₂ t k ht V hV P g hp hsrc htgt
    omega
  · by_contra hl
    obtain ⟨R, hR⟩ := h₃ t k ht (by omega) T P g hT hv hp hsrc htgt
    obtain ⟨C, hf, hcov, hcong, hdis⟩ := patches R
    exact hR C hf hcong hdis hcov

end OMA.R_oeis_a362938_R1_H1_R1
