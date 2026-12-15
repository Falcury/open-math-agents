import OMAReductions.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1

-- Reduction opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H2.R1.H2.R1 of step opg-closing-lemma-for-diffeomorphism-dynamical-systems.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1_H2_R1

/-!
Separate the creation of a periodic orbit from moving its marked point.
The dynamical step is needed only in a periodic-free neighbourhood, and
has access to disjoint towers with arbitrarily large first return times.
Enlarging the input compacta in the conjugacy step allows for the motion
of source points under the inverse coordinate change.
-/

open scoped ContDiff Manifold Topology
open OMA.S_opg_closing_lemma_for_diffeomorphism_dynamical_systems

lemma avoid {M : Type} [TopologicalSpace M] [T2Space M] (f : M → M)
    (hf : Continuous f) (p : M) (hp : ∀ n : ℕ, 0 < n → (f^[n]) p ≠ p) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧
      ∀ n : ℕ, 0 < n → n ≤ N → ∀ x ∈ U, (f^[n]) x ∉ U := by
  induction N with
  | zero =>
    exact ⟨Set.univ, isOpen_univ, Set.mem_univ _, fun n hn h => by omega⟩
  | succ N ih =>
    obtain ⟨U, hu, pu, no⟩ := ih
    obtain ⟨A, B, ha, hb, pa, pb, dis⟩ := t2_separation (hp (N+1) (by omega))
    refine ⟨U ∩ (B ∩ (f^[N+1]) ⁻¹' A), hu.inter (hb.inter (ha.preimage (hf.iterate _))),
      ⟨pu, pb, pa⟩, ?_⟩
    intro n hn h x hx hy
    rcases Nat.eq_or_lt_of_le h with rfl | lt
    · exact Set.disjoint_left.mp dis hx.2.2 hy.2.1
    · exact no n hn (by omega) x hx.1 hy.1

lemma tower {M : Type} [TopologicalSpace M] [T2Space M] (f : M → M)
    (hf : Continuous f) (hi : Function.Injective f) (p : M)
    (ret : ∀ U : Set M, U ∈ 𝓝 p → ∀ N : ℕ,
      ∃ n : ℕ, N < n ∧ (U ∩ (f^[n]) ⁻¹' U).Nonempty)
    (hp : ∀ n : ℕ, 0 < n → (f^[n]) p ≠ p) (V : Set M) (hv : V ∈ 𝓝 p) (N : ℕ) :
    ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ V ∧ ∃ n : ℕ, N < n ∧
      (U ∩ (f^[n]) ⁻¹' U).Nonempty ∧
      ∀ i j : ℕ, i < j → j < n → Disjoint ((f^[i]) '' U) ((f^[j]) '' U) := by
  classical
  obtain ⟨W, hw, pw, no⟩ := avoid f hf p hp N
  let U := W ∩ interior V
  have hu : IsOpen U := hw.inter isOpen_interior
  have pu : p ∈ U := ⟨pw, mem_interior_iff_mem_nhds.mpr hv⟩
  have ex := ret U (hu.mem_nhds pu) 0
  let n := Nat.find ex
  have hit : 0 < n ∧ (U ∩ (f^[n]) ⁻¹' U).Nonempty := Nat.find_spec ex
  have late : N < n := by
    by_contra! h
    obtain ⟨x, hx, hy⟩ := hit.2
    exact no n hit.1 h x hx.1 (show (f^[n]) x ∈ U from hy).1
  refine ⟨U, hu, pu, fun _ h => interior_subset h.2, n, late, hit.2, ?_⟩
  intro i j ij jn
  rw [Set.disjoint_left]
  rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, e⟩
  have eq : (f^[j-i]) y = x := by
    apply hi.iterate i
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le ij.le]
    exact e
  have minimal : n ≤ j-i := Nat.find_min' ex ⟨by omega, y, hy, show (f^[j-i]) y ∈ U from eq.symm ▸ hx⟩
  omega

lemma transport_period {M : Type} {g g' h : M → M} {q p : M}
    (hq : ∃ n : ℕ, 0 < n ∧ (g^[n]) q = q) (e : h q = p) (sc : Function.Semiconj h g g') :
    ∃ n : ℕ, 0 < n ∧ (g'^[n]) p = p := by
  obtain ⟨n, hn, eq⟩ := hq
  exact ⟨n, hn, by rw [← e, ← sc.iterate_right n q, eq]⟩

/-- Weak closing on periodic-free neighbourhoods with tall return towers. -/
def H1 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M) (V : Set M), V ∈ 𝓝 p →
      (∀ q ∈ V, ∀ n : ℕ, 0 < n → ((f : M → M)^[n]) q ≠ q) →
      (∀ W : Set M, W ∈ 𝓝 p → ∀ N : ℕ, ∃ U : Set M, IsOpen U ∧ p ∈ U ∧ U ⊆ W ∧
        ∃ n : ℕ, N < n ∧ (U ∩ ((f : M → M)^[n]) ⁻¹' U).Nonempty ∧
          ∀ i j : ℕ, i < j → j < n →
            Disjoint (((f : M → M)^[i]) '' U) (((f : M → M)^[j]) '' U)) →
      ∀ (o m : ℕ), 1 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
          ∃ (g : Diffeomorph (𝓡 d) (𝓡 d) M M r) (q : M), q ∈ V ∧
            (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) q = q) ∧
            ∀ i, FitsCharts d g (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)

/-- Local homogeneity and continuity of conjugation. No dynamical assumption. -/
def H2 : Prop :=
  ∀ (d : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
    [ChartedSpace (Euclidean d) M] [IsManifold (𝓡 d) ∞ M] [CompactSpace M], 1 ≤ d →
    ∀ r : ℕ∞, 1 ≤ r → ∀ (f : Diffeomorph (𝓡 d) (𝓡 d) M M r) (p : M),
      ∀ (o m : ℕ), 1 ≤ o → (o : ℕ∞) ≤ r → ∀ (s t : Fin m → M) (K : Fin m → Set (Euclidean d)),
        (∀ i, IsCompact (K i) ∧ FitsCharts d f (s i) (t i) (K i)) → ∀ k : ℕ,
        ∃ (V : Set M) (L : Fin m → Set (Euclidean d)) (b : ℕ), V ∈ 𝓝 p ∧
          (∀ i, IsCompact (L i) ∧ FitsCharts d f (s i) (t i) (L i)) ∧
          ∀ q ∈ V, ∀ g : Diffeomorph (𝓡 d) (𝓡 d) M M r,
            (∀ i, FitsCharts d g (s i) (t i) (L i) ∧ ∀ l ≤ o, ∀ z ∈ L i,
              ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
                iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((b : ℝ) + 1)) →
            ∃ h g' : Diffeomorph (𝓡 d) (𝓡 d) M M r, h q = p ∧ Function.Semiconj h g g' ∧
              ∀ i, FitsCharts d g' (s i) (t i) (K i) ∧ ∀ l ≤ o, ∀ z ∈ K i,
                ‖iteratedFDeriv ℝ l (inCharts d g' (s i) (t i)) z -
                  iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((k : ℝ) + 1)

set_option maxHeartbeats 600000 in
theorem main : H1 → H2 → OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1.H2 := by
  intro weak move d M _ _ _ _ _ _ hd r hr f p ret hp o m ho hor s t K fit k
  obtain ⟨V, L, b, hv, hl, changePoint⟩ := move d M hd r hr f p o m ho hor s t K fit k
  have candidate : ∃ (g : Diffeomorph (𝓡 d) (𝓡 d) M M r) (q : M), q ∈ V ∧
      (∃ n : ℕ, 0 < n ∧ ((g : M → M)^[n]) q = q) ∧
      ∀ i, FitsCharts d g (s i) (t i) (L i) ∧ ∀ l ≤ o, ∀ z ∈ L i,
        ‖iteratedFDeriv ℝ l (inCharts d g (s i) (t i)) z -
          iteratedFDeriv ℝ l (inCharts d f (s i) (t i)) z‖ < 1 / ((b : ℝ) + 1) := by
    by_cases free : ∀ q ∈ V, ∀ n : ℕ, 0 < n → ((f : M → M)^[n]) q ≠ q
    · exact weak d M hd r hr f p V hv free (tower f f.continuous f.injective p ret hp)
        o m ho hor s t L hl b
    · push Not at free
      obtain ⟨q, hq, n, hn, e⟩ := free
      refine ⟨f, q, hq, ⟨n, hn, e⟩, fun i => ⟨(hl i).2, ?_⟩⟩
      intro l _ z _
      rw [sub_self, norm_zero]
      positivity
  obtain ⟨g, q, hq, per, close⟩ := candidate
  obtain ⟨h, g', e, sc, close'⟩ := changePoint q hq g close
  exact ⟨g', transport_period per e sc, close'⟩

end OMA.R_opg_closing_lemma_for_diffeomorphism_dynamical_systems_R1_H2_R1_H2_R1
