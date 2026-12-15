import OMAReductions.R_Erdos1152_erdos_1152_R1_H2_R1

-- Reduction Erdos1152.erdos_1152.R1.H2.R1.H2.R1 of step Erdos1152.erdos_1152.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_Erdos1152_erdos_1152_R1_H2_R1_H2_R1

open Polynomial Filter MeasureTheory Finset
open scoped Topology Classical ENNReal

/-- Dense open obstruction, in the spirit of Q. Gu, section 8, Lemmas 12-13.
At a prescribed measure scale and starting index, some late row forces
error greater than one on any compact set larger than that scale. -/
def H1 : Prop :=
  ∀ s : ℕ → Finset ℝ, (∀ n, (s n).card = n) →
    (∀ n, ∀ x ∈ s n, x ∈ Set.Icc (-1 : ℝ) 1) →
    ∀ d : ℕ → ℕ, Tendsto (fun n : ℕ => (d n : ℝ) / (n : ℝ)) atTop (𝓝 1) →
    ∀ k N : ℕ, ∃ U : Set C(Set.Icc (-1 : ℝ) 1, ℝ), IsOpen U ∧ Dense U ∧
      ∀ g ∈ U, let f := fun x => g (Set.projIcc (-1) 1 (by norm_num) x)
        ∀ K : Set ℝ, IsCompact K → K ⊆ Set.Icc (-1 : ℝ) 1 → (k : ℝ≥0∞)⁻¹ < volume K →
          ∃ n ≥ N, ∀ p : ℝ[X], p.natDegree ≤ d n →
            (∀ x ∈ s n, p.eval x = f x) → ∃ x ∈ K, 1 < |f x - p.eval x|

/-- Helly feasibility for evaluation slabs in dimension d+1. For the
infinite family one can first anchor d+1 distinct evaluations on K to
get a compact set of possible coefficient vectors. -/
def H2 : Prop :=
  ∀ (s : Finset ℝ) (K : Set ℝ), IsCompact K → volume K ≠ 0 →
    ∀ (f : ℝ → ℝ) (d : ℕ),
    (∀ u t : Finset ℝ, u ⊆ s → u ⊆ t → t.card = d + 2 → (∀ x ∈ t \ u, x ∈ K) →
      ∃ p : ℝ[X], p.natDegree ≤ d ∧ (∀ x ∈ u, p.eval x = f x) ∧
        ∀ x ∈ t \ u, |f x - p.eval x| ≤ 1) →
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ (∀ x ∈ s, p.eval x = f x) ∧
      ∀ x ∈ K, |f x - p.eval x| ≤ 1

/-- The box of allowed changes meets the divided-difference hyperplane.
The zero-mass case also covers a test consisting only of forced nodes. -/
lemma correct (u t : Finset ℝ) (f w : ℝ → ℝ)
    (h : |∑ x ∈ t, f x * w x| ≤ ∑ x ∈ t \ u, |w x|) :
    ∃ g : ℝ → ℝ, (∀ x ∈ u, g x = f x) ∧
      (∀ x ∈ t \ u, |f x - g x| ≤ 1) ∧ ∑ x ∈ t, g x * w x = 0 := by
  let S := ∑ x ∈ t, f x * w x
  let M := ∑ x ∈ t \ u, |w x|
  change |S| ≤ M at h
  obtain ⟨a, ha, he⟩ : ∃ a : ℝ, |a| ≤ 1 ∧ a * M = S := by
    rcases (abs_nonneg S).trans h |>.eq_or_lt with hz | hp
    · have hs : S = 0 := abs_nonpos_iff.mp (h.trans hz.ge)
      exact ⟨0, by simp, by simp [hs]⟩
    · refine ⟨S / M, ?_, div_mul_cancel₀ _ hp.ne'⟩
      rw [abs_div, abs_of_pos hp, div_le_iff₀ hp, one_mul]
      exact h
  let c := fun x => if x ∈ u then (0 : ℝ) else if 0 ≤ w x then a else -a
  refine ⟨fun x => f x - c x, ?_, ?_, ?_⟩
  · intro x hx
    simp [c, hx]
  · intro x hx
    simp only [sub_sub_cancel, c, if_neg (mem_sdiff.mp hx).2]
    split <;> simpa using ha
  · have hc : ∑ x ∈ t, c x * w x = a * M := by
      unfold M
      rw [Finset.mul_sum, Finset.sdiff_eq_filter, Finset.sum_filter]
      refine sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ u
      · simp [c, hx]
      · by_cases hw : 0 ≤ w x
        · simp [c, hx, hw, abs_of_nonneg hw]
        · simp [c, hx, hw, abs_of_neg (not_le.mp hw)]
    simp only [sub_mul, sum_sub_distrib, hc, he, S, sub_self]

lemma interpolate_zero (t : Finset ℝ) (d : ℕ) (ht : t.card = d + 2) (g : ℝ → ℝ)
    (h : ∑ x ∈ t, g x * (∏ y ∈ t.erase x, (x - y))⁻¹ = 0) :
    ∃ p : ℝ[X], p.natDegree ≤ d ∧ ∀ x ∈ t, p.eval x = g x := by
  have hi : Set.InjOn (fun x : ℝ => x) t := fun _ _ _ _ e => e
  let p := Lagrange.interpolate t (fun x => x) g
  have hp : ∀ x ∈ t, p.eval x = g x := fun _ hx => Lagrange.eval_interpolate_at_node g hi hx
  refine ⟨p, ?_, hp⟩
  have hz : p.coeff (t.card - 1) = 0 := by
    rw [Lagrange.coeff_eq_sum hi (Lagrange.degree_interpolate_lt g hi)]
    refine Eq.trans (sum_congr rfl fun x hx => ?_) h
    rw [hp x hx, div_eq_mul_inv]
  have hb : p.natDegree ≤ t.card - 1 := natDegree_le_of_degree_le
    (Lagrange.degree_interpolate_le g hi)
  by_contra hn
  have hd : p.natDegree = t.card - 1 := by omega
  rw [← hd, ← leadingCoeff, leadingCoeff_eq_zero] at hz
  simp [hz] at hn

theorem main : H1 → H2 → OMA.R_Erdos1152_erdos_1152_R1_H2_R1.H2 := by
  intro hopen hhelly s hs hI d hd
  choose U hu using fun i : ℕ × ℕ => hopen s hs hI d hd i.1 i.2
  obtain ⟨g, hg⟩ := (dense_iInter_of_isOpen (fun i => (hu i).1)
    (fun i => (hu i).2.1)).nonempty
  let f := fun x => g (Set.projIcc (-1) 1 (by norm_num) x)
  refine ⟨f, g.continuous.comp continuous_projIcc, ?_⟩
  intro K hK hsub hvol
  obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hvol
  refine ⟨1, zero_lt_one, fun N => ?_⟩
  obtain ⟨n, hn, hbad⟩ := (hu (k,N)).2.2 g (Set.mem_iInter.mp hg (k,N)) K hK hsub hk
  refine ⟨n, hn, ?_⟩
  by_contra hno
  have fit : ∀ u t : Finset ℝ, u ⊆ s n → u ⊆ t → t.card = d n + 2 →
      (∀ x ∈ t \ u, x ∈ K) →
      ∃ p : ℝ[X], p.natDegree ≤ d n ∧ (∀ x ∈ u, p.eval x = f x) ∧
        ∀ x ∈ t \ u, |f x - p.eval x| ≤ 1 := by
    intro u t hus hut ht hfree
    let w := fun x => (∏ y ∈ t.erase x, (x - y))⁻¹
    have hbound : |∑ x ∈ t, f x * w x| ≤ ∑ x ∈ t \ u, |w x| := by
      apply le_of_not_gt
      intro hgt
      exact hno ⟨u, t, hus, hut, ht, hfree, by simpa only [one_mul] using hgt⟩
    obtain ⟨b, hb, herr, hzero⟩ := correct u t f w hbound
    obtain ⟨p, hp, heval⟩ := interpolate_zero t (d n) ht b hzero
    refine ⟨p, hp, fun x hx => (heval x (hut hx)).trans (hb x hx), ?_⟩
    intro x hx
    rw [heval x (mem_sdiff.mp hx).1]
    exact herr x hx
  obtain ⟨p, hp, hm, he⟩ := hhelly (s n) K hK hvol f (d n) fit
  obtain ⟨x, hx, hx'⟩ := hbad p hp hm
  exact (not_lt_of_ge (he x hx)) hx'

end OMA.R_Erdos1152_erdos_1152_R1_H2_R1_H2_R1
