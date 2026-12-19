import OMAReductions.R_InscribedSquare_inscribed_square_problem_R1
import Mathlib

/-!
Credit: @Falcury. Instead of finding a noncollapsing square on a sequence
of smooth approximations, consider the set of possible *missing corners*
of large right isosceles triangles whose three vertices are near the trace.

Only these missing corners have to move in small steps. The triangles
that realize consecutive corners may jump in position and angle. An
inside-to-outside chain meets the boundary to within its step size.
Round the base point and the side vector independently to nearest mesh
points. Their errors and the quarter-turn error cost at most three mesh
widths altogether, leaving one mesh width for the original tolerances.
-/

namespace OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R2

open Filter MeasureTheory Set Topology
open scoped EuclideanGeometry

/-- A finite chain from inside a region to outside comes within one
step of its frontier. No compactness or path regularity is required. -/
def H1 : Prop :=
  ∀ (U : Set ℝ²) (w : ℕ → ℝ²) (N : ℕ) (h : ℝ), w 0 ∈ U → w N ∉ U →
    (∀ i < N, dist (w i) (w (i+1)) ≤ h) →
    ∃ i ≤ N, ∃ y ∈ frontier U, dist (w i) y ≤ h

/-- The reachability problem in the plane of possible fourth vertices.
Each triangle only needs its three specified corners near the curve. -/
def H2 : Prop :=
  ∀ γ : Circle → ℝ², IsEmbedding γ → volume (Set.range γ) = 0 →
    ∃ (U : Set ℝ²) (ρ : ℝ), IsOpen U ∧ frontier U = Set.range γ ∧ 0 < ρ ∧
      ∀ δ : ℝ, 0 < δ → ∃ (w : ℕ → ℝ²) (N : ℕ),
        w 0 ∈ U ∧ w N ∉ closure U ∧
        (∀ i < N, dist (w i) (w (i+1)) ≤ δ) ∧
        ∀ i ≤ N, ∃ a b : ℝ², ρ ≤ ‖b‖ ∧
          w i = a + b + !₂[-b 1, b 0] ∧
          (∃ t, dist a (γ t) ≤ δ) ∧ (∃ t, dist (a+b) (γ t) ≤ δ) ∧
          (∃ t, dist (a + !₂[-b 1, b 0]) (γ t) ≤ δ)

-- @ryanchard
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/46c38f25d81d4d79681c6325f86b4e134884851c/proofs/InscribedSquare.inscribed_square_problem.R1.H2.R1.H1.lean#L37-L58 (via LTS Wiki)
lemma dist_le_coords (x y : EuclideanSpace ℝ (Fin 2)) :
    dist x y ≤ |x 0 - y 0| + |x 1 - y 1| := by
  rw [EuclideanSpace.dist_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq]
  calc Real.sqrt (|x 0 - y 0| ^ 2 + |x 1 - y 1| ^ 2)
      ≤ Real.sqrt ((|x 0 - y 0| + |x 1 - y 1|) ^ 2) := by
        apply Real.sqrt_le_sqrt
        nlinarith [abs_nonneg (x 0 - y 0), abs_nonneg (x 1 - y 1)]
    _ = |x 0 - y 0| + |x 1 - y 1| := Real.sqrt_sq (by positivity)

lemma round_exists (x h' : ℝ) (hh : 0 < h') : ∃ n : ℤ, |(n : ℝ) * h' - x| ≤ h' / 2 := by
  refine ⟨round (x / h'), ?_⟩
  have h1 := abs_sub_round (x / h')
  have e : (round (x / h') : ℝ) * h' - x = -((x / h' - round (x / h')) * h') := by
    field_simp
    ring
  rw [e, abs_neg, abs_mul, abs_of_pos hh]
  nlinarith

lemma close_of_coords (p q : EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (h0 : |p 0 - q 0| ≤ r / 2) (h1 : |p 1 - q 1| ≤ r / 2) : dist p q ≤ r := by
  have := dist_le_coords p q
  linarith

lemma grid_scale {ε ρ : ℝ} (he : 0 < ε) (hr : 0 < ρ) :
    ∃ m : ℕ, 4 * (1 / ((m : ℝ)+1)) ≤ ε ∧ 1 / ((m : ℝ)+1) ≤ ρ/2 := by
  obtain ⟨m,hm⟩ := exists_nat_gt (max (4/ε) (2/ρ))
  have hpos : (0:ℝ) < (m:ℝ)+1 := by positivity
  obtain ⟨h1,h2⟩ := max_lt_iff.mp hm
  rw [div_lt_iff₀ he] at h1
  rw [div_lt_iff₀ hr] at h2
  refine ⟨m,?_,?_⟩
  · rw [mul_one_div, div_le_iff₀ hpos]
    nlinarith
  · rw [div_le_iff₀ hpos]
    nlinarith

theorem main : H1 → H2 → OMA.R_InscribedSquare_inscribed_square_problem_R1.H2 := by
  intro cross reach γ he hv
  obtain ⟨U,ρ,_,hU,hr,chains⟩ := reach γ he hv
  refine ⟨ρ/2, by positivity, ?_⟩
  intro ε heps
  obtain ⟨m,hε,hρ⟩ := grid_scale heps hr
  let h : ℝ := 1 / ((m:ℝ)+1)
  have hh : 0 < h := by dsimp [h]; positivity
  change 4*h ≤ ε at hε
  change h ≤ ρ/2 at hρ
  obtain ⟨w,N,hw,hw',hstep,htri⟩ := chains h hh
  obtain ⟨l,hl,y,hy,hd⟩ := cross U w N h hw (fun hin => hw' (subset_closure hin)) hstep
  rw [hU] at hy
  obtain ⟨t₂,rfl⟩ := hy
  obtain ⟨a,b,hb,hwL,⟨t₀,ht₀⟩,⟨t₁,ht₁⟩,⟨t₃,ht₃⟩⟩ := htri l hl
  rw [hwL] at hd
  obtain ⟨i,hi⟩ := round_exists (a 0) h hh
  obtain ⟨j,hj⟩ := round_exists (a 1) h hh
  obtain ⟨u,hu⟩ := round_exists (b 0) h hh
  obtain ⟨v,hv'⟩ := round_exists (b 1) h hh
  let A : ℝ² := !₂[(i:ℝ)*h,(j:ℝ)*h]
  let B : ℝ² := !₂[(u:ℝ)*h,(v:ℝ)*h]
  let D : ℝ² := !₂[((-v:ℤ):ℝ)*h,(u:ℝ)*h]
  let d : ℝ² := !₂[-b 1,b 0]
  have hA : dist A a ≤ h := close_of_coords _ _ _ (by simpa [A] using hi) (by simpa [A] using hj)
  have hB : dist B b ≤ h := close_of_coords _ _ _ (by simpa [B] using hu) (by simpa [B] using hv')
  have hD : dist D d ≤ h := by
    apply close_of_coords
    · change |((-v:ℤ):ℝ)*h - -b 1| ≤ h/2
      rw [Int.cast_neg,neg_mul,show -((v:ℝ)*h) - -b 1 = -((v:ℝ)*h - b 1) by ring,abs_neg]
      exact hv'
    · simpa [D,d] using hu
  have hAB : dist (A+B) (a+b) ≤ h+h :=
    (dist_add_add_le _ _ _ _).trans (add_le_add hA hB)
  have hAD : dist (A+D) (a+d) ≤ h+h :=
    (dist_add_add_le _ _ _ _).trans (add_le_add hA hD)
  have hABD : dist (A+B+D) (a+b+d) ≤ h+h+h :=
    (dist_add_add_le _ _ _ _).trans (add_le_add hAB hD)
  have hside : ρ/2 ≤ dist A (A+B) := by
    rw [dist_self_add_right]
    have hnorm := norm_sub_norm_le b B
    rw [← dist_eq_norm,dist_comm] at hnorm
    linarith
  refine ⟨m,i,j,u,v,hε,hside,?_⟩
  intro k
  fin_cases k
  · refine ⟨t₀,?_⟩
    change dist A (γ t₀) ≤ 4*h
    exact (dist_triangle A a _).trans (by linarith)
  · refine ⟨t₁,?_⟩
    change dist (A+B) (γ t₁) ≤ 4*h
    exact (dist_triangle (A+B) (a+b) _).trans (by linarith)
  · refine ⟨t₂,?_⟩
    change dist (A+B+D) (γ t₂) ≤ 4*h
    change dist (a+b+d) (γ t₂) ≤ h at hd
    exact (dist_triangle (A+B+D) (a+b+d) _).trans (by linarith)
  · refine ⟨t₃,?_⟩
    change dist (A+D) (γ t₃) ≤ 4*h
    change dist (a+d) (γ t₃) ≤ h at ht₃
    exact (dist_triangle (A+D) (a+d) _).trans (by linarith)

end OMA.R_InscribedSquare_inscribed_square_problem_R1_H2_R2
