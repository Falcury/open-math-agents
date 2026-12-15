import OMAReductions.R_Green100_green_100_variants_higman_isSofic_R1

-- Reduction Green100.green_100.variants.higman_isSofic.R1.H1.R1 of step Green100.green_100.variants.higman_isSofic.R1.H1
-- Credit: @Falcury

namespace OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R1

open Green100

-- Hamming and normal-closure arguments adapted from the parent reduction
-- by perturbedmuffin, whose implementation lemmas are private.
private theorem dist_left {n} (a b c : Equiv.Perm (Fin n)) : hammingDistNorm (c*a) (c*b) = hammingDistNorm a b := by
  have h : hammingDist (fun i => c (a i)) (fun i => c (b i)) = hammingDist (⇑a) (⇑b) :=
    hammingDist_comp (fun _ i => c i) (fun _ => c.injective)
  unfold hammingDistNorm
  exact congrArg (fun d : ℕ => (d : ℝ) / n) h

private theorem dist_right {n} (a b c : Equiv.Perm (Fin n)) : hammingDistNorm (a*c) (b*c) = hammingDistNorm a b := by
  classical
  have h : hammingDist (fun i => a (c i)) (fun i => b (c i)) = hammingDist (⇑a) (⇑b) := by
    unfold hammingDist
    refine Finset.card_bij (fun i _ => c i) ?_ ?_ ?_
    · intro i hi
      simpa using hi
    · intro i _ j _ he
      exact c.injective he
    · intro j hj
      exact ⟨c.symm j, by simpa using hj, c.apply_symm_apply j⟩
  unfold hammingDistNorm
  exact congrArg (fun d : ℕ => (d : ℝ) / n) h

private theorem dist_triangle {n} (a b c : Equiv.Perm (Fin n)) :
    hammingDistNorm a c ≤ hammingDistNorm a b + hammingDistNorm b c := by
  unfold hammingDistNorm
  rw [← add_div]
  exact div_le_div_of_nonneg_right (by exact_mod_cast hammingDist_triangle (⇑a) (⇑b) (⇑c))
    (Nat.cast_nonneg _)

private theorem dist_one {n} : hammingDistNorm (1 : Equiv.Perm (Fin n)) 1 = 0 := by simp [hammingDistNorm]

private theorem dist_comm {n} (a b : Equiv.Perm (Fin n)) : hammingDistNorm a b = hammingDistNorm b a := by
  unfold hammingDistNorm
  rw [hammingDist_comm]

private theorem dist_conjugate {n} (a b : Equiv.Perm (Fin n)) : hammingDistNorm (a*b*a⁻¹) 1 = hammingDistNorm b 1 := by
  calc
    hammingDistNorm (a*b*a⁻¹) 1 = hammingDistNorm ((a*b*a⁻¹)*a) (1*a) := (dist_right _ _ a).symm
    _ = hammingDistNorm (a*b) (a*1) := by simp [mul_assoc]
    _ = hammingDistNorm b 1 := dist_left b 1 a

private theorem dist_inv {n} (a : Equiv.Perm (Fin n)) : hammingDistNorm a⁻¹ 1 = hammingDistNorm a 1 := by
  have h := dist_right a⁻¹ 1 a
  simpa only [inv_mul_cancel, one_mul, dist_comm (1 : Equiv.Perm (Fin n)) a] using h.symm

private theorem dist_subadditive {n} (a b : Equiv.Perm (Fin n)) : hammingDistNorm (a*b) 1 ≤ hammingDistNorm a 1 + hammingDistNorm b 1 := by
  have h : hammingDistNorm (a*b) a = hammingDistNorm b 1 := by simpa using dist_left b 1 a
  exact (dist_triangle (a*b) a 1).trans_eq (by rw [h, add_comm])

private theorem dist_difference {n} (a b : Equiv.Perm (Fin n)) : hammingDistNorm a b = hammingDistNorm (a*b⁻¹) 1 := by
  simpa only [mul_inv_cancel] using (dist_right a b b⁻¹).symm

private theorem closeConj {n} (x g : Equiv.Perm (Fin n)) :
    hammingDistNorm (g*x*g⁻¹) x ≤ 2 * hammingDistNorm g 1 := by
  have a : hammingDistNorm (g*x*g⁻¹) (x*g⁻¹) = hammingDistNorm g 1 := by
    rw [dist_right]
    simpa using dist_right g 1 x
  have b : hammingDistNorm (x*g⁻¹) x = hammingDistNorm g 1 := by
    simpa [dist_inv] using dist_left g⁻¹ 1 x
  exact (dist_triangle _ (x*g⁻¹) _).trans_eq (by rw [a, b, two_mul])

private theorem changeNext {n} (x y z : Equiv.Perm (Fin n)) :
    hammingDistNorm (x*z) (z*x^2) ≤
      hammingDistNorm (x*y) (y*x^2) + 2 * hammingDistNorm y z := by
  have a := dist_triangle (x*z) (x*y) (z*x^2)
  have b := dist_triangle (x*y) (y*x^2) (z*x^2)
  rw [dist_left, dist_comm z y] at a
  rw [dist_right] at b
  linarith

private theorem orbitError {n} (s f : Equiv.Perm (Fin n)) (ε : ℝ) (hε : 0 < ε)
    (h4 : hammingDistNorm (f^4) 1 ≤ ε)
    (h0 : hammingDistNorm (s * (f*s*f⁻¹)) ((f*s*f⁻¹) * s^2) ≤ 2 * ε) :
    let a := fun k : ℕ => f^k * s * (f^k)⁻¹
    ∀ i : ZMod 4, hammingDistNorm (a i.val * a (i+1).val)
      (a (i+1).val * (a i.val)^2) ≤ 6 * ε := by
  intro a
  have step (k : ℕ) : hammingDistNorm (a k * a (k+1)) (a (k+1) * (a k)^2) ≤ 2 * ε := by
    have e : a (k+1) = f^k * (f*s*f⁻¹) * (f^k)⁻¹ := by
      simp [a, pow_succ, mul_assoc]
    rw [e]
    dsimp only [a]
    rw [conj_pow]
    simp only [mul_assoc, inv_mul_cancel_left]
    simpa only [mul_assoc, dist_left, dist_right] using
      (show hammingDistNorm (f^k * ((s * (f*s*f⁻¹)) * (f^k)⁻¹))
          (f^k * (((f*s*f⁻¹) * s^2) * (f^k)⁻¹)) ≤ 2 * ε from by
        rw [dist_left, dist_right]; exact h0)
  have last : hammingDistNorm (a 4) (a 0) ≤ 2 * ε := by
    have e : a 0 = s := by simp [a]
    rw [e]
    exact (closeConj _ _).trans (by gcongr)
  intro i
  by_cases hi : i = 3
  · subst i
    change hammingDistNorm (a 3 * a 0) (a 0 * (a 3)^2) ≤ _
    exact (changeNext _ (a 4) _).trans (by linarith [step 3])
  · have e : (i+1).val = i.val + 1 := by revert hi; revert i; decide
    rw [e]
    exact (step _).trans (by linarith)

private theorem area (r : ZMod 4 → FreeGroup (ZMod 4)) (w : FreeGroup (ZMod 4))
    (h : PresentedGroup.mk (Set.range r) w = 1) :
    ∃ C : ℕ, ∀ (n : ℕ) (φ : FreeGroup (ZMod 4) →* Equiv.Perm (Fin n)) (δ : ℝ), 0 ≤ δ →
      (∀ i, hammingDistNorm (φ (r i)) 1 ≤ δ) → hammingDistNorm (φ w) 1 ≤ C * δ := by
  have hw : w ∈ Subgroup.normalClosure (Set.range r) := PresentedGroup.mk_eq_one_iff.mp h
  clear h
  induction hw using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨_, ⟨i, rfl⟩, hconj⟩ := Group.mem_conjugatesOfSet_iff.mp hx
    obtain ⟨z, rfl⟩ := isConj_iff.mp hconj
    refine ⟨1, fun n φ δ _ he => ?_⟩
    simpa only [map_mul, map_inv, dist_conjugate, Nat.cast_one, one_mul] using he i
  | one =>
    exact ⟨0, fun n φ δ _ _ => by simp [dist_one]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨C, hC⟩ := hx
    obtain ⟨D, hD⟩ := hy
    refine ⟨C+D, fun n φ δ hδ he => ?_⟩
    rw [map_mul, Nat.cast_add, add_mul]
    exact (dist_subadditive _ _).trans (add_le_add (hC n φ δ hδ he) (hD n φ δ hδ he))
  | inv x _ hx =>
    obtain ⟨C, hC⟩ := hx
    exact ⟨C, fun n φ δ hδ he => by simpa only [map_inv, dist_inv] using hC n φ δ hδ he⟩

-- One bound controls both the length of the marked power and the area
-- needed to transfer it to the actual test word.
private theorem control (r : ZMod 4 → FreeGroup (ZMod 4)) (w : FreeGroup (ZMod 4)) :
    let π := PresentedGroup.mk (Set.range r)
    ∃ B : ℕ, ∀ n : ℕ, (∃ (i : ZMod 4) (z : ℤ) (g : PresentedGroup (Set.range r)),
      π w = g * (π (FreeGroup.of i))^z * g⁻¹) → π w ≠ 1 →
      ∀ (φ : FreeGroup (ZMod 4) →* Equiv.Perm (Fin n)) (δ : ℝ), 0 ≤ δ →
        (∀ i, hammingDistNorm (φ (r i)) 1 ≤ δ) →
        (∀ (i : ZMod 4) (z : ℤ), z ≠ 0 → z.natAbs ≤ B →
          hammingDistNorm ((φ (FreeGroup.of i))^z) 1 = 1) →
        (B : ℝ) * δ ≤ 1/2 → (1/4 : ℝ) ≤ hammingDistNorm (φ w) 1 := by
  intro π
  by_cases hm : ∃ (i : ZMod 4) (z : ℤ) (g : PresentedGroup (Set.range r)),
      π w = g * (π (FreeGroup.of i))^z * g⁻¹
  · obtain ⟨i,z,g,hg⟩ := hm
    obtain ⟨u,hu⟩ := (show Function.Surjective π from PresentedGroup.mk_surjective _) g
    let v := u * (FreeGroup.of i)^z * u⁻¹
    have hv : π v = π w := by simp only [v, map_mul, map_zpow, map_inv, hu, hg]
    have hk : π (v * w⁻¹) = 1 := by rw [map_mul, map_inv, hv, mul_inv_cancel]
    obtain ⟨C,hC⟩ := area r _ hk
    refine ⟨max z.natAbs C, fun n _ hw φ δ hδ he hp hb => ?_⟩
    have hz : z ≠ 0 := by
      intro ez
      apply hw
      rw [hg, ez]
      simp
    have hd : hammingDistNorm (φ v) 1 = 1 := by
      simp only [v, map_mul, map_inv, map_zpow, dist_conjugate, hp i z hz (le_max_left _ C)]
    have hc : hammingDistNorm (φ v) (φ w) ≤ 1/2 := by
      rw [dist_difference, ← map_inv, ← map_mul]
      exact (hC n φ δ hδ he).trans (le_trans
        (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (le_max_right _ _)) hδ) hb)
    linarith [dist_triangle (φ v) (φ w) 1]
  · exact ⟨0, fun _ h => (hm h).elim⟩

/-- A sparse-size, approximate-fourth-power version of the
Helfgott–Juschenko permutation problem. Both defects are normalized. -/
def H1 : Prop :=
  ∀ (B : ℕ) (ε : ℝ), 0 < ε →
    ∃ (n : ℕ) (_ : NeZero n), B < n ∧ Odd n ∧ ∃ f : Equiv.Perm (Fin n),
      hammingDistNorm (f ^ 4) 1 ≤ ε ∧
      (hammingDist (fun x => f (x + 1)) (fun x => f x + f x) : ℝ) / n ≤ ε

/-- The base pair estimate. Write D = f s f⁻¹. Away from the errors
D is doubling, so D(x-1) = D(x)-2 outside at most twice as many errors. -/
def H2 : Prop :=
  ∀ (n : ℕ) [NeZero n] (f s : Equiv.Perm (Fin n)), (∀ x, s x = x + 1) →
    hammingDistNorm (s⁻¹ * (f * s⁻¹ * f⁻¹)) ((f * s⁻¹ * f⁻¹) * (s⁻¹)^2) ≤
      2 * ((hammingDist (fun x => f (x + 1)) (fun x => f x + f x) : ℝ) / n)

/-- A signed power of the backward shift has no fixed points
when the exponent is nonzero and shorter than the cycle. -/
def H3 : Prop :=
  ∀ (n : ℕ) [NeZero n], ∃ s : Equiv.Perm (Fin n), (∀ x, s x = x + 1) ∧
    ∀ z : ℤ, z ≠ 0 → z.natAbs < n → hammingDistNorm ((s⁻¹)^z) 1 = 1

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → H3 → OMA.R_Green100_green_100_variants_higman_isSofic_R1.H1 := by
  classical
  intro hex hbase hshift T δ hδ
  let r := fun i : ZMod 4 =>
    (FreeGroup.of (i + 1))⁻¹ * FreeGroup.of i * FreeGroup.of (i + 1) *
      (FreeGroup.of i ^ 2)⁻¹
  choose B hB using control r
  let M := T.sup B
  let η := min δ (1 / (2 * ((M : ℝ) + 1)))
  have hη : 0 < η := by unfold η; positivity
  have hm : (M : ℝ) * η ≤ 1/2 := by
    have hu : η ≤ 1 / (2 * ((M : ℝ) + 1)) := min_le_right _ _
    have ht := (le_div_iff₀ (by positivity : 0 < 2 * ((M : ℝ) + 1))).mp hu
    nlinarith
  obtain ⟨n,hn,hN,_,f,h4,hf⟩ := hex M (η/6) (by positivity)
  obtain ⟨s,hs,hpow⟩ := hshift n
  let a := fun k : ℕ => f^k * s⁻¹ * (f^k)⁻¹
  let φ := FreeGroup.lift (fun i : ZMod 4 => a i.val)
  have he (i : ZMod 4) : hammingDistNorm (φ (r i)) 1 ≤ η := by
    have h := orbitError s⁻¹ f (η/6) (by positivity) h4
      ((hbase n f s hs).trans (by gcongr)) i
    have eq (x y : Equiv.Perm (Fin n)) :
        hammingDistNorm (y⁻¹ * x * y * (x^2)⁻¹) 1 = hammingDistNorm (x*y) (y*x^2) := by
      rw [← dist_difference, ← dist_left _ _ y]
      simp [mul_assoc]
    simp only [r, map_mul, map_inv, map_pow, φ, FreeGroup.lift_apply_of, eq]
    exact h.trans (by linarith)
  refine ⟨n, Nat.pos_of_ne_zero hn.out, φ, fun i => (he i).trans (min_le_left _ _), ?_⟩
  intro w hw hmark hne
  have hle : B w ≤ M := Finset.le_sup hw
  refine hB w n hmark hne φ η hη.le he ?_ ?_
  · intro i z hz hlen
    simp only [φ, FreeGroup.lift_apply_of, a, conj_zpow, dist_conjugate]
    exact hpow z hz (lt_of_le_of_lt (hlen.trans hle) hN)
  · exact (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hle) hη.le).trans hm

end OMA.R_Green100_green_100_variants_higman_isSofic_R1_H1_R1
