import OMAReductions.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1

/-!
# Weighted nine-block sieve

See Banks, Freiberg and Maynard, arXiv:1404.5094, Section 4.2.
We separate the test function from the arithmetic estimates on the
associated nonnegative measure. Working with fixed finite grids avoids
any continuous differentiability requirements on the optimization side.
-/

-- Reduction Erdos5.erdos_5.variants.banks_freiberg_maynard_measure.R1.H1.R1.H1.R1
-- Credit: @Falcury
-- Banks, Freiberg and Maynard, arXiv:1404.5094, Section 4.2.
namespace OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1

open Real Function Finset Classical

/-- A weighted second moment argument with explicit error margins.
Only the within-block ordered pairs are charged. -/
theorem nine_blocks {k : ℕ} (hk : 0 < k) (col : Fin k → Fin 9)
    (eq : ∀ a, 9 * (univ.filter fun i => col i = a).card = k)
    (T : Finset ℕ) (P : Fin k → Finset ℕ) (sub : ∀ i, P i ⊆ T)
    (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n)
    (mass : ∑ n ∈ T, w n ≤ 101/100)
    (lower : ∀ i, 198/100 ≤ k * ∑ n ∈ P i, w n)
    (upper : ∀ i j, i ≠ j → (k : ℝ)^2 * (∑ n ∈ P i ∩ P j, w n) ≤ 1641/100) :
    ∃ n ∈ T, ∃ i j, col i ≠ col j ∧ n ∈ P i ∧ n ∈ P j := by
  let B (i : Fin k) := univ.filter (fun j => col j = col i)
  let D (i : Fin k) := (B i).erase i
  have pos : (0 : ℝ) < k := by exact_mod_cast hk
  have total : 198/100 ≤ ∑ i, ∑ n ∈ P i, w n := by
    have := sum_le_sum (s := univ) (fun i _ => lower i)
    rw [← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at this
    exact le_of_mul_le_mul_left this pos
  have pairs : (∑ i, ∑ j ∈ D i, ∑ n ∈ P i ∩ P j, w n) ≤ 1641/900 := by
    let u : ℝ := 1641/100 / (k : ℝ)^2
    have piece (i : Fin k) :
        (∑ j ∈ D i, ∑ n ∈ P i ∩ P j, w n) ≤ (k : ℝ)/9 * u := by
      have count : ((D i).card : ℝ) ≤ k / (9 : ℝ) := by
        apply (le_div_iff₀ (by norm_num)).mpr
        have b := Nat.mul_le_mul_left 9 (card_le_card (erase_subset i (B i)))
        rw [show 9*(B i).card = k from eq _] at b
        rw [mul_comm]
        exact_mod_cast b
      refine le_trans (sum_le_card_nsmul _ _ u ?_) ?_
      · intro j hj
        have ne := (mem_erase.mp hj).1
        exact (le_div_iff₀' (by positivity)).mpr (upper i j ne.symm)
      · rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right count (by dsimp [u]; positivity)
    have h := sum_le_sum (s := univ) (fun i _ => piece i)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h
    refine h.trans (le_of_eq ?_)
    dsimp [u]
    field_simp
    ring
  by_contra! no
  let a (n : ℕ) (i : Fin k) : ℝ := if n ∈ P i then 1 else 0
  have first (i : Fin k) : ∑ n ∈ T, a n i * w n = ∑ n ∈ P i, w n := by
    simp only [a, ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr (sub i)]
  have second (i j : Fin k) :
      ∑ n ∈ T, a n i * a n j * w n = ∑ n ∈ P i ∩ P j, w n := by
    simp only [a, ite_mul, one_mul, zero_mul, sum_ite_mem, inter_eq_right.mpr (sub i)]
  have point (n : ℕ) (hn : n ∈ T) :
      3 * (∑ i, a n i * w n) ≤ 4 * w n + ∑ i, ∑ j ∈ D i, a n i * a n j * w n := by
    have row (i : Fin k) :
        (∑ j ∈ D i, a n i * a n j) + a n i = ∑ j, a n i * a n j := by
      have self : a n i * a n i = a n i := by simp [a]
      calc
        _ = ∑ j ∈ B i, a n i * a n j := by
          simpa only [self] using sum_erase_add (B i) (fun j => a n i * a n j) (by simp [B] : i ∈ B i)
        _ = _ := by
          refine sum_subset (subset_univ _) ?_
          intro j _ hj
          have neq : col i ≠ col j := fun e => hj (by simp [B,e])
          by_cases h : n ∈ P i
          · simp [a, no n hn i j neq h]
          · simp [a,h]
    have h := sum_congr (s₁ := univ) rfl (fun i _ => row i)
    rw [sum_add_distrib, ← sum_mul_sum] at h
    have he : 3 * (∑ i, a n i) ≤ 4 + ∑ i, ∑ j ∈ D i, a n i * a n j := by
      nlinarith [sq_nonneg ((∑ i, a n i) - 2)]
    simpa only [add_mul, mul_assoc, sum_mul] using mul_le_mul_of_nonneg_right he (hw n)
  have last := sum_le_sum point
  rw [← mul_sum, sum_add_distrib, ← mul_sum, sum_comm (s := T), sum_comm (s := T)] at last
  simp_rw [first, sum_comm (s := T) (t := D _), second] at last
  linarith

/-- A finite test on a grid with box side a/k in a simplex of radius δ.
Unscaled squared mass at most one, large one-coordinate marginals and
small two-coordinate marginals. Compare BFM Lemma 4.6. -/
def H1 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∃ K : ℕ, ∀ k : ℕ, K ≤ k → ∃ (d : ℕ) (a : ℝ) (F : (Fin k → Fin d) → ℝ),
    0 < a ∧ (∀ x, 0 ≤ F x) ∧ (∀ (e : Equiv.Perm (Fin k)) x, F (x ∘ e) = F x) ∧
    (∀ x, F x ≠ 0 → a * ∑ i, ((x i : ℝ) + 1) ≤ δ*k) ∧
    (∑ x, F x ^ 2) ≤ 1 ∧
    (∀ i, 199/100 ≤ a * ∑ x, F x * ∑ u, F (update x i u)) ∧
    (∀ i j, i ≠ j → a^2 * (∑ x, F x * ∑ u, ∑ v, F (update (update x i u) j v)) ≤ 4)

/-- Arithmetic transfer of any fixed nonnegative step function on
sufficiently small boxes to the three sieve moments (BFM Lemma 4.5).
The common normalization is absorbed into the nonnegative weights. -/
def H2 : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧
  ∀ (k d : ℕ) (a : ℝ) (F : (Fin k → Fin d) → ℝ), 0 < k → 0 < a →
  (∀ x, 0 ≤ F x) → (∀ (e : Equiv.Perm (Fin k)) x, F (x ∘ e) = F x) → (∀ x, F x ≠ 0 → a * ∑ i, ((x i : ℝ) + 1) ≤ δ*k) →
  ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε : ℝ, 0 < ε → ε < ε₀ →
  ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ Z : ℕ, (Z = 1 ∨ (Z.Prime ∧ c * log (log N) ≤ Z)) ∧
  ∀ (h : Fin k → ℕ) (b : ℕ), Injective h → (∀ i, h i ≤ N) →
  (∀ p : ℕ, p.Prime → ∃ r : ℕ, ∀ i, ¬ p ∣ h i + r) →
  (∀ i j, i < j → ∀ p : ℕ, p.Prime → (p : ℤ) ∣ (h j : ℤ) - h i → (p : ℝ) ≤ ε * log N) →
  (∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log N → p ≠ Z → ∀ i, ¬ p ∣ b + h i) →
  let T := (Ioc N (2*N)).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p])
  let P (i : Fin k) := T.filter (fun n => (n + h i).Prime)
  ∃ w : ℕ → ℝ, (∀ n, 0 ≤ w n) ∧
    (∑ n ∈ T, w n) ≤ (∑ x, F x ^ 2) + 1/100 ∧
    (∀ i, a * (∑ x, F x * ∑ u, F (update x i u)) ≤ k * (∑ n ∈ P i, w n) + 1/100) ∧
    ∀ i j, i ≠ j → (k : ℝ)^2 * (∑ n ∈ P i ∩ P j, w n) ≤
      41/10 * a^2 * (∑ x, F x * ∑ u, ∑ v, F (update (update x i u) j v)) + 1/100

theorem main : H1 → H2 → OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1.H1 := by
  intro grid arith
  obtain ⟨c,δ,hc,hδ,transfer⟩ := arith
  obtain ⟨K,chooseF⟩ := grid δ hδ
  refine ⟨c,hc,K+1,?_⟩
  intro k hk _
  obtain ⟨d,a,F,ha,hf,hs,box,m,j,l⟩ := chooseF k (by omega)
  obtain ⟨ε₀,hε₀,applyF⟩ := transfer k d a F (by omega) ha hf hs box
  refine ⟨ε₀,hε₀,?_⟩
  intro ε hp he
  obtain ⟨N₀,useF⟩ := applyF ε hp he
  refine ⟨N₀,?_⟩
  intro N hN
  obtain ⟨Z,hZ,aux⟩ := useF N hN
  refine ⟨Z,hZ,?_⟩
  intro h col b inj le adm dif eq avoid
  let T := (Ioc N (2*N)).filter (fun n =>
    ∀ p : ℕ, p.Prime → (p : ℝ) ≤ ε * log N → p ≠ Z → n ≡ b [MOD p])
  let P (i : Fin k) := T.filter (fun n => (n + h i).Prime)
  obtain ⟨w,hw,hm,hj,hl⟩ := aux h b inj le adm dif avoid
  have mass : ∑ n ∈ T, w n ≤ 101/100 := by linarith
  have single (i : Fin k) : 198/100 ≤ k * ∑ n ∈ P i, w n := by
    dsimp [P,T]; linarith [j i,hj i]
  have joint (i r : Fin k) (ne : i ≠ r) :
      (k : ℝ)^2 * (∑ n ∈ P i ∩ P r, w n) ≤ 1641/100 := by
    dsimp [P,T]; linarith [hl i r ne, l i r ne]
  obtain ⟨n,hn,i,r,ne,hi,hr⟩ := nine_blocks (by omega) col eq T P
    (fun _ => filter_subset _ _) w hw mass single joint
  obtain ⟨mem,valid⟩ := mem_filter.mp hn
  obtain ⟨lo,up⟩ := mem_Ioc.mp mem
  exact ⟨n,lo,up,valid,i,r,ne,(mem_filter.mp hi).2,(mem_filter.mp hr).2⟩

end OMA.R_Erdos5_erdos_5_variants_banks_freiberg_maynard_measure_R1_H1_R1_H1_R1
