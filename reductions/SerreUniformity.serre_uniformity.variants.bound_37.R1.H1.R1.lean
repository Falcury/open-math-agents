import OMAReductions.R_SerreUniformity_serre_uniformity_variants_bound_37_R1

-- Reduction SerreUniformity.serre_uniformity.variants.bound_37.R1.H1.R1 of step SerreUniformity.serre_uniformity.variants.bound_37.R1.H1
-- Credit: @Falcury

namespace OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H1_R1

open SerreUniformity

/- Following Lucas Hamada, ABC implies Serre's uniformity conjecture,
   Hexagon 2612.00794v1, Theorem 1, Lemma 4 and §7.3.
   Use only the abc exponent 1001/1000. All exceptional-prime inputs
   are stated separately, in terms of the reduced j-invariant. -/

lemma primitive_pair (q : ℚ) {p z : ℕ} (hden : q.den = z ^ p) (h0 : q ≠ 0) (h1 : q ≠ 1728) :
    ∃ (x : ℤ) (y : ℕ), x ≠ 0 ∧ 0 < y ∧ x ≠ (y : ℤ) ∧ x.natAbs.Coprime y ∧
      (∃ d : ℕ, d ∣ 1728 ∧ y = d * z ^ p) ∧
      max q.num.natAbs q.den ≤ 1728 * max x.natAbs y ∧
      x.natAbs * y * (x - y).natAbs ∣
        q.num.natAbs * (1728 * q.den) * (q.num - 1728 * q.den).natAbs ∧
      q.num.natAbs * (1728 * q.den) * (q.num - 1728 * q.den).natAbs ≠ 0 := by
  have hd := q.den_pos
  have ha : q.num ≠ 0 := by
    intro hz
    exact h0 (by rw [← Rat.num_div_den q, hz]; simp)
  have ht : q.num ≠ 1728 * (q.den : ℤ) := by
    intro hz
    apply h1
    rw [← Rat.num_div_den q, hz]
    push_cast
    field_simp
  let g := q.num.natAbs.gcd (1728 * q.den)
  have hg : 0 < g := Nat.gcd_pos_of_pos_right _ (by positivity)
  have hdvd : g ∣ 1728 := by
    dsimp [g]
    rw [q.reduced.symm.gcd_mul_right_cancel_right]
    exact Nat.gcd_dvd_right _ _
  have hg' := Nat.le_of_dvd (by decide : 0 < 1728) hdvd
  obtain ⟨x,hx⟩ : (g : ℤ) ∣ q.num := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
  obtain ⟨y,hy⟩ : g ∣ 1728 * q.den := Nat.gcd_dvd_right _ _
  have hx' : q.num.natAbs = g * x.natAbs := by rw [hx, Int.natAbs_mul]; rfl
  have ht' : q.num - 1728 * (q.den : ℤ) = g * (x - (y : ℤ)) := by
    rw [hx, mul_sub]
    congr 1
    exact_mod_cast hy
  have hx0 : x ≠ 0 := by intro hz; rw [hz, mul_zero] at hx; exact ha hx
  have hy0 : 0 < y := Nat.pos_of_ne_zero (by intro hz; simp [hz] at hy)
  refine ⟨x, y, hx0, hy0, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro he
    apply sub_ne_zero.mpr ht
    rw [ht', he, sub_self, mul_zero]
  · have hc : (q.num.natAbs / g).Coprime (1728 * q.den / g) :=
      Nat.coprime_div_gcd_div_gcd hg
    rw [hx', hy, Nat.mul_div_cancel_left _ hg, Nat.mul_div_cancel_left _ hg] at hc
    exact hc
  · obtain ⟨d,hde⟩ := hdvd
    refine ⟨d, ⟨g, hde.trans (Nat.mul_comm _ _)⟩, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hg
    rw [← hy, ← hden, hde, Nat.mul_assoc]
  · apply max_le
    · rw [hx']
      exact Nat.mul_le_mul hg' (le_max_left _ _)
    · exact (show q.den ≤ g * y by omega).trans (Nat.mul_le_mul hg' (le_max_right _ _))
  · rw [hx', hy, ht', Int.natAbs_mul]
    exact mul_dvd_mul (mul_dvd_mul (dvd_mul_left _ _) (dvd_mul_left _ _)) (dvd_mul_left _ _)
  · exact mul_ne_zero (mul_ne_zero (Int.natAbs_ne_zero.mpr ha) (by positivity))
      (Int.natAbs_ne_zero.mpr (sub_ne_zero.mpr ht))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/691bc30d77ca1c749fffe7d0c127daec6f23e8a6/proofs/Erdos393.erdos_393.R1.H1.R1.H2.lean#L31-L34 (via LTS Wiki)
lemma radical_le_of_dvd (x y : ℕ) (h : x ∣ y) (hy : y ≠ 0) :
    x.primeFactors.prod id ≤ y.primeFactors.prod id :=
  Finset.prod_le_prod_of_subset_of_one_le' (Nat.primeFactors_mono h hy)
    fun _p hp _ => (Nat.prime_of_mem_primeFactors hp).one_lt.le

lemma log_radical_le {x y : ℕ} (h : x ∣ y) (hy : y ≠ 0) :
    Real.log (x.primeFactors.prod id : ℕ) ≤ Real.log (y.primeFactors.prod id : ℕ) := by
  have hp : 0 < x.primeFactors.prod id :=
    Finset.prod_pos fun _ ha => (Nat.prime_of_mem_primeFactors ha).pos
  apply Real.log_le_log (by exact_mod_cast hp)
  exact_mod_cast radical_le_of_dvd x y h hy

lemma denominator_height (q : ℚ) {z p : ℕ} (h : q.den = z^p) (hne : q.den ≠ 1) :
    (p : ℝ) ≤ 600 * Real.log (max q.num.natAbs q.den : ℕ) := by
  have hz : 2 ≤ z := by
    have := q.den_pos
    by_contra! hsmall
    have hl := Nat.pow_le_pow_left (show z ≤ 1 by omega) p
    rw [one_pow, ← h] at hl
    omega
  have hm : Real.log ((2 : ℝ)^p) ≤ Real.log (max q.num.natAbs q.den : ℕ) := by
    apply Real.log_le_log (by positivity)
    exact_mod_cast (Nat.pow_le_pow_left hz p).trans (h.symm.le.trans (le_max_right q.num.natAbs q.den))
  rw [Real.log_pow] at hm
  linarith [mul_le_mul_of_nonneg_left (show (1 : ℝ) / 2 ≤ Real.log 2 by
    linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg (α := ℝ) p), Nat.cast_nonneg (α := ℝ) p]

-- A single logarithmic abc inequality. One entry has a restricted shape:
-- a divisor of 1728 times a power of large prime exponent (including the base 1).
def H1 : Prop :=
  ∃ K : ℝ, ∀ (x : ℤ) (y : ℕ), x ≠ 0 → 0 < y → x ≠ (y : ℤ) → x.natAbs.Coprime y →
    (∃ d z p : ℕ, d ∣ 1728 ∧ p.Prime ∧ 10^10 < p ∧ y = d * z^p) →
    Real.log (max x.natAbs y : ℕ) ≤ K + (1001/1000 : ℝ) *
      Real.log ((x.natAbs * y * (x - y).natAbs).primeFactors.prod id : ℕ)

-- Exceptional-prime radical estimate (Hamada, Theorem 1).
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 10^10 < p → ¬ HasFullTorsionAction E p →
      let q := E.j
      Real.log ((q.num.natAbs * (1728 * q.den) * (q.num - 1728 * q.den).natAbs).primeFactors.prod id : ℕ)
        ≤ (499/500 : ℝ) * Real.log (max q.num.natAbs q.den : ℕ)

-- Denominator constraint (Hamada, Lemma 2).
def H3 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants →
    ∀ p : ℕ, p.Prime → 10^10 < p → ¬ HasFullTorsionAction E p →
      ∃ z : ℕ, E.j.den = z ^ p

-- Only the integral case of the height bound is needed (Hamada, Lemma 4).
def H4 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic], E.j ∉ cmJInvariants → E.j.den = 1 →
    ∀ p : ℕ, p.Prime → 10^10 < p → ¬ HasFullTorsionAction E p →
      (p : ℝ) ≤ 600 * Real.log (max E.j.num.natAbs E.j.den : ℕ)

lemma uniform_cutoff (K : ℝ)
    (abc : ∀ (x : ℤ) (y : ℕ), x ≠ 0 → 0 < y → x ≠ (y : ℤ) → x.natAbs.Coprime y →
      (∃ d z p : ℕ, d ∣ 1728 ∧ p.Prime ∧ 10^10 < p ∧ y = d * z^p) →
      Real.log (max x.natAbs y : ℕ) ≤ K + (1001/1000 : ℝ) *
        Real.log ((x.natAbs * y * (x - y).natAbs).primeFactors.prod id : ℕ))
    (rad : H2) (den : H3) (integral : H4)
    (E : WeierstrassCurve ℚ) [E.IsElliptic] (hE : E.j ∉ cmJInvariants)
    (p : ℕ) (hp : p.Prime) (hlarge : 10^10 < p) (hbad : ¬ HasFullTorsionAction E p) :
    (p : ℝ) ≤ 600000 * (Real.log 1728 + K) := by
  let q := E.j
  have h0 : q ≠ 0 := by
    intro he
    exact hE (show q ∈ cmJInvariants by rw [he]; simp [cmJInvariants])
  have h1 : q ≠ 1728 := by
    intro he
    exact hE (show q ∈ cmJInvariants by rw [he]; simp [cmJInvariants])
  obtain ⟨z,hz⟩ := den E hE p hp hlarge hbad
  obtain ⟨x,y,hx,hy,hxy,hcop,⟨d,hd,he⟩,hmax,hdvd,hne⟩ := primitive_pair q hz h0 h1
  have habc := abc x y hx hy hxy hcop ⟨d,z,p,hd,hp,hlarge,he⟩
  have hr := log_radical_le hdvd hne
  have hrad := rad E hE p hp hlarge hbad
  have hheight : (p : ℝ) ≤ 600 * Real.log (max q.num.natAbs q.den : ℕ) := by
    by_cases h : q.den = 1
    · exact integral E hE h p hp hlarge hbad
    · exact denominator_height q hz h
  have hm : Real.log (max q.num.natAbs q.den : ℕ) ≤
      Real.log 1728 + Real.log (max x.natAbs y : ℕ) := by
    have := q.den_pos
    rw [← Real.log_mul (by norm_num) (by positivity)]
    apply Real.log_le_log (by positivity)
    exact_mod_cast hmax
  change Real.log ((q.num.natAbs * (1728 * q.den) * (q.num - 1728 * q.den).natAbs).primeFactors.prod id : ℕ)
    ≤ (499/500 : ℝ) * Real.log (max q.num.natAbs q.den : ℕ) at hrad
  linarith only [hm, hr, habc, hrad, hheight, Nat.cast_nonneg (α := ℝ) p]

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1.H1 := by
  rintro ⟨K,abc⟩ rad den integral
  obtain ⟨N,hN⟩ := exists_nat_gt (600000 * (Real.log 1728 + K))
  refine ⟨max (10^10) N, ?_⟩
  intro E inst hE p hp hlarge
  obtain ⟨hp₁,hp₂⟩ := max_lt_iff.mp hlarge
  by_contra hbad
  exact (uniform_cutoff K abc rad den integral E hE p hp hp₁ hbad).not_gt
    (hN.trans (by exact_mod_cast hp₂))

end OMA.R_SerreUniformity_serre_uniformity_variants_bound_37_R1_H1_R1
