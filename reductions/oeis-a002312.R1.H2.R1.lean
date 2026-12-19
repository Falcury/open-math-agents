import OMAReductions.R_oeis_a002312_R1

-- Reduction oeis-a002312.R1.H2.R1 of step oeis-a002312.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a002312_R1_H2_R1

open Filter Finset
open scoped Topology Classical

-- The large-factor uniqueness argument is adapted from @NicholasWierenga.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/edf149f077ea4431ddbf8d32f11a4742a85443c7/reductions/oeis-a002312.R1.lean#L20-L28
private theorem unique_large_factor {n p q : ℕ} (hn : 1 ≤ n)
    (hp : p.Prime) (hq : q.Prime) (hpn : 2 * n ≤ p) (hqn : 2 * n ≤ q)
    (hdp : p ∣ n ^ 2 + 1) (hdq : q ∣ n ^ 2 + 1) : p = q := by
  by_contra h
  have hpq := Nat.Prime.dvd_mul_of_dvd_ne h hp hq hdp hdq
  have hle := Nat.le_of_dvd (by positivity : 0 < n ^ 2 + 1) hpq
  have hmul := Nat.mul_le_mul hpn hqn
  nlinarith

private lemma switch {n p d : ℕ} (hn : 3 ≤ n) (h : n ^ 2 + 1 = d * p) :
    n ^ 3 < p ^ 2 ↔ d ^ 2 ≤ n := by
  have he : d ^ 2 * p ^ 2 = (n ^ 2 + 1) ^ 2 := by rw [← mul_pow, ← h]
  constructor
  · intro hp
    by_contra! hd
    have hu := Nat.mul_le_mul (show n + 1 ≤ d ^ 2 by omega) hp.le
    have hs := Nat.mul_le_mul_left (n^2) hn
    nlinarith
  · intro hd
    by_contra! hp
    have hu := Nat.mul_le_mul hd hp
    nlinarith

private lemma above {x p : ℕ} (hx : 4 ≤ x) (h : x ^ 3 < p ^ 2) : 2 * x < p := by
  by_contra! he
  have := Nat.mul_le_mul_left (x^2) hx
  nlinarith [Nat.pow_le_pow_left he 2]

/-- Small n and a fixed band of cofactors are the only losses.
In the band, a large prime quotient survives every fixed finite sieve. -/
private lemma counts (x M B : ℕ) (hx : 5 ≤ x) (hm : 0 < M) (hb : B * M ≤ x) :
    let C := M ^ 3
    let A := ((Icc 3 x).filter fun n => ∃ d : ℕ, d ∣ n ^ 2 + 1 ∧ d ^ 2 ≤ n ∧
        Nat.Prime ((n ^ 2 + 1) / d))
    let S := ((Icc 3 x).filter fun n => ∃ d : ℕ, d ∣ n ^ 2 + 1 ∧ d ^ 2 ≤ n ∧ n ≤ C * d ^ 2 ∧
        ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ (n ^ 2 + 1) / d)
    let T := ((Icc 1 x ×ˢ Icc 1 (x ^ 2 + 1)).filter fun np =>
      np.2.Prime ∧ np.2 ∣ np.1 ^ 2 + 1 ∧ 2 * x < np.2 ∧ x ^ 3 < np.2 ^ 2)
    T.card ≤ A.card ∧ A.card ≤ T.card + S.card + x / M := by
  intro C A S T
  have hit {n p : ℕ} (h : (n,p) ∈ T) :
      1 ≤ n ∧ n ≤ x ∧ p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * x < p ∧ x ^ 3 < p ^ 2 := by
    obtain ⟨ht, hp⟩ := mem_filter.mp h
    exact ⟨(mem_Icc.mp (mem_product.mp ht).1).1, (mem_Icc.mp (mem_product.mp ht).1).2, hp⟩
  have unique : Set.InjOn Prod.fst (T : Set (ℕ × ℕ)) := by
    rintro ⟨n,p⟩ h ⟨m,q⟩ h' (he : n = m)
    subst m
    obtain ⟨hn, hu, hp, hd, hl, _⟩ := hit h
    obtain ⟨_, _, hq, hd', hl', _⟩ := hit h'
    exact Prod.ext rfl (unique_large_factor hn hp hq (by omega) (by omega) hd hd')
  constructor
  · rw [← card_image_of_injOn unique]
    apply card_le_card
    intro n hn
    obtain ⟨⟨m, p⟩, ht, rfl⟩ := mem_image.mp hn
    obtain ⟨hm, hu, hp, hd, hl, hpow⟩ := hit ht
    have h3 : 3 ≤ m := by
      have := Nat.le_of_dvd (by positivity : 0 < m ^ 2 + 1) hd
      by_contra! hsmall
      nlinarith
    obtain ⟨d, he⟩ := hd
    have eq : m ^ 2 + 1 = d * p := he.trans (Nat.mul_comm _ _)
    have hdpos : 0 < d := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at eq; omega)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h3, hu⟩, d, ⟨p, eq⟩, ?_, ?_⟩
    · exact (switch h3 eq).mp ((Nat.pow_le_pow_left hu 3).trans_lt hpow)
    · change Nat.Prime ((m ^ 2 + 1) / d)
      rwa [eq, Nat.mul_div_cancel_left _ hdpos]
  · have sub : A ⊆ T.image Prod.fst ∪ S ∪ Icc 1 (x / M) := by
      intro n hn
      obtain ⟨hn, d, hd, hsmall, hp⟩ := mem_filter.mp hn
      obtain ⟨hl, hu⟩ := mem_Icc.mp hn
      let p := (n ^ 2 + 1) / d
      have eq : n ^ 2 + 1 = d * p := (Nat.mul_div_cancel' hd).symm
      have hg := (switch hl eq).mpr hsmall
      by_cases hpow : x ^ 3 < p ^ 2
      · have hdv : p ∣ n ^ 2 + 1 := ⟨d, eq.trans (Nat.mul_comm _ _)⟩
        have hpu := (Nat.le_of_dvd (by positivity : 0 < n ^ 2 + 1) hdv).trans
          (Nat.add_le_add_right (Nat.pow_le_pow_left hu 2) 1)
        refine mem_union_left _ (mem_union_left _ (mem_image.mpr ⟨(n,p), ?_, rfl⟩))
        exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨by omega, hu⟩,
          mem_Icc.mpr ⟨hp.pos, hpu⟩⟩, hp, hdv, above (by omega) hpow, hpow⟩
      by_cases hs : n * M ≤ x
      · exact mem_union_right _ (mem_Icc.mpr ⟨by omega, (Nat.le_div_iff_mul_le (by omega)).mpr hs⟩)
      have hbig : B < p := by
        have hbn : B < n := lt_of_mul_lt_mul_right (hb.trans_lt (lt_of_not_ge hs)) (Nat.zero_le _)
        by_contra! hle
        have hlt : p ≤ n := by omega
        nlinarith [Nat.pow_le_pow_left hlt 2, Nat.mul_le_mul_left (n^2) (show 1 ≤ n by omega)]
      refine mem_union_left _ (mem_union_right _ (mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hl, hu⟩, d, hd, hsmall, ?_, ?_⟩))
      · have ht := Nat.mul_le_mul_left (d ^ 2)
          ((not_lt.mp hpow).trans (Nat.pow_le_pow_left (lt_of_not_ge hs).le 3))
        rw [← mul_pow, ← eq] at ht
        change n ≤ M ^ 3 * d ^ 2
        by_contra! hb'
        have hh := Nat.mul_le_mul_left (n ^ 3) hb'.le
        nlinarith
      · intro q hq hqb hdiv
        exact (ne_of_lt (hqb.trans_lt hbig)) ((Nat.prime_dvd_prime_iff_eq hq hp).mp hdiv)
    have hcard := (card_le_card sub).trans (card_union_le _ _)
    have hi := card_union_le (T.image Prod.fst) S
    rw [card_image_of_injOn unique] at hi
    simpa [Nat.card_Icc] using hcard.trans (Nat.add_le_add hi (le_refl _))

/-- A fixed sequence of inputs, with the quotient prime and the cofactor
at most the square root of the input. No moving prime cutoff remains. -/
def H1 : Prop :=
  Tendsto (fun x : ℕ =>
    (((Icc 3 x).filter fun n => ∃ d : ℕ, d ∣ n ^ 2 + 1 ∧ d ^ 2 ≤ n ∧
        Nat.Prime ((n ^ 2 + 1) / d)).card : ℝ) / x) atTop (𝓝 (Real.log (4 / 3)))

/-- In a fixed multiplicative band about the square root, impose only
finitely many local exclusions on the complementary factor. The sieve
limit B can depend on the band and the desired density. -/
def H2 : Prop :=
  ∀ C : ℕ, ∀ δ : ℝ, 0 < δ → ∃ B : ℕ, ∀ᶠ x : ℕ in atTop,
    (((Icc 3 x).filter fun n => ∃ d : ℕ, d ∣ n ^ 2 + 1 ∧ d ^ 2 ≤ n ∧ n ≤ C * d ^ 2 ∧
        ∀ q : ℕ, q.Prime → q ≤ B → ¬ q ∣ (n ^ 2 + 1) / d).card : ℝ) ≤ δ * x

theorem main : H1 → H2 → OMA.R_oeis_a002312_R1.H2 := by
  intro h1 h2
  unfold OMA.R_oeis_a002312_R1.H2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have he : 0 < ε / 4 := by positivity
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (ε / 4))
  have hm' : (0 : ℝ) < M := lt_trans (by positivity) hM
  have hm : 0 < M := by exact_mod_cast hm'
  have hinv : 1 / (M : ℝ) < ε / 4 := by
    rw [div_lt_iff₀ hm', mul_comm]
    exact (div_lt_iff₀ he).mp hM
  obtain ⟨B, hs⟩ := h2 (M ^ 3) (ε / 4) he
  unfold H1 at h1
  filter_upwards [Metric.tendsto_nhds.mp h1 (ε / 4) he, hs, eventually_ge_atTop 5,
    eventually_ge_atTop (B * M)] with x ha hb hx hbm
  have hx' : (0 : ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hc := counts x M B hx hm hbm
  dsimp only at hc
  obtain ⟨hu, hl⟩ := hc
  have hdiv : ((x / M : ℕ) : ℝ) ≤ ε / 4 * x := by
    calc
      _ ≤ (x : ℝ) / M := by
        apply (le_div_iff₀ hm').mpr
        exact_mod_cast Nat.div_mul_le_self x M
      _ = 1 / (M : ℝ) * x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hinv.le hx'.le
  rw [Real.dist_eq, abs_lt, lt_sub_iff_add_lt, sub_lt_iff_lt_add,
    lt_div_iff₀ hx', div_lt_iff₀ hx'] at ha ⊢
  have castLe {a b : ℕ} (h : a ≤ b) : (a : ℝ) ≤ (b : ℝ) := by exact_mod_cast h
  have hle := castLe hl
  have hge := castLe hu
  push_cast at hle
  constructor <;> linarith only [ha.1, ha.2, hb, hdiv, hle, hge, mul_pos hε hx']

end OMA.R_oeis_a002312_R1_H2_R1
