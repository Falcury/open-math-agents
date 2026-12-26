import OMAReductions.R_oeis_a060266_R1

-- Reduction oeis-a060266.R1.H1.R1 of step oeis-a060266.R1.H1
-- Credit: @Falcury

/-
Two distributional questions suffice for Rocchelli's conjecture (A060266).
H1 is the probability of zero primes at each fixed logarithmic scale,
with even left endpoints. H2 is only an upper bound on the cubic moment
of consecutive gaps. Neither estimate is proved here.

Each even starting point is charged to its preceding prime, including
the prime itself when the starting point is 2. A gap of size g can
receive at most g charges of squared size at most g². The last gap
is included even if it runs beyond 2n. This gives a common integrable
majorant (1+C)/(1+t²) for the normalized survival functions, so dominated
convergence applies without assuming uniformity in t in the void law.
-/

namespace OMA.R_oeis_a060266_R1_H1_R1

open Filter Topology MeasureTheory Finset OMA.S_oeis_a060266

lemma gap_charge (n : ℕ) :
    (∑ k ∈ Icc 1 n, (a k)^2) ≤ ∑ p ∈ (Icc 2 (2*n)).filter Nat.Prime,
      (Nat.find (Nat.exists_infinite_primes (p+1)) - p)^3 := by
  let q (p : ℕ) := Nat.find (Nat.exists_infinite_primes (p+1))
  let P := (Icc 2 (2*n)).filter Nat.Prime
  let W (p : ℕ) := (Icc 1 n).filter fun k => p ≤ 2*k ∧ 2*k < q p
  have cov : ∀ k ∈ Icc 1 n, ∃ p ∈ P, k ∈ W p := by
    intro k hk
    obtain ⟨hl,hu⟩ := mem_Icc.mp hk
    let V := (Icc 2 (2*k)).filter Nat.Prime
    have ne : V.Nonempty := ⟨2,mem_filter.mpr ⟨mem_Icc.mpr ⟨le_rfl,by omega⟩,Nat.prime_two⟩⟩
    let p := V.max' ne
    have hm : p ∈ V := max'_mem _ _
    obtain ⟨hI,hp⟩ := mem_filter.mp hm
    obtain ⟨h2,hpk⟩ := mem_Icc.mp hI
    refine ⟨p,mem_filter.mpr ⟨mem_Icc.mpr ⟨h2,by omega⟩,hp⟩,mem_filter.mpr ⟨hk,hpk,?_⟩⟩
    have hs : p+1 ≤ q p ∧ (q p).Prime := Nat.find_spec (Nat.exists_infinite_primes (p+1))
    by_contra! h
    have he : q p ∈ V := mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega,h⟩,hs.2⟩
    exact (show p < q p from hs.1).not_ge (le_max' _ _ he)
  have hc : ∀ p, (W p).card ≤ q p - p := by
    intro p
    have sub : (W p).image (fun k => 2*k) ⊆ Ico p (q p) := by
      intro i hi
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hi
      exact mem_Ico.mpr (mem_filter.mp hk).2
    have ht := card_le_card sub
    rw [card_image_of_injective _ (by intro i j h; dsimp at h; omega),Nat.card_Ico] at ht
    exact ht
  change _ ≤ ∑ p ∈ P, (q p-p)^3
  calc
    _ ≤ ∑ k ∈ Icc 1 n, ∑ p ∈ P, (if p ≤ 2*k ∧ 2*k < q p then (a k)^2 else 0) := by
      refine sum_le_sum fun k hk => ?_
      obtain ⟨p,hp,hk'⟩ := cov k hk
      have h := single_le_sum (f := fun p => if p ≤ 2*k ∧ 2*k < q p then (a k)^2 else 0)
        (fun _ _ => Nat.zero_le _) hp
      rwa [if_pos (mem_filter.mp hk').2] at h
    _ ≤ _ := by
      rw [sum_comm]
      refine sum_le_sum fun p _ => ?_
      rw [← sum_filter]
      change (∑ k ∈ W p, (a k)^2) ≤ _
      calc
        _ ≤ ∑ _k ∈ W p, (q p-p)^2 := by
          refine sum_le_sum fun k hk => Nat.pow_le_pow_left ?_ 2
          obtain ⟨hp,hq⟩ := (mem_filter.mp hk).2
          have hpr : (q p).Prime := (Nat.find_spec (Nat.exists_infinite_primes (p+1))).2
          have h := Nat.find_min' (Nat.exists_infinite_primes (2*k+1)) ⟨hq,hpr⟩
          unfold a
          omega
        _ = (W p).card * (q p-p)^2 := by simp
        _ ≤ (q p-p) * (q p-p)^2 := Nat.mul_le_mul_right _ (hc p)
        _ = _ := by ring

lemma no_prime_iff (k n : ℕ) (hn : 2 ≤ n) (t : ℝ) :
    (∀ p : ℕ, p.Prime → 2*k < p → t * Real.log n < (p : ℝ) - 2*k) ↔
      t < (a k : ℝ) / Real.log n := by
  have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n from hn))
  rw [lt_div_iff₀ hlog]
  let q := Nat.find (Nat.exists_infinite_primes (2*k+1))
  have hs : 2*k+1 ≤ q ∧ q.Prime := Nat.find_spec (Nat.exists_infinite_primes (2*k+1))
  have he : (a k : ℝ) = (q : ℝ) - 2*k := by
    change ((q - 2*k : ℕ) : ℝ) = _
    rw [Nat.cast_sub (by omega),Nat.cast_mul,Nat.cast_ofNat]
  rw [he]
  refine ⟨fun h => h q hs.2 hs.1, ?_⟩
  intro h p hp hk
  have le : q ≤ p := Nat.find_min' (Nat.exists_infinite_primes (2*k+1)) ⟨hk,hp⟩
  exact h.trans_le (sub_le_sub (Nat.cast_le.mpr le) le_rfl)

lemma interval_integrable (x : ℝ) :
    Integrable ((Set.Ioo 0 x).indicator (fun _ => (1:ℝ))) (volume.restrict (Set.Ioi 0)) := by
  apply Integrable.restrict
  rw [integrable_indicator_iff measurableSet_Ioo]
  exact integrableOn_const (measure_Ioo_lt_top.ne)

lemma survival_integral (n : ℕ) (X : ℕ → ℝ) (hx : ∀ i, 0 ≤ X i) :
    (∫ t in Set.Ioi (0 : ℝ),
      (∑ k ∈ Icc 1 n, (Set.Ioo 0 (X k)).indicator (fun _ => (1:ℝ)) t) / n) =
        (∑ k ∈ Icc 1 n, X k) / n := by
  rw [integral_div,integral_finsetSum _ (fun k _ => interval_integrable (X k))]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [setIntegral_indicator measurableSet_Ioo,
    Set.inter_eq_self_of_subset_right (fun _ h => h.1),setIntegral_const]
  rw [Real.volume_real_Ioo_of_le (hx k)]
  simp

lemma survival_bound (n : ℕ) (hn : 0 < (n : ℝ)) (X : ℕ → ℝ) (t C : ℝ) (ht : 0 < t)
    (h : ∑ k ∈ Icc 1 n, (X k)^2 ≤ C*n) :
    ‖(∑ k ∈ Icc 1 n, (Set.Ioo 0 (X k)).indicator (fun _ => (1:ℝ)) t) / n‖ ≤
      (1+C) * (1+t^2)⁻¹ := by
  have pos : 0 ≤ ∑ k ∈ Icc 1 n, (Set.Ioo 0 (X k)).indicator (fun _ => (1:ℝ)) t :=
    sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
  rw [Real.norm_eq_abs,abs_of_nonneg (div_nonneg pos hn.le),← div_eq_mul_inv,
    div_le_div_iff₀ hn (by positivity),sum_mul]
  calc
    _ ≤ ∑ k ∈ Icc 1 n, (1+(X k)^2) := by
      refine sum_le_sum fun k _ => ?_
      by_cases hk : t ∈ Set.Ioo 0 (X k)
      · rw [Set.indicator_of_mem hk,one_mul]
        have hsq := pow_le_pow_left₀ ht.le hk.2.le 2
        linarith
      · rw [Set.indicator_of_notMem hk,zero_mul]
        positivity
    _ ≤ _ := by
      rw [sum_add_distrib]
      have h1 : (∑ _k ∈ Icc 1 n, (1:ℝ)) = n := by simp
      rw [h1]
      linarith

/-- Limiting empty-interval frequency at each fixed logarithmic scale. -/
def H1 : Prop := by
  classical
  exact ∀ t : ℝ, 0 < t →
    Tendsto (fun n : ℕ =>
      (((Icc 1 n).filter (fun k => ∀ p : ℕ, p.Prime → 2*k < p →
        t * Real.log n < (p : ℝ) - 2*k)).card : ℝ) / n) atTop (𝓝 (Real.exp (-t)))

/-- Cubic gap bound up to the left endpoint 2n, including the last gap. -/
def H2 : Prop :=
  ∃ C : ℝ, ∀ᶠ n : ℕ in atTop,
    (∑ p ∈ (Icc 2 (2*n)).filter Nat.Prime,
      ((Nat.find (Nat.exists_infinite_primes (p+1)) - p : ℕ) : ℝ)^3) ≤
        C * n * (Real.log n)^2

theorem main : H1 → H2 → OMA.R_oeis_a060266_R1.H1 := by
  classical
  intro hv hm
  obtain ⟨C,hC⟩ := hm
  let X (n k : ℕ) := (a k : ℝ) / Real.log n
  let F (n : ℕ) (t : ℝ) :=
    (∑ k ∈ Icc 1 n, (Set.Ioo 0 (X n k)).indicator (fun _ => (1:ℝ)) t) / n
  have lim : Tendsto (fun n => ∫ t in Set.Ioi (0 : ℝ), F n t) atTop
      (𝓝 (∫ t in Set.Ioi (0 : ℝ), Real.exp (-t))) := by
    refine tendsto_integral_filter_of_dominated_convergence (F := F)
      (fun t => (1+C) * (1+t^2)⁻¹) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun n =>
        ((integrable_finsetSum (Icc 1 n)
          (fun k _ => interval_integrable (X n k))).div_const (n:ℝ)).aestronglyMeasurable
    · filter_upwards [hC, eventually_ge_atTop 2] with n hn hn2
      have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n from hn2)
      have hlog := Real.log_pos hn'
      have hgap : (∑ k ∈ Icc 1 n, (a k : ℝ)^2) ≤
          ∑ p ∈ (Icc 2 (2*n)).filter Nat.Prime,
            ((Nat.find (Nat.exists_infinite_primes (p+1)) - p : ℕ) : ℝ)^3 := by
        exact_mod_cast gap_charge n
      have hsq : ∑ k ∈ Icc 1 n, (X n k)^2 ≤ C*n := by
        simp only [X,div_pow,← Finset.sum_div]
        exact (div_le_iff₀ (by positivity)).mpr (hgap.trans hn)
      filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      exact survival_bound n (by linarith) (X n) t C ht hsq
    · exact (integrable_inv_one_add_sq.const_mul (1+C)).restrict
    · filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht
      refine (hv t ht).congr' ?_
      filter_upwards [eventually_ge_atTop 2] with n hn
      dsimp only [F]
      congr 1
      rw [← Finset.sum_boole]
      refine sum_congr rfl fun k _ => ?_
      simp only [Set.indicator,Set.mem_Ioo,show 0 < t from ht,true_and,no_prime_iff k n hn t,X]
  rw [integral_exp_neg_Ioi_zero] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hlog := Real.log_pos (show (1:ℝ) < n by exact_mod_cast (show 1 < n from hn))
  have hx : ∀ k, 0 ≤ X n k := fun k => div_nonneg (by positivity) hlog.le
  dsimp only [F]
  rw [survival_integral n (X n) hx]
  simp only [X,← Finset.sum_div]
  ring

end OMA.R_oeis_a060266_R1_H1_R1
