import OMAStatements.S_oeis_a038589

-- Reduction oeis-a038589.R3 of A038589: Sizes of successive clusters in hexagonal lattice A_2 centered at lattice point.
-- Credit: @Falcury
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a038589_R3

open Filter Asymptotics OMA.S_oeis_a038589

-- Exactly one of x,y,x+y is even unless all three are. Each of the
-- three even slices is a copy of the diagonal form u² + 3v².
lemma triple_count (n : ℕ) :
    a (4*n) + 2 * a n = 3 * Set.ncard
      {p : ℤ × ℤ | p.1 ^ 2 + 3 * p.2 ^ 2 ≤ ((4*n : ℕ) : ℤ)} := by
  let S := {p : ℤ × ℤ | p.1 ^ 2 + p.1 * p.2 + p.2 ^ 2 ≤ ((4*n : ℕ) : ℤ)}
  let D := {p : ℤ × ℤ | p.1 ^ 2 + 3 * p.2 ^ 2 ≤ ((4*n : ℕ) : ℤ)}
  let X := {p ∈ S | 2 ∣ p.1}
  let Y := {p ∈ S | 2 ∣ p.2}
  let Z := {p ∈ S | 2 ∣ p.1 + p.2}
  have fin : S.Finite := by
    refine ((Set.finite_Icc (-(4 * (n : ℤ) + 1)) (4 * n + 1)).prod
      (Set.finite_Icc (-(4 * (n : ℤ) + 1)) (4 * n + 1))).subset ?_
    rintro ⟨x,y⟩ h
    change x ^ 2 + x*y + y^2 ≤ ((4*n : ℕ) : ℤ) at h
    push_cast at h
    have h₁ : x^2 ≤ 8*(n : ℤ) := by nlinarith [sq_nonneg (x + y)]
    have h₂ : y^2 ≤ 8*(n : ℤ) := by nlinarith [sq_nonneg (x + y)]
    have hn' : 0 ≤ (n : ℤ) := by omega
    simp only [Set.mem_prod, Set.mem_Icc]
    constructor <;> constructor <;> nlinarith
  have fx : X.Finite := fin.subset fun _ h => h.1
  have fy : Y.Finite := fin.subset fun _ h => h.1
  have fz : Z.Finite := fin.subset fun _ h => h.1
  have xs : X.ncard = Y.ncard := by
    apply Set.ncard_congr (fun p _ => (p.2, p.1))
    · rintro ⟨x,y⟩ ⟨h,hx⟩
      exact ⟨by simpa [S, mul_comm, add_comm, add_left_comm, add_assoc] using h, hx⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ h
      simpa [and_comm] using h
    · rintro ⟨x,y⟩ ⟨h,hy⟩
      exact ⟨(y,x), ⟨by simpa [S, mul_comm, add_comm, add_left_comm, add_assoc] using h,
        hy⟩, rfl⟩
  have zs : Z.ncard = Y.ncard := by
    apply Set.ncard_congr (fun p _ => (p.1, -p.1 - p.2))
    · rintro ⟨x,y⟩ ⟨h,hz⟩
      simp only [S, Set.mem_ofPred_eq] at h
      exact ⟨by simp only [S, Set.mem_ofPred_eq]; linarith, by dsimp at *; omega⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ h
      simp only [Prod.mk.injEq] at *
      omega
    · rintro ⟨x,y⟩ ⟨h,hy⟩
      simp only [S, Set.mem_ofPred_eq] at h
      refine ⟨(x, -x-y), ⟨?_, ?_⟩, ?_⟩
      · simp only [S, Set.mem_ofPred_eq]; linarith
      · dsimp at *; omega
      · simp
  have yd : D.ncard = Y.ncard := by
    apply Set.ncard_congr (fun p _ => (p.1 - p.2, 2 * p.2))
    · rintro ⟨u,v⟩ h
      simp only [D, Set.mem_ofPred_eq] at h
      exact ⟨by simp only [S, Set.mem_ofPred_eq]; linarith, dvd_mul_right _ _⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ h
      simp only [Prod.mk.injEq] at *
      omega
    · rintro ⟨x,y⟩ ⟨h, v, hv⟩
      change y = 2*v at hv
      subst y
      simp only [S, Set.mem_ofPred_eq] at h
      refine ⟨(x+v,v), ?_, by simp⟩
      simp only [D, Set.mem_ofPred_eq]; linarith
  have xy : a n = (X ∩ Y).ncard := by
    unfold a
    apply Set.ncard_congr (fun p _ => (2 * p.1, 2 * p.2))
    · rintro ⟨u,v⟩ h
      simp only [Set.mem_ofPred_eq] at h
      have hh : (2*u,2*v) ∈ S := by
        simp only [S, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat]; linarith
      exact ⟨⟨hh, dvd_mul_right _ _⟩, ⟨hh, dvd_mul_right _ _⟩⟩
    · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ h
      simp only [Prod.mk.injEq] at *
      omega
    · rintro ⟨x,y⟩ ⟨⟨h,u,hu⟩,⟨_,v,hv⟩⟩
      change x = 2*u at hu
      change y = 2*v at hv
      subst x y
      refine ⟨(u,v), ?_, rfl⟩
      simp only [S, Set.mem_ofPred_eq, Nat.cast_mul, Nat.cast_ofNat] at h ⊢
      linarith
  have cover : X ∪ Y ∪ Z = S := by
    ext ⟨x,y⟩
    simp only [X, Y, Z, Set.mem_union, Set.mem_ofPred_eq]
    by_cases h : (x,y) ∈ S <;> simp [h]; omega
  have inter : (X ∪ Y) ∩ Z = X ∩ Y := by
    ext ⟨x,y⟩
    simp only [X, Y, Z, Set.mem_union, Set.mem_inter_iff, Set.mem_ofPred_eq]
    by_cases h : (x,y) ∈ S <;> simp [h]; omega
  have h₁ := Set.ncard_union_add_ncard_inter X Y fx fy
  have h₂ := Set.ncard_union_add_ncard_inter (X ∪ Y) Z (fx.union fy) fz
  rw [cover, inter] at h₂
  change S.ncard + 2 * a n = 3 * D.ncard
  omega

-- Invert the dilation recurrence from large scales. An excess of δ over
-- the barrier at n forces an excess of at least 2^k δ at every 4^k n.
lemma propagate (E F : ℕ → ℝ) (recurrence : ∀ n, E (4*n) + 2 * E n = F n)
    (seed : ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → ∃ k : ℕ, |E (4^k*n)| ≤ 2^k * δ)
    (α : ℝ) (hα : α < 1 / 2) (C : ℝ) (hC : 0 ≤ C)
    (hF : ∀ n : ℕ, 0 < n → |F n| ≤ C * (n : ℝ) ^ α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n : ℕ, 0 < n → |E n| ≤ B * (n : ℝ) ^ α := by
  have ha : (4 : ℝ) ^ α < 2 := by
    have := Real.rpow_lt_rpow_of_exponent_lt (show (1 : ℝ) < 4 by norm_num) hα
    rw [← Real.sqrt_eq_rpow] at this
    norm_num at this
    exact this
  let B := C / (2 - (4 : ℝ) ^ α)
  have hB : 0 ≤ B := div_nonneg hC (by linarith)
  have hBC : B * (2 - (4 : ℝ) ^ α) = C := div_mul_cancel₀ _ (by linarith)
  refine ⟨B,hB,fun n hn => ?_⟩
  by_contra! h
  let δ := (|E n| - B * (n : ℝ)^α) / 2
  obtain ⟨k,hk⟩ := seed n hn δ (by unfold δ; linarith)
  have grow (j : ℕ) :
      B * ((↑(4^j*n : ℕ) : ℝ)^α) + 2^j * δ < |E (4^j*n)| := by
    induction j with
    | zero =>
      simp only [pow_zero, one_mul]
      unfold δ
      linarith
    | succ j ih =>
      rw [pow_succ' (4 : ℕ), mul_assoc, Nat.cast_mul, Nat.cast_ofNat,
        Real.mul_rpow (by norm_num) (by positivity), pow_succ' (2 : ℝ)]
      have ht : 2 * |E (4^j*n)| ≤ |F (4^j*n)| + |E (4*(4^j*n))| := by
        rw [← recurrence]
        generalize E (4*(4^j*n)) = x
        generalize E (4^j*n) = y
        cases le_total 0 y with
        | inl hy => rw [abs_of_nonneg hy]; linarith [le_abs_self (x + 2*y), neg_le_abs x]
        | inr hy => rw [abs_of_nonpos hy]; linarith [neg_le_abs (x + 2*y), le_abs_self x]
      linarith only [ih,ht,hF (4^j*n) (by positivity),
        congrArg (fun z : ℝ => z * (↑(4^j*n : ℕ) : ℝ)^α) hBC]
  exact (grow k).not_ge (hk.trans (le_add_of_nonneg_left (by positivity)))

-- A loss of one extra power of N in every moment is harmless.
lemma from_moments (F : ℕ → ℝ)
    (bounds : ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
      ∑ i ∈ Finset.range (N+1), |F i| ^ (4*k) ≤ C * (N : ℝ) ^ (k+2))
    (δ : ℝ) (hδ : 0 < δ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 0 < n → |F n| ≤ C * (n : ℝ) ^ (1/4 + δ) := by
  obtain ⟨k, hk⟩ := exists_nat_gt (1 / δ)
  have hk' : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr (by
    rintro rfl
    simp only [Nat.cast_zero] at hk
    exact (not_lt_of_ge (by positivity)) hk)
  obtain ⟨C,hC,h⟩ := bounds k hk'
  refine ⟨C, by linarith, fun n hn => ?_⟩
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have he : (↑(k+2 : ℕ) : ℝ) ≤ (1/4 + δ) * (↑(4*k : ℕ) : ℝ) := by
    push_cast
    linarith [(div_lt_iff₀ hδ).mp hk]
  have hp : (n : ℝ)^(k+2) ≤ ((n : ℝ) ^ (1/4 + δ)) ^ (4*k) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul_natCast (by positivity)]
    exact Real.rpow_le_rpow_of_exponent_le hn' he
  have hc : C ≤ C ^ (4*k) := le_self_pow₀ hC (by omega)
  apply le_of_pow_le_pow_left₀ (show 4*k ≠ 0 by omega) (by positivity)
  rw [mul_pow]
  exact (Finset.single_le_sum (f := fun i => |F i| ^ (4*k))
    (fun i _ => by positivity) (Finset.mem_range.mpr (Nat.lt_succ_self n))).trans
      ((h n hn).trans (mul_le_mul hc hp (by positivity) (by linarith)))

-- Mean bounds for a diagonal quadratic form. The constant may depend
-- on the moment, and no asymptotic formula for a moment is needed.
def H1 : Prop :=
  let D := fun n : ℕ => Set.ncard {p : ℤ × ℤ | p.1 ^ 2 + 3 * p.2 ^ 2 ≤ n}
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 1 ≤ N →
    ∑ i ∈ Finset.range (N+1),
      |3 * (D (4*i) : ℝ) - 12 * Real.pi / Real.sqrt 3 * i| ^ (4*k) ≤
        C * (N : ℝ) ^ (k+2)

-- A weak condition at the perimeter scale, separately on each orbit.
-- For instance, any uniform power saving over the perimeter suffices.
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ∀ δ : ℝ, 0 < δ → ∃ k : ℕ,
    |(a (4^k*n) : ℝ) - 2 * Real.pi / Real.sqrt 3 * (↑(4^k*n : ℕ) : ℝ)| ≤ 2^k * δ

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a038589.main := by
  intro moments seed ε hε
  let E := fun n : ℕ => (a n : ℝ) - 2 * Real.pi / Real.sqrt 3 * n
  let D := fun n : ℕ => Set.ncard {p : ℤ × ℤ | p.1 ^ 2 + 3 * p.2 ^ 2 ≤ n}
  let F := fun n : ℕ => 3 * (D (4*n) : ℝ) - 12 * Real.pi / Real.sqrt 3 * n
  have recurrence (n : ℕ) : E (4*n) + 2 * E n = F n := by
    have hc : (a (4*n) : ℝ) + 2 * a n = 3 * (D (4*n) : ℝ) := by
      exact_mod_cast triple_count n
    dsimp only [E, F]
    rw [Nat.cast_mul, Nat.cast_ofNat, ← hc]
    ring
  let δ : ℝ := min ε (1/8)
  have hδ : 0 < δ := lt_min hε (by norm_num)
  have hα : 1/4 + δ < 1/2 := by linarith [show δ ≤ 1/8 from min_le_right _ _]
  obtain ⟨C,hC,hF⟩ := from_moments F moments δ hδ
  obtain ⟨B,hB,h⟩ := propagate E F recurrence seed _ hα C hC hF
  apply Asymptotics.IsBigO.of_bound B
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  exact (h n hn).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn)
      (add_le_add_right (show δ ≤ ε from min_le_left _ _) _)) hB)

end OMA.R_oeis_a038589_R3
