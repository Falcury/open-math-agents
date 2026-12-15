import OMAReductions.R_mo_460921_R1

-- Reduction mo-460921.R1.H2.R1 of step mo-460921.R1.H2
-- Credit: @Falcury

namespace OMA.R_mo_460921_R1_H2_R1

open Finset SimpleGraph OMA.S_mo_460921

-- Peel whenever one column covers d unserved rows. The final rows
-- form a limited packing in the original residual set.
private theorem peel {n : ℕ} (C : Fin n → Finset (Fin n)) (d : ℕ) (hd : 0 < d)
    (R : Finset (Fin n)) :
    ∃ B U : Finset (Fin n), U ⊆ R ∧ B.card * d + U.card ≤ R.card ∧
      (∀ x, (U ∩ C x).card < d) ∧ (∀ v ∈ R, v ∈ U ∨ ∃ x ∈ B, v ∈ C x) := by
  classical
  induction R using (measure fun S : Finset (Fin n) => S.card).wf.induction with
  | h R ih =>
    by_cases small : ∀ x, (R ∩ C x).card < d
    · exact ⟨∅, R, Subset.rfl, by simp, small, fun _ hv => Or.inl hv⟩
    push Not at small
    obtain ⟨x,hx⟩ := small
    have split := card_sdiff_add_card_inter R (C x)
    obtain ⟨B,U,hU,hcost,hstop,hcover⟩ :=
      ih (R \ C x) (show (R \ C x).card < R.card by omega)
    refine ⟨insert x B,U,hU.trans sdiff_subset,?_,hstop,?_⟩
    · have hsize := Nat.mul_le_mul_right d (card_insert_le x B)
      rw [Nat.add_mul, one_mul] at hsize
      omega
    · intro v hv
      by_cases h : v ∈ C x
      · exact Or.inr ⟨x, mem_insert_self _ _, h⟩
      rcases hcover v (mem_sdiff.mpr ⟨hv,h⟩) with hu | ⟨y,hy,he⟩
      · exact Or.inl hu
      · exact Or.inr ⟨y, mem_insert_of_mem hy, he⟩

private theorem overlap {n m : ℕ} (A B : Set (Fin m → Fin n))
    (ha : n^m < 2 * A.ncard) (hb : n^m < 2 * B.ncard) : ∃ f, f ∈ A ∧ f ∈ B := by
  classical
  by_contra hn
  have he : A ∩ B = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun f hf => hn ⟨f,hf⟩
  have h := Set.ncard_union_add_ncard_inter A B
  rw [he, Set.ncard_empty] at h
  have ht := Set.ncard_le_ncard (Set.subset_univ (A ∪ B))
  rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fun,
    Fintype.card_fin, Fintype.card_fin] at ht
  omega

private theorem logBudget (k n : ℕ) (hn : k+1 ≤ n)
    (hlog : (10:ℝ)^10 + 3 ≤ Real.log k) :
    let m := ⌈(Real.log k - (10:ℝ)^10 - 3) * n / (k+1)⌉₊
    (m : ℝ) + n / ((k:ℝ)+1) + n / ((k:ℝ)+1) ≤
      (Real.log k - (10:ℝ)^10)*n/(k+1) := by
  have ha : 0 ≤ Real.log k - (10:ℝ)^10 - 3 := by linarith
  have hc := Nat.ceil_lt_add_one
    (by positivity : 0 ≤ (Real.log k - (10:ℝ)^10 - 3) * n / (k+1))
  have hs : (1:ℝ) ≤ n / ((k:ℝ)+1) := by
    rw [le_div_iff₀ (by positivity), one_mul]
    exact_mod_cast hn
  dsimp only
  calc
    _ ≤ ((Real.log k - (10:ℝ)^10 - 3) * n / (k+1) + n / ((k:ℝ)+1)) +
        n / ((k:ℝ)+1) + n / ((k:ℝ)+1) :=
      add_le_add_left (add_le_add_left (hc.le.trans (add_le_add_right hs _)) _) _
    _ = _ := by ring

/-- First moment of the number of unserved rows, with slack for a
strict majority. The threshold d is absolute, independent of k and n. -/
def H1 : Prop :=
  ∃ d : ℕ, 0 < d ∧ ∃ K : ℕ, ∀ k ≥ K, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.minDegree = k → k+1 ≤ n →
    let m := ⌈(Real.log k - (10:ℝ)^10 - 3) * n / (k+1)⌉₊
    n^m < 2 * {f : Fin m → Fin n |
      ((univ.filter fun v => ∀ j, f j ∉ insert v (G.neighborFinset v)).card : ℝ) ≤
        d * ((n:ℝ)/(k+1))}.ncard

/-- Structural input. After the same sample, bound the largest residual
set with fewer than d hits in each closed neighbourhood. The threshold k
may depend on d. This asks for a packing estimate, with no covering witness. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ K : ℕ, ∀ k ≥ K, ∀ (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj], G.minDegree = k → (∃ v, k < G.degree v) →
    (∀ x y, G.Adj x y → G.degree x=k ∨ G.degree y=k) →
    let b : ℝ := (Real.log k - (10:ℝ)^10)*n/(k+1)
    (∀ F : Finset (Finset (Fin n)), (∀ B∈F, B.Nonempty) →
      (∀ v, ∃ B∈F, B⊆insert v (G.neighborFinset v)) →
        b < F.card ∧ ∀ w : Fin n → ℝ, (∀ v, 0≤w v) → (∀ B∈F, 1≤∑ v∈B,w v) →
          let W := ∑ v,w v
          0<W → W≤F.card → b<W*(1+Real.log (F.card/W))) →
    let m := ⌈(Real.log k - (10:ℝ)^10 - 3) * n / (k+1)⌉₊
    n^m < 2 * {f : Fin m → Fin n | ∀ U : Finset (Fin n),
      (∀ v ∈ U, ∀ j, f j ∉ insert v (G.neighborFinset v)) →
      (∀ x, (U ∩ insert x (G.neighborFinset x)).card < d) →
      (U.card : ℝ) ≤ n / ((k:ℝ)+1)}.ncard

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 → OMA.R_mo_460921_R1.H2 := by
  classical
  rintro ⟨d,hd,K₁,h₁⟩ hp
  obtain ⟨K₂,h₂⟩ := hp d hd
  refine ⟨max (max K₁ K₂) ⌈Real.exp ((10:ℝ)^10+3)⌉₊, ?_⟩
  intro k hk n G inst hdeg hirr hedge b hsurv
  obtain ⟨⟨hk₁,hk₂⟩,hexp⟩ := (max_le_iff.trans (and_congr_left' max_le_iff)).mp hk
  have hlog : (10:ℝ)^10 + 3 ≤ Real.log k := by
    have he := (Nat.le_ceil (Real.exp ((10:ℝ)^10+3))).trans (Nat.cast_le.mpr hexp)
    rw [← Real.log_exp ((10:ℝ)^10+3)]
    exact Real.log_le_log (Real.exp_pos _) he
  have hn : k + 1 ≤ n := by
    obtain ⟨v,hv⟩ := hirr
    have hl := card_le_univ (G.neighborFinset v)
    rw [G.card_neighborFinset_eq_degree, Fintype.card_fin] at hl
    omega
  let m := ⌈(Real.log k - (10:ℝ)^10 - 3) * n / (k+1)⌉₊
  let C := fun x => insert x (G.neighborFinset x)
  obtain ⟨f,hsmall,hpack⟩ := overlap _ _ (h₁ k hk₁ n G hdeg hn)
    (h₂ k hk₂ n G hdeg hirr hedge hsurv)
  let R := univ.filter fun v => ∀ j, f j ∉ C v
  obtain ⟨B,U,hU,hcost,hstop,hcover⟩ := peel C d hd R
  have hu : (U.card : ℝ) ≤ n / ((k:ℝ)+1) :=
    hpack U (fun v hv => (mem_filter.mp (hU hv)).2) hstop
  have hb : (B.card : ℝ) ≤ n / ((k:ℝ)+1) := by
    apply le_of_mul_le_mul_left _ (by exact_mod_cast hd : (0:ℝ) < d)
    have hbr : d * B.card ≤ R.card := by rw [Nat.mul_comm]; omega
    exact le_trans (by exact_mod_cast hbr : (d:ℝ) * B.card ≤ R.card) hsmall
  let A := univ.image f
  refine ⟨A ∪ B ∪ U, ?_, ?_⟩
  · intro v
    by_cases h : v ∈ R
    · rcases hcover v h with hv | ⟨x,hx,he⟩
      · exact Or.inl (mem_union_right _ hv)
      rcases mem_insert.mp he with rfl | ha
      · exact Or.inl (mem_union_left _ (mem_union_right _ hx))
      · exact Or.inr ⟨x,mem_union_left _ (mem_union_right _ hx), (G.mem_neighborFinset _ _).mp ha⟩
    · have hm : ¬ ∀ j, f j ∉ C v := fun he => h (mem_filter.mpr ⟨mem_univ _,he⟩)
      push Not at hm
      obtain ⟨j,hj⟩ := hm
      have ha : f j ∈ A ∪ B ∪ U :=
        mem_union_left _ (mem_union_left _ (mem_image_of_mem f (mem_univ j)))
      rcases mem_insert.mp hj with he | he
      · exact Or.inl (he ▸ ha)
      · exact Or.inr ⟨f j,ha,((G.mem_neighborFinset _ _).mp he).symm⟩
  · have ha : A.card ≤ m := card_image_le.trans (by simp [m])
    have he : (A ∪ B ∪ U).card ≤ m + B.card + U.card := by
      have := card_union_le A B
      have := card_union_le (A ∪ B) U
      omega
    apply le_trans (Nat.cast_le.mpr he)
    rw [Nat.cast_add, Nat.cast_add]
    exact (add_le_add (add_le_add le_rfl hb) hu).trans (logBudget k n hn hlog)

end OMA.R_mo_460921_R1_H2_R1
