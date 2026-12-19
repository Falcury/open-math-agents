import OMAReductions.R_Erdos423_erdos_423_R3

/-! A prime-length second moment for the Hofstadter sequence.
Divergence of the prime harmonic sum forces arbitrarily large mean multiplicity
under a linear growth bound. An off-diagonal collision estimate then rules
out a positive density of holes, even before intersecting the two windows. -/

-- Reduction Erdos423.erdos_423.R3.H2.R2 of step Erdos423.erdos_423.R3.H2
-- Credit: @Falcury

namespace OMA.R_Erdos423_erdos_423_R3_H2_R2

open Erdos423 Finset Filter
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/07bdf2e553413c7e5d7d3a51d80f0886a5b523d5/reductions/Erdos423.erdos_423.R3.lean#L46-L72
private lemma block_mem {a : ℕ → ℕ} (ha : IsHofstadterSeq a) {i j : ℕ}
    (hi : 1 ≤ i) (hij : i < j) : (∑ l ∈ Icc i j, a l) ∈ (Set.range fun i : ℕ => a (i + 1)) := by
  let x := ∑ l ∈ Icc i j, a l
  have hxj : a j < x := by
    have hsub : ({i, j} : Finset ℕ) ⊆ Icc i j := by
      intro k hk
      rcases mem_insert.mp hk with rfl | hk
      · exact mem_Icc.mpr ⟨le_rfl, hij.le⟩
      · rw [mem_singleton] at hk
        subst k
        exact mem_Icc.mpr ⟨hij.le, le_rfl⟩
    have h := sum_le_sum_of_subset (f := a) hsub
    rw [sum_pair hij.ne] at h
    have hpos := ha.le_apply i hi
    change a i + a j ≤ x at h
    omega
  have hex : ∃ n : ℕ, x ≤ a (n + 1) := ⟨x, by have := ha.le_apply (x + 1) (by omega); omega⟩
  let n := Nat.find hex
  have hn : x ≤ a (n + 1) := Nat.find_spec hex
  have hjn : j < n + 1 := (ha.lt_iff_lt (by omega) (by omega)).mp (hxj.trans_le hn)
  have hprev : a n < x := by
    have h : ¬ x ≤ a (n - 1 + 1) := Nat.find_min hex (show n - 1 < n by omega)
    rwa [show n - 1 + 1 = n by omega, not_le] at h
  by_contra hm
  have hlt : x < a (n + 1) := lt_of_le_of_ne hn (fun h => hm ⟨n, h.symm⟩)
  have hgreedy := (ha.2.2 (n + 1) (by omega)).2.2 x (by simpa using hprev) hlt
  exact hgreedy ⟨i, j, hi, by omega, by omega, rfl⟩

private lemma primesLarge (M : ℝ) :
    ∃ P : Finset Nat.Primes, M ≤ ∑ p ∈ P, (1 : ℝ) / (p.val : ℝ) := by
  by_contra! h
  exact Nat.Primes.not_summable_one_div
    (summable_of_sum_le (fun _ => by positivity) (fun s => (h s).le))

private lemma block_eq (a : ℕ → ℕ) (i p : ℕ) :
    ∑ j ∈ range p, a (i + 1 + j) = ∑ l ∈ Icc (i + 1) (i + p), a l := by
  rw [show Icc (i+1) (i+p) = Ico (i+1) (i+p+1) by ext; simp, sum_Ico_eq_sum_range]
  rw [show i + p + 1 - (i + 1) = p by omega]

private lemma column {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
    {C : ℕ} (hC : 0 < C) (h : ∀ i : ℕ, 1 ≤ i → a i ≤ C * i) (p : ℕ) (hp : 0 < p) :
    ∀ᶠ N : ℕ in atTop,
      (N : ℝ) * (1 / (p : ℝ)) ≤ 4 * (C : ℝ) *
        (((Icc 1 N).filter (fun x => ∃ i : ℕ, (∑ j ∈ range p, a (i + 1 + j)) = x)).card : ℝ) := by
  filter_upwards [eventually_ge_atTop (p * (2*C*p))] with N hN
  let L := N / (2*C*p)
  have hD : 0 < 2*C*p := by positivity
  have h1 : p ≤ L := (Nat.le_div_iff_mul_le hD).mpr hN
  have h2 : L * (2*C*p) ≤ N := Nat.div_mul_le_self _ _
  let f := fun i : ℕ => ∑ j ∈ range p, a (i + 1 + j)
  have hf : StrictMono f := by
    intro i j hij
    apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr hp.ne')
    intro t _
    exact (ha.lt_iff_lt (by omega) (by omega)).mpr (by omega)
  have hcard : L ≤ ((Icc 1 N).filter
      (fun x => ∃ i : ℕ, (∑ j ∈ range p, a (i + 1 + j)) = x)).card := by
    rw [← card_range L]
    apply card_le_card_of_injOn f
    · intro i hi
      have hi' := mem_range.mp hi
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, i, rfl⟩
      · exact le_trans (le_trans (by omega : 1 ≤ i + 1 + 0)
          (ha.le_apply _ (by omega))) (single_le_sum (f := fun t => a (i+1+t))
            (fun _ _ => Nat.zero_le _) (mem_range.mpr hp))
      · calc
          f i ≤ ∑ _j ∈ range p, C * (2*L) := by
            refine sum_le_sum fun j hj => (h _ (by omega)).trans
              (Nat.mul_le_mul_left _ (by have := mem_range.mp hj; omega))
          _ = L * (2*C*p) := by rw [sum_const, card_range, smul_eq_mul]; ring
          _ ≤ N := h2
    · exact hf.injective.injOn
  have h3 : N ≤ 4*C*p*L := by
    have hu : N < (L+1)*(2*C*p) := (Nat.div_lt_iff_lt_mul hD).mp (Nat.lt_succ_self _)
    exact hu.le.trans (by
      calc
        _ ≤ (2*L)*(2*C*p) := Nat.mul_le_mul_right _ (by omega)
        _ = _ := by ring)
  rw [← mul_div_assoc, mul_one, div_le_iff₀ (by positivity : 0 < (p : ℝ))]
  have hh := h3.trans (Nat.mul_le_mul_left _ hcard)
  rw [show ∀ x : ℕ, 4*C*p*x = 4*C*x*p by intro; ring] at hh
  exact_mod_cast hh

private lemma firstMoment {a : ℕ → ℕ} (ha : IsHofstadterSeq a)
    {C : ℕ} (hC : 0 < C) (h : ∀ i : ℕ, 1 ≤ i → a i ≤ C * i)
    (P : Finset Nat.Primes) :
    let r : ℕ → ℝ := fun x => ((P.filter (fun p =>
      ∃ i : ℕ, (∑ j ∈ range p.val, a (i + 1 + j)) = x)).card : ℝ)
    ∀ᶠ N : ℕ in atTop, (N : ℝ) * (∑ p ∈ P, (1 : ℝ) / (p.val : ℝ)) ≤
      4 * (C : ℝ) * (∑ x ∈ Icc 1 N, r x) := by
  intro r
  let R := fun (p : Nat.Primes) (x : ℕ) =>
    ∃ i : ℕ, (∑ j ∈ range p.val, a (i + 1 + j)) = x
  have hc : ∀ᶠ N : ℕ in atTop, ∀ p ∈ P,
      (N : ℝ) * (1 / (p.val : ℝ)) ≤ 4 * (C : ℝ) *
        (((Icc 1 N).filter (R p)).card : ℝ) :=
    (eventually_all_finset P).mpr (fun p _ => column ha hC h _ p.property.pos)
  filter_upwards [hc] with N hN
  have ht : ∑ x ∈ Icc 1 N, r x = ∑ p ∈ P, (((Icc 1 N).filter (R p)).card : ℝ) := by
    change (∑ x ∈ Icc 1 N, ((P.filter fun p => R p x).card : ℝ)) = _
    simp_rw [← sum_boole]
    exact sum_comm
  rw [ht, mul_sum, mul_sum]
  exact sum_le_sum hN

/-- Each missed value contributes S² to the centered sum of squares. -/
private lemma holes {N : ℕ} (H : ℕ → Prop) [DecidablePred H] (r : ℕ → ℝ) {δ S : ℝ}
    (hS : ∑ x ∈ Icc 1 N, r x = S)
    (hpos : 0 < S) (hm : (N : ℝ) ≤ δ * S)
    (he : (N : ℝ) * (∑ x ∈ Icc 1 N, (r x ^ 2 - r x)) ≤ (1 + δ) * S ^ 2)
    (hzero : ∀ x, H x → r x = 0) :
    (((Icc 1 N).filter H).card : ℝ) ≤ 2 * δ * N := by
  let T := Icc 1 N
  have hc : T.card = N := by simp [T, Nat.card_Icc]
  have hv : (∑ x ∈ T, ((N : ℝ) * r x - S) ^ 2) =
      (N : ℝ) * (N * (∑ x ∈ T, (r x ^ 2 - r x)) + N * S - S ^ 2) := by
    change ∑ x ∈ T, r x = S at hS
    simp_rw [sub_sq, mul_pow, sum_add_distrib, sum_sub_distrib]
    simp only [← mul_sum, ← sum_mul, hS, sum_const, nsmul_eq_mul, hc]
    ring
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos hpos)
  calc
    _ = ∑ _x ∈ T.filter H, S ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ = ∑ x ∈ T.filter H, ((N : ℝ) * r x - S) ^ 2 := by
      exact sum_congr rfl fun x hx => by simp [hzero x (mem_filter.mp hx).2]
    _ ≤ ∑ x ∈ T, ((N : ℝ) * r x - S) ^ 2 :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
    _ ≤ _ := by
      rw [hv]
      change (N : ℝ) * (∑ x ∈ T, (r x ^ 2 - r x)) ≤ _ at he
      have ha := mul_le_mul_of_nonneg_right hm hpos.le
      have hb : (N : ℝ) * (∑ x ∈ T, (r x ^ 2 - r x)) + N * S - S ^ 2 ≤
          2 * δ * S ^ 2 := by linarith
      exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg N)).trans_eq (by ring)

-- Adapted from @bennybuoy's disjoint-window argument, PR #281157:
-- https://github.com/lefttosolve2/open-math-agents/pull/281157
private lemma narrow (a : ℕ → ℕ)
    (dense : ∀ η > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter fun u => u ∉ Set.range (fun i : ℕ => a (i + 1))).card : ℝ) ≤ η * N)
    (p q : ℕ) (hpq : p < q) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter (fun t => ∃ u ∈ Icc (q*t-p/2) (q*t+p/2),
        u ∉ Set.range (fun i : ℕ => a (i+1)))).card : ℝ) ≤ ε * N := by
  have hK := dense (ε / ↑(q+p)) (div_pos he (by exact_mod_cast (show 0 < q+p by omega)))
  obtain ⟨B, hB⟩ := eventually_atTop.mp hK
  filter_upwards [eventually_ge_atTop B] with N hN
  have hq : 0 < q := by omega
  have bound := hB ((q+p)*N) (hN.trans (Nat.le_mul_of_pos_left N (by omega)))
  rw [Nat.cast_mul, ← mul_assoc, div_mul_cancel₀ _ (by positivity)] at bound
  apply le_trans _ bound
  apply Nat.cast_le.mpr
  let S := (Icc 1 N).filter (fun t => ∃ u ∈ Icc (q*t-p/2) (q*t+p/2),
        u ∉ Set.range (fun i : ℕ => a (i+1)))
  have hit : ∀ t ∈ S, ∃ u ∈ Icc (q*t-p/2) (q*t+p/2),
      u ∉ Set.range (fun i : ℕ => a (i+1)) := fun t ht => (mem_filter.mp ht).2
  choose! f hf hn using hit
  have sep (s t : ℕ) (hs : s ∈ S) (ht : t ∈ S) (hst : s < t) : f s < f t := by
    have h := Nat.mul_le_mul_left q (show s + 1 ≤ t by omega)
    rw [Nat.mul_add, Nat.mul_one] at h
    have := mem_Icc.mp (hf s hs)
    have := mem_Icc.mp (hf t ht)
    omega
  change S.card ≤ _
  apply card_le_card_of_injOn f
  · intro t ht
    change t ∈ S at ht
    obtain ⟨hl, hu⟩ := mem_Icc.mp (mem_filter.mp ht).1
    obtain ⟨hx, hy⟩ := mem_Icc.mp (hf t ht)
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, ?_⟩
    · have := Nat.le_mul_of_pos_right q hl
      omega
    · rw [Nat.add_mul]
      have := Nat.mul_le_mul_left q hu
      have := Nat.le_mul_of_pos_right p (hl.trans hu)
      omega
    · exact hn t ht
  · intro s hs t ht heq
    exact le_antisymm (le_of_not_gt fun h => (sep t s ht hs h).ne heq.symm)
      (le_of_not_gt fun h => (sep s t hs ht h).ne heq)

/-- A positive lower density bound, with no density asymptotic required. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsHofstadterSeq a →
  ∃ C : ℕ, 0 < C ∧ ∀ i : ℕ, 1 ≤ i → a i ≤ C * i

/-- Count ordered collisions between *different* prime block lengths.
First fix a finite set of primes of sufficiently large harmonic mass.
The threshold in N can depend on that set. S is measured, not prescribed. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsHofstadterSeq a → ∀ δ > (0 : ℝ), ∃ M : ℝ,
  ∀ P : Finset Nat.Primes, M ≤ (∑ p ∈ P, (1 : ℝ) / (p.val : ℝ)) →
  let r : ℕ → ℝ := fun x => ((P.filter (fun p =>
    ∃ i : ℕ, (∑ j ∈ range p.val, a (i + 1 + j)) = x)).card : ℝ)
  ∀ᶠ N : ℕ in atTop, (N : ℝ) * (∑ x ∈ Icc 1 N, (r x ^ 2 - r x)) ≤
    (1 + δ) * (∑ x ∈ Icc 1 N, r x) ^ 2

theorem main : H1 → H2 → OMA.R_Erdos423_erdos_423_R3.H2 := by
  intro growth collisions a ha p q _ _ _ _ hne ε he
  obtain ⟨C, hC, hc⟩ := growth a ha
  have dense : ∀ η > (0 : ℝ), ∀ᶠ N : ℕ in atTop,
      (((Icc 1 N).filter fun u => u ∉ Set.range (fun i : ℕ => a (i + 1))).card : ℝ) ≤ η * N := by
    intro η hη
    let δ := η / 2
    have hδ : 0 < δ := by unfold δ; positivity
    obtain ⟨M, hM⟩ := collisions a ha δ hδ
    obtain ⟨P, hP⟩ := primesLarge (max M (4 * C / δ))
    obtain ⟨hPm, hPl⟩ := max_le_iff.mp hP
    let r : ℕ → ℝ := fun x => ((P.filter (fun t =>
      ∃ i : ℕ, (∑ j ∈ range t.val, a (i + 1 + j)) = x)).card : ℝ)
    have hz (x : ℕ) (hx : x ∉ Set.range (fun i : ℕ => a (i + 1))) : r x = 0 := by
      unfold r
      rw [show (P.filter (fun t => ∃ i : ℕ, (∑ j ∈ range t.val, a (i + 1 + j)) = x)) = ∅ by
        apply filter_eq_empty_iff.mpr
        rintro t _ ⟨i, hi⟩
        rw [block_eq] at hi
        have := t.property.two_le
        exact hx (hi ▸ block_mem ha (i := i+1) (j := i+t.val) (by omega) (by omega))]
      simp
    filter_upwards [hM P hPm, firstMoment ha hC hc P, eventually_ge_atTop 1] with N hE hF hN
    let S := ∑ x ∈ Icc 1 N, r x
    have hscale : (N : ℝ) ≤ δ * S := by
      apply le_of_mul_le_mul_left _ (by positivity : 0 < 4 * (C : ℝ))
      have ht := mul_le_mul_of_nonneg_left ((div_le_iff₀ hδ).mp hPl) (Nat.cast_nonneg N)
      change (N : ℝ) * _ ≤ 4 * (C : ℝ) * S at hF
      linarith only [ht, mul_le_mul_of_nonneg_right hF hδ.le]
    have hS : 0 < S := pos_of_mul_pos_right
      ((by exact_mod_cast (show 0 < N by omega) : (0 : ℝ) < N).trans_le hscale) hδ.le
    have hh := holes (N := N) (fun u => u ∉ Set.range (fun i : ℕ => a (i + 1))) r (S := S) rfl hS hscale hE hz
    rw [show 2 * δ = η by unfold δ; ring] at hh
    exact hh
  rcases lt_or_gt_of_ne hne with h | h
  · filter_upwards [narrow a dense p q h ε he] with N hN
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hN
    intro t ht
    obtain ⟨hb, h, _⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hb, h⟩
  · filter_upwards [narrow a dense q p h ε he] with N hN
    refine le_trans (Nat.cast_le.mpr (card_le_card ?_)) hN
    intro t ht
    obtain ⟨hb, _, h⟩ := mem_filter.mp ht
    exact mem_filter.mpr ⟨hb, h⟩

end OMA.R_Erdos423_erdos_423_R3_H2_R2
