import OMAReductions.R_oeis_a210480_R1

-- Reduction oeis-a210480.R1.H2.R2 of step oeis-a210480.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a210480_R1_H2_R2
open OMA.S_oeis_a210480

/-!
# Sun's A210480 and a two-stage sieve

A positive m is practical iff both tests below hold:
* when m = u*v with 4*u^3 < m, the cofactor v has a prime factor at most σ(u)+1,
* each prime divisor q with 2*m < q^2 satisfies q ≤ σ(m/q)+1.

The second test can involve at most one prime. Both cutoffs use the fact that
a practical number u satisfies 2*u ≤ σ(u)+1. We also construct long intervals
where neither summand can be small, even for the relaxed prime-or-practical sum.

Theorems short_interval and many_short give an elementary construction
of practical numbers in intervals of length O(N^(11/24)). The latter gives
at least a constant times N^(1/8 - 1/k) distinct outputs for each fixed k > 8.
They yield triples of consecutive odd inputs of A210480 with positive counts.

The multiplication lemma is Margenstern's criterion (Pollack and Thompson,
Practical pretenders, Lemma 2.2). The first group of helper proofs is adapted
from @JJYYY-JJY's A209312 reduction, with its predicate inlined.
-/

open Finset
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L23-L38 (via LTS Wiki)
lemma covers_insert {s : Finset ℕ} {d : ℕ} (hs : (∀ k : ℕ, k ≤ ∑ d ∈ s, d → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ d ∈ t, d = k)) (hds : d ∉ s)
    (hd : d ≤ (∑ a ∈ s, a) + 1) : (∀ k : ℕ, k ≤ ∑ d ∈ (insert d s), d → ∃ t : Finset ℕ, t ⊆ (insert d s) ∧ ∑ d ∈ t, d = k) := by
  intro k hk
  rw [sum_insert hds] at hk
  by_cases h : k ≤ ∑ a ∈ s, a
  · obtain ⟨t, ht, heq⟩ := hs k h
    exact ⟨t, ht.trans (subset_insert _ _), heq⟩
  · obtain ⟨t, ht, heq⟩ := hs (k - d) (by omega)
    have hdt : d ∉ t := fun h ↦ hds (ht h)
    refine ⟨insert d t, ?_, ?_⟩
    · intro a ha
      rcases mem_insert.mp ha with rfl | ha
      · exact mem_insert_self _ _
      · exact mem_insert_of_mem (ht ha)
    · rw [sum_insert hdt, heq]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L40-L55 (via LTS Wiki)
lemma covers_of_prefix_bounds (s : Finset ℕ)
    (hs : ∀ d ∈ s, d ≤ (∑ a ∈ s.filter (· < d), a) + 1) : (∀ k : ℕ, k ≤ ∑ d ∈ s, d → ∃ t : Finset ℕ, t ⊆ s ∧ ∑ d ∈ t, d = k) := by
  induction s using Finset.induction_on_max with
  | empty =>
    intro k hk
    have heq : k = 0 := by simpa using hk
    exact ⟨∅, empty_subset _, by simp [heq]⟩
  | insert d s hd ih =>
    have hds : d ∉ s := fun h ↦ (lt_irrefl d) (hd d h)
    refine covers_insert ?_ hds ?_
    · apply ih
      intro a ha
      have h := hs a (mem_insert_of_mem ha)
      rwa [filter_insert, if_neg (not_lt_of_ge (hd a ha).le)] at h
    · have h := hs d (mem_insert_self d s)
      rwa [filter_insert, if_neg (lt_irrefl d), filter_true_of_mem hd] at h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L57-L74 (via LTS Wiki)
lemma practical_of_sums_up_to_self {m : ℕ} (hm : 0 < m)
    (h : ∀ k ≤ m, ∃ s : Finset ℕ, s ⊆ m.divisors ∧ ∑ d ∈ s, d = k) :
    Practical m := by
  refine ⟨hm, covers_of_prefix_bounds m.divisors ?_⟩
  intro d hd
  by_contra! hgap
  let k := (∑ a ∈ m.divisors.filter (· < d), a) + 1
  have hkd : k < d := hgap
  obtain ⟨s, hs, hsum⟩ := h k (hkd.le.trans (Nat.le_of_dvd hm (Nat.dvd_of_mem_divisors hd)))
  have hsub : s ⊆ m.divisors.filter (· < d) := by
    intro a ha
    have hsmall : a ≤ k := by
      rw [← hsum]
      exact single_le_sum (fun b _ ↦ Nat.zero_le b) ha
    exact mem_filter.mpr ⟨hs ha, hsmall.trans_lt hkd⟩
  have hle := sum_le_sum_of_subset (f := fun a : ℕ ↦ a) hsub
  rw [hsum] at hle
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L76-L77 (via LTS Wiki)
lemma self_le_divisor_sum {m : ℕ} (hm : 0 < m) : m ≤ ∑ d ∈ m.divisors, d :=
  single_le_sum (fun d _ ↦ Nat.zero_le d) (Nat.mem_divisors_self m hm.ne')

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L80-L118 (via LTS Wiki)
theorem practical_mul {m u : ℕ} (hm : Practical m) (hu : 0 < u)
    (hu' : u ≤ (∑ d ∈ m.divisors, d) + 1) : Practical (m * u) := by
  have hprod : 0 < m * u := mul_pos hm.1 hu
  apply practical_of_sums_up_to_self hprod
  intro k hk
  have hq : k / u ≤ m := by
    have h := Nat.div_le_div_right (c := u) hk
    simpa [hu.ne'] using h
  have hr : k % u ≤ ∑ d ∈ m.divisors, d := by
    have := Nat.mod_lt k hu
    omega
  obtain ⟨A, hA, hAsum⟩ := hm.2 (k % u) hr
  obtain ⟨B, hB, hBsum⟩ := hm.2 (k / u) (hq.trans (self_le_divisor_sum hm.1))
  let B' := B.image (fun d ↦ u * d)
  have hinj : Function.Injective (fun d : ℕ ↦ u * d) := fun _ _ h ↦ Nat.mul_left_cancel hu h
  have hdis : Disjoint A B' := by
    apply disjoint_left.mpr
    intro d hdA hdB
    have hl : d ≤ k % u := by
      rw [← hAsum]
      exact single_le_sum (fun x _ ↦ Nat.zero_le x) hdA
    obtain ⟨e, he, rfl⟩ := mem_image.mp hdB
    have hepos := Nat.pos_of_mem_divisors (hB he)
    have hupper := Nat.mod_lt k hu
    have hlower : u ≤ u * e := Nat.le_mul_of_pos_right u hepos
    omega
  have hB'sum : ∑ d ∈ B', d = u * (k / u) := by
    dsimp [B']
    rw [sum_image hinj.injOn, ← mul_sum, hBsum]
  refine ⟨A ∪ B', ?_, ?_⟩
  · intro d hd
    apply Nat.mem_divisors.mpr
    refine ⟨?_, hprod.ne'⟩
    rcases mem_union.mp hd with h | h
    · exact (Nat.dvd_of_mem_divisors (hA h)).trans (dvd_mul_right _ _)
    · obtain ⟨e, he, rfl⟩ := mem_image.mp h
      simpa [mul_comm] using Nat.mul_dvd_mul_left u (Nat.dvd_of_mem_divisors (hB he))
  · rw [sum_union hdis, hAsum, hB'sum]
    exact Nat.mod_add_div k u

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L120-L125 (via LTS Wiki)
theorem practical_one : Practical 1 := by
  apply practical_of_sums_up_to_self (by decide : (0 : ℕ) < 1)
  intro k hk
  interval_cases k
  · exact ⟨∅, empty_subset _, by simp⟩
  · exact ⟨{1}, singleton_subset_iff.mpr (Nat.mem_divisors_self 1 (by decide)), by simp⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L127-L129 (via LTS Wiki)
lemma practical_two : Practical 2 := by
  simpa using practical_mul practical_one (u := 2) (by decide)
    (by norm_num [Nat.divisors_one])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L131-L133 (via LTS Wiki)
lemma practical_four : Practical 4 := by
  exact practical_mul practical_two (u := 2) (by decide)
    (by linarith [self_le_divisor_sum (by decide : (0 : ℕ) < 2)])

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4238c2c90f1177bd38a7fb1c61548252013f3307/reductions/oeis-a209312.R1.H2.R2.lean#L186-L199 (via LTS Wiki)
lemma odd_practical_eq_one {m : ℕ} (hm : Practical m) (ho : Odd m) : m = 1 := by
  by_contra hne
  have hbig : 2 ≤ m := by have := hm.1; omega
  obtain ⟨s, hs, hsum⟩ := hm.2 2 (hbig.trans (self_le_divisor_sum hm.1))
  have hsub : s ⊆ {1} := by
    intro d hd
    have hd' := hs hd
    have hpos := Nat.pos_of_mem_divisors hd'
    have hsmall : d ≤ 2 := by rw [← hsum]; exact single_le_sum (fun x _ ↦ Nat.zero_le x) hd
    have hodd := Nat.odd_iff.mp (ho.of_dvd_nat (Nat.dvd_of_mem_divisors hd'))
    rw [mem_singleton]
    omega
  have hle := sum_le_sum_of_subset (f := fun d : ℕ ↦ d) hsub
  simp [hsum] at hle

lemma double_bound {m : ℕ} (hm : Practical m) :
    2*m ≤ (∑ d ∈ m.divisors, d) + 1 := by
  obtain ⟨s,hs,he⟩ := hm.2 (m-1) (by have := self_le_divisor_sum hm.1; omega)
  have hn : m ∉ s := by
    intro h
    have := single_le_sum (f := fun d : ℕ => d) (fun _ _ => Nat.zero_le _) h
    have := hm.1
    omega
  have hh := sum_le_sum_of_subset (f := fun d : ℕ => d)
    (insert_subset (Nat.mem_divisors_self _ hm.1.ne') hs)
  rw [sum_insert hn, he] at hh
  omega

lemma extend_test {u v : ℕ} (hu : 0 < u) (hv : 1 < v) (hm : Practical (u*v)) :
    v.minFac ≤ (∑ d ∈ u.divisors, d) + 1 := by
  by_contra! h
  let k := (∑ d ∈ u.divisors, d) + 1
  have hkv : k < v.minFac := h
  have hk : k ≤ u*v :=
    hkv.le.trans ((Nat.minFac_le (by omega)).trans (Nat.le_mul_of_pos_left v hu))
  obtain ⟨s,hs,he⟩ := hm.2 k (hk.trans (self_le_divisor_sum hm.1))
  have sub : s ⊆ u.divisors := by
    intro d hd
    have hd' := hs hd
    have hdk : d ≤ k := by rw [← he]; exact single_le_sum (fun x _ => Nat.zero_le x) hd
    have hcop : d.Coprime v := by
      apply Nat.coprime_of_dvd
      intro q hq hqd hqv
      exact (not_le_of_gt hkv) ((Nat.minFac_le_of_dvd hq.two_le hqv).trans
        ((Nat.le_of_dvd (Nat.pos_of_mem_divisors hd') hqd).trans hdk))
    exact Nat.mem_divisors.mpr
      ⟨hcop.dvd_of_dvd_mul_right (Nat.dvd_of_mem_divisors hd'), hu.ne'⟩
  have hh := sum_le_sum_of_subset (f := fun d : ℕ => d) sub
  rw [he] at hh
  exact Nat.not_succ_le_self _ hh

lemma obstruction {m : ℕ} (hm : 0 < m) (h : ¬ Practical m) :
    ∃ u v : ℕ, m = u*v ∧ Practical u ∧ 1 < v ∧
      (∑ d ∈ u.divisors, d) + 1 < v.minFac := by
  classical
  let s := m.divisors.filter Practical
  have hs : s.Nonempty := ⟨1, mem_filter.mpr
    ⟨Nat.one_mem_divisors.mpr hm.ne',practical_one⟩⟩
  let u := s.max' hs
  obtain ⟨hd,hp⟩ := mem_filter.mp (show u ∈ s from s.max'_mem hs)
  obtain ⟨v,hv⟩ := Nat.dvd_of_mem_divisors hd
  have hv1 : 1 < v := by
    by_contra! hle
    interval_cases v
    · simp [hv] at hm
    · exact h (by simpa [hv] using hp)
  refine ⟨u,v,hv,hp,hv1,?_⟩
  by_contra! hle
  have hq := Nat.minFac_prime (show v ≠ 1 by omega)
  have hmem : u*v.minFac ∈ s := mem_filter.mpr
    ⟨Nat.mem_divisors.mpr ⟨by rw [hv]; exact Nat.mul_dvd_mul_left u (Nat.minFac_dvd _),
      hm.ne'⟩,practical_mul hp hq.pos hle⟩
  exact (not_le_of_gt (show u < u*v.minFac by
    simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hp.1)) (le_max' _ _ hmem)

theorem sieve_iff {m : ℕ} (hm : 0 < m) :
    Practical m ↔
      (∀ u v : ℕ, m = u*v → 4*u^3 < m → v.minFac ≤ (∑ d ∈ u.divisors, d) + 1) ∧
      (∀ u q : ℕ, m = u*q → q.Prime → 2*m < q^2 → q ≤ (∑ d ∈ u.divisors, d) + 1) := by
  constructor
  · intro h
    constructor
    · rintro u v rfl hb
      have hu := Nat.pos_of_mul_pos_right hm
      apply extend_test hu _ h
      by_contra! hv
      have h1 : u ≤ u^3 := Nat.le_self_pow (by decide) u
      nlinarith
    · rintro u q rfl hq _
      simpa [hq.minFac_eq] using extend_test (Nat.pos_of_mul_pos_right hm) hq.one_lt h
  · rintro ⟨hc,hl⟩
    by_contra h
    obtain ⟨u,v,rfl,hu,hv,ht⟩ := obstruction hm h
    have hb := lt_of_le_of_lt (double_bound hu) ht
    by_cases hq : v.Prime
    · rw [hq.minFac_eq] at hb ht
      exact (not_le_of_gt ht) (hl u v rfl hq (by nlinarith [Nat.mul_lt_mul_of_pos_right hb hq.pos]))
    · have h2 := (Nat.pow_lt_pow_left hb (by decide : 2 ≠ 0)).trans_le
        (Nat.minFac_sq_le_self (by omega) hq)
      exact (not_le_of_gt ht) (hc u v rfl (by nlinarith [Nat.mul_lt_mul_of_pos_left h2 hu.1]))

/-- Reproducing the small divisors of t forces a permanent gap at σ(t)+1. -/
lemma offset {L t : ℕ} (ht : 2 ≤ t) (hL : 0 < L)
    (hd : ∀ d : ℕ, 0 < d → d ≤ (∑ e ∈ t.divisors, e) + 1 → d ∣ L) :
    ¬ (L+t).Prime ∧ ¬ Practical (L+t) := by
  let k := (∑ e ∈ t.divisors, e) + 1
  have ht' : 0 < t := by omega
  have htk : t ≤ k := (self_le_divisor_sum ht').trans (Nat.le_succ _)
  have hk : 0 < k := by omega
  constructor
  · intro hp
    have := (Nat.dvd_prime hp).mp (show t ∣ L+t from dvd_add (hd t ht' htk) (dvd_refl _))
    omega
  · intro hp
    have hkl := Nat.le_of_dvd hL (hd k hk le_rfl)
    obtain ⟨s,hs,he⟩ := hp.2 k ((show k ≤ L+t by omega).trans (self_le_divisor_sum hp.1))
    have hsub : s ⊆ t.divisors := by
      intro d h
      have hdk : d ≤ k := by rw [← he]; exact single_le_sum (fun x _ => Nat.zero_le x) h
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_add_right (hd d (Nat.pos_of_mem_divisors (hs h)) hdk)).mp
          (Nat.dvd_of_mem_divisors (hs h)),ht'.ne'⟩
    have hh := sum_le_sum_of_subset (f := fun d : ℕ => d) hsub
    rw [he] at hh
    exact Nat.not_succ_le_self _ hh

lemma sigma_bound {t B : ℕ} (ht : 0 < t) (h : t ≤ B) :
    ((∑ d ∈ t.divisors, d : ℕ) : ℝ) ≤ B * (1 + Real.log B) := by
  have hd : t.divisors ⊆ Icc 1 B := by
    intro d dh
    exact mem_Icc.mpr ⟨Nat.pos_of_mem_divisors dh,
      (Nat.le_of_dvd ht (Nat.dvd_of_mem_divisors dh)).trans h⟩
  rw [Nat.cast_sum, ← Nat.sum_div_divisors t (fun d => (d : ℝ))]
  calc
    _ = ∑ d ∈ t.divisors, (t:ℝ) * (d:ℝ)⁻¹ := by
      refine sum_congr rfl fun d dh => ?_
      rw [Nat.cast_div (Nat.dvd_of_mem_divisors dh)
        (by exact_mod_cast (Nat.pos_of_mem_divisors dh).ne' : (d:ℝ) ≠ 0), div_eq_mul_inv]
    _ ≤ ∑ d ∈ Icc 1 B, (t:ℝ) * (d:ℝ)⁻¹ :=
      sum_le_sum_of_subset_of_nonneg hd (fun _ _ _ => by positivity)
    _ = (t:ℝ) * harmonic B := by
      simp only [← mul_sum,harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
    _ ≤ _ := by
      have hnon : 0 ≤ (harmonic B : ℝ) := by
        simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast]
        exact sum_nonneg (fun _ _ => by positivity)
      exact mul_le_mul (Nat.cast_le.mpr h) (harmonic_le_one_add_log B) hnon (by positivity)

/-- The same interval occurs on an entire progression. -/
theorem long_gaps (B : ℕ) (hB : 2 ≤ B) :
    ∃ L : ℕ, B ≤ L ∧ Real.log L ≤ (Real.log 4 + 4) * (B * (1 + Real.log B) + 1) ∧
      ∀ a t : ℕ, 0 < a → 2 ≤ t → t ≤ B →
        ¬ (a*L+t).Prime ∧ ¬ Practical (a*L+t) := by
  let M := (Icc 1 B).sup fun t => (∑ d ∈ Nat.divisors t, d) + 1
  have hm (t : ℕ) (ht : 0 < t) (h : t ≤ B) : (∑ d ∈ t.divisors, d) + 1 ≤ M :=
    le_sup (f := fun t => (∑ d ∈ Nat.divisors t, d) + 1) (mem_Icc.mpr ⟨ht,h⟩)
  have hpos : 0 < B := by omega
  have hbm : B ≤ M :=
    (self_le_divisor_sum hpos).trans ((Nat.le_succ _).trans (hm B hpos le_rfl))
  have hd (d : ℕ) (hp : 0 < d) (hu : d ≤ M) : d ∣ Nat.lcmUpto M :=
    dvd_lcm (f := id) (mem_Icc.mpr ⟨hp,hu⟩)
  refine ⟨Nat.lcmUpto M, Nat.le_of_dvd (Nat.lcmUpto_pos _) (hd B hpos hbm), ?_, ?_⟩
  · have hs : (M : ℝ) ≤ B * (1 + Real.log B) + 1 := by
      obtain ⟨t,ht,he⟩ := exists_mem_eq_sup (s := Icc 1 B)
        (show (Icc 1 B).Nonempty from ⟨B,mem_Icc.mpr ⟨hpos,le_rfl⟩⟩)
        (fun t => (∑ d ∈ Nat.divisors t, d) + 1)
      unfold M
      rw [he, Nat.cast_add, Nat.cast_one]
      exact add_le_add_left (sigma_bound (mem_Icc.mp ht).1 (mem_Icc.mp ht).2) _
    rw [← Chebyshev.psi_eq_log_lcmUpto]
    exact (Chebyshev.psi_le_const_mul_self (by positivity : 0 ≤ (M:ℝ))).trans
      (mul_le_mul_of_nonneg_left hs (by have := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4); linarith))
  · intro a t ha ht h
    apply offset ht (mul_pos ha (Nat.lcmUpto_pos _))
    exact fun d hp hu => dvd_mul_of_dvd_right (hd d hp (hu.trans (hm t (by omega) h))) a

theorem large_summands (b : ℕ) :
    ∃ L : ℕ, 2*b+2 ≤ L ∧
      ∀ a n : ℕ, 0 < a → a*L+b+2 ≤ n → n ≤ a*L+2*b+2 →
        ∀ p : ℕ, P n p → b < p ∧ b < n-p := by
  obtain ⟨L,hL,_,h⟩ := long_gaps (2*b+2) (by omega)
  refine ⟨L,hL,?_⟩
  rintro a n ha hlo hhi p ⟨hp,hle,_,_,hq⟩
  have hh (t : ℕ) (hl : a*L+2 ≤ t) (hu : t ≤ a*L+2*b+2) :
      ¬ t.Prime ∧ ¬ Practical t := by
    simpa [Nat.add_sub_of_le (show a*L ≤ t by omega)] using
      h a (t-a*L) ha (by omega) (by omega)
  constructor
  · by_contra! hsmall
    exact (not_or.mpr (hh (n-p) (by omega) (by omega))) hq
  · by_contra! hsmall
    exact (hh p (by omega) (by omega)).1 hp

/-- The first crossing of a level can overshoot by at most one step. -/
lemma cross {f : ℕ → ℤ} {n : ℕ} {Y W : ℤ}
    (h : (f 0 ≤ Y ∧ Y < f n) ∨ (Y < f 0 ∧ f n ≤ Y))
    (hs : ∀ i < n, |f (i+1)-f i| ≤ W) :
    ∃ i ≤ n, Y < f i ∧ f i ≤ Y+W := by
  induction n with
  | zero => omega
  | succ n ih =>
    have hh := abs_le.mp (hs n (by omega))
    by_cases h' : (f 0 ≤ Y ∧ Y < f n) ∨ (Y < f 0 ∧ f n ≤ Y)
    · obtain ⟨i,hi,hy⟩ := ih h' (fun i hi => hs i (by omega))
      exact ⟨i,by omega,hy⟩
    by_cases hn : f n ≤ Y
    · exact ⟨n+1,le_rfl,by omega⟩
    · exact ⟨n,by omega,by omega⟩

lemma slope {T : ℕ} {b s : ℤ} (hT : 1 ≤ T) (hb : 0 < b) (hu : b ≤ 64*(T:ℤ)^6)
    (hs : 0 ≤ s) (hs' : s ≤ 7*b) :
    ∃ t D : ℤ, 1 ≤ t ∧ t ≤ T ∧ 0 ≤ D ∧ D ≤ 8*t ∧
        |t*s-D*b| ≤ 64*(T:ℤ)^5 := by
  obtain ⟨D,t,ht,ht',hd⟩ := Real.exists_int_int_abs_mul_sub_le ((s:ℝ)/b) hT
  have hb' : (0:ℝ) < b := by exact_mod_cast hb
  have hh : |t*s-D*b| * ((T:ℤ)+1) ≤ b := by
    have := (le_div_iff₀ (by positivity : 0 < (T:ℝ)+1)).mp hd
    rw [← mul_div_assoc,div_sub' hb'.ne',mul_comm (b:ℝ) (D:ℝ),abs_div,abs_of_pos hb',
      div_mul_eq_mul_div,div_le_iff₀ hb',one_mul] at this
    exact_mod_cast this
  have hh' : |t*s-D*b| < b := by
    by_contra! h
    nlinarith [show 1 ≤ (T:ℤ) by exact_mod_cast hT]
  obtain ⟨hl,hr⟩ := abs_lt.mp hh'
  refine ⟨t,D,ht,ht',?_,?_,?_⟩
  · by_contra! hn
    nlinarith [show D ≤ -1 by omega]
  · by_contra! hn
    nlinarith [show 8*t+1 ≤ D by omega]
  · by_contra! h
    have hmul := mul_lt_mul_of_pos_right h (by positivity : 0 < (T:ℤ)+1)
    nlinarith [show 0 ≤ (T:ℤ)^5 by positivity]

lemma step_bound {T j t D b s h : ℤ} (hT : 1 ≤ T) (ht : 1 ≤ t) (ht' : t ≤ T)
    (hd : 0 ≤ D) (hd' : D ≤ 8*t) (hj : 0 ≤ j) (hj' : j+t ≤ 18*T^2)
    (he : |t*s-D*b| ≤ 64*T^5) (hh : 0 ≤ h) (hh' : h ≤ 1) (k : ℤ) (hk : j=k*t) :
    |(b+(j+t))*(b^2+s-(k+1)*(b*t+D)+(j+t)^2+h) -
      (b+j)*(b^2+s-k*(b*t+D)+j^2+h)| ≤ 4000*T^5 := by
  have h3 : 0 ≤ (j+t)^3-j^3 := sub_nonneg.mpr (by gcongr; linarith)
  have h4 : (j+t)^3-j^3 ≤ 972*T^5 := by
    calc
      _ ≤ 3*t*(j+t)^2 := by nlinarith [show 0 ≤ j*t^2 by positivity, show 0 ≤ t^3 by positivity]
      _ ≤ 3*T*(18*T^2)^2 := by gcongr
      _ = _ := by ring
  have h5 : D*(2*j+t) ≤ 288*T^3 := by
    calc
      _ ≤ (8*T)*(36*T^2) := by gcongr <;> linarith
      _ = _ := by ring
  have hr : h*t ≤ T := by nlinarith
  have eq :
      (b+(j+t))*(b^2+s-(k+1)*(b*t+D)+(j+t)^2+h) -
      (b+j)*(b^2+s-k*(b*t+D)+j^2+h) =
      (t*s-D*b)+h*t+((j+t)^3-j^3)-D*(2*j+t) := by rw [hk]; ring
  rw [eq,abs_le]
  have h6 : T^3 ≤ T^5 := pow_le_pow_right₀ hT (by decide)
  have h7 : T ≤ T^5 := by simpa using pow_le_pow_right₀ hT (show 1 ≤ 5 by decide)
  obtain ⟨hl,hu⟩ := abs_le.mp he
  constructor <;> linarith [show 0 ≤ D*(2*j+t) by positivity,show 0 ≤ h*t by positivity]

/-- Use a progression j = i*t along which the product has small first
differences. Its second difference on a longer step forces a crossing
of Y for at least one of the two neighboring choices of cofactor. -/
lemma overshoot {T Y b s t D : ℤ} (hT : 1 ≤ T) (hb : 0 < b) (hu : b ≤ 64*T^6)
    (hy : b*(b^2+s) ≤ Y) (hz : Y < b*(b^2+s)+b)
    (ht : 1 ≤ t) (ht' : t ≤ T) (hd : 0 ≤ D) (hd' : D ≤ 8*t)
    (he : |t*s-D*b| ≤ 64*T^5) :
    ∃ j c : ℤ, 0 ≤ j ∧ j ≤ 18*T^2 ∧ Y < (b+j)*c ∧ (b+j)*c ≤ Y+4000*T^5 ∧
      c ≤ b^2+s+j^2+1 := by
  let K := (8*T^2/t+1).toNat
  have hk : (K:ℤ) = 8*T^2/t+1 := Int.toNat_of_nonneg (by positivity)
  have hlo : 8*T^2 ≤ K*t := by
    rw [hk,add_mul,one_mul]
    have := Int.emod_add_ediv_mul (8*T^2) t
    have := Int.emod_lt_of_pos (8*T^2) (by omega : 0 < t)
    linarith
  have hhi : (K:ℤ)*t ≤ 9*T^2 := by
    rw [hk,add_mul,one_mul]
    nlinarith [Int.ediv_mul_le (8*T^2) (by omega : t ≠ 0)]
  let c (h : ℤ) (i : ℕ) := b^2+s-i*(b*t+D)+(i*t)^2+h
  let f (h : ℤ) (i : ℕ) := (b+i*t)*c h i
  have hf : f 0 (2*K)-2*f 1 K+f 0 0 =
      6*(K*t)^3-2*(K*t)*(K*D)-2*(b+K*t) := by
    unfold f c
    push_cast
    ring
  have hbig : 2*b ≤ f 0 (2*K)-2*f 1 K+f 0 0 := by
    rw [hf]
    have hkd := mul_le_mul_of_nonneg_left hd' (by positivity : 0 ≤ (K:ℤ))
    have h1 : (K:ℤ)*t*(K*D) ≤ (9*T^2)*(72*T^2) := by
      exact mul_le_mul hhi (by linarith) (by positivity) (by positivity)
    have h2 := pow_le_pow_left₀ (by positivity) hlo 3
    have h3 := pow_le_pow_right₀ hT (show 4 ≤ 6 by decide)
    have h4 := pow_le_pow_right₀ hT (show 2 ≤ 6 by decide)
    linarith
  have h0 : f 0 0 = b*(b^2+s) := by simp [f,c]
  have h1 : f 1 0 = b*(b^2+s)+b := by simp [f,c]; ring
  obtain ⟨h,n,hh,hh',hn,hn'⟩ :
      ∃ (h : ℤ) (n : ℕ), 0 ≤ h ∧ h ≤ 1 ∧ n ≤ 2*K ∧
        ((f h 0 ≤ Y ∧ Y < f h n) ∨ (Y < f h 0 ∧ f h n ≤ Y)) := by
    by_cases h : Y < f 0 (2*K)
    · exact ⟨0,2*K,by omega,by omega,le_rfl,Or.inl ⟨by omega,h⟩⟩
    · exact ⟨1,K,by omega,by omega,by omega,Or.inr ⟨by omega,by omega⟩⟩
  have hrs (i : ℕ) (hi : i ≤ n) : (i:ℤ)*t ≤ 18*T^2 := by
    have := mul_le_mul_of_nonneg_right
      (show (i:ℤ) ≤ 2*K by exact_mod_cast hi.trans hn) (by omega : 0 ≤ t)
    linarith
  have hs (i : ℕ) (hi : i < n) : |f h (i+1)-f h i| ≤ 4000*T^5 := by
    have := hrs (i+1) hi
    push_cast at this
    unfold f c
    push_cast
    rw [add_mul (i:ℤ) 1 t,one_mul]
    exact step_bound hT ht ht' hd hd' (by positivity) (by linarith) he hh hh' i rfl
  obtain ⟨i,hi,hx,hx'⟩ := cross hn' hs
  refine ⟨i*t,c h i,by positivity,hrs i hi,hx,hx',?_⟩
  unfold c
  linarith [show 0 ≤ (i:ℤ)*(b*t+D) by positivity]

theorem near_product {T Y : ℕ} (ht : 32 ≤ T) (hy : 0 < Y) (hz : Y < (64*T^6)^3) :
    ∃ m c : ℕ, 0 < m ∧ m ≤ 128*T^6 ∧ 0 < c ∧ c ≤ 128*T^6*m ∧
      Y < m*c ∧ m*c ≤ Y+4000*T^5 := by
  let b := Nat.nthRoot 3 Y
  have hb : 0 < b := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by simpa using (show 1 ≤ Y by omega))
  have hb' : b ≤ 64*T^6 := ((Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mpr hz).le
  have hby : b^3 ≤ Y := Nat.pow_nthRoot_le (.inl (by decide))
  have hyb : Y < (b+1)^3 := (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mp (by exact Nat.lt_succ_self _)
  let s := Y/b-b^2
  have hq : b^2 ≤ Y/b := (Nat.le_div_iff_mul_le hb).mpr (by nlinarith)
  have hqs : b^2+s = Y/b := Nat.add_sub_of_le hq
  have h1 : b*(b^2+s) ≤ Y := by rw [hqs]; exact Nat.mul_div_le _ _
  have h2 : Y < b*(b^2+s)+b := by
    rw [hqs]
    have := Nat.mod_add_div Y b
    have := Nat.mod_lt Y hb
    omega
  have hs : s ≤ 7*b := by
    apply le_of_mul_le_mul_left _ hb
    nlinarith [show 1 ≤ b by omega]
  obtain ⟨t,D,ht1,ht2,hd,hd',he⟩ :=
    slope (T := T) (b := b) (s := s) (by omega) (by omega) (by exact_mod_cast hb')
      (by omega) (by omega)
  obtain ⟨j,c,hj,hj',hl,hu,hc⟩ := overshoot (Y := Y) (by omega) (by omega)
    (by exact_mod_cast hb') (by exact_mod_cast h1) (by exact_mod_cast h2)
    ht1 ht2 hd hd' he
  have hx : 0 < (b:ℤ)+j := by omega
  have hcp : 0 < c := pos_of_mul_pos_right (lt_of_le_of_lt (by positivity) hl) hx.le
  have hp : (32:ℤ) ≤ T := by omega
  have hsmall : j^2 ≤ (T:ℤ)^6 := by
    calc
      _ ≤ (18*(T:ℤ)^2)^2 := by gcongr
      _ = 324*(T:ℤ)^4 := by ring
      _ ≤ (T:ℤ)^2*T^4 := by gcongr; nlinarith
      _ = _ := by ring
  have hlarge : 1 ≤ (T:ℤ)^6 := one_le_pow₀ (by omega)
  have hm : (b:ℤ)+j ≤ 128*(T:ℤ)^6 := by
    have hbz : (b:ℤ) ≤ 64*(T:ℤ)^6 := by exact_mod_cast hb'
    nlinarith [show (T:ℤ)^2 ≤ (T:ℤ)^6 from pow_le_pow_right₀ (by omega) (by decide)]
  have hcm : c ≤ 128*(T:ℤ)^6*(b+j) := by
    have hbz : (b:ℤ) ≤ 64*(T:ℤ)^6 := by exact_mod_cast hb'
    have hbp : 1 ≤ (b:ℤ) := by omega
    nlinarith [show (s:ℤ) ≤ 7*b by omega, mul_le_mul_of_nonneg_right hbz (by omega : 0 ≤ (b:ℤ)),
      mul_le_mul_of_nonneg_left hbp (by positivity : 0 ≤ (T:ℤ)^6),
      mul_le_mul_of_nonneg_right hlarge (by omega : 0 ≤ (b:ℤ)),
      show 0 ≤ (T:ℤ)^6*j by positivity]
  lift j to ℕ using hj
  lift c to ℕ using hcp.le
  exact ⟨b+j,c,by omega,by exact_mod_cast hm,by omega,by exact_mod_cast hcm,
    by exact_mod_cast hl,by exact_mod_cast hu⟩

lemma scale {N : ℕ} (hN : 32^24 ≤ N) :
    ∃ r : ℕ, let T := 2^r; T^24 ≤ N ∧ N < (2*T)^24 ∧ 32 ≤ T := by
  obtain ⟨r,hr,hr'⟩ := exists_nat_pow_near (by omega : 1 ≤ N) (by decide : 1 < (2:ℕ)^24)
  let T := 2^r
  have h1 : T^24 ≤ N := by unfold T; rw [pow_right_comm]; exact hr
  have h2 : N < (2*T)^24 := by
    unfold T
    rw [mul_pow, pow_right_comm 2 r 24, mul_comm, ← pow_succ]
    exact hr'
  have ht : 32 ≤ T := by
    by_contra! h
    have hr4 : r ≤ 4 := by
      by_contra! h'
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 5 ≤ r by omega)
      unfold T at h
      omega
    have := Nat.pow_le_pow_right (by decide : 0 < 2^24) (show r+1 ≤ 5 by omega)
    omega
  exact ⟨r,h1,h2,ht⟩

lemma dyadic (k : ℕ) : Practical (2^k) := by
  induction k with
  | zero => simpa using practical_one
  | succ k ih =>
    rw [pow_succ]
    exact practical_mul ih (by decide) (by have := double_bound ih; have := ih.1; omega)

lemma short_multiple {N T A : ℕ} (h1 : T^24 ≤ N) (h2 : N < (2*T)^24) (ht : 32 ≤ T)
    (ha : Practical A) (hl : 128*T^6 ≤ A) (hh : A ≤ 256*T^6) :
    ∃ q : ℕ, N < q ∧ q ≤ N+A*(4000*T^5) ∧ Practical q ∧ A ∣ q := by
  have hap := ha.1
  have han : A ≤ N := by
    apply le_trans _ h1
    apply le_trans hh
    calc
      _ ≤ T^18*T^6 := Nat.mul_le_mul_right _ (le_trans (by decide : 256 ≤ 32^18)
        (Nat.pow_le_pow_left ht _))
      _ = _ := by ring
  have hy : 0 < N/A := Nat.div_pos han hap
  have hz : N/A < (64*T^6)^3 := by
    rw [Nat.div_lt_iff_lt_mul hap]
    apply lt_of_lt_of_le h2
    apply le_trans _ (Nat.mul_le_mul_left _ hl)
    ring_nf
    omega
  obtain ⟨m,c,hm,hu,hc,hv,hlo,hhi⟩ := near_product ht hy hz
  have hp := practical_mul ha hm ((hu.trans hl).trans ((self_le_divisor_sum hap).trans (Nat.le_succ _)))
  refine ⟨A*m*c,?_,?_,practical_mul hp hc
    ((hv.trans (Nat.mul_le_mul_right _ hl)).trans ((self_le_divisor_sum hp.1).trans (Nat.le_succ _))),
    dvd_mul_of_dvd_left (dvd_mul_right A m) c⟩
  · rw [mul_assoc,mul_comm A]
    exact (Nat.div_lt_iff_lt_mul hap).mp hlo
  · calc
      _ = A*(m*c) := mul_assoc _ _ _
      _ ≤ A*(N/A+4000*T^5) := Nat.mul_le_mul_left _ hhi
      _ = A*(N/A)+A*(4000*T^5) := by ring
      _ ≤ _ := Nat.add_le_add_right (Nat.mul_div_le N A) _


/-- The gap to the next practical number is O(N^(11/24)).
The scale T satisfies T^24 ≤ N < (2T)^24. -/
theorem short_interval {N : ℕ} (hN : 32^24 ≤ N) :
    ∃ T q : ℕ, T^24 ≤ N ∧ N < (2*T)^24 ∧ N < q ∧ q ≤ N+512000*T^11 ∧ Practical q := by
  obtain ⟨r,h1,h2,ht⟩ := scale hN
  let T := 2^r
  have ha : Practical (128*T^6) := by
    simpa [pow_add,pow_mul,T] using dyadic (7+r*6)
  obtain ⟨q,hq,hu,hp,_⟩ := short_multiple h1 h2 ht ha le_rfl (by unfold T; omega)
  exact ⟨T,q,h1,h2,hq,by convert hu using 1; unfold T; ring,hp⟩

lemma divisor_power_bound (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ n : ℕ, 0 < n → (#n.divisors)^k ≤ C*n := by
  refine ⟨(k^k)^(2^k),?_⟩
  intro n hn
  let S := n.primeFactors
  have hh (p : ℕ) (hp : p ∈ S) :
      (n.factorization p+1)^k ≤ (if p < 2^k then k^k else 1)*p^(n.factorization p) := by
    let e := n.factorization p
    have h2 := (Nat.prime_of_mem_primeFactors hp).two_le
    split
    · have hq : e+1 ≤ k*2^(e/k) := by
        have h1 := Nat.mod_add_div e k
        have h2 := Nat.mod_lt e hk
        have h3 := Nat.mul_le_mul_left k (show e/k+1 ≤ 2^(e/k) from Nat.lt_two_pow_self)
        rw [mul_add,mul_one] at h3
        omega
      calc
        _ ≤ (k*2^(e/k))^k := Nat.pow_le_pow_left hq _
        _ = k^k * 2^(e/k*k) := by rw [mul_pow,pow_mul]
        _ ≤ _ := Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left h2 _).trans
          (Nat.pow_le_pow_right (by omega) (Nat.div_mul_le_self e k)))
    · rename_i h
      rw [one_mul]
      calc
        _ ≤ (2^e)^k := Nat.pow_le_pow_left (show e+1 ≤ 2^e from Nat.lt_two_pow_self) _
        _ = (2^k)^e := pow_right_comm _ _ _
        _ ≤ _ := Nat.pow_le_pow_left (by omega) _
  rw [Nat.card_divisors hn.ne', ← prod_pow]
  apply le_trans (prod_le_prod' hh)
  have hS : (∏ x ∈ S, x ^ n.factorization x) = n := by
    simpa [Finsupp.prod, Nat.support_factorization,S] using Nat.prod_factorization_pow_eq_self hn.ne'
  rw [prod_mul_distrib, hS, ← prod_filter, prod_const]
  have hcard : #(S.filter (· < 2^k)) ≤ 2^k := by
    simpa using card_le_card (show S.filter (· < 2^k) ⊆ range (2^k) from
      fun _ hh => mem_range.mpr (mem_filter.mp hh).2)
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by positivity) hcard)

/-- Every d in a full dyadic interval divides one of the practical outputs. -/
lemma many_divisors {N r : ℕ} (T : ℕ) (he : T = 2^r)
    (h1 : T^24 ≤ N) (h2 : N < (2*T)^24) (ht : 32 ≤ T) :
    ∃ S : Finset ℕ, (∀ q ∈ S, N < q ∧ q ≤ N+1024000*T^11 ∧ Practical q) ∧
      T^3 ≤ ∑ q ∈ S, #q.divisors := by
  classical
  let S := (Ioc N (N+1024000*T^11)).filter Practical
  refine ⟨S,fun q h => ⟨(mem_Ioc.mp (mem_filter.mp h).1).1,
    (mem_Ioc.mp (mem_filter.mp h).1).2,(mem_filter.mp h).2⟩,?_⟩
  have hsub : Ico (T^3) (2*T^3) ⊆ S.biUnion Nat.divisors := by
    intro d hd
    obtain ⟨hl,hu⟩ := mem_Ico.mp hd
    have ha : Practical (128*T^3) := by
      simpa [he,pow_add,pow_mul] using dyadic (7+r*3)
    have hpd := practical_mul ha (show 0 < d from lt_of_lt_of_le (by positivity) hl)
      (by have := self_le_divisor_sum ha.1; omega)
    have hlow : 128*T^6 ≤ 128*T^3*d := by
      calc
        _ = 128*T^3*T^3 := by ring
        _ ≤ _ := Nat.mul_le_mul_left _ hl
    have hhigh : 128*T^3*d ≤ 256*T^6 := by
      calc
        _ ≤ 128*T^3*(2*T^3) := Nat.mul_le_mul_left _ hu.le
        _ = _ := by ring
    obtain ⟨q,hq,hq',hp,hdiv⟩ := short_multiple h1 h2 ht hpd hlow hhigh
    have hh : q ≤ N+1024000*T^11 := by
      refine hq'.trans (Nat.add_le_add_left ?_ N)
      exact (Nat.mul_le_mul_right (4000*T^5) hhigh).trans (by ring_nf; exact le_rfl)
    exact mem_biUnion.mpr ⟨q,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hq,hh⟩,hp⟩,
      Nat.mem_divisors.mpr ⟨(dvd_mul_left _ _).trans hdiv,hp.1.ne'⟩⟩
  have := (card_le_card hsub).trans (card_biUnion_le)
  rw [Nat.card_Ico] at this
  omega

/-- For fixed k > 8 the lower bound is of order N^(1/8 - 1/k).
No effectiveness of an asymptotic threshold is needed in this finite version. -/
theorem many_short (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ N : ℕ, 32^24 ≤ N → ∃ (T : ℕ) (S : Finset ℕ),
      T^24 ≤ N ∧ N < (2*T)^24 ∧
      (∀ q ∈ S, N < q ∧ q ≤ N+1024000*T^11 ∧ Practical q) ∧
      T^(3*k) ≤ C*T^24*(#S)^k := by
  obtain ⟨C,hC⟩ := divisor_power_bound k hk
  refine ⟨C*18000000,?_⟩
  intro N hN
  obtain ⟨r,h1,h2,ht⟩ := scale hN
  let T := 2^r
  obtain ⟨S,hS,hs⟩ := many_divisors T (r := r) rfl h1 h2 ht
  refine ⟨T,S,h1,h2,hS,?_⟩
  have hn : S.Nonempty := by
    by_contra! h
    rw [h,sum_empty] at hs
    have : 0 < T^3 := by unfold T; positivity
    omega
  obtain ⟨q,hq,hu⟩ := exists_max_image S (fun q => #q.divisors) hn
  obtain ⟨_,hup,hp⟩ := hS q hq
  have hz : q ≤ 18000000*T^24 := by
    change N < (2*T)^24 at h2
    rw [mul_pow] at h2
    have := Nat.pow_le_pow_right (show 0 < T by unfold T; positivity) (show 11 ≤ 24 by decide)
    omega
  have hle : T^3 ≤ #S * #q.divisors := by
    simpa using hs.trans (sum_le_sum hu)
  calc
    _ = (T^3)^k := pow_mul _ _ _
    _ ≤ (#S * #q.divisors)^k := Nat.pow_le_pow_left hle _
    _ = (#q.divisors)^k * (#S)^k := by rw [mul_pow,mul_comm]
    _ ≤ (C*(18000000*T^24)) * (#S)^k :=
      Nat.mul_le_mul_right _ ((hC q hp.1).trans (Nat.mul_le_mul_left _ hz))
    _ = _ := by ring

theorem witness_iff (n : ℕ) : 0 < a n ↔ ∃ p, P n p := by
  apply Set.ncard_pos
  exact (Set.finite_lt_nat n).subset (fun _ hp => hp.2.1)

theorem small_prime {n p : ℕ} (h : p = 3 ∨ p = 5 ∨ p = 7) (hlt : p < n)
    (hq : (n-p).Prime ∨ Practical (n-p)) : 0 < a n := by
  have h6 : Practical 6 := practical_mul (m := 2) (u := 3) practical_two
    (by decide) (by linarith [double_bound practical_two])
  have h8 : Practical 8 := dyadic 3
  apply (witness_iff n).mpr
  refine ⟨p,?_,hlt,?_,?_,hq⟩
  · rcases h with rfl|rfl|rfl <;> decide
  · rcases h with rfl|rfl|rfl
    · exact practical_two
    · exact practical_four
    · exact h6
  · rcases h with rfl|rfl|rfl
    · exact practical_four
    · exact h6
    · exact h8

theorem triple {q : ℕ} (h : Practical q) :
    0 < a (q+3) ∧ 0 < a (q+5) ∧ 0 < a (q+7) := by
  have hp := h.1
  exact ⟨small_prime (p := 3) (by decide) (by omega) (Or.inr (by simpa using h)),
    small_prime (p := 5) (by decide) (by omega) (Or.inr (by simpa using h)),
    small_prime (p := 7) (by decide) (by omega) (Or.inr (by simpa using h))⟩

theorem frequent_triples (k : ℕ) (hk : 0 < k) :
    ∃ C : ℕ, ∀ N : ℕ, 32^24 ≤ N → ∃ (T : ℕ) (S : Finset ℕ),
      T^24 ≤ N ∧ N < (2*T)^24 ∧
      (∀ q ∈ S, N < q ∧ q ≤ N+1024000*T^11 ∧ Even q ∧
        0 < a (q+3) ∧ 0 < a (q+5) ∧ 0 < a (q+7)) ∧
      T^(3*k) ≤ C*T^24*(#S)^k := by
  obtain ⟨C,hC⟩ := many_short k hk
  refine ⟨C,fun N hN => ?_⟩
  obtain ⟨T,S,h1,h2,h3,h4⟩ := hC N hN
  refine ⟨T,S,h1,h2,?_,h4⟩
  intro q hq
  obtain ⟨hl,hu,hp⟩ := h3 q hq
  refine ⟨hl,hu,?_,triple hp⟩
  rcases Nat.even_or_odd q with hh|hh
  · exact hh
  · have := odd_practical_eq_one hp hh
    omega

-- Even inputs. The unit is a legitimate practical remainder.
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n → Even n →
    let ok (m : ℕ) :=
      (∀ u v : ℕ, m = u*v → 4*u^3 < m → v.minFac ≤ (∑ d ∈ u.divisors, d) + 1) ∧
      (∀ u q : ℕ, m = u*q → q.Prime → 2*m < q^2 → q ≤ (∑ d ∈ u.divisors, d) + 1)
    (∀ p : ℕ, p = 3 ∨ p = 5 ∨ p = 7 → ¬ (n-p).Prime) →
    ∃ p : ℕ, 7 < p ∧ p < n ∧ p.Prime ∧ ok (p-1) ∧ ok (p+1) ∧
      ((n-p).Prime ∨ n-p = 1)

-- Odd inputs left after the three small primes. Here the remainder is even.
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n → Odd n →
    let ok (m : ℕ) :=
      (∀ u v : ℕ, m = u*v → 4*u^3 < m → v.minFac ≤ (∑ d ∈ u.divisors, d) + 1) ∧
      (∀ u q : ℕ, m = u*q → q.Prime → 2*m < q^2 → q ≤ (∑ d ∈ u.divisors, d) + 1)
    (∀ p : ℕ, p = 3 ∨ p = 5 ∨ p = 7 → ¬ ok (n-p)) →
    ∃ p : ℕ, 7 < p ∧ p < n ∧ p.Prime ∧ ok (p-1) ∧ ok (p+1) ∧ ok (n-p)

theorem main : H1 → H2 → OMA.R_oeis_a210480_R1.H2 := by
  intro he ho n hn
  by_cases h : ∃ p : ℕ, (p = 3 ∨ p = 5 ∨ p = 7) ∧ ((n-p).Prime ∨ Practical (n-p))
  · obtain ⟨p,hp,hq⟩ := h
    exact small_prime hp (by omega) hq
  apply (witness_iff n).mpr
  rcases Nat.even_or_odd n with hpar|hpar
  · obtain ⟨p,hl,hu,hp,ha,hb,hq⟩ := he n hn hpar (fun p h1 h2 => h ⟨p,h1,Or.inl h2⟩)
    refine ⟨p,hp,hu,(sieve_iff (by omega)).mpr ha,(sieve_iff (by omega)).mpr hb,?_⟩
    rcases hq with hq|hq
    · exact Or.inl hq
    · exact Or.inr (by rw [hq]; exact practical_one)
  · obtain ⟨p,hl,hu,hp,ha,hb,hq⟩ := ho n hn hpar
      (fun p h1 h2 => h ⟨p,h1,Or.inr ((sieve_iff (by omega)).mpr h2)⟩)
    exact ⟨p,hp,hu,(sieve_iff (by omega)).mpr ha,(sieve_iff (by omega)).mpr hb,
      Or.inr ((sieve_iff (by omega)).mpr hq)⟩

end OMA.R_oeis_a210480_R1_H2_R2
