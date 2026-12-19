import OMAReductions.R_OeisA238568_conjecture_2_R1

-- Reduction OeisA238568.conjecture_2.R1.H2.R2 of step OeisA238568.conjecture_2.R1.H2
-- Credit: @Falcury

namespace OMA.R_OeisA238568_conjecture_2_R1_H2_R2

/-!
# Detecting two different prime values using von Mangoldt weights

Use the image of the sample map, so a long prime gap cannot give a
large contribution by repeating one value. A composite prime power in
the image contributes at most once per prime base. Separate squares
near the upper end from powers of exponent at least three. In particular
the second estimate involves only ordinary primes, independently of
the distribution of the samples in prime gaps.
-/

open Finset ArithmeticFunction

/-- A lower bound for the sampled sum. It includes all prime powers. -/
def H1 : Prop :=
  ∀ n : ℕ, 72 < n →
    5 * (n : ℝ) ≤ 12 * ∑ m ∈ (Ico 1 n).image (fun k => n^2 - (k*n).primeCounting), Λ m

/-- A finite certificate involving π, primes below 2048 and only integer operations.
The product includes n² to pay for the one possible prime sample. -/
def H2 : Prop :=
  ∀ n : ℕ, 72 < n → n < 2048 →
    let D := ((n-1)*n).primeCounting
    (n^2 * ∏ p ∈ (range n).filter
      (fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D)), p)^12 < 144^n

/- Two explicit indices for each nonexceptional small input.
The kernel checks both prime counts and primalities. -/
set_option maxRecDepth 20000 in
set_option maxHeartbeats 3200000 in
lemma smallCases (n : ℕ) (hn : n ≤ 72) (ha : OeisA238568.a n = 1) :
    n ∈ ({2,3,4,8,10,24,41} : Set ℕ) := by
  have hn' : 2 ≤ n := by
    by_contra! h
    interval_cases n <;> simp [OeisA238568.a] at ha
  let pairs : List (ℕ × ℕ) :=
    [(0,0), (0,0), (0,0), (0,0), (0,0), (3,4), (2,3), (2,3), (0,0), (5,8),
     (0,0), (2,4), (1,5), (1,3), (6,8), (3,9), (3,7), (6,8), (1,2), (1,2),
     (3,9), (1,13), (4,9), (5,8), (0,0), (9,12), (2,15), (4,13), (3,21), (4,15),
     (2,6), (3,6), (1,18), (5,7), (5,19), (16,17), (6,12), (5,8), (2,17), (9,11),
     (29,37), (0,0), (2,8), (7,13), (2,5), (1,3), (3,14), (7,15), (6,7), (4,6),
     (5,11), (6,27), (1,2), (5,15), (3,8), (45,49), (14,19), (6,28), (34,36), (17,58),
     (1,3), (2,5), (16,27), (38,41), (20,23), (5,13), (28,30), (2,13), (9,12), (4,10),
     (24,28), (1,23), (6,27)]
  let test := fun u : ℕ =>
    if u ≤ 72 then decide u.Prime else decide (Nat.gcd u (Nat.factorial 72) = 1)
  have ht (u : ℕ) (hu : u < 73^2) : test u = true ↔ u.Prime := by
    unfold test
    split
    · simp
    · rename_i h
      rw [decide_eq_true_eq, ← Nat.coprime_iff_gcd_eq_one]
      refine ⟨fun hc => ?_, fun hp => hp.coprime_factorial_of_lt (by omega)⟩
      by_contra hp
      have hh := (Nat.coprime_factorial_iff (by omega : u ≠ 1)).mp hc
      have hl := Nat.minFac_sq_le_self (by omega : 0 < u) hp
      nlinarith
  let pc := fun v => Nat.count (fun t => test t = true) (v+1)
  have hpc (v : ℕ) (hv : v ≤ 72^2) : pc v = v.primeCounting := by
    unfold pc Nat.primeCounting Nat.primeCounting'
    rw [Nat.count_eq_card_filter_range, Nat.count_eq_card_filter_range]
    congr 1
    apply filter_congr
    intro t h
    exact ht t (by have := mem_range.mp h; omega)
  have tbl : ∀ m ∈ List.range' 2 71, m ∈ ([2,3,4,8,10,24,41] : List ℕ) ∨
      let q := pairs.getD m (0,0)
      1 ≤ q.1 ∧ q.1 < q.2 ∧ q.2 < m ∧
        test (m^2 - pc (q.1*m)) = true ∧
        test (m^2 - pc (q.2*m)) = true := by
    unfold pairs pc test
    decide +kernel
  rcases tbl n (List.mem_range'_1.mpr ⟨hn', by omega⟩) with h|h
  · simpa using h
  · let q := pairs.getD n (0,0)
    obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := h
    change 1 ≤ q.1 at h₁
    change q.1 < q.2 at h₂
    change q.2 < n at h₃
    have hn2 : n ^ 2 ≤ 72^2 := Nat.pow_le_pow_left hn _
    have hl₁ : q.1*n ≤ 72^2 := by nlinarith
    have hl₂ : q.2*n ≤ 72^2 := by nlinarith
    change test (n^2 - pc (q.1*n)) = true at h₄
    change test (n^2 - pc (q.2*n)) = true at h₅
    rw [hpc _ hl₁, ht _ (by omega)] at h₄
    rw [hpc _ hl₂, ht _ (by omega)] at h₅
    unfold OeisA238568.a at ha
    obtain ⟨w, hw⟩ := card_eq_one.mp ha
    have hq : q.1 = w := mem_singleton.mp (hw ▸
      (show q.1 ∈ (Ico 1 n).filter (fun k => (n^2 - (k*n).primeCounting).Prime) from
        mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁, h₂.trans h₃⟩, h₄⟩))
    have hr : q.2 = w := mem_singleton.mp (hw ▸
      (show q.2 ∈ (Ico 1 n).filter (fun k => (n^2 - (k*n).primeCounting).Prime) from
        mem_filter.mpr ⟨mem_Ico.mpr ⟨h₁.trans h₂.le, h₃⟩, h₅⟩))
    omega

/-- Every sample lies in the same multiplicative interval of ratio less
than two. The elementary parity bound on π suffices here. -/
lemma sampleWindow {n k : ℕ} (hn : 72 < n) (hk : k ∈ Ico 1 n) :
    let m := n^2 - (k*n).primeCounting
    m < n^2 ∧ n^2 < 2*m ∧ n^2 ≤ m + ((n-1)*n).primeCounting := by
  obtain ⟨hl, hh⟩ := mem_Ico.mp hk
  have hx : 2 ≤ k*n := by nlinarith
  have hpos : (k*n).primeCounting ≠ 0 :=
    fun h => (by have := Nat.primeCounting_eq_zero_iff.mp h; omega)
  have ha := Nat.primeCounting_add_le (a := 2) (k := 2) (by decide)
    (by decide) (k*n-2)
  rw [show 2 + (k*n-2) = k*n by omega, Nat.totient_two, one_mul,
    show Nat.primeCounting 2 = 1 by decide] at ha
  have hm := Nat.monotone_primeCounting (Nat.mul_le_mul_right n (show k ≤ n-1 by omega))
  have hb : k*n + 2 < n^2 := by nlinarith
  dsimp only
  omega

lemma powUnique {p a b L : ℕ} (hp : 2 ≤ p) (h₁ : L < 2 * p^a)
    (h₂ : p^b < L) : b ≤ a := by
  by_contra! h
  have h₃ : p^(a+1) ≤ p^b := Nat.pow_le_pow_right (by omega) h
  rw [pow_succ] at h₃
  nlinarith

/-- Each composite prime power in the window comes from a distinct base.
The square bases are near n. All higher powers have small bases. -/
lemma baseWindow {m L D : ℕ} (hm : m < L) (hl : L < 2*m)
    (hd : L ≤ m + D) (hc : ¬ m.Prime) (hp : IsPrimePow m) :
    m.minFac.Prime ∧ (m.minFac^3 ≤ L ∨ L ≤ m.minFac^2 + D) := by
  obtain ⟨p, k, hpr, hk, rfl⟩ := hp
  rw [← Nat.prime_iff] at hpr
  rw [hpr.pow_minFac hk.ne']
  refine ⟨hpr, ?_⟩
  have he : k ≠ 1 := by rintro rfl; simp [hpr] at hc
  by_cases h : k = 2
  · subst k
    exact Or.inr hd
  · exact Or.inl ((Nat.pow_le_pow_right hpr.pos (show 3 ≤ k by omega)).trans hm.le)

lemma properWeight {n D : ℕ} (S : Finset ℕ)
    (hs : ∀ m ∈ S, m < n^2 ∧ n^2 < 2*m ∧ n^2 ≤ m+D) :
    (∑ m ∈ S.filter (fun m => ¬ m.Prime ∧ IsPrimePow m), Λ m) ≤
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D)),
        Real.log (p : ℝ) := by
  let A := S.filter fun m => ¬ m.Prime ∧ IsPrimePow m
  let B := (range n).filter fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D)
  have hbase : ∀ m ∈ A, m.minFac ∈ B := by
    intro m hm
    obtain ⟨hm', hc, hp⟩ := mem_filter.mp hm
    obtain ⟨hl, hh, hd⟩ := hs m hm'
    have h₁ := baseWindow hl hh hd hc hp
    have h₂ : m.minFac ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hc
    exact mem_filter.mpr ⟨mem_range.mpr (by nlinarith), h₁⟩
  have hinj : Set.InjOn Nat.minFac A := by
    intro x hx y hy he
    have hp := (mem_filter.mp (hbase x hx)).2.1.two_le
    obtain ⟨hx', _, hp₁⟩ := mem_filter.mp hx
    obtain ⟨hy', _, hp₂⟩ := mem_filter.mp hy
    obtain ⟨hl, hr, _⟩ := hs x hx'
    obtain ⟨hl', hr', _⟩ := hs y hy'
    have hxpow := hp₁.minFac_pow_factorization_eq
    have hypow := hp₂.minFac_pow_factorization_eq
    change x.minFac = y.minFac at he
    rw [← he] at hypow
    let a := x.factorization x.minFac
    let b := y.factorization x.minFac
    have h₁ : b ≤ a := powUnique (L := n^2) hp
      (by unfold a; rwa [hxpow]) (by unfold b; rwa [hypow])
    have h₂ : a ≤ b := powUnique (L := n^2) hp
      (by unfold b; rwa [hypow]) (by unfold a; rwa [hxpow])
    exact hxpow.symm.trans ((congrArg (fun k => x.minFac^k) (le_antisymm h₂ h₁)).trans hypow)
  have hsub : A.image Nat.minFac ⊆ B := image_subset_iff.mpr hbase
  calc
    (∑ m ∈ A, Λ m) = ∑ p ∈ A.image Nat.minFac, Real.log (p : ℝ) := by
      rw [sum_image hinj]
      exact sum_congr rfl fun m hm => by
        rw [vonMangoldt_apply, if_pos (mem_filter.mp hm).2.2]
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hsub fun p hp _ =>
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.1.one_le)

lemma singleWeight {n : ℕ} (hn : 72 < n) (ha : OeisA238568.a n = 1) :
    let S := (Ico 1 n).image (fun k => n^2 - (k*n).primeCounting)
    (∑ m ∈ S, Λ m) ≤ Real.log ((n^2 : ℕ) : ℝ) +
      ∑ m ∈ S.filter (fun m => ¬ m.Prime ∧ IsPrimePow m), Λ m := by
  intro S
  unfold OeisA238568.a at ha
  obtain ⟨k, hk⟩ := card_eq_one.mp ha
  let m := n^2 - (k*n).primeCounting
  have hk' : k ∈ Ico 1 n ∧ m.Prime := mem_filter.mp (hk.symm ▸ mem_singleton_self k)
  have he : S.filter Nat.Prime = {m} := by
    ext x
    rw [mem_filter, mem_singleton]
    constructor
    · rintro ⟨hx, hprime⟩
      obtain ⟨j, hj, rfl⟩ := mem_image.mp hx
      have hj' : j ∈ (Ico 1 n).filter (fun j => (n^2 - (j*n).primeCounting).Prime) :=
        mem_filter.mpr ⟨hj, hprime⟩
      rw [hk, mem_singleton] at hj'
      subst j
      rfl
    · rintro rfl
      exact ⟨mem_image.mpr ⟨k, hk'.1, rfl⟩, hk'.2⟩
  have hnon : (∑ x ∈ S.filter (fun x => ¬ x.Prime), Λ x) =
      ∑ x ∈ S.filter (fun x => ¬ x.Prime ∧ IsPrimePow x), Λ x := by
    rw [← filter_filter]
    symm
    exact sum_subset (filter_subset _ _) fun x hx h =>
      vonMangoldt_eq_zero_iff.mpr (fun hp => h (mem_filter.mpr ⟨hx, hp⟩))
  rw [← sum_filter_add_sum_filter_not S Nat.Prime, he, sum_singleton, hnon,
    vonMangoldt_apply_prime hk'.2]
  have hlt : m < n^2 := (sampleWindow hn hk'.1).1
  exact add_le_add (Real.log_le_log (by exact_mod_cast hk'.2.pos)
    (by exact_mod_cast hlt.le)) le_rfl

open Real

lemma log4Upper : Real.log 4 < 7 / 5 := by
  rw [show (4 : ℝ) = 2^2 by norm_num, Real.log_pow]
  norm_num
  linarith [Real.log_two_lt_d9]

lemma logBounds {n : ℕ} (hn : 2048 ≤ n) :
    7 ≤ Real.log n ∧ Real.log n ≤ (n : ℝ) / 200 := by
  have hn' : (2048 : ℝ) ≤ n := by exact_mod_cast hn
  have h : Real.log 2048 = 11 * Real.log 2 := by
    rw [show (2048 : ℝ) = 2^11 by norm_num, Real.log_pow]
    norm_num
  constructor
  · have := Real.log_le_log (by norm_num : (0 : ℝ) < 2048) hn'
    linarith [Real.log_two_gt_d9]
  · have hx := Real.log_le_sub_one_of_pos (show (0 : ℝ) < n/2048 by linarith)
    rw [Real.log_div (by linarith) (by norm_num)] at hx
    linarith [Real.log_two_lt_d9]

lemma countBound {n : ℕ} (hn : 2048 ≤ n) :
    let D := ((n-1)*n).primeCounting
    (D : ℝ) * Real.log n ≤ 141/100 * (n : ℝ)^2 := by
  intro D
  have hn' : (2048 : ℝ) ≤ n := by exact_mod_cast hn
  have hh : 1 < (n : ℝ)^2 := by nlinarith
  have h := Chebyshev.pi_le_log4_mul_div hh
  rw [Real.sqrt_sq (by positivity), show ⌊(n : ℝ)^2⌋₊ = n^2 by
    rw [← Nat.cast_pow, Nat.floor_natCast]] at h
  have hd : (D : ℝ) ≤ ((n^2 : ℕ).primeCounting : ℝ) := by
    exact_mod_cast Nat.monotone_primeCounting (show (n-1)*n ≤ n^2 by
      rw [sq]; exact Nat.mul_le_mul_right n (Nat.sub_le _ _))
  obtain ⟨hl,hu⟩ := logBounds hn
  have hl' : 0 < Real.log n := by linarith
  have ha := mul_le_mul_of_nonneg_right (hd.trans h) hl'.le
  rw [add_mul, div_mul_cancel₀ _ hl'.ne'] at ha
  nlinarith [mul_le_mul_of_nonneg_right log4Upper.le (sq_nonneg (n : ℝ)),
    mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) n)]

/-- Primes near n are counted in two residue classes modulo six.
Use the least eligible base to avoid any rounding in the square-root cutoff. -/
lemma squareBases {n D : ℕ} (hn : 2048 ≤ n)
    (hd : (D : ℝ) * Real.log n ≤ 141/100 * (n : ℝ)^2)
    (B : Finset ℕ) (hb : ∀ p ∈ B, p.Prime ∧ p < n ∧ n^2 ≤ p^2 + D) :
    (∑ p ∈ B, Real.log p) ≤ 7/25 * (n : ℝ) := by
  obtain ⟨hl,hu⟩ := logBounds hn
  have hn' : (2048 : ℝ) ≤ n := by exact_mod_cast hn
  rcases B.eq_empty_or_nonempty with h|h
  · rw [h, sum_empty]
    positivity
  let w := B.min' h
  obtain ⟨hw,hwlt,hwD⟩ := hb w (B.min'_mem h)
  have he : (n : ℝ)^2 ≤ (w : ℝ)^2 + D := by exact_mod_cast hwD
  have hw' : (w : ℝ) < n := by exact_mod_cast hwlt
  have hD : 4 * (D : ℝ) ≤ (n : ℝ)^2 := by
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) D)]
  have hwbig : 4 * (n : ℝ) ≤ 5 * w := by
    by_contra! hsmall
    nlinarith [mul_self_lt_mul_self (show (0 : ℝ) ≤ 5*w by positivity) hsmall]
  have hw₀ : 7 ≤ w := by
    exact_mod_cast (show (7 : ℝ) ≤ w by linarith)
  have hw₁ : ((n : ℝ) - w) * (9/5 * (n : ℝ)) ≤ D := by
    nlinarith [mul_le_mul_of_nonneg_left hwbig (sub_nonneg.mpr hw'.le)]
  have hgap : ((n : ℝ) - w) * Real.log n ≤ 79/100 * n := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < 9/5 * n by linarith)
    nlinarith [mul_le_mul_of_nonneg_right hw₁ (show 0 ≤ Real.log n by linarith)]
  have hsub : B ⊆ n.primesLE \ (w-1).primesLE := by
    intro p hp
    have hlw : w ≤ p := B.min'_le _ hp
    have hp' := hb p hp
    exact mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hp'.2.1.le, hp'.1⟩,
      fun hh => (by have := (Nat.mem_primesLE.mp hh).1; omega)⟩
  have hc := card_le_card hsub
  rw [card_sdiff_of_subset (Nat.primesLE_mono (show w-1 ≤ n by omega)),
    Nat.primesLE_card_eq_primeCounting, Nat.primesLE_card_eq_primeCounting] at hc
  have hπ := Nat.primeCounting_add_le (a := 6) (k := w-1) (by decide)
    (by omega) (n-(w-1))
  rw [show w-1+(n-(w-1)) = n by omega, show Nat.totient 6 = 2 by decide] at hπ
  have hsize : 3 * (B.card : ℝ) + w ≤ (n : ℝ) + 7 := by
    exact_mod_cast (show 3 * B.card + w ≤ n+7 by omega)
  calc
    _ ≤ ∑ _p ∈ B, Real.log n := by
      exact sum_le_sum fun p hp => Real.log_le_log
        (by exact_mod_cast (hb p hp).1.pos) (by exact_mod_cast (hb p hp).2.1.le)
    _ ≤ _ := by
      rw [sum_const, nsmul_eq_mul]
      nlinarith [mul_le_mul_of_nonneg_right hsize (show 0 ≤ Real.log n by linarith)]

lemma smallBases {n : ℕ} (hn : 2048 ≤ n) (B : Finset ℕ)
    (hb : ∀ p ∈ B, p.Prime ∧ p^3 ≤ n^2) :
    (∑ p ∈ B, Real.log p) ≤ 7/60 * (n : ℝ) := by
  have hs : B ⊆ (n/12).primesLE := by
    intro p hp
    obtain ⟨hpri, hpow⟩ := hb p hp
    refine Nat.mem_primesLE.mpr ⟨(Nat.le_div_iff_mul_le (by decide : 0 < 12)).mpr ?_, hpri⟩
    by_contra! h
    have ha := Nat.pow_le_pow_left h.le 3
    have hb' : 1728 * n^2 < n^3 := by
      rw [pow_succ n 2, mul_comm (n^2)]
      exact Nat.mul_lt_mul_of_pos_right (by omega) (pow_pos (show 0 < n by omega) _)
    rw [mul_pow] at ha
    nlinarith
  have hdiv : 12 * ((n/12 : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n 12
  calc
    _ ≤ ∑ p ∈ (n/12).primesLE, Real.log p :=
      sum_le_sum_of_subset_of_nonneg hs fun p hp _ =>
        Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ ≤ _ := by
      rw [← Chebyshev.theta_eq_sum_primesLE_log]
      have h := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg (α := ℝ) (n/12))
      nlinarith [mul_le_mul_of_nonneg_right log4Upper.le (Nat.cast_nonneg (α := ℝ) (n/12))]

lemma upperLarge {n : ℕ} (hn : 2048 ≤ n) :
    let D := ((n-1)*n).primeCounting
    12 * (Real.log ((n^2 : ℕ) : ℝ) +
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D)),
        Real.log (p : ℝ)) < 5 * (n : ℝ) := by
  intro D
  let B := (range n).filter (fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D))
  have hs := smallBases hn (B.filter fun p => p^3 ≤ n^2) (by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    exact ⟨(mem_filter.mp h).2.1, hh⟩)
  have hl := squareBases hn (countBound hn) (B.filter fun p => ¬ p^3 ≤ n^2) (by
    intro p hp
    obtain ⟨h,hh⟩ := mem_filter.mp hp
    obtain ⟨hr, hpr, hor⟩ := mem_filter.mp h
    exact ⟨hpr, mem_range.mp hr, hor.resolve_left hh⟩)
  have he := sum_filter_add_sum_filter_not B (fun p => p^3 ≤ n^2) (fun p => Real.log (p : ℝ))
  rw [Nat.cast_pow, Real.log_pow]
  have hpos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  norm_num only [Nat.cast_ofNat]
  unfold B at hs hl he
  linarith [(logBounds hn).2]

lemma upperFinite (high : H2) {n : ℕ} (hn : 72 < n) (hlt : n < 2048) :
    let D := ((n-1)*n).primeCounting
    12 * (Real.log ((n^2 : ℕ) : ℝ) +
      ∑ p ∈ (range n).filter (fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D)),
        Real.log (p : ℝ)) < 5 * (n : ℝ) := by
  intro D
  let B := (range n).filter (fun p => p.Prime ∧ (p^3 ≤ n^2 ∨ n^2 ≤ p^2 + D))
  have hp : ∀ p ∈ B, (p : ℝ) ≠ 0 := fun p h =>
    Nat.cast_ne_zero.mpr (mem_filter.mp h).2.1.ne_zero
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have he : (((n : ℝ)^2) * ∏ p ∈ B, (p : ℝ))^12 < (144 : ℝ)^n := by
    have hcast : ((↑((n^2 * ∏ p ∈ B, p)^12 : ℕ)) : ℝ) < ↑(144^n : ℕ) :=
      Nat.cast_lt.mpr (high n hn hlt)
    push_cast at hcast
    exact hcast
  have hb : 0 < ∏ p ∈ B, (p : ℝ) :=
    prod_pos fun p h => by exact_mod_cast (mem_filter.mp h).2.1.pos
  have hc := Real.log_lt_log (by positivity) he
  rw [Real.log_pow, Real.log_pow 144, Real.log_mul (by positivity) hb.ne',
    Real.log_prod hp] at hc
  have h144 : Real.log 144 < 5 := by
    rw [show (144 : ℝ) = 2^4 * 3^2 by norm_num,
      Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9, Real.log_three_lt_d9]
  rw [Nat.cast_pow]
  norm_num only [Nat.cast_ofNat] at hc
  exact hc.trans (by simpa only [mul_comm] using mul_lt_mul_of_pos_left h144 hn')

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_2_R1.H2 := by
  intro low high n ha
  by_cases hn : n ≤ 72
  · exact smallCases n hn ha
  have hn' := lt_of_not_ge hn
  let S := (Ico 1 n).image (fun k => n^2 - (k*n).primeCounting)
  let D := ((n-1)*n).primeCounting
  have hs : ∀ m ∈ S, m < n^2 ∧ n^2 < 2*m ∧ n^2 ≤ m+D := by
    intro m hm
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hm
    exact sampleWindow hn' hk
  have h := (singleWeight hn' ha).trans (add_le_add le_rfl (properWeight S hs))
  have hu := if ht : n < 2048 then upperFinite high hn' ht else upperLarge (le_of_not_gt ht)
  exact False.elim ((not_lt_of_ge ((low n hn').trans
    (mul_le_mul_of_nonneg_left h (by norm_num)))) hu)

end OMA.R_OeisA238568_conjecture_2_R1_H2_R2
