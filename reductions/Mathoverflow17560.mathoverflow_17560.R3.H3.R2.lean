import OMAReductions.R_Mathoverflow17560_mathoverflow_17560_R3

-- Reduction Mathoverflow17560.mathoverflow_17560.R3.H3.R2 of step Mathoverflow17560.mathoverflow_17560.R3.H3
-- Credit: @Falcury

namespace OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R2

/-!
A finite test for a prime outside the two bases. Given a bad exponent x,
for every j between N and 2N shift j*x by N² - floor(j*x).
Both coordinates now lie in fixed geometric windows and have long strings
of trailing zeros in their respective bases. Their p-valuations advance
linearly with j. Each occupied layer survives every integer precision Q.
-/

open Filter

lemma log_power (b m Q : ℕ) :
    Nat.log b (m^Q) = ⌊(Q : ℝ) * Real.logb b m⌋₊ := by
  rw [← Real.natFloor_logb_natCast, Nat.cast_pow, Real.logb_pow]

lemma grow {b m p j L : ℕ} {x : ℝ} (hb : 1 < b) (hm : (b : ℝ)^x = m)
    (hp : ¬p ∣ b) :
    Real.logb b ((m^j * b^L : ℕ) : ℝ) = x*j + L ∧
    (m^j*b^L).factorization p = j*m.factorization p := by
  have b1 : (1:ℝ) < b := by exact_mod_cast hb
  have bp : (0:ℝ) < b := by linarith
  have mp : (0:ℝ) < m := hm ▸ Real.rpow_pos_of_pos bp x
  constructor
  · rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, ← hm,
      ← Real.rpow_mul_natCast bp.le, ← Real.rpow_natCast,
      ← Real.rpow_add bp, Real.logb_rpow bp b1.ne']
  · have nz : 0 < m := by exact_mod_cast mp
    rw [Nat.factorization_mul (pow_ne_zero _ nz.ne') (pow_ne_zero _ (by omega : b ≠ 0)),
      Finsupp.add_apply, Nat.factorization_pow, Nat.factorization_pow,
      Finsupp.smul_apply, Finsupp.smul_apply, Nat.factorization_eq_zero_of_not_dvd hp]
    simp

lemma box {b m H : ℕ} (hb : 1 < b) (hm : m ≠ 0)
    (h : ⌊Real.logb b m⌋₊ = H) :
    m ∈ Finset.Ico (b^H) (b^(H+1)) := by
  rw [Real.natFloor_logb_natCast] at h
  rw [← h]
  exact Finset.mem_Ico.mpr ⟨Nat.pow_log_le_self _ hm, Nat.lt_pow_succ_log_self hb m⟩

theorem amplify {x : ℝ} {a b p : ℕ}
    (ha : (2 : ℝ)^x = a) (hb : (3 : ℝ)^x = b) (hp : p.Prime) (big : 5 ≤ p) :
    ∃ K : ℕ, ∀ N ≥ K, ∀ j ∈ Finset.Icc N (2*N),
      ∃ m ∈ Finset.Ico (2^(N^2)) (2^(N^2+1)),
      ∃ n ∈ Finset.Ico (3^(N^2)) (3^(N^2+1)),
        2^(N^2/2) ∣ m ∧ 3^(N^2/2) ∣ n ∧
        (n : ℕ).factorization p = j*b.factorization p ∧
        (m : ℕ).factorization p = j*a.factorization p ∧
        ∀ Q : ℕ, Nat.log 2 (m^Q) = Nat.log 3 (n^Q) := by
  have pa : 0 < a := by
    exact_mod_cast (show (0:ℝ) < a by rw [← ha]; positivity)
  have pb : 0 < b := by
    exact_mod_cast (show (0:ℝ) < b by rw [← hb]; positivity)
  have hx : 0 ≤ x := by
    by_contra! h
    have := Real.rpow_lt_rpow_of_exponent_lt (by norm_num : (1:ℝ) < 2) h
    rw [Real.rpow_zero, ha] at this
    exact (not_lt.mpr (by exact_mod_cast pa : (1:ℝ) ≤ a)) this
  obtain ⟨K, hK⟩ := exists_nat_gt (4*x)
  refine ⟨K, ?_⟩
  intro N hN j hj
  have hN' : 4*x ≤ N := hK.le.trans (by exact_mod_cast hN)
  have j' : (j:ℝ) ≤ 2*N := by exact_mod_cast (Finset.mem_Icc.mp hj).2
  have xj : 0 ≤ x * j := by positivity
  have room : 2 * ⌊x * j⌋₊ ≤ N^2 := by
    have h : 2 * (⌊x * j⌋₊ : ℝ) ≤ (N:ℝ)^2 := by
      nlinarith [Nat.floor_le xj, mul_le_mul_of_nonneg_left j' hx,
        mul_le_mul_of_nonneg_right hN' (Nat.cast_nonneg N)]
    exact_mod_cast h
  let L := N^2 - ⌊x * j⌋₊
  have hl : N^2/2 ≤ L := by unfold L; omega
  have floor : ⌊x * j + (L:ℝ)⌋₊ = N^2 := by
    rw [Nat.floor_add_natCast xj]
    unfold L
    omega
  have hp2 : ¬p ∣ 2 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 2) d; omega
  have hp3 : ¬p ∣ 3 := fun d => by have := Nat.le_of_dvd (by decide : 0 < 3) d; omega
  obtain ⟨em, vm⟩ := grow (j := j) (L := L) (by decide : 1 < 2) (by simpa using ha) hp2 (m := a) (x := x)
  obtain ⟨en, vn⟩ := grow (j := j) (L := L) (by decide : 1 < 3) (by simpa using hb) hp3 (m := b) (x := x)
  refine ⟨a^j * 2^L, box (by decide) (by positivity) (by rw [em, floor]),
    b^j * 3^L, box (by decide) (by positivity) (by rw [en, floor]),
    dvd_mul_of_dvd_right (pow_dvd_pow _ hl) _, dvd_mul_of_dvd_right (pow_dvd_pow _ hl) _,
    vn, vm, ?_⟩
  intro Q
  rw [log_power, log_power, em, en]

/-- A missing layer for a first coordinate coprime to p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r : ℕ, 0 < r → ∀ K : ℕ,
    ∃ N ≥ K, ∃ j ∈ Finset.Icc N (2*N), ∃ Q : ℕ, 0 < Q ∧
      ∀ m ∈ Finset.Ico (2^(N^2)) (2^(N^2+1)),
      ∀ n ∈ Finset.Ico (3^(N^2)) (3^(N^2+1)),
        2^(N^2/2) ∣ m → 3^(N^2/2) ∣ n →
        (n : ℕ).factorization p = j*r → (m : ℕ).factorization p = 0 →
        Nat.log 2 (m^Q) ≠ Nat.log 3 (n^Q)

/-- A missing layer when both valuations grow together. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 5 ≤ p → ∀ r s : ℕ, 0 < r → 0 < s → ∀ K : ℕ,
    ∃ N ≥ K, ∃ j ∈ Finset.Icc N (2*N), ∃ Q : ℕ, 0 < Q ∧
      ∀ m ∈ Finset.Ico (2^(N^2)) (2^(N^2+1)),
      ∀ n ∈ Finset.Ico (3^(N^2)) (3^(N^2+1)),
        2^(N^2/2) ∣ m → 3^(N^2/2) ∣ n →
        (n : ℕ).factorization p = j*r → (m : ℕ).factorization p = j*s →
        Nat.log 2 (m^Q) ≠ Nat.log 3 (n^Q)

theorem main : H1 → H2 → OMA.R_Mathoverflow17560_mathoverflow_17560_R3.H3 := by
  intro unit shared x a b ha hb p mem
  by_contra outside
  obtain ⟨hp, db, nb⟩ := Nat.mem_primeFactors.mp mem
  have big : 5 ≤ p := by
    simp at outside
    have two := hp.two_le
    have four : p ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    omega
  have rb := hp.factorization_pos_of_dvd nb db
  obtain ⟨K, unif⟩ := amplify ha hb hp big
  by_cases zero : a.factorization p = 0
  · obtain ⟨N, hN, j, hj, Q, _, gap⟩ := unit p hp big _ rb K
    obtain ⟨m, hm, n, hn, dm, dn, vn, vm, hit⟩ := unif N hN j hj
    rw [zero, mul_zero] at vm
    exact gap m hm n hn dm dn vn vm (hit Q)
  · obtain ⟨N, hN, j, hj, Q, _, gap⟩ :=
      shared p hp big _ _ rb (Nat.pos_of_ne_zero zero) K
    obtain ⟨m, hm, n, hn, dm, dn, vn, vm, hit⟩ := unif N hN j hj
    exact gap m hm n hn dm dn vn vm (hit Q)

/-- Distinct nonnegative real numbers eventually occupy different cells. -/
lemma split_floor {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hne : u ≠ v) :
    ∀ᶠ Q : ℕ in atTop, ⌊(Q : ℝ) * u⌋₊ ≠ ⌊(Q : ℝ) * v⌋₊ := by
  have branch (a b : ℝ) (ha : 0 ≤ a) (lt : a < b) :
      ∀ᶠ Q : ℕ in atTop, ⌊(Q : ℝ) * a⌋₊ ≠ ⌊(Q : ℝ) * b⌋₊ := by
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / (b-a))
    filter_upwards [eventually_ge_atTop K] with Q hQ
    have sep := (div_lt_iff₀ (sub_pos.mpr lt)).mp
      (hK.trans_le (show (K:ℝ) ≤ Q by exact_mod_cast hQ))
    intro eq
    have lo := Nat.floor_le (mul_nonneg (Nat.cast_nonneg Q) ha)
    rw [eq] at lo
    linarith [Nat.lt_floor_add_one ((Q:ℝ)*b)]
  rcases hne.lt_or_gt with h | h
  · exact branch u v hu h
  · exact (branch v u hv h).mono (fun _ ne => Ne.symm ne)

/-- Conversely the prime-support assertion separates every finite window, at
one common precision, without imposing the trailing-zero conditions. -/
lemma uniform_precision (h : OMA.R_Mathoverflow17560_mathoverflow_17560_R3.H3)
    {p : ℕ} (big : 5 ≤ p) (N : ℕ) :
    ∃ Q : ℕ, 0 < Q ∧
      ∀ m ∈ Finset.Ico (2^(N^2)) (2^(N^2+1)),
      ∀ n ∈ Finset.Ico (3^(N^2)) (3^(N^2+1)),
        0 < (n : ℕ).factorization p → Nat.log 2 (m^Q) ≠ Nat.log 3 (n^Q) := by
  suffices ev : ∀ᶠ Q : ℕ in atTop,
      ∀ m ∈ Finset.Ico (2^(N^2)) (2^(N^2+1)),
      ∀ n ∈ Finset.Ico (3^(N^2)) (3^(N^2+1)),
        0 < (n : ℕ).factorization p → Nat.log 2 (m^Q) ≠ Nat.log 3 (n^Q) from
    ((eventually_gt_atTop 0).and ev).exists
  apply (eventually_all_finset _).mpr
  intro m hm
  apply (eventually_all_finset _).mpr
  intro n hn
  by_cases hn' : 0 < n.factorization p
  · have mp : 0 < m := lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hm).1
    have np : 0 < n := lt_of_lt_of_le (by positivity) (Finset.mem_Ico.mp hn).1
    have u := Real.logb_nonneg (by norm_num : (1:ℝ) < 2)
      (by exact_mod_cast mp : (1:ℝ) ≤ m)
    have v := Real.logb_nonneg (by norm_num : (1:ℝ) < 3)
      (by exact_mod_cast np : (1:ℝ) ≤ n)
    have ne : Real.logb 2 m ≠ Real.logb 3 n := by
      intro eq
      have powers := h (Real.logb 2 m) m n
        (Real.rpow_logb (by norm_num) (by norm_num) (by positivity))
        (by rw [eq]; exact Real.rpow_logb (by norm_num) (by norm_num) (by positivity))
      have member : p ∈ n.primeFactors := by
        rw [← Nat.support_factorization, Finsupp.mem_support_iff]
        exact hn'.ne'
      have only := powers member
      simp at only
      omega
    filter_upwards [split_floor u v ne] with Q sep
    intro _
    simpa only [log_power, Nat.cast_ofNat] using sep
  · exact Eventually.of_forall (fun _ hpos => (hn' hpos).elim)

theorem converse (h : OMA.R_Mathoverflow17560_mathoverflow_17560_R3.H3) : H1 ∧ H2 := by
  constructor
  · intro p _ big r hr K
    obtain ⟨Q, hQ, sep⟩ := uniform_precision h big (K+1)
    refine ⟨K+1, by omega, K+1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Q, hQ, ?_⟩
    intro m hm n hn _ _ val _
    exact sep m hm n hn (by rw [val]; positivity)
  · intro p _ big r s hr _ K
    obtain ⟨Q, hQ, sep⟩ := uniform_precision h big (K+1)
    refine ⟨K+1, by omega, K+1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩,
      Q, hQ, ?_⟩
    intro m hm n hn _ _ val _
    exact sep m hm n hn (by rw [val]; positivity)

end OMA.R_Mathoverflow17560_mathoverflow_17560_R3_H3_R2
