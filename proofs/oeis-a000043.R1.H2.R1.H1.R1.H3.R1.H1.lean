import OMAReductions.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1
import Mathlib

-- Step oeis-a000043.R1.H2.R1.H1.R1.H3.R1.H1
-- Credit: @Falcury

/-
Both equivalences of A000043 on 2 ≤ k ≤ 2049, with an exact list of hits.
Filter first by divisibility modulo k, then work only modulo the Mersenne
number. The exponent is never expanded in the modular power computation.
We certify the primes by Lucas-Lehmer, handling k = 2 and F₃ = 257 separately.
-/
namespace OMA.Range43

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b7f7bb6b3c25636d9698b709e1e137d984f198a7/proofs/oeis-a000043.R1.H1.lean (via LTS Wiki)
/-- Binomial expansion of `(k - 1) ^ (2 j)` modulo `k ^ 2`. -/
lemma sub_one_pow_two_mul (k : ℤ) (j : ℕ) :
    ∃ t : ℤ, (k - 1) ^ (2 * j) = 1 - 2 * k * j + t * k ^ 2 := by
  induction j with
  | zero => exact ⟨0, by simp⟩
  | succ j ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨1 + 4 * j - 2 * k * j + t * (k - 1) ^ 2, ?_⟩
    have h2 : 2 * (j + 1) = 2 * j + 2 := by ring
    rw [h2, pow_add, ht]
    push_cast
    ring

lemma sub_one_pow_modEq_one {k E : ℕ} (hk : 1 ≤ k) (hE : Even E) (hdvd : k ∣ E) :
    (k - 1) ^ E ≡ 1 [MOD k ^ 2] := by
  obtain ⟨j, hj⟩ := hE
  obtain ⟨e, he⟩ := hdvd
  obtain ⟨t, ht⟩ := sub_one_pow_two_mul (k : ℤ) j
  have hE2 : E = 2 * j := by omega
  apply (Int.natCast_modEq_iff).mp
  push_cast [Nat.cast_sub hk]
  rw [hE2, ht]
  have h2 : (2 : ℤ) * k * j = (k : ℤ) ^ 2 * e := by
    have h3 : ((2 * j : ℕ) : ℤ) = ((k * e : ℕ) : ℤ) := by rw [← hE2, he]
    push_cast at h3
    linear_combination (k : ℤ) * h3
  rw [h2]
  apply Int.modEq_iff_dvd.mpr
  exact ⟨e - t, by ring⟩

lemma key {k : ℕ} (hk : 1 < k) (hdvd : k ∣ 2 ^ k - 2)
    (hM : (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD 2 ^ k - 1]) :
    (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2] := by
  have h4 : 4 ≤ 2 ^ k := by
    calc 4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have hEven : Even (2 ^ k - 2) := by
    obtain ⟨c, hc⟩ : ∃ c, k = c + 1 := ⟨k - 1, by omega⟩
    refine ⟨2 ^ c - 1, ?_⟩
    rw [hc, pow_succ]
    have h1 : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  have hk2 := sub_one_pow_modEq_one (by omega : 1 ≤ k) hEven hdvd
  have hcop : Nat.Coprime (2 ^ k - 1) (k ^ 2) := by
    apply Nat.Coprime.pow_right
    have hg1 : Nat.gcd (2 ^ k - 1) k ∣ 2 ^ k - 1 := Nat.gcd_dvd_left _ _
    have hg2 : Nat.gcd (2 ^ k - 1) k ∣ 2 ^ k - 2 := (Nat.gcd_dvd_right _ _).trans hdvd
    have hsub : (2 ^ k - 1) - (2 ^ k - 2) = 1 := by omega
    have h := Nat.dvd_sub hg1 hg2
    rw [hsub] at h
    exact Nat.dvd_one.mp h
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hM, hk2⟩

lemma prime_dvd_two_pow_sub_two {k : ℕ} (hk : k.Prime) : k ∣ 2 ^ k - 2 := by
  have hfact : Fact k.Prime := ⟨hk⟩
  have h : ((2 ^ k : ℕ) : ZMod k) = ((2 : ℕ) : ZMod k) := by
    push_cast
    exact ZMod.pow_card 2
  have h' : 2 ≡ 2 ^ k [MOD k] := ((ZMod.natCast_eq_natCast_iff _ _ _).mp h).symm
  have hle : 2 ≤ 2 ^ k := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk.one_lt.le
  exact (Nat.modEq_iff_dvd' hle).mp h'

lemma mersenne_case {k : ℕ} (hk : 1 < k) (hP : (2 ^ k - 1).Prime) :
    (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2] := by
  have hkp : k.Prime := (Nat.prime_of_pow_sub_one_prime (by omega) hP).2
  apply key hk (prime_dvd_two_pow_sub_two hkp)
  have hlt : k < 2 ^ k := Nat.lt_two_pow_self
  have hcop : Nat.Coprime (k - 1) (2 ^ k - 1) := by
    apply Nat.Coprime.symm
    rw [Nat.Prime.coprime_iff_not_dvd hP]
    intro h
    have h1 := Nat.le_of_dvd (by omega) h
    omega
  simpa only [Nat.totient_prime hP, Nat.sub_sub] using Nat.ModEq.pow_totient hcop

/-- Fermat numbers are pseudoprimes to the base 2. -/
lemma fermat_pow_modEq (m : ℕ) : 2 ^ (2 ^ 2 ^ m) ≡ 1 [MOD 2 ^ 2 ^ m + 1] := by
  obtain ⟨a, ha⟩ : ∃ a, a = 2 ^ 2 ^ m := ⟨_, rfl⟩
  have ha1 : 1 ≤ a := by
    rw [ha]
    exact Nat.one_le_two_pow
  have hsq : a ^ 2 ≡ 1 [MOD a + 1] := by
    have h : a ^ 2 = (a + 1) * (a - 1) + 1 := by
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      ring
    rw [h]
    exact Nat.mul_add_mod _ _ _
  have hle : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have hexp : 2 ^ m = (m + 1) + (2 ^ m - (m + 1)) := by omega
  have h2a : 2 ^ a = (a ^ 2) ^ (2 ^ (2 ^ m - (m + 1))) := by
    have h3 : 2 ^ m * (2 * 2 ^ (2 ^ m - (m + 1))) = 2 ^ (m + 1 + (2 ^ m - (m + 1))) := by
      rw [pow_add, pow_succ]
      ring
    rw [ha, ← pow_mul, ← pow_mul, h3, ← hexp]
  rw [← ha, h2a]
  simpa only [one_pow] using hsq.pow (2 ^ (2 ^ m - (m + 1)))

lemma fermat_case (m : ℕ) :
    (2 ^ 2 ^ m + 1 - 1) ^ (2 ^ (2 ^ 2 ^ m + 1) - 2) ≡ 1
      [MOD (2 ^ (2 ^ 2 ^ m + 1) - 1) * (2 ^ 2 ^ m + 1) ^ 2] := by
  have hF := fermat_pow_modEq m
  have h1le : 1 ≤ 2 ^ (2 ^ 2 ^ m) := Nat.one_le_two_pow
  have hd1 : (2 ^ 2 ^ m + 1) ∣ 2 ^ (2 ^ 2 ^ m) - 1 := (Nat.modEq_iff_dvd' h1le).mp hF.symm
  have hdvd : (2 ^ 2 ^ m + 1) ∣ 2 ^ (2 ^ 2 ^ m + 1) - 2 := by
    have e : 2 ^ (2 ^ 2 ^ m + 1) - 2 = (2 ^ (2 ^ 2 ^ m) - 1) * 2 := by
      rw [pow_succ]
      omega
    rw [e]
    exact Dvd.dvd.mul_right hd1 2
  have hk : 1 < 2 ^ 2 ^ m + 1 := by
    have : 1 ≤ 2 ^ 2 ^ m := Nat.one_le_two_pow
    omega
  apply key hk hdvd
  obtain ⟨t, ht⟩ := hdvd
  rw [Nat.add_sub_cancel, ht, ← pow_mul]
  have e2 : 2 ^ m * ((2 ^ 2 ^ m + 1) * t) = (2 ^ 2 ^ m + 1) * (2 ^ m * t) := by ring
  rw [e2, pow_mul]
  have hone := Nat.modEq_sub (Nat.one_le_two_pow (n := 2 ^ 2 ^ m + 1))
  simpa only [one_pow] using hone.pow (2 ^ m * t)

theorem forward :
    (∀ k : ℕ, 1 < k → ((2 ^ k - 1).Prime ∨ ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1) →
      (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2]) ∧
    (∀ p : ℕ, p.Prime → ((2 ^ p - 1).Prime ∨ ∃ m : ℕ, p = 2 ^ (2 ^ m) + 1) →
      (p - 1) ^ (2 ^ p - 2) ≡ 1 [MOD 2 ^ p - 1]) := by
  have h1 : ∀ k : ℕ, 1 < k → ((2 ^ k - 1).Prime ∨ ∃ m : ℕ, k = 2 ^ (2 ^ m) + 1) →
      (k - 1) ^ (2 ^ k - 2) ≡ 1 [MOD (2 ^ k - 1) * k ^ 2] := by
    intro k hk h
    rcases h with hP | ⟨m, rfl⟩
    · exact mersenne_case hk hP
    · exact fermat_case m
  exact ⟨h1, fun p hp h => Nat.ModEq.of_mul_right _ (h1 p hp.one_lt h)⟩

/-- Conversely the congruence modulo k² forces the short divisibility test. -/
lemma need {k : ℕ} (hk : 1 < k)
    (h : (k-1)^(2^k-2) ≡ 1 [MOD k^2]) : k ∣ 2^k-2 := by
  obtain ⟨j,hj⟩ : ∃ j, 2^k-2 = 2*j := by
    refine ⟨2^(k-1)-1, ?_⟩
    have e : 2^k = 2^(k-1)*2 := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    omega
  have hh := Int.natCast_modEq_iff.mpr h
  rw [hj] at hh
  push_cast [Nat.cast_sub (by omega : 1 ≤ k)] at hh
  obtain ⟨t, ht⟩ := sub_one_pow_two_mul (k : ℤ) j
  rw [ht, Int.modEq_iff_dvd] at hh
  obtain ⟨z,hz⟩ := hh
  rw [hj]
  have hd : (k : ℤ) ∣ 2 * (j : ℤ) := by
    apply Int.dvd_of_mul_dvd_mul_right (show (k : ℤ) ≠ 0 by omega)
    refine ⟨z+t, ?_⟩
    linear_combination hz
  exact_mod_cast hd

-- Binary interval checker adapted from the A396527 proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc70a562b9e609cfe39e4d1504392875d5b8fd9b/proofs/oeis-a396527.R1.H1.lean (via LTS Wiki)

/-- Check `f` on `[lo, lo + 2 ^ k)` by binary splitting. -/
def chkB (f : ℕ → Bool) (lo : ℕ) : ℕ → Bool
  | 0 => f lo
  | k + 1 => chkB f lo k && chkB f (lo + 2 ^ k) k

theorem chkB_sound (f : ℕ → Bool) : ∀ k lo, chkB f lo k = true →
    ∀ x, lo ≤ x → x < lo + 2 ^ k → f x = true := by
  intro k
  induction k with
  | zero =>
    intro lo h x h1 h2
    simp only [chkB] at h
    have : x = lo := by simp at h2; omega
    subst this
    exact h
  | succ k ih =>
    intro lo h x h1 h2
    simp only [chkB, Bool.and_eq_true] at h
    by_cases hx : x < lo + 2 ^ k
    · exact ih lo h.1 x h1 hx
    · exact ih (lo + 2 ^ k) h.2 x (by omega) (by rw [pow_succ] at h2; omega)

/-- The state after i steps represents x^(2^(i+1)-2). -/
def chain (m x : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => (chain m x i * x)^2 % m

lemma chain_spec (m x i : ℕ) :
    chain m x i ≡ x ^ (2^(i+1)-2) [MOD m] := by
  induction i with
  | zero => simp [chain, Nat.ModEq]
  | succ i ih =>
    have h : 2 ≤ 2 ^ (i+1) := by
      exact Nat.pow_le_pow_right (n := 2) (by decide) (by omega : 1 ≤ i+1)
    have he : 2 ^ (i+1+1) - 2 = (2^(i+1)-2+1)*2 := by rw [pow_succ 2 (i+1)]; omega
    rw [chain, he, pow_mul, pow_succ]
    exact (Nat.mod_modEq _ m).trans ((ih.mul_right x).pow 2)

def hit (k : ℕ) : Bool :=
  ((2^k-2) % k == 0) && (chain (2^k-1) (k-1) (k-1) % (2^k-1) == 1)

def listed (k : ℕ) : Bool :=
  [2,3,5,7,13,17,19,31,61,89,107,127,257,521,607,1279].contains k

def certify (k : ℕ) : Bool :=
  (hit k == listed k) &&
    (!listed k || k == 2 || k == 257 || LucasLehmer.sMod k (k-2) == 0)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok0 : chkB certify 2 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok1 : chkB certify 258 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok2 : chkB certify 514 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok3 : chkB certify 770 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok4 : chkB certify 1026 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok5 : chkB certify 1282 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok6 : chkB certify 1538 8 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem ok7 : chkB certify 1794 8 = true := by decide +kernel

lemma combine {i k : ℕ} (a : chkB certify i k = true)
    (b : chkB certify (i + 2^k) k = true) :
    chkB certify i (k+1) = true := by
  rw [chkB, a, b]
  rfl

theorem ok : chkB certify 2 11 = true :=
  combine (combine (combine ok0 ok1) (combine ok2 ok3))
    (combine (combine ok4 ok5) (combine ok6 ok7))

theorem hit_iff {k : ℕ} (hk : 1 < k) :
    hit k = true ↔ k ∣ 2^k-2 ∧ (k-1)^(2^k-2) ≡ 1 [MOD 2^k-1] := by
  have he := chain_spec (2^k-1) (k-1) (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at he
  have hlt : 1 < 2^k-1 := by have := Nat.lt_two_pow_self (n := k); omega
  unfold Nat.ModEq at he ⊢
  simp only [hit, Bool.and_eq_true, beq_iff_eq, he, ← Nat.dvd_iff_mod_eq_zero,
    Nat.mod_eq_of_lt hlt]

lemma certified {k : ℕ} (hk : 1 < k) (hb : k ≤ 2049) :
    (hit k = listed k) ∧ (listed k = true →
      (2^k-1).Prime ∨ ∃ m : ℕ, k = 2^(2^m)+1) := by
  have h := chkB_sound _ _ _ ok k hk (by norm_num; omega)
  simp only [certify, Bool.and_eq_true, beq_iff_eq, Bool.or_eq_true, Bool.not_eq_true'] at h
  refine ⟨h.1, fun hl => ?_⟩
  rcases h.2 with ((hf | h2) | h257) | hll
  · simp [hl] at hf
  · left
    rw [h2]
    norm_num
  · exact Or.inr ⟨3, by rw [h257]; decide⟩
  · exact Or.inl (lucas_lehmer_sufficiency k hk
      ((LucasLehmer.residue_eq_zero_iff_sMod_eq_zero k hk).mpr hll))

theorem exact_list {k : ℕ} (hk : 1 < k) (hb : k ≤ 2049) :
    (k-1)^(2^k-2) ≡ 1 [MOD (2^k-1)*k^2] ↔ listed k = true := by
  obtain ⟨he, ht⟩ := certified hk hb
  constructor
  · intro h
    rw [← he, hit_iff hk]
    exact ⟨need hk (Nat.ModEq.of_mul_left _ h), Nat.ModEq.of_mul_right _ h⟩
  · exact fun h => forward.1 k hk (ht h)

theorem first_iff {k : ℕ} (hk : 1 < k) (hb : k ≤ 2049) :
    ((2^k-1).Prime ∨ ∃ m : ℕ, k = 2^(2^m)+1) ↔
      (k-1)^(2^k-2) ≡ 1 [MOD (2^k-1)*k^2] :=
  ⟨forward.1 k hk, fun h => (certified hk hb).2 ((exact_list hk hb).mp h)⟩

theorem second_iff {p : ℕ} (hp : p.Prime) (hb : p ≤ 2049) :
    ((2^p-1).Prime ∨ ∃ m : ℕ, p = 2^(2^m)+1) ↔
      (p-1)^(2^p-2) ≡ 1 [MOD 2^p-1] :=
  ⟨forward.2 p hp, fun h => (first_iff hp.one_lt hb).mpr
    (key hp.one_lt (prime_dvd_two_pow_sub_two hp) h)⟩

theorem no_composites {k : ℕ} (hk : 1 < k) (hb : k ≤ 2049) (hc : ¬ k.Prime) :
    ¬ (k-1)^(2^k-2) ≡ 1 [MOD (2^k-1)*k^2] := by
  intro h
  apply hc
  rcases (first_iff hk hb).mpr h with hM|⟨m, hm⟩
  · exact (Nat.prime_of_pow_sub_one_prime (by omega) hM).2
  · have hm4 : m < 4 := by
      by_contra! h4
      have h16 : 16 ≤ 2^m := Nat.pow_le_pow_right (by decide : 0 < 2) h4
      have h65 : 65536 ≤ 2^(2^m) := Nat.pow_le_pow_right (by decide : 0 < 2) h16
      omega
    rw [hm]
    interval_cases m <;> norm_num

end OMA.Range43

theorem OMA.solution : OMA.R_oeis_a000043_R1_H2_R1_H1_R1_H3_R1.H1 := by
  intro k hk hb _ hc _ _ _ _ _ _
  exact OMA.Range43.no_composites hk (by omega) hc
