import OMAReductions.R_Selfridge_selfridge_conjecture_R1_H2_R2_H2_R1
import Mathlib

-- Step Selfridge.selfridge_conjecture.R1.H2.R2.H2.R1.H1
-- Credit: @Falcury
-- The sieve and interval checker are adapted from my proof for A396527 in PR 366379,
-- itself based on the trial division and forward sieve for the first 100 terms.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc70a562b9e609cfe39e4d1504392875d5b8fd9b/proofs/oeis-a396527.R1.H1.lean (via LTS Wiki)

/-
For odd candidates congruent to ±2 modulo 5 up to 655360, there are exactly
45 composites passing the base-2 test. We verify the whole list and show that
the Fibonacci test rejects each entry. Reassembly from prime powers then
gives the local obstruction without either auxiliary exclusion in H1.
-/

namespace OMA.PSWRange

/-- Trial division of `n` by `d, d + 1, …`, with fuel. -/
def tdiv (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => false
  | fuel + 1, d => if n < d * d then true else if n % d = 0 then false else tdiv n fuel (d + 1)

/-- A primality test by trial division. -/
def prB (n : ℕ) : Bool := decide (2 ≤ n) && tdiv n n 2

theorem tdiv_iff (n : ℕ) (hn : 2 ≤ n) : ∀ fuel d, 2 ≤ d → n < fuel + d →
    (∀ e, 2 ≤ e → e < d → ¬ e ∣ n) → (tdiv n fuel d = true ↔ n.Prime) := by
  intro fuel
  induction fuel with
  | zero =>
    intro d _ hf hno
    exact absurd (dvd_refl n) (hno n hn (by omega))
  | succ f ih =>
    intro d hd hf hno
    simp only [tdiv]
    by_cases h1 : n < d * d
    · rw [if_pos h1]
      simp only [true_iff]
      by_contra hp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < n) hp
      have h2 : 2 ≤ n.minFac := (Nat.minFac_prime (by omega)).two_le
      have hlt : n.minFac < d := by
        by_contra hc
        replace hc := not_lt.mp hc
        have : d * d ≤ n.minFac ^ 2 := by nlinarith
        omega
      exact hno _ h2 hlt (Nat.minFac_dvd n)
    · rw [if_neg h1]
      by_cases h2 : n % d = 0
      · rw [if_pos h2]
        simp only [Bool.false_eq_true, false_iff]
        intro hp
        rcases hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero h2) with h | h
        · omega
        · subst h
          have : d < d * d := by nlinarith
          omega
      · rw [if_neg h2]
        apply ih (d + 1) (by omega) (by omega)
        intro e he1 he2
        rcases Nat.lt_succ_iff_lt_or_eq.mp he2 with h | h
        · exact hno e he1 h
        · subst h
          exact fun hd' => h2 (Nat.mod_eq_zero_of_dvd hd')

theorem prB_iff (n : ℕ) : prB n = true ↔ n.Prime := by
  unfold prB
  by_cases hn : 2 ≤ n
  · simp only [hn, decide_true, Bool.true_and]
    exact tdiv_iff n hn n 2 le_rfl (by omega) (fun e h1 h2 => by omega)
  · simp only [hn, decide_false, Bool.false_and, Bool.false_eq_true, false_iff]
    exact fun hp => hn hp.two_le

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

/-- The multiples `m, m + p, …, m + (2^k - 1) p` as a bit mask, by doubling. -/
def rep (p m : ℕ) : ℕ → ℕ
  | 0 => 2 ^ m
  | k + 1 => let r := rep p m k; r ||| (r <<< (p * 2 ^ k))

theorem testBit_rep (p m : ℕ) : ∀ k x, (rep p m k).testBit x = true ↔
    ∃ j, j < 2 ^ k ∧ x = m + j * p := by
  intro k
  induction k with
  | zero =>
    intro x
    simp only [rep, Nat.testBit_two_pow, decide_eq_true_eq, pow_zero]
    constructor
    · rintro rfl
      exact ⟨0, by norm_num, by simp⟩
    · rintro ⟨j, hj, hx⟩
      have : j = 0 := by omega
      subst this
      simp at hx
      omega
  | succ k ih =>
    intro x
    simp only [rep, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq, ih]
    constructor
    · rintro (⟨j, hj, hx⟩ | ⟨hle, j, hj, hx⟩)
      · exact ⟨j, by rw [pow_succ]; omega, hx⟩
      · refine ⟨2 ^ k + j, by rw [pow_succ]; omega, ?_⟩
        have h2 : (2 ^ k + j) * p = p * 2 ^ k + j * p := by ring
        rw [h2]
        omega
    · rintro ⟨j, hj, hx⟩
      by_cases h : j < 2 ^ k
      · exact Or.inl ⟨j, h, hx⟩
      · obtain ⟨i, rfl⟩ : ∃ i, j = 2 ^ k + i := ⟨j - 2 ^ k, by omega⟩
        have h2 : (2 ^ k + i) * p = p * 2 ^ k + i * p := by ring
        rw [h2] at hx
        rw [pow_succ] at hj
        exact Or.inr ⟨by omega, i, by omega, by omega⟩

/-- The union of the multiple masks of a list of (prime, doublings) pairs. -/
def cmask : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pk :: rest => rep pk.1 (2 * pk.1) pk.2 ||| cmask rest

theorem testBit_cmask (x : ℕ) : ∀ D : List (ℕ × ℕ), (cmask D).testBit x = true ↔
    ∃ pk ∈ D, ∃ j, j < 2 ^ pk.2 ∧ x = 2 * pk.1 + j * pk.1 := by
  intro D
  induction D with
  | nil => simp [cmask]
  | cons pk rest ih =>
    simp only [cmask, Nat.testBit_or, Bool.or_eq_true, testBit_rep, ih, List.mem_cons]
    constructor
    · rintro (h | ⟨q, hq, h⟩)
      · exact ⟨pk, Or.inl rfl, h⟩
      · exact ⟨q, Or.inr hq, h⟩
    · rintro ⟨q, hq | hq, h⟩
      · subst hq
        exact Or.inl h
      · exact Or.inr ⟨q, hq, h⟩

def Dlist : List (ℕ × ℕ) :=
  [(2, 19), (3, 18), (5, 17), (7, 17), (11, 16), (13, 16), (17, 16), (19, 16),
   (23, 15), (29, 15), (31, 15), (37, 15), (41, 14), (43, 14), (47, 14), (53, 14),
   (59, 14), (61, 14), (67, 14), (71, 14), (73, 14), (79, 14), (83, 13), (89, 13),
   (97, 13), (101, 13), (103, 13), (107, 13), (109, 13), (113, 13), (127, 13), (131, 13),
   (137, 13), (139, 13), (149, 13), (151, 13), (157, 13), (163, 12), (167, 12), (173, 12),
   (179, 12), (181, 12), (191, 12), (193, 12), (197, 12), (199, 12), (211, 12), (223, 12),
   (227, 12), (229, 12), (233, 12), (239, 12), (241, 12), (251, 12), (257, 12), (263, 12),
   (269, 12), (271, 12), (277, 12), (281, 12), (283, 12), (293, 12), (307, 12), (311, 12),
   (313, 12), (317, 12), (331, 11), (337, 11), (347, 11), (349, 11), (353, 11), (359, 11),
   (367, 11), (373, 11), (379, 11), (383, 11), (389, 11), (397, 11), (401, 11), (409, 11),
   (419, 11), (421, 11), (431, 11), (433, 11), (439, 11), (443, 11), (449, 11), (457, 11),
   (461, 11), (463, 11), (467, 11), (479, 11), (487, 11), (491, 11), (499, 11), (503, 11),
   (509, 11), (521, 11), (523, 11), (541, 11), (547, 11), (557, 11), (563, 11), (569, 11),
   (571, 11), (577, 11), (587, 11), (593, 11), (599, 11), (601, 11), (607, 11), (613, 11),
   (617, 11), (619, 11), (631, 11), (641, 10), (643, 10), (647, 10), (653, 10), (659, 10),
   (661, 10), (673, 10), (677, 10), (683, 10), (691, 10), (701, 10), (709, 10), (719, 10),
   (727, 10), (733, 10), (739, 10), (743, 10), (751, 10), (757, 10), (761, 10), (769, 10),
   (773, 10), (787, 10), (797, 10), (809, 10)]

set_option maxRecDepth 100000 in
theorem dlist_ok : Dlist.all (fun pk => decide (2 ≤ pk.1) && decide (655360 / pk.1 < 2 ^ pk.2 + 2))
    = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dlist_primes : (List.range 810).all (fun p => !prB p || (Dlist.map Prod.fst).contains p)
    = true := by
  decide +kernel

theorem prime_iff (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 655360) :
    x.Prime ↔ (cmask Dlist).testBit x = false := by
  have hD := List.all_eq_true.mp dlist_ok
  constructor
  · intro hp
    by_contra hb
    rw [Bool.not_eq_false, testBit_cmask] at hb
    obtain ⟨pk, hmem, j, -, hxe⟩ := hb
    have h1 := hD pk hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    have e : x = (j + 2) * pk.1 := by rw [hxe]; ring
    rw [e] at hp
    exact Nat.not_prime_mul (by omega) (by omega) hp
  · intro hb
    by_contra hp
    have hpp : x.minFac.Prime := Nat.minFac_prime (by omega)
    have hsq := Nat.minFac_sq_le_self (by omega : 0 < x) hp
    have hlt : x.minFac < 810 := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : 810 * 810 ≤ x.minFac ^ 2 := by nlinarith
      omega
    have hin : x.minFac ∈ Dlist.map Prod.fst := by
      have := List.all_eq_true.mp dlist_primes x.minFac (List.mem_range.mpr hlt)
      simp only [Bool.or_eq_true, Bool.not_eq_true', List.contains_iff_mem] at this
      rcases this with h | h
      · exact absurd ((prB_iff _).mpr hpp) (by rw [h]; decide)
      · exact h
    obtain ⟨pk, hmem, hpk⟩ := List.mem_map.mp hin
    have h1 := hD pk hmem
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
    set p := x.minFac with hp_def
    have hdvd : p ∣ x := Nat.minFac_dvd x
    have hq : x = p * (x / p) := (Nat.mul_div_cancel' hdvd).symm
    have hpq : p ≤ x / p := (Nat.le_div_iff_mul_le (by omega)).mpr (by nlinarith)
    have hqN : x / p ≤ 655360 / p := Nat.div_le_div_right hx
    rw [hpk] at h1
    have hbit : (cmask Dlist).testBit x = true := by
      rw [testBit_cmask]
      refine ⟨pk, hmem, x / p - 2, by omega, ?_⟩
      rw [hpk]
      have e : 2 * p + (x / p - 2) * p = (x / p) * p := by
        have : 2 ≤ x / p := by omega
        rw [Nat.sub_mul]
        have : 2 * p ≤ x / p * p := Nat.mul_le_mul_right p this
        omega
      rw [e, mul_comm]
      exact hq
    rw [hb] at hbit
    exact absurd hbit (by decide)

/-- Use a shorter shift and one bounded power to keep intermediate integers small. -/
def residue (n e : ℕ) : ℕ :=
  (((1 <<< (e / 64)) % n) ^ 64 * (1 <<< (e % 64))) % n

lemma residue_eq (n e : ℕ) : residue n e = 2^e % n := by
  have hh : e / 64 * 64 + e % 64 = e := by omega
  have h := ((Nat.mod_modEq (2 ^ (e/64)) n).pow 64).mul_right (2^(e%64))
  rw [← pow_mul, ← pow_add, hh] at h
  simpa only [Nat.ModEq, residue, Nat.shiftLeft_eq, one_mul] using h

/-- Exactly the eligible composite exceptions to the first test. -/
def exceptions : List ℕ :=
  [1387, 2047, 3277, 4033, 7957, 13747, 23377, 31417,
   33153, 35333, 46657, 52633, 60787, 63973, 65077, 83333,
   88357, 104653, 126217, 162193, 164737, 188057, 196093, 233017,
   264773, 275887, 276013, 282133, 323713, 334153, 341497, 390937,
   423793, 427233, 481573, 486737, 489997, 493697, 514447, 526593,
   563473, 580337, 604117, 617093, 653333]

def checkOne (n : ℕ) : Bool :=
  (residue n (n-1) != 1) || !(cmask Dlist).testBit n ||
    exceptions.contains n

def testBoth (k : ℕ) : Bool := checkOne (10*k+3) && checkOne (10*k+7)

lemma combine {i k : ℕ} (a : chkB testBoth i k = true)
    (b : chkB testBoth (i + 2^k) k = true) :
    chkB testBoth i (k+1) = true := by
  rw [chkB, a, b]
  rfl

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block0 : chkB testBoth 0 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block1 : chkB testBoth 8192 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block2 : chkB testBoth 16384 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block3 : chkB testBoth 24576 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block4 : chkB testBoth 32768 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block5 : chkB testBoth 40960 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block6 : chkB testBoth 49152 13 = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem block7 : chkB testBoth 57344 13 = true := by decide +kernel

theorem testAll : chkB testBoth 0 16 = true :=
  combine (combine (combine block0 block1) (combine block2 block3))
    (combine (combine block4 block5) (combine block6 block7))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8192 in
theorem table : exceptions.all (fun n =>
    (cmask Dlist).testBit n && ((1 <<< (n-1)) % n == 1) &&
    Nat.fastFib (n+1) % n != 0) = true := by decide +kernel

theorem row {n : ℕ} (hm : n ∈ exceptions) :
    (cmask Dlist).testBit n = true ∧ 2 ^ (n-1) % n = 1 ∧ (n+1).fib % n ≠ 0 := by
  have H := List.all_eq_true.mp table n hm
  simpa only [Bool.and_eq_true, Nat.shiftLeft_eq, one_mul, beq_iff_eq,
    bne_iff_ne, Nat.fastFib_eq, and_assoc] using H

theorem classify {n : ℕ} (bound : n ≤ 655360) (odd : Odd n)
    (res : n ≡ 2 [MOD 5] ∨ n ≡ 3 [MOD 5]) :
    (¬ n.Prime ∧ 2^(n-1) ≡ 1 [MOD n]) ↔ n ∈ exceptions := by
  have ho := Nat.odd_iff.mp odd
  unfold Nat.ModEq at res ⊢
  have h2 : 2 ≤ n := by omega
  rw [Nat.mod_eq_of_lt (by omega : 1 < n), prime_iff n h2 bound]
  constructor
  · rintro ⟨hc, hp⟩
    have H := chkB_sound _ _ _ testAll (n/10) (Nat.zero_le _) (by norm_num; omega)
    rw [testBoth, Bool.and_eq_true] at H
    have ht : checkOne n = true := by
      rcases (show n = 10*(n/10)+3 ∨ n = 10*(n/10)+7 by omega) with e|e
      · exact e.symm ▸ H.1
      · exact e.symm ▸ H.2
    simpa [checkOne, residue_eq, hp, hc] using ht
  · intro hm
    exact ⟨by rw [(row hm).1]; decide, (row hm).2.1⟩

/-- A direct verification of Selfridge's conjecture up to the sieve bound. -/
theorem finitePSW {n : ℕ} (bound : n ≤ 655360) (test : Selfridge.IsSelfridge n) :
    n.Prime := by
  by_contra hn
  have hm := (classify bound test.is_odd test.mod_5).mp ⟨hn, test.pow_2⟩
  exact (row hm).2.2 (Nat.mod_eq_zero_of_dvd (Nat.modEq_zero_iff_dvd.mp test.fib))

/-- The two local tests on every prime power recover the global conditions. -/
theorem fromLocal {n : ℕ} (odd : Odd n) (res : n ≡ 2 [MOD 5] ∨ n ≡ 3 [MOD 5])
    (good : ∀ p e : ℕ, p.Prime → p^(e+1) ∣ n →
      2 ^ (Nat.gcd (p-1) (n-1)) ≡ 1 [MOD p^(e+1)] ∧
        p^(e+1) ∣ (Nat.gcd (p^2-1) (n+1)).fib) :
    Selfridge.IsSelfridge n := by
  have pass (p k : ℕ) (hp : p.Prime) (hd : p^k ∣ n) :
      p^k ∣ 2^(n-1)-1 ∧ p^k ∣ (n+1).fib := by
    cases k with
    | zero => simp
    | succ e =>
      have hpn := (dvd_pow_self p (Nat.succ_ne_zero e)).trans hd
      have h2 : p ≠ 2 := by
        rintro rfl
        have := Nat.odd_iff.mp odd
        omega
      have h5 : p ≠ 5 := by
        rintro rfl
        unfold Nat.ModEq at res
        omega
      obtain ⟨hpow, hfib⟩ :=
        (OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2.localEquivalence
          odd hp h2 h5 e hd).mpr (good p e hp hd)
      exact ⟨hpow.symm.dvd', hfib⟩
  refine ⟨odd, res, ?_, ?_⟩
  · apply Nat.ModEq.symm
    apply Nat.modEq_of_dvd' (Nat.one_le_pow _ _ (by decide))
    exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hd => (pass p k hp hd).1
  · apply Nat.modEq_zero_iff_dvd.mpr
    exact (Nat.dvd_iff_prime_pow_dvd_dvd _ _).mpr fun p k hp hd => (pass p k hp hd).2

/-- All composite candidates are covered, including prime powers. -/
theorem obstruction {n : ℕ} (bound : n ≤ 655360) (hc : ¬ n.Prime)
    (odd : Odd n) (res : n ≡ 2 [MOD 5] ∨ n ≡ 3 [MOD 5]) :
    ∃ p e : ℕ, p.Prime ∧ p^(e+1) ∣ n ∧
      (¬ 2 ^ (Nat.gcd (p-1) (n-1)) ≡ 1 [MOD p^(e+1)] ∨
       ¬ p^(e+1) ∣ (Nat.gcd (p^2-1) (n+1)).fib) := by
  by_contra! h
  exact hc (finitePSW bound (fromLocal odd res h))

end OMA.PSWRange

theorem OMA.solution : OMA.R_Selfridge_selfridge_conjecture_R1_H2_R2_H2_R1.H1 := by
  intro n _ hn hnpp odd res _
  exact OMA.PSWRange.obstruction (n := n) (by omega)
    (fun hp => hnpp hp.isPrimePow) odd res
