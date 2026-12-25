import OMAReductions.R_oeis_a396527_R1_H2_R1
import Mathlib

/-!
# A396527 for 101 ≤ n ≤ 400

A bit at position p represents the smaller member of a pair. Intersect
the mask of upper twin primes with its reflection about m/2, then discard
positions at or above m/2. Count the remaining bits by splitting them
into 20 residue classes and reducing each class modulo 2^20 - 1.

The trial division, binary interval check and forward sieve are adapted
from the proof for n ≤ 100, with larger bounds and a new divisor table.
-/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc70a562b9e609cfe39e4d1504392875d5b8fd9b/proofs/oeis-a396527.R1.H1.lean (via LTS Wiki)
-- Witnesses from Robert Israel's table https://oeis.org/A396527/b396527.txt

namespace OMA.Proof_oeis_a396527_R1_H2_R1_H1

open OMA.S_oeis_a396527
open Finset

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

/-- Bits `2, …, N`. -/
def amask (N : ℕ) : ℕ := (2 ^ (N - 1) - 1) <<< 2

/-- The numbers in `[2, N]` outside `C`. -/
def qQ (N C : ℕ) : ℕ := amask N ^^^ (C &&& amask N)

/-- The numbers `x` with `x` and `x - 2` in `qQ N C`. -/
def qm (N C : ℕ) : ℕ := qQ N C &&& (qQ N C <<< 2)

theorem testBit_qQ (N C x : ℕ) : (qQ N C).testBit x =
    (decide (x ≥ 2) && decide (x - 2 < N - 1) && !C.testBit x) := by
  simp only [qQ, amask, Nat.testBit_xor, Nat.testBit_and, Nat.testBit_shiftLeft,
    Nat.testBit_two_pow_sub_one]
  cases decide (x ≥ 2) <;> cases decide (x - 2 < N - 1) <;> cases C.testBit x <;> rfl

theorem testBit_qm (N C x : ℕ) : (qm N C).testBit x =
    ((qQ N C).testBit x && (decide (x ≥ 2) && (qQ N C).testBit (x - 2))) := by
  simp only [qm, Nat.testBit_and, Nat.testBit_shiftLeft]

def Dlist : List (ℕ × ℕ) :=
  [(2, 19), (3, 18), (5, 18), (7, 17), (11, 16), (13, 16), (17, 16), (19, 16),
   (23, 15), (29, 15), (31, 15), (37, 15), (41, 15), (43, 15), (47, 14), (53, 14),
   (59, 14), (61, 14), (67, 14), (71, 14), (73, 14), (79, 14), (83, 14), (89, 13),
   (97, 13), (101, 13), (103, 13), (107, 13), (109, 13), (113, 13), (127, 13), (131, 13),
   (137, 13), (139, 13), (149, 13), (151, 13), (157, 13), (163, 13), (167, 13), (173, 13),
   (179, 12), (181, 12), (191, 12), (193, 12), (197, 12), (199, 12), (211, 12), (223, 12),
   (227, 12), (229, 12), (233, 12), (239, 12), (241, 12), (251, 12), (257, 12), (263, 12),
   (269, 12), (271, 12), (277, 12), (281, 12), (283, 12), (293, 12), (307, 12), (311, 12),
   (313, 12), (317, 12), (331, 12), (337, 12), (347, 11), (349, 11), (353, 11), (359, 11),
   (367, 11), (373, 11), (379, 11), (383, 11), (389, 11), (397, 11), (401, 11), (409, 11),
   (419, 11), (421, 11), (431, 11), (433, 11), (439, 11), (443, 11), (449, 11), (457, 11),
   (461, 11), (463, 11), (467, 11), (479, 11), (487, 11), (491, 11), (499, 11), (503, 11),
   (509, 11), (521, 11), (523, 11), (541, 11), (547, 11), (557, 11), (563, 11), (569, 11),
   (571, 11), (577, 11), (587, 11), (593, 11), (599, 11), (601, 11), (607, 11), (613, 11),
   (617, 11), (619, 11), (631, 11), (641, 11), (643, 11), (647, 11), (653, 11), (659, 11),
   (661, 11), (673, 11), (677, 11), (683, 11), (691, 11), (701, 10), (709, 10), (719, 10),
   (727, 10), (733, 10), (739, 10), (743, 10), (751, 10), (757, 10), (761, 10), (769, 10),
   (773, 10), (787, 10), (797, 10), (809, 10), (811, 10), (821, 10), (823, 10), (827, 10),
   (829, 10), (839, 10)]

set_option maxRecDepth 100000 in
theorem dlist_ok : Dlist.all (fun pk => decide (2 ≤ pk.1) && decide (710642 / pk.1 < 2 ^ pk.2 + 2))
    = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dlist_primes : (List.range 844).all (fun p => !prB p || (Dlist.map Prod.fst).contains p)
    = true := by
  decide +kernel

theorem prime_iff (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 710642) :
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
    have hlt : x.minFac < 844 := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : 844 * 844 ≤ x.minFac ^ 2 := by nlinarith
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
    have hqN : x / p ≤ 710642 / p := Nat.div_le_div_right hx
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

theorem ut_iff (x : ℕ) (hx : x ≤ 710642) :
    IsUpperTwinPrime x ↔ (qm 710642 (cmask Dlist)).testBit x = true := by
  rw [testBit_qm, testBit_qQ, testBit_qQ]
  unfold IsUpperTwinPrime
  by_cases h4 : 4 ≤ x
  · rw [prime_iff x (by omega) hx, prime_iff (x - 2) (by omega) (by omega),
      decide_eq_true (show x ≥ 2 by omega), decide_eq_true (show x - 2 < 710642 - 1 by omega),
      decide_eq_true (show x - 2 ≥ 2 by omega), decide_eq_true (show x - 2 - 2 < 710642 - 1 by omega)]
    simp only [Bool.true_and, Bool.and_eq_true, Bool.not_eq_true']
  · have hn : ¬ (x - 2).Prime := by
      have : x - 2 ≤ 1 := by omega
      interval_cases h : x - 2 <;> norm_num
    rw [decide_eq_false (show ¬ x - 2 ≥ 2 by omega)]
    simp [hn]

def reverseC : List (ℕ × ℕ) → ℕ
  | [] => 0
  | pk :: rest =>
    ((rep pk.1 (2 * pk.1) pk.2 <<< 710642) >>> ((2 ^ pk.2 + 3) * pk.1)) ||| reverseC rest

def reverseQ : ℕ := qQ 710642 (reverseC Dlist <<< 2) >>> 2

def reverseU : ℕ := reverseQ &&& (reverseQ >>> 2)

def pairs (m : ℕ) : ℕ :=
  (qm 710642 (cmask Dlist) &&& (reverseU >>> (710642 - m))) &&& (2 ^ ((m + 1) / 2) - 1)

def lane (x i : ℕ) : ℕ :=
  ((x &&& rep 20 i 15) % 2 ^ 400000 * 2 ^ (20 - i)) % 1048575

def pop (x : ℕ) : ℕ := ((List.range 20).map (lane x)).sum

/-- Each selected bit at i + 20j contributes one modulo 2^20 - 1
after multiplication by 2^(20-i). -/
theorem lane_aux (i : ℕ) (hi : i < 20) (y : ℕ)
    (hy : ∀ k, y.testBit k = true → ∃ j : ℕ, k = i + j * 20) (k : ℕ) :
    y % 2 ^ k * 2 ^ (20 - i) ≡ ((range k).filter (fun j => y.testBit j = true)).card
      [MOD 1048575] := by
  induction k with
  | zero => simp [Nat.mod_one, Nat.ModEq]
  | succ k ih =>
    rw [pow_succ, Nat.mod_mul, add_mul, range_add_one]
    have hmem : k ∉ (range k).filter (fun j => y.testBit j = true) := by simp
    by_cases h : y.testBit k = true
    · obtain ⟨j, hj⟩ := hy k h
      rw [filter_insert, if_pos h, card_insert_of_notMem hmem]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
      rw [h, mul_one]
      apply ih.add
      rw [← pow_add, show k + (20 - i) = 20 * (j + 1) by omega, pow_mul]
      simpa only [one_pow] using (show 2 ^ 20 ≡ 1 [MOD 1048575] by decide).pow (j + 1)
    · rw [filter_insert, if_neg h]
      rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq] at h
      rw [show y / 2 ^ k % 2 = 0 by omega, mul_zero, zero_mul, add_zero]
      exact ih

theorem lane_card (x i : ℕ) (hi : i < 20) :
    lane x i = (((range 400000).filter (fun j => x.testBit j = true)).filter
      (fun j => j % 20 = i)).card := by
  let y := x &&& rep 20 i 15
  have hb (k : ℕ) : y.testBit k = true ↔
      x.testBit k = true ∧ ∃ j, j < 2 ^ 15 ∧ k = i + j * 20 := by
    simp only [y, Nat.testBit_and, Bool.and_eq_true, testBit_rep]
  have aux := lane_aux i hi y (fun k hk =>
    let ⟨j, _, h⟩ := ((hb k).mp hk).2
    ⟨j, h⟩) 400000
  have hcard := card_filter_le (range 400000) (fun j => y.testBit j = true)
  rw [card_range] at hcard
  unfold Nat.ModEq at aux
  rw [Nat.mod_eq_of_lt (by omega : ((range 400000).filter
    (fun j => y.testBit j = true)).card < 1048575)] at aux
  refine aux.trans (congrArg Finset.card ?_)
  ext j
  simp only [mem_filter, mem_range, hb]
  constructor
  · rintro ⟨hj, h, a, _, he⟩
    exact ⟨⟨hj, h⟩, by omega⟩
  · rintro ⟨⟨hj, h⟩, he⟩
    exact ⟨hj, h, j / 20, by norm_num; omega, by omega⟩

theorem pop_card (x : ℕ) :
    pop x = ((range 400000).filter (fun j => x.testBit j = true)).card := by
  unfold pop
  rw [← List.sum_toFinset _ List.nodup_range, List.toFinset_range]
  refine (sum_congr rfl (fun i hi => lane_card x i (mem_range.mp hi))).trans ?_
  rw [sum_card_fiberwise_eq_card_filter _ _ (fun j => j % 20)]
  apply congrArg Finset.card
  apply filter_true_of_mem
  intro j _
  exact mem_range.mpr (by omega)

/-- A progression is unchanged on reversing the order of its terms. -/
theorem reverseC_bit (x : ℕ) (hx : x ≤ 710642) (D : List (ℕ × ℕ)) :
    (reverseC D).testBit (710642 - x) = true ↔ (cmask D).testBit x = true := by
  induction D with
  | nil => simp [reverseC, cmask]
  | cons pk rest ih =>
    simp only [reverseC, cmask, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq, testBit_rep]
    apply or_congr_left
    have rev (j : ℕ) (hj : j < 2 ^ pk.2) :
        (2 ^ pk.2 + 3) * pk.1 =
          2 * pk.1 + j * pk.1 + (2 * pk.1 + (2 ^ pk.2 - 1 - j) * pk.1) := by
      simp only [← Nat.add_mul]
      congr 1
      omega
    constructor
    · rintro ⟨hl, j, hj, he⟩
      have := rev j hj
      exact ⟨2 ^ pk.2 - 1 - j, by omega, by omega⟩
    · rintro ⟨j, hj, he⟩
      have := rev j hj
      exact ⟨by omega, 2 ^ pk.2 - 1 - j, by omega, by omega⟩

theorem reverseQ_bit (x : ℕ) (hx : x ≤ 710642) :
    reverseQ.testBit (710642 - x) = true ↔ x.Prime := by
  simp only [reverseQ, Nat.testBit_shiftRight, testBit_qQ, Nat.testBit_shiftLeft,
    Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', Nat.add_sub_cancel_left]
  rw [decide_eq_true (show 2 + (710642 - x) ≥ 2 by omega), Bool.true_and,
    ← Bool.not_eq_true, reverseC_bit x hx, Bool.not_eq_true]
  by_cases h : 2 ≤ x
  · rw [prime_iff _ h hx]
    simp [show 710642 - x < 710642 - 1 by omega]
  · have hn : ¬ x.Prime := fun hp => h hp.two_le
    simp [hn, show ¬ 710642 - x < 710642 - 1 by omega]

theorem reverseU_bit (x : ℕ) (hx : x ≤ 710642) :
    reverseU.testBit (710642 - x) = true ↔ IsUpperTwinPrime x := by
  rw [reverseU, Nat.testBit_and, Bool.and_eq_true, reverseQ_bit x hx, Nat.testBit_shiftRight]
  unfold IsUpperTwinPrime
  by_cases h : 2 ≤ x
  · rw [show 2 + (710642 - x) = 710642 - (x - 2) by omega, reverseQ_bit _ (by omega)]
  · simp [show ¬ x.Prime from fun hp => h hp.two_le]

theorem pairs_bit (m : ℕ) (hm : m ≤ 710642) (p : ℕ) :
    (pairs m).testBit p = true ↔
      p < m - p ∧ IsUpperTwinPrime p ∧ IsUpperTwinPrime (m - p) := by
  simp only [pairs, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq]
  by_cases hp : p < m - p
  · rw [show 710642 - m + p = 710642 - (m - p) by omega, reverseU_bit _ (by omega),
      ← ut_iff p (by omega)]
    exact ⟨fun h => ⟨hp, h.1⟩, fun h => ⟨h.2, by omega⟩⟩
  · simp [hp, show ¬ p < (m + 1) / 2 by omega]

theorem ways_eq (m : ℕ) (hm : m ≤ 710642) : ways m = pop (pairs m) := by
  have hset : {pq : ℕ × ℕ | pq.1 < pq.2 ∧ IsUpperTwinPrime pq.1 ∧ IsUpperTwinPrime pq.2 ∧
      pq.1 + pq.2 = m} = (((range 400000).filter (fun u => (pairs m).testBit u = true)).image
        (fun u => (u, m - u)) : Set (ℕ × ℕ)) := by
    ext ⟨p, q⟩
    simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_image, Finset.mem_filter,
      Finset.mem_range, pairs_bit m hm, Prod.mk.injEq]
    constructor
    · rintro ⟨hpq, hp, hq, hs⟩
      have hq' : m - p = q := by omega
      exact ⟨p, ⟨by omega, by omega, hp, hq'.symm ▸ hq⟩, rfl, hq'⟩
    · rintro ⟨u, ⟨_, hlt, hp, hq⟩, rfl, rfl⟩
      exact ⟨hlt, hp, hq, by omega⟩
  unfold ways
  rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _
    (fun a b h => (Prod.mk.inj h).1), pop_card]

def witnesses : List ℕ :=
  [73922, 81902, 88202, 79172, 97442, 81512, 83162, 60062, 78542, 90482,
   91772, 98912, 100982, 110042, 106082, 76232, 108812, 95132, 93062, 87782,
   106682, 87362, 107732, 122222, 85472, 90092, 98672, 99332, 101222, 97682,
   108572, 103952, 129782, 128522, 126212, 122432, 111932, 138182, 115502, 139022,
   103532, 136952, 122852, 125402, 106262, 125972, 144482, 124742, 127052, 133982,
   147422, 181262, 155432, 140492, 131672, 180602, 136292, 133772, 117392, 143222,
   161702, 154772, 139232, 166322, 155612, 117812, 171602, 170522, 175562, 184802,
   157742, 193622, 177242, 199922, 181832, 193832, 191312, 171362, 204932, 217562,
   199502, 227012, 199292, 203492, 227852, 191522, 159392, 166532, 120122, 177452,
   239192, 164012, 226802, 198662, 202022, 224912, 185642, 169052, 235832, 203282,
   234782, 182912, 231422, 215462, 231002, 230582, 219452, 263342, 205592, 201632,
   210212, 275522, 194042, 260612, 207062, 196352, 258722, 281012, 251372, 237932,
   221342, 214832, 180182, 267752, 224072, 226382, 279932, 248642, 271322, 237512,
   335372, 242972, 319022, 267962, 275732, 265652, 256412, 325052, 283712, 233312,
   330542, 303242, 275312, 296102, 322772, 295682, 394802, 311612, 272582, 347552,
   240242, 328022, 281822, 351782, 297992, 259352, 286862, 297572, 349232, 307232,
   380732, 336842, 270272, 338522, 333272, 274892, 385562, 303032, 284132, 322142,
   327182, 358022, 367292, 335582, 286442, 278462, 339152, 334952, 318782, 378422,
   348812, 346502, 379262, 300302, 423362, 339572, 344192, 459272, 351542, 398972,
   328442, 394592, 382202, 413492, 327602, 289172, 351122, 357632, 316472, 383462,
   487412, 434702, 434072, 454412, 371282, 406562, 443942, 519092, 378842, 376532,
   463892, 314162, 436802, 475232, 450872, 411842, 457382, 404252, 507992, 360362,
   371492, 485102, 501272, 401942, 503582, 423152, 390392, 483002, 458432, 475022,
   431972, 546002, 438902, 579812, 392702, 395012, 363092, 464312, 531962, 466622,
   493922, 529832, 498962, 585482, 502322, 417692, 477752, 605642, 488072, 644672,
   589472, 478172, 580892, 434282, 494762, 473552, 521642, 710642, 522062, 576242,
   540332, 543272, 468932, 447722, 565112, 602492, 644072, 531302, 542642, 471242,
   507782, 623282, 496652, 552092, 572462, 547472, 572882, 559022, 563642, 474812,
   529622, 591362, 576032, 494342, 527102, 642182, 556922, 574772, 565952, 635252,
   549782, 513242, 621392, 584222, 677252, 594092, 651002, 678302, 606062, 554192]

set_option maxRecDepth 100000 in
theorem counts_ok : chkB (fun n => decide (400 < n) ||
    (pop (pairs (witnesses.getD (n - 101) 0)) == n &&
     decide (witnesses.getD (n - 101) 0 ≤ 710642))) 101 9 = true := by
  decide +kernel

theorem main_proof : ∀ n : ℕ, 100 < n → n ≤ 400 → 1 ≤ n → ∃ m : ℕ, ways m = n := by
  intro n hlo hhi _
  have h := chkB_sound _ 9 101 counts_ok n (by omega) (by norm_num; omega)
  simp only [Bool.or_eq_true, decide_eq_true_eq, Bool.and_eq_true, beq_iff_eq] at h
  rcases h with h | ⟨hc, hle⟩
  · omega
  · exact ⟨_, (ways_eq _ hle).trans hc⟩

end OMA.Proof_oeis_a396527_R1_H2_R1_H1

theorem OMA.solution : OMA.R_oeis_a396527_R1_H2_R1.H1 :=
  OMA.Proof_oeis_a396527_R1_H2_R1_H1.main_proof
