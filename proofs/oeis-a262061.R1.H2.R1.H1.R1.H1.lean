import OMAReductions.R_oeis_a262061_R1_H2_R1_H1_R1
import Mathlib

-- Step oeis-a262061.R1.H2.R1.H1.R1.H1
-- Credit: @Falcury

/-
A sharp multiplicative bound on the first 16384 successive prime pairs.
The largest value of q^n / p^(n+1) is 25/27, attained just at p=3 and q=5.
A bit sieve certifies primality. The scan proves exact ranks by counting
primes in each gap and carries the last prime across the block boundaries.
-/

namespace OMA.Range262061

-- The sieve is adapted from my A396527 and Selfridge proofs, based on the
-- earlier forward sieve for A396527.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cc70a562b9e609cfe39e4d1504392875d5b8fd9b/proofs/oeis-a396527.R1.H1.lean (via LTS Wiki)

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
  [(2, 17), (3, 16), (5, 16), (7, 15), (11, 15), (13, 14), (17, 14), (19, 14),
   (23, 13), (29, 13), (31, 13), (37, 13), (41, 13), (43, 13), (47, 12), (53, 12),
   (59, 12), (61, 12), (67, 12), (71, 12), (73, 12), (79, 12), (83, 12), (89, 11),
   (97, 11), (101, 11), (103, 11), (107, 11), (109, 11), (113, 11), (127, 11), (131, 11),
   (137, 11), (139, 11), (149, 11), (151, 11), (157, 11), (163, 11), (167, 11), (173, 11),
   (179, 10), (181, 10), (191, 10), (193, 10), (197, 10), (199, 10), (211, 10), (223, 10),
   (227, 10), (229, 10), (233, 10), (239, 10), (241, 10), (251, 10), (257, 10), (263, 10),
   (269, 10), (271, 10), (277, 10), (281, 10), (283, 10), (293, 10), (307, 10), (311, 10),
   (313, 10), (317, 10), (331, 10), (337, 10), (347, 10), (349, 10), (353, 9), (359, 9),
   (367, 9), (373, 9), (379, 9), (383, 9), (389, 9), (397, 9), (401, 9), (409, 9),
   (419, 9), (421, 9)]

set_option maxRecDepth 100000 in
theorem dlist_ok : Dlist.all (fun pk => decide (2 ≤ pk.1) && decide (180511 / pk.1 < 2 ^ pk.2 + 2))
    = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem dlist_primes : (List.range 425).all (fun p => !prB p || (Dlist.map Prod.fst).contains p)
    = true := by
  decide +kernel

theorem prime_iff (x : ℕ) (h2 : 2 ≤ x) (hx : x ≤ 180511) :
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
    have hlt : x.minFac < 425 := by
      by_contra hc
      replace hc := not_lt.mp hc
      have : 425 * 425 ≤ x.minFac ^ 2 := by nlinarith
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
    have hqN : x / p ≤ 180511 / p := Nat.div_le_div_right hx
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

/-- Return a sentinel above the sieve if the gap exceeds the fuel. -/
def seek : ℕ → ℕ → ℕ
  | 0, _ => 180512
  | f+1, x => bif (cmask Dlist).testBit x then seek f (x+1) else x

def tight (n p q : ℕ) : Bool :=
  bif n == 2 then 27 * q^n == 25 * p^(n+1)
  else decide (27 * q^n < 25 * p^(n+1))

/-- Scan exactly r successive pairs, checking the last endpoint as well. -/
def scan (stop : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, _, p => p == stop
  | r+1, n, p =>
    let q := seek 90 (p+1)
    decide (q ≤ 180511) && tight n p q && scan stop r (n+1) q

/-- The state at the left endpoint includes the prime count immediately after it. -/
def AtPrime (n p : ℕ) : Prop :=
  2 ≤ p ∧ Nat.nth Nat.Prime (n-1) = p ∧ Nat.count Nat.Prime (p+1) = n

lemma seek_spec (f x n : ℕ) (hx : 2 ≤ x) (hcnt : Nat.count Nat.Prime x = n)
    (hs : seek f x ≤ 180511) : AtPrime (n+1) (seek f x) := by
  induction f generalizing x with
  | zero => simp [seek] at hs
  | succ f ih =>
    rw [seek] at hs ⊢
    cases he : (cmask Dlist).testBit x with
    | false =>
      rw [he, cond_false] at hs
      have hp := (prime_iff x hx hs).mpr he
      simp only [cond_false]
      refine ⟨hx, ?_, ?_⟩
      · rw [Nat.add_sub_cancel, ← hcnt, Nat.nth_count hp]
      · rw [Nat.count_succ, if_pos hp, hcnt]
    | true =>
      rw [he, cond_true] at hs
      have hxb : x ≤ 180511 := by
        have lb (i a : ℕ) : a ≤ 180511 ∨ seek i a > 180511 := by
          induction i generalizing a with
          | zero => simp [seek]
          | succ i ih' =>
            rw [seek]
            cases (cmask Dlist).testBit a <;> simp only [cond_true, cond_false] <;>
              have := ih' (a+1) <;> omega
        have := lb f (x+1)
        omega
      have hn : ¬ x.Prime := by rw [prime_iff x hx hxb, he]; decide
      apply ih (x+1) (by omega) _ hs
      rw [Nat.count_succ, if_neg hn, hcnt, Nat.add_zero]

def Sharp (n : ℕ) : Prop :=
  let p := Nat.nth Nat.Prime (n-1)
  let q := Nat.nth Nat.Prime n
  27 * q^n ≤ 25 * p^(n+1) ∧ (27 * q^n = 25 * p^(n+1) ↔ n = 2)

def Window (n r p q : ℕ) : Prop :=
  AtPrime n p → AtPrime (n+r) q ∧ ∀ i, n ≤ i → i < n+r → Sharp i

lemma scan_spec (q r n p : ℕ) (h : scan q r n p = true) : Window n r p q := by
  induction r generalizing n p with
  | zero =>
    simp only [scan, beq_iff_eq] at h
    subst q
    exact fun hp => ⟨hp, fun i h1 h2 => by omega⟩
  | succ r ih =>
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq] at h
    intro hp
    have hu := seek_spec 90 (p+1) n (by have := hp.1; omega) hp.2.2 h.1.1
    obtain ⟨hr, hwin⟩ := ih (n+1) _ h.2 hu
    rw [show n+1+r = n+(r+1) by omega] at hr hwin
    refine ⟨hr, fun i hlo hhi => ?_⟩
    rcases hlo.eq_or_lt with hni|hni
    · subst i
      have eq := hu.2.1
      rw [Nat.add_sub_cancel] at eq
      unfold Sharp
      rw [eq, hp.2.1]
      have ht := h.1.2
      by_cases hn : n = 2
      · simp [tight, hn] at ht
        simp [hn, ht]
      · simp [tight, hn] at ht
        exact ⟨ht.le, iff_of_false ht.ne hn⟩
    · exact hwin i hni hhi

lemma joinWindows {n r s p q u : ℕ} (a : Window n r p q) (b : Window (n+r) s q u) :
    Window n (r+s) p u := by
  intro hp
  obtain ⟨hq, ha⟩ := a hp
  obtain ⟨hu, hb⟩ := b hq
  rw [Nat.add_assoc] at hu hb
  refine ⟨hu, fun i hi hi' => ?_⟩
  by_cases h : i < n+r
  · exact ha i hi h
  · exact hb i (by omega) hi'

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w0 : Window 1 1024 2 8167 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w1 : Window 1025 1024 8167 17881 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w2 : Window 2049 1024 17881 28183 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w3 : Window 3073 1024 28183 38891 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w4 : Window 4097 1024 38891 49871 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w5 : Window 5121 1024 49871 60961 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w6 : Window 6145 1024 60961 72469 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w7 : Window 7169 1024 72469 84047 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w8 : Window 8193 1024 84047 95617 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w9 : Window 9217 1024 95617 107609 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w10 : Window 10241 1024 107609 119633 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w11 : Window 11265 1024 119633 131543 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w12 : Window 12289 1024 131543 143617 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w13 : Window 13313 1024 143617 155719 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w14 : Window 14337 1024 155719 168293 :=
  scan_spec _ _ _ _ (by decide +kernel)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem w15 : Window 15361 1024 168293 180511 :=
  scan_spec _ _ _ _ (by decide +kernel)

theorem whole : Window 1 16384 2 180511 :=
  (joinWindows (joinWindows
    (joinWindows (joinWindows w0 w1) (joinWindows w2 w3))
    (joinWindows (joinWindows w4 w5) (joinWindows w6 w7))) (joinWindows
    (joinWindows (joinWindows w8 w9) (joinWindows w10 w11))
    (joinWindows (joinWindows w12 w13) (joinWindows w14 w15))))

theorem sharp_bound (n : ℕ) (lo : 1 ≤ n) (hi : n ≤ 16384) : Sharp n := by
  have init : AtPrime 1 2 :=
    ⟨le_rfl, Nat.nth_prime_zero_eq_two, by decide +kernel⟩
  exact (whole init).2 n lo (by omega)

theorem integer_bound {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 16384) :
    Nat.nth Nat.Prime n ^ n < Nat.nth Nat.Prime (n-1) ^ (n+1) := by
  have h := (sharp_bound n lo hi).1
  have hpos := pow_pos (Nat.prime_nth_prime n).pos n
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/oeis-a262061.R1.H1.lean
lemma log_bound (a b m : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hm : 0 < m)
    (h : b ^ m < a ^ (m + 1)) :
    (Real.log b / Real.log a) ^ m < Real.exp 1 := by
  have hla : 0 < Real.log a := Real.log_pos (by exact_mod_cast (by omega : 1 < a))
  have hlb : 0 < Real.log b := Real.log_pos (by exact_mod_cast (by omega : 1 < b))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hlog : (m : ℝ) * Real.log b < ((m : ℝ) + 1) * Real.log a := by
    have h' : ((b : ℝ)) ^ m < (a : ℝ) ^ (m + 1) := by exact_mod_cast h
    have := Real.log_lt_log (by positivity) h'
    rw [Real.log_pow, Real.log_pow] at this
    push_cast at this
    exact this
  have hx : Real.log b / Real.log a < 1 + 1 / (m : ℝ) := by
    rw [div_lt_iff₀ hla]
    have : (1 + 1 / (m : ℝ)) * Real.log a = (((m : ℝ) + 1) * Real.log a) / m := by
      field_simp
    rw [this, lt_div_iff₀ hm']
    linarith
  have hx0 : 0 ≤ Real.log b / Real.log a := (div_pos hlb hla).le
  calc (Real.log b / Real.log a) ^ m < (1 + 1 / (m : ℝ)) ^ m :=
        pow_lt_pow_left₀ hx hx0 hm.ne'
    _ < (Real.exp (1 / (m : ℝ))) ^ m := by
        apply pow_lt_pow_left₀ _ (by positivity) hm.ne'
        have := Real.add_one_lt_exp (x := 1 / (m : ℝ)) (by positivity)
        linarith
    _ = Real.exp 1 := by
        rw [← Real.exp_nat_mul]
        congr 1
        field_simp

theorem original {n : ℕ} (lo : 1 ≤ n) (hi : n ≤ 16384) :
    (Real.log (OMA.S_oeis_a262061.prime (n+1)) / Real.log (OMA.S_oeis_a262061.prime n)) ^ n <
      Real.exp 1 :=
  log_bound _ _ n (Nat.prime_nth_prime (n-1)).two_le
    (Nat.prime_nth_prime n).two_le lo (integer_bound lo hi)

end OMA.Range262061

theorem OMA.solution : OMA.R_oeis_a262061_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi
  exact OMA.Range262061.integer_bound lo (by omega)
