import OMAReductions.R_Erdos313_erdos_313_R1_H2_R1_H1_R2

-- Step Erdos313.erdos_313.R1.H2.R1.H1.R2.H1: hypothesis H1 of reduction Erdos313.erdos_313.R1.H2.R1.H1.R2
-- Credit: @Falcury

-- Source: https://oeis.org/A054377 (data and comments)
-- @poyih also noted the four-prime example in the team notes.
-- The certificate below uses the ten-prime example to prove the threshold.

namespace Primary

-- Pratt certificate checker adapted from our earlier factorial gap calculation.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a033933.R1.H2.R1.lean
-- Credit: @Falcury
/-- Radix sixteen powering with modular reductions and a bound on the exponent bit length. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    if e = 0 then 1 else
      (power p a f (e/16) ^ 16 % p) * (a ^ (e%16)) % p

theorem power_correct (p a f e : ℕ) (h : e < 16^f) :
    (power p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ f ih =>
    rw [pow_succ] at h
    have hh := ih (e/16) (by omega)
    by_cases hz : e = 0
    · simp [power,hz]
    · simp only [power,if_neg hz,ZMod.natCast_mod,Nat.cast_mul,Nat.cast_pow,hh,← pow_mul,← pow_add]
      congr 1
      omega

def passes (p a f e : ℕ) : Bool := power p a f e % p == 1 % p

theorem passes_iff (p a f e : ℕ) (he : e < 16^f) :
    passes p a f e = true ↔ (a : ZMod p)^e = 1 := by
  rw [← power_correct p a f e he]
  simpa only [passes, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (power p a f e) 1 p).symm

/-- A row of a Pratt certificate may cite primes established by later rows. -/
def row (p a : ℕ) (fs known : List ℕ) : Bool :=
  decide (p-1 < 16^32) && decide (fs.prod = p-1) &&
  fs.all (fun q => known.contains q || (decide (q ≤ 500) && decide q.Prime)) &&
  passes p a 32 (p-1) && fs.eraseDups.all (fun q => !passes p a 32 ((p-1)/q))

theorem row_sound (p a : ℕ) (fs known : List ℕ) (hk : ∀ q ∈ known, Nat.Prime q)
    (ok : row p a fs known = true) : p.Prime := by
  simp only [row, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
    Bool.or_eq_true, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨hbound,hprod⟩,hprime⟩,hbase⟩,hall⟩ := ok
  apply lucas_primality p (a : ZMod p) ((passes_iff _ _ _ _ hbound).mp hbase)
  intro q hq hd
  have hf : ∀ t ∈ fs, Prime t := by
    intro t ht
    rcases hprime t ht with h|h
    · exact (hk t h).prime
    · exact h.2.prime
  have hm := mem_list_primes_of_dvd_prod hq.prime hf (hprod ▸ hd)
  have he := Nat.lt_of_le_of_lt (Nat.div_le_self (p-1) q) hbound
  intro hc
  have hpass := (passes_iff p a 32 _ he).mpr hc
  have hfail := hall q (by simpa using hm)
  simp [hpass] at hfail

abbrev Rows := List (ℕ × ℕ × List ℕ)
def valid : Rows → Bool
  | [] => true
  | (p,a,fs)::tail => row p a fs (tail.map Prod.fst) && valid tail

lemma valid_sound (l : Rows) (h : valid l = true) : ∀ p ∈ l.map Prod.fst, Nat.Prime p := by
  induction l with
  | nil => simp
  | cons x tail ih =>
    obtain ⟨p,a,fs⟩ := x
    simp only [valid,Bool.and_eq_true] at h
    intro t ht
    simp only [List.map_cons,List.mem_cons] at ht
    rcases ht with rfl | ht
    · exact row_sound _ _ _ _ (ih h.2) h.1
    · exact ih h.2 t ht

def cert : Rows :=
[ (54276895434139407247582854229, 2, [2, 2, 3, 17, 15887, 16747228105523262714361]),
  (16747228105523262714361, 34, [2, 2, 2, 3, 5, 7, 503, 39636533431608593]),
  (5998279018951962403, 3, [2, 3, 11, 17, 101, 157, 1979, 16879, 10093]),
  (39636533431608593, 3, [2, 2, 2, 2, 41, 5059, 23911, 499493]),
  (43296350362823, 5, [2, 29, 746488799359]),
  (1729101023519, 11, [2, 11, 78595501069]),
  (746488799359, 7, [2, 3, 149, 834998657]),
  (78595501069, 2, [2, 2, 3, 3, 3, 3, 3, 7, 29, 398323]),
  (2217342227, 2, [2, 11, 100788283]),
  (834998657, 3, [2, 2, 2, 2, 2, 2, 2, 17, 499, 769]),
  (100788283, 7, [2, 3, 3, 7, 29, 27583]),
  (499493, 2, [2, 2, 7, 17839]),
  (398323, 2, [2, 3, 3, 22129]),
  (183571, 2, [2, 3, 5, 29, 211]),
  (47059, 2, [2, 3, 11, 23, 31]),
  (27583, 3, [2, 3, 4597]),
  (23911, 6, [2, 3, 5, 797]),
  (22129, 19, [2, 2, 2, 2, 3, 461]),
  (17839, 6, [2, 3, 3, 991]),
  (17137, 5, [2, 2, 2, 2, 3, 3, 7, 17]),
  (16879, 3, [2, 3, 29, 97]),
  (15887, 5, [2, 13, 13, 47]),
  (10093, 2, [2, 2, 3, 29, 29]),
  (5059, 2, [2, 3, 3, 281]),
  (4597, 5, [2, 2, 3, 383]),
  (3109, 6, [2, 2, 3, 7, 37]),
  (1979, 2, [2, 23, 43]),
  (991, 6, [2, 3, 3, 5, 11]),
  (797, 2, [2, 2, 199]),
  (769, 11, [2, 2, 2, 2, 2, 2, 2, 2, 3]),
  (733, 6, [2, 2, 3, 61]),
  (503, 5, [2, 251]),
  (167, 5, [2, 83]),
  (157, 5, [2, 2, 3, 13]),
  (149, 2, [2, 2, 37]),
  (101, 2, [2, 2, 5, 5]),
  (61, 2, [2, 2, 3, 5]),
  (43, 3, [2, 3, 7]),
  (31, 3, [2, 3, 5]),
  (23, 5, [2, 11]),
  (17, 3, [2, 2, 2, 2]),
  (11, 2, [2, 5]),
  (7, 3, [2, 3]),
  (3, 2, [2]),
  (2, 1, [])]
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem cert_valid : valid cert = true := by decide +kernel

/-- The cardinality condition, original reciprocal equation and cofactor test. -/
def ExampleAt (k m : ℕ) (P : Finset ℕ) : Prop :=
  P.card = k ∧ 2 ≤ m ∧ P.Nonempty ∧ (∀ p ∈ P, p.Prime) ∧
  (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
  (∏ p ∈ P, p) = m ∧ (∑ p ∈ P, (1 : ℚ) / p) = 1 - 1 / m

lemma verified (k m : ℕ) (P : Finset ℕ)
    (h : P.card = k ∧ 2 ≤ m ∧ P.Nonempty ∧ (∀ p ∈ P, p ∈ cert.map Prod.fst) ∧
      (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧ (∏ p ∈ P, p) = m ∧
      (∑ p ∈ P, (1 : ℚ) / p) = 1 - 1 / m) : ExampleAt k m P := by
  obtain ⟨hc,hm,hn,hp,hrest⟩ := h
  exact ⟨hc,hm,hn,fun p he => valid_sound cert cert_valid p (hp p he),hrest⟩


set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex1 : ExampleAt 1 2
    {2} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex2 : ExampleAt 2 6
    {2, 3} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex3 : ExampleAt 3 42
    {2, 3, 7} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex4 : ExampleAt 4 1806
    {2, 3, 7, 43} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex5 : ExampleAt 5 47058
    {2, 3, 11, 23, 31} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex6 : ExampleAt 6 2214502422
    {2, 3, 11, 23, 31, 47059} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex7 : ExampleAt 7 52495396602
    {2, 3, 11, 17, 101, 149, 3109} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex8 : ExampleAt 9 5998279018951962402
    {2, 3, 11, 17, 101, 157, 1979, 10093, 16879} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex9 : ExampleAt 8 8490421583559688410706771261086
    {2, 3, 11, 23, 31, 47059, 2217342227, 1729101023519} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex10 : ExampleAt 10 35979351189199316534587473905773572006
    {2, 3, 11, 17, 101, 157, 1979, 10093, 16879, 5998279018951962403} :=
  verified _ _ _ (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem ex11 : ExampleAt 10 2318487344461212044808266715505249967391337588451045543300838
    {2, 3, 7, 61, 167, 733, 17137, 183571, 43296350362823, 54276895434139407247582854229} :=
  verified _ _ _ (by decide +kernel)


theorem each (k : ℕ) (hl : 1 ≤ k) (hu : k ≤ 10) :
    ∃ m P, ExampleAt k m P := by
  interval_cases k
  · exact ⟨_,_,ex1⟩
  · exact ⟨_,_,ex2⟩
  · exact ⟨_,_,ex3⟩
  · exact ⟨_,_,ex4⟩
  · exact ⟨_,_,ex5⟩
  · exact ⟨_,_,ex6⟩
  · exact ⟨_,_,ex7⟩
  · exact ⟨_,_,ex9⟩
  · exact ⟨_,_,ex8⟩
  · exact ⟨_,_,ex10⟩

theorem two_tens : ∃ m n P Q, m ≠ n ∧ ExampleAt 10 m P ∧ ExampleAt 10 n Q :=
  ⟨_,_,_,_,by decide,ex10,ex11⟩

theorem finite_step (k : ℕ) (h : k ≤ 10) :
    ∃ P : Finset ℕ, k ≤ P.card ∧
      (∀ p ∈ P, p.Prime) ∧
      (∀ p ∈ P, p ∣ (∏ q ∈ P.erase p, q) + 1) ∧
      (∑ p ∈ P, (1 : ℚ) / p) < 3 / 2 := by
  obtain ⟨m,P,hc,_,_,hp,hd,_,hs⟩ := each 10 (by decide) le_rfl
  refine ⟨P,h.trans hc.ge,hp,hd,?_⟩
  rw [hs]
  have h0 : (0 : ℚ) ≤ 1 / m := by positivity
  linarith

end Primary
open Erdos313

namespace Primary

theorem solution {k m : ℕ} {P : Finset ℕ} (h : ExampleAt k m P) :
    (m, P) ∈ erdos313Solutions := by
  obtain ⟨_,hm,hn,hp,_,_,hs⟩ := h
  exact ⟨hm,hn,hp,hs⟩

theorem denominator {k m : ℕ} {P : Finset ℕ} (h : ExampleAt k m P) :
    IsPrimaryPseudoperfect m := ⟨P, solution h⟩

def examples : Finset ℕ :=
  {2,
   6,
   42,
   1806,
   47058,
   2214502422,
   52495396602,
   5998279018951962402,
   8490421583559688410706771261086,
   35979351189199316534587473905773572006,
   2318487344461212044808266715505249967391337588451045543300838}

theorem eleven : 11 ≤ {m : ℕ | IsPrimaryPseudoperfect m}.encard := by
  have sub : (examples : Set ℕ) ⊆ {m : ℕ | IsPrimaryPseudoperfect m} := by
    intro m hm
    simp only [Finset.mem_coe, examples, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact denominator ex1
    · exact denominator ex2
    · exact denominator ex3
    · exact denominator ex4
    · exact denominator ex5
    · exact denominator ex6
    · exact denominator ex7
    · exact denominator ex8
    · exact denominator ex9
    · exact denominator ex10
    · exact denominator ex11
  have h := Set.encard_mono sub
  rw [Set.encard_coe_eq_coe_finsetCard, show examples.card = 11 by decide] at h
  simpa only [Nat.cast_ofNat] using h

end Primary

theorem OMA.solution : OMA.R_Erdos313_erdos_313_R1_H2_R1_H1_R2.H1 :=
  Primary.finite_step 4 (by decide)
