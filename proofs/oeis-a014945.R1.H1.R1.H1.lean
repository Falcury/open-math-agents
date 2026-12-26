import OMAReductions.R_oeis_a014945_R1_H1_R1

-- Step oeis-a014945.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a014945.R1.H1.R1
-- Credit: @Falcury
-- H1 := ∀ k p : ℕ, k ≤ 300 → 0 < k → k ∣ 4 ^ k - 1 → p.Prime → p ≠ 1093 → p ≠ 3511 →     p ^ 2 ∣ 2 ^ (p - 1) - 1 → ¬ p ∣ k → ¬ p ^ 2 ∣ (4 ^ k - 1) / k

namespace A014945Check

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
  [(16753783618801, 7, [2, 2, 2, 2, 3, 3, 3, 3, 3, 5, 5, 19, 9071791]),
   (9071791, 7, [2, 3, 5, 7, 13, 3323]),
   (3323, 2, [2, 11, 151]),
   (139483, 5, [2, 3, 3, 3, 3, 3, 7, 41]),
   (10429407431911334611, 3, [2, 3, 3, 3, 3, 3, 5, 465833, 9213467519]),
   (9213467519, 7, [2, 4606733759]),
   (4606733759, 11, [2, 11, 209396989]),
   (209396989, 2, [2, 2, 3, 3, 3, 3, 3, 367, 587]),
   (587, 2, [2, 293]),
   (465833, 3, [2, 2, 2, 58229]),
   (58229, 2, [2, 2, 14557]),
   (14557, 2, [2, 2, 3, 1213]),
   (1213, 2, [2, 2, 3, 101]),
   (3712990163251158343, 5, [2, 3, 3, 3, 3, 3, 3, 7, 382021, 952315817]),
   (952315817, 3, [2, 2, 2, 503, 236659]),
   (236659, 10, [2, 3, 39443]),
   (39443, 2, [2, 13, 37, 41]),
   (503, 5, [2, 251]),
   (382021, 6, [2, 2, 3, 5, 6367]),
   (6367, 3, [2, 3, 1061]),
   (1061, 2, [2, 2, 5, 53]),
   (918125051602568899753, 5, [2, 2, 2, 3, 3, 3, 3, 3, 3, 3, 3, 13, 1013, 1328278108741]),
   (1328278108741, 2, [2, 2, 3, 5, 11, 2012542589]),
   (2012542589, 2, [2, 2, 7, 43, 563, 2969]),
   (2969, 3, [2, 2, 2, 7, 53]),
   (563, 2, [2, 281]),
   (1013, 3, [2, 2, 11, 23]),
   (1459, 3, [2, 3, 3, 3, 3, 3, 3]),
   (192971705688577, 10, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 3, 3, 2207, 702773]),
   (702773, 2, [2, 2, 7, 19, 1321]),
   (1321, 13, [2, 2, 2, 3, 5, 11]),
   (2207, 5, [2, 1103]),
   (1103, 5, [2, 19, 29]),
   (56202143607667, 3, [2, 3, 3, 3, 3, 7, 49560973199]),
   (49560973199, 11, [2, 11, 443, 5085263]),
   (5085263, 5, [2, 7, 13, 27941]),
   (27941, 2, [2, 2, 5, 11, 127]),
   (127391413339, 11, [2, 3, 3, 3, 3, 7, 7, 2053, 7817]),
   (7817, 3, [2, 2, 2, 977]),
   (977, 3, [2, 2, 2, 2, 61]),
   (2053, 2, [2, 2, 3, 3, 3, 19]),
   (1560007, 6, [2, 3, 3, 3, 7, 4127]),
   (4127, 5, [2, 2063]),
   (2063, 5, [2, 1031]),
   (1031, 14, [2, 5, 103]),
   (207617485544258392970753527, 5, [2, 3, 3, 3, 7, 43, 109, 3449, 376889, 90150993481]),
   (90150993481, 7, [2, 2, 2, 3, 5, 751258279]),
   (751258279, 7, [2, 3, 3, 31, 1346341]),
   (1346341, 2, [2, 2, 3, 5, 19, 1181]),
   (1181, 7, [2, 2, 5, 59]),
   (376889, 3, [2, 2, 2, 47111]),
   (47111, 7, [2, 5, 7, 673]),
   (673, 5, [2, 2, 2, 2, 2, 3, 7]),
   (3449, 3, [2, 2, 2, 431]),
   (119827, 3, [2, 3, 3, 3, 7, 317]),
   (524287, 3, [2, 3, 3, 3, 7, 19, 73]),
   (32377, 5, [2, 2, 2, 3, 19, 71]),
   (19177458387940268116349766612211, 10, [2, 3, 3, 5, 19, 3771755884709, 2973386478067139]),
   (2973386478067139, 2, [2, 7, 71, 2991334484977]),
   (2991334484977, 5, [2, 2, 2, 2, 3, 19, 7949, 412627]),
   (412627, 2, [2, 3, 68771]),
   (68771, 10, [2, 5, 13, 23, 23]),
   (7949, 2, [2, 2, 1987]),
   (1987, 2, [2, 3, 331]),
   (3771755884709, 2, [2, 2, 7, 7, 31, 620762983]),
   (620762983, 11, [2, 3, 7, 14780071]),
   (14780071, 3, [2, 3, 3, 3, 3, 5, 71, 257]),
   (160465489, 17, [2, 2, 2, 2, 3, 19, 175949]),
   (175949, 2, [2, 2, 43987]),
   (43987, 2, [2, 3, 7331]),
   (7331, 2, [2, 5, 733]),
   (733, 6, [2, 2, 3, 61]),
   (93507247, 6, [2, 3, 3, 7, 19, 139, 281]),
   (1212847, 5, [2, 3, 19, 10639]),
   (10639, 6, [2, 3, 3, 3, 197]),
   (3042645634792541312037847, 5, [2, 3, 3, 7, 19, 23, 23, 7823, 307113018359177]),
   (307113018359177, 3, [2, 2, 2, 156841, 244764617]),
   (244764617, 3, [2, 2, 2, 30595577]),
   (30595577, 3, [2, 2, 2, 11, 11, 31607]),
   (31607, 5, [2, 15803]),
   (15803, 2, [2, 7901]),
   (7901, 2, [2, 2, 5, 5, 79]),
   (156841, 14, [2, 2, 2, 3, 5, 1307]),
   (1307, 2, [2, 653]),
   (653, 2, [2, 2, 163]),
   (7823, 5, [2, 3911]),
   (3911, 13, [2, 5, 17, 23]),
   (748819, 3, [2, 3, 3, 3, 7, 7, 283]),
   (2741672362528725535068727, 3, [2, 3, 7, 7, 61, 337, 70687, 6417545220131]),
   (6417545220131, 2, [2, 5, 11, 17191, 3393713]),
   (3393713, 3, [2, 2, 2, 2, 7, 157, 193]),
   (17191, 3, [2, 3, 3, 5, 191]),
   (70687, 5, [2, 3, 3, 3, 7, 11, 17]),
   (26032885845392093851, 7, [2, 3, 3, 5, 5, 7, 7, 13, 617, 147192338057]),
   (147192338057, 3, [2, 2, 2, 23, 29, 29, 67, 14197]),
   (14197, 11, [2, 2, 3, 7, 13, 13]),
   (617, 3, [2, 2, 2, 7, 11]),
   (4363953127297, 5, [2, 2, 2, 2, 2, 2, 2, 3, 7, 7, 127, 337, 5419]),
   (4432676798593, 5, [2, 2, 2, 2, 2, 2, 2, 3, 3, 7, 7, 43, 337, 5419]),
   (272010961, 11, [2, 2, 2, 2, 3, 3, 3, 3, 5, 13, 3229]),
   (3229, 6, [2, 2, 3, 269]),
   (97685839, 6, [2, 3, 3, 3, 3, 602999]),
   (602999, 11, [2, 11, 27409]),
   (27409, 13, [2, 2, 2, 2, 3, 571]),
   (571, 3, [2, 3, 5, 19]),
   (71119, 3, [2, 3, 3, 3, 3, 439]),
   (135433, 5, [2, 2, 2, 3, 3, 3, 3, 11, 19]),
   (2593, 7, [2, 2, 2, 2, 2, 3, 3, 3, 3]),
   (649657, 5, [2, 2, 2, 3, 3, 7, 1289]),
   (1289, 6, [2, 2, 2, 7, 23]),
   (77158673929, 11, [2, 2, 2, 3, 3, 3, 7, 73, 699053]),
   (699053, 2, [2, 2, 174763]),
   (174763, 17, [2, 3, 3, 7, 19, 73]),
   (92737, 5, [2, 2, 2, 2, 2, 2, 3, 3, 7, 23]),
   (87211, 13, [2, 3, 3, 3, 5, 17, 19]),
   (262657, 5, [2, 2, 2, 2, 2, 2, 2, 2, 2, 3, 3, 3, 19]),
   (5419, 3, [2, 3, 3, 7, 43])]

def casesList : List (ℕ × List ℕ) :=
  [(1, [3]),
   (3, [3, 7]),
   (9, [3, 7, 19, 73]),
   (21, [3, 7, 43, 127, 337, 5419]),
   (27, [3, 7, 19, 73, 87211, 262657]),
   (63, [3, 7, 19, 43, 73, 127, 337, 5419, 92737, 649657, 77158673929]),
   (81, [3, 7, 19, 73, 163, 2593, 71119, 87211, 135433, 262657, 97685839, 272010961]),
   (147, [3, 7, 43, 127, 337, 5419, 748819, 4363953127297, 4432676798593, 26032885845392093851, 2741672362528725535068727]),
   (171, [3, 7, 19, 73, 571, 32377, 174763, 524287, 1212847, 93507247, 160465489, 3042645634792541312037847, 19177458387940268116349766612211]),
   (189, [3, 7, 19, 43, 73, 127, 337, 379, 5419, 87211, 92737, 119827, 262657, 649657, 1560007, 77158673929, 127391413339, 56202143607667, 207617485544258392970753527]),
   (243, [3, 7, 19, 73, 163, 487, 1459, 2593, 71119, 87211, 135433, 139483, 262657, 97685839, 272010961, 16753783618801, 192971705688577, 3712990163251158343, 10429407431911334611, 918125051602568899753])]

def checkFactors (k : ℕ) (fs : List ℕ) : Bool :=
  let n := (4 ^ k - 1) / k
  decide (fs.prod = n) && fs.all fun p =>
    ((cert.map Prod.fst).contains p || (decide (p ≤ 500) && decide p.Prime)) &&
    decide (¬ p ^ 2 ∣ n)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem cert_valid : valid cert = true := by decide +kernel

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 30000 in
theorem factors_valid :
    casesList.all (fun r => checkFactors r.1 r.2) = true := by decide +kernel

set_option maxRecDepth 10000 in
theorem cover :
    (List.range 301).filter (fun k => decide (0 < k ∧ k ∣ 4 ^ k - 1)) =
      casesList.map Prod.fst := by decide +kernel

/-- Each prime dividing the product occurs on the checked list. -/
theorem exclusion (k p : ℕ) (hk : k ≤ 300) (hk0 : 0 < k)
    (hd : k ∣ 4 ^ k - 1) (hp : p.Prime) : ¬ p ^ 2 ∣ (4 ^ k - 1) / k := by
  have hm : k ∈ casesList.map Prod.fst := by
    rw [← cover, List.mem_filter]
    exact ⟨List.mem_range.mpr (by omega), decide_eq_true ⟨hk0, hd⟩⟩
  obtain ⟨⟨j, fs⟩, hj, hjk⟩ := List.mem_map.mp hm
  change j = k at hjk
  subst j
  have hv : checkFactors k fs = true := List.all_eq_true.mp factors_valid (k, fs) hj
  simp only [checkFactors, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.or_eq_true, List.contains_iff_mem] at hv
  have hpr : ∀ q ∈ fs, Prime q := by
    intro q hq
    rcases (hv.2 q hq).1 with h | h
    · exact (valid_sound cert cert_valid q h).prime
    · exact h.2.prime
  intro hs
  have hdiv : p ∣ fs.prod := by
    rw [hv.1]
    exact dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hs
  exact (hv.2 p (mem_list_primes_of_dvd_prod hp.prime hpr hdiv)).2 hs

end A014945Check

theorem OMA.solution : OMA.R_oeis_a014945_R1_H1_R1.H1 := by
  intro k p hk hk0 hd hp _ _ _ _
  exact A014945Check.exclusion k p hk hk0 hd hp
