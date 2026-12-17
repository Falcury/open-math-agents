import OMAReductions.R_oeis_a072296_R1
import Mathlib

-- Reduction oeis-a072296.R1.H2.R2 of step oeis-a072296.R1.H2
-- Credit: @Falcury

/-!
For 11 ≤ q < 10^7 the odd-index sieve puts both primes within 2310 of
the centre and certifies sharpness at 7704409. Bit i represents 2*i+1.
For odd d ≥ 3 the proper odd multiples begin at 3*d and have index step d.
The geometric sum encodes these indices, and the wheel retains every prime
divisor needed. Shifting the resulting prime mask both ways by 3*k and
intersecting finds all centres at radius 6*k.

Beyond this range use only offsets 1 through q-2. S is the intersection of
two sieves at the cube root of 2*q. H1 asks for positive correlation relative
to the two marginal counts. H2 bounds the total number of remaining divisor
incidences below or at the square root. A composite contributes exactly one,
so an offset with two composites is counted twice. The factor 6/5 is a
proposed separating threshold. Both estimates remain open.
-/

namespace OMA.R_oeis_a072296_R1_H2_R2

open Finset

-- Geometric series bit description by @Genbox, PR #39542.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7866666847d18f38c7ddbd2d9e3de812a2872058/proofs/oeis-a085264.R1.H3.lean#L910-L945 (via LTS Wiki)
private theorem geometric_lt {stride : ℕ} (positive : 0 < stride) (count : ℕ) :
    (∑ i ∈ range count, 2^(stride*i)) < 2^(stride*count) := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.mul_succ, pow_add]
    calc
      (∑ i ∈ range count, 2^(stride*i)) + 2^(stride*count) < 2^(stride*count)*2 := by omega
      _ ≤ 2^(stride*count)*2^stride := Nat.mul_le_mul_left _ (Nat.one_lt_two_pow (Nat.ne_of_gt positive))

private theorem testBit_geometric {stride : ℕ} (positive : 0 < stride) (count index : ℕ) :
    (∑ i ∈ range count, 2^(stride*i)).testBit index = true ↔
      ∃ i < count, stride*i = index := by
  induction count with
  | zero => simp
  | succ count ih =>
    rw [sum_range_succ, Nat.add_comm]
    rw [← Nat.mul_one (2^(stride*count)),
      Nat.testBit_two_pow_mul_add 1 (geometric_lt positive count)]
    by_cases before : index < stride*count
    · rw [if_pos before, ih]
      constructor
      · rintro ⟨i, hi, eq⟩
        exact ⟨i, by omega, eq⟩
      · rintro ⟨i, hi, eq⟩
        refine ⟨i, ?_, eq⟩
        by_contra! ge
        exact (Nat.not_lt_of_ge (eq ▸ Nat.mul_le_mul_left stride ge)) before
    · rw [if_neg before, Nat.testBit_one_eq_true_iff_self_eq_zero]
      constructor
      · intro diff
        exact ⟨count, Nat.lt_succ_self _, by omega⟩
      · rintro ⟨i, hi, eq⟩
        by_contra! diff
        have bound := Nat.mul_le_mul_left stride (show i ≤ count by omega)
        omega

private theorem bit_fold (f : ℕ → ℕ) (n : ℕ) (L : List ℕ) (a : ℕ) :
    (L.foldl (fun w d => w ||| f d) a).testBit n = true ↔
      a.testBit n = true ∨ ∃ d ∈ L, (f d).testBit n = true := by
  induction L generalizing a with
  | nil => simp
  | cons d t ih =>
    rw [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true]
    simp only [List.mem_cons]
    grind

private theorem bit_band (k n : ℕ) :
    ((((1 : ℕ) <<< k)-1)).testBit n = true ↔ n < k := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]

private theorem bit_interval {k l n : ℕ} (h : l ≤ k) :
    ((((1 : ℕ) <<< k)-1) ^^^ (((1 : ℕ) <<< l)-1)).testBit n = true ↔ l ≤ n ∧ n < k := by
  rw [Nat.testBit_xor]
  have hk := bit_band k n
  have hl := bit_band l n
  revert hk hl
  generalize ((((1 : ℕ) <<< k)-1)).testBit n = a
  generalize ((((1 : ℕ) <<< l)-1)).testBit n = b
  cases a <;> cases b <;> simp <;> omega

private theorem wheel {p : ℕ} (hp : p.Prime) : p ≤ 13 ∨ p.gcd 30030 = 1 := by
  by_cases h : p ≤ 13
  · exact Or.inl h
  right
  apply hp.coprime_iff_not_dvd.mpr
  rw [show 30030 = 2*3*5*7*11*13 by decide]
  simp only [hp.dvd_mul]
  intro hd
  rcases hd with ((((hd|hd)|hd)|hd)|hd)|hd <;>
    (have := Nat.le_of_dvd (by decide) hd; omega)

private theorem bit_stripe {N d n : ℕ} (hd : 0 < d) (hn : n < N) :
    (((((1 : ℕ) <<< (d*(N/d+1))) - 1) / (((1 : ℕ) <<< d) - 1)) <<< ((d+d/2))).testBit n = true ↔
    (d+d/2) ≤ n ∧ d ∣ n-(d+d/2) := by
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq]
  have hb : 2 ≤ 2 ^ d := Nat.one_lt_two_pow hd.ne'
  simp only [Nat.shiftLeft_eq, one_mul]
  rw [pow_mul, ← Nat.geomSum_eq hb]
  simp only [← pow_mul]
  rw [testBit_geometric hd]
  refine and_congr_right (fun _ => ?_)
  constructor
  · rintro ⟨i, _, he⟩
    exact ⟨i, he.symm⟩
  · rintro ⟨j, he⟩
    have hj : j ≤ N/d := (Nat.le_div_iff_mul_le hd).2 (by rw [Nat.mul_comm, ← he]; omega)
    exact ⟨j, by omega, he.symm⟩

private theorem proper_odd {i d : ℕ} (h : d%2 = 1) :
    d+d/2 ≤ i ∧ d ∣ i-(d+d/2) ↔ d < 2*i+1 ∧ d ∣ 2*i+1 := by
  constructor
  · rintro ⟨hl, j, hj⟩
    refine ⟨by omega, 2*j+3, ?_⟩
    rw [Nat.mul_add, Nat.mul_left_comm d 2 j]
    omega
  · rintro ⟨hl, j, hj⟩
    have ho : j%2 = 1 := by
      have hh := congrArg (· % 2) hj
      rw [Nat.mul_mod d, h] at hh
      omega
    have hj3 : 3 ≤ j := by
      by_contra ht
      rw [show j = 1 by omega, Nat.mul_one] at hj
      omega
    let a := (j-3)/2
    rw [show j = 2*a+3 by dsimp [a]; omega, Nat.mul_add, Nat.mul_left_comm d 2 a] at hj
    exact ⟨by omega, a, by omega⟩

private theorem clear_bit (a b n : ℕ) :
    (a ^^^ (a &&& b)).testBit n = true ↔ a.testBit n = true ∧ ¬b.testBit n = true := by
  rw [Nat.testBit_xor, Nat.testBit_and]
  cases a.testBit n <;> cases b.testBit n <;> decide

private theorem sieve_correct (N R : ℕ) (hN : 2 ≤ N) (hr : N ≤ (R+1)^2) (i : ℕ)
    (hi : i < N/2) :
    let L := (List.range (R+1)).filter (fun d => decide (3 ≤ d ∧ d%2 = 1 ∧ (d ≤ 13 ∨ d.gcd 30030 = 1)))
    let B := fun d : ℕ => ((((1 : ℕ) <<< (d*((N/2)/d+1))) - 1) / (((1 : ℕ) <<< d) - 1)) <<< (d+d/2)
    let C := L.foldl (fun w d => w ||| B d) 0
    let A := (((1 : ℕ) <<< (N/2))-1) ^^^ 1
    let P := A ^^^ (A &&& C)
    P.testBit i = true ↔ (2*i+1).Prime := by
  dsimp only
  have ha : ((((1 : ℕ) <<< (N/2))-1) ^^^ 1).testBit i = true ↔ 1 ≤ i ∧ i < N/2 :=
    bit_interval (by omega : 1 ≤ N/2)
  rw [clear_bit, ha]
  rw [bit_fold, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or, List.mem_filter, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨hpos, _⟩, hc⟩
    by_contra hn
    let p := (2*i+1).minFac
    have hp : p.Prime := Nat.minFac_prime (by omega)
    have hd : p ∣ 2*i+1 := Nat.minFac_dvd _
    have ho := hp.eq_two_or_odd.resolve_left (by intro h; rw [h] at hd; omega)
    have ht := hp.two_le
    have hsq : p^2 ≤ 2*i+1 := Nat.minFac_sq_le_self (by omega) hn
    have hv : p < R+1 := by
      by_contra! h
      have := Nat.pow_le_pow_left h 2
      omega
    refine hc ⟨p, ⟨hv, by omega, ho, wheel hp⟩, ?_⟩
    rw [bit_stripe hp.pos hi, proper_odd ho]
    exact ⟨(Nat.not_prime_iff_minFac_lt (by omega)).mp hn, hd⟩
  · intro hp
    have hh := hp.two_le
    refine ⟨⟨by omega, hi⟩, ?_⟩
    rintro ⟨d, ⟨_, hl, ho, _⟩, hb⟩
    rw [bit_stripe (by omega : 0 < d) hi, proper_odd ho] at hb
    have := hp.eq_one_or_self_of_dvd d hb.2
    omega

private theorem pair_correct (P : ℕ) (hp : ∀ i < 5001155, P.testBit i = true ↔ (2*i+1).Prime)
    (t j : ℕ) (ht : t ≤ 385) (hj : j < 5000000) :
    let D := fun d : ℕ => (P <<< d) &&& (P >>> d)
    let pairs := fun u => ((List.range u).map (fun i => 3*(i+1))).foldl (fun w d => w ||| D d) 0
    (pairs t).testBit j = true ↔
      ∃ k, 1 ≤ k ∧ k ≤ t ∧ (2*j+1-6*k).Prime ∧ (2*j+1+6*k).Prime := by
  dsimp only
  rw [bit_fold, Nat.zero_testBit]
  simp only [Bool.false_eq_true, false_or, List.mem_map, List.mem_range, Nat.testBit_and,
    Nat.testBit_shiftLeft, Nat.testBit_shiftRight, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨d, ⟨a, ha, rfl⟩, ⟨hl, hm⟩, hn⟩
    rw [hp _ (by omega)] at hm
    rw [hp _ (by omega)] at hn
    exact ⟨a+1, by omega, by omega, by convert hm using 1; omega, by convert hn using 1; omega⟩
  · rintro ⟨k, hk, hkt, hm, hn⟩
    have := hm.two_le
    refine ⟨3*k, ⟨k-1, by omega, by omega⟩, ⟨by omega, ?_⟩, ?_⟩
    · rw [hp _ (by omega)]
      convert hm using 1
      omega
    · rw [hp _ (by omega)]
      convert hn using 1
      omega

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
private theorem certificate :
    let M := 10000000
    let K := 2310
    let N := M + K
    let R := 3162
    let L := (List.range (R+1)).filter (fun d => decide (3 ≤ d ∧ d%2 = 1 ∧ (d ≤ 13 ∨ d.gcd 30030 = 1)))
    let B := fun d : ℕ => ((((1 : ℕ) <<< (d*((N/2)/d+1))) - 1) / (((1 : ℕ) <<< d) - 1)) <<< (d+d/2)
    let C := L.foldl (fun w d => w ||| B d) 0
    let A := (((1 : ℕ) <<< (N/2))-1) ^^^ 1
    let P := A ^^^ (A &&& C)
    let D := fun d : ℕ => (P <<< d) &&& (P >>> d)
    let pairs := fun t => ((List.range t).map (fun i => 3*(i+1))).foldl (fun w d => w ||| D d) 0
    let need := P &&& ((((1 : ℕ) <<< (M/2))-1) ^^^ 31)
    need &&& pairs (K/6) = need ∧ P.testBit (7704409/2) = true ∧
      (pairs (K/6-1)).testBit (7704409/2) = false := by
  decide +kernel

private theorem above_five (j n : ℕ) (hj : 5 ≤ j) (hn : j < n) :
    ((((1 : ℕ) <<< n)-1) ^^^ 31).testBit j = true :=
  (bit_interval (hj.trans hn.le)).mpr ⟨hj, hn⟩

set_option maxRecDepth 30000 in
private theorem decode (m t u P : ℕ) (hm : m = 5000000) (ht : t = 385) (hu : u = 384)
    (hp : ∀ i < 5001155, P.testBit i = true ↔ (2*i+1).Prime)
    (hs :
      let D := fun d : ℕ => (P <<< d) &&& (P >>> d)
      let pairs := fun t => ((List.range t).map (fun i => 3*(i+1))).foldl (fun w d => w ||| D d) 0
      let need := P &&& ((((1 : ℕ) <<< m)-1) ^^^ 31)
      need &&& pairs t = need ∧ P.testBit 3852204 = true ∧
        (pairs u).testBit 3852204 = false) :
    (∀ q : ℕ, q.Prime → 11 ≤ q → q < 10000000 →
      ∃ k, 1 ≤ k ∧ k ≤ 385 ∧ (q-6*k).Prime ∧ (q+6*k).Prime) ∧
    Nat.Prime 7704409 ∧
    ∀ d : ℕ, 1 ≤ d → (7704409-d).Prime → (7704409+d).Prime → 2310 ≤ d := by
  let D := fun d : ℕ => (P <<< d) &&& (P >>> d)
  let pairs := fun t => ((List.range t).map (fun i => 3*(i+1))).foldl (fun w d => w ||| D d) 0
  let need := P &&& ((((1 : ℕ) <<< m)-1) ^^^ 31)
  refine ⟨?_, (hp 3852204 (by decide)).mp hs.2.1, ?_⟩
  · intro q hq hmin hmax
    have hodd := hq.eq_two_or_odd.resolve_left (by omega)
    let j := q/2
    have eq : 2*j+1 = q := by dsimp [j]; omega
    have hj : j < 5000000 := by omega
    have hn : need.testBit j = true := by
      unfold need
      rw [Nat.testBit_and, Bool.and_eq_true, hp j (by omega), eq]
      exact ⟨hq, above_five j m (by omega) (by omega)⟩
    have he := congrArg (fun w : ℕ => w.testBit j) hs.1
    change (need &&& pairs t).testBit j = need.testBit j at he
    rw [Nat.testBit_and, hn, Bool.true_and] at he
    have h := (pair_correct P hp t j (by omega) hj).mp he
    rwa [eq, ht] at h
  · intro d hd h₁ h₂
    by_contra! hsmall
    have he := h₁.eq_two_or_odd
    have h3 : ∀ a : ℕ, a.Prime → 3 < a → ¬3 ∣ a := by
      intro a ha hl hav
      have := ha.eq_one_or_self_of_dvd 3 hav
      omega
    have hleft := h3 _ h₁ (by omega)
    have hright := h3 _ h₂ (by omega)
    have hm : d = 6*(d/6) := by
      have hrem := Nat.mod_lt d (by decide : 0 < 6)
      have hdv := Nat.mod_add_div d 6
      interval_cases d%6 <;> omega
    have hf := (pair_correct P hp u 3852204 (by omega) (by decide)).mpr
      ⟨d/6, by omega, by omega, by rw [← hm]; exact h₁, by rw [← hm]; exact h₂⟩
    exact Bool.false_ne_true (hs.2.2.symm.trans hf)

set_option maxRecDepth 30000 in
/-- All prime centres in the range from 11 admit a radius 6k. The upper
    bound 2310 cannot be replaced by 2309 even with unrestricted radii. -/
theorem sharp_radius :
    (∀ q : ℕ, q.Prime → 11 ≤ q → q < 10000000 →
      ∃ k, 1 ≤ k ∧ k ≤ 385 ∧ (q-6*k).Prime ∧ (q+6*k).Prime) ∧
    Nat.Prime 7704409 ∧
    ∀ d : ℕ, 1 ≤ d → (7704409-d).Prime → (7704409+d).Prime → 2310 ≤ d := by
  let M := 10000000
  let K := 2310
  let N := M + K
  let R := 3162
  let L := (List.range (R+1)).filter (fun d => decide (3 ≤ d ∧ d%2 = 1 ∧ (d ≤ 13 ∨ d.gcd 30030 = 1)))
  let B := fun d : ℕ => ((((1 : ℕ) <<< (d*((N/2)/d+1))) - 1) / (((1 : ℕ) <<< d) - 1)) <<< (d+d/2)
  let C := L.foldl (fun w d => w ||| B d) 0
  let A := (((1 : ℕ) <<< (N/2))-1) ^^^ 1
  let P := A ^^^ (A &&& C)
  exact decode 5000000 385 384 P rfl rfl rfl (fun i hi => sieve_correct 10002310 3162 (by decide) (by decide) i hi) certificate

/-- Above the cube-root cutoff a composite survivor has exactly one divisor
    between the cutoff and its square root, even for a prime square. -/
theorem one_charge {z n : ℕ} (hz : 1 ≤ z) (hn : 2 ≤ n) (hsmall : n < (z+1)^3)
    (hrough : z < n.minFac) :
    ((Icc (z+1) n.sqrt).filter (fun d => d ∣ n)).card = if n.Prime then 0 else 1 := by
  by_cases hp : n.Prime
  · rw [if_pos hp, card_eq_zero]
    apply eq_empty_of_forall_notMem
    intro d hd
    obtain ⟨hl, hv⟩ := mem_filter.mp hd
    obtain ⟨h1, h2⟩ := mem_Icc.mp hl
    have := Nat.le_sqrt.mp h2
    rcases hp.eq_one_or_self_of_dvd d hv with h|h
    · omega
    · subst d; nlinarith
  rw [if_neg hp, card_eq_one]
  let p := n.minFac
  have pp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ n := Nat.minFac_dvd _
  have ps : p*p ≤ n := by simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) hp
  have hs : z+1 ≤ p := hrough
  refine ⟨p, ?_⟩
  ext d
  rw [mem_singleton, mem_filter, mem_Icc]
  constructor
  · rintro ⟨⟨hl, hu⟩, hd⟩
    have hds := Nat.le_sqrt.mp hu
    have hdp : d.Prime := by
      by_contra hc
      have h := Nat.minFac_sq_le_self (by omega : 0 < d) hc
      have he : p ≤ d.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : d ≠ 1)).two_le
          (dvd_trans (Nat.minFac_dvd _) hd)
      have hd2 : (z+1)^2 ≤ d := (Nat.pow_le_pow_left (hs.trans he) 2).trans h
      have hb := Nat.mul_le_mul hd2 hl
      rw [pow_succ] at hsmall
      exact (not_lt_of_ge (hb.trans hds)) hsmall
    obtain ⟨r, hr⟩ := pd
    have hpr : p ≤ r := Nat.le_of_mul_le_mul_left (by rwa [← hr]) pp.pos
    have hrp : r.Prime := by
      by_contra hc
      have h := Nat.minFac_sq_le_self (by omega : 0 < r) hc
      have he : p ≤ r.minFac :=
        Nat.minFac_le_of_dvd (Nat.minFac_prime (by omega : r ≠ 1)).two_le
          (dvd_trans (Nat.minFac_dvd _) ⟨p, by rw [Nat.mul_comm]; exact hr⟩)
      have hr2 := (Nat.pow_le_pow_left (hs.trans he) 2).trans h
      rw [pow_succ', hr] at hsmall
      exact (not_lt_of_ge (Nat.mul_le_mul hs hr2)) hsmall
    rw [hr, hdp.dvd_mul] at hd
    rcases hd with hd|hd
    · exact (pp.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)
    · have eq := (hrp.eq_one_or_self_of_dvd _ hd).resolve_left (by omega)
      rw [eq, hr] at hds
      exact eq.trans (le_antisymm (Nat.le_of_mul_le_mul_right hds hrp.pos) hpr)
  · rintro rfl
    exact ⟨⟨hs, Nat.le_sqrt.mpr ps⟩, pd⟩

/-- Correlation lower bound for two translates of the rough numbers. -/
def H1 : Prop :=
  ∀ q : ℕ, q.Prime → 10000000 ≤ q →
    let z := Nat.nthRoot 3 (2*q)
    let T := Icc 1 (q-2)
    let L := T.filter (fun d => z < (q-d).minFac)
    let R := T.filter (fun d => z < (q+d).minFac)
    let S := L ∩ R
    6 * L.card * R.card ≤ 5 * q * S.card

/-- Upper bound on the first moment of medium divisors among joint survivors. -/
def H2 : Prop :=
  ∀ q : ℕ, q.Prime → 10000000 ≤ q →
    let z := Nat.nthRoot 3 (2*q)
    let T := Icc 1 (q-2)
    let L := T.filter (fun d => z < (q-d).minFac)
    let R := T.filter (fun d => z < (q+d).minFac)
    let S := L ∩ R
    let B := fun n : ℕ => ((Icc (z+1) n.sqrt).filter (fun a => a ∣ n)).card
    5 * q * (∑ d ∈ S, (B (q-d) + B (q+d))) < 6 * L.card * R.card

theorem main : H1 → H2 → OMA.R_oeis_a072296_R1.H2 := by
  intro lower upper q hq h5
  by_cases h11 : q < 11
  · have cases : q = 5 ∨ q = 7 := by interval_cases q <;> norm_num at *
    rcases cases with rfl|rfl
    · exact ⟨3, 7, by norm_num, by norm_num, by decide, by decide⟩
    · exact ⟨3, 11, by norm_num, by norm_num, by decide, by decide⟩
  by_cases hsmall : q < 10000000
  · obtain ⟨k, hk, _, h₁, h₂⟩ := sharp_radius.1 q hq (by omega) hsmall
    have := h₁.two_le
    exact ⟨q-6*k, q+6*k, h₁, h₂, by omega, by omega⟩
  have hbig := Nat.le_of_not_lt hsmall
  let z := Nat.nthRoot 3 (2*q)
  let T := Icc 1 (q-2)
  let L := T.filter (fun d => z < (q-d).minFac)
  let R := T.filter (fun d => z < (q+d).minFac)
  let S := L ∩ R
  let B := fun n : ℕ => ((Icc (z+1) n.sqrt).filter (fun a => a ∣ n)).card
  have hz : 1 ≤ z := (Nat.le_nthRoot_iff (by decide : 3 ≠ 0)).mpr (by norm_num; omega)
  have hc : 2*q < (z+1)^3 :=
    (Nat.nthRoot_lt_iff (by decide : 3 ≠ 0)).mp (Nat.lt_succ_self z)
  have hbound : 5*q*(∑ d ∈ S, (B (q-d) + B (q+d))) < 5*q*S.card :=
    lt_of_lt_of_le (upper q hq hbig) (lower q hq hbig)
  by_contra hn
  apply (not_le_of_gt hbound)
  apply Nat.mul_le_mul_left
  calc
    S.card = ∑ _d ∈ S, (1 : ℕ) := by simp
    _ ≤ _ := ?_
  apply Finset.sum_le_sum
  intro d hd
  obtain ⟨hl, hr⟩ := mem_inter.mp hd
  obtain ⟨ht, ha⟩ := mem_filter.mp hl
  obtain ⟨_, hb⟩ := mem_filter.mp hr
  obtain ⟨hlo, hhi⟩ := mem_Icc.mp ht
  dsimp only [B]
  rw [one_charge hz (by omega) (by omega) ha, one_charge hz (by omega) (by omega) hb]
  split_ifs with h₁ h₂ h₂
  · exact (hn ⟨q-d, q+d, h₁, h₂, by omega, by omega⟩).elim
  all_goals omega

end OMA.R_oeis_a072296_R1_H2_R2
