import OMAReductions.R_oeis_a379654_R1

-- Credit: @Falcury. For each n the packed witness selects an index and, when needed,
-- a Lucas primitive root. Each common product groups candidates coprime to one
-- block of trial divisors. Signed coefficients are certified by a single Euler-product
-- congruence modulo B^87, with B larger than the possible coefficient error.

namespace TauRadix
open Polynomial
noncomputable def partialProduct (n : ℕ) : ℤ[X] :=
  X * ∏ k ∈ Finset.range n, (1-X^(k+1))^24

private theorem next (n : ℕ) : partialProduct (n+1) =
    partialProduct n * (1-(X : ℤ[X])^(n+1))^24 := by
  simp [partialProduct,Finset.prod_range_succ,mul_assoc]

private theorem factor_bound (P : ℤ[X]) (k t : ℕ) (u : ℤ)
    (hu : 0 ≤ u) (h : ∀ j, |P.coeff j| ≤ u) (j : ℕ) :
    |(P*(1-X^k)^t).coeff j| ≤ 2^t*u := by
  induction t generalizing j with
  | zero => simpa using h j
  | succ t ih =>
    rw [pow_succ,← mul_assoc,mul_sub,mul_one,coeff_sub,coeff_mul_X_pow']
    have h1 := ih j
    have h2 := ih (j-k)
    have hpos : 0 ≤ (2:ℤ)^t*u := by positivity
    calc
      _ ≤ |(P*(1-X^k)^t).coeff j| + |if k ≤ j then (P*(1-X^k)^t).coeff (j-k) else 0| :=
        abs_sub _ _
      _ ≤ 2^t*u + 2^t*u := add_le_add h1 (by split_ifs <;> simp_all)
      _ = 2^(t+1)*u := by ring

private theorem bound (n j : ℕ) : |(partialProduct n).coeff j| ≤ (2:ℤ)^(24*n) := by
  induction n generalizing j with
  | zero => simp [partialProduct,coeff_X]; split_ifs <;> norm_num
  | succ n ih =>
    rw [next]
    have hb := factor_bound (partialProduct n) (n+1) 24 (2^(24*n)) (by positivity) ih j
    calc _ ≤ (2:ℤ)^24 * 2^(24*n) := hb
         _ = 2^(24*(n+1)) := by rw [Nat.mul_succ,pow_add,mul_comm]

private theorem below_factor (P : ℤ[X]) (k t j : ℕ) (hj : j < k) :
    (P*(1-X^k)^t).coeff j = P.coeff j := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,← mul_assoc,mul_sub,mul_one,coeff_sub,coeff_mul_X_pow',if_neg (by omega),sub_zero,ih]

private theorem stable (k m : ℕ) : (partialProduct (k+m)).coeff k = (partialProduct k).coeff k := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.add_succ,next,below_factor _ _ _ _ (by omega),ih]

/-- A multiple of B^m has zero low coefficient digits when the individual
polynomial coefficients have absolute value strictly below B. -/
private theorem low_digits {B : ℤ} (hB : 0 < B) (m : ℕ) (P : ℤ[X])
    (he : B^m ∣ P.eval B) (hb : ∀ j < m, |P.coeff j| < B) :
    ∀ j < m, P.coeff j = 0 := by
  induction m generalizing P with
  | zero => simp
  | succ m ih =>
    have decomp : B*(P.divX.eval B) + P.coeff 0 = P.eval B := by
      simpa using congrArg (fun Q : ℤ[X] => Q.eval B) (X_mul_divX_add P)
    have hd : B ∣ P.eval B := (dvd_pow_self B (by omega : m+1 ≠ 0)).trans he
    have hc : B ∣ P.coeff 0 := by
      rw [← decomp] at hd
      exact (dvd_add_right (dvd_mul_right B _)).mp hd
    have h0 : P.coeff 0 = 0 := by
      apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hc
      have hh := hb 0 (by omega)
      exact_mod_cast (show ((P.coeff 0).natAbs : ℤ) < (B.natAbs : ℤ) by simpa [abs_of_pos hB] using hh)
    rw [h0,add_zero] at decomp
    have he' : B^m ∣ P.divX.eval B := by
      rw [← decomp,pow_succ'] at he
      exact (mul_dvd_mul_iff_left (ne_of_gt hB)).mp he
    intro j hj
    cases j with
    | zero => exact h0
    | succ j =>
      have hz := ih P.divX he' (fun i hi => by rw [coeff_divX]; exact hb (i+1) (by omega)) j (by omega)
      simpa only [coeff_divX] using hz


def values : Array ℤ := #[0,1,-24,252,-1472,4830,-6048,-16744,84480,-113643,-115920,534612,-370944,-577738,401856,1217160,987136,-6905934,2727432,10661420,-7109760,-4219488,-12830688,18643272,21288960,-25499225,13865712,-73279080,24647168,128406630,-29211840,-52843168,-196706304,134722224,165742416,-80873520,167282496,-182213314,-255874080,-145589976,408038400,308120442,101267712,-17125708,-786948864,-548895690,-447438528,2687348496,248758272,-1696965207,611981400,-1740295368,850430336,-1596055698,1758697920,2582175960,-1414533120,2686677840,-3081759120,-5189203740,-1791659520,6956478662,1268236032,1902838392,2699296768,-2790474540,-3233333376,-15481826884,10165534848,4698104544,1940964480,9791485272,-9600560640,1463791322,4373119536,-6425804700,-15693610240,-8951543328,3494159424,38116845680,4767866880,1665188361,-7394890608,-29335099668,6211086336,-33355661220,411016992]
private def radix : ℤ := 2^2066
private def modulus : ℤ := radix^87

private def residue : ℕ → ℤ
  | 0 => radix % modulus
  | n+1 => (residue n * ((1-radix^(n+1))^24 % modulus)) % modulus

private theorem residue_correct (n : ℕ) :
    (partialProduct n).eval radix % modulus = residue n := by
  induction n with
  | zero => simp [partialProduct,residue]
  | succ n ih =>
    rw [next,eval_mul,eval_pow,eval_sub,eval_one,eval_pow,eval_X]
    rw [Int.mul_emod,ih,residue]

private noncomputable def targetPoly : ℤ[X] :=
  ∑ j ∈ Finset.range 87, monomial j (values[j]!)

private theorem target_coeff (j : ℕ) (hj : j < 87) : targetPoly.coeff j = values[j]! := by
  simp [targetPoly,Polynomial.finsetSum_coeff,Polynomial.coeff_monomial,Finset.mem_range.mpr hj]

private def valueAt : ℤ := ∑ j ∈ Finset.range 87, values[j]! * radix^j

private theorem eval_target : targetPoly.eval radix = valueAt := by
  simp [targetPoly,valueAt,Polynomial.eval_finsetSum,Polynomial.eval_monomial]

private theorem table_small : ∀ i : Fin 87, |values[i.val]!| ≤ (2:ℤ)^56 := by decide +kernel

private theorem congruence : residue 86 = valueAt % modulus := by decide +kernel

private theorem matching (j : ℕ) (hj : j < 87) :
    (partialProduct 86).coeff j = values[j]! := by
  let D := partialProduct 86 - targetPoly
  have he : radix^87 ∣ D.eval radix := by
    change modulus ∣ (partialProduct 86 - targetPoly).eval radix
    rw [eval_sub,eval_target]
    exact Int.modEq_iff_dvd.mp (show valueAt ≡ (partialProduct 86).eval radix [ZMOD modulus] from ((residue_correct 86).trans congruence).symm)
  have hc : ∀ i < 87, |D.coeff i| < radix := by
    intro i hi
    change |(partialProduct 86-targetPoly).coeff i| < radix
    rw [coeff_sub,target_coeff i hi]
    calc
      _ ≤ |(partialProduct 86).coeff i| + |values[i]!| := abs_sub _ _
      _ ≤ (2:ℤ)^(24*86) + 2^56 := add_le_add (bound 86 i) (table_small ⟨i,hi⟩)
      _ < radix := by decide +kernel
  have hz := low_digits (B := radix) (by decide +kernel) 87 D he hc j hj
  simpa [D,coeff_sub,target_coeff j hj,sub_eq_zero] using hz

theorem tau_eq (k : ℕ) (hk : k ≤ 86) : OMA.S_oeis_a379654.tau k = values[k]! := by
  have h := stable k (86-k)
  rw [Nat.add_sub_of_le hk] at h
  change (partialProduct k).coeff k = _
  exact h.symm.trans (matching k (by omega))
end TauRadix

namespace TauLucas
/-- Repeated squaring with modular reductions and a bound on the exponent bit length. -/
def power (p a : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 1
  | f+1, e =>
    if e = 0 then 1 else
      let x := power p a f (e/2)
      if e%2 = 0 then x*x%p else (x*x%p)*a%p

theorem power_correct (p a f e : ℕ) (h : e < 2^f) :
    (power p a f e : ZMod p) = (a : ZMod p)^e := by
  induction f generalizing e with
  | zero =>
    have : e = 0 := by simpa using h
    simp [this,power]
  | succ f ih =>
    rw [pow_succ] at h
    have hh := ih (e/2) (by omega)
    by_cases hz : e = 0
    · simp [power,hz]
    by_cases he : e % 2 = 0
    · simp only [power,if_neg hz,if_pos he,ZMod.natCast_mod,Nat.cast_mul,hh,← pow_add]
      congr 1; omega
    · simp only [power,if_neg hz,if_neg he,ZMod.natCast_mod,Nat.cast_mul,hh,← pow_add,← pow_succ]
      congr 1; omega

def passes (p a f e : ℕ) : Bool := power p a f e % p == 1 % p

theorem passes_iff (p a f e : ℕ) (he : e < 2^f) :
    passes p a f e = true ↔ (a : ZMod p)^e = 1 := by
  rw [← power_correct p a f e he]
  simpa only [passes, beq_iff_eq, Nat.cast_one] using
    (ZMod.natCast_eq_natCast_iff' (power p a f e) 1 p).symm

def coeff : Array ℕ := #[0,1,24,252,1472,4830,6048,16744,84480,113643,115920,534612,370944,577738,401856,1217160,987136,6905934,2727432,10661420,7109760,4219488,12830688,18643272,21288960,25499225,13865712,73279080,24647168,128406630,29211840,52843168,196706304,134722224,165742416,80873520,167282496,182213314,255874080,145589976,408038400,308120442,101267712,17125708,786948864,548895690,447438528,2687348496,248758272,1696965207,611981400,1740295368,850430336,1596055698,1758697920,2582175960,1414533120,2686677840,3081759120,5189203740,1791659520,6956478662,1268236032,1902838392,2699296768,2790474540,3233333376,15481826884,10165534848,4698104544,1940964480,9791485272,9600560640,1463791322,4373119536,6425804700,15693610240,8951543328,3494159424,38116845680,4767866880,1665188361,7394890608,29335099668,6211086336,33355661220,411016992]
def used (k : ℕ) : Bool := Nat.testBit 77371326530648353848426494 k
def coeffFactors : Array (List ℕ) := #[[],[],[2,2,2,3],[2,2,3,3,7],[2,2,2,2,2,2,23],[2,3,5,7,23],[2,2,2,2,2,3,3,3,7],[2,2,2,7,13,23],[2,2,2,2,2,2,2,2,2,3,5,11],[3,3,3,3,23,61],[2,2,2,2,3,3,5,7,23],[2,2,3,13,23,149],[2,2,2,2,2,2,2,2,3,3,7,23],[2,7,29,1423],[2,2,2,2,2,2,3,7,13,23],[2,2,2,3,3,3,5,7,7,23],[2,2,2,2,2,2,2,2,2,2,2,2,241],[2,3,3,7,23,2383],[2,2,2,3,3,3,3,3,23,61],[2,2,5,7,7,11,23,43],[2,2,2,2,2,2,2,3,5,7,23,23],[2,2,2,2,2,3,3,7,7,13,23],[2,2,2,2,2,3,3,13,23,149],[2,2,2,3,617,1259],[2,2,2,2,2,2,2,2,2,2,2,3,3,3,5,7,11],[5,5,79,12911],[2,2,2,2,3,7,29,1423],[2,2,2,3,3,3,3,3,3,5,7,359],[2,2,2,2,2,2,2,2,2,7,13,23,23],[2,3,5,11,389111],[2,2,2,2,2,2,3,3,3,3,5,7,7,23],[2,2,2,2,2,7,7,67,503],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,23,29],[2,2,2,2,3,3,3,7,13,23,149],[2,2,2,2,3,3,3,7,23,2383],[2,2,2,2,3,5,7,7,13,23,23],[2,2,2,2,2,2,3,3,3,3,23,23,61],[2,23,3961159],[2,2,2,2,2,3,5,7,7,11,23,43],[2,2,2,3,3,7,7,29,1423],[2,2,2,2,2,2,2,2,2,2,3,3,5,5,7,11,23],[2,3,7,521,14081],[2,2,2,2,2,2,2,2,3,3,3,7,7,13,23],[2,2,23,186149],[2,2,2,2,2,2,2,2,3,13,23,23,149],[2,3,3,3,3,3,5,7,23,23,61],[2,2,2,2,2,2,3,3,617,1259],[2,2,2,2,3,7,7998061],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,3,3,7,241],[3,7,7,11543981],[2,2,2,3,5,5,79,12911],[2,2,2,3,3,3,3,7,7,23,2383],[2,2,2,2,2,2,2,7,23,29,1423],[2,3,3,3,23,1285069],[2,2,2,2,2,2,3,3,3,3,3,3,3,5,7,359],[2,2,2,3,3,5,7,13,23,23,149],[2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,11,13,23],[2,2,2,2,3,3,5,7,7,7,11,23,43],[2,2,2,2,3,3,5,11,389111],[2,2,3,5,7,29,89,4787],[2,2,2,2,2,2,2,2,2,3,3,3,5,7,7,23,23],[2,7,23,59,366169],[2,2,2,2,2,2,2,2,3,7,7,67,503],[2,2,2,3,3,3,3,7,13,23,23,61],[2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,2,7,1471],[2,2,3,5,7,7,23,29,1423],[2,2,2,2,2,2,2,3,3,3,3,7,13,23,149],[2,2,23,47,3580441],[2,2,2,2,2,2,2,3,3,7,23,23,2383],[2,2,2,2,2,3,3,3,7,617,1259],[2,2,2,2,2,2,2,3,3,5,7,7,13,23,23],[2,2,2,3,3,61,2229391],[2,2,2,2,2,2,2,2,2,3,3,3,3,3,5,11,23,61],[2,7,104556523],[2,2,2,2,3,23,3961159],[2,2,3,3,5,5,7,79,12911],[2,2,2,2,2,2,2,2,5,7,7,11,23,23,43],[2,2,2,2,2,3,7,13,13,23,23,149],[2,2,2,2,2,2,3,3,3,7,7,29,1423],[2,2,2,2,5,23,1721,12037],[2,2,2,2,2,2,2,2,2,2,2,2,2,3,5,7,23,241],[3,3,3,3,3,3,3,3,253801],[2,2,2,2,3,3,7,521,14081],[2,2,3,7,23,283,53653],[2,2,2,2,2,2,2,2,2,2,2,3,3,7,7,13,23,23],[2,2,3,3,3,5,7,7,23,23,2383],[2,2,2,2,2,3,23,186149]]
private def scan (p : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
    if Nat.blt p (d*d) then true
    else if Nat.beq (p % d) 0 then false else scan p fuel (d+1)

private theorem scan_spec (p fuel d : ℕ) : scan p fuel d = true ↔
    ∀ m, d ≤ m → m < d + fuel → m*m ≤ p → ¬ m ∣ p := by
  induction fuel generalizing d with
  | zero => simp [scan]; omega
  | succ fuel ih =>
    simp only [scan, Nat.blt_eq, Nat.beq_eq]
    by_cases h : p < d*d
    · simp only [if_pos h, true_iff]
      intro m hdm _ hm
      have := Nat.mul_le_mul hdm hdm
      omega
    · simp only [if_neg h]
      by_cases hd : p % d = 0
      · simp only [if_pos hd, Bool.false_eq_true, false_iff]
        intro hall
        exact hall d le_rfl (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hd)
      · rw [if_neg hd, ih]
        constructor
        · intro tail m hm hb hsq
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact fun hz => hd (Nat.mod_eq_zero_of_dvd hz)
          · exact tail m hlt (by omega) hsq
        · intro hall m hm hb hsq
          exact hall m (by omega) (by omega) hsq

private def trialPrime (p : ℕ) : Bool := Nat.ble 2 p && scan p p 2

private theorem trialPrime_spec (p : ℕ) : trialPrime p = true ↔ p.Prime := by
  rw [trialPrime, Bool.and_eq_true, Nat.ble_eq, scan_spec, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hp,h⟩
    refine ⟨hp, fun m hm hroot => h m hm ?_ (Nat.le_sqrt.mp hroot)⟩
    have := Nat.sqrt_le_self p
    omega
  · rintro ⟨hp,h⟩
    exact ⟨hp, fun m hm _ hsq => h m hm (Nat.le_sqrt.mpr hsq)⟩


private def factorsPass (k : ℕ) := !used k ||
  (Nat.beq coeffFactors[k]!.prod coeff[k]! && coeffFactors[k]!.all trialPrime)
set_option maxRecDepth 8192 in
private theorem recorded_factors : (List.range 87).all factorsPass = true := by decide +kernel
private theorem coeffFactors_ok (k : Fin 87) (h : used k.val = true) :
    coeffFactors[k.val]!.prod = coeff[k.val]! ∧ ∀ q ∈ coeffFactors[k.val]!, q.Prime := by
  have hh := List.all_eq_true.mp recorded_factors k.val (List.mem_range.mpr k.isLt)
  simpa only [factorsPass,h,Bool.not_true,Bool.false_or,Bool.and_eq_true,Nat.beq_eq,
    List.all_eq_true,trialPrime_spec] using hh

/-- Product exponents are checked once for each prime divisor of either term. -/
def lucasTest (n encoded : ℕ) : Bool :=
  let k := encoded % 128
  let root := encoded / 128
  let p := coeff[k]! * n + 1
  let noShortOrder := fun q => !(passes p root 48 ((p-1)/q))
  decide (used k = true ∧ 0 < k ∧ k ≤ 86 ∧ k ≤ n ∧ p-1 < 2^48) &&
    passes p root 48 (p-1) && (coeffFactors[k]!.eraseDups).all noShortOrder &&
    n.primeFactorsList.eraseDups.all noShortOrder

def HasWitness (n : ℕ) : Prop :=
  ∃ k : ℕ, 0 < k ∧ k ≤ n ∧ k ≤ 86 ∧ (coeff[k]! * n + 1).Prime

private theorem lucas_sound (n encoded : ℕ) (h : lucasTest n encoded = true) : HasWitness n := by
  let k := encoded % 128
  let root := encoded / 128
  let p := coeff[k]! * n + 1
  change (((decide (used k = true ∧ 0 < k ∧ k ≤ 86 ∧ k ≤ n ∧ p-1 < 2^48) && passes p root 48 (p-1))
    && (coeffFactors[k]!.eraseDups).all (fun q => !passes p root 48 ((p-1)/q))) &&
    n.primeFactorsList.eraseDups.all (fun q => !passes p root 48 ((p-1)/q))) = true at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true'] at h
  obtain ⟨⟨⟨⟨hused,hk,hb,hn,hp⟩,hroot⟩,hcoeff⟩,hnat⟩ := h
  refine ⟨k,hk,hn,hb,lucas_primality p (root : ZMod p) ((passes_iff _ _ _ _ hp).mp hroot) ?_⟩
  intro q hq hd he
  have good := (passes_iff p root 48 _ (lt_of_le_of_lt (Nat.div_le_self _ _) hp)).mpr he
  have hd' : q ∣ coeff[k]! * n := by simpa [p] using hd
  rcases hq.dvd_mul.mp hd' with hc | hnum
  · have hf := coeffFactors_ok (⟨k,by omega⟩ : Fin 87) hused
    have hm := mem_list_primes_of_dvd_prod hq.prime (fun q h => (hf.2 q h).prime) (hf.1 ▸ hc)
    have := hcoeff q (by simpa using hm)
    simp_all
  · have hm := (Nat.mem_primeFactorsList_iff_dvd (by omega : n ≠ 0) hq).mpr hnum
    have := hnat q (by simpa using hm)
    simp_all


def intervalProduct (start : ℕ) : ℕ → ℕ
  | 0 => start
  | d+1 => intervalProduct start d * intervalProduct (start+2^d) d
termination_by structural n => n

theorem divides_interval (d start x : ℕ) (hl : start ≤ x) (hu : x < start + 2^d) :
    x ∣ intervalProduct start d := by
  induction d generalizing start with
  | zero =>
    simp only [pow_zero] at hu
    have := (by omega : x = start)
    simp [intervalProduct,this]
  | succ d ih =>
    rw [intervalProduct]
    rw [pow_succ] at hu
    by_cases h : x < start+2^d
    · exact dvd_mul_of_dvd_left (ih start hl h) _
    · exact dvd_mul_of_dvd_right (ih (start+2^d) (by omega) (by omega)) _

theorem prime_of_group {p modulus inverse depth : ℕ}
    (h2 : 2 ≤ p) (hmax : p < (2^depth+1)^2) (hd : p ∣ modulus)
    (hcert : (intervalProduct 1 depth * inverse) % modulus = 1 % modulus) : p.Prime := by
  rw [Nat.prime_def_le_sqrt]
  refine ⟨h2, fun q hq hroot hdiv => ?_⟩
  have hh := Nat.le_sqrt.mp hroot
  have hsmall : q < 1+2^depth := by
    by_contra! h
    have hh' : (2^depth+1)^2 ≤ q*q := by
      rw [pow_two]
      exact Nat.mul_le_mul (by omega) (by omega)
    omega
  have hqf := divides_interval depth 1 q (by omega) hsmall
  have hcong : intervalProduct 1 depth * inverse ≡ 1 [MOD modulus] := hcert
  have hone := (hcong.dvd_iff (hdiv.trans hd)).mp (dvd_mul_of_dvd_left hqf _)
  have := Nat.dvd_one.mp hone
  omega

private def common1 : ℕ := 0x3
private def inverse1 : ℕ := 0x2
private theorem commonCert1 : (intervalProduct 1 1 * inverse1) % common1 = 1 % common1 := by decide +kernel
private def common2 : ℕ := 0x138d
private def inverse2 : ℕ := 0x8f6
private theorem commonCert2 : (intervalProduct 1 2 * inverse2) % common2 = 1 % common2 := by decide +kernel
private def common4 : ℕ := 0x1007d4d61941ec26a0576f18e5ec6f88c0ea95d2a3074bbfbf4a794d279feb4a3a81fdee5793e3045
private def inverse4 : ℕ := 0x5efbfb8feee542edad183cc7d61d9985f9f96b028c74c07e7b2ddba34136ff7db03d7f28678ac729
private theorem commonCert4 : (intervalProduct 1 4 * inverse4) % common4 = 1 % common4 := by decide +kernel
private def common8 : ℕ := 0x6405d6cbb95da93d37bcf23f978d3934649e15c5ec4c4a54bbb5a86b35397d40478266b94b7a58ae6ca4d29e6a36dad905e6675ce693bc85ffdc18d760ddd8d12a6f49611fb190dccedfe4cc6a7f0095871510407d198d95ecb30953b9899c973b234eb6880e298a48991d406103fd0f4d76a9864b19ee2644863183c02e90b2275f377a7eb3e75cf27fcc6b2a02b83905ce40274c4b82339f05d921b6a9e6095eeedfae6f4b7cf4c7d4c59d88a673d4c7aaac5bf95cb26b23db297f5e5090fd63e72c2e0c6a34fcfc5001fa420eabbdd7efdd16076faf6b8dad68a19b164d5b537792e7ee771193063771f5eb14022df3d2e806443a2fde227d0fa43b5ade5fd5c44a450264b18ba1b2b75d5d94b5f58cd7f1382d6cb2b11d9af47182b72bcb87114f1210cd355688075c68f76abd2b0f095677266d9e842caed796c03619df09cd7ef6745c0fcaf3e7299954313ae4b1ca9c56df31b12ac770146e4a13241b2a8547f2a2780a0ed5f2fdd0f44ac5ed9cf970d4a98947c3eacc0e322a1f07f4e15438c35323322fd962208f8479c41fda6762e1acb3baa1836ab1ed6dbf96859d1163931f012279a18c3983a24a523d4d440d7a20bf40bf99f04357291606b221c209dcc0397941d2adf1de85ba164516b98630e652cb52017a9bad5b321cb98d6fd87a9d0a634161292680ad8164d3f9d0c5be479355ddd749bb706c481602318a96024518c6602f20f2dbe46b96754158b5fa486b6961a1437b17e95930cc7c62f378692ffe1548566a420d70b519f36433095fc33469ca5726b34210d0380d228aec80a71f2a5c4dda6dff1ef73b3acf6e41a9f0a2fb602c304336401c181d7ef8bf881d951a9e63a0f5c418ce0e930bcb703c73b0c9abd3dcd3860824b14dc3ccdff5d9ff5f66131e56799699431bfc976af3152340e5ff5ef1e6b041c8942c8068ac8965cd6b3e158cf78b3930d7aa4e63bcce046b6a8e27e8fdbdba01e3f27b0b6557ffbae862eebab9b2044458497e510e665e1080f1803b09409b4d97ce6d95eabd7b2d19cb0e012beec6daa6a3bded0a5db301475fd239cfdc2f0a359e875509fcf897f4566f559623e98aa66702e4b1b9f3c1112db2f681deb9c09545456a7a5c5460975e1de5f882ad91f60d11b4deef61aeef84919318c33ad62546e844e966cc11bd22ed56af65386d06b9efa356bf5b354429ac75aa573a4eea32d3f9b93791b4ee47579210aab1548b3028dcd3e2f28cf1f8507078c77868eeecada70f1097f831ce4bc6f15542a06f632e16cbd6cbed749b17086f56fb485203c14333f47d4d0d97cd8171aafe4532bf8a676caf5eb75cbc72944ce50726a06734ad9563ac0d4d8a029a3924424f44ad233e49c3683c7b7768752bc6b27fd8f93212c0807c8d0c979d70e5d33f20f704895beab2ae92d117722e8e6849db765242475a133c7298443ec55e9826f6d11fe4e32856f36652e8345bb8ef44aec8fe2d1691eb2388d55b01fdacd44dffd632f2bf4a1c4c45734788d735b94a4ec78da0070a578702cba138caa74de5e3dcabb6ec3858663d528384c70cd0aebd5dc31f346f2eb67058156855dd3c4881508e5516a941bd98d08d1dfd5286bd864970788f085b7051fae6a599ef08ab8f16107833b46e1602d8e8a4ff1b819dbde4673fe194342b135c90d4af4d2b5a31128c69aef6481dc22a4fa4ba8566327acba967b3f8ef8237fa0a94e1dfad076b67377a4e7bcd5212fd10af920e3abeedc32620a92847a229209aa87d4e567ec4c9a42cfb0a0482e8d0918470f3fd1c5f95c39d5d73c291a6e747c95fcbc9d01035b587670770c06d48d600138d47123231747d972bfad46bd25014efb1db008c7d7e03f709681e0d76f3c180952b6a06758191770e468400059de4c36efe74ce89b13c2a128a004abcd77ae1e7eb9b89889c9d764c53fa8e2ab226094b9ef3d3865f3c7ab0376279df186f2447167f5f54c2b4b40618b622a5e4d73d81b625c344a1a03d37b00c2d01c19de74148330ac03838692a06fdb5294fa71f76677783d960e50b4ab909e5889205fe7e534ca47f37eb6e56c336068b47fe49847932f2f871f94bccb68622025a2f90eff4bdb3381ff125640849e7a2bfaa6b1aeebfccc305a663508ffd3afa70b8fcedc88b9ff2a18c47d174793f4bb4dbaeb73bf1e209ba7d3d4f51cde9fdec4b48743a99f3495b2c43a66051818f846d7f4c73334f6b85626042759c02357df79cf6b1b395c5ea32e9db690e0997b4626520bad121684fb9c6eb0e2eefa4ecb8ee9f96a864b7e7850f883a4ef65608edfd84332dfe33e725dd63f4f7230c928aed01c9aeb98e96da90a85305346d012354a2c1d1c06f8422d0de223416c670dc06db9b1211bd780520e6050642e9cccb2aae871798150625d4c836ade5b6b1e0eaaf4ccd98405840bc8047420ebf86b77a6f2915bf556029de2629ed972bf5f4800606c14c594e6f06654c5fc48ae5e9c470e02d98c24300c77e8d55ba692b711d7d1f278a2632e74cee7f4e8eb6a28e46409136e5ce266b409f685efe80c4ceefcbf47bf6201ae1f7a66cf1ffbfa512d3ffd7b1adbb18df437493152921010184b55f822e6027331e2b8f97f718337874f4caf0bb025530114edda74da9d2996d44868ec6f3a923ceb681ffdeaf1823c0144155564c56b23e27ac65fc1e82113f59d1f358b3395f47108abecc885379b373017a97f011eef091536aa3f22f32b872025a72dd84528ab4591253e0df41771a7242aadb8c17af14f3b1d19c641d8e194e41789a612ced9a107dd1cf18aca70678a67447189de9172892ffdce500223d79b68830225caab0c227c8a2205e1a874292480fae8ee610d3992717fca6ab7560d50a281cd29c47b3789d8b8265d03e7ca14441b1d25ee1e1604b9288f0b7dc3494ddcd793070327e7da3c8ec4450a12393988afc96d426c8692afc5903696d251fe48424834f9e120172a23cc8a7d8e9790dbaa81b1c245224c258f2c663e3d78f0d99c5ecc8cecba48ef6b27e09f568fc18e1890cf9de730465185fb0d0cc33ecd681eec737259de26a6348076f4cc9c6b6552e23d960e92e53db53749636f18942e7676b024122a46221bf4ab66d136e29962e91a474afd8d52ac61870e4bb8b0b3c218f3428ed2b4d1a49d3670fc4f407cb857198701d2f7622f680981e49b82c0fd9eea7b91020ecfb64c9014a06b8d59bca66ec4b8448472f6e6e9860eed76b4a57f37e094cad168d3eb4e8d271c622418d73bf2f366be2e6ab3cd327425f6448019bf22714fd29c12f5d05af433ade00cebc0a9ac35687d91b43e2b3e825264347c4045e3793981df7c4dac7ef0b79613a3e3485943ca375e03b07999ec3268b881dfcdf6730328227c1b2601d01524106748a2560fc40e7c42528b2611c2c54a91614b4fb2f0ba35884986d21450c2c56d50bf7f0689affb4e5864751ba74ed76b375e942120a2b52af9d1287dfe5a034de9f4bf1268eef1304452b252609866dc4c6f0ef2f0360f8904592cd3aa042ba24a8447627eebd350778160c805a501a9a47f97aa3ccac12dfd9e6e558cbab883d1dec33783dea311848b69f47b111ff91ea15de809220599909ce79226329a43784a5dd81afd208819b9120f6ebfc0731d54b93af7a94b2b5b718885e9d81735666e6b1d837f1a357e2e1c4ffd9586720d3255d1ceead7082fc8f4fa151d6eaa5d352151e737463e479eeaa5458c069c5d06cdaaeff5598aad2cdc6af83e04443d8567cdae5aa5373c8d6a69d0e200ca53a5362d06f2a70a9098b24d6ea2d449e13c6b7a3b4a78779d93e6068948d7949cbd252aa78221249d5d1bdebd20ac3723dd059fb00291272f0b23730bb67dfb5d24c0fc2a450669ea22e0fe19400f1acabe8ea636005cc86bc40e7ae0d846fff549cf18ff2a7b7736071073aee9db9d00c80ff089a9e7d42b2bdfb1bcc08884ec7bc3223463031e349324dd62855206aa2d79ebd49b23a8c9d072601ad6d041b9f654b084d0f5917589027f6116790e6fa48c6a5
private def inverse8 : ℕ := 0x5686f6490039fe11cbc919c510a7bf7bd7c6b2f85125e4818524409788549431854605517f3e0a3c7281afe9376233ce478dd34a752a844bcda26fcee8a5264e92614b95bbc64a4c5868af296bfe0acbcb2f90fb9e636c0cff7d82356cc5791edb9e260ea632474dc2771646cf59d8d27e6b3917dcb941e493e803534c85d9d7f2b1bd4c76ed9546d1333762c5af94ef34e3551dc7873a382e389c286f4dd906c0d28a70c3522b5ca6df9896450095759b057b8e12ba0d8bac9a64cabc4e4770d61d901828f45540109d44ccde21dc160eee5260fb79d1a2be4dbdc3edb7988838d9e6a5ebfc935e24c09a388529d34c62015834b7ba378e2ed4f38af60d571e142c69b4db74c5cc35990974b154b721a389634e738c52c7be68bb8237e2aaf12657bfef80b4e9ecb65f4412a90dca74c0fcfeaac0376fa952fc9b48c511876372fea2d50bafa8af6682a8b0fa6cd9d46736c8832ae991e426f00ece2e04b49b6666efb4f0c7d2dc275f532cc3d80677b69db44d47f9523ac1faa67810b30d726ea5d09ab735614c51cf765ac982a4e7cf4c463561d979a620c2fea85426dad7568a6799c25d88d32e219b3adfa5142aa67b07b6d14909da96872e7f4b3098a4e43f676f933eb91ae6a522d1c72cbae614300eee3d9fa7e7af5e9d5deae6b32aa3d8ab570d1872ff1e0c2feaccd394e89432fdd8d486d6a7702f5e76d93aeb99f6327d856fcddb09e2f7fcc5a344f199cf8a5cbf86a7cbd82e0067c89992801086d217f24b1531f0953b4458c54c61f440b0bf6ba7c05ca2f7c1ebcafb2adee457748b6300dfa369e22057ddf41c99fead2a4ce8aeae63796604d30fd0b21db5188702b52257506c3bf5a6a187677c43f1283be67dc6f9908f9370fe97f9fafcbfd89bc999c5a3d3eb8f639b7dd72d96c850721f48fc8f90993bd7dd813632d3bf3fd2801faa4ae9aac9e81a8d92598176ad1a40f3defce08941d10cc8f95785c952866e2063536f8ab207c0c9072f604f7750a11ab6e9086b9a0e9acb3a22a97e8aa152d921fe945917dc57eb8daba5b62615678de7799c7b4406251af8c21e408462bd4b836efef71cd7ca13a79f611273498654e661491edbce15095d803ab78090a7d5fcf618f04d7032555af022646c1c9982277ef250f0ded7d8630ecbc04407fc3c2c117aaab7b2c8381a13d180b8e0f374561df750de987dedf9be5d63540a2ce657f09e6b89d6b95445660947c0d4c89cacb6db9f8dd84a5a69c4e8f46168c4fa9f051cbd990c1eb3542bebfc8d71e52594f50458253617af123f7fd8aa24847d5a044329556a21d141062667a4b86145b689033ac926a31ebfb7148be47c143ea80ec0c07f1756cf2cec1ab5669d4e3e8268cb8fe6908756dce51c321f8f763e6a7e2c89a0d143986994f9e5be0bddc3e434812724dacfc409020a928f018c1d02c152bf3a807f2877c1cfda609f749c103ab53b2336dbd2002cc378cd7d21ad32d86b3e3358b0640991d118512c31c13dc15149d2e560cc850953c5991cf3357524e6beef5edfd1add192f46423cdf0fec46189a5e143bde2254e97eb21b1bb5e129e374483bf5ea170795b6cd0917e4bac196f08e0445e35f3b8d92dc7ec9e6465aedf46cd8c308df5f565c142a4a51ed75333d1754d04aa62fbb98f00f49f8d1e85f8a8b8efe189921dec298433fda77337c84fb03bfad37f513ec22608e119cda9766d09189ba0fd9b0b19879daee47288bd7657b4365a5131626f0e56160c02fd4d6810f0c95447d13c2e463848c87027247aea7d8be58ed1df0c292b5ff96ec1065b572ef766d30e5e1d6960f12637c26551f27fafa536256c07df563d9def3f67c0e0a0b1d9f429c5ba3658d0a6c028eca6bb6c9e0ee33c96e897a4db59eef08a9aa4547d0321059a1d72545693ed7ec551f3ffe1e77bf2c7afc632f837d998231bdb26884684a86fe0e949442c8456cdb675a6db962085d5de871811f33b0b45146b6ca56d2a7a61ca2400ca2caed903117771a2424f40f7c006f40a477c58db0dcf5936e621fa98f963a97e8ad89f8072ce6d2bc69c2cfb3fdfbb23eaf8c0a18d5525a0eb4af02056f049631ffafce7a39cae27ce3e8aaa8e9f128eb64f1d14550acebdc20b11805944b3870bf0be7c41fe3ded2142136948b044e206903132f534c180d11a47260b91dc22a4f073a4f8a60be529bb6884f3e0030181f1c99ef390488fcc697050849c5d5bcad8cd9d92863009cbd7096e0e2195d38184bc48fe77d048d9532899ccc00099d318310a59e1aad9478bab194be83e6282a1890743769e789200a6ffb0302404866592cb2cd7bad68b5f2360da2ddbd887b11c549c3ea968fcda76c411b035dca29bcd8afbe4d5ff7cf10c8d15ff4b5a93176fb2c1e2dca1f7fb5b64f85eef60cc79ab2f7053c002ef743b97ad584a504c04dbdf5ea1f685477fc2d77ab2d6922d95199b3b7ded1e408afa1cefe27a2dec1a3bf265d982416cc79b37addbde6590fede6ee5b5a72656c662893bba42489b640081d562de4476dbe7af9d62b646dd40f7931596fb9ad85144d0fa7b874f4579db84eeaafb19698d552b17083ada4273b0bb8c40ae7a276e03e8a745ed5fbbb20cea3e90ddde4e59c1b5f2f48197e8be69176d5df53902819a62ba2451ee6a597d5fa140795cb790fd4be94857d35790eb6852c23f5336b1048657738ddd59844e6a823642729dda5ed43c40eefe20edae516303bc90152246a4dc02b9d7a628a92e199d3a1e1cb449b4a017a9e7307a28cd8ecb5590e2f5838cc67b1eadab577c88a597f122b3c19ea3906941dbd671bff8503f802c2652fe5bdf12b2eaa44008ff0b7a46111a76d80b41f4ee1d549ca0d9d1c5901d2f5ae6a57d1b80bd21e0f640ad5bf756ad58aa681282b3df6f906706d126433fef36aa369dcf59df53f8ebc60b6c329d9f8b73e686e0a1460827a70094e33b268dd526883516620bb597ead62a4c2d30a58b6b027a8322f28e1603e8adc19fc1f67e939c742a5f4500d37064b6db928b03691059e03fb41260b68b8a45c3ad9136a6adfa82bff71199dc4373ead3f30026e63ed9cfa3f8c5e30e522aff711bf8cfcfcb100011920a3fa99a4c4f950994e245ebf78b5e25376eb40e976d51bcb6de80042856815f695e125a58cecfeff097b6979be51273f03c41bd55d8f7f5be84b16a2d0b8d35b35935d5adfa06c5f70473b5692d71705bdffd5033f7221a26f8ae16d69576b9afd96d1a3b3cf9ec8f587019a0db51f78c9b7c16d471484b45a273b3142929cd7bec6db552aa63195ad196db627b2d99f51c276aeca00c6a296d496a261e27127e92d8e6af5348e0d41f75839d02b66ee911224ed29a9973bfa358d657d55e2444323084b1c2fa3a047d040316d110300a60c5b026bd9d684d5424b5f18883800eaeebb04ed87b717765e752d81910b68dc2101a7ba191a5da04aabcb6982072801b3eda0cec04d3f34230116af396ecbc18e781cf4160fc19fffbbf263516648c73395ca2318dd9334e4633df60c0b082c2f10149d3371712bf71b9a97a9471379cfa6de1697f630f9e80a63296f547cc632d3bb8f4f1a0c819489a3fb80367d117554cb543dc42093f15e0ae2ee663df959694e9603e3910dd9fe98394a713436a728258b2fbff82767b7bba490f1bc3cc5d4cd2010bb1b3dd3d39cd95cf7a74ab4966eb949a0d517111bb03c4aa815de570b940c14fbe47c010e402fd40c17fb9024d85c8370bc19da57ad1a82eab9fc3e0096aa597cc4306d2b693ef7ceb6979b424ae7e2af7d427cb15701303d4e49a31c48c04daca346d16ea9bf684b98352f037ef4718178ebf4ae8d23f66f89dba0f5b5cb0df525487fc8ed802a3de39f6ef922be2972cd3325193ef6fe616e9fc14748b2ac8f8592ac010ae9759a62af298c4efa288829215e1bb7b949237cec11ed67f938f0b9919a9eccf9daa874e46b9436deb114a5111df832ed4f653a1e90ffc55ef67833258f04660541dcb85915f26872f31c51c8db626745058a07fda83
private theorem commonCert8 : (intervalProduct 1 8 * inverse8) % common8 = 1 % common8 := by decide +kernel
private def common16 : ℕ := 0x6e2f27cb5f41f1d537ce449f5b81d8326e3163bcae0e3b0b0e6eb5f5307b1655da7ad386d707c72c30055ab42b3d76adfc815b90e3c06b080c789876abf668e5b124bf8fdf4446d94592359b4529bcececb4fbdb3a043a478dbabe168c4d0f8118a3aef40b20a9b87143e1e02f71d2ca872fe25620852ad7c5c7231991aa70882998236791ae2c492f91ff3b2c504b54a289a1e5683ef2c62160bc2790ded384a82b9f237d1c7b66dfdae8f862a6d6b698d8231fd69a76f88a19b315ff860f1d8d11bc4fcfacda57efcc7ecee3f8d742130f9bdfbbb45f43e6eb9ab956299735e73ea51dc54b4f0b08a94e5e249233961b88296b44c656cdcb3c328b3b58a1b32a1f71f6a7a365c675665ca9ed7f719e6de0a13ca67dd0f813c9ca5db5cc8b90bde99f00170a5877d25b673c86b3c69a808b412a6169ff0194e0cb251342fd7db1a036d5f827e4ea7066e36d5cb558827c4d74621ba45143440dc96500150234e89476a45a2900b3dc922f975a7c87cfdee75172652ec75f2a08fd2cde0f6227f8329f0764fabf4e74664c79a183b90a5ca9a1d178ede2dc753cb1c414d70f56cd5b2a5c4f50a1c52b0a113c72b08ea55c56ecbb6cfcb00ddb348bf9cf3ac0cace403f11090215b9e4e0d5516cc5b84c9d2eb9f722274703f8a2793eb1a9f3b03e5e1e045bd745854d8958b3df351e73a46ab290a4d9e69dd028283324ad4fb6bfb7fe615a7553de3567664cd35ac68e6f3f0007c988064dff9be9e3dc57f052ecc529f87e74e0fe93b85d545a7c0c29f7d3b556ff86440f33fcf20da5f7180c7e19a992f8e630bc6175325e366c450b59a11df39dc558104745101bd00c3c1768a05acdc7d5a80df43db64183cbf7fadd9028aba32cce034e87d7a29ac9369a491f0f7d7c4f6f4a9f619d27ffb772fa0ec4184e94e44c81d4b94fc11fc93bdb10e979e02b01b37976d60b8d915e594e1c520a1fc1dae5910a64716ec20930aed13d932522b4d809131c6340953f5256fa528583be86cf1de0f9429748ea0fb6033584789c9d6fb5bc8bcac008fd05df04124cbbff9d17bb7a4b407ee7444d28d2774e86da760787cc58463a367fc670335c435a680998be7eb067f172de51e9c5b57d2853ad1aa9b03a207311e20cf85e87f8ca7dc865d1432b9cae577ed86f21d867e060da556ab982e9d708b7be73abc6d2e606cc9d9568dd999670ddfa49c2ca9eff46bcd02e3c10aca9e1993ce6cf3dc111f8abb71bc12783084a21328d1b10fb3821487185359a28f88d69a2269e8af363323849c738cd42cefdbfa6b43cb1272c8d6392a093564bcb98d2bd27c91d64035dbe81f7163db1ce22f834447f28b83e09e2cd43c2489fac3d92c2f9ecea8f3b39ec1054a45a44af616a184ca09b68aca2c3f36a15c0cda6d7a9bc96c06650b9b1128d51eb3dbf20f540c687419f10724c4b14206f80673e763fdea7110e12dff3f1c48aefaee8d6d18bdad9043bae793608dcc21c60cd97ccdc8c1ade1182441ff2384848684c427f5e0701eb10ea632d92c3935a46805e64c4425339ed10ab8fab240656a825de18647b33d11772aca3b9e62bac3b0385400fe185754bb64cd705e44d9a2b9ffd000711698687b98c85640c5e73093e27833ac612d1aa0acb7972e3e6b94292eaf38782e84aae3612bdf58371f752fe3f96a2a6d4c5d3b6f4c95460a6d6ab775637a6428a55a3168e178fe4cd63841dafbb2441363e006b6e883d1d35446c8c71d6ee9a04ef85c6d6d420cb5c536018430a6b19140d9dc432ac732744244ebc0bae11f12e7373b9e617b18bb37a6fee2ba873fd2bf368d5186bd38a6cbee607939e7a76b77283a7950e2cbd2ee75bcac8416f81a99f83d28be28af6473b1a5cb7f31b2a72f3e362828282c50b24125295899af8294ac2f9160b69bd6b312234a24647848a3285f6c7888f7f6cfb821fc1f1dce10ebb21f06001508851324276b04ff158b7d168910e796c0cb810883c5997e3b8ba22dac594b385902d5ff0781c0df6369a45830e9c2e808509f6724e77be6d2dd109d217dcf9fb62d48cc3ed3bb77f4bbe367d552b840d742dbb062ce5e15d30402582da2af1ee21a9653c4e6f7d3c01ac9841474599f805d4852f34a034b872aac6b790553467cc0768b2cbf7f6345b82c357b755000e5abfe726165bdcebebe06e30f46a70a776f855b9dcf0d449cffcfb4520180beeb7233c46a993256f2cefb2875fbd1d77d7124a0e812a7e7604832b7708194f558a5e2033c79c81b3bfa4f8c3b6b015cd065bbcbccdfde033374aec33205980fa0145e1320dffd407b91d9a119c5d678792165242cd542ab46dce099f54260397c55ad0faa1c0b6b3a30947a976d3980b0fe470926b4ad817824d7779e69334282d6dd0ca55a1b81152651a9ae7c5e9d8058993ced044f941ced8593fee262db909301d146214817ce1e0c736e5e9cd4acc56a62e1dbd2aa9ed8b7f7dd34596a85c348c56f51ed87cde00484304c71d579e70a14f5b73eab348d42155fb18ea95aeada69f2663e3b506bd7a229a50550f30131761241edbd835717c730aa4345062c3734b87bb84a8c25a2f0e438f7bffd88036b1b94ccd55232df3ca224c765bc09508049f1332f56750ba739eaf1c0da66ee674398405576113bbb533edaf6c58476b9c42d8f986eafdba74ca0a2a0166492af6756c49d1efbab631ef77c96fb000fbb27a11bafdc9b6200afa136965a7d1660084d1e28eb512b11fd4b4a4984974bae15f7e2f92e0cfbd85a5d4680cb79c4575a4c431c01119b7b93d194093d1a33ea0792426f03cb5a31d3291c5df4bb114b33520dc75925ea3f9f5bceaf0554f93a4cb5a072cad4450e483adde451d30e612c148b73d3b3a9d6e4a6890cdff3c7451b0a02d2547e64dfea92e88fe311d61c0cd01792fb3250715dd4b571e93e5cb91b44a060b77bc7132154595740a6f784233e28c5eb1a2cc393a77ffdc326295d13a44ace32681e2a8b3f2c295290f0bea3bd4c6fd49e53dc50b7b657850d230908dd694f4de4b7e8c79aab59961cf324a8d67f77fbb5aae41658297c1a7072e3c39c9f18acd61bd3809c8a1d4956fcf6d86742b08bd22947e0e8767065f041b374495cad9863d6804447ab198df46f24d782d0c3b3f46ed34140c1df4b64d7096a6a0e7f5835e1b3335cd2fcb9faac02524480324922af7c8d327f9af1b3713bce5395e983398323ac30d80649035e4cbea6f0ca8e9ddd4d011a936f49afeed9853e55a33c2867ae5364faed8934c93f22b434b3c06926208c40696c67201fb81f875a6348a70320e933940c7edcdb6c1d2e455ba332b126ef8f1eade4a17cf72f1d28d263e3c772aa869d06497907488d357aa22d0a4227d509deb4a9593b6e048a7bb39ba7f4f21f4d4f26a5b91dd2fb0de4c254c346d25485c1c8b1be30c4d1caab749d0b6b025ddefef9ea0f6c919581fdf857e57206a48bd7f3cadf4a30456646e02bb523698e046bd00641e0e456494eabdb5ec8a499d1086f5bdf1a967d837c353a250110dc4fc443aeac5026ca75a3b8c35f5368e08e39ebdc311b1b3d2c84c88680c7035c2894c96ee231a76611f147798e76ee439077a5d1b89588459255c2bf0aa9bac7fec43abee00c9b9b9d99e283c1531742dae49dd0925c1f43a054c70f669cc7a18c2ac025cf813c78c61db8e81c105cf40041e5a41d5bdd91141fa87e34bf0b1800d48a04de1cfe31b2a87929ed81362eaaf39a32c62372d5051e5c416383342000bcbe06007f06d15c22fcaaf4c36a0bb5ad09166157f5fc123b8571b247dabeb360d0dfae3c771364fa37a2267d6d079294f699371a4753b8b40d969cd04cb51a4ee463019ebf6ce155db5507e1561873040d967d4fa514944dbb66f846c2368f1e9097e74800ec9047af94f8ddceabeb4d04d7713fa91b401c1199bb0596cd9b8b9802129f4266cee15ea4421cb98301cfa39e1395b4cf0c07ff55be1fb805c7b5985fb4391296b8b0e9a40e93e6c042954e070ccb4b9149ab65b99ea5d60ceabec7a2d38e0499f5086ddb348c7f7508c41daca4a8e7d08ee6de4adafb391c3ba86dc8aa46046900952f2f60d69a3c8e014635c04858ef726e3b36fd1ebaf6d3dd0629feee85f9959d26723f99c5093daac98b052671a4e38a174f6baf772daf348f19f74b54dcb541371f09445e1124d111acfcfcbeab62d5444aa0f0d65d5fbba16843dd1c507322ccd3b034887a44623185f6de4c3f6b89b0825be843a8178472b0387fc322e1ae35c32bb85c5e4e36a4a392dbc813c7e60c94c2923167ed6b52487c73782e3c8c567ccde9f37c02a724c7c570bf643763b06aaba65ac8ee866f0892b1767f69405d9fa195a550892c914f5535bc4d7e75eacc40325df35a2ecf3ca088edf9d70f99942a511d91e39d761daec0a20c5ae74a0ed20e57a7c033c48c4af5643d33f1046033faa4b58600baee5b52fa89d52b914b85cf19aa439eb134e50f31b4a91355970a5998318634623590dab8092186805bcda52bc8056274183ced0f841a486f97646dd762fe75e9eab93bcc8594cde21b81a806a79109d34f12a984460c547c43f142e02e989915946bb28760697ebb27af83e2bf1004fe13a19ef29dd4687feca47e070d41455fe52d4510a33df4aed2b3f085d5352a856a590e01707dba99e8a42822b653f481471cf6617bdd096d3a8af06a546a08644a967e750f1cb36110fa724c9d1cecb30d84635314931a6c1ef0dd7ff65773ff09b9c3e311773ed1cfa2f208978e9d5f0fb2299aece7c0b460bf2227e2260fcba69d26b62a094c73c07c3a2104cc500ffa85bc63eb8bbc5a0f9e34d944dace992ab9a5fe65c3dbc8ce0775b9e22f72fe8d01018ecc722b7502cc3f9c956adafeb9b9acbf0f63eb88adfc42521f53440ccc11de68a351c52667a638e49e43c8347cf1eef44b5210a5c2c0bb41e1f6693a72d320d46232eca1ab9b272d3504084895936ffb4b7f58baf1b5bba9c6bb7c3b6ddc12404ff505a3f72e0b9a61623b14211028e9bb4821949ee9e02d25819c903cd5b6ac4daed080d6a4d4507b1e182f4909396522376a5f386ce2929e14638396990945bfba30e2eb57ac6afc7879c213810c30e11eebeafefa3844fae3a4ae4a4d7424d2fca05224c671b31af257f52b40f3c46dae1a746fa78bdfada113a412fb6dc0a951955255ab0263d0a19e09f18ebeeea3ebc13a8cc4ac358c7f54a9e6a1d65860d9d3444d09322088fbcd96cb8f9ddb8da8f7da17b6fdae9e05ebffd475d173527b11cd9a917dbbab69d20f59c673524cf66fb952a245a25c639b56dd66f5f7773ae4d367d052e51232455b74e4c97bc1146368608dd624e2b41765ad0ec8d9d1a89401bc953b1fe4e44a1e7b62fbee599c9259ba27120421d1c8488cddbf60305b80b46451cdd70e9cc26163fe611c7e4dd2f4edea1cce23a2bf6718cf88ac1639eaa33afc0a62408d51dc2eb633d7c026958de808ddafe5b9c7f4f2ca83f1fdc69028ef1b9801411f0d93e51c27ec65355e9a307ee5ed7df6f09cb59a0bd05c3c9a2c8eec74876095967d370d02be98a92d27e8b8f4e4e55475e6c7663ce4526c18b078c614f5f35e74687f6eb6c16b379a07e5acc1faa64c97257a9f073c392539463063e313ac7ffed6ac74e7a006a059b2ffc3a2b15be86e72c50f3eb3e129e8660d26c5e6969814e61ef6eecd2a8c577cb2d32416fa206ac7db1892f1d939dde1a5636e26d7b63a888beb4764cb688f02ff4c55b0e3ff16fd7456e41834eb32dbcca4697f3153bf92d8729509f190978341d06ae816bb85abd5444b53f0fd6026974493147423b3d183f916700a85eeec6b33cd22a20219138bc5c2b15b09e35227c5d7ba584aa67d4f83bbf5a3c55d6fcdce436f1da289df3ae12b0313930e3115bea05eed152a4125db66c311460126e9ab25b46926422e029048baad8ea21dc7e595cb23efcadc345f31e7ea5d29298d38a42eec90ffc2d0928f6da331990ace625f485711c707f2c8edee8fc42fe3a5641e3922aab9ea8b732ce2ed1fac3bff62fb2f7e93e6c56fa467a3a845ff26e67d29c347da1b1b6f25949daa7ba59677e987fd8890fdad94e7db8df916ec0a9d0c32f63069549353f6b21f58541535d3ec86a44e218957a7ba55d7d70893e8bda4d2dbe67e4130d49f0d4be693f3036d8f18b3147b1bbb26956f33ace5910bfa094120c5053630ffed352bc49d435790be32f447c3ee708f273eb8880bafbe7c8674740629ff0acceec926eb6a92f54ee8ddc521ea515068226eaf98bccd6d37408742fabd32856c1164aee9d0049405ea0e0c12e77636e4cf45ce7a821a412b552b0bbdcf69da5d2d5c1756acfe67db102572d239558c8c8ccc50cf291c7953027023ddb46a1e88db7dd91ee85455e47f6a7cd7e001fa0a4a5f9e4cafe48e0b7067349e48bf94f00253407ed42b8fe63ceea3727e1bdb3dd4863fb15741ba3dd6597798a415222b4eceabbd9548870c9f53164e0b74da7cec3b3458ff4090c5d6e81c47d4e8bc8f87236f96d3d733e51f4916b03b1141e1641520a55216e3cbfac0388abf1a012956c09c5d56fb27433d0183e0e5294fcbb2016485e7461176802705b7b2ffd795d63eb0f69a4110802ab337341e4093dd2295c23775af0a1c87bff38464c4bc0a0cba16c7986efabb474f6602a856cf3f6cfd8d81d21c5f760e7be2d36d0ae10c17da90c04c0e66557292429323f9200426ade735ef0421e271315d69df04d1af21aed17aa354100d580aec39afde98f725fd573e6dc2402eeb8cc4878ccdfc364fff38ccf7e693f67a137a0f97ce39ae2f19d26632f77696e007ba5b83ae2b09f274cc3490587b508734a501dbe88c2edaf982eca4e5635e50c6504ea4078aec56d64abe46121afdfa36e9ac8bacb3cf8f2fea57e0246c7dad3132473d4a4eb8bc535a23151e870ec130bafcad8b1ab953fded04ccd9218485cb951d35c4c880b2b8f2a61564137201d02bd459c5c8d8a0315e294f77c13da02a1d5e64666f1d551ca35efb999e3332a3c45304324ddbac6293c967133c2e0081a2da7878610a0f2687c5fa67d91574dfec5600016f1079c8e3b9abaeb0dd92f1a82f0f86d708497924ce5b30ea0f680a42776aa1868f2d158fb34a7a90d3783323c063235003bf3ed2e3e5ce57728e0879db19dfaf6d94ba33604e985b37a80b52583b0ba91ab7670d147f8d67c25f46a0360e5d3f94954af29332234bd5faea177d8b3e91f1316be111ec8d339c29cee59f966f64f34d45fcf5a49b72d322ce74eb52cedb5c1ce37302be7c73cdc36ae2b06a83f9a7283709de1b9c486a0c7fb6c5aa50fb0d8d1c010b7f1e38c9d0ff29f9fa12306a45f5135c51cc04de2947224b813dc6847c1a4a667074c8212e5908bc450f255c0ce41c94a39e6a736085ed45f56269dbe923f785bbd7d3a49e509b877e0e52096afb7b1ffd169ab246b4db002177cb780fbe0a6e8ee3983490d41e5adb0ff17a2182e80cec4d8563565958b4fd73f123c7aeede0f267a8952aaeb3d3c81910f0b2e54a86e53ec19f217390117e63a98db82a30c1749ef0f0c4d38406e8ea2b54da95620588b68e0f558965e5b6cb88da6d10a2376285193a19963601c1a01f9caa42a45d377fea050d843eef5b8e4e0daee202def78721825131046bac11c57f572c684011c5e2baed0ff222bf885da9f913db0a06321f8724e50b02f4aaa7957b258cc0977afbf0d4f4ea629bf3d1cb0ecc92b6262bc848e8fd267f7ab3bfa9275f365afb32bb81185108044db7ce64d241911d1d5375433b66dee7d797ab2ab5e608d7a09d3adea8f57ae38b5181a2d4c304d5ddf7c0bbf9c32b75b60d791dcd49e8f87ffb0e56342cf94ca4f32c5cf0c44fd9294afe4e78be232df49e903aaa00d58326ff0a10a97062d3d850bccf98e3d23999b899451cd2cb014a4fcf7b32824f207f3c5ff8c17818710fef5d5c41b6cb40084c51aeacf3a6579a6c38ab255631a38ddf77e2735cb28cc92d90593f4f3c184f1821354adae813308c9a460052e117327d29d699905229e4f3beb8e261d6a57571fdc1d12eb89156b4e2a32b93315a9bbaedce568de24b79355068e5e49930cbbc7389ad8b0a62f467ebb3b0a4c392b83afc248553f0046666f8040d31e7496cb94affa6490d9aaf5165372f9d9b94ea23aad783ff0c275ba2a1b07fed713240369482e93054884eeb6950f6b8c9b1ac32bcf6d5833beb52072ceabf9e3f78d009053e049da21b1c805c0e66b70100f4eddb11c7f97da10113ee57680f49f2902a481d8e8853b07664a3f9165ada6a188a95b496b5e3cc7b6fe4fa16c744cfc802119ce200a98061ecf691bfb8309327e24009811afcb8458d523d5a341a02444b69e37c6fea4a924232f3636d7b60394e6fbf0bcc5dc084973c065e2d71d9ca6a4d68d26f77450c0ce858c1488332ac9bd27d16857b95113abc7149328be1203b8acddcc68e31fbb07ec8524f87b50eedd2ae9a239173fffb13c090a25a8b37c59a78896b67793ea609a1bcef02c1c07a4d88005bd9f181318cec4deeb01299c6edacb422889ff0f2d07884a7ebf772db169b1134614ef63a87dd9d59a29f475b8c55fbc8b429a60691e590c9ef9fc29fcc50acb7e324a48b5496b05cc5946e62cf09c88ed083b8a075ed3cde6b8f5cd296c58ea843b00332ca2df32712864c2ca5d4e5f08cf173c409dbd83ac557e08ed73952a4d4939ca9a54c733f4f48461d71d00890244980db941c85f75792143d2dd08b8e58a495cab7c4ce5de8e6e2b10499d75dd5cc06d87059644cce034b53655acfcf77419a00e03a1eabbc8d77aad07f2bee141891a611bd8904877657f4b075634d4e9eec617d25174939630c056b14eb57cfb6992c8a355450b67698833c5e1a43ae5d445929b2fe29391e5973d41d7624a81cbc660b807033045f0fc6c18058615ceea1476df73c6c747d4e222c0be0d47532b18d322483decc03e945b62e6d0828cde8243adb14830e1e76567c419b54c030af104861b36b2a1e782b6f2ce87c1fe5e3b43bc75738c005b2d44fd23c1684e530d989614705a9a7f365a78a94206e80b932884cb2a88ff682b099a160de736753b822348e3cb1390f38975f2e589dc2576eeb72e9bed56a572fbc796b5f0d64533f3aa43c026462c653fc0cb7406aff65acd188e20c0c8030434c87c20de5ad8a70d7cfa0535e3460beb6c8398562054e253eabbfe15f5997e54ddef2027cf502f94beffd29e46ce2a26096fb2e0f83af1473597ef0f50332474d1435377fec773d5e5f3cafca4bb51029974120c0244987d5507588ecf88a6d010c26c6b607c2ec54b490eea231ae40cf160254c00606888c8e39d038d45a7f610bb398d5770a6dd75a8cdc800f591a8d682578b991f60298c96d07548611e7d2469efcf6534e0d96053ace15fe9b7d1fab0f676f2dfbf9c2012077b3643a90cc1a3971c9289b78575f2e324e4ab49f50923d4948f8831a7358a6eb02a475d38fd60f2e14b0d258b5528fe03091a5599c82d26dafee8d15c5f5c53b536526dce4d45122b48fc995b41f29d535e02bb9790e206d0af5625055ab02348a1b78f8037c90e2519b99714494782f96e443fd0ebe1f06cd91d633e1017b888eeac719b2c826bffdde33b1be9ea979f14094c2bda13bfa5df1d9f2dbdbf54cd732abd8e9f4559442886466146b26fe6958d4c9d5d149f1d57edd2ce22a8b20ada5b3ec4d873e6bb7dc7a7642a98bf9a3be668f593dbbf70da3edf340ef28768637e87b4e8cf8e7bddca7244286a374c11bcfc74f671a015cf1a89a4314b473bb564a67709c7e863efd1c0167b4cff431f604ddf0767eb86be10c35e03093735347ecd5d820cad0dc889e784b155b28b07ec2c53e23f72365acb035503023a33cfab11f9a793abb8267b2d31361d454445d70ead595eb4a2c427fddb8bb848a0e531e1d7c16bd172551d65892375b70c236429533a7aa0ca5b6f9e56acc137e8780e736055ed701b3cbe36d866db884ae447a7cf9aa348dec8c763900ceb042836e9c516ab227ef69091df5ac85d483eb52e8073a8d70939e492172ee407e98484452e543a3203fa2a108180b9135b373bfb92736f73c26c929623398327b25651f1e6b1b1ae3c8718ab8e878b9b23387dba37b0ffd2d18c87be9a0c02f1d474ef4bca539d4b954ddaa6b82553e23f42e2a994dc12aca98ef6ac92403e90ff2f71f84e1c1363bb372b8b2b934c3b98c114bf6efa86ff889e1b20ca6ee53ca69a732a5e6331ee7a2ea1c123882cb9fc7d3082e732364e8517e1c2a77048f78404299d4919ccfbb87064037efc08c2cf15af3cff7e503c6d18016699a76cfa197532a443444d1e3c3e1eef160d0ca7e120fb90b1f1bbc09a3f20da369005af4bc1debd1d86afc74342863008af861839e4a6281b812ca3dff5b1e55e711d7cf8f66b9088ee87065ae90aad37075826cc673b3dcafb29c818a9597a5346e1112d4b8c15563a9e1e07822e45a7082046c0f31c5aa8c90b9841f5ed529c9aaf8cef2e4afd04b83614fdb88d84d361b4bf2c3ce161c70fc11435dfe8d901a51c36aae5772456b001c4b4240c5523660db80e599f6f7a053b06404c386d11aa6a4b78346f250d4cbf7db73d606675cff30250e2f9ff960ab59d4daf658c6dea0663cf7c491f51244a801e146f3adf2f405d04d6754bba6a3c4a4829e2d7c018963b5b4c125a9d0d3b3a21909920f116065a354d057c32a4516f2f5e3396252deb4b5cc59ce29ddb221b25a2b37a57db972de15fe01bf0438d5b08237ef327c6911b1c71913f82d0981c25218566b0865c2a1b82dbbdfd7061b60d1c4d2efad876079977da8e77a9e955cf8cd9a59c20e332f43c7154c2ba7513dac590080e126b12b03e37585d28c39e78a6fceeb4cd9bb7bd0b3a202fbc243bc58f6f42f8e1d2e28bca97c6520349d4f578a77190852dc26bfa007ed7857d557aefe6f04521f5c90a411607f4ad288b322066aa4d7b76a7365c5c7ed04452f890290b999b239566a0cf27f2fa2a0e7653bcaa00ac483e5c5d378556e30977210584bf9f9ccabd6c5b13719870f42a2c5be32eb76ccc875ad7f990326db6de18aa06e9daf650d5d166a6b2f2890916d9d36f80e8c58b9046ec907d1f8ae362516289681fa3abaaf491232181e7fb51a028d93ebc5e7530097f86928a6867c1d81babd7f113878ddd9f943b42a0d5c29cb6133aec599c0dbd2d4ed5435c603ca4272d1ed58f43206e86214694f4fd5345bd072d1e8b028a5cd34c98744f751738d35d8eee5a889389d6ee4edecbf7907d3325b33ad8e269093b62e2a9dc76c4b8f2eb02c191bc232e6094d2423145e5cbf3ea346dfcba077efb10b788b561760259ebb84c3451d1cf8f8bb62c25bb71954d7271163899039dba5be39b7d7e83de1e5158660bf3c373219c22aa73a005087275518b69939c459d63868f7f569bb3925917a959cbe005e3b8eab37138e5ee5c06469c3f099f9f3fc2612732fa388562f0f278b436d81afb59afdb9a04e294bdc24c082d91ab339e503b90c18f54fee3906c77fa14e96e8e31e8520b30405f12821de8cc8ec34c8a180fa89e3d53085bcb5445c52509fe7f742d756b8716b06a4f579ad0d161bebe91e265e36ddd9cf57a5bec701df6a32d7effde4bea0cf355b7e4c3194d84f4645a993f89b02e8cf85ec283abd49f2c40b61455314123ddca91f0a84641555422f1f6a77b4cd416e5704ac3c9d1f91ef76a7bc50dc78a55abed894fe1fdb505576e7ea224baef3dbab305cb946e656f4f59845d6ef56300ff0e37740cbee0a0e5556b04ef8ea8f5744ed284522f8da865c5a205cd79cd15e1808a6309b9b3baa1c7d70bca5377f3a86fc60b5e6217cf6d6b3d86b49db62473cacb6524282b2e622dbda2a196c5c9bcc5cd1b9e54d419d12215d6afbbc4f1368bb32509dbd4786437e818a528ed2ccf2baab078cfc4e5d7ac90e8c75b1ccb3327935d5d6bf40a54fbddd0ea78c2afe229859a47fa9ef9f158c0405cd7c55d6c4b804308b030f1cf73187b66a5e7ccd9f4f6443b678337816beb7bb98fb6b8d93ef08b8ce9e9064a335d7a18fffb3e9d370a5841672f1664955ec084894b8111467e4b024e6879720b71a75b2d779d19330da9057f952e5454acf19e4955e232cbee3b36d60855b2a3947b8e51d17678bd2938860729309099873702c1f66d81ca466a62e8b769e73ab7e8779b5c0d9087c825d635381bbc3b6acc43f0cbd8797f2f94d350b5a12d64ed83c4a2c129bb2c9a2be06a677353acff5cfcf13225b7245b008f482521a909efe1131155bd4a3783f6f2fada9c46f31205952e98073d8a9e74ab77547a9c4de409236739118357967346c478c82e3d5885cb9882b447aba48a0c4842fe4362a89c62e4d5d5c95988eecc5e578fe9582206a7f9015b4bb1db4f5d181da82471e5c8f2f07708a17bdd8e130d7f87cfa7e331534f0c255276360eaf58bf55a16feb035ae18a51d814b37ffeb448d2a3b379be710a8424179080373684aa0880f17f56f4eb51c87bd20a46ede9fc2adad3dfc161f0fc92e17f636f44be9d0201792534f262135cf0628c2f988039ca209a23f3dddf970f1cd2a6a76505b8a1e28cbad898165ac1f906ca2499467b6812cc47ade09333a65b4a2972a57ff92e109ae152cb1f6951c087557f9a1fa617bd613dddba139bb466a44e4fd1459374bfb07e0aa8ec8556c5c81695a0dfd603d2150b9c71ceb949cb34b9fd214063b5d75742a807e283e51c0f4b7b5d62501a637781a935f140eccd2e54947461b220782a4303b0b7a6a495f6d4be1d14c422b96d96f883248cfde83cdc517ae9550fd7cfcabd12c21526eee28b517b6a56d2db01f4991d2904b61760f2a5964a9d219e25afd2abeaa0849035aef0e4780cfc9688bbb55e56c22b52e6d7f982bc7e39d09aa8ef70274a953a540a690795f62071d8339ce350152afb53179c8fbf0f2fe18df58b1b8947cd8d2bb9902ba03c4fc85a9de874af799dc7d1ac75ad0e92ba857e03290d20942765dca7644c6bc45b92838fe82120aba52622cb2a7b9757321f7f5b038e1da2c7c45fa46364a16603e5fb76856a0e50c898c573fd7d1b5498ae5a52f4dff54b953e05531da4fab627a94b6f5c8f1650f08e5f650b81d1d69427ebb6a2f5f62746e6c687302918696737369dab5546b145e92dcfbec30453d15761241764dc002750e6dc7f9482c89f0b14ecf64259aef10dce358ed5d654dc0c66ff8bcee2037cc7101f35aae29095ea4ea412649eb14536dad38ac29b8cd8d2126bf217290911ed16ec6e11c7f377bad069760620fb610ee8a6dae9cb23939f73e6b6d91e9577ef5ed8737b52279682ae3a5100e30e8511b87f7fe4bfc10c28ff3eb6c2e920b38f2131b076c122c3a6e0e03c4096b1c513c2010b936a7db1d27896f3db2bcb8867b0d35c0b9e0bac588a731c98e6339b37f80b61707d5f6b05f7260df3dff50c1e0e4608dbc89d87f87fb4718e1f91b1d4482b1746568192d0813bc1f7070ff777bc977464f768157d5d2e98016a1359b331b6c4f9c2626d5bcbbd66bb73101ec3d169b035609117e0a922a6fa07ee64bdd0cde8feb005d4b3efb3a84f665bc11a9f38550e9a93ca313a7036c3dd5dbc5ab0b1c70595a1f08082c799fe34508c8cce02955f7e00dfbbabedb374e25f3298a3b7092639ba2703f1abaac23dc358aed619b2d2757d4ea9d27ec48c3ce9988d6015c31cd85ade35d2268e4a9274af0531ed7a8db5e552dad32f783541713743635b7e7fe0692a0e12bfb2ec080f1d8934f3902862d4d772bae6e0b94196a70bd163ed311a54fd5e3f13c8a9c265ea1c32bf1f0f918e60aff8d9d05f7c3a3dffb1e8978cb406196c96f92c0ba175e7ac1e494ef462ed95e96458e23583cbe509f1eebe7ba9eb5c61cc28df2562657b671d081e811f637082ea67baeb21412b2c73f5a44402bfe03236da92fdc126010b0ae630d3e1d2bdcab3e961414b5a5656d4660a5ba4bedcff0e21e9bc173464ace101b008519074cb6a87ab4bfa4337ea914e3097dac4ee2970001d011c03b33bbb5cf12d2f3bca316359b559e88f1acd6f6e9fff3d4e71cfc5f0e8a4d6bb4074578785b73c3364e488fc67abd9f1db2d8fa134abd8050e9180d0ee3797e30b4e5214014e98553552c804b045025c69b83d44f26281d6cbdf11c20608fab3eeea4b5fd718adca2aaa4b228a200e98e5549bd3f3e5ed4f032f5825cf2ac4e2dbd0b4384224f68200dbb34599b6c1700460a3fcfb087714ddb3ee00e5834cdc0f9954229631342c269d0f47fbe97f6e159731edb98c517b933ed405c9d11df37bf22e59464fce2497fb176c1c9fcaafd8f610c130a8b6ff25ce8bcf25c0412d144cae5686ecbf0485e2a1d5a9693a3479dac874161698ecfc2cea1e2540df9bb8c4bed73f019d065ce115468738a612261b7550b271bd6081eebc3473a27f9f0678516f61fa7967949bfcb22ad3cf98103686b51e83a081336799d4e59a5f140c194b7df9a797b685b269805b436e4ae20ff48c92aeefabae8cb442bbf66e3773a76f57407d2754243cd2a8b15ccc18d0c17c17ad937250e47372b55e7f8296063dfac965c5396aa4270ab1fc05638bd073726d1d4b5a72879e00a60e150af2b9b33e0a288c7d11ffd6da405e1bd9b378a75c270f345907a1af34305b7553eb964f035d251069e5f756e08fa2e8c9108e55740cc4a880e092f719c9037b2e5c76df675b66a0203f232a39af2baa4ca6f0049fd6706a33d1def9f092a8b448813c02e6f0efbf1e325b443d69092e22945ce89a36c4f0ae1144f961fa0a49c22c8a016ac8c1fd6412cb78dcfcf8bee970b0f553623b204b36fb3b81833393c43c6f69e12568269876dd4c2987551b48d53ba58322845dfaddbbce3f31d7e67b756ba9bad388166a971895daf6cad01c04bae27df0edfb63ae7f25f94f0654670f88f6618341a82a2f1c28da91418f7349108431a04072f13f3c52bfd6af06ae6431e98b81be818415c3c71bc016fdfcd066d3135cbf4feda4c41db0093d9adfde73939c49b6973a2e8fe149b056e24fc085006ce1945be3640176a06616669999d4019af1051ca3a5df3eeb51d35cee22ab00ba714797f9d0ccd216368cc61ebe2f51fee75f0798bc23a27f2de6bec75dad5662d096e8f722b7c452a7b7e91d9da87b5b97b09918e08e17ee05d8bedfd56d74a28a91a1dfd03a2090ae71409fb4993a7250fd77918e3c87ca59538cee3cba6da4183f7afb02c09957112f49ceca941c18c257f3965a0bd8c49e9e53ced2d8a13deab0f81dd6f77d09f45b79ea40fcaa7ea154c773b739ce27f82e3d654babda9960e48c3d943b84759d78adb02763234c4a71069b989134213d85ddf998b1b1a76fc2b4f0df0090da3ce87bc452d917e0f4db88744d1af9653fe730a9e22848dd09c80fe27654b3deafbf4dfc5b1d702fcf230ccc7862df9c20da4823eb35aeab53d43925a0d63fdc165805044f563b22a5d4b95b9251a8fe05aff99298cb86b7b500834d980e7ad4970ad800787c8097c3af9ac7580dd1eaa858a0263f88e90bd127d1b98ffde2dbee43eb11446302e8659fe1262a41f4ab7021ffbf8f56c06c2b359c5af3bcc27e908e63c499d614c563d2df9764b3bc63893e4e50601c0dfcd4e071760820f20c50e71b3dde68865976e414a0c780f918e64f646a90208f36957e63c3415e77d11fe04e34e303000e1960d3fac15659d0d787b4a7703957f003efd3f43660216832bbb5e099e816529250d07216755b2f358bde5c6eb3dfb5d521bdb91c280ee7e4072cd8e22809eb7a1f62726d8db8000207afab05ab18ee8556d3641a8208b2d17bdf4fd8d3193c2d87e061dc78a638dffa0942236549e708feb86ff01550cc6330640ac206020b3ace018786ff718f201105007531b9546d0c9d1ee494281930ef7f64a702400843f3a95fefe6d52129406bba41cef740c16997c46cddfaeb447ebde1168692b0f8852d2d9992e6f2cd9c4f7507c8cdb58566a4ecbfe5bd968a9f545729bf5125e446450d3392604c565c4e2b03b11a7dbc2216b6d5acf9d89169dc2b292ac6b89405af6201d4f417b46b2e03aace88146ec35556c0d11e8c7c60bcaa78d75a058a60a22faf8fcabb1743c89d1f530fea591f6e0dd2cfdbd982c86f1b6d6c661aa16158b373ba2485a758efe74bd51ca5a4b091560dc6888e1bc32f206cc0742ba87e712b0ed17b03ec81b57d09b047aa791b0214fdd370c545a26b30164fa58a4417c5175758355e332024ad448f1f9a1bb1e9eaed9cf5add77e3d30ad3137325b63f27c474da9f63f937493e3f2dacafbf7aa83c547fb5c7335c88d010d162182a9a9af9747610da77c1b3d5ab5318123bdbda0e1beabf058b6796d4995e4ab0d41efe8524002b50668ab98e380ebe58f620b1864bd70703fa52eaa89fe46bf6d28a9bc1a62111dcbf951684401e11f085c8a8e4ba8bc51b921b702423b2fbbc78fe4d339db10e7d72c4f0c0b8bdcd3da7bfaed67ce792f811cfba0bf3ce4401857acf69024d5658e06a736b3a381371bba5fe9dd8dfa64ffa69279df4b2f1818f1d1fb4278221332b3e84b06a5570ee1b01409a5ad299f0178a09e589d61bd4c197f45f941131a439fffe11014c8709e9f7ce8d0753e15587f875e9258444b5b47e54eda2f132574afbb73808ae243b02d7e06b1ac117ed98c2447b1ca6790365ae597f18023aeef375fbe3668f6ef16d4f0417a45bc6b78960b6748f8498f8081efe4b8f48a09f31f1bf3981e70d08569683715eb2f62597a474715a1a54d01e5dfaf6e559da58311a2aa7f284f856c958f544f15845f15e5ab8aefda81fb2a29ee3c7c968816ead5a805f9291f119b276fb759a9c9694716078e977e1090a9daac20058b425b124ad804d5de76a14ab8999e3eb80b3ef47ccdb696002070a5681822b8c6d65a30c57be1e0bfacb06cc89b1119923d156602c8377d2a28f2fd6334629056beb3d8a01bef11f25e344251cd2b41f6a8a630c1d6b036b82a580415032d434c4979a2014742ca16f4aaa3b42a704db2c46fa0ec75ce99c7805e3c9ba32eaa4aa1d476f303b0b2a963c4e40c7a042fc4effa1db9ee81ee1472962489657e5ecfd5725e467a5d3a09e4d3370046eab790b9b802d31ef0f6aae8da66eac9543c380b3c313a48571a5cac7ab4209096e2a9216ae5edbd529d6e80e0e44116520543d14bfbfe5d1869b036a7ad45ac2750345b41219368f9ce7153c4caf28d6ea1f22a4be085304ffee14ff787dd6782fd941d34fb226c117cd49dd0bde45eb8d92ca35ebd49115899829c91f74731588487601bf8aef16f942446c52ad056eaa37722ad6a26617bbbe78ff655da456e253716f3854538bf60c550f2ea81142e36baf9a9792abf168dec4e8914d63dc11600883e065e7e89b652eaee9d1554bd66624103dc9abe7aa33dbcfa1135106205a4d5eb17ff75ccb1a04b793f2471d1570401ec1ca880925064ce0704ba7f0f43ddfddd919daad0edb7e2a83c96bd3907f3df2d60f2fb0babbd6b97b7f194614d41ae1def15c9e85c107eb0d19bc2841d69417fe8af87b97ec7ebadb2ef12fa03fcaa868074d044e630ebed372416d0de988a8dc2e9506623a18b75d298e5606e8d34758d8890f97285f4a93a784e00c228eb61492b28d5a899220c3738b968ee8bc582a6e9f4cfbb4f35d96204bcc74daaab6946d3a7b49fda752ce7a2d933e38d0cb3667461a9be6499518cac73d3654053fd4f8d5de6a229bd95e28659a3931507fc918f8e02c5b34a7ec1dd7741b2980c76cd913649813d06f67af124068a40881402178a6e01db57027bf2477cce3cef98e1adc8e11b0bc8efd5a39af8dd0b8d803fc97292ae88760853fa02c6c69a7fd611521d77e8ca1bd6267fe825752b28fc1e6e5c14bb632ce084494f4cb5f6bb331c8199821ef361e064c0ffb11f1ac2cebde8a8bbbcf5f5e5dd560f0925dd19933ff871d12f93139e3e15d692a3e79851265871ce38ff1b251d9f36b5321fb946051d568d6c3b5c5dbda37df6058c6a5e2571b87e39172c6bd87b5319a72dfcfd25ebe7c70e516bd89af89786131e2b620e2c4b72122b0c6d2afd038c932aa65b6a0d98de4bf589dec1bbbcf535788cce3d02b8a1f87ddbc5f1ada8ae6b2a2f8136c0357ee536bb37a80f211d65162e443d53d8bb5c3b31e1a16a0549e07ae78e26a936564b101fece65fa53ad33ec11a8d3d1486d0b7e2d25932823d4ee461549224167c985024a193a7440509e1a2d409a3240783f77c45dfad3e922be19b685a21b2ebf181898598d381f50ef10ea587d3b1de9fee06458f6294284f7f42a632d2ab2c8fab18f72ba3ec089f9d82a3eeab482cef0e3d9d53db39e064fe4cb187704400da9f487289339f31e4e43d3d303af9a2005d6c4e7025e3cee2abe73f81b5c2b113889b896842bb9944b3448f51c67f8259fb94c01a932e8a2cebc3a565552da54af506046d761fc98323be52716216964a9c7269ed9c987157de7814b610c93fa5bf24651719623fce6c1286978f51124853d0f56e58415f8c53794ee9547121104d66592a8edb5ff8b3713eb82fdc5b9aafdbc31a7ba6a226926ddd6869cecd3304fae33bb08a3e49fa55b241f46f2d4235963101d0ec500a887c0777acb7394ff0cb41cbdb0ec5ed28b9f4b5b37dbfb3ad503c1fe2a6741b8f6230f6dd46de5096414604813472d3bf2ee73f6dd3717e0da4802533fb904c320050928d3110d8a96564ec88ba145a694962472d98a3716836056509c78fea7df2414a36ae66729eb8200942dddd97468b7ad89ffd1e31f16bd0ef08573a75d24f611f2131f571ecd574d57eab9530d58e6d7ba9d94cd6f6921b551555a37faa5d86b82594d9e8593220c1d1a5fd712aedd9b4d72ee950c5e7c3100f5736e31d7e713cce27e636bdedf299580e12c0e01eca6eec6f3665b27125142f87a008bed1bb01003129404dfaf7d4685bf1f0c94428e64e201d175c95fa8e00d895a3b26b3a982c46cb8c851a8eba1d3dbc055abd7fc6fd94b89227f6ce5fb69d1e0efbdf9408c57fc03b6d25897151d54ddbdba12638d7bdd012bf7488e3993f8dd26b734b23adabcec05b9d1911eecd2b9012c79ae564ed441b9152f787a7aacd8d87842871d76cdead6facc95dc238549bce83dda3ede74aa8c72a2f862f80c67c076c02dd1f38a0a4aae3a84219bafba772cb3321a2b65043ffa194e2b963f7bf91b3c66cf8082229b37151a2db87cf0561ce02cfaa4d3be83b28c423df74c8561e64a9c8ab9a04fde45bd28c6e53efcd0b1cb9e671aa4acb2fe032e1e5488130aa38dd83787f173d220b6cef2b4d3b73e593e1ba143513385c02317cb02a6d843a2befc6e2f26efaf61b5d7da56f7187297ade8199946f80085f32f133ad45bab099682f2c7107f0f64f13ea8c50566e186aa921319144b746b0014b57ba97ee3e266f54fbfe4bafe5f8511238fe4212cfc0b9f5286f29ca1f848cd5e89c91d79fd39f87d909fe9e81bdde761ac837fbade77e0e1447360e446003108a00892a16dcdce3ff7afa0004482e14c6b0e92ea9ba0e790ea86f99024a3aec6ec996ef81cd0edcfeddf3c63803070e187e1bcae544ec43697b33ab41ff69fdfd87e1e686338da7d8c9dc1191d907ae038cc75604c68246f78376dde28e73f7f641ba0206736d12ead55805716268f9a8f6560f917afd9bb997eacac2f2482c27348c53e1dd068f539ba11f7306e35b468336f003a0871af257ce8fc432cc17f115d2c5b7b09ebd975a5ab72c216f52edbee8cf6ac342723b797f6ba4f0f490208316ba3ff696c6cf7b7abbe0c5e26ba40549625382ad7a1bd0e4957cbb7a41a4086d60019c071ea84c12654465b9e58d4b237f79e2ab26fbb6e431d03f58cc87d54797ea2373260a8cb5747ed5e153a02ae79243bb8ed4223b1e7cf6233cdee9b09ed306b732847f53b909dde35b9043235c0c1b3f9cb00be65e3b46789d6f00189ef839c53a3b5d175737f5b6833d5ad1e64d9dea0de6fe02e875de010cb62b55d127c857f7b5864b5fabe61b7a7c71996b236894319367cfb4dc4b18bf044b786267897e433b3fe4a8daf8f6dfbbe21faddc30e39968505dcc562c258afd6484e8caaf338d931f7c1a909cf51a423c79e821c248132470b65613ffb63187ccfaf273548d18a12ac430c9c2c778e98acac3309699141f9988d733751d4413ce504ccc6e7f12c69d974cab8e8d92e7fdaa1eb6e12136688365c808d808561d3e75345ebe39426ca189e4e1f2b6fc3aad744d50406dfdde8be2c57449a941b6035301714ffd1f643afd333f889345cdf776a11f74c63021347c1ade68d4201e1944e5bf7ddc84e7c96651ae03fffdb97a5191205c8d0c94769bf938b2c3f7f7bcae17b3eaa49ba0a146aabe2ccc12ed4b83d2b2ea5fb009331680ac4cfa2fcc8e788ca41f44625cfa1c8579507628af42c52f7085796b86ccee843dba9c0bd6be0da10af9e8a948e42a010d03e9e205b73796a8b2f21dda952c167dd025bd20dc9bd9f137badb2838bdb93e7dcf30d7f5cae5f7188fd239786e8dd20b93446024ac85283d29c2626c13d3d987d2a3ee7a207c6173ba0b8b9d02f8df1783d03ce89b41add0fac34ffd44e27ae5bc852597b0555d5f163af3a716c11dea99bedd7271572263b22c8159a05faadb89b325904814b6a306a93351eac887835c585f0c4494f953a7ab6ecfd61118c817ad765453f4228b079b14b969080e6e97ef523acf15e67580f0dd2f89de2f0598dca1d071d278d749e444d3738ec5af1316144c94d448aaf9e276ab3322a05b5ebd1e884c6923ffaf416b24f785485ac48aa86a64c8ae542bacce09b1d0abc22ed7b46e14affb1744d43ffa676ffdcf5ae995253c1c3d6566fd3a9ad74439dcdaeb84975dbb598b810efd345a323a865d50ec66d61af7f10d4eb7d6db093cb78047706333de5f00e818aeae004b6854fd397efee2d5bae4a8684ff039abf637ad17f36f9eaa7e01af385503d0a05826c6ad7dbf561f489f5ea3b006e020764cc91779cb10723bc36b6771c1812e622b91c218919af357a09e7a67d988a2e6934bc353bc0ef6ebedd2c9996dc9c76e6944a3a821957be6d79d466c6efe779830de5bf489f9dd33ac3ea1e84fa14c5f8de23a280dd72929950fd711c692b1263a66e1ec233f18efdd41cac7fb76e70f5f91d4bcba59ee242dd84998edbe5e16245c75f2345d1dcce505b4ec7bbdc08c32d254e3496cea95f9f3b73fd5b645e08075ea8d185cef7db0e6fab3292e80a4fbb83d829730aa9464a71638df9ebe54da3d07b26b249bc8ef22adc288b5a7ee52dd39fa9acf18af42dc3c81056533c10117440b641a71aae59a3e48d9b6e09ee70d0cd454d8a0ff8cb7740beecb3cfa7a8823a8d8afa22d19102a3ef75e84697727a14645426c668c202a7c69b3119cf7a4efbbad4d73c33c8ca730dbb5d05c89b32b4262f7bffeef45616b177b279ab49e11a90e3842350ffe1c00cd8151ef15300e0c9b6688eefe149197da20d10ab4698ebc869c8a96fa1e59fea7fdfca8e971a5fd2371f6efcf4942a3ab6eeb4d41f52b514fb4bc85ff84337dfa0ba156b11e8dc6ca983f8117f9e4cebaf4336bb23c8e975db9df0008eea78aa86d4a70b2b8b4a3b7a2fb45f7599084d6b845136c3b0ee63e97622f806da197f8e36389b6adb25b964553a3bc9bc0977f5295f482f6bf706952cbebea45387c6a21e6ebb4e37bc0db90f2ed611067aab4411b046d24fbefcdf9a874622f5ec87215284fbb262445f66f21d4275eff0254825386a610450209601cee5ff3b557c29176398d30b8cb50941817a7c6172be26e185afe58e83bea62b607f6e5a0437f68901cf173cea4fee43b4b6b591291b8da8ebadf2da8aca8e7aac2e5f8747979ff514a154e2b0ceb36483e75fa0e1f431d04b984899fb506bfbf196e0c047b1f95b0a457f8669217704020c877b938d7dfef836a669be0ffe3c00a26a0973322a11b0ed4719c0b4336855a48f395b6cce71ac2defe6fc51e2c1dfa3549a341e8242e8d2f433b048c8f16fbc5e8cb77b90d247e8c7fc65d1f789fd2afcffc86d85a8b82045053fcfae542c1534abfb87a408805997df670c01a792284ded42efcc571ead5dfba072fe76c371d851142bb640b77cb205c0a4be18acc03b20ac8ef65b5ac6662a9faba8eb9ba45134c6e90e1450113630706f2e0d962917524ec68306ff69d27029a9964a85f797be9453f2f4cdff51f33dab067bc092609f343e2a0ae26afb3bede63a1964f9621ab855d2806c9c8141bc41897957f0ab0e8a5d5d59c0c81bd2f14f6969ea902f4c2fb9c8663fc6c5019f3f045cba7f13493afccb8eae5de001f2c551e48c3ec2fd3af1eddea2edec3c55accdaa03e104ea1d4a690a39e5c53814d29189f980f675baef3c3016a4557cb30776c7ef14438ca23fe802c611a77daaa0d299f019676492256f9ea1a28bac5876aecc35c119130033525b08d6f3c16d2d7b815efa33cd24fdceb307e43bb60ab96dbb14dc909c7bb3dabdef0fc959ff1cf79b0a666a7450273e9fd7551979eed4e0f177a7169e124b34cdf63ff678c4d96a6097b8c3da33f5f160cb71bf9a2eb61f5b2d3a81ec3fcd679459a3647612565ef0c96f31404f0c78843c26fd291af3579bf03e1979ecbd0af831af6254cd84855ae6ad64f8f0d891a104c576e393bb3d301b842ac4145b8ff09f22396a99f507b7e7e6849d5fbd2166640ae28d5f71f2d80c652f1bb3b55cae828a3de350c477d437502b75ee30065376cb06d3953f18f6452fb2bbdbea4b8dcd9be8bbdb0e4c1005afdbeed605bb506d5e0ca2c66260af0d3b403617623f46805e7c73710a661459a9a9464afd5fad1cf66078c432d27ced5a6b3b0d4c18dfeda24c22d4d3864d826cfd7f116e2366c9cacdfbb2486ac22b75258dab6b8a99b4c373eb345410d3d576d7ed6cefc2ffc5ad7df924356a9c39fe76a36c7634ac89e5fc495d837808702042e6d1ce71d8bcf9b6599558191877cbe0c2c71caf7078c595e1c2b6806c160a6eddbdab22700a95ef0b1bbd54f69f521f9825aed128584192f25ffee02a1972b2ef7186282851cd18ff7a3b1fe3538373e0fee863e3225930ac259bab7944d4e884d7d53c49a7a56b9af3108d4f3a2189eac11272fae42b757075300998ce2d94ea04606f165f8ea702579905357158ece92635e31928bd6d68068b3925922035778799891f7e32abc5057dc1bc71fc5c0ded905ffdf139ee572f961e09ac262e8e8e53d99fe57b6cb7d077d6e6ad92ed297cea9352fdbc21be4c4a6e1331a0ffd6f51ab23f8ca5b8dc89fe64b06d5cce198b48d3c062ee295b7ffac27b6aca2b9e7e0bd6d8326a2b119b274ed7457ec81d13aae80189e68fdabdf6a2d208abb54b638648b5d1d2ace788dd6415333a4b53262995098e1cca9807a5cc17dfef4ef2065450caad0ef19335f8e91476ee9d2cb526b57dd4ca0fd7819ced299a9f11d42d478901f592896349405ca016112673504dc05ab44f591fa4796d76d486c4897247fbf82ea9b614b41887f7132a746ea3b9219a273973b5f015ab3f4ea16bdbcb44e414c527f6ea168754c3456301892a0083749d1beba84b52c67ff0bc0404bdf59474c2d1cd925bcebe3d5774a9a2fab2fb1b35a1c21bd402e39faa347662c6b81ab79812494dfbfb51260ce91225b851c75a0ae6ffcf0f572f28d6a5c751a3900b0bf044d81f0ab3ba8a11edd113861c07364bb669aa41248a55db291eb8951cd3f7cb48939209a98222feeecf145a822020b107296f9a9f9530f24e5977a552d824661c2823ca5ee1c2f750f6e998bf431c8e83a59bc676272e24eb358b03a0859e38667eda7f2f72947326ab6dc914d13b657fc01ea660c6b7d2e44edcc0e137fffd333859d5ce2f9b28875651912a6d83b3afd2202b4d6c6be68b697789807436e7f8a95833851534deb6f12088ec12a00014b6e0278693872665b4ff88262c759d57c0435ddb44359c3438940cfefd83902be8960cc242fe3cf0b1b0cad05444d1127446f17df8f6bb191884ecc0e3da6051e9f71e467d705f4a25440e555de59d51b0f63d80949eaf0d7d24c5a3ba4796d9f93bad8c94d200297aec4fe8b5839794a0b747953844e13c0f8eb0ec95ee77bd7c78c2178da9f51931b2299d92c97ab09eb3babb0904b67a6eb208b6ae77e928de56fa63cff4005939989188eec546bc7d566ea8530b646fdcf524723d45702aecfef64814cd957cc36d877d3d088f6fc64c268cf8d1f8c85ca0eeca8f2acd4fdac4ba7c4bbda317fe217e9ffb8c505d0aea98193a60f0c2d7caa478ec2ae400d6f235e65b63bf7cf34a083cb373b9ade41ca9508877561450259698323c0b9657b64c5e3014b76f523497428580b77a46ae50629e5a3074e2eb8949b6c0f940a7b9ab80eac292e44fbb81cddc671da0183bafc28625f16357c9dc8407e62659fab40d4c42bd10fa6dd3c87b56a0b251c2b2780747b85bdccc840d9f82df7ef2c7098a455d0b8fbf182dc3b82c5f8cb8cfdaaa10661665bad88d6989a34315d13430596b3e9b864eae3c8fcbaa6d2c4fbba16d746efc3d91b03a94b7f769973cd30b31f6961f55d839974293d20e843dfd959179a5d535fb952ddbfcf2514e2465390b284299f014d6692e31573404663a63e2e42ee11d4366f0d00d455e5964ad28239c8dfc7b1d8b3e337e015a1a1bbe4fbcfce52a0e4517d02b1fbad619a4831b0483163a7e0b2035b0c671f451bb7b39f56cccee3f92c81ddedc7147e7841243ec060ebf03c1be1cb1d76e1d051f9e7bd23921be158011072008abe3edc50fb00f3c712213ac15cc0f6ccb220aa484a6119c785751ec2612c2d00fb94d7b92e6145ce742383b8db214916c04e48cc80a8f23aa7ec7637bc71a3a0ba016bf84cd71f39bb8bba05e6d172c3326d028690e66abfe9f9a698e6f5a566f6e93297442645bbfc73a5a6348c90555671fb421167c22dc64c184e7342b6a310fb9638222ba7269dc7e1b2b663b6ff93c7a6963779bacc3ff3c787d4de62e8219a6cdeeac8d4dadad9230ae87f38b585585ba9c31e6ba36f91187751146c4689f00f514bd47de1a924911aef01bef6eab123437eab778fda915a745447f0657c0d26b7454fbab6c887dc14a92acfd1ea9d232c7d6b1899e9e1d023aecb7906ff2ede32bcce10b3c8c4dc289d65ee0207fe277b7adc0a2a2487ebd1cff55d3a3f51bd44f2c9672be1b5a3539f319aac8c18cc7d7d7c910b1e88a515d521265c5d66344e975c5d237ba3521e821b129a2feca41b7495839e022870d8d41fc46bbbc4b8d0f245d8ee1b70fbfb35b4598cb292e3aaa022034bef5bce3b3b457dde8e79a2e28feb3f03cf874adf277d66e345025a9cffca0797415ad1e75742c06255dbd4e7d0e9971cc943e89c3afb5044151738e4468007b2b9a2afe2794bcccc052511877fa6df9c1e1877c08def1d086f9e474a30592c05e71e4623ee3de507dc9f5bddccb5b9874ed9895406c15ce87e959eaf83b82d7d6b19ea0c45d53516caa0f11f22a5b427549cbd19a0d9ed70aadea33440877f3a833b782278459c33401bff4ef37d5cd28a926812b57e932d183e4d0b8843bd95d8d0820ca746c4508386da2e0fc344eebb98d92dd04da2eac4047aced7467c3c7ed8a5963c98e5691140a1e8500ee9e1995f854dcaa31342b66e80afb414aa9774fa57774301d9f08363af783b6c3f2b7fc440e04417980efe8de9b5b801917b102591daaf44541469d145c32e3f56ffd9005e4e76e5127009e151c2fe9ff6498ce8699858cfec64d065f95bd6c619b082e16d02e62cf4e13c69f0fc2e2b7c3636133ff8d657ada8e4c64646e6f76f813175d714ed1ec4a994e9f5164d2e3b53cec840717f3e48412cf74f143e66a360429c29cc8c73786eddf5b162d24b2d96cf99fbaabe7aa8d6c0b21ac04aa6a8ef5f0babb7892fe28a7a8421cb451e99f4ae1a94600b17d26e9c3f10aa52ccdf64b10ce875212219b5420b83d0c66d80f5ca78fb66fb8e1652c922eceb043657991d1901a25088e05b0b19039c89c94abf127a7e244bcb3458097e600be37b5f36ab158c331ed50cc132cb9b17931fae8c1494ba92a5781282780f0c2c1394ce4cf48e6d0212352c12f87f543112951034c537d861043952adf1462d114727e02820c8c185b4019252fc710855246beda04fca6418be6fb3d38c037c2f846ff841ea7009ebd93abe9c23fa13316ac856a95a7b1a1b42fa50a5411203aa7ec24da5ec37f0a4d84c5c4a44cba0e14176637beac9aca47b677c4e8c4353a373362737ecaf1e51d48e0e1ac566dc867562e0e4b349299c628b93babfd377bbc776dcfcc076b73dbbcb8868281f6edcbcc773bd3702cab7b499e16f43b4f6672b0e383a7672aff598adc10b743a2354ca211ab7c814a311b75fad461186b9f7f57f6a864e4e71971cf3b29531a77aa7031c8ad67b3fda2e3b83c8cb3dd815e3a5b137f347c27f4c6df182967b049eaada8b97ba8e3e9ebd6b6a1caa172dfe759586d84fb1ba0f80d69bd0b27387e140471d3b94194bced3266d0b35f0300ecb5654236ea17b9b6ee5b81041b4c32743beb331c7f6a67fc0e43ea933d7bbbf1901f64ef448e0d0e8e61ca19fa9261709c08f8dd29f8f9bec927dfe7a00076f850b941a4ffe4ac73af8d88155c5859598b05c5ab2754f40a70275998ef04d1d046a6d8dce14eb727e0bfa2ff9605a0ea7044f803e151da26d695f107b821ebc22565bc97cea93d853f484bbc832caa22e5c773880f6132d2eaceaae5b2e278a2bc259ba3a41e802565e956c173292ec34a57dddcb17135f3da7bb590eb1ed0d86eb6a5a58ee193ee5195628ed68d1e20dba0fc4980554da7cd4d6a43438a66bbda035c1e228f79720eabf6c376bbeaad7de5be506b31606b88bd79f2a203ee60d52fc3751a9bcfd0d81fc41a477d7dbfedbd88d2c70a8367cba2b6e436c21e8470b27309bb3c99e6b47b136f68458bf285565c47b4b813bc5253f0a3ad35907770193cceadafa53375251b83b84d3ac53c001ca65b8e66210ead8b9c4cb835df3081d2a483813b38eb10b1d71c8535b567f4d0fc22cbbe624f43ab406bf04f1aa7b80724e978813cd1136ad4d96f401c8a2480802c73e361ba3001a746dbd2eaddc925211dd156922f570c5425be07f325486ab574a75eff93b2e2ed47bf2dcce962b8d885c022a18e0946abdcf0f58400bd0e6ed8b2f6037bab3bdbf3796af76ac0327fd5629ff02535eb7620c75045f0f0d680f03b5c3518bf7e572365d7c2134833a5830392fa68ba2b20df4437e2b2759387d6a9713faa449268b613445fd9c036f5174b646f9a01f41535f4faf03cf2448dc85e4a0b2364868d6cafd223ffc8adebb22a721ec9a6e4f8c9deb16ab3c3240d6db602c132417dcbfd6357aea51a61ce50b3ec5f446e4aafcf53a4796e1054d2503e52c0baeb6068781a3d2a74f6349058c035e31b821c329fff99bcc20077623c3aa64111f8ca87493ad9f9b209733023505fdbcfc69c7ce1e158b74daae4257da23980d4ae4f9b8b5038c88a76a0f868ed5b3782143626eaa669276c647d25ca1d95219aa5781575138f010de00794c6e93d003aa1309593e88f9167271dfae63584a06d542f95334c8459bd266c2a6bd9229c0b4fba22c15b59bd49b9ca49a8e5c576c3df63631f6712aa040b0248e68ade0b0d1f4e894eb8fea6c50cd375b849de16d9287e8c543a7c6fc3407a4ecfd1fb6540fa02ae8c7007428aad84780f9795ad30ce2f53941a5de3239a82a3649ceb636f4aebdb651cdf5712fa5ef87db9f416b7119b5d49131565741e566e7b38c30591b653a762897b9225698ced17331fe2e79de7b4f32f184575167c8a3af9410361e1993277f3ea066f7a9e470f3be5177a5cef0b1baa9842cb7ce1584db635e938605f2cecae76ec1f9faa41bf5999df1b1c7fa45f6a78abb9928cc0b8ee9f6f04a198195c9ef76b4fc5cab6a9152d3b1605b950a16a03d3919368f26a4ff3a902164c36e06840e1d512b8d5dc5bf0f9ea58c1b78bb90023c8715026cb36dd45be4ed253cac1492c7a227db59265dc7d4c77552491e68e3a0b2f3e496c9a0fe02ae41e991b3e591a25ccc8661738928011c0eb8157177b1591da8d5cac4d8b1092454eb99c44f57c8716d50a9735ed86c78dacdf710ba166c47caa85bdc2ee6b48eb8c64964fc5195abf82be654bed27337af9411e61b483740c4b5129c7d79cdb82ca3d7be6614b9f03bc6b8ff8e678ac07f8bd11f6a5a505b0b3bc16e154d14819dec626d6a74f6039993abecd84c85ee83e863f00cc0ae714214b0cbe3737641bb46b234f5857779d48c98d0213251d3cbf688aa419c741bcf43e013ed2dbaa02e6ea0a7b447bf903a34ddadece0e5ac189c16703fb925f8af5827a7630fcdcbdd3ddd58d886b9b75c7cfa50560cfbf8116fd189b7926947e9d12daef3e60deae004bbf9bd38a278091fbe433ce9089ae3d9e0b258cc98baf6452218620a2293b0b54c3638191cfce8df4c430379dda331964f03202dba250b6607bf301b9dd6d347fd1e245b96de788849efcf7658f46153d0d0dcd4f7cd82046ba2340b5468de1f413e68a94be51d73b603366c11ca7f2bde0d9f43c41bdd8deea96ea39bcfc372321d00b6a193a2d98b164ab9fce63695216fe41c158bae1883b82837627f225ccf3b7a438a402597556c7e660cc76ff99decbc3b98e2369eaf62491f84896962a002d8d66349afc3b524c278b5223e2503b09e54ab7c3af996ae82dc7c4c4ce33c982c3034236fc55ef1998ad3fd95166da4fb04f1f59e5fbcf2dc36e98388571fea281deb2aa5e93ac0b9d3559a74d532e42ace93b4900e2be2bb1391d82ee0e6807fbac734bbc1d3879429d1403d08d80a0ebfac461e1fc9fe3adc2741efe343fff27042058b0faa66970c94e6e2845044f7ecaedec4bf46c5be80593c864f14ef3e820fc5f9ea9c19c9086ef9f22b20140757ac34f90b693b9074bd77f79fbcc713b4d36ef4172491138c757825b4a506941ae38ec18244414cc735eb63a5b8f0942cff157e499c52998cfb044a6619da3be735783577fa3a61f8b3cd2c8e217ed3b2a6ae845c84f41267e09fcab3c7139d78eaff4fec70c9499d66798a01cf74e49cfe37aaa5891ad82488bfe793d81ed552ac44ea08946fade64d2aee4cf7e2c2cabcfed9d7042806ea0a11d8fc3c8891b9e7b4497080837588710b55f6e3a9c3418e224e060f6adf0575168cbc2cadaf96b779934f4a37d
private def inverse16 : ℕ := 0x8c57616f049fe9c0bca2aee01bc6bc0a05dabe7b600166c502abf3ae8e36d930377241892ecb92790ad48aaa3661211b11947ee6a2b52a21002017269d74dfb06c52395fe77c8f75a70692fb7fa3a86ebfbcfcc2cc6574e61c980587755685b61eb863c97eac7bc680ff4c673fa2863a884abb3554281546539bc5abbc81c064548a3e73c9d05821e5cc019b01936473b70230746f2e76f3419384aa244078989ba3ff78e0390af22ef6fe86fa71751dc89204151244e218472f489e760d0e2b71246550029a960f58e84a60d5c55d38afec9f582ab73ec431c8740ca414e88adaca7ae313d737e1eeb354f73362aabd964acb6caafe5159fe492785060ec03b3fe3fb4ca6ce0af9c73a5b538cf8c1bb5422edbc187fac9e559556e4e188c1f7732700b866eae4e52cb563f1251747afc9fbfb6a882c0023acc18f12d93a113745da5cdc7cee4e8fddc39a2f21989d9e0c3b3a1bbac8314cc4d58e4533943fb8d0dadd0ebabee2186b6af2472b185324d3bed16fcc5fe6a8807901bf295e276b92222b589ec571cd3e04307594ff2c87517c28e8929f370b890fb6d91c390a3a18a8108ebb1ac50b91c4596a27217f023addeee6920f5d9daf586d8f61392fc63cd94b77b5c06cbcdd3bb461f9c4348226a270b80adc48bfd412041d80321b89e7dc0c81b8400cedf00d8083ab57e959c947f7ca319251de34956d29635a4ef75088b19e2728edd13496903d3207f347a8dc35f9e5d2bb79a1a7005264c71c44655ef5502c243b13b361ec7eeb7fed4fd10533a604ec1cbe2362cecc457547df2dc693712993ac792b8eb02cd0cfeb43d6a5e04e0da284a5616d71ed2e650556b96b1bb669f7e02d4541cfbe59808127893ed051e851ab97a0033b66a48f5b65f156189cd53bfd700d59144be116120eaac3ab3ff51c273c5df76dacde67065a11fa6095615b3a95cd7a8c5aec1f9829e38df479d67793941eb088a21bddbf73a0b97197be2538d49e7675647c76b0d1abf1a50f9c2a55a438232f88009156bd0206383c907a1c3cab92f7797f524ad0f78487953152cd19871b9f251641aee9b14150e101b42afd963b028991c17f9106cd670a7af0adafd3e3f315081fc0a361c61459d97c256f512b6ccc440732c6805673d9a211dcbe8c9a553a8b8c6df8990de5a85c54f4b26e061a1af0745da70184bdab4dd309cf8c4a82ebcdca9c6048c3ffcbfaa1b7f0995ce3225753b8bb6b7687950e7bc8a3e091541670eb9891113390be4e14eb367dab5be0e8d009292d7964461af29deca5fd225b326334a0fc230faa49541e83db8cd36c8527f4cfdd8d9a816a9eb2330589504a1f6bc58cace3762e9212fd4125c54e9beedf43421683777699a4ffca322a66f7e7dd444252aaa68d5308854e2d7950a8778c4b70534d9419e4709dcaa6c93ccef604962ea8428cd6bcd11140de60a169fd1f9b39c99d025525c367135e14bbccd485172a863f8c68f3aefb9b10397553e6e5023650fe0d3154593a21f5db03b58b0abf10f2661fa72b1f2d91aaaa4d09dd272ec0b4b996533b287010a11c2b7b10c8676f544a2f799051d8a7770003298ff80e778a32d0bd92f3ff9594ff7d8960b9e8de3a8ddc88f2a8a2f7c968ab4ad6851c5bd503b54f3104035d2b2363b851cc7f37b5483d6e6df5047d0c8ce2e0b891e62e971d8429cea6f20127eaff03a51d47aac0c4f0642e2f79ec574358e9a597fb9141c8cda384ba5e86548d8f60c239331baba79ec78dee71b7253342e3706343413ce28a19aadc05cff727f94053723b0281da5d4b367a2d86108279b16788ed15799f476f027cffea348a195ce1ee69df5209bfb4af1569dc03bd9926c2e56b6a1b707dd668ac2ac136bee3fa5336692dceedcf8036b34bab5e2977a94cca827133cc223ff324c5410e2f40c7937d3382ac7794d05a8ecb6fd9f62f1c466b4b4df7e70e9f0070b9a9c489a1525961fda7c86baec419a8f2cdcfd6df90b7470e94bc1efc2921d836da20b19a3639151319cbfe7bbee0b9a30da988ee111a923d0b2b18b7835e18fca5a1e33d770dfba6af626540b74a3c868c8ef2022e64b16172b676803e95476c3461bbf1edae9baad47683a61558ec3c367d66bb7f4675c9cf216b6e82cb3375bc5e2c98453ce1a05d9deb7a560c9c382976181b9107adc441dc4f21fc950cbb1930276149ac26126de2197983e64bb444fad5ff7a0df8df2792144def191910412ac2148f47eb751938cbb36e08c1f77da2028b0af8fe07b053277fe83eb7665716a0318a6d06b44d1c32e4ceefa0ce04e915455ac7dbd9bd7729b88989ef37de4f1f84b19ae08632647609c23615026647db35df8b2618665fa15094ece2a08659707f8384ef01f91863c3e7d2ae23ef1e09e88bde30bb801e3be7e24acdcedd0b8f1bd39e7a56913ba126921ef4b0a4b0c0ac4125785709f7960163e0b3b0a0bcd33f20f55b3c9ed84590de6742645b049dcd762458bed25a09fd537fbad4cb9aa2740d68f730943b8a82ed1fd071f27e548e13eed3e8c8edcd723bbb8cde7c2ac00f1dc17914d8cb47b1e1abce4b1a3e1ba681caabe2a558374fb10509925580999b954789c45e7543b757f2ae92e1c76af852d6557d2cabc38823bff12e7eed7b8050ac0fb1bb3d88a1b95911bc5d0aabb417774afc957949e07d99b9caf22459479b1e86105f33cac1c9bc42fd6a5e98033b825796e91493f0ac97a82cadc7ef65d9f5790ac684498decb3a5d7bbd96b7e462e4ab656de4901974c4b07a990b5173dbf12a66aed66c914bdf945fa2fb06d17cf6549f8e7fc128c9d3243da54db4b8875d69d90d719d4dcf90b054f1c1caf3a2372d2164213a520ba328968cef091ccbe86018d97ac22ef98597826cacf9e97778d0fa83f9f3a08cdb491c439e3a8d90709b4577639798b0bccf8602ea165b086209fba0390d33327279ff5212d0e612f32dbcdb4ccce3b142893a0114e4f39241f3e601a564ab9b05f3975e3ef9724ece5ebddf45bbff7ab6856051b925de6f742483b36837afa56b4cb85dcecfb2b1df14d28626cb714123df780e208e9252e10de4474cc4f914bd57ffc93ca25b6d4cc0f8fc308cd07f3b8d09ec56bdd8aef050313bd95101f90190a67338e4c316603709057f46fd4f8dd83ced9acf84db4f6647c6440f89d68f666bf52636c8ec7e46a6e9ec6f419f54f6b0811ebed08c47a6f48e90528ae768260534e9cc3b67efd29f8edffd4d0cdd052e64e8ec5066cde026d71a54bf4ea3260538ae347bc782392c5f86878a5f32cdb68b297f7cccedcff4d0d89058d187f3a9ad34aa9e57648fafb010a2cd3c2b8227b808e291a28f32e5e4ea8a2d4e1d0be690629b743f9d9ded3ae56c5ad0f2c5b0cb776ea0c9e39990c0fef73d6adfef0f8882d6fec367a69a75e80a0ac26db8a632468444779a8dbcbc6b01d3105d5389fd01475dfa4fd6169894e398693b76420f6ec5a80833df2849099f09985f7877abc38ee0dd38ae62ba632bd2b1753a5c2670930d18ba177aa2394c671235158cb82901daf24b101e11564d71b1184d64512f4babd34251b4838870ec00f038cc04b0fa149867b4372a9bcae56a96be65b70afd43e036fa4f2575ca0ab081c26e031a7d7a82e055e0b1ee4dc444607f597c0cc17b03fa61d63d893c9e85d17aec136cdcbfce763a5681448b455e0882deb8a73acba968b7af8c6ee1281f94e5a53ea6669c146879081cea622aa51fa06a41f4e037c073ecc92a7093cfb884776ef715b54ca97e8f8c192a662dc9da8cb5835489306d325446f51a3968378b4d204f0d449950d6c2099587afde5d2f20fcc1fc77bbce1f1d0162e6f8527ef4b7a31667f1c73a2088239821f2c7ea38ae58fae9ee1ec714511b0a7b1a98673d7631ebc165494a5c43f1af85b6c4892071abef50371881e9d714df2e5863df4f368f7afc5c42ec71214846b75b19090a03f678e8750572038b82ef349709c789699d70ae65a194f62fe738bc87fb6cd1d249066e47a97051bb3d0716e7494153d10154a3a0c932bda424a0f2137ab30f3e51efded96bb716febe6257810ba506603f4d857758853adb0bd41735772fb186f9d8ca216f8f835d37b46bf07cb30f07969efe638944b577c35031d2d7c6e3aaf17b9da1d71e915a893d12b4f5832be5953cfec59ca9480f5ca626a1067388b2a58b0e9e1b8bd806f8ded898d68c3bb7ec5b8bf45e924b4a2129eebb23f3d57138949c4f531c344729bb1aca10f39e5840408697f1459be1258f70837e7bf34cb95c60291a43a6df9c64c7db92b66c1d0bd7d6649cb54985f43cc49cd479a5efd842521f0970f603ebda457fb74e9d5caa67280b0079a79472f7145a92520d0e20fc40c1812b4ab5e649436d7e081f73ed652c087d38b2285ae673f0f45b4e5c6b71f8435cadf466ac85cb8b6b9e41667b3270ca33319ca03460188a5246aa702f3dcd73a07c204e556af03765bf2d810edbb31371c1352f0e73c52d328a1c88b145c15a2cd7709713882b43c2ea4fa80fe742e8a1b5ec4c86df399eca410f1a304505c0228afab6f11346cc72bfe86fc02dec04e4d6eaa0b08967baba7738061a3f63eed4240a40c5638282c131d7f619e8d950c45254481b1752e959375412faf6ff2ea539ec087bf3ff1f9e87c862ccbdb19ca2d8a7324beaeeef6349ce5277e70c90547e538c7c73657c40a66ebbdb01212a94147e2bb1c4b8c3735dd85ffe058dc69a7dad1ea248fe1e3e8b39b75445aabb54b1e2a4bd91a921d6243ad8f57a53ce6d95631f6dcd0b3d22fd4eb027d28d66fb996541502852d199ff20582bec72eb6ff5d14d824abbddc19326e111d498d52d401f41129e205e93b0078964dca01046c56040c36eb149e894c887ba71195f2295b93dab0a384a0922d0199ad8fec685ed081c268ca069e2e28f15cc9de48d51a117974dac6f4d51c2440d352095cb689b87b195acbd4aa6fe1f227ffb717ee2081ae56338670c9d7f68673b37cce6c5524502bafca5749522d8544db38670cab164c65465027c2b4422eea13ca0d1da938be13ce3ce2516520a7cf49cc334c3de240514f2342d00d2019b55979f8bb3a38e3b7428557d016dce03cc410ce5570a94ee4c0dcb2495de1f0832f866241cc8321d77f705afff41ce4317d99d6d5c2bbe88c024a86b98035363884538e18db1fa772895d5f768daf68dc7c25e7b98f5767b33f679054262ab3aa55febca03c7e4855951a7b27363444f9ddcf8704dda9e92b6c06bd99764a65a6287137add52f1920cac487e156a6d64d9056133f3633037dbe9dc651cc9992488165cb73f5465f9038a00359af3c3d623e733fc2b9fce08c30475b2e3d0515733ae78cea23c3e4339f78693362b7b3a15c48b70924a403944a0a07832d041af8f416f0f778b5d73267d684cd01af6fd11123ea2c97b21cf56123c4a0332b16888f58d6e5875983ef0e4d43cb13376ab4655698a03ebed4a68a68d38dfef5fbfe03a7b31544c7793f51ea1777f72b22229fc456348210981df71d3d4e396aad47559f1e8738ba02b693b8e81a126dfce3956ced414c23a8fa4848de9c7dbb8ab57e82eb688d4048df048e11c9aa40d886ae260b99e003f75b2b07e6dcceabe6b3a2c7ae3329d56914268ff120004153fb43e34d054e097c2f80118b84197b93ca565050d8700d8a23bf6737bef7cc13b4170c98b006e03b08a50ba1e38354712fc692696f5e509b4f1b16b254486a91e1c52878ee03fa980c4774085a2075d3efd793d6e39d6695f1ae378d30b0840aa8e3954c9ce3bbe842f68ad8112359ac9db87e4d4cf2055764ef2d7ed43403fea0da759ed3b8f8791d08f2e95caabfbf17f210ddb2e47900efefc73d8689fc589c10a4c4a250da7500b3a01bed7755a75a6acf54a167d21f3f91ee5187424877f2081f613b9c828998983b01f821d00da5a91cd0f3a8ae933d0aea9dec83f97463a32b887b0e72105b299e5f7301f47300a468f299bbd86a56f5b5d398c0f58a4d7f15e729a9d6079e5238820f4f6e14b91804f28b1f6d6043a2a74b8cbaea10a985782c0506697a5764f800c0e7b1f63a1c2a7f00b4aa7186992fa9f5ffbaeeb0886479b4ff2d5e05aa3ab61db9db4164d0fa7399ef975d38d4a908dca11b25e3bdb4de2a046574c8bc1fb984548b189b20e80f1d16042bae9b4ac1063619fa7aed7b144a71be8ae3a8617279a011b55cb2ec6fd95b07256d48fb6c476899a9b23b0d9d6977deb71de6e0b13cbb48c7a630a159691edf11ee7040b44f15d1d6293b8969bf74bc890614fa96b7f5315af24383e2f35315cd4d661dbc76324c180891d7152edbd0419f7258221f08c5df263ba898d7e6ac38bd09b9215b456442b146001424b30d39caf27c692ffb5e5d974209efd0015805e7a373d92cc8d89c721187013048e2840a7277f19fcb3c6bd353b07259dd98d3a811dafbf9acf50c51191f2ec2d079561cf7370962cdb2df47d3711c63797d59be20ca2b1953aa0a05f61e9ea6b2560f45dec84d26900a18ec792332e4f6e13b502d8e697af92d5b74388cff690749b2f8b2d8b1e6ed066e9c0dca11947896cabd640adc1423c34fbaaae20c1e04502931379f7435cf2d9303992834430f48cdb3f05fb4a5bb3e3fe522593337a14e489cf4fa754aabb5fc079ad912b000851072ea1cc415ef35c9210234318de95fa9d14de54a0fe78f064ef1576030ab8e931ff561b7c23de044203cc1d718572fa759ed984af6d74be870e69c94276e30a83af2db9652a2805ffc5270ec6afddd7c5ace397663d829b605c94a6a3d3032f673682bd1db2f7e4d5bf55e3c9a5ef59c63f53724abd47c32f2ba1fd0abfcaa142a400788dc3b8fdc2be9126e101c612103eedf00f683b631ad93c5437295cb0202e8421b7d2b572685bf6624efaca66375b63e34c7ffe1188f2b06c653ad3f950d5c0fb73f8b38b4e9f114936ec3dc81ab3d1690fe5f0e9e33ee3740e9a427804225977ffcd95cbc7aaffe5d89492e6c0a49ec0dcf834ba57b1e0c18cdcfb9734ab3224535fd0b9d0f1216d3ba3f66d69f61adf6a7565d663b0a273a339087662f96db9a72245c41ad570ac079ce61a0cf43194eb8979a34306fbdb0383c8606ac392e7a7255f6e84e3bb17ed4948aa8ea85614ccb0d93aec32aa191fe2c77329b5293daef432f519040884b5b7ad9c245231fea496b0a0d04ad819464c34ffaa5f7cbb31781239c80294c054ac06589782e6bdd641a3ae6c38331083f32bb6cba9d30e2543d1a87ce9cc938fdb9728f60ebdc745fb9ca2c3a466e2dd00e4e8a470fb1e910355cb612987bec0500d6f3bc03add8085871899858faa852b1b976795955206dc6a03a48d6cf50ac12fd2e5fdf6c713d9d7fcce9662e06001f1673ff65c8aefebed6175104ec573bc2950b123a189dfe1595bcfa45a68691bcca545be58953ba2ef1ee178c6858064cb55f2c9fa57ba6c2374e1fbda32cda7359c86ce1bdb4a33c98acb628e713ea1b51b0dd653a765b46d1bbb36facfc4172ac393a4b5f05a0692ee41493037039f8f16aa0054e76880d701879a9edbab778f25a2b00e5656bc980be48d702c59c04353efe7754f9b601b524e2b615ce21e2ab4c478d724af8362bf6b71d55dfbe9d1c1714377830ef34a4af2b223942dc4fab1b3b66fbe67734082440b921cfab2278b8507a49895ef27f77032ca59fecf0d81fb58d60d028a2627757a4aaee1aeee613263ff115673b6c547583dcf51447b4bf888765466bfc53773dc54e9e77521651dda1e95b378c25a3ff8507b96f302a1a7bfd5c29d3628a862d7305179a81090d0c76b3510dd864911f07d7fb5a069264d55c4039df82c7c1887dc9f2e5355d0b41c0c56778ac4856b8aef4c1e7579241625016f92df9ea3ce2558f2896a0e158731b7a3cf45759487d6123b8e7327a2f5121189978332452ed9bcd5367027099383ce517c8401bfdab13046794d40f5abe1b846d0f56cd1fbe64b88c2c79c066ae5b69ea93ab70ce59c7adad7e968870ad0ff89d3b4eff3f83025241e09fee38eb7164ce5f14e9f8708f24e9413ba8c7a515b1561c793ed6b24e58f0e09e2639555cdb6cddbd7346c028bd568cbafedbae8cf96acb6e7258b0d9f206c888c99dd2fa67814174d7992d8a3c5eb7cea5ea1a75166dd7a8a1fce12960a6818295d23047c7ab7eec7960a98e697939f87d51e171b846ed81761bda34df805cb7058fc163137aae9a9b9a1c214a02ceb035d586244ce58e4c406953a4382969c16e9c601fa3a543ba8178fdc453c80a53bb8fa28ee3023e334fb2788d001296433f02e333d4183d6a68804ca8bd501e57530c3e3d5de79ec8b1c3aadb8ee05210d23e63ba1cc4bdb4bca03b653008276f9d9ab5f1eb57fc2288125d696a9da1066a82f2e7570cf3d7bbbbfab68d8608db9897137a6f11d39a4fa93eda7b829e0aeb29a1167844305ce3f6f03f2f04678e874a342fde6249f76bf8854f6705f195327925b83dce13c360f744c56f2c0372932ebe1de4f6569db9c2208c6e259b7b80128605fafe600d2a64a355bab6d69f0011dd3f389aef4a1daf8d9cd5826fd0014ba8c9af51571aea8c29c867eb49e8ba5df551053db78562231c7d4e6c9562c1742d3e3a45d6e6105dfddd4367fbe7d8531b8f9ad5ac2085256b6fb407ed5e31263e369c87a552b82815d2310cceb2e329a3a4b44b370477466a4de4e8d8dd9cbb0e8d55429d853bc7f1a117b6b005fc49b0e53ef997a502442073e94cac237d68c8d90c16b755e3131abb09811f1c839f53a81085885109528a123071f9ffe6992777b220517fa8787f4f9539f0d68b9a49b99d956aafcaa55a82ba3dca35707473dabcd701c7e81f3944c067c6acdedc456d409ff8c14a95859f465bb153bf043e551578fac4ddadcf274f1eb112af1627e9ea8ddf647f749aae8c173e547d525b9e0f631c2b0fcc6410fbfbf3df469336b2bb0643b955960813b72632e5e0991596f9c157b321c0c657e5f6cfa62a4eff5c30bd15f1e01841bfda1198b83f1cc3f19f2942851bbd8ed36abd28d203ac04c316b6bf9f156c7c7fe45fd6fb909ffa4ae0c01977e09ddcf308bb1b1fd760c7198969fdcd61bd7f28f5b39a7625fad33b8661f91c4ce94128b77c7bf0f71ff2efb1fca368e194375ac0f87cede56d6df0cdd67d8401b24c47daf681158d17d06f0d36e4c2591b62e0a42c02d2a436e26290d0b88a6d28bfd5f78818e3d053dac927928cb43775520e4155bd87667286315fe528a8aba15368489593905c10acde4af49cf4f785edb15c225780a2615dbd54eca5bdab519c37b4a618570958c804ca0dc5cef0b91ad319df3e6d8b40f1eab20645c8b2bbe111f55c5fad71cae0cbed4938c0712db63a6267c44d9d1f1cea7f2079f54c095533b5866b19462399c79fe06a4bb2abd45fe6f42edb7100a1c89560462ab332b6b2bfd6dfa52681506ebfb6cd230ec79c3d849ef485884472ca0b9a924a20f286a44f7c411ac28735b00e4a368e024f1558e25de3fc35753e816a12184430f8164c844dd5014d52ad2bd19e835b6636cf13aa8e6762369a20cff240e647685925644327da2c3b30d9d60dfe4aebfbf699f2052a8c406e925a45bf1366c0953db15304c61ede994c9c45746e804ce0bd40799f161682468c7140018933db59252fd8c4df6f6ccd3ba4417cd3cbbd47258638ba522b70213ebccb834703bffc632d45535431a2fd8164866cf625757ce1da040ec9d83fb9d050f04c141729dbe4bf5ef99813ab25cfd074224889f74e6404f3361560eb35bc4f543ebf391e3312048af0038de0a9ce835df768134c7e496876bd961befd82d232896df87bb5f03d22525e45baf825ede794261f78824c836d6dda5effe1d872bcadd178b16a4fbaa101225944e7fcd0b645b64078a120eae8c22f86592ec5b5e72ca80ec4cb06a32e527806003b0706a65789ce38780a33ce21cf107271f4d27bf9b13573989838d5ab135dd635ab8ad8c0bb2bf2424cff2458cd8cc6fdcf765f61c741fba623ab5ffe9a7df00d078be735987b025d9ec57302bba4d043316cded2f5706723cf4d75a0ab4c3f73bfd942e2941df08003fc1d5984ec6cd127608323e390dccc0835762c910720b6fb2c1175139aeedb1878e9c8a6dc25a03acc570880181404694d08a789a53ef70b17e851b8b39c8dd13f17149e1d5b286879446c75d7bd42aabeeced760442d865ca06d8c5cbf67b94eb86e36d9a8e4eabf428eec2816f5fa7e6b2ba0359ce766bcf55c8b00493608b9b7590164eec99d95ac7f780b0464b62df46b1086c6464b0490b436ff79bdf89a238ae43b289131d840f21c7eb6ff72df05ed356aa9111c12169dd8e9e531b7ce3bad647f9afbddcf2856092dd78926641b9bc72f499d128249384714468625b10df0ba1a24ad0b06079ba2efdb46c5fa444f22c18544ab9fe7816a24461cab573057fd869838919e347461bbbb83c2c56949c283a7e28d83e575b729486df681faaa690564a109dd51e141d09f005cafcff6b4724ad1e91fed81929d6840e1e90c26fc1c65eb24cebf50a952bc8686412b63ac96200b3d5b3887393babaac1d3a2cfc23d2c8c457c6e11afbed25d91eab358ddce5de71123c2562f903c30774ed934f06c2e58f7595e60d72619629d30921e59f1f53709415366f355961f79aadcff176b2844f29af59814e1f25b1e877a9d6dfa64b818b819e66b8611fd1790d82df32aa18ea61eea1c5be51a3fd9acbc0716a9525c94c8122c1a0c34d60ab36eefa74119c4b39dd2b95fefadfaa2163b7d3abccbffabac91ced0b97bc04aec6e2f9c25930cee59b0634a58286ef3db0bba28dccd56a2f069449a692166ad08b91f2d5e06ebbec81fd40574b95cf65f6e06f4ce8e8c554c78d1efea8cb558d4969d1e4d96a5b051df01e503fc7b44bb56f558c1ffe23927ee9d048b5dbf0af16b739c4a097894f5f2c18bd652d9d9eab887e85f69e37cee1d291c80f6f027d6acf60bcb50b63a18975a789de073f2ed67ba6bf5c1be1bc7769d894d8280a54f673bb79db613f49e9d92bbe1c08f1741a42f60438da544a17c47334ae3ce763952731abfc2948b308794f86980e132ea6443858da7d65ba19a9bf966ca12912aea8f903e0c64be59d1e8f2464aba3283d86aaa701b380734f4b3b2bc4810a5d7e969c372b3a3f091e7324be9d575567d2825db6e713f5634139b66cec77e5d9f34cc17fc1b5dc79802579d3403fac7e27b9d11641b832ab46811429ba72f766db316870d17868d1098106d15fdd8f15355524da1055cd81698f8046d7775bbfa181499db496ce653e765eee3ed21431f39632ea980466d076a07442d8894f51e8c8469f1d7b26396789d0a2eaa0cfea5c31e4e9d8ba4f5016ce290913833dc3f6ea8b55bbac9e13c60a2cdaa65cc8c335724a16e7defbb98e43fbe733a0085b49678ec8b881c1e1c7d6a6e4ba320ae0181675ba7a19e3f10ca1054725e8836a53266da6c45ac3105a459217703477b53584c15ac41506cccc0b20303b3a6aae9a314aeefcd115c30bb5e7b9355d2ee3832ef4ea3d36767b92f2f37dc7459fb8442e1c22d99294d2e45f96c4cc8b187712dc442803d669e3a07566fc5855c5947952eda25856f5185753bef0acbe6979416e0bf3d8b1dd2babb7b8cab863f4736a421176d08849fdb60666be35a6e3957177972a5a28a23be4dea022f65ff61e758c5b92a429d5b94f75f83be3f917f40e6f620e41f026da70b423e1ee7ff4785df15c6d202708731f180e938e42fd54fc987d70ab91230c55c7e487492924e88190f653293963c16346776f32ee71cb58ca18efbfe9b2a7331efe9b09307c0d98ab2a9869d3ba1d5a211250f036977bbb94a8451efc6e5ef75190380dfc0bea8e33bd36261f8431bd9e8913914437a66df8fc57d4ac77aa4a498f128287a12f6fc20ff41e1b3a122b8ec03c5d47c5421dd58a5a8cc3eb629ba427d44ec06cd9424c73608593edebaf24d4ef88101a9de9c98fab838c71aef4498df1712f6a727794035da9707c2bff0eabdc1460e6125547b92b16fcd1697b6ca4fd43b0d125f6133683d0d62eec7a81d5d34a6708a2344f3d4098b053fb71841655d9c0e73a05df4fbcb449658cc1af2115a9b90c2aa81ddac578e473d3bc653eaf19a3eedaf6e33a8a080b72aa994c499d7ce1f349b5e50aee26b1f1cec322d0ca8c0e472a5d0b7245fe451f638ad2fe7efbd331abb4780ca1d55a9c11d519c96e3fdbeea97601992f63cfac37e3f31990b488b190f53d049be989d75a683020e199c07445928827e886b0afbf193c8057dd6ac6a71c8e411a91132593b3485fd9f38cf200c35d4b49b9c52f27317c80296ca82294eae99b5e19872609f03e2ea2cd4a09c55651ef7558fed5ea34a083168f3ed4960b4897d45a9f1b63eb086d0ff79cb38e7bfb6e6771f06be7b3e6d958551a6b967b372a5a1ccdebeeff427cc52cda9ce23dccbabec8c8b9a018652bbdda769beb114740c8686e70844893bb7bd84437e2a209f2ffa39e22da4aee479e9f60945b77f9908c6e43b488999ccf564e56a5039097f5511308d825ef3169a60f271dc0a8b9276960848efd5b539692ba227a44d5cbc01eded6ae67c707fcd351624b10698d4554ce4ace910f2377e1b8b7b24e8ed522aaa914f12f43a6fb3e55f9364bf3967c0347b705c7f273a82e3e35b7aaba083b8b267dc26dd47fe6d84ff2140a575c610e5f6e56111d82ec7c135249a31819c4b60b3cb41d2bbd4b9a29d81d7a61a2f8f1d19384c47fac3f288c59a76b94746a160aac809e61d982215d5989a957f8a0d64a69aa92452d5db2c5a62c5f966509e73c0c03412b354cf3fa3ce6db9618eaad1e364f5f5bfc3b04c117e87cdff2b4d8c57752242535573350c082f6abc2fb444ff08628d22b4e243b2c6dfe0f65017c480e412ad6c43e8adce0b72674d20f14ac2d2ee5d27bf288754cb1260ce09a2fdc0902296eb2a636f2d7be28ff24b5de186375ebdc69b268668d3eeb7ff85df007463746c5a9559b2196387a8702218a37c912dd9a4ca41560a7f88624d9cfa266c12984939f5428f28a07a794d037313a5c135236b0969ab9ef4fd8ad5b14aca877ac1997c6c78c5275624d4db962787e84881dbe3a8e4a7ef89f4a09340d6c9c58aca8a32bbda857e7a3235e819509783ddeccd018c95ffd71bab7367fab2be9285194281cac4351ee9ae6a3788449df4075d5d325ed87244385baec132a6d668e3c8e360e153f21884eaf9f404abdabaf83a059ebed07bd73b36a5e60a9aa0eed9572de91704dbf9886347be02e7205e1df69dd6721e80bbd28f33fc9639caf4091c3581cfbc159846acbc26eda0d00e7342f5d35037b06e49c7c746cfcf0a869889c2934cd07453f41dae1b793ed597b642f4c7195a278407da0128801289d7f19172181004420004e722b45e1483e267d1db2627fdb5cd4c0727b0d4c67e9802091cd3c225ba455714cb67f8b594fa5b9b2f053b3a18f03daf145ee7aba931f39143f72f90f62e1fc2a9d53bcc309cb55cdd8713f391b108053cf77ea0e0c33e3e4ef136f925e9c29bfb46a9c2933cfdb40a5e7494aa2e2036c90860bc693d6d2352335a19daf51bb658a52432b9624fcab10632e9d0020478d144cd80b995dee0562789875e66e48b5318f7148070408a26dd30c2fff0eab4388a7ffd5c8ca5752dcef5b514a71a88af9d0998ba6a3a6d2f422042b2a431317ddd6648f2ad4fc1540830dd00400542f6a6bd1f7be24ec53247ec2d02b99aa152ca51881ef386b50f9c23ccf9f443b3e887caafd6e3fe847341939db73e8ea5cd88154367eb4aec7bda5517bf4cbfb0244266d18d0e963520451352e08d2f821e4e7262d7df864246dcaa3481680261e55378341d873a9e66ccdbfcf1dd3b43b545e27bf1611a1bec26f556ce1273cdcef70e1a98e5ff765577a52899d2e69462ee54b08dda249ed2169dcec0e78ec1427162543bb36576e11fc99bb44b96befb1d9f25e7afdb37a262fdb9d4d0747dad951e5e6a59ef250d176d476146b25e787df6e3d5f63aeebee3e7f68dc694f19b5b8d08420c972ed576014d11ce97c05a50c5f012bb2f2dac49e3901f28b9d746096abdc776a40cc3c0a0d6fa4bd4a62d0825892eafac5adb5d10f018f9654f374d9ac8bfad3c4ecbc04289f39a25a54ca6de7bd79de106fae1104de3b8e1e9a3a3ee1117c903c94ce4be1902072452370a0f0d802545cfab500f992fbd032497beb753ce0b1289c4e8856564ebf24b6cb02c7e50773a25f3430c19921cf0fc745a90aedcb189f4ee787a53661e3ffbae20eea5725acfb873543e383e7775045979fa4d68d09f82f76bf0b6ae6ddcc672a7c150554d611fd6e9c6033cd87de1e8d7967680403f0c8b9c8baa8c5e7c362d18ea4940a0eb88dee811ca4fefb2ec6c5b0ca3bc91c46be9cd7e7d032019b117d19f3c0e30277e8ad3c54235834cac90c25991cd82548c09337474edc7176fdcadf366b4f852976cc9b6398b86da4a15adfd99f1f849e47913bc38da906c1b7be247ceb9e311cb7f04c803f44a741f73d3428f539629465b67ff1db8b99f7016733d294710b77efd9cad271dbb8d1e6eed0bdc68cc39e497ca6393b5b1a15715e17c944e042829687c83d3ee8b23212ecc12083189dcc0a9105d5d0e3573714489eea0c190e7854ffae3933b38229711c2c185b383abbcb634c2cd89c21cb59091e28b2f437e998053da517b11f770ae5615477f78bd422de9327d084392496bf60fde2c78c0a900f0cd5eeb67624135b51cf9ab6518a2ca79e9ba8d3e9b3f50b104474233c33897a00a6fb55a2ed1f2194dcfd3095080c2e61814a816fb012d5ad857902ace90917a01ea0365a1148d4f8b751130b4b45a6c9b29f3f2bac253a0b75b5563cc9705b9f28501eef6c1d0a8150fffe56e24fc7720c9f8d5a9977238cbb2a8218659a1441f661bfa764ebd64251dd8207dd5cb7cbd2c0ff699bb9482edaeeda1540dcc40c3bcc4e866ebf27d489b7102dc9e6f722297a8457c4e18f75e30a066a71f3776afefd3592cd049ceadc19fb4778888a976293a712fb4a049351843e7c97851bdeb2b9b00efa027cf309c3ab1c1fbeb5cdfdb2d8cc3c29afbcfe8e64d8809d3bcfe6d810a9be215cbf183114a336f26210ca501c087951fa6be116b09cb011b31cde00f65b5e95e732751ff0b7b2caba13494e510e86aac47d55370853be92862ca9b572893f54b9bf8c53924d0a743dc63b7111c57a157b6c88142dec98fba04b6d4b266ba50ba5f8477d61067af9e705815243e654bf3dcbca59ed31e6d9399127805879269a2857e0ef8121b2c0b0c75584aee1e6b75a6367c6d7e5da2bd0388c766cbd658ff21012b2a34dadc2b181a65be175e3dc2ec6e9a128561c06bc586ec05bb0b9be2ae6d2e1b979469663f2d32f94e955b9159b1c171eed533011cc14078a940406bebe1d3a85af9407e59f8616281ed17c23791e1feb85b72439602a09de19e51f1b8a9be86a5cfd4038661a3846ee5baa250a02533d4e3d32f9a9b9e6bb6e3ab045c3d7b9b6e2912a54b72f6ef9a43430f6be7add2af026dc790b2a19c69e03e7480991b51dadf8fed94c3f380040ce40bf2c253ce5d48c10b6adbeae3ce0e70e548ed70978bf71ba21d55c9cfbbe8af00ce6514f05c74a5adef4a728fe0f3c0c76d554413570f32a5b513771b9c117922c6bf421512b5684fc0eb2d82354c5b73c91d150df023597a445b76d51ef026bd0b26847f23a3bf64ebe4675e817addc564b3024550d61ee963dbd328ca6b516ffc6f73e278d7611ffc339b9b60ca07289249f50fea0f4ae160e9196703237cf820b37771ed925d6b46c2952fd058005057d088ac2406406a68170f31bfc0659bb0993653b284fa33d1645c17d36bb707451676ec2335f6286c166b7053fcce792e3b0caea4283113baae07e7c44d7333ab62a6ca28a483c5ade26436a9c2e2bffabb01e3da05be25fc4562f0f29e4d9f66fb9ba0d2fc3c49627673b959dc54f66b32e5ef1b2a828c3a88cdbd9d5eca92c1038a526741a61adeb6843ad939842fefcad3e600f24155c1b2eb66cf91f0628d8102b6b7e137752c764f5a8cba4e7fa92dcae98596f28955784643d9a069665eec9f8b190cafd00ec0855bb4cfa0f4620386be3403edffd3fb22ab088bd80493cac52a5e5d43d49bd548dc57ab98e947d55bb23b73c651a13f6d9c2acb4bf2be09b769e44a09cca8f7c39cb22777ecfe504d9021529eecaa9bded7f12caa2cdcc05b2d8991c11386ae8cd9bf44a26a7a37554cf9f61112b0a29f044194c6173b8815ce65a5f05909a11bd7ff05b02312e53986aaaf216a85dda6044a81e68b87467169b8104c207fbd45b83406c424b90bb5d495f0271f01e4f10baaf551c285efabfc0265ddeb7612ab7854aec2b02153124487f5b9301850ebd244001d33accaf9bf17129919d771a6ce7cec0bc48ac79b97b4943d77a723c5ec318208190127b8a4e041ee47bc44f06c30ecf8df5fe6a73a810f56d9377e48e887c3ea91792d21a0c81bc73b18aa59ffaaf4ad15529eed222b0f8b1ec6b238ec4047cbf440d5053e24b7bdce938361e4e4411339f15176253e0681fc51adc2788c3eccb178aa599400919072a847e682eec68e0f9101482a76fec586e9594a6977ed692cb3268bbfe4c6b6ebf6c6ca64f6951e6abcde05e0de7cb5047fc0375bcdb6556b16bfb0900f57c81848686327fbb330f91b3234cbce6518ce53ea3f6a26140df34f8564ffeba19892f5614cf4ec81766bbfaa96a0f7f8436d83020631b292517f7e2fd1c5b11da6daedfc9a84b7aa5a3cf8e2388a68fe4d3be3232590aa4bab8187666218b583dbf260ef2b02f68245954015f90a507de9683288901e0c8331b39ae1fff94875af42bb6f48b35ffb2faa9fef1e15d07f5d1d6737ac8f573be4a13af9f41ba725512745cd42f53960685efa0242b8b2264f6e6fead13ad4e921e27733d0f6fc8ae43f0eeaa3ead92198a6ab73788958adf5158caf31508a312329e49d1e13475561ac0e2ef58946c55a8afe29b56b371bac7b83850aa4fac7d0013fadf280159e4e32f412c435fb6e03ff8341c697ba39e426a0c7891e2564f45bbb81af311ef92afacb10848405a4b2784cbc610e2bae36668bbdf20d94c4f1c2b11cbc6bc25e4f0e66a4a74d7c4733363e9466e45f2d4f04ffa32e2b8de587f9c7c8f50cbd5cd560d329801f551e6acaf221e637fdc3fe2bde788084bec344846a020656c2acb5536ccf144a8e5c6336e21fe12d6233129d1ba131d6610cf80200c336249315bb297bb16c215fc61edee0e1d613135c32735ae2da903d5df6b3c38f31389d1072e80aeec525ce618f6f0235e0360f62d3056ce967c7db7562ec5bc385c01d38713c36839a2f378e67664925ef8958254126c6b77f019c767c08868d217130fa813f0a89c990da24fadb2a9a23dab80ce8882f886d788d9ed6cad03e15f281944bf2e88c07613b9cedfa97816f0cd5e5c8656f69c0db6663e7f39fe226baa6ea0be751add07178044bbcb2e5180cd04a63d20b0008f555ce7a9829f808f79b7642646b36b97a0548064392a4c3e954938d1edeb1ef59db5c6feeecc50fe62f2b6f617f06d74be413ced9bce0981c449be6f89244703b70fc92b2c4a8689069f1b21394c0436a862762b7fa756257fef4ef94fa30d492cb386e2e79f645222423211f234e88497b3fb07b4fd032dff08cc991205a4739f9f1fb1477934b489f7dfc81d7fe41489d4ec94350d01e277a90240f870877c2d9dbb15cbf72be457d43fe40e5cc86900598adcb0f25c4f00abbe015eb7482f0b4571ce770645c08fedccc13b120fb90084ea2d3a90768b608955a11e59f32fe74fb8b2c5d49bfb58f751634424b2b67e7a21efe3fe594a0cb233ef83ce8b41f58d593fbb910a874228f1e96b7d67a381185ae3631bc1d0e18756bc3f2c861a08bbacf8d42d4cfb90730f7f20167172857849eab1255b9d13a827ef40432c1e67ec87d0e159b62fe7b1bb025d1f114bb272c1e554022b361c9962c09bcf3204f6ed9594fd768b5fdbaa7bfe44398fbeace8d64e331d12e611e26d39a281159a5278f23f479f104dd837adcfcd27561b9871bc362a2f70b0b4a519e849c96865b097a95865eb5c849c17deb511dd0fee853015b15e09cf07c7fa38fa03bc031f718c9546a5f6477079db3d428d1f087efa3c5f220915d1fbbafb56adf510a40bb98e0b059f42d8160211a4984e69d8a39292d549bdfac6991dc7946bdb2700c4a56377c48689743d9cca8f52e9b6c2587fda8c347eec35b8ab7616684db114e9631758a15ee302367739abd00c0ea8b97312276dbae8e88eafcdcfe40883f85df0b28c2ecda07f5b61d3574581e14753481f11185df7c263a8490469c7c003259274f68f1470977aa8d982498d2eb7d04d6a7b6b468a5843c7d866d716f0f219e945cddaafdd8686acaa076d70eb0a9dd0b1258559f8b7761fecb1808309d9ce5c0b4d188b42e8577b9981c66a4b6f40a4728106b42cd4a9f121920bef4bdeea4b7d71acbf708ad536910ea2c3aa6b1deef32991a64c5fcc496935144c4de09b83da308e03657ca37a91b66c99dabf37fca157c54601439bb9a8a8d6b8550d8412ca01630af538db6d3ae61f34bea486e488ef9f8d32814c31a6dfb54f7da26da0c260d3cb5150e53feb8bd4659b9d08504472f1e69294a5e46a0df96e84724056f29b9718760e8436bdf4f8599406fcfd2f86d35f48110f967213553e234877cf8d9604500f5336c6a62ac7cfada328a0b8a34796de408cdb8797a45574a1fd0943b316dc114153b28af3c86e9cfe8a51a5fc66949c915c78670ce1ec9effb4fdeee77c420737e6aabce3ffaac1df1529cadb2ab41ee3dabedacfc5805e210faf59c46783fbaec04a0e61585e7cd74607b5ed7b5931677e8a4081e3472ac47ca9cf79d2bfeddb12c1f05138f9fb0a4da4cefe1913fa7f860a7e135abcf7bb600d3ff4d748deb01d7fe4a378a9971ac0d5279ba834d0e26ca1236e089fa7e6a6ae999be28c92af3211e86ed13b78b9bbfba12ff116a479f913abf256cc12a195a0e275dabb0cc876c84105380efa4a19f0ab1aa7e17a6cace53322e04a5e99e93780d7d11062dc2493bbcaf411d827ad821209f03c17452d7c84d2dbf528b815e1cbaffb3fc9b9eacf7eb5dd54a9d060c3942e4a2e1e53724f9befd6a1c2943339818efd762ef389ebac71ab2fa12951d6ee5c1ca3147bba1174b14b85eb5dddbad71bd71b528122fccbd65a4af6ad056399ad82574ebde3864bb290d59a649f4cced4c94e2598a3f50a90aa6f5a76bc14deab2dd11e0f27bfe0bd7255a3d32c2777eab7109c9bce9d4143559c1bf3501dba72ad733ff4a85581d09847e0d8f7ed9624686b451d4772ea757c3b7b688d28d1bcfd292e3529d51dca87dda198e17a0353d8cbb3320c00a755d1ce39edbbfce8886ec993b898cea0cc67bf2da2398fd662315c5618c35653c05ae1d4276b4c9ada371a0e3e66c53f04e45f8aa0866c9416f8775d7d72a0afdc99106842fbbe171c4aae4156075e3ceceff646afcef4ba1613027f50163bfb7ed5dab9c774125f260e4be8c599e1c12d16d296189901a58e8f2f8cedca451ea6df3e4768f5e02bbdd46d7483ef32bf2f8b6f190c99327ea505ab2df4217aa2062bb33a1c3c5ce8d9aa05202f80faad9b74c370a04a3977e7fb8a1bf9050ced999ea86b15ea1b62c4900503d2f0b127256b4db39cc8483a181d1e5a0cdfc8f0e0013a2912e9d586f342a9d9830db3bad73400585b6d6a3f2f1e30f5b55c63ad2a3285c68d867ef139c0ae6cc8c700850fde791b1bcf76acfc027f3790b1af47029d5348d6e27197a06f80a4756a3251a212020afede51e7fd713551d25720b8285537d7564322b31ff7a1f128b6fb4a38f037c028d81128b753d08f3e4db6b71d4575f077c320d8fe19b9899e6523261fba034215cf58385ec6c5e7d95f7a6204d542faa21e67e6f58ad0593568f36b1fe560bbd0a486fc4c75b3fd7eff68b08850a4a2f353361f69b0e644f3b2da755920935d68680c317c79aafe05c44b1078520d62284ebe261e5013da3cefcecb53a3787df1ec1b30234b976d698823ae8e6fde09a0765963a01c9704a5561d9231d059a3355da1f92860523a3c018931c98579771b9d88d469cb18822b448d0a60862546fe567e6cd261a1cc182c0e17522f7bb017117763ef3d7ec95e543351c9af5cdc78605715548ed6c655ac763ccc9f9ab80f3b905b9e465c2de98e990edd0a81dc905ba53a447e7a07123d08a1fc7d7f98a89cddff317bd180b2b0cfa7c2e85b0cf623fe1184355d70dc9dc9d2a940f17523d2a6f88a05ab3ebec6bc0708a7eec810a64e7f3057530916423fdf699fb72d38e15edb15efdfd13f2fc0395a2ab9653dcba5a49e880eb7d88b4b17d10ed6562b3d1a530de5bd4efbba1ae02ae4448838980dac44264e6d3fa5e68c460c94d8d3fa135b1da7835d6bfb08a9c3b98c5d1606bd9262f89e2f6eb4fca70d1d36fe9942001b61a43e9d9b1f4a9fc153806628911e0a300a51da09edeefb43dfec142cf03f46902d0da1d2a0da8d084567472ad650e0b69e8438eef034b0408c85a9001ca5986fc5594d0a0c2c1b102424d025cbb5b97c81b3873f91837093ff001f0c59e5694f025ea35b40dc39d8e2c5fa6f565ced690ef79a4a5d6fa9cf8d40a108ac7efcef332886a814e19febddaf6f1b6350f8f1393fcff8dbba569cff08c19fa5602a85128df3984e56ee37c7448611435dd7e8bf83c850c054fc4cd515a35588d00fa24ec7a94a9e2ef78eb80686349c5a76ff5fdeb4dd5dbfe3978fd3a347295be8897df39b97660abdc10f0e676436836adfa62e1628bc7fc2fcf3d263c9e62d23df4d28ccd323f16aec0217fd9b4f15548ca4f71d37fd083f8ed1cde778a339b882ce6ba1ba238a68bdf0069bfed51c66a2ad2702c0375d72e0fede41255b572cf435d40af22144585efa6624cae737bf432ee0ce42a4146faa37678372b75063d5dfd74dffada3dd8b9df92974813052d540a14ad316079783c46c526ce48653bdf76c90fb75e41e692f58526a18b5fd0bac9bd9f6328ef9007a532220380fa7a56ec822e4e29f2fc5eff8b40aff31515a6e8b152ece77c4028d2af1360d6f8e31d692ead74986b86b44c4ad17c4bddbadce17a4d98af0e6ac5c6c4141dec7bb18892ce8cc931e47fbc2642f9e364a66ab81a7678ea170b58fdfb5a27c48e137fb22932c171f369edcb2f7087d6c6e99c0c62d30a6958314dbb50a2afeb22c238d890c233b72f8b0e809a767dad7b1ddfca322b3b441ecd23c93a6729fbe41cc7183fb8e19d9f81c014ac746c4cb543dba42aad8622bdf657add977077ff6c9683b13a813c9c9680751d2a9e0806658e3bf26cf0728a016adba2358471a1992784c2b750204e7899c84c2448c5acf8fd9f3ea235e2c6f6904ae6f75763dceb56184f5b512912f5452c7b5f25656849d4a32899b0e95fb9eb24f1493d3de8aabbccbf601e0c11e8916682e4251b116543421c22eb5ea4a7a52114b71b77738998d6dcdf17f9e5b0e8da8d0f3d290ef3eb66bb7873257061e645568e438bb72cb9e377b035f1dc3e229a9d7b3cb45c10b8bde98b8749108106dc0e5784b5a0f46717a1aa4a340aa31eeb794ba791672a8ff6320aa486b64e261db125d01b629352ef16946c78d98198834f963a3662b7f903f7cf8619dbdc18d587cb212dae4c2775e97b51022103ac8f1316146aff876c93b9ce5bd230f02b6f64c85b0bf79cf09227a710bb68d937b53df033b94f402b8f5b8e1d1d3f93671f52ec42a39582bfd808e35dedc8cd1a85263cc5cd043f050a970df07c9e80316e8ddc1210e803d80456a014e915de89825cc8a0647b0dd73335c0e041705b96eecbd7f37e7db8f6518e352e919e816dc25f69ab1b42877dedf5740a6a9f2198f7ed7b0a1d0d1c879f1962c1f62f2d6e324047de222e28ae71ec8c9f5471bccf7a18569cb456ddc485b829fead7ce985823b875de3e1f259c3551026a278e226b06cd42ba824efe5cc48c9945eabbaf56b785d0691fd3682ad3c176afc0ac99595d256a2b7c0ebdf85cbb029adf216a0135482ec76ba9020af85614d36b58b1c8f0979c3676a494defd5c22c928f796eec418df56bc5a803b2e670af328d46af4eb5b9c87dafa5f31bd73f67ca5667133b93867780af49646184a8c1491ecd847bf94505d78910fd1bbfdad0cf2f2837693d324192572f13e3304aa71eba655c66f984c5b470ec663ddd56f034fe4723aabca5ea09d2d3fac9755f90687b01b03d5972ccab0a9cc8fa1c81e6ed98ec8a9f66058a8e3d7d2e7add3787a058c782f9acba230cce9118a10598250a4220acba8e04f21d3c00e87de85071082f3991160933198d33e167e15fcfc18bb44676c02614608833f1f13535e28479318049055ca5d137cdc73ab2e5e245111b3c5ff8e98a065635c7d68a5c66f1516a0fa26f9a998a9544054bf13674b7042e0a3962446b23d2cf4887a0e2b5ec28aa7d8da041a7b654e7778003afede9c1a76c6fd77171064856fb45282242a7b379c9392f5f512eb368c152df744f32778c22145989ef58edb9f7a9b6991176c3aa06d6df47d923a9bb5e5375be3e180c86e70f4ca2554e921634331bc592a5230c4d7d031d3d8135b6a3dbbcc4f03ba460f56f66a19581ca070cfea928a6b5e3563a7c1ac1f7433da921d44b36d87e3b22d1e2f3e7a521aa6d089c6b886c7d605505498e0695822d18131535e638fdda362569ccce96933185d1c4ce19a38a92df3871b629526a2f1a0fd9f3b3d53bb347b8f6f53a03c12b5a30d7e3a6baa920bdfb6effd3ed195be7b2f05226a676d406ab2ea8f261b8c1fd705f80296a28fee72d0e63319011eb1336a94cac2cfe3417fdc5169f46a64a3de958b77273e74b33c231a525acc014150ab98ea642b7be853bcbec29b87f2fbc9e59a127be59ac4413de2d0cbc54d0146cc6fea4978ca9e55219a0cd362539cdda8d5144476c681edd223d66d87262727181d1ae2e07e3d7d7715a56a10996780ed4c5769cf1f16ba63dd6a681e544c07a54c969e8ed32e4fcfcfd492d1c7afac72b5b646d3d9093394cb2ed6aa1d5a1d7847f3f4c68ee2b95d328d248aac31b91619e3d6d94c7259baaacaf65733b8a307041d6f109afc59b193d9098f0ddddabe03d4957551f4810d1d59bdb31d80fd261f53624da802d313da63e4f48d0f99e3273b2ad44958042cf0e855d5ec0858c6c2474baf9c0de6f59892317f517a9cf6d083e70f50512d9f9e424ee2fd80e090ce9a59246ef0fbc422356f2ae7ef640b052690a6fac192003fa2c58a8e72abe212d56c1146565f802a79fb8376117e784bcdbd015220f91fbe2a7c989152388d93a3243a2e40311736e79d86017e918cb1383ca1dfa893f0353dfface41f7d5f1f2738c3f3f37ac96502a2252f2489158f35c64999c977a8983bcb971daf1c17576cff02b5fd0aaca27cfa9b4e3b0ddbbccb1534e5756c53bba5458c097e6a2d26e1c7be6d680406e17ed49634a035944fe541b80e1dc3fac2fba86a7419fa633352cde3b6243bc084fc234eed72e845a41e82bb0b5d3bc68d5045d73a94cbcde9f3fe9981bbec2153c9e5a45cb4ace73418b0d4cb81f5ac92f2f1f03451782814056191cd4c7a683c1476dfe472783606aa6634090447b76542056f0ee7612acb3237db4b873582f2e0c23faa5e54e6ba1fdeaae36bb85ad387e89161dd37dfdf75836f3714f4d95f01571c2ee65a9a6972348b3587662e6cf1635b2274120aed48f71dfc390591973d5e19eb78e01c2f57e9b0e99488b8a2ae8d49de0edb60ee89aa9d9f08a65f838c025735c0bf4867cf36cb263f9bd89bcf1710f2beb57c2d3dbdc39c62d8be4f4269650ec0776716178045733c3a1cb8868ec017a9ccfe45ef2027999b988f0b3ef9828ea7c40bbd5256b459afaa06d620ab3f8ca90bc20d020861c46d11a5b435401ba71c5b594d1ae8d37250efc2ce57b072465a87750bfd35406be4ed394a52836c2047b0d428903bc9d2810e10cbef81ad607624cb85a796aed2f42c7972ca9035aa757c038b75a58fb06b66c0c6b73a22703a32d8d5db75e2105c91f0ac8642629dc4c2fb9e000b97caa614149d7a8d65cec6fcf8097be4ece5e0e3f70e9577c557077a1bfe3e67d965e72eea261e428d6e2bcdf0a79306e38fe1857311748e3e8eb343a43cde977a03e15b890b209ee8bb97e1756e369ce80d8567df9cafc96e2e9d744490fab3d92707437542bd821567d9ebcded84db0fdeb4aa0a230b098b11ada9325b4985aec67f7729b7b8a8117d39975f2a54ac987f26586001ce7725e0e3af05a7e08acbc031706d6363a68c8c25e2e8bb1e7f234b44c8ee3943ff021e9dc1284a076bbbfa96ef8b14e5e6f5b671acf3479750658eae85ed20d847e95535a4948722130cc8e96a41512cd0da912ffe78df665a47c1cdc5a19d510dde572e616030d6ec6233ae47ecb3a7ae6bf3e8a294007a05e1bca4f6913a7015eb214ce1f79c6bb9b2f1bc6abfae763e4207a2c7b1327e5c0b474a563cb27b85b044b1eaee9784b84619f46d3824b96ccb7ff410832ea4b3086312b964827f79e41ccf023100a0216c78b3b5b2c75b5f9c823d1ba064b8abe5202dce746169565f2774c96f1114a02094fb83d1678bb83fe8ccaad82a395de703fe838a0e16a0b707d5590c12a218b77d797f9c4f34ab342d603d2f7df7e34d33440a405ec9a3a27ef74f0685d6fa72b27a2531f786403240965cd728c6035eafa5075413624765e884e5b2b43335f2abe0e8c81d73e9c01bc34946e3bacfeaa276585ce52d809a0cd7e49df32237a9c310b9db49e59f7c30f80b9845e883c621356e2f092a3a76d3032baf71db5ec89e42809e2a381075a23a7df3581788eb41787c086e82cb4be1d54e01fa6fb3bf1487788743351ccec2f3a9d22268c8ca7e5779717ecb5a687863a26db2d7df65127f15570c572ae79aeffe9ab9fd0836f5bf0362ffc2a9e82093d7016b2b9f884937c36d3d8299b35a8189af9601f80ff32d41c033ee1be4adb8fceb57a509add378c366e47084292137829c0adc57e238c31ce95423c6900398b14cff59e67e9283b155777e7e4071efc1ea27703aa1956d4a3a82200ba5dfe91b33c0ae18f1005e727ce0542dc232980ae98e1d06c2af326c82e70fe14152fa03267ac3890393f310aea53c55389f8f6425d9c0bef0c6635abf472b1efa907b4d8fc658e90a91379f2015cbd5abf3e0978f0d5fdef84d8996b074bd7b30732c92131be83bd61ef2fe4e99b642f3cbc482c39423074472c0693b9b95888bfe25eb369b4e898668d3e405464b0cf4a992e14588b8c85e9ea805445057d541de85b7767e711698d04c4fb9bc625c32feea470a13dfa950b413272632dd89c0742422b0cfdac62d2069d3bdc6f26b3574bc39a775128488e424a43e8906fa525e31f31574989008e1df3e6eeb58d541fe56a824c73d27829150566375d79c1ba6774802b37a90adac1a6ecb0b0435218de718c162a3ec2517a46fe7a70bf47681d1ceaa3bda5c730fbe2891fa8a37a1e9bd6d58664d4d668705782df7f14fb6183e0c0e5596ca4187c9d067aeddccfbb71dc0f632f3c3a8586cd784c2fcda0fbe3028337fd41de3013155da3ee16319ac64101816b2b648c1bdd50db900ac1e7ba63754711b430a5d787ecc014c9e258280b8c37cf9c9b6d3029ccff641c25c97a461d13d781f0a244ae6eaa512cdf91bb91e5da85b977b9f49bed03fec783612f570079364a6cb23390ab9e48de6c14acca5b490ef8d6299f4d74d1bced5a5cb096c7709cd1e03604c04c4e077ddd2026a5e98cdea5a200c20567a5c036c21d8d98a91d8d436b1f00a9a67a5a5a6a0e2997ce4f47ecfaa1fe97f728cf188ff15d15ceb033ac37a64ebce308197d705779a5f78da4b76ad651e4d95192a1cd89fe280d00810a0ce82d53d1029e4c472c4b9c66df0c53ffc243fa0fe4ad65b37d278f4c0a47d688cb29052a04347a2f70323bfb2270030ac6e14f97d480b410be9c7e6efaa874bed3a6012348079c019013b694e01a4e80d8cd7b300a2577e1e45d6bd76e8e6888d5792fd5c1fd500f89b09716b64c04973a6837d1c41317d963812a4d8153127ef356986b0fbacef60fb80f9f4200aeb40f6003e971d15ece46c2f849eca5cc6c8d63549226e54bf0ce77579b41d10328d0d175c5be477cc71cd7aa9b184298a4df8ecca10663b58fe6c14df1698168844f3708c407301519e4255eee51c03cf776ba9ca1eac9da014ebfce14153847c3ea696b86910f1a604262aa18313039a7c943e7273c0ce84bda25bef3d76a80b7cad9fb9665521afaf26af03703c5d64dc60771df32fbc3ab6a46287f389279d6999556598f743ccb33fb0bfb3ed232826b38f61b844a7c2bce1b8907967358cc7d42866edf603524fea13c937002e534d0636efb5f6902e00caa777a002ad09c69e9a00dad6bd8f529f2e059d57057ccd481da82be4a2b1a6f41a3653f615bfe46ad14c4bd60875a66e69197e8eafc37d8f6c63fde9231a7c258d2ef750438dcf49cacd89cb37584cd6134aba392080a81faa1e3f8fdb4d7fe2216237911b51a3c45d115e16facfd472178bf78ed8abc929d1ede98a8cc5d775c130326dc3bb7662d82c649c2923dfe808a73d177848fc81754b24d6e392a831133bcc880b455431af86a7b24342175487d4aac385798e43f1971944f9eec17bee83d1c0610afb9e98a9479f9590b45eb3a1891ac459b50e920373b2a1fc0c8d4143d2da8330a418bfa500a9bb937a372d430b55fbab46140b7049bd382fde5652c5d9e510cd8cebb801a9b79c86e30dd6c23835dc6608980fd07b477a317af25879500a35cee90d1ddade1e7fd9d7fb25bc49ed30773b4e9bd36172892fdc9776ce53c453a91cb7cab22dc30237698dcaadb45c755c5cf0ecdfc71ac5766a267d1d54fb193d31ceefd0a5fedd3df3920b1e8ff470e798d04f7b648cf27109e8cc010f38f244ac0126a13cef5c48b6f771ecda3145d68b8dabbd9fddba6bda116fd71e9c950cdeeace8fefc50cd3b773659694f9a6ca53cc1955e4a853f0f676a054f6c3adeb528c2857bc183aac511aec883a0c025bbf271479eed3c5efa43226a5c43db9e0e9e17b44abe2d0e017bae5ce92bb279b3f6e2bc7303d722ba706316cdee3f1989fbbfeead48a073f23f8f3741441f4c62756dc113dd6370e1a8be644f8ccbdad499bcb7883b25225e55df5d1560d4e4221854d8db86a7e86fa69e46d50bc2944056e982c565182bd0de49205500e5058e5e1662d9f33eb62c9f9c78ebadc56ccd71d63a7feec8607de6033c1e2e36de1be06cf6bcc957341c9fa3f758a50da7053ea96d444c38d7bafd3176f094dcf9b38d6ff10343a0cf541d4a34c72a9d27c0054159366ea201ec9021bae82477fbdc3832a0208224630df2acd0635feda564ce42b44e84cb0c0f0b9f7f17b2b071bbbc3550d2744dc79bd28b7711b26aae0b5beb3d00e6c7f405170ada157f037bff2729a343f46524830df4c81a77049aa4a46414bf0b792eb005d5bb67746d4571396335f2a742e2dc7e23b25c8eedcee2650b4d8c13ab9f00151c4f92bcf9507608a8773e797eeb136dc5745d61a39684bb638abbd0b5e1aac7b1c87e63d9c830355ea538ffe338e67d2724a571d799ccd7808d5198ce1f0b58cc3147cc2d51e5f8cd7f63cb57ee28eb160fd5fd43198ac168c58c4043e586de381a6f81d0520593dd65255c496fda4032d944763f127e5b2393ff01062a1015607b9a390bbacc8fa30885ea32e32c6a18a0831fcf713e2fd8a5ce1ea5e85256c213baa729997d8ecdc3de244eeb835fcda9ce70d265b053b2d78e7c806ccb865139f13a8d601a29f46e824bf43a2ae89ba0dc0b69856e4af2af535ea9f526a20273854d395783580a3d616575353ff7de4c9ac3a3cd4e31dcdaa5eeb79ec02a727980afc677d273033fb6f10421f70dff8e95b98fd329215536455807f88c72cd473f9f573bf8fba68fba3b3fa0ae200266ee1f96b79816d941f71618e1dccba50fa6edf6530e8a606c231817c318cd8e2c67e4e1423a56f50cc38dc1e81f89023a5a9a6e26b11ddbaf77cb626dfcd96f9c9be50be3e58cc2d167550adb75545a0b226f55df82f4f89a4fa3a34fe6ec33c2d48a6d9c03f6c4249ef8b4220c6e30137aca0fd22f9cdb986d0bbf62565c54900120c0c0a2769a62888d7407e213b370e06d4b955abbd3695337a9a1570cee8bda2deb4d017b4e7e0fbd24a302289bf35cf005a4d1b6d3ac09b1254bdb061609e1a72245c3f102d7b884776bc72724c0ce6980291747e8ca69b375a0625c07d3658cfe5f8241b4c2966412cc4c4e1c39c2a2ca8441ea64e7ed89c437aa82eddc9bd3c07f151e1630781592e39b4cf226e2bf4fe28e104051979924d6064564d951a937a357b3b62c12ef3e31706697394dfbbe250a472a009c8b3ee285410fc89d58ef87bebe9c73695c8bb7c31df772b05042eceef65e2180b4f9c44c5df8e5278903358bd509bf9aca46ecf9654cd96f8cf40e4772517d1ea396b418191074650fcdd178b0dbf649a67f7138c63f403d04a3aca5f0d11a2e0d54667ec83014bfe4f067ef7c1f961722556cd75ff664b53f7167ad31d1d5af526206a62a696b8f6c96c935622d6b6a00a4d599fbb3a2eaa5df2a94c35a2d056a68d7212dfca3ae77de5376bb228afc0439a14e7b6a791a1b97d8a125869201e4db43f835d3bb557a295c80b796e4ee36ba53e23fedda8374bf72ab782188949f08fd4cfe618663adf3ab6443fce607a7a167465ef1361e595905269a85b5ecf78717c4ab1303be897c8d3f5b889620dcb12bfea9249d10538a28a50c1aa2b679af6ef949a26c9297f92d791d0bf7acc0dc99202cb966a369ace8053f55970ce05e5fcbd2e311d5654dfd1e0c61795287901ae249f024396289e391a0b0600ef3ee06433987801e2dd080fa3fd1569339f236100813c08aac41af22713fa34a7f83c851b4f320716f81b0f515c3e87b241e9944c0e72c3de66c9a78533184ad4f849cc51cb5d4f9dbc742fcb7019fe6b69d49ce27193c26b03a78dba41575f236e1d736f8d93755504595d50118b38d6d409117f24b66720444bd374f5455c0aeff81e06167c683e1584bba598b87057191582e4f93677a374844a1d996189ddfebecf73fa6f5b5c2c661d5683302d053d509e42558eb68b52
private theorem commonCert16 : (intervalProduct 1 16 * inverse16) % common16 = 1 % common16 := by decide +kernel
private def common18 : ℕ := 0x119d4313766c90ee8e187e1b337f595dd8c6bb161fef9dcc764cee3708ffb7742154ee1d8abdac52154b707f7818f719561b3937cde36cde52a458768a0fd01ac6b2d18421a47ffcea4586851851b73b4fe92e67701000256f009f8a71657e44141df47614043818a62f9598a1c478f8b72df2edf9aa8dfa8dcc301a1e02e36f3814ca32f7bfaa44db1ebc10f0cd00119a79903730c8730432a28a0e699140d91468b84fc4c98bcef2844e5927a0d01208f8331004f68067ad480cdc34cbadd072d10acd29fb3329e002ba7591da31e2e5af47d1f410e7c19ecf6073a9c73b7fbd37cb9e2b268294f8bfb9d22103f2765810df920083f1bda110d1f9197d60997dda21832709a952b6c0272affff6597b823b6b20795d70c67ae8b0b66115ecd95ae12737bfe7790f974a0994df50265cd80fd742279aefe1671ca2e2c8bcba0d46f2393aa901d3fd4abaef28665d9fe04b935dd6f0f219a5c637dd7548032f95901cc3d2f9df4be0a7da647599edf7fee25231d61a0f3d97f483671112aa0c0f84c9cf51384d1bcec91645842d53f92feb67f8e3660cc7632405b855c8d452e99d0f0e7e04072f5d12e602752483f51def5043cdeb7f97c4bfe6931bbe6d4e9a2b795435b8ac5bd41d33d4637e68e9408c98a844f537f99bb49e5c96563552cf7987736963f738c0927ac9897ced59f6d48c30d5f2d187005770bff5c6952862cb8dba6ebf5d277372657e7d252c71d0d5a7e167c95f3fd1616dffd7a79769372332443d5b6a55a07ea80683d82ecd8ed5c3c696add2eef89927917a75f00e8a67382198ffcb1bd071c760c5efb22ad701a1873296703a9781e417d4617162e876a3d5bf5926e2a29a0d87648aafd5d472f534c782203a8be69e247d5ce0c75a6ac110ce10ed0916be4e6347b4342499cc0cd7ec549513f5ea3cdfc81c733fd06565ab908ebc84bd06a046147d8ad285e08891960491e4f0e958266c70fc443820b04f471b331de7932beb9b581436a2f5b247eab9b7d8661450190e6f113c50257098c473aafcf953c32f09a42637094356b97e2c8c4392b071e835af89a0a3721f6c382a37da258fbd45dca5367b021b587d92c3a5fa13b982de59942a3dffa8908edcb9a24125f848292693ccdd29f38ee16c93e977f4c79b64d9a50c2b2d4e5d65830067ee833c1320502838e380ca873d60649785afd48c43c67d264c87eda5c2356ca8dc30a971371c7a7ae9b33a1249257d41838f5ef671c3354563a3261ab49b4d8112628073be60e2f8b5a3fad84dfe10aa6f9efc2b42d9ca08cf53d09f3f839d290b89fc8b44339d04caee7421f960e3a6a490d97cbae935a0340af6df7fc5cea5d933fcf10da5a1125a10c333c956e58fb6910d71d2f0e31aabfe527f7aa8e837b4b2c449a39f2884c9d4486dfdd76901bf05defa900093d2770db7963ea6f41b7136607d9257aa719ffe7fe2ed2143db344ab54b455e765b79dcce6b8925b3479af8e3512bfc91af67203c7a2758f99b58a95c1cac5ba8859240e056b8aa1d1e44b066d7721c36d0f37f480af9fd2fbaa042ef594a12e4a7bf21408afcf57e756c19eff1c514242d88d899f4b0167efa3383baac62d7b338013bf49deddb301e770f59bb8b66672e6c89fcdfed2c275e55ffd6fa2a8edab3e3a3f4d2260b23ccd0809e37840a6a1992b406edd4ec79c465895c247376d9295054fb9d6490670d5857f32e7846ba68924da6dc4265977a45d8cfcd0d0e12549c3f40b402b72f6f7242c7857f3ad7a5768811d6396797700f183300b4d8c5eae8d84a3a0bc72f60fdcd6efe4048f308c9b9bff225a1154c5e6ef428c43736910cd3cc8cdc9bfc22ba73f8ff9b00b947e22611735904d34b765877f1f89909c923f1b163ac017512bb0c7b057310835436bb2d3d4eb02b0299531e1ca068aa8b87d281c14793d1b08696a24d11829d2ddfbe8d113a7bdb2c98ddc633aed0c9e2a86a64bcbff35ffce7a9e5a03382281ddf903e66286685abb251bf9b9d1cf2ac24964f965f22867a8cddc3d285984387efbfe6a2019e463bfd26d3e37db1e09d2ea718c0fe892dcd85b0f43fef6e0b50abbcff6b71d46e973a9adeda07ef5a1f453ff948b1a6f1ea7172797333c055ba43394ef6a422fa98cae6600ccb46cb8b4a874474e93445f1681978b1e70c7651292b95f308af1c90381d398253d65f74aa437c5b80502e29c8ab38c058342383cc68ac04eec109ef673675aef23afada48778814c7da7e7566989a1adbe32c7972734ef5f0798cde4903360e40e4f6e630a2d97e837d80fc498c89e4d0eda695b0a5bbcde7afc291976889db18aa2786471ccb27db58ed3e06e721cf569e68f3f07626740d6cdddb35019b794f1e489301718715158e81e61209ffe9c4eb2c1de81ded29912215ec5aedf70452cfcb84d861614955aa6ddb733badf3ce5c90d57f3b7da9feb41cb7a649c82b8fb39093c3a57f5efaa7947b97
private def inverse18 : ℕ := 0xc1b9ebab0f2f2386d2b84bdeca32586c9d9aca00fe4924d22b5045fd0433b3c40ef9354d07972cbb9b234e4bdd08bcbe5fe77e946b4a1a10007c7a03cea2319fed1d52164bb24c7e1224f4fd3b4369923d43ceed81c5ceb015c11f85fc2360029798b087cbcdfde1d862912bb12591506aa53ed32db1d3bcefe1672fa6d31c32e53274087e0c4a9670fc8b29922841065435b9718fdceb81ddf2d68f73b5bdf79acc04ede5f62a51d6de8ee91dd5f27a8acc8753106066b4332d8274f1ce1ced5dfe7b244a84f85a622fa2aeb1fbe0e60257c6ea00d3158494b8ff317347994cf86c5744b72658c444904cf2ef2df45b184cc58c280b967d6413e4d3e9e014ce9736eb4a462e9719d271f5833f1ecfb79875da08e513bc87d9806051e556e8d0ba2bfef2a584df30a6597661a820165742c7526e1e268f4c4b88e0aa3b57a443b3e1c5e9b3e0b80b353a26e2ffec2e4f36c4f703a57176bb67bb1242bcc39f6deefc93dcfe729c529f18516d7782bd125516a48b24990ad90875989c0df61068fb3570a994fccb059df15c6f62788f5c08b7f200f240d129d750a0532e7e9144d6fc0005b519481d3bfa023072e1865b5f9dfe66e2b001333feef7f6c720fe2f9074077d3a9d8d4eee74a0e75477fb4f227238b402e647992c85986c707b136b93ec478f5fad5bc0cce7b8f9ebce01d7e95fed55dc4d35fca64866730df03246966843c521d62c7c75353a09f74e5d8b03b07cd7af0aeb9df53ae9399dfca874046d1e6484daa5ee756c0b955e1fe52f7901deb96d0203bf3f8fefe70b070568d2bbb0a565e01d66920e51618cd33e538098de1446e65cb24616f566ee9822afc305c3edf92a94a16763c90cf651caeadbd524790b1420f33f32710a43024a478f5e06bab92bb983e64aab657f0cf9294d055550c617ba57d1864a01d03d93be8130ec2f6817877e9d10dbd72bf5de022a9b829c48a288a185db217130389dbcc247924588ae46a2c595f5a30c1c33a5d266c48b4f8a948ea710cc554e127e5cdeca8e1cc888d43a862a444a2116f65738f665ddf0781debd540aeb4d4ada1aa6b13552e2e266392e5776ddb26b777d64a0540043b8fcf83d1a0a084585be4231141c50772fb4d36505e926e314c5ae0b6005d5510b70638c326ede4e8c18d59adbf1f1b9e14d41907bafef566d626c14a9ebcab62e7bbff9f615c9dbe20000abcbdbd2f4edd7983be51146049a5583b6340283f90db213ee55a73a3005ca8054732d93aba6995853038b2b4ca69d603b3110270a081b498b96d9cfdb10ddb8188e0e1160d6582cbdc4de57ec454eaf952b50d4b4c9b8a6003a4bc9c4f20ea39a03106603dce0149d32915b9ced023998c8e7b5e1bff5404adfb6cf40595241554cd9c687e1176a81b10fb51565b9d0dfc01ce01c92de082dbdc0f23d157e180ae96c3ea2ef0be8c10b30ea433343816957addfad59de52c8cf791169420622a3fbcca29d0b62bc2a6de79c17f4400781fba23ec8ca9bedae250bc6d00901b7cd3596f5fb953da51fe5c15a8d5104edfbf6e0a063e6e792d4e096ed9dafe4930bea7819170d14d5eb9423adc1c379baf2cd5dd47919cf4e085f7924483f9e7b42ad722bbca487d40cdd7ed0b8488ac5b4f443fef8366e91e8b12a9ff872cb25dc6ae13d51b10b44a5522fbb665d8a14478566c5ad3829b2e703852946b431c50578b7d179649c0238e23b4c7d9f40bea069f27a528bbf19690414d727a58536a542fb8c9cca7c912fa005121e2027eebb81f7fdcb7e4bb55c50611e82dec6f8cff83368f2bff933ead3c799812d587d86daa1d727bd04712d44fb1e849bb13fc878b8a2c569eabc5ad9d73e14b1e6a69ecdb8b6b7267b3939c10eb81316d0237d2e90739621fed3908b992e0b85f11d1cc45a7199d16d40e11380266b85b42fe7a0731d5b47f1af489bcee0d88c47b2e7c458644815039e3931443fe3d639e78e26962442b003ac20b43b349ad58558ba7ffecb41242be7af05a83335012257f1dff1c82ab4f2bef04127071e48a683e95a75a7b1b348f5ce488a6f63871b102c7c35ab841e4755c9e3068dc72537f6d37f845723f8ae17e84561e0360427286d0aadb81be409cc06c6f0374761be3380f4f4883bbff599d84e0271f91fa9a1766279040ae57ff4aca25ca7a81b06f58e61d9f5461b6b2571a8157fdf13db9082ee75c402cbffaf61a898d19a07418a1b7b9bae43b4a1ca804c974a4f5b0580e6fdfe7f70034ccdcb352deccceb91161c3c3c3884343ee219c4ca0648bebc7de5a9b2af733d33144fcf5489fdd8ca95d33eccc88818e07abbabfb1408a49318f061278b93fe01ff76038747d1865f2692c0b67c69038926de51042d6a790101c47fe7dc9058dce2cbfceb3d8504e20dc7bfa495a840c7e5101793f6726b17ef11aadc99ce217cadcea2f76ba9146333692f8ceafb9cea600481f6ee2774dcaff849ddf105eaeb1
private theorem commonCert18 : (intervalProduct 1 18 * inverse18) % common18 = 1 % common18 := by decide +kernel

private def groupTest (p : ℕ) : Bool :=
  if Nat.beq p 2 then true else
  if Nat.ble p 4 then Nat.beq (common1 % p) 0 else
  if Nat.ble p 16 then Nat.beq (common2 % p) 0 else
  if Nat.ble p 256 then Nat.beq (common4 % p) 0 else
  if Nat.ble p 65536 then Nat.beq (common8 % p) 0 else
  if Nat.ble p 4294967296 then Nat.beq (common16 % p) 0 else
  if Nat.ble p 68719476736 then Nat.beq (common18 % p) 0 else
  false

private theorem group_sound (p : ℕ) (hp : 2 ≤ p) (h : groupTest p = true) : p.Prime := by
  unfold groupTest at h
  split at h
  · rename_i he; rw [Nat.beq_eq.mp he]; exact Nat.prime_two
  split at h
  · rename_i he
    exact prime_of_group (depth := 1) hp (lt_of_le_of_lt (Nat.ble_eq.mp he) (by decide)) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) commonCert1
  split at h
  · rename_i he
    exact prime_of_group (depth := 2) hp (lt_of_le_of_lt (Nat.ble_eq.mp he) (by decide)) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) commonCert2
  split at h
  · rename_i he
    exact prime_of_group (depth := 4) hp (lt_of_le_of_lt (Nat.ble_eq.mp he) (by decide)) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) commonCert4
  split at h
  · rename_i he
    exact prime_of_group (depth := 8) hp (lt_of_le_of_lt (Nat.ble_eq.mp he) (by decide)) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) commonCert8
  split at h
  · rename_i he
    exact prime_of_group (depth := 16) hp (lt_of_le_of_lt (Nat.ble_eq.mp he) (by decide)) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) commonCert16
  split at h
  · rename_i he
    exact prime_of_group (depth := 18) hp (lt_of_le_of_lt (Nat.ble_eq.mp he) (by decide)) (Nat.dvd_of_mod_eq_zero (Nat.beq_eq.mp h)) commonCert18
  contradiction

private def test (n encoded : ℕ) : Bool :=
  let k := encoded % 128
  let p := coeff[k]! * n + 1
  if Nat.ble p 68719476736 then
    decide (0 < k ∧ k ≤ n ∧ k ≤ 86 ∧ 2 ≤ p) && groupTest p
  else lucasTest n encoded

private theorem packed_sound (n encoded : ℕ) (h : test n encoded = true) : HasWitness n := by
  dsimp only [test] at h
  split at h
  · simp only [Bool.and_eq_true] at h
    obtain ⟨hb,hc⟩ := h
    obtain ⟨hk,hn,hu,hp⟩ := of_decide_eq_true hb
    exact ⟨_,hk,hn,hu,group_sound _ hp hc⟩
  · exact lucas_sound n encoded h

def extract (packed i : ℕ) := (packed >>> (14*i)) % 16384

def checkBlock (start size packed : ℕ) : Bool :=
  (List.range size).all (fun i => test (start+i) (extract packed i))

theorem block_sound {start size packed : ℕ} (h : checkBlock start size packed = true)
    (n : ℕ) (lo : start ≤ n) (hi : n < start+size) : HasWitness n := by
  have hh := List.all_eq_true.mp h (n-start) (List.mem_range.mpr (by omega))
  have he : start + (n-start) = n := by omega
  simp only [he] at hh
  exact packed_sound _ _ hh

set_option maxRecDepth 8192 in
private theorem block1_checks : checkBlock 1 128 32759028251107510905808841904515596114982947889943594449209010633792300001129310235218553734777452669688437414617490117635309973741214557259570452254679217374971591556629830345375183372921911262615992623281534065285936725255677638345891004810475815110220113087466530946062197358423959676929454476400255005855907189562294819476497495812016713285553519135404783237152175615469273415874345547216365827177827056187698818110962323704269397206431999426428143000746881853652541731449825669163502292229575243217201260781829146856415985322134880385 = true := by decide +kernel
private theorem block1 (n : ℕ) (hl : 1 ≤ n) (hu : n < 129) : HasWitness n := block_sound block1_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block129_checks : checkBlock 129 128 6559259968952243339153585966129164338622047173581842081642592877075113031331601697620365129247057917462897964628790557411610581988945130574756838683848674784128445336633864116390371389397435943659757007637321626414704620642794972712113780686497246551229930973935662555753008640935275527489531027573919589573017340823746263991756485276391693555030300744822214196753901428754150801798930922470018743125714767923807410350949755653689643944412652726594927491706000397773409140244950132783046086577460581699073309549791306235000372829689496325 = true := by decide +kernel
private theorem block129 (n : ℕ) (hl : 129 ≤ n) (hu : n < 257) : HasWitness n := block_sound block129_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block257_checks : checkBlock 257 128 48020845477926454547863070012447875360912351495129755003931542161344380508756478625720745860687069965176573712864246317976231053800349938946910016293834119957980496838851692263201949146407712163662665072611855667224824704535369631404668357755072385854850749198263868119738355778789235374856734431189566922156706940749943377971487699562492579835102317289871868561778638151302149627520314405934053036884555766370501823621283662593461447400086959259513118844187981665478086488920422488845426344606113101612093037199893144113456802060663063182 = true := by decide +kernel
private theorem block257 (n : ℕ) (hl : 257 ≤ n) (hu : n < 385) : HasWitness n := block_sound block257_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block385_checks : checkBlock 385 128 24019209887311025729685303184301264000395648082001302089679218132755513122895185375598174240375777431473186162915815893329982142025509028546336727484256539626953538753504759454213467433749736267804778274197317898216502380911684770661665941203679997654107757767188120250994155974899729771330892810285840699707588304306719626039435975212866719114293855369403605268246676647382949473099058316446014938089050258712123904412111635880240272347171531024962273188941982083603806568690817574374772798116035963742541612823441934181722069548172117634 = true := by decide +kernel
private theorem block385 (n : ℕ) (hl : 385 ≤ n) (hu : n < 513) : HasWitness n := block_sound block385_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block513_checks : checkBlock 513 128 6558597697662023362224646771511435810762342749073216795450676806684085484632660248751935546617933538760637082575219668080968140952207575399836914597857263454591409616794681694613761497964214771874040169059680114901822616524355052142111889198777067321605399952666127992881220283658766097126689054669636812032083583708650707407369302144226420375244461947487621943913575436150586389042810496790532258608246621198562376583511402466016546730770212886183241570410306887095586627889358043190263109896309874381380508027871985465072712103086833923 = true := by decide +kernel
private theorem block513 (n : ℕ) (hl : 513 ≤ n) (hu : n < 641) : HasWitness n := block_sound block513_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block641_checks : checkBlock 641 128 24002042182715418532837298395012932690160795905385114071602391550210176548284709791223112560086568788150076004536724957545795868845796364565035363576045876890194669371097579394027249878518907927154302384897411464759359742032901138634269331815465927881906012906900159782348559855610954782479066387024655642333120397181492841294133995015260866310177581535749714905286367403982114431703546932991213785711034180632882521751065180456325533717281709588707221235544348628118278439878504636149105587038106535228257056878427063739872632673700694410 = true := by decide +kernel
private theorem block641 (n : ℕ) (hl : 641 ≤ n) (hu : n < 769) : HasWitness n := block_sound block641_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block769_checks : checkBlock 769 128 6611162640614889407987667414056502564987681811768980248486688636495383328756367460361175426045286397103991421358420966553686195741805813458636300975511101257628412622286649816947765388638625307884705925474297364050104023371270343943585365821846637068508539603743841647468562845825443328808601920167737780266331617211483701076863224550464017048326097857983805481693883833641778241944253531901527519570024478599344177852728906075138207676606608375603808743098143951238410762409854047095031520713892725998519149502550293771207719853964165762 = true := by decide +kernel
private theorem block769 (n : ℕ) (hl : 769 ≤ n) (hu : n < 897) : HasWitness n := block_sound block769_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block897_checks : checkBlock 897 128 11055733761374772430467269004064414534812512427055878341811397652892373830337692764371915517075830973228523212458424922024772753765929514364871869524587463783570339135419893541659484859508257365940484588465175142575892864485969484138342679058221541587846252987156187321884586973460790763361301191754439526494900312790668909987533700468394219764433461234932173363137402860212899672089053993270576286424643860434983575281365617186880745515871970390073116513367677169336550857127800258913246641974770626458727358803128163853555924172504384898 = true := by decide +kernel
private theorem block897 (n : ℕ) (hl : 897 ≤ n) (hu : n < 1025) : HasWitness n := block_sound block897_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1025_checks : checkBlock 1025 128 10920124328853183161142582446635810555095930607929674269059338853645395680764017150413807621709008368946181894066492368251238486205349844283810191309789445800180672133622145799910137854854177350025910872974568647632469389938508321923388160647949652912936256581687967484245190772064168081911284837814347595827013540396873242030389293521814527952769158478187810306727840883450020118258844692976187254551876563474281238908657495639347877024043251018441424183085623589718999922340503938399095418032518062772076185907122847832905075176243267206 = true := by decide +kernel
private theorem block1025 (n : ℕ) (hl : 1025 ≤ n) (hu : n < 1153) : HasWitness n := block_sound block1025_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1153_checks : checkBlock 1153 128 41514686634048163939253515589803312800786463153162949720962118660246584280875870378240194302583141303367054540410492870315499274448292176989349592150897665109867715699465159588654075752353397260690350088342414249859661023441680029440399982724351064098420269775938309603895612523615498218851921300626498520418953331517597429989595545449524617319789685273613437580047506445060536835904141551260024832607718434700483251249518042723653754628324847351243309823106358145414839186148793762836861454261778041533079760466065604706651994397261989250 = true := by decide +kernel
private theorem block1153 (n : ℕ) (hl : 1153 ≤ n) (hu : n < 1281) : HasWitness n := block_sound block1153_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1281_checks : checkBlock 1281 128 6559792406100988431053005835148680637342954678470622565935042215805623894151244176082387331645684481814676342743683758845972798830719119587218518095739142841057196288100420636981233328119215886942158545101665500656895505474341135203974407758265378292249947258178818853754722542618992905728481464070839161157045310352393143508615402057041868214103125652628977300146806825367309569046906311969114987413017704443112578885131343358436978110084762374027639488905564938836914243729284111489563731453568611572302076531860884483433459480539447940 = true := by decide +kernel
private theorem block1281 (n : ℕ) (hl : 1281 ≤ n) (hu : n < 1409) : HasWitness n := block_sound block1281_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1409_checks : checkBlock 1409 128 11142372805212990850145924501546011597419319065885397482068133365530993513342627594132353368480442126339544616059986611607363086087874894167630977027742245611073800923781977664894409954883694203427640766677741343705356876282907201542150511411875891955637462832165081971545413552073442235300223109105224024635918869736119325351008245434384492986987850780532990549975651080879139136512812623342703865603288137911108640391618047863108873826775927136443166773404316428927153247654226673446233027658066126545969246043342159788436274635199267589 = true := by decide +kernel
private theorem block1409 (n : ℕ) (hl : 1409 ≤ n) (hu : n < 1537) : HasWitness n := block_sound block1409_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1537_checks : checkBlock 1537 128 10936493414288204217474879755025702363714466347308204687045949476887699060788192137742646224109105729019572723172290118803763849484586789508612618502016315791796985212965345047631408666091043502404033843841358709902291843442629584420453685406631080057195518297673315720442953839877904874020837548789206823530635287598764787499634255771316872373018311441348403564282473357789153457887043420812095092175724110416099820740678385501648630815991948260675453199409494418596495538259836732023403234986139908331259345932796076656219543963900609285 = true := by decide +kernel
private theorem block1537 (n : ℕ) (hl : 1537 ≤ n) (hu : n < 1665) : HasWitness n := block_sound block1537_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1665_checks : checkBlock 1665 128 11005030143364127715006690634314715998039753614659078063990315375872305419769169980636985965618676754806856896876085049001474565454546908322042951979362699579184878293095663271279417480856579826527271914596483651740461970502113147859653581907388964397856872998923238225805488455017876718333784988387041760582521018139288792025771457399373015661672089541741906278833259661057686178303017401447341489092496062053670977130506765116815317338383946438325481074515694057314311990605555313425521318765773053408187577507858530231564880970109704839 = true := by decide +kernel
private theorem block1665 (n : ℕ) (hl : 1665 ≤ n) (hu : n < 1793) : HasWitness n := block_sound block1665_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1793_checks : checkBlock 1793 128 67714335358032003330753376170687969566507079938576279299951862480790211070382029900293736344794102188501001902745052587177260969313538782515912423833751196594985669152807830710560030912076141332926296935127485256149934319845729007783434527891346827681092787572392756434100052281662799785167661474247442765655885389183163273930729103694502085737675054139112540886182583093507109684320465842821292985712334663734146668178056121228298268870013177472408588053402477878596833413924808023120629965447451479941744951790581480476722188332092702979 = true := by decide +kernel
private theorem block1793 (n : ℕ) (hl : 1793 ≤ n) (hu : n < 1921) : HasWitness n := block_sound block1793_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block1921_checks : checkBlock 1921 128 11107239994809110235997701768309289999857886500932883538151767408171200850535707033567354367513000966709449876842598766786708711266773033017235333833681572305827967882044912376958623017985144047701489782017380001710108245370524258317577846934364023050808977604256972357871262138204203284263599364171620971299895391654027691568716106368134557736613655875290231137470782152355330462653772132949653367072489861463078494546558436210040396946327570860411458459134909589847532842223691109499539576027583646611151625924375573495833800330839228816 = true := by decide +kernel
private theorem block1921 (n : ℕ) (hl : 1921 ≤ n) (hu : n < 2049) : HasWitness n := block_sound block1921_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2049_checks : checkBlock 2049 128 28603381010707975886533922890857758446995358191718760787399929775666089708561167277759021758771264849136487167137660728535203642174294541035546568872881266302890509234711663295360370157925952389924293560594170813977818703705379604234027435039055130439841983043641827637728740203080009831365700946332355504924843843270299721089013406682178424239121612686206409148747279015946870294487437145239144415824127353791666812044178310426239161129048593186135504298499504445163241122665859525195043841556406281466816216385656156905384986293422817922 = true := by decide +kernel
private theorem block2049 (n : ℕ) (hl : 2049 ≤ n) (hu : n < 2177) : HasWitness n := block_sound block2049_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2177_checks : checkBlock 2177 128 15331421746590688284741104014747133877331237849585621078138231750454186615509208951177563430298472192325156693746127405522876097099759062792850320493783772042485264611733170856791404048526997388804241345441499945308174980756149432831087741665138763485930484538876165320404999767600887971016576918494594448097977100808172236763962523361105074611297939489828303174633840312826789439202287685876809912300986485537308959843917873199349594218664675776280866685723700036966047569002104285357650320585461917056193108831332372978640257940973438594 = true := by decide +kernel
private theorem block2177 (n : ℕ) (hl : 2177 ≤ n) (hu : n < 2305) : HasWitness n := block_sound block2177_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2305_checks : checkBlock 2305 128 15297352519090566617872734086536422507959169780795114380598274900709979584271136848065551215625795520384752960267657275124878669227062500929379876522623321670270967836158464425741593559780011407905778233394090229658814170413306371794357002813225113134047195281841427854292619400825941538483924881009877151190960470692945034128284024513594323320865006469116121919250234921491558271390880381099970111612606803186375749706010700619895397517990184497972589835772176155337577697947906101812498125187332448774002438228935030040634107816417773960 = true := by decide +kernel
private theorem block2305 (n : ℕ) (hl : 2305 ≤ n) (hu : n < 2433) : HasWitness n := block_sound block2305_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2433_checks : checkBlock 2433 128 37102056356621817459557455865614908737405352933232299315085402357543124686502986011074266691468171749570505000191469128359005864300991542555756039871178963993824855042349422715824429652322829839685316664207920034317066048037597148085276504603872029809694239422979025484776387128130529917189139738609114961313946403996490374437327661480870929348809986900895768883479460809260409860199299285067458776623286643918120543000985741830562288615628513571133765192630308884147579952096962883772582093061612071022894727243858775163091661585773527682 = true := by decide +kernel
private theorem block2433 (n : ℕ) (hl : 2433 ≤ n) (hu : n < 2561) : HasWitness n := block_sound block2433_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2561_checks : checkBlock 2561 128 41446148946548668965473702541427362847044716964986998957968080913799935691999609761073121991024819118819475976155154197478094360019343472839928398065324061292414152902228418155853817643494316723453670194285198660392166678650866211648639302639520757793728987803593358238265971597405152861975733886582091768857562020510752760840933674109211641431555187570313141954329510010801917668306815190976454375533922823264868921518285606268915005792235329198802466638839437069912486001640341108032500488499619561960435388706556940076928173169858151694 = true := by decide +kernel
private theorem block2561 (n : ℕ) (hl : 2561 ≤ n) (hu : n < 2689) : HasWitness n := block_sound block2561_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2689_checks : checkBlock 2689 128 28516212737892737985433169866566622815142125082919629515777942189714131959109558954748362658034169691226035085737734226197146243096387122461352633242869611101010627975647696981663773108368962456855699424949501227699360858249787548095153737637790393561316414903132461762405725723010348426490452356604908314777596605443795522445082053377856006006825611118785987107631546087885615506429838473254395665437412074916320092522626248449425926629445602675291424598448006499402829001789471029926693836834704579250171819019082589382784257315959899413 = true := by decide +kernel
private theorem block2689 (n : ℕ) (hl : 2689 ≤ n) (hu : n < 2817) : HasWitness n := block_sound block2689_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2817_checks : checkBlock 2817 128 15298685354797896440534016978875597350593125986316820186393722824897430966037592509533673128788722581675773345028481845482099997553932349981282224644752001778862046906441525151266141877840332715025164210568327673287809718001460157828365153996015336462814923266138341551542708007176651445029115905498955874751687434638896048820753525152101528790437941192105381224522975061455729731226615833731209540995783983445356818414655149020742011018181280150977864134425012247628737210641830842681261404120414513840210267463263193095463583426101134598 = true := by decide +kernel
private theorem block2817 (n : ℕ) (hl : 2817 ≤ n) (hu : n < 2945) : HasWitness n := block_sound block2817_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block2945_checks : checkBlock 2945 128 24107844208533394939126574697891999698449756078996589108874473104726920515709027570203984428640164685182130181042019377358152591936366393274871874373122060690268840861679765482885199572311837714197864533039221593976066896102972112562198909867274544744021435353836316779171730451532066913590056162293305297199862975728095700626542739286243510390215993804017563693718221856486498139196280879179326657843955088339129923003328325673130368379897981747575797871987456216683489863632314482145350015896583136346103658220362610413959242819433448196 = true := by decide +kernel
private theorem block2945 (n : ℕ) (hl : 2945 ≤ n) (hu : n < 3073) : HasWitness n := block_sound block2945_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3073_checks : checkBlock 3073 128 37102056275331483259274921772091655068983231596664731021390698950166839808760993117815560022754647044921211316096158172885791969712755201286914327311929266646138146870044425370018045103611137800398292666292375531570601450511095741051312346330073653308060187889271431200731496357713164774633072733297474455771815747291401631264469294078610579625042098597139074219922188452914931073355296996246324305778841569162862139640005572169254876035103363904729304969748463974710275835913392748650446448557409336394598314949140182074746480893689432206 = true := by decide +kernel
private theorem block3073 (n : ℕ) (hl : 3073 ≤ n) (hu : n < 3201) : HasWitness n := block_sound block3073_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3201_checks : checkBlock 3201 128 6562476856904366564790660239329872902204109855993751499510970351006120976181127420728243810952219374360401726760196435809401963664265769902375991268879084462823026508386186307043051501735352734861107724254116752144605540092420375247727808786574013809471321989895265907701783716853647140823675303791798897013432231699790393437850481907349741979852954087563459036111485923806043119867109868289795757945045873489631658243114567222307075029611540593241495108064014453591654621855456501465165375675161572118979021303704336927407161981395814024 = true := by decide +kernel
private theorem block3201 (n : ℕ) (hl : 3201 ≤ n) (hu : n < 3329) : HasWitness n := block_sound block3201_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3329_checks : checkBlock 3329 128 15280453020155058748588701578244232432252504683082381925088557990652111424271351659611822566806218610125867592343921812746398869460345410541061093665541371867231926317386720624078251040945205003548583854433832347476011835241979955213107712146911172109202553257716587887698965776589452524703434837246592889188292279851761420094460090875359084640250553228258045945824352261825505315309893791766778671118389542223085070836399358868232258084025769198150716235185736434083909979944349638211657960532941992227300457963360117297022796109587694851 = true := by decide +kernel
private theorem block3329 (n : ℕ) (hl : 3329 ≤ n) (hu : n < 3457) : HasWitness n := block_sound block3329_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3457_checks : checkBlock 3457 128 10936894742465419179514435357910362079952727643515782991384615206589957615631541447864331747851444730745925836647134153010005920013888025427711056919691512098743195310966086234575462007653130298207226684346321131033300893353832577523642014415241119729231836831025810586731897544474465863009701486971928118149811818665722988221555665935527530965505506713749789191044507195802041333839578203478565095948131986606223016040332730618170982656200535067477510567410755007200137652716114688907060397777431058156998284839531053209297146836538180230 = true := by decide +kernel
private theorem block3457 (n : ℕ) (hl : 3457 ≤ n) (hu : n < 3585) : HasWitness n := block_sound block3457_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3585_checks : checkBlock 3585 128 37171265826884973318496027792218873487788228407954384319922233133987724089488290245521102069680226789018662346978604737449560205842290456962769610145199586898589700654040794226146259882171223101035745908510896330185317390437101828042936245596875298229393413953590659154702087865013506613872810970838098856378205570094671486041027115756671711493820892860955797140120064802685062166069241467409828124218280684244510796465121569165335382422894818053120004591604544867219966100675242176247879045167393679466561587326289988842899992360685454083 = true := by decide +kernel
private theorem block3585 (n : ℕ) (hl : 3585 ≤ n) (hu : n < 3713) : HasWitness n := block_sound block3585_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3713_checks : checkBlock 3713 128 63403101862331538553283856229919658341105046215557895728187025250366286143764003100211019169608757613683636049995501411350934602483022409478037234038183825085368311361238953117779614918008666712292866642049611037229043230577096185214367164347452609002258443253578234842526399057727121426649920302558912769764409957297610700196028205324469725247254893783778055176160237779936197314175027115002289907315106811802321903080122066883332403533239155485820556230500839663864245149818230932502356255624380678168105126822912593235705558573659489154 = true := by decide +kernel
private theorem block3713 (n : ℕ) (hl : 3713 ≤ n) (hu : n < 3841) : HasWitness n := block_sound block3713_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3841_checks : checkBlock 3841 128 10936893727122822173664724453243865123079088964540153213921559993518960376266285779951211480164119218125524796272026744943272946637306518389938789986777104714956886094839630421775758357708880369331489805449079007672291891003681452032404255243628535886739183288213820192401514621513631575730065079910057703125554558334598903289966587126560884311229563382785243377766272976396717238381536814058006545088688284582810363619401311969425959964080197989671786496433019120875111661562358518817963642397409653830837686861319652515681824812686246539 = true := by decide +kernel
private theorem block3841 (n : ℕ) (hl : 3841 ≤ n) (hu : n < 3969) : HasWitness n := block_sound block3841_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block3969_checks : checkBlock 3969 128 24038112884863149473019918291160601080907813065315129926991505390005556533037108735063051227454036578810549509465015962406648704997947631800543564810725268517744479317565633806271862210941382536549095907857906037928862540318292910317553867393547669422531851806961908267018741362655548055817446655979560892224293664531278256830861472072918574140640763442930581889681834225043304204282789399190067140414305030477347103994013495842260554145447582448172429813545480622300727072048019804718174780408100585333856361675645949030893553815474274946 = true := by decide +kernel
private theorem block3969 (n : ℕ) (hl : 3969 ≤ n) (hu : n < 4097) : HasWitness n := block_sound block3969_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4097_checks : checkBlock 4097 128 10936491359484048827238061850902513736544928318090248652524306212344299533423592768512977144167828951936087312280898261762046440928433385293153238548164051616101278543239731341717924666985452970266504161790657087032241890439724968092024935211644674730389588172356026705312386497738219864821421866761215529572412879969697403318522434456684341865013816517131147085698964804569121355651088116763523858118309152448689216943080711456379844566533660967761970713805384479291215395739403229070590652829884639481046104875487810960261130308328375686 = true := by decide +kernel
private theorem block4097 (n : ℕ) (hl : 4097 ≤ n) (hu : n < 4225) : HasWitness n := block_sound block4097_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4225_checks : checkBlock 4225 128 80762975341764198771710000615693187341300866784487903873427806004134682523082292356984761733942860239946940819011838684497365954782621347977132223608710308121657984522849706041275993282555718216599780544217972727974160810253589873953843177779218118060963400547848101704148023177454920533316550777247266353673028835588743790921675891719656744146398392332306610115870365582049054230504422723581926299021074445450431473178648195776562265851746183791456719862667545982419585351147731990540628493926392591956057148010157843970380399171629796102 = true := by decide +kernel
private theorem block4225 (n : ℕ) (hl : 4225 ≤ n) (hu : n < 4353) : HasWitness n := block_sound block4225_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4353_checks : checkBlock 4353 128 6559262072549213381280268800754179573938075773236101960729404493026492160349812311832693328172854250559732316631025312437713578047120952677338955858528221411087868067149789310349906112577800790412433271867688837077714635677961140577163731162990651282114459006340734353494210887308143104543305919201308647072014151986651353244194522220331403750237141458375420846917271386260773485954509816135713260106527108285518258038096379214636799980010714727890644218912610219491558500952519685549849905268002930579354220733803111714701012452469949058 = true := by decide +kernel
private theorem block4353 (n : ℕ) (hl : 4353 ≤ n) (hu : n < 4481) : HasWitness n := block_sound block4353_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4481_checks : checkBlock 4481 128 28400562640860306880782524455471687127862092226643220226676591061715599611320386177897244919475252396042723140648614726512488474433458684699710476913344425925158759498403245530902626715024077129791194855619826152816741193704368083839552396089820861991080065340512618291204386033954824162844277060409054035604371201389193856916045102440643383825133186471828549534879972039702231827647758486957826155982968770409169565470021167339225171127932366875785909258121670780359575133897575532544651908561424732244805446905596731746859358699862900995 = true := by decide +kernel
private theorem block4481 (n : ℕ) (hl : 4481 ≤ n) (hu : n < 4609) : HasWitness n := block_sound block4481_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4609_checks : checkBlock 4609 128 10955005570225612305508479729514102630493544678739746774052133359296872413994553690566296669590240639421204006761037963256860142816133443992330593019242881686511665181588770525480439405612518749738860320346539347237900742616638527981989815514180673183102711516114317861823019944390435895699118413791461810802004939351147194747827716352192401315972048831519419997690280871184077846269155544539320203398475625479720865765751327637848762259251424663961193208456350615708894684621717564709483475019832101652276158889163751626192990636754371333 = true := by decide +kernel
private theorem block4609 (n : ℕ) (hl : 4609 ≤ n) (hu : n < 4737) : HasWitness n := block_sound block4609_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4737_checks : checkBlock 4737 128 28398036160975966220043934719331065298992188842966814577618337282102748014958876666325855884534213755383258682538546880410783671457594520369656459181494519644299006605793107453478663656959999455395442103238935026406237935526193281192936212292730745957861918320655847657298592927101659752667432822677980373798012919071950420182726564528705946981244645778104612027111509776386790955360348301702450202990466437834227703781236897309075874366269354515523620613614041725526137109483567960828324983049506852415469360810757191700425224175013233413 = true := by decide +kernel
private theorem block4737 (n : ℕ) (hl : 4737 ≤ n) (hu : n < 4865) : HasWitness n := block_sound block4737_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4865_checks : checkBlock 4865 128 10921481118638698075856922176120965729468926897695034977639129932361401180583491861822118951343381197129684745404748595327690770110891316833404194264814541405345250372080097646219817251236292534015749200356406977730248058440139476771671503097165603914171275223069194728137843044965327809324626904629742492584004120394086957052800783757117431046938905611189057711334885276780183542206300035811160587073456021720199929511079646348166316304696936567569186945946692906062259979220946799138301698182429210800571055350248119722578458929287742723 = true := by decide +kernel
private theorem block4865 (n : ℕ) (hl : 4865 ≤ n) (hu : n < 4993) : HasWitness n := block_sound block4865_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block4993_checks : checkBlock 4993 128 85141282734869833359680215640329833921414026409561555873376055880175404099557006110609203616483584113076920112183750483691417633311448097245756323986927769563588207790631230421708678779652231811305584857161264396334803462604724686874999399090404121733833040545250946515378615295185578146718621401190102068584990540080555315815226584581313529142877300070349064883060931431430629162905370215559664205605754125761374058345867176285285786757935517107636028145927147744334751205367965108479598248845493651871546907413892287641513236743785104026 = true := by decide +kernel
private theorem block4993 (n : ℕ) (hl : 4993 ≤ n) (hu : n < 5121) : HasWitness n := block_sound block4993_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5121_checks : checkBlock 5121 128 11108300458903763168185769262397223236240463527404801722899962143104861916007041639800108525172146716346629942795206765669557205122460552614604192190639122162165827512023823150023224426773227048238035379248530231663053758963755386432249860660209790709768406584073651046386340350392116268893572053273821113745687435691341673034419199586421726109741380377135990663238902471483079919779417640738002591611835402642384971459978208266458279373550779643079631536694384482339182184955334138098679274077592661430088488148008786756261971955955046296 = true := by decide +kernel
private theorem block5121 (n : ℕ) (hl : 5121 ≤ n) (hu : n < 5249) : HasWitness n := block_sound block5121_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5249_checks : checkBlock 5249 128 10971224970368394222992166461581348010464673944086612043150087614720629979821909790226049858885500691218561619041475803468651930191397648113366920266407698043274116141989361442758764375993527558966614391158890639038746784229520151832781495604157182640162173193342046342873634973341939271450538394773277139457894797839349535457957852126949024748306602672599630395547549206749130684032416263747679341807624675550924501067875598768872049265634042881844869469817373821010265513495715878507282757670629611161763501997722327474367058196046054147 = true := by decide +kernel
private theorem block5249 (n : ℕ) (hl : 5249 ≤ n) (hu : n < 5377) : HasWitness n := block_sound block5249_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5377_checks : checkBlock 5377 128 67678789725513449978228055035217648194435762218206844978399779070574864106760469149607507954919005293411558091032064541993371166752028607931871768143277876380723364203419224044781576255487022759306026904757667537370509666696084153179278360598912436541779445304961095839885123341222996598279737342367252403923905162023878418292805547422575052978863618063951320633478982228493581469516462083739503424357234378803591130532147495305651689238466687833312346231344354748804995271247512946738611162905516698554424457298286002038826569090478441858 = true := by decide +kernel
private theorem block5377 (n : ℕ) (hl : 5377 ≤ n) (hu : n < 5505) : HasWitness n := block_sound block5377_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5505_checks : checkBlock 5505 128 67680793247471496828665915631814516039705239659477227915440388265597520166001842090706501513604946029518512915070419986668529508749298559186548406493474879328958911643300186612791113036570784459039400902346056751416260302926291260312479819610629366773090027640214358041001999537726321169768742884316841590799179220943694244449237286231487288445992501731575259477014365362787725688502022589689471565190954275238260450339532389167731438801196120181698934677133298798787648838636248792067856291699090781233566578895313478285043398993751591043 = true := by decide +kernel
private theorem block5505 (n : ℕ) (hl : 5505 ≤ n) (hu : n < 5633) : HasWitness n := block_sound block5505_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5633_checks : checkBlock 5633 128 15300026581099491069290306987076036084218448609984868134354410538878811299280120125974502510513870267989328778112399068912275457103271727206518618024930428954227835367693081714706199863272287847134142527625099228127706541958053095009799759909570281967459881590989621244131963043690245270793170867576943224273001472546279412812375527371378701249227734734504564939203757495747339774927739400664099100073966660873061510346509813689416047599589819295847325164045851008002590096321675791882188395395647851437232219303300530398973372076004558082 = true := by decide +kernel
private theorem block5633 (n : ℕ) (hl : 5633 ≤ n) (hu : n < 5761) : HasWitness n := block_sound block5633_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5761_checks : checkBlock 5761 128 6609836717619352447564322526206524806777894303604150732772715039957149373987887642568968272053233811882385344593099679102297134504085844136498308864166811046200397577511226369302170840285184373719359683228829201500376882778233239916134497179677776841502851547851766869616391041347633367813175748980932060276009700607940152300312787485949777163325786867059137806954188592006551951517024562213584856769282604160546900962311809364605247831593279685963572304696674637987736950905945526966878398720078113987283467083157442847547665622021210512 = true := by decide +kernel
private theorem block5761 (n : ℕ) (hl : 5761 ≤ n) (hu : n < 5889) : HasWitness n := block_sound block5761_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block5889_checks : checkBlock 5889 128 11210510123584280996141117843608691052174388811764171225149224300518764485564159153757285011976501926625962879484316010892592262613213862157152931865619018987360809051679955648710930584007523439931743831079927878998268161950069463364800895244987362628128658694524252380476272604632381195540927051324065720398016224415637727625792632499084309449321161839009887871493416713644877752272871473122761560530209996789887118594161040172467472042054609033537954073069878207913122618268376793634721797223916206338515232088020091230404622793568208644 = true := by decide +kernel
private theorem block5889 (n : ℕ) (hl : 5889 ≤ n) (hu : n < 6017) : HasWitness n := block_sound block5889_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6017_checks : checkBlock 6017 128 21844113025327348704434549128219077517200402961446139161932910620613988254650651740055795257293044601807126249081541431375359698884650676083331456237573526198644647415078788951057315366193176260940870834676300960469963208897207751809863471282840358515810894057818911782827597878897959474437439590792093741118125218973329319494418722086361156740696666678145297452672039677452462150120696719136814888113883242521164726517571328534805288524967941038967358736748138605511451961358358721427400878757853452254267232997629744494650650043848377986 = true := by decide +kernel
private theorem block6017 (n : ℕ) (hl : 6017 ≤ n) (hu : n < 6145) : HasWitness n := block_sound block6017_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6145_checks : checkBlock 6145 128 37324174836441996397862331814080695545121966576663763604406640008749932013950486185865629690168054601432395476771999422498917148199209151697230415977676403971698986053628776123821196539891764256571929017416165020747021280531111351915184209648609918353873761878812587679891887396168530827527820933767909630941102492689269896730894749705263252714754750668987088363967614753354653922273719062088132720666206536433925588233891299360745961816094422399154605577107449906415748142670235168600903515278569782961821644939222466802442763794525504386 = true := by decide +kernel
private theorem block6145 (n : ℕ) (hl : 6145 ≤ n) (hu : n < 6273) : HasWitness n := block_sound block6145_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6273_checks : checkBlock 6273 128 50286851523707623861332061142301385747767569290028930183511592921127897105357634937868007282502422286573660737437175685832272835707319236574800561048200866571068030398026924546138145828509357576738154153960153195872612912292944567210087670192908009518609804531777662519010581419852892361249142541275001571742480853210108400790521884095810391636835293750435461617091481441586541788765211749026665048135088792548786426767730571518485435621370262042352854461194014545257805586401648194433052305056199440578807088539823689602112890138095878403 = true := by decide +kernel
private theorem block6273 (n : ℕ) (hl : 6273 ≤ n) (hu : n < 6401) : HasWitness n := block_sound block6273_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6401_checks : checkBlock 6401 128 15280720232830399294719868084862388952848582712409665414570384150500830547605194694183294688058800742819872594334640662826851827244133237680557450238887412006687557237689274672643788030054810082432065989958628015768083558611362833243895072548557818582836587058082584227022684147819193647369737251479106289304329559036090901330517353126133681123598426902830630520793029060323168639688886455948497172506865813058852089610566049371323009584188848772862530262133759529571316984026998462834590735649651380414208937976666134868015127719315541638 = true := by decide +kernel
private theorem block6401 (n : ℕ) (hl : 6401 ≤ n) (hu : n < 6529) : HasWitness n := block_sound block6401_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6529_checks : checkBlock 6529 128 67680784945906544247563069715183375700449584646215575994342585413430234569301815305804668087603562932463961723849298720776486734606050698950175311434403636738458703539034884847470523334915203386167865558158942312987264799103238342386854573882800245312768963173993871314042319480183512196957143720071242150173538809359707738582341903121885519976813141318854905067446944455774447321318163944124069547922166884597461073024343039938508433403348590698862699768635500249039134370394258863154858139063026251153142662241400770664444577661176562578 = true := by decide +kernel
private theorem block6529 (n : ℕ) (hl : 6529 ≤ n) (hu : n < 6657) : HasWitness n := block_sound block6529_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6657_checks : checkBlock 6657 128 24156948598571664347334638586919854840652108294122560097858395145663467809520337058881257710892961174726294692198076539263436242461043136436644673757205113459265171124078484896906018835719132292645505055476330099338052343840350800902618051980758339778993644742917600276688026515349474199605416876988557833102423297162950044710841662820830527376796027794457820565791567346365649594516429337524716709517338737765857628981448747660108589167162308255797644332085932564491594908880581538092962017398974948319182728885964181942692097101200903810 = true := by decide +kernel
private theorem block6657 (n : ℕ) (hl : 6657 ≤ n) (hu : n < 6785) : HasWitness n := block_sound block6657_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6785_checks : checkBlock 6785 128 11004629822344676931636272961720762870833248239724342033517331311951513058108464882028847715984131400060455816009482261040591751644957667192640025962989430720701761398715221762368622240886109490799263572875565778176062307325733338607161022417685388369217485073986115258716014578163362570571719308338963853462002767653404183697530896157190446227018897204039681852919464888623493816783389019753608067574483793092405177348961910613507515570136519670611460828221105455338038464731787397325107353291774717712526505222781786640023429658727056778 = true := by decide +kernel
private theorem block6785 (n : ℕ) (hl : 6785 ≤ n) (hu : n < 6913) : HasWitness n := block_sound block6785_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block6913_checks : checkBlock 6913 128 13152054745599584601564625659050333918158138397664587554793667545991122256948048055619690435777993565895146727403494527972102062170433953730644069837029837194388849869335105452975564969247741199241155859984272324055179251693452379194329972589688808252162282374316938210933094564562711490508512656056545082073891860664313405467094076571788103457794870562247825020280184472369826730700679215679966548417629911050010170228670604938183938495185737704586649284767460343169280966758279327820096029845076066071410439098311385316984061749572567683 = true := by decide +kernel
private theorem block6913 (n : ℕ) (hl : 6913 ≤ n) (hu : n < 7041) : HasWitness n := block_sound block6913_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7041_checks : checkBlock 7041 128 11022328794855670050298210829492943972384184912245245428534792138514559906055642020141635204480515268793626404971540646632729202739444580439468291828583978066593503961300115018618593549138932944359641034992356720843120146510395173670359126648612960190798709527891687011861466177072004353150931981449080400137131265408434325367043449894394446131322164876624418270272658296859913670092583446149528860129297980718921163454920364081551115800937861626273897623514582551759717348340815715715187303042950058084029076146367778418453654440180204934 = true := by decide +kernel
private theorem block7041 (n : ℕ) (hl : 7041 ≤ n) (hu : n < 7169) : HasWitness n := block_sound block7041_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7169_checks : checkBlock 7169 128 10923315102644159170625507172871529627051765561131676723452446082984126244801323906312777229022772086770486710185067617609927935740983223237772502952311145878555263249660574636324392642843543920728021741785402714704790722356085767319977710192051914213833795332103252901985581254526628413769397810873429594522024065597525860157611329248414285878900037281081094939989467548993983704174965706912025897722136223933704538104592708505058046385284362507954680988744303326673347428711263947886736334602811021592957217335042752172778298185628041987 = true := by decide +kernel
private theorem block7169 (n : ℕ) (hl : 7169 ≤ n) (hu : n < 7297) : HasWitness n := block_sound block7169_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7297_checks : checkBlock 7297 128 11004629814481245968726877903044555316096024525010850207018417931527237750282921648855061354198361589478150282043917179435444199404173230386253128802983639912739256587213893965845347030825043191451085849632412234208390136282473942305958039187212228620287305735035984051235032879207736955818041943813266085848048791401770811363056150862877955031102802111307045583917762189648143201449377697881516092941851266799328318725072168331709430878981907996818356735700664554250476289113429706675054921443499136128817549655132833481506658565518328706 = true := by decide +kernel
private theorem block7297 (n : ℕ) (hl : 7297 ≤ n) (hu : n < 7425) : HasWitness n := block_sound block7297_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7425_checks : checkBlock 7425 128 6660946845724313699228007314512221619122764732489254529711346382345534304917629064929433450571657677876824897254564396009078493455304925851900917244385484937306280897296525864670835207305999739337201798696765413343116333132041591538641906578363573254495581303665167491386534484787656495696725332563194714489386430436758633340175989624912644303285253178174228258486307511507173655766835288254682024738395469549408037991365077879373163807087422750735874390659935115831103299977441251281388541469453059760612980521215070450498819106527069828 = true := by decide +kernel
private theorem block7425 (n : ℕ) (hl : 7425 ≤ n) (hu : n < 7553) : HasWitness n := block_sound block7425_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7553_checks : checkBlock 7553 128 37085156823930666255648774223077340113730510231397665078722759319936707229940911748515536588249694088160039075992260301107872066030522333636629651291995634799337574635627508815473354706279477530627925768426268463025272327263615513840301820793613009560416156693449177713324835290708282892209456956798424476727682390126771133075551742116905017701297970419206018126561883203845253562826316290311239185311197167494051063472519815701159917414394405564144589527000427868634004902949777362399574858333001166524775107902122569066816986945173882114 = true := by decide +kernel
private theorem block7553 (n : ℕ) (hl : 7553 ≤ n) (hu : n < 7681) : HasWitness n := block_sound block7553_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7681_checks : checkBlock 7681 128 15299622134040609143304915032969411212538241767900302348254423928417646773496702478313693798454180660406633045443844233881208057270211583665611207086170100433864806677188233001078202693911442479327177115842049006103093559487925493353403012734755928113293779984209964298989009095340387093741868747100814668967075777111302443386571895034416324632719675329545246918244156832404904937991197020160880634877591912615543680995106485325263636584572805987354506298702581174934042073954809399291081702249680270177787372316890508448212987130568279430 = true := by decide +kernel
private theorem block7681 (n : ℕ) (hl : 7681 ≤ n) (hu : n < 7809) : HasWitness n := block_sound block7681_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7809_checks : checkBlock 7809 128 6558597673480242246546154398077336336605237360050118607662844800254131604952297059508059262148754138483743187756522058355762409167064244965617044552924315605339675768221567442100827336493601503732439770569211494639554418602108967727165087371008694739735053699704512005162416216349860785371425737200760716834497224688928575454839873519055844494693735826695394817329716845112469363141930629009231186991732634852678639466542724384552893215783230966143704412723324413200804215916378908138038616499293710424941481163592079234041395931577877122 = true := by decide +kernel
private theorem block7809 (n : ℕ) (hl : 7809 ≤ n) (hu : n < 7937) : HasWitness n := block_sound block7809_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block7937_checks : checkBlock 7937 128 32826368226085633149546783486810296277538149285352702240389261681346676203193032002475830473994453526388069273439747737557092427833824620801608982921183250464552046187047223960704171446085817010558094050276392308283227426888234651328506788873698142875131104819189405412489120794682130687273216677880633835685947787885269042410170360276919407480918856747931904517858287454516443474273647276896385395372423466849275188466737080176629574363727527573666297691477258042265078330279720683150729810396471162441342052760009547804836112035186151048 = true := by decide +kernel
private theorem block7937 (n : ℕ) (hl : 7937 ≤ n) (hu : n < 8065) : HasWitness n := block_sound block7937_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8065_checks : checkBlock 8065 128 24157617244878194454442935456857709075044854123576657202377060933659231421502851969439060965634173313170391212100867360366013615037733113528744776646476919949267162485035231825475011985512596194980411711132428545485442553468753426122582046010096956553817135236789034169356333532324901663159173012239967444768403497042837197533989851496815867615713357808674070974357484607692382390226806046871909805099876590267028747744378611725022043114963823837379563188464931643312853450026286053397920390571983342002027228790915507622620964416955402375 = true := by decide +kernel
private theorem block8065 (n : ℕ) (hl : 8065 ≤ n) (hu : n < 8193) : HasWitness n := block_sound block8065_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8193_checks : checkBlock 8193 128 41514287515698526972344688800002201346404217074148382280023933193757853386455299562496715456900158865575346629257203101273917023176763661458825510795242139694935480477194298961283252258557887863489249402073701847449166905802190408707865388683718396512213401063182450414367961132359417317112158118725392445452720077529677160287110515538372385247805145898486610532911291779593859941561818035287967602690304937091401897191395910398454320128336457416366471574247137961631339010468993935348217011913424529025416329196806598152770411923077367052 = true := by decide +kernel
private theorem block8193 (n : ℕ) (hl : 8193 ≤ n) (hu : n < 8321) : HasWitness n := block_sound block8193_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8321_checks : checkBlock 8321 128 21839840855637741428053596957107479418357984732166538323307747725879121563173096836463353149302331065123993192862781479337962776547660401236344776970250361744938614393947159577572538727128237649530914702469902291318159421083813545377546721216704605271713967588870967855892340821145925569207591247879227539671855000894599517434127876119735645297625066412298027848709032479829119243776583403781214024816254708173196488128716271560484933532003506964929240236877381783813610269316057833154269411156136332140487359719987855973751923263016042755 = true := by decide +kernel
private theorem block8321 (n : ℕ) (hl : 8321 ≤ n) (hu : n < 8449) : HasWitness n := block_sound block8321_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8449_checks : checkBlock 8449 128 6610235925824511128887525482006490141865948164585046940892475713684618608222791386362846775274729074921818055530106789180827809346402564429232788536925549438421152067833730749933034259929702624115298962121620069244299203620127402289045327290821063353766870556929098623418740640922509897619130257346520595536108588108162632669430233381376154602234412335658134947700621443128586674572716490744653788977499498434129584991524397870593140537792373944848059469284455651986971886013649527147809180060551809100980889846094152524562239471671625602 = true := by decide +kernel
private theorem block8449 (n : ℕ) (hl : 8449 ≤ n) (hu : n < 8577) : HasWitness n := block_sound block8449_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8577_checks : checkBlock 8577 128 28432771802351627654438666254631316353324983447305621217636236998591231779749617222576635292928338247155665654331129987519012833222162358159248775666792256386071770956106460606943599256613939225356057009343373472249528623487780004282646316075763493995262248920005892969888454388209360047564177216232575514971041902907592320170166763071358275972030708751570614697436684032184087671923625335861325848571307481295593360654760153357395080090151377060426188973000541359196422177351592413066254087297693128710247851244962500031983258285178520967 = true := by decide +kernel
private theorem block8577 (n : ℕ) (hl : 8577 ≤ n) (hu : n < 8705) : HasWitness n := block_sound block8577_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8705_checks : checkBlock 8705 128 24020551113549658038722408781854588202453768272646129740708655917022013934924843628417921706923602857490077388514640273469476108982710518597592915607364775945854877051725688703461427706346217026695568569970267760529880079657923929371171913214497610027460065355159848481042077400566583223036833154747309749952494194856838117528586786637934372197529235448100452516448645952228849604415105869310115274709936116895561133645224389836652138043420434591351005422729649682546875301005821361378240534904792885260441216528259457864181229171672892163 = true := by decide +kernel
private theorem block8705 (n : ℕ) (hl : 8705 ≤ n) (hu : n < 8833) : HasWitness n := block_sound block8705_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8833_checks : checkBlock 8833 128 28483610541640934513885096177504926376915975298920392940004933680689900982638965922594684798945788615741077760136690113968185406910265234661593935937469091866992888136694599914116191461634947956444332250915778146995100354761895469352603858904467429502708790358822645633006539018328356861486018418745015258868230933450778364439023376532122887486805548137155505151214163767518221097305961307063768923751679688735932346146111187997759828342857348066792876609119445382309705114328959596599527051310368501119792409439400601298098739245339509637 = true := by decide +kernel
private theorem block8833 (n : ℕ) (hl : 8833 ≤ n) (hu : n < 8961) : HasWitness n := block_sound block8833_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block8961_checks : checkBlock 8961 128 10953528085394800050125069041591886779081051724788027975403220527843549547811844136037190250897367952439365585509795299884951148943549721209815521304442007896261994014826892659178825632997926869045929102814806693338378651537264586721450178755130404475517894872541557832981349374431221666438951628902831894839734709992766368209551187163855035887745718578467576459724388025668890550368262992362479069283418915347957449886739744366721881911538904011415825913520060637724014267210035404128092248522379377781790943273695816663329087177302753539 = true := by decide +kernel
private theorem block8961 (n : ℕ) (hl : 8961 ≤ n) (hu : n < 9089) : HasWitness n := block_sound block8961_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9089_checks : checkBlock 9089 128 10972029982132290547768844896862039532285115629700150967621883623005444879533640790445546793365799052581038798198986239917567217383118988187542196964187100010035908276103937503624250976864517524516294704261559187395204539303490874928911670173208203239379148959121037390254364605386857498773383050467565993345406539525006391888360120333702541619649902228137791909113594202069668213435685622960730865696234894288366212554907029038024400063920432845363495284412321798720729383525123748450310673040761835806776667366812240235426161162260071682 = true := by decide +kernel
private theorem block9089 (n : ℕ) (hl : 9089 ≤ n) (hu : n < 9217) : HasWitness n := block_sound block9089_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9217_checks : checkBlock 9217 128 6610763083065296586206515362981046875903983834478963978131421592052092395846719277187228911575482263141734257005142990865738541567780139807578312432048436569962127090599481898893924577309085241377063713607163077774418813062217566917329567937542037724991323778960653244677208849934160796712416130970603724610891468925039746726671477047369212378807091487306687122307207084474675533827254724136166112657147763689737101462974759368100463261305179644733323957970547823273896792870721172653603190809593350759690529669366671082018094325577057666 = true := by decide +kernel
private theorem block9217 (n : ℕ) (hl : 9217 ≤ n) (hu : n < 9345) : HasWitness n := block_sound block9217_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9345_checks : checkBlock 9345 128 6559661337555865162816423986252139957691692470017651043793458499638747530896841624893312046652761994650088275968757052093264163632750517524898798946194366371735037577554811958447282206811007680299996323593437288029663039921304455838056741187271502030487257664990958123847918927366878937717205744681437126349133825320368295727690390933858504520126425685862963756988480480170007219552664347613733725188428878656619549548933410460276744185516238895086567620425239662621564965228096103155773791841957527031911227730445196562023296836389029251 = true := by decide +kernel
private theorem block9345 (n : ℕ) (hl : 9345 ≤ n) (hu : n < 9473) : HasWitness n := block_sound block9345_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9473_checks : checkBlock 9473 128 28363036417117616283957966665960418251955485410736748209772843033509899850652600427036044784911538503064984461402668198264650704395821200068842518602492151456045953664556415845693503768262042774193393537599226129634755593191692515982261427762155405332166670939406650161752343124132808097969671813163762190371422948369121226286461680279161550964364239740594717743800830215515267965735675992168152825945777765098682629644760067532625459255350582442080368708526999786468189316621849096322058544233998377092281072709573673483714329111907303683 = true := by decide +kernel
private theorem block9473 (n : ℕ) (hl : 9473 ≤ n) (hu : n < 9601) : HasWitness n := block_sound block9473_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9601_checks : checkBlock 9601 128 11193078438165577477420746795181514485190873545976626843940345388083783114521364177227989586996463494772301964922880245303836797601453750990350036755400159385125799155283888769311017070934392801035708809002251891642414416781735522729858111604614576760709523009695027198483338925283709577887959957295478706916999795331755295082299335635004930236049488030748873283774835254452274318991133815318230457019331418107798304913935622109556363298966915898936334756665980425999371260239878308111765180823847639071965717704332421197852364638758406280 = true := by decide +kernel
private theorem block9601 (n : ℕ) (hl : 9601 ≤ n) (hu : n < 9729) : HasWitness n := block_sound block9601_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9729_checks : checkBlock 9729 128 10919989150583437837898939288109611183750910735183248366365231124568100662755250263102135879743438042369421292627657513145553595629354305662417439621895577768868284753464142571277518095248357958051160538406768536562414547283102735569247784430601735542147774563526055145890083006788547539805792791759680679476370112948028102663512540618426207529728239983758150848030940872531687038205742417136533159222483274155720725815440606358106396105217923117467170338061458490875013387316687061522188032901652373779830824106939483769272677422795409807 = true := by decide +kernel
private theorem block9729 (n : ℕ) (hl : 9729 ≤ n) (hu : n < 9857) : HasWitness n := block_sound block9729_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9857_checks : checkBlock 9857 128 37154769588391748393445066351456554435296212330499965750064025795012912425249415309626870945896465646008607287721592560109900624433062552230877248318926170156343136073577986298649164162674795370444948321390564092869368414759252904474745667554100124051005391320532494673586550868160044079191538161324761468061645829658379995833979489911207168305683789290075354565341161028616812007395426046470404127786528827248986345869055583134656016416283788610980804540949073267558369001611268174226760534340236466544929663052152417633897567777292569364 = true := by decide +kernel
private theorem block9857 (n : ℕ) (hl : 9857 ≤ n) (hu : n < 9985) : HasWitness n := block_sound block9857_checks n hl hu

set_option maxRecDepth 8192 in
private theorem block9985_checks : checkBlock 9985 16 6958903263088889526376197203338299075061604718460074932228805673858 = true := by decide +kernel
private theorem block9985 (n : ℕ) (hl : 9985 ≤ n) (hu : n < 10001) : HasWitness n := block_sound block9985_checks n hl hu
private theorem combine1to257 (n : ℕ) (hl : 1 ≤ n) (hu : n < 257) : HasWitness n := by
  by_cases h : n < 129
  · exact block1 n hl h
  · exact block129 n (by omega) hu
private theorem combine257to513 (n : ℕ) (hl : 257 ≤ n) (hu : n < 513) : HasWitness n := by
  by_cases h : n < 385
  · exact block257 n hl h
  · exact block385 n (by omega) hu
private theorem combine1to513 (n : ℕ) (hl : 1 ≤ n) (hu : n < 513) : HasWitness n := by
  by_cases h : n < 257
  · exact combine1to257 n hl h
  · exact combine257to513 n (by omega) hu
private theorem combine513to769 (n : ℕ) (hl : 513 ≤ n) (hu : n < 769) : HasWitness n := by
  by_cases h : n < 641
  · exact block513 n hl h
  · exact block641 n (by omega) hu
private theorem combine897to1153 (n : ℕ) (hl : 897 ≤ n) (hu : n < 1153) : HasWitness n := by
  by_cases h : n < 1025
  · exact block897 n hl h
  · exact block1025 n (by omega) hu
private theorem combine769to1153 (n : ℕ) (hl : 769 ≤ n) (hu : n < 1153) : HasWitness n := by
  by_cases h : n < 897
  · exact block769 n hl h
  · exact combine897to1153 n (by omega) hu
private theorem combine513to1153 (n : ℕ) (hl : 513 ≤ n) (hu : n < 1153) : HasWitness n := by
  by_cases h : n < 769
  · exact combine513to769 n hl h
  · exact combine769to1153 n (by omega) hu
private theorem combine1to1153 (n : ℕ) (hl : 1 ≤ n) (hu : n < 1153) : HasWitness n := by
  by_cases h : n < 513
  · exact combine1to513 n hl h
  · exact combine513to1153 n (by omega) hu
private theorem combine1153to1409 (n : ℕ) (hl : 1153 ≤ n) (hu : n < 1409) : HasWitness n := by
  by_cases h : n < 1281
  · exact block1153 n hl h
  · exact block1281 n (by omega) hu
private theorem combine1537to1793 (n : ℕ) (hl : 1537 ≤ n) (hu : n < 1793) : HasWitness n := by
  by_cases h : n < 1665
  · exact block1537 n hl h
  · exact block1665 n (by omega) hu
private theorem combine1409to1793 (n : ℕ) (hl : 1409 ≤ n) (hu : n < 1793) : HasWitness n := by
  by_cases h : n < 1537
  · exact block1409 n hl h
  · exact combine1537to1793 n (by omega) hu
private theorem combine1153to1793 (n : ℕ) (hl : 1153 ≤ n) (hu : n < 1793) : HasWitness n := by
  by_cases h : n < 1409
  · exact combine1153to1409 n hl h
  · exact combine1409to1793 n (by omega) hu
private theorem combine1793to2049 (n : ℕ) (hl : 1793 ≤ n) (hu : n < 2049) : HasWitness n := by
  by_cases h : n < 1921
  · exact block1793 n hl h
  · exact block1921 n (by omega) hu
private theorem combine2177to2433 (n : ℕ) (hl : 2177 ≤ n) (hu : n < 2433) : HasWitness n := by
  by_cases h : n < 2305
  · exact block2177 n hl h
  · exact block2305 n (by omega) hu
private theorem combine2049to2433 (n : ℕ) (hl : 2049 ≤ n) (hu : n < 2433) : HasWitness n := by
  by_cases h : n < 2177
  · exact block2049 n hl h
  · exact combine2177to2433 n (by omega) hu
private theorem combine1793to2433 (n : ℕ) (hl : 1793 ≤ n) (hu : n < 2433) : HasWitness n := by
  by_cases h : n < 2049
  · exact combine1793to2049 n hl h
  · exact combine2049to2433 n (by omega) hu
private theorem combine1153to2433 (n : ℕ) (hl : 1153 ≤ n) (hu : n < 2433) : HasWitness n := by
  by_cases h : n < 1793
  · exact combine1153to1793 n hl h
  · exact combine1793to2433 n (by omega) hu
private theorem combine1to2433 (n : ℕ) (hl : 1 ≤ n) (hu : n < 2433) : HasWitness n := by
  by_cases h : n < 1153
  · exact combine1to1153 n hl h
  · exact combine1153to2433 n (by omega) hu
private theorem combine2433to2689 (n : ℕ) (hl : 2433 ≤ n) (hu : n < 2689) : HasWitness n := by
  by_cases h : n < 2561
  · exact block2433 n hl h
  · exact block2561 n (by omega) hu
private theorem combine2817to3073 (n : ℕ) (hl : 2817 ≤ n) (hu : n < 3073) : HasWitness n := by
  by_cases h : n < 2945
  · exact block2817 n hl h
  · exact block2945 n (by omega) hu
private theorem combine2689to3073 (n : ℕ) (hl : 2689 ≤ n) (hu : n < 3073) : HasWitness n := by
  by_cases h : n < 2817
  · exact block2689 n hl h
  · exact combine2817to3073 n (by omega) hu
private theorem combine2433to3073 (n : ℕ) (hl : 2433 ≤ n) (hu : n < 3073) : HasWitness n := by
  by_cases h : n < 2689
  · exact combine2433to2689 n hl h
  · exact combine2689to3073 n (by omega) hu
private theorem combine3073to3329 (n : ℕ) (hl : 3073 ≤ n) (hu : n < 3329) : HasWitness n := by
  by_cases h : n < 3201
  · exact block3073 n hl h
  · exact block3201 n (by omega) hu
private theorem combine3457to3713 (n : ℕ) (hl : 3457 ≤ n) (hu : n < 3713) : HasWitness n := by
  by_cases h : n < 3585
  · exact block3457 n hl h
  · exact block3585 n (by omega) hu
private theorem combine3329to3713 (n : ℕ) (hl : 3329 ≤ n) (hu : n < 3713) : HasWitness n := by
  by_cases h : n < 3457
  · exact block3329 n hl h
  · exact combine3457to3713 n (by omega) hu
private theorem combine3073to3713 (n : ℕ) (hl : 3073 ≤ n) (hu : n < 3713) : HasWitness n := by
  by_cases h : n < 3329
  · exact combine3073to3329 n hl h
  · exact combine3329to3713 n (by omega) hu
private theorem combine2433to3713 (n : ℕ) (hl : 2433 ≤ n) (hu : n < 3713) : HasWitness n := by
  by_cases h : n < 3073
  · exact combine2433to3073 n hl h
  · exact combine3073to3713 n (by omega) hu
private theorem combine3713to3969 (n : ℕ) (hl : 3713 ≤ n) (hu : n < 3969) : HasWitness n := by
  by_cases h : n < 3841
  · exact block3713 n hl h
  · exact block3841 n (by omega) hu
private theorem combine4097to4353 (n : ℕ) (hl : 4097 ≤ n) (hu : n < 4353) : HasWitness n := by
  by_cases h : n < 4225
  · exact block4097 n hl h
  · exact block4225 n (by omega) hu
private theorem combine3969to4353 (n : ℕ) (hl : 3969 ≤ n) (hu : n < 4353) : HasWitness n := by
  by_cases h : n < 4097
  · exact block3969 n hl h
  · exact combine4097to4353 n (by omega) hu
private theorem combine3713to4353 (n : ℕ) (hl : 3713 ≤ n) (hu : n < 4353) : HasWitness n := by
  by_cases h : n < 3969
  · exact combine3713to3969 n hl h
  · exact combine3969to4353 n (by omega) hu
private theorem combine4353to4609 (n : ℕ) (hl : 4353 ≤ n) (hu : n < 4609) : HasWitness n := by
  by_cases h : n < 4481
  · exact block4353 n hl h
  · exact block4481 n (by omega) hu
private theorem combine4737to4993 (n : ℕ) (hl : 4737 ≤ n) (hu : n < 4993) : HasWitness n := by
  by_cases h : n < 4865
  · exact block4737 n hl h
  · exact block4865 n (by omega) hu
private theorem combine4609to4993 (n : ℕ) (hl : 4609 ≤ n) (hu : n < 4993) : HasWitness n := by
  by_cases h : n < 4737
  · exact block4609 n hl h
  · exact combine4737to4993 n (by omega) hu
private theorem combine4353to4993 (n : ℕ) (hl : 4353 ≤ n) (hu : n < 4993) : HasWitness n := by
  by_cases h : n < 4609
  · exact combine4353to4609 n hl h
  · exact combine4609to4993 n (by omega) hu
private theorem combine3713to4993 (n : ℕ) (hl : 3713 ≤ n) (hu : n < 4993) : HasWitness n := by
  by_cases h : n < 4353
  · exact combine3713to4353 n hl h
  · exact combine4353to4993 n (by omega) hu
private theorem combine2433to4993 (n : ℕ) (hl : 2433 ≤ n) (hu : n < 4993) : HasWitness n := by
  by_cases h : n < 3713
  · exact combine2433to3713 n hl h
  · exact combine3713to4993 n (by omega) hu
private theorem combine1to4993 (n : ℕ) (hl : 1 ≤ n) (hu : n < 4993) : HasWitness n := by
  by_cases h : n < 2433
  · exact combine1to2433 n hl h
  · exact combine2433to4993 n (by omega) hu
private theorem combine4993to5249 (n : ℕ) (hl : 4993 ≤ n) (hu : n < 5249) : HasWitness n := by
  by_cases h : n < 5121
  · exact block4993 n hl h
  · exact block5121 n (by omega) hu
private theorem combine5377to5633 (n : ℕ) (hl : 5377 ≤ n) (hu : n < 5633) : HasWitness n := by
  by_cases h : n < 5505
  · exact block5377 n hl h
  · exact block5505 n (by omega) hu
private theorem combine5249to5633 (n : ℕ) (hl : 5249 ≤ n) (hu : n < 5633) : HasWitness n := by
  by_cases h : n < 5377
  · exact block5249 n hl h
  · exact combine5377to5633 n (by omega) hu
private theorem combine4993to5633 (n : ℕ) (hl : 4993 ≤ n) (hu : n < 5633) : HasWitness n := by
  by_cases h : n < 5249
  · exact combine4993to5249 n hl h
  · exact combine5249to5633 n (by omega) hu
private theorem combine5633to5889 (n : ℕ) (hl : 5633 ≤ n) (hu : n < 5889) : HasWitness n := by
  by_cases h : n < 5761
  · exact block5633 n hl h
  · exact block5761 n (by omega) hu
private theorem combine6017to6273 (n : ℕ) (hl : 6017 ≤ n) (hu : n < 6273) : HasWitness n := by
  by_cases h : n < 6145
  · exact block6017 n hl h
  · exact block6145 n (by omega) hu
private theorem combine5889to6273 (n : ℕ) (hl : 5889 ≤ n) (hu : n < 6273) : HasWitness n := by
  by_cases h : n < 6017
  · exact block5889 n hl h
  · exact combine6017to6273 n (by omega) hu
private theorem combine5633to6273 (n : ℕ) (hl : 5633 ≤ n) (hu : n < 6273) : HasWitness n := by
  by_cases h : n < 5889
  · exact combine5633to5889 n hl h
  · exact combine5889to6273 n (by omega) hu
private theorem combine4993to6273 (n : ℕ) (hl : 4993 ≤ n) (hu : n < 6273) : HasWitness n := by
  by_cases h : n < 5633
  · exact combine4993to5633 n hl h
  · exact combine5633to6273 n (by omega) hu
private theorem combine6273to6529 (n : ℕ) (hl : 6273 ≤ n) (hu : n < 6529) : HasWitness n := by
  by_cases h : n < 6401
  · exact block6273 n hl h
  · exact block6401 n (by omega) hu
private theorem combine6657to6913 (n : ℕ) (hl : 6657 ≤ n) (hu : n < 6913) : HasWitness n := by
  by_cases h : n < 6785
  · exact block6657 n hl h
  · exact block6785 n (by omega) hu
private theorem combine6529to6913 (n : ℕ) (hl : 6529 ≤ n) (hu : n < 6913) : HasWitness n := by
  by_cases h : n < 6657
  · exact block6529 n hl h
  · exact combine6657to6913 n (by omega) hu
private theorem combine6273to6913 (n : ℕ) (hl : 6273 ≤ n) (hu : n < 6913) : HasWitness n := by
  by_cases h : n < 6529
  · exact combine6273to6529 n hl h
  · exact combine6529to6913 n (by omega) hu
private theorem combine6913to7169 (n : ℕ) (hl : 6913 ≤ n) (hu : n < 7169) : HasWitness n := by
  by_cases h : n < 7041
  · exact block6913 n hl h
  · exact block7041 n (by omega) hu
private theorem combine7297to7553 (n : ℕ) (hl : 7297 ≤ n) (hu : n < 7553) : HasWitness n := by
  by_cases h : n < 7425
  · exact block7297 n hl h
  · exact block7425 n (by omega) hu
private theorem combine7169to7553 (n : ℕ) (hl : 7169 ≤ n) (hu : n < 7553) : HasWitness n := by
  by_cases h : n < 7297
  · exact block7169 n hl h
  · exact combine7297to7553 n (by omega) hu
private theorem combine6913to7553 (n : ℕ) (hl : 6913 ≤ n) (hu : n < 7553) : HasWitness n := by
  by_cases h : n < 7169
  · exact combine6913to7169 n hl h
  · exact combine7169to7553 n (by omega) hu
private theorem combine6273to7553 (n : ℕ) (hl : 6273 ≤ n) (hu : n < 7553) : HasWitness n := by
  by_cases h : n < 6913
  · exact combine6273to6913 n hl h
  · exact combine6913to7553 n (by omega) hu
private theorem combine4993to7553 (n : ℕ) (hl : 4993 ≤ n) (hu : n < 7553) : HasWitness n := by
  by_cases h : n < 6273
  · exact combine4993to6273 n hl h
  · exact combine6273to7553 n (by omega) hu
private theorem combine7553to7809 (n : ℕ) (hl : 7553 ≤ n) (hu : n < 7809) : HasWitness n := by
  by_cases h : n < 7681
  · exact block7553 n hl h
  · exact block7681 n (by omega) hu
private theorem combine7937to8193 (n : ℕ) (hl : 7937 ≤ n) (hu : n < 8193) : HasWitness n := by
  by_cases h : n < 8065
  · exact block7937 n hl h
  · exact block8065 n (by omega) hu
private theorem combine7809to8193 (n : ℕ) (hl : 7809 ≤ n) (hu : n < 8193) : HasWitness n := by
  by_cases h : n < 7937
  · exact block7809 n hl h
  · exact combine7937to8193 n (by omega) hu
private theorem combine7553to8193 (n : ℕ) (hl : 7553 ≤ n) (hu : n < 8193) : HasWitness n := by
  by_cases h : n < 7809
  · exact combine7553to7809 n hl h
  · exact combine7809to8193 n (by omega) hu
private theorem combine8193to8449 (n : ℕ) (hl : 8193 ≤ n) (hu : n < 8449) : HasWitness n := by
  by_cases h : n < 8321
  · exact block8193 n hl h
  · exact block8321 n (by omega) hu
private theorem combine8577to8833 (n : ℕ) (hl : 8577 ≤ n) (hu : n < 8833) : HasWitness n := by
  by_cases h : n < 8705
  · exact block8577 n hl h
  · exact block8705 n (by omega) hu
private theorem combine8449to8833 (n : ℕ) (hl : 8449 ≤ n) (hu : n < 8833) : HasWitness n := by
  by_cases h : n < 8577
  · exact block8449 n hl h
  · exact combine8577to8833 n (by omega) hu
private theorem combine8193to8833 (n : ℕ) (hl : 8193 ≤ n) (hu : n < 8833) : HasWitness n := by
  by_cases h : n < 8449
  · exact combine8193to8449 n hl h
  · exact combine8449to8833 n (by omega) hu
private theorem combine7553to8833 (n : ℕ) (hl : 7553 ≤ n) (hu : n < 8833) : HasWitness n := by
  by_cases h : n < 8193
  · exact combine7553to8193 n hl h
  · exact combine8193to8833 n (by omega) hu
private theorem combine8833to9089 (n : ℕ) (hl : 8833 ≤ n) (hu : n < 9089) : HasWitness n := by
  by_cases h : n < 8961
  · exact block8833 n hl h
  · exact block8961 n (by omega) hu
private theorem combine9217to9473 (n : ℕ) (hl : 9217 ≤ n) (hu : n < 9473) : HasWitness n := by
  by_cases h : n < 9345
  · exact block9217 n hl h
  · exact block9345 n (by omega) hu
private theorem combine9089to9473 (n : ℕ) (hl : 9089 ≤ n) (hu : n < 9473) : HasWitness n := by
  by_cases h : n < 9217
  · exact block9089 n hl h
  · exact combine9217to9473 n (by omega) hu
private theorem combine8833to9473 (n : ℕ) (hl : 8833 ≤ n) (hu : n < 9473) : HasWitness n := by
  by_cases h : n < 9089
  · exact combine8833to9089 n hl h
  · exact combine9089to9473 n (by omega) hu
private theorem combine9473to9729 (n : ℕ) (hl : 9473 ≤ n) (hu : n < 9729) : HasWitness n := by
  by_cases h : n < 9601
  · exact block9473 n hl h
  · exact block9601 n (by omega) hu
private theorem combine9857to10001 (n : ℕ) (hl : 9857 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 9985
  · exact block9857 n hl h
  · exact block9985 n (by omega) hu
private theorem combine9729to10001 (n : ℕ) (hl : 9729 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 9857
  · exact block9729 n hl h
  · exact combine9857to10001 n (by omega) hu
private theorem combine9473to10001 (n : ℕ) (hl : 9473 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 9729
  · exact combine9473to9729 n hl h
  · exact combine9729to10001 n (by omega) hu
private theorem combine8833to10001 (n : ℕ) (hl : 8833 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 9473
  · exact combine8833to9473 n hl h
  · exact combine9473to10001 n (by omega) hu
private theorem combine7553to10001 (n : ℕ) (hl : 7553 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 8833
  · exact combine7553to8833 n hl h
  · exact combine8833to10001 n (by omega) hu
private theorem combine4993to10001 (n : ℕ) (hl : 4993 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 7553
  · exact combine4993to7553 n hl h
  · exact combine7553to10001 n (by omega) hu
private theorem combine1to10001 (n : ℕ) (hl : 1 ≤ n) (hu : n < 10001) : HasWitness n := by
  by_cases h : n < 4993
  · exact combine1to4993 n hl h
  · exact combine4993to10001 n (by omega) hu

theorem finite_witnesses (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 10000) : HasWitness n := combine1to10001 n hl (by omega)
end TauLucas

private theorem tauTablesAgree : ∀ i : Fin 87,
    TauLucas.coeff[i.val]! = (TauRadix.values[i.val]!).natAbs := by decide +kernel

theorem OMA.solution : OMA.R_oeis_a379654_R1.H1 := by
  intro n hn hu
  obtain ⟨k,hk,hkn,h86,hprime⟩ := TauLucas.finite_witnesses n hn hu
  refine ⟨k,hk,hkn,?_⟩
  have he := tauTablesAgree (⟨k,by omega⟩ : Fin 87)
  rw [TauRadix.tau_eq k h86, ← he]
  exact hprime
