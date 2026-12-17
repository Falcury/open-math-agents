import OMAReductions.R_oeis_a324713_R1

/-!
For odd perfect N divisible by 3, put X = 3^v₃(N) and let q be the Euler prime.
We obtain 13 X^3 < N and 2 X^4 < N times the 3-part of q+1.
The argument uses a large divisor of the product of ordinary sigma factors
avoiding every prime 2 modulo 3. Quadratic reciprocity shows that q in
the 5 mod 12 branch must be supplied by those factors.
Credit: @Falcury. Sources for reused ingredients are included below.
-/

namespace OMA.R_oeis_a324713_R1_H2_R2

open ArithmeticFunction Finset
open scoped sigma

-- Euler's parity argument from @poprip, based on the project's Euler-structure step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/reductions/PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R3.lean#L17-L129 (via LTS Wiki)
private theorem euler_data {n : ℕ} (hperf : n.Perfect) (hodd : Odd n) :
    ∃ q ∈ n.primeFactors, q % 4 = 1 ∧ Odd (n.factorization q) ∧
      ∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p) := by
  let S (p a : ℕ) : ℕ := ∑ i ∈ range (a + 1), p ^ i

  have S_succ (p a : ℕ) : S p (a + 1) = p * S p a + 1 := by
    unfold S
    rw [Finset.sum_range_succ', Finset.mul_sum]
    simp [pow_succ']

  have S_mod4_one (p a : ℕ) (hp : p % 4 = 1) : S p a % 4 = (a + 1) % 4 := by
    induction a with
    | zero => simp [S]
    | succ a ih =>
      rw [S_succ]
      have h1 : (p * S p a) % 4 = S p a % 4 := by
        rw [Nat.mul_mod, hp]
        simp
      omega

  have S_mod4_three (p a : ℕ) (hp : p % 4 = 3) :
      S p a % 4 = if a % 2 = 0 then 1 else 0 := by
    induction a with
    | zero => simp [S]
    | succ a ih =>
      rw [S_succ]
      have h1 : (p * S p a) % 4 = (3 * (S p a % 4)) % 4 := by
        rw [Nat.mul_mod, hp]
      split_ifs at ih ⊢ <;> omega

  have S_parity (p a : ℕ) (hp : p % 2 = 1) : S p a % 2 = (a + 1) % 2 := by
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h | h
    · have := S_mod4_one p a h
      omega
    · have := S_mod4_three p a h
      split_ifs at this <;> omega

  have sigma_eq_prod {n : ℕ} (hn : n ≠ 0) :
      ∑ d ∈ n.divisors, d = ∏ q ∈ n.primeFactors, S q (n.factorization q) := by
    rw [← sigma_one_apply,
      ArithmeticFunction.IsMultiplicative.multiplicative_factorization _ isMultiplicative_sigma hn,
      Finsupp.prod, Nat.support_factorization]
    refine Finset.prod_congr rfl fun q hq => ?_
    rw [sigma_one_apply_prime_pow (Nat.prime_of_mem_primeFactors hq)]

  have prod_mod2 (s : Finset ℕ) (f : ℕ → ℕ) (h : ∀ x ∈ s, f x % 2 = 1) :
      (∏ x ∈ s, f x) % 2 = 1 :=
    Finset.prod_induction f (fun m => m % 2 = 1)
      (fun a b ha hb => by rw [Nat.mul_mod, ha, hb]) rfl h
  have hn2 : n % 2 = 1 := Nat.odd_iff.mp hodd
  have hn0 : n ≠ 0 := by omega
  have hpos : 0 < n := by omega
  have hsig : ∑ d ∈ n.divisors, d = 2 * n := by
    have h1 : ∑ d ∈ n.properDivisors, d = n := hperf.1
    have h2 := Nat.sum_divisors_eq_sum_properDivisors_add_self (n := n)
    omega
  have hprod := sigma_eq_prod hn0
  rw [hsig] at hprod
  have hodd_q : ∀ q ∈ n.primeFactors, q % 2 = 1 := by
    intro q hq
    exact Nat.odd_iff.mp (Odd.of_dvd_nat hodd (Nat.dvd_of_mem_primeFactors hq))
  have hex : ∃ p ∈ n.primeFactors, n.factorization p % 2 = 1 := by
    by_contra hne
    push Not at hne
    have hpm : (∏ q ∈ n.primeFactors, S q (n.factorization q)) % 2 = 1 :=
      prod_mod2 _ _ (fun q hq => by
        rw [S_parity _ _ (hodd_q q hq)]
        have := hne q hq
        omega)
    rw [← hprod] at hpm
    omega
  obtain ⟨p, hpF, hpe⟩ := hex
  have hsplit := Finset.mul_prod_erase n.primeFactors (fun q => S q (n.factorization q)) hpF
  rw [← hprod] at hsplit
  have hSp2 : S p (n.factorization p) % 2 = 0 := by
    rw [S_parity _ _ (hodd_q p hpF)]
    omega
  have hothers : ∀ q ∈ n.primeFactors.erase p, n.factorization q % 2 = 0 := by
    intro q hq
    by_contra hc
    have hqF := Finset.mem_of_mem_erase hq
    have hSq : S q (n.factorization q) % 2 = 0 := by
      rw [S_parity _ _ (hodd_q q hqF)]
      omega
    obtain ⟨c, hc'⟩ : S q (n.factorization q) ∣
        ∏ x ∈ n.primeFactors.erase p, S x (n.factorization x) :=
      Finset.dvd_prod_of_mem (fun x => S x (n.factorization x)) hq
    obtain ⟨a, ha⟩ : 2 ∣ S p (n.factorization p) := Nat.dvd_of_mod_eq_zero hSp2
    obtain ⟨b, hb⟩ : 2 ∣ S q (n.factorization q) := Nat.dvd_of_mod_eq_zero hSq
    rw [hc', ha, hb] at hsplit
    have : 2 * n = 4 * (a * b * c) := by rw [← hsplit]; ring
    omega
  have hSp4 : S p (n.factorization p) % 4 = 2 := by
    rcases (show S p (n.factorization p) % 4 = 0 ∨ S p (n.factorization p) % 4 = 2 by omega)
      with h0 | h2
    · exfalso
      obtain ⟨a, ha⟩ : 4 ∣ S p (n.factorization p) := Nat.dvd_of_mod_eq_zero h0
      rw [ha] at hsplit
      have : 2 * n = 4 * (a * ∏ x ∈ n.primeFactors.erase p, S x (n.factorization x)) := by
        rw [← hsplit]; ring
      omega
    · exact h2
  have hp4 : p % 4 = 1 := by
    have hpo := hodd_q p hpF
    rcases (show p % 4 = 1 ∨ p % 4 = 3 by omega) with h1 | h3
    · exact h1
    · exfalso
      have := S_mod4_three p (n.factorization p) h3
      rw [if_neg (by omega)] at this
      omega
  refine ⟨p, hpF, hp4, Nat.odd_iff.mpr hpe, ?_⟩
  intro q hq hqp
  exact Nat.even_iff.mpr (hothers q (Finset.mem_erase.mpr ⟨hqp,hq⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/proofs/OeisA63880.mod_216_of_a.R1.H1.R2.H2.R1.H2.R2.H1.lean#L169-L175 (via LTS Wiki)
theorem sigma_eq_prod_factorization {d : ℕ} (hd : d ≠ 0) :
    σ 1 d = ∏ p ∈ d.primeFactors, σ 1 (p ^ d.factorization p) := by
  rw [ArithmeticFunction.sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hd]
  refine Finset.prod_congr rfl ?_
  intro p hp
  rw [ArithmeticFunction.sigma_one_apply_prime_pow (Nat.mem_primeFactors.mp hp).1]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/reductions/mse-3534503.R2.lean#L43-L53 (via LTS Wiki)
lemma geom_sum_dvd_of_dvd_length (p : ℕ) {a b : ℕ} (h : a ∣ b) :
    (∑ i ∈ Finset.range a, p^i) ∣ (∑ i ∈ Finset.range b, p^i) := by
  obtain ⟨k,rfl⟩ := h
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add]
    apply dvd_add ih
    simp_rw [pow_add]
    rw [← Finset.mul_sum]
    exact dvd_mul_left _ _

-- Adapted from LTS Wiki #2394731 (MultiplierValuation.local_weight).
-- Source: submitted/c1f6b3595abb5e7416cc.lean (via LTS Wiki)
lemma local_weight {p : ℕ} (hp : p.Prime) (h3 : ¬ 3 ∣ p) (e : ℕ) :
    padicValNat 3 (sigma 1 (p ^ e)) =
      (if p % 3 = 1 then padicValNat 3 (e+1)
       else if Odd e then padicValNat 3 (p+1) + padicValNat 3 (e+1) else 0) := by
  have hp1 := hp.one_lt
  have hs : sigma 1 (p ^ e) ≠ 0 := (sigma_pos_iff.mpr (pow_pos hp.pos e)).ne'
  have geom : sigma 1 (p ^ e) * (p-1) = p ^ (e+1) - 1 := by
    rw [sigma_one_apply_prime_pow hp, geom_sum_mul_of_one_le hp1.le]
  have v := congrArg (padicValNat 3) geom
  rw [padicValNat.mul hs (by omega)] at v
  split_ifs with h1 he
  · have hl := padicValNat.pow_sub_pow (p := 3) (by decide) hp1
      (by omega) h3 (show e + 1 ≠ 0 by omega)
    rw [one_pow] at hl
    omega
  · obtain ⟨a, ha⟩ : ∃ a : ℕ, e+1 = 2*a := by
      obtain ⟨t, ht⟩ := he
      exact ⟨t+1, by omega⟩
    have hsq : p^2 % 3 = 1 := by
      rw [sq, Nat.mul_mod, show p % 3 = 2 by omega]
    have hgt : 1 < p^2 := one_lt_pow₀ hp1 (by decide)
    have hl := padicValNat.pow_sub_pow (p := 3) (by decide) hgt
      (by omega) (by omega) (show a ≠ 0 by omega)
    have hprod : p^2 - 1 = (p+1)*(p-1) := by
      rw [mul_comm, Nat.sub_mul, Nat.mul_add, sq, mul_one, one_mul]
      omega
    rw [one_pow, ← pow_mul, ← ha, hprod, padicValNat.mul (by omega) (by omega)] at hl
    have ha3 := congrArg (padicValNat 3) ha
    rw [padicValNat.mul (by decide) (by omega), padicValNat.eq_zero_of_not_dvd
      (by decide : ¬ (3 : ℕ) ∣ 2)] at ha3
    omega
  · have hmod : p^(e+1) % 3 = 2 := by
      have h2 : p^2 ≡ 1 [MOD 3] := by
        change p^2 % 3 = 1 % 3
        rw [sq, Nat.mul_mod, show p % 3 = 2 by omega]
      have he2 := Nat.not_odd_iff_even.mp he
      obtain ⟨a, ha⟩ := he2
      have h2a : (p^2)^a % 3 = 1^a % 3 := h2.pow a
      rw [pow_succ, ha, ← two_mul, pow_mul, Nat.mul_mod, h2a, one_pow,
          show p % 3 = 2 by omega]
      decide
    have hv := padicValNat.eq_zero_of_not_dvd (show ¬ 3 ∣ p^(e+1)-1 by omega)
    omega

private theorem no_foreign {q : ℕ} (hq : q.Prime) (hq3 : q%3 = 2) (p v : ℕ) :
    ¬ q ∣ (∑ i ∈ range (3^v), p^i) := by
  let : Fact q.Prime := ⟨hq⟩
  intro hd
  have ha : (∑ i ∈ range (3^v), (p : ZMod q)^i) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (p : ZMod q)^(3^v) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, ha, zero_mul]
  have hp0 : (p : ZMod q) ≠ 0 := by
    intro he
    rw [he, zero_pow (by positivity)] at hpow
    exact zero_ne_one hpow
  have h1 := orderOf_dvd_iff_pow_eq_one.mpr hpow
  have h2 := orderOf_dvd_iff_pow_eq_one.mpr (ZMod.pow_card_sub_one_eq_one hp0)
  have hc : Nat.Coprime (3^v) (q-1) :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr (by omega : ¬3 ∣ q-1)).pow_left _
  have hone : orderOf (p : ZMod q) = 1 :=
    Nat.eq_one_of_dvd_one (hc.gcd_eq_one ▸ Nat.dvd_gcd h1 h2)
  have hpeq := orderOf_eq_one_iff.mp hone
  rw [hpeq] at ha
  have hzero : ((3^v : ℕ) : ZMod q) = 0 := by simpa using ha
  have hdiv := hq.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp hzero)
  exact (by omega : q ≠ 3) ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).mp hdiv)

/-- The Euler prime in the 5 mod 12 branch cannot come from the component at three. -/
theorem misses_three {q e : ℕ} (hq : q.Prime) (h4 : q%4 = 1) (h3 : q%3 = 2)
    (he : Even e) : ¬ q ∣ σ 1 (3^e) := by
  let : Fact q.Prime := ⟨hq⟩
  intro hd
  rw [sigma_one_apply_prime_pow Nat.prime_three] at hd
  have hsum : (∑ i ∈ range (e+1), (3 : ZMod q)^i) = 0 := by
    simpa using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have hpow : (3 : ZMod q)^(e+1) = 1 := by
    apply sub_eq_zero.mp
    rw [← geom_sum_mul, hsum, zero_mul]
  have hs : IsSquare ((3 : ℕ) : ZMod q) := by
    obtain ⟨t,ht⟩ := he
    refine ⟨(3 : ZMod q)^(t+1), ?_⟩
    rw [← pow_add, show t+1+(t+1)=e+1+1 by omega, pow_succ, hpow, one_mul]
    norm_num
  have hsq := (ZMod.exists_sq_eq_prime_iff_of_mod_four_eq_one h4 (by decide : 3 ≠ 2)).mp hs
  have hq' : (q : ZMod 3) = 2 := by
    rw [← ZMod.natCast_mod q 3, h3]
    norm_num
  rw [hq'] at hsq
  exact (by decide : ¬ IsSquare (2 : ZMod 3)) hsq

private theorem geom_lb (p v : ℕ) (hp : 7 ≤ p) :
    49^v ≤ ∑ i ∈ range (3^v), p^i := by
  have hv : 2*v < 3^v := by
    induction v with
    | zero => simp
    | succ v ih => rw [pow_succ]; omega
  calc
    49^v = 7^(2*v) := by rw [pow_mul]; rfl
    _ ≤ p^(2*v) := Nat.pow_le_pow_left hp _
    _ ≤ _ := single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _) (mem_range.mpr hv)

/-- A component with even exponent or base 1 mod 3 has a large divisor
free of all primes 2 mod 3. Its size pays for the 3-adic valuation. -/
theorem component {p a : ℕ} (hp : p.Prime) (ho : Odd p) (h3 : p ≠ 3)
    (ha : Even a ∨ p%3 = 1) :
    ∃ d, d ∣ σ 1 (p^a) ∧ 49^(padicValNat 3 (σ 1 (p^a))) ≤ d ∧
      ∀ r : ℕ, r.Prime → r%3 = 2 → ¬ r ∣ d := by
  have hnd : ¬ 3 ∣ p := by
    intro h
    exact h3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp h).symm
  by_cases h : p%3 = 1
  · have hlo : 7 ≤ p := by
      have := hp.two_le
      have := Nat.odd_iff.mp ho
      omega
    let v := padicValNat 3 (a+1)
    refine ⟨∑ i ∈ range (3^v), p^i, ?_, ?_, fun _ hr hr3 => no_foreign hr hr3 p v⟩
    · rw [sigma_one_apply_prime_pow hp]
      exact geom_sum_dvd_of_dvd_length p pow_padicValNat_dvd
    · rw [local_weight hp hnd, if_pos h]
      exact geom_lb p _ hlo
  · have he := ha.resolve_right h
    refine ⟨1,one_dvd _,?_,fun _ hr _ => hr.not_dvd_one⟩
    rw [local_weight hp hnd,if_neg h,if_neg (Nat.not_odd_iff_even.mpr he),pow_zero]

theorem many_components (s : Finset ℕ) (a : ℕ → ℕ)
    (h : ∀ p ∈ s, p.Prime ∧ Odd p ∧ p ≠ 3 ∧ (Even (a p) ∨ p%3 = 1)) :
    ∃ d, d ∣ (∏ p ∈ s, σ 1 (p^(a p))) ∧
      49^(padicValNat 3 (∏ p ∈ s, σ 1 (p^(a p)))) ≤ d ∧
      ∀ r : ℕ, r.Prime → r%3 = 2 → ¬ r ∣ d := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_dvd _,by simp,fun _ hr _ => hr.not_dvd_one⟩
  | @insert p s hp ih =>
    obtain ⟨hpr,ho,h3,ha⟩ := h p (mem_insert_self ..)
    have hs (x : ℕ) (hx : x ∈ s) := h x (mem_insert_of_mem hx)
    obtain ⟨d,hd,hd',hd''⟩ := component hpr ho h3 ha
    obtain ⟨e,he,he',he''⟩ := ih hs
    rw [prod_insert hp]
    refine ⟨d*e,mul_dvd_mul hd he,?_,?_⟩
    · have hp0 := (sigma_pos_iff (k := 1) |>.mpr (pow_pos hpr.pos (a p))).ne'
      have hs0 : (∏ x ∈ s, σ 1 (x^(a x))) ≠ 0 :=
        prod_ne_zero_iff.mpr fun x hx => (sigma_pos_iff.mpr (pow_pos (hs x hx).1.pos _)).ne'
      rw [padicValNat.mul hp0 hs0, pow_add]
      exact Nat.mul_le_mul hd' he'
    · intro r hr hr3 hrde
      exact (hr.dvd_mul.mp hrde).elim (hd'' r hr hr3) (he'' r hr hr3)

private theorem odd_half {x : ℕ} (hx : Odd x) :
    2 * 3^(padicValNat 3 (x+1)) ≤ x+1 := by
  obtain ⟨t,rfl⟩ := hx
  rw [show 2*t+1+1=2*(t+1) by omega, padicValNat.mul (by decide) (by omega),
    padicValNat.eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2), zero_add]
  exact Nat.mul_le_mul_left 2 (Nat.le_of_dvd (by omega) pow_padicValNat_dvd)

/-- The Euler component can be cheap in isolation, but a second copy
of q from another divisor sum supplies the missing factor. -/
theorem special {q a : ℕ} (hq : q.Prime) (ho : Odd q) (h3 : q%3 = 2) (ha : Odd a) :
    10 * 9^(padicValNat 3 (q+1)) * 49^(padicValNat 3 (a+1)) ≤ 3 * (q * σ 1 (q^a)) := by
  obtain ⟨t,ht⟩ := ha
  have hlow : 5 ≤ q := by have := Nat.odd_iff.mp ho; omega
  have hl : (q+1) * (q^2)^t ≤ σ 1 (q^a) := by
    rw [sigma_one_apply_prime_pow hq, ht, sum_range_succ, sum_range_succ,
      pow_succ q (2*t), ← pow_mul q 2 t]
    nlinarith only [Nat.zero_le (∑ i ∈ range (2*t),q^i)]
  have hs : 49^(padicValNat 3 (a+1)) ≤ (q^2)^t := by
    let v := padicValNat 3 (a+1)
    have h := odd_half (show Odd a from ⟨t,ht⟩)
    have h' : 3^v ≤ t+1 := by dsimp [v]; omega
    have hv : 2*v < 3^v := by
      clear h'
      induction v with
      | zero => simp
      | succ i ih => rw [pow_succ]; omega
    calc
      _ ≤ ((q^2)^2)^v := Nat.pow_le_pow_left (by
        have := Nat.pow_le_pow_left (Nat.pow_le_pow_left hlow 2) 2
        norm_num at this
        omega) _
      _ ≤ (q^2)^t := by
        rw [← pow_mul]
        exact Nat.pow_le_pow_right (by positivity) (by omega)
  let b := padicValNat 3 (q+1)
  have he : 10 * 9^b ≤ 3 * (q * (q+1)) := by
    have hB : 2*3^b ≤ q+1 := odd_half ho
    have h1 := Nat.pow_le_pow_left hB 2
    have h2 := Nat.mul_le_mul_right (q+1) (show 5*(q+1) ≤ 6*q by omega)
    rw [show (9:ℕ)^b=(3^b)^2 by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl]
    nlinarith only [h1,h2]
  calc
    _ ≤ 3 * (q * (q+1)) * (q^2)^t := Nat.mul_le_mul he hs
    _ = 3 * (q * ((q+1)*(q^2)^t)) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hl)

private theorem convert_cost {b t R : ℕ} (h : 10*9^b*49^t ≤ 3*R) :
    3*27^(b+t) ≤ 3^b * R ∧ (b < b+t → 18*9^(b+t) < R) := by
  constructor
  · have hh : 9*9^b*27^t ≤ 3*R :=
      (Nat.mul_le_mul (Nat.mul_le_mul_right _ (by decide : 9 ≤ 10))
        (Nat.pow_le_pow_left (by decide : 27 ≤ 49) t)).trans h
    have h' := Nat.mul_le_mul_left (3^b) hh
    rw [pow_add, show (27:ℕ)^b = 3^b * 9^b by rw [← mul_pow]; rfl]
    nlinarith only [h']
  · intro hbt
    obtain ⟨r,hr⟩ : ∃ r : ℕ, t = r+1 := ⟨t-1,by omega⟩
    rw [hr,pow_succ] at h
    have h' := Nat.mul_le_mul_left (9^b) (Nat.pow_le_pow_left (by decide : 9 ≤ 49) r)
    have h0 : 0 < 9^b * 9^r := by positivity
    rw [hr,pow_add,pow_succ 9]
    nlinarith only [h,h',h0]

private theorem ratio49 (e : ℕ) (h : 2 ≤ e) : 18*9^e < 49^e := by
  induction e,h using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ,pow_succ 49,← Nat.mul_assoc]
    exact (Nat.mul_lt_mul_of_pos_right ih (by decide : 0 < 9)).trans_le
      (Nat.mul_le_mul_left _ (by decide))

private theorem mult49 (e : ℕ) (h : 2 ≤ e) : 3*27^e ≤ 49^e := by
  induction e,h using Nat.le_induction with
  | base => decide
  | succ e he ih =>
    rw [pow_succ,pow_succ 49,← Nat.mul_assoc]
    exact Nat.mul_le_mul ih (by decide)

private theorem missing_self {q a : ℕ} (hq : q.Prime) :
    ¬ q ∣ σ 1 (q^a) := by
  rw [sigma_one_apply_prime_pow hq, sum_range_succ']
  simp_rw [pow_succ',pow_zero,← mul_sum]
  intro hd
  exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_mul_right q _)).mp hd)

/- Write R for the divisor sum after removing the full 3-component.
The price 3^v₃(q+1) is the only loss in the lower bound. -/
set_option maxHeartbeats 1600000 in
theorem residual_bound {n e q : ℕ} (hn : n.Perfect) (ho : Odd n)
    (h3 : 3 ∈ n.primeFactors) (he : e = n.factorization 3) (heven : Even e)
    (he2 : 2 ≤ e) (hq : q ∈ n.primeFactors) (hq4 : q%4=1)
    (hqa : Odd (n.factorization q)) (hrest : ∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) :
    let b := padicValNat 3 (q+1)
    b ≤ e ∧ ∃ R : ℕ, 2*n = σ 1 (3^e) * R ∧ 3*27^e ≤ 3^b * R ∧ (b < e → 18*9^e < R) := by
  let b := padicValNat 3 (q+1)
  let s := n.primeFactors.erase 3
  let f (p : ℕ) := σ 1 (p^(n.factorization p))
  let R := ∏ p ∈ s, f p
  have pq := Nat.prime_of_mem_primeFactors hq
  have oq := Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors hq)
  have q3 : q ≠ 3 := by omega
  have hqs : q ∈ s := mem_erase.mpr ⟨q3,hq⟩
  have fx (p : ℕ) (hp : p ∈ s) : 0 < f p :=
    sigma_pos_iff.mpr (pow_pos (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp)).pos _)
  have rpos : 0 < R := prod_pos fx
  have hprod : 2*n = σ 1 (3^e) * R := by
    rw [← (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn, ← sigma_one_apply,
      sigma_eq_prod_factorization hn.2.ne', he]
    exact (mul_prod_erase n.primeFactors f h3).symm
  have hsn : ¬ 3 ∣ σ 1 (3^e) := missing_self Nat.prime_three
  have hv : padicValNat 3 R = e := by
    have h := congrArg (padicValNat 3) hprod
    rw [padicValNat.mul (by decide) hn.2.ne',
      padicValNat.mul (sigma_pos_iff.mpr (by positivity)).ne' rpos.ne',
      padicValNat.eq_zero_of_not_dvd hsn,
      padicValNat.eq_zero_of_not_dvd (by decide : ¬ (3:ℕ) ∣ 2)] at h
    rw [he,Nat.factorization_def _ Nat.prime_three]
    omega
  have prop (p : ℕ) (hp : p ∈ s) : p.Prime ∧ Odd p ∧ p ≠ 3 := by
    obtain ⟨h,h'⟩ := mem_erase.mp hp
    exact ⟨Nat.prime_of_mem_primeFactors h',Odd.of_dvd_nat ho (Nat.dvd_of_mem_primeFactors h'),h⟩
  have hnd : ¬ 3 ∣ q := fun h =>
    q3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three pq).mp h).symm
  by_cases hq1 : q%3 = 1
  · have hb : padicValNat 3 (q+1) = 0 := padicValNat.eq_zero_of_not_dvd (by omega)
    have h (p : ℕ) (hp : p ∈ s) :
        p.Prime ∧ Odd p ∧ p ≠ 3 ∧ (Even (n.factorization p) ∨ p%3=1) := by
      obtain ⟨a,c,d⟩ := prop p hp
      refine ⟨a,c,d,?_⟩
      by_cases hh : p=q
      · exact .inr (hh.symm ▸ hq1)
      · exact .inl (hrest p (mem_of_mem_erase hp) hh)
    obtain ⟨d,hdiv,hlo,_⟩ := many_components s (fun p => n.factorization p) h
    change 49^(padicValNat 3 R) ≤ d at hlo
    rw [hv] at hlo
    refine ⟨by simp [hb], R,hprod,?_⟩
    rw [hb,pow_zero,one_mul]
    have hu := hlo.trans (Nat.le_of_dvd rpos hdiv)
    exact ⟨(mult49 e he2).trans hu, fun _ => (ratio49 e he2).trans_le hu⟩
  have hq2 : q%3 = 2 := by omega
  let M := ∏ p ∈ s.erase q, f p
  have hmpos : 0 < M := prod_pos fun p hp => fx p (mem_of_mem_erase hp)
  have rs : R = f q * M := (mul_prod_erase s f hqs).symm
  have hvm : padicValNat 3 (f q) + padicValNat 3 M = e := by
    rw [← padicValNat.mul (fx _ hqs).ne' hmpos.ne',← rs,hv]
  have hb : padicValNat 3 (q+1) ≤ e := by
    dsimp [f] at hvm
    rw [local_weight pq hnd, if_neg hq1, if_pos hqa] at hvm
    omega
  refine ⟨hb,R,hprod,?_⟩
  have hqm : q ∣ M := by
    have hd : q ∣ 2*n := dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors hq) _
    rw [hprod,rs] at hd
    have hr := (pq.dvd_mul.mp hd).resolve_left (misses_three pq hq4 hq2 heven)
    exact (pq.dvd_mul.mp hr).resolve_left (missing_self pq)
  have h (p : ℕ) (hp : p ∈ s.erase q) :
      p.Prime ∧ Odd p ∧ p ≠ 3 ∧ (Even (n.factorization p) ∨ p%3=1) := by
    obtain ⟨h,h'⟩ := mem_erase.mp hp
    obtain ⟨a,c,d⟩ := prop p h'
    exact ⟨a,c,d,.inl (hrest p (mem_of_mem_erase h') h)⟩
  obtain ⟨d,hdiv,hlo,hex⟩ := many_components (s.erase q) (fun p => n.factorization p) h
  have hqd : q*d ∣ M :=
    (pq.coprime_iff_not_dvd.mpr (hex q pq hq2)).mul_dvd_of_dvd_of_dvd hqm hdiv
  have hdm : q * 49^(padicValNat 3 M) ≤ M :=
    (Nat.mul_le_mul_left q hlo).trans (Nat.le_of_dvd hmpos hqd)
  let v := padicValNat 3 (n.factorization q + 1)
  let t := padicValNat 3 M
  have heq : e = b+(v+t) := by
    dsimp [f] at hvm
    rw [local_weight pq hnd, if_neg hq1, if_pos hqa, Nat.add_assoc] at hvm
    exact hvm.symm
  have hu : 10*9^b*49^v ≤ 3*(q*f q) := special pq oq hq2 hqa
  rw [heq]
  apply convert_cost
  calc
    _ = (10*9^b*49^v) * 49^t := by rw [pow_add, Nat.mul_assoc (10*9^b)]
    _ ≤ 3*(q*f q) * 49^t := Nat.mul_le_mul_right _ hu
    _ = 3 * (f q * (q * 49^t)) := by ring
    _ ≤ 3 * R := by rw [rs]; exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ hdm)

theorem power_bound {n : ℕ} (hn : n.Perfect) (ho : Odd n) (h3 : 3 ∣ n) :
    let e := n.factorization 3
    ∃ q ∈ n.primeFactors, q%4 = 1 ∧ Odd (n.factorization q) ∧
      (∀ p ∈ n.primeFactors, p ≠ q → Even (n.factorization p)) ∧
      Even e ∧ 2 ≤ e ∧ padicValNat 3 (q+1) ≤ e ∧
      2 * (3^e)^4 < n * 3^(padicValNat 3 (q+1)) ∧
      (padicValNat 3 (q+1) < e → 13 * (3^e)^3 < n) := by
  let e := n.factorization 3
  obtain ⟨q,hq,h4,hodd,hr⟩ := euler_data hn ho
  have ht := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,hn.2.ne'⟩
  have hev : Even e := hr 3 ht (by omega)
  have he2 : 2 ≤ e := by
    have hpos : 0 < e := Nat.prime_three.factorization_pos_of_dvd hn.2.ne' h3
    have := Nat.even_iff.mp hev
    omega
  obtain ⟨hb,R,heq,hl,hstrong⟩ := residual_bound hn ho ht rfl hev he2 hq h4 hodd hr
  refine ⟨q,hq,h4,hodd,hr,hev,he2,hb,?_,?_⟩
  case refine_2 =>
    intro hlt
    have hs : 13*3^e ≤ 9 * σ 1 (3^e) := by
      have h := geom_sum_mul_of_one_le (by decide : 1 ≤ (3:ℕ)) (e+1)
      rw [pow_succ] at h
      rw [sigma_one_apply_prime_pow Nat.prime_three]
      have := Nat.pow_le_pow_right (by decide : 0 < 3) he2
      omega
    have hS : 0 < σ 1 (3^e) := sigma_pos_iff.mpr (by positivity)
    have hx := Nat.mul_lt_mul_of_pos_left (hstrong hlt) hS
    rw [show (9:ℕ)^e = (3^e)^2 by rw [← pow_mul,Nat.mul_comm,pow_mul]; rfl] at hx
    nlinarith only [heq,hx,Nat.mul_le_mul_right ((3^e)^2) hs]
  have hs : 4 * 3^e < 3 * σ 1 (3^e) := by
    have h := geom_sum_mul_of_one_le (by decide : 1 ≤ (3:ℕ)) (e+1)
    rw [pow_succ] at h
    rw [sigma_one_apply_prime_pow Nat.prime_three]
    have := Nat.pow_le_pow_right (by decide : 0 < 3) he2
    omega
  let b := padicValNat 3 (q+1)
  suffices 2 * (2 * (3^e)^4) < 2 * (n * 3^b) from Nat.lt_of_mul_lt_mul_left this
  calc
    2 * (2 * (3^e)^4) = (4 * 3^e) * 27^e := by
      rw [show (27 : ℕ)^e = (3^e)^3 by rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl]
      ring
    _ < (3 * σ 1 (3^e)) * 27^e := Nat.mul_lt_mul_of_pos_right hs (by positivity)
    _ = σ 1 (3^e) * (3*27^e) := by ring
    _ ≤ σ 1 (3^e) * (3^b * R) := Nat.mul_le_mul_left _ hl
    _ = (2*n)*3^b := by rw [heq]; ring
    _ = 2 * (n * 3^b) := Nat.mul_assoc ..

/-- No power of three dividing an odd perfect number can reach the
cube root of half that number. -/
theorem cube_bound {n : ℕ} (hn : n.Perfect) (ho : Odd n) (h3 : 3 ∣ n) :
    2 * (3^(n.factorization 3))^3 < n := by
  obtain ⟨q,_,_,_,_,_,_,hb,h,_⟩ := power_bound hn ho h3
  have h' := h.trans_le (Nat.mul_le_mul_left n (Nat.pow_le_pow_right (by decide : 0 < 3) hb))
  rw [show 4=3+1 by rfl, pow_succ (3^(n.factorization 3)), ← Nat.mul_assoc] at h'
  exact Nat.lt_of_mul_lt_mul_right h'

-- The following two helpers are due to @physbuzz.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/reductions/oeis-a249902.R1.lean#L7-L9 (via LTS Wiki)
lemma sigma_ge (n : ℕ) (hn : 0 < n) : n ≤ sigma 1 n := by
  rw [sigma_one_apply]
  exact Finset.single_le_sum (f := fun i : ℕ => i) (fun _ _ => Nat.zero_le _) (Nat.mem_divisors.mpr ⟨dvd_refl n,hn.ne'⟩)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/reductions/oeis-a249902.R1.lean#L11-L20 (via LTS Wiki)
lemma power_of_sigma_prime (n : ℕ) (hs : (sigma 1 n).Prime) : IsPrimePow n := by
  induction n using Nat.recOnPosPrimePosCoprime with
  | prime_pow p k hp hk => exact (isPrimePow_nat_iff _).mpr ⟨p,k,hp,hk,rfl⟩
  | zero => exact False.elim (Nat.not_prime_zero (by simpa using hs))
  | one => exact False.elim (Nat.not_prime_one (by simpa using hs))
  | coprime a b ha hb hab _ _ =>
    rw [isMultiplicative_sigma.map_mul_of_coprime hab] at hs
    have A := sigma_ge a (by omega)
    have B := sigma_ge b (by omega)
    exact False.elim (Nat.not_prime_mul (by omega) (by omega) hs)

-- Adapted from @Alewawa's calculation of the cofactor at three.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/reductions/PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2.lean#L25-L29 (via LTS Wiki)
private theorem sigma_three_pow_succ (e : ℕ) :
    sigma 1 (3 ^ (e + 1)) = 3 * sigma 1 (3 ^ e) + 1 := by
  rw [sigma_one_apply_prime_pow Nat.prime_three, sigma_one_apply_prime_pow Nat.prime_three,
    Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/reductions/PerfectNumbers.odd_perfect_number_conjecture.R1.H1.R2.lean#L37-L43 (via LTS Wiki)
private theorem sigma_three_pow_mod_four (e : ℕ) :
    sigma 1 (3 ^ e) % 4 = if e % 2 = 0 then 1 else 0 := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [sigma_three_pow_succ]
    split at ih <;> split <;> omega

theorem cofactor {n e : ℕ} (hn : n.Perfect) (hnodd : Odd n)
    (heq : e = n.factorization 3) (hev : Even e) :
    let s := σ 1 (3^e)
    ∃ k : ℕ, Odd k ∧ ¬3 ∣ k ∧ n = 3^e * (s*k) ∧ σ 1 (s*k) = 2*3^e*k := by
  subst e
  have hn0 := hn.2.ne'
  let e := n.factorization 3
  let m := n / 3 ^ e
  have hnm : 3 ^ e * m = n := Nat.ordProj_mul_ordCompl_eq_self n 3
  have hmdiv : m ∣ n := Nat.ordCompl_dvd n 3
  have hm3 : ¬ 3 ∣ m := Nat.not_dvd_ordCompl Nat.prime_three hn0
  have hcop : (3 ^ e).Coprime m := (Nat.coprime_ordCompl Nat.prime_three hn0).pow_left e
  have hsig : sigma 1 n = 2 * n := by
    rw [sigma_one_apply]
    exact (Nat.perfect_iff_sum_divisors_eq_two_mul hn.2).mp hn

  let s := sigma 1 (3 ^ e)
  have hmul : s * sigma 1 m = (2 * 3 ^ e) * m := by
    calc
      s * sigma 1 m = sigma 1 (3 ^ e * m) :=
        (isMultiplicative_sigma.map_mul_of_coprime hcop).symm
      _ = 2 * (3 ^ e * m) := by rw [hnm, hsig]
      _ = (2 * 3 ^ e) * m := by rw [Nat.mul_assoc]

  have hmod4 : s % 4 = if e % 2 = 0 then 1 else 0 := sigma_three_pow_mod_four e
  have heven : e%2=0 := Nat.even_iff.mp hev
  have hs2 : ¬ 2 ∣ s := by
    rw [Nat.dvd_iff_mod_eq_zero]
    have hs4 : s % 4 = 1 := by simpa [heven] using hmod4
    omega
  have hs3 : ¬ 3 ∣ s := missing_self Nat.prime_three
  have hscoprime : s.Coprime (2 * 3 ^ e) :=
    ((Nat.prime_two.coprime_iff_not_dvd.mpr hs2).symm).mul_right
      ((Nat.prime_three.coprime_iff_not_dvd.mpr hs3).symm.pow_right e)
  have hsdvd : s ∣ (2 * 3 ^ e) * m := hmul ▸ dvd_mul_right s (sigma 1 m)
  obtain ⟨k, hk⟩ := hscoprime.dvd_of_dvd_mul_left hsdvd
  have hkdiv : k ∣ m := hk ▸ dvd_mul_left k s
  have hkodd := hnodd.of_dvd_nat (hkdiv.trans hmdiv)
  have hk3 : ¬ 3 ∣ k := fun h => hm3 (h.trans hkdiv)
  have hspos : 0 < s := by omega
  have hcofactor : sigma 1 (s * k) = (2 * 3 ^ e) * k := by
    rw [hk] at hmul
    apply Nat.mul_left_cancel hspos
    calc
      s * sigma 1 (s * k) = (2 * 3 ^ e) * (s * k) := hmul
      _ = s * ((2 * 3 ^ e) * k) := by ac_rfl
  exact ⟨k,hkodd,hk3,by rw [← hk]; exact hnm.symm,hcofactor⟩

private theorem prime_sigma_bound {s : ℕ} (h : (σ 1 s).Prime) (h2 : ¬2 ∣ s) (h3 : ¬3 ∣ s) :
    4 * σ 1 s < 5 * s := by
  obtain ⟨p,a,hp,ha,hpa⟩ := (isPrimePow_nat_iff _).mp (power_of_sigma_prime s h)
  have hd : p ∣ s := hpa ▸ dvd_pow_self p ha.ne'
  have hp5 : 5 ≤ p := by
    have := hp.two_le
    have hp2 := Nat.odd_iff.mp (hp.odd_of_ne_two (by rintro rfl; exact h2 hd))
    have hne : p ≠ 3 := by rintro rfl; exact h3 hd
    omega
  rw [← hpa,sigma_one_apply_prime_pow hp]
  let S := ∑ i ∈ range (a+1), p^i
  have hm : S * (p-1) = p^a*p - 1 := by rw [← pow_succ]; exact geom_sum_mul_of_one_le hp.one_lt.le _
  have hx : 0 < p^a*p := by have := hp.pos; positivity
  change 4*S < 5*p^a
  suffices 4*S*(p-1) < 5*p^a*(p-1) from Nat.lt_of_mul_lt_mul_right this
  have hy := Nat.mul_le_mul_left (p^a) hp5
  nlinarith only [show S*(p-1)+1=p^a*p by omega,hy,show p-1+1=p by omega,
    show p^a*(p-1)+p^a=p^a*p by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hp.one_lt.le]]

private theorem cofactor_not_single {s q X : ℕ} (hq : q.Prime)
    (h2 : ¬2 ∣ s) (h3 : ¬3 ∣ s) (hqnd : ¬q ∣ s)
    (hs : 2*s+1 = 3*X) (hx : 9 ≤ X) (hlo : 2*X ≤ q+1)
    (hf : σ 1 (s*q) = 2*X*q) : False := by
  rw [isMultiplicative_sigma.map_mul_of_coprime (hq.coprime_iff_not_dvd.mpr hqnd).symm] at hf
  have hh : σ 1 s * (q+1) = 2*X*q := by
    simpa [sigma_one_apply,hq.divisors,hq.ne_one,Ne.symm hq.ne_one,Nat.add_comm] using hf
  have hd : q ∣ σ 1 s := by
    have hd' : q ∣ σ 1 s * (q+1) := hh.symm ▸ dvd_mul_left q (2*X)
    exact (hq.dvd_mul.mp hd').resolve_right (by
      intro hd
      exact hq.not_dvd_one ((Nat.dvd_add_right (dvd_refl q)).mp hd))
  have hl := Nat.le_of_dvd (sigma_pos_iff.mpr (by omega : 0 < s)) hd
  have hu : σ 1 s ≤ q := by
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < q+1)
    rw [hh, Nat.mul_comm q]
    exact Nat.mul_le_mul_right _ hlo
  have hc := prime_sigma_bound (show (σ 1 s).Prime from (le_antisymm hu hl).symm ▸ hq) h2 h3
  omega

/- The improved constant comes from treating the endpoint b=e
separately. In that case the Euler prime must divide the cofactor,
and cannot equal the entire cofactor. -/
set_option maxHeartbeats 1300000 in
theorem split_cofactor {n : ℕ} (hn : n.Perfect) (ho : Odd n) (h3 : 3 ∣ n) :
    let e := n.factorization 3
    let X := 3^e
    let s := σ 1 X
    ∃ k : ℕ, Even e ∧ 2 ≤ e ∧ n = X*(s*k) ∧ Odd k ∧ ¬3 ∣ k ∧ σ 1 (s*k) = 2*X*k ∧
     ((13*X^3 < n ∧ ∃ q ∈ n.primeFactors, q%4=1 ∧ Odd (n.factorization q) ∧
         padicValNat 3 (q+1) < e ∧ 2*X^4 < n * 3^(padicValNat 3 (q+1))) ∨
      (13*X^3 < n ∧ ∃ q : ℕ, q.Prime ∧ q%12=5 ∧ ¬ q ∣ s ∧ q ∣ k ∧ 5*q ≤ k ∧
         padicValNat 3 (q+1) = e ∧ 2*X ≤ q+1)) := by
  let e := n.factorization 3
  let X := 3^e
  let s := σ 1 X
  obtain ⟨q,hq,hq4,hodd,_,hev,he,hb,hpow,hgain⟩ := power_bound hn ho h3
  obtain ⟨k,hko,hk3,hnk,hf⟩ := cofactor hn ho rfl hev
  refine ⟨k,hev,he,hnk,hko,hk3,hf,?_⟩
  rcases hb.lt_or_eq with hb|hb
  · left
    exact ⟨hgain hb,q,hq,hq4,hodd,hb,hpow⟩
  right
  have pq := Nat.prime_of_mem_primeFactors hq
  have dq := Nat.dvd_of_mem_primeFactors hq
  have oq := Odd.of_dvd_nat ho dq
  have hq3 : q%3 = 2 := by
    have hq1 : 3^1 ∣ q+1 := (padicValNat_dvd_iff_le (by omega : q+1≠0)).mpr (by omega)
    rw [pow_one] at hq1
    omega
  have hsnd : ¬ q ∣ s := misses_three pq hq4 hq3 hev
  have hqk : q ∣ k := by
    rw [hnk] at dq
    have hqX : ¬ q ∣ X := fun h =>
      (by omega : q ≠ 3) ((Nat.prime_dvd_prime_iff_eq pq Nat.prime_three).mp (pq.dvd_of_dvd_pow h))
    exact (pq.dvd_mul.mp ((pq.dvd_mul.mp dq).resolve_left hqX)).resolve_left hsnd
  have hxq : 2*X ≤ q+1 := by
    have h := odd_half oq
    rw [hb] at h
    exact h
  have hx : 9 ≤ X := Nat.pow_le_pow_right (by decide : 0 < 3) he
  have hs : 2*s+1 = 3*X := by
    have h := geom_sum_mul_add 2 (e+1)
    change (∑ i ∈ range (e+1), (3:ℕ)^i) * 2 + 1 = 3^(e+1) at h
    rw [pow_succ'] at h
    dsimp [s,X]
    rw [sigma_one_apply_prime_pow Nat.prime_three,Nat.mul_comm 2]
    exact h
  have hs2 : ¬ 2 ∣ s := by
    have := sigma_three_pow_mod_four e
    rw [if_pos (Nat.even_iff.mp hev)] at this
    change s%4 = 1 at this
    omega
  have hne : k ≠ q := by
    intro heq
    rw [heq] at hf
    exact cofactor_not_single pq hs2 (missing_self Nat.prime_three) hsnd hs hx hxq hf
  have hl : 5*q ≤ k := by
    obtain ⟨c,hc⟩ := hqk
    have hc1 : c ≠ 1 := fun h => hne (by rw [hc,h,Nat.mul_one])
    have hd : c ∣ k := hc ▸ dvd_mul_left c q
    have hc2 := Nat.odd_iff.mp (Odd.of_dvd_nat hko hd)
    have hc3 : ¬3 ∣ c := fun h => hk3 (h.trans hd)
    rw [hc,Nat.mul_comm 5]
    exact Nat.mul_le_mul_left q (by omega)
  refine ⟨?_,q,pq,by omega,hsnd,hqk,hl,hb,hxq⟩
  have hsX : 13*X ≤ 9*s := by omega
  have hkX : 9*X < k := by omega
  have h := Nat.mul_lt_mul_of_pos_left hkX (by omega : 0 < s)
  have h' : 13*X^2 < s*k := by nlinarith only [h,Nat.mul_le_mul_right X hsX]
  calc
    13*X^3 = X*(13*X^2) := by ring
    _ < X*(s*k) := Nat.mul_lt_mul_of_pos_left h' (by omega)
    _ = n := hnk.symm

theorem cube_thirteen {n : ℕ} (hn : n.Perfect) (ho : Odd n) (h3 : 3 ∣ n) :
    13 * (3^(n.factorization 3))^3 < n := by
  obtain ⟨_,_,_,_,_,_,_,h|h⟩ := split_cofactor hn ho h3 <;> exact h.1

/-- The Euler prime supplies less than the entire 3-part via q+1. -/
def H1 : Prop :=
  ∀ e k q : ℕ,
    let X := 3^e
    let s := σ 1 X
    let N := X*(s*k)
    Even e → 2 ≤ e → Odd k → ¬3 ∣ k → q ∈ N.primeFactors → q%4=1 →
    Odd (N.factorization q) → padicValNat 3 (q+1) < e →
    13*X^3 < N → 2*X^4 < N * 3^(padicValNat 3 (q+1)) →
    σ 1 (s*k) ≠ 2*X*k

/-- At the endpoint the remaining cofactor after q must be at least five. -/
def H2 : Prop :=
  ∀ e q u : ℕ,
    let X := 3^e
    let s := σ 1 X
    Even e → 2 ≤ e → q.Prime → q%12=5 → ¬ q ∣ s →
    padicValNat 3 (q+1) = e → 2*X ≤ q+1 → Odd u → ¬3 ∣ u → 5 ≤ u →
    σ 1 (s*(q*u)) ≠ 2*X*(q*u)

theorem main : H1 → H2 → OMA.R_oeis_a324713_R1.H2 := by
  intro small full n hn h9
  have ho : Odd n := Nat.odd_iff.mpr (by omega)
  have h3 : 3 ∣ n := by omega
  let e := n.factorization 3
  obtain ⟨k,hev,he,hN,hko,hk3,hf,h|h⟩ := split_cofactor hn ho h3
  · obtain ⟨hl,q,hq,h4,hodd,hb,hgain⟩ := h
    have := small e k q hev he hko hk3
    change n = 3^e * (σ 1 (3^e)*k) at hN
    rw [← hN] at this
    exact this hq h4 hodd hb hl hgain hf
  · obtain ⟨_,q,hq,h12,hnd,hd,h5,hb,hlo⟩ := h
    obtain ⟨u,hu⟩ := hd
    have hud : u ∣ k := hu ▸ dvd_mul_left u q
    have hu5 : 5 ≤ u := by
      rw [hu,Nat.mul_comm 5] at h5
      exact Nat.le_of_mul_le_mul_left h5 hq.pos
    rw [hu] at hf
    exact full e q u hev he hq h12 hnd hb hlo (Odd.of_dvd_nat hko hud)
      (fun h => hk3 (h.trans hud)) hu5 hf

end OMA.R_oeis_a324713_R1_H2_R2
