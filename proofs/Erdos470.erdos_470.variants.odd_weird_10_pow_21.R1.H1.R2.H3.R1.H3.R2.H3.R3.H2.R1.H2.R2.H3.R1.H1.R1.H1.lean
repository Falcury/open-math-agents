import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H1
-- Credit: @Falcury

/- Fang, arXiv:2207.12906, Theorem 1.1, the 1155 branch with
   four further primes, the first in [1145,1181). We prove that
   abundance already implies pseudoperfectness.

   The ratio bounds leave 314 pairs of first primes P,q. For each,
   compute small sums on 24 divisors and then use interval extension.
   The excess is 6 modulo 12. For the three exceptional values
   2310, 3486, 3510 we can include the third prime. This adapts
   our proof for 1237–1320 and generalizes the divisor sum and
   lifting argument from the 1259, 1277, 1279 subcase. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H3.R2.H3.R3.H2.R1.H2.R2.H3.R1.H1.R1.H3.R1.H3.R2.H3.R1.H1.lean (via LTS Wiki)

namespace Erdos470Range

open Finset

private def Closes (slots : List (ℕ × ℕ × Bool)) (next upper remaining bound : ℕ) : Prop :=
  ∀ xs ys : List (ℕ × ℕ),
    (upper = 0 ∨ ∀ x ∈ ys.head?, x.1 < upper) →
    List.Forall₂ (fun s x =>
      x.1.Prime ∧ s.1 = x.1 ∧ s.2.1 ≤ x.2 ∧ (s.2.2 = true → s.2.1 = x.2)) slots xs ∧
    (ys.foldr (fun x rest cutoff =>
      cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
      (fun _ : ℕ => True) next) ∧ ys.length = remaining →
    ((∀ x ∈ xs ++ ys, x.1.Prime) ∧ (xs ++ ys).Pairwise (fun x y => x.1 < y.1)) →
    let n := ((xs ++ ys).map fun (p, e) => p ^ e).prod
    n < bound → n.Weird → (∀ d ∈ n.properDivisors, d.Deficient) → False

/- ### Part 1: Pure-`ℕ` `sigmaPE` and multiplicative divisor sum -/

private def sigmaPE (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => sigmaPE p e + p ^ (e + 1)

private lemma sigmaPE_pos (p e : ℕ) : 0 < sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => simp only [sigmaPE]; exact Nat.add_pos_left ih _

private lemma sigmaPE_ge_pow (p e : ℕ) : p ^ e ≤ sigmaPE p e := by
  cases e with
  | zero => simp [sigmaPE]
  | succ e => simp only [sigmaPE]; exact Nat.le_add_left _ _

private lemma sigmaPE_eq_sum (p e : ℕ) :
    sigmaPE p e = ∑ i ∈ Finset.range (e + 1), p ^ i := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih => rw [sigmaPE, Finset.sum_range_succ, ih]

private lemma sum_divisors_prime_pow_eq_sigmaPE {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ∑ d ∈ (p ^ e).divisors, d = sigmaPE p e := by
  rw [Nat.sum_divisors_prime_pow hp, sigmaPE_eq_sum]

private lemma sigmaPE_succ_eq (p e : ℕ) :
    sigmaPE p (e + 1) = 1 + p * sigmaPE p e := by
  induction e with
  | zero => simp [sigmaPE]
  | succ e ih =>
    change sigmaPE p (e + 1) + p ^ (e + 2) = 1 + p * (sigmaPE p e + p ^ (e + 1))
    rw [ih]
    have hpow : p * p ^ (e + 1) = p ^ (e + 2) := by rw [← pow_succ']
    rw [mul_add, hpow]; ring

private lemma sigmaPE_mul_sub_add_one {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) + 1 = p ^ (e + 1) := by
  induction e with
  | zero => simp [sigmaPE]; omega
  | succ e ih =>
    simp only [sigmaPE]
    have h1 : (sigmaPE p e + p ^ (e + 1)) * (p - 1) + 1 =
        (sigmaPE p e * (p - 1) + 1) + p ^ (e + 1) * (p - 1) := by ring
    rw [h1, ih]
    have h2 : p ^ (e + 1) + p ^ (e + 1) * (p - 1) = p ^ (e + 1) * (1 + (p - 1)) := by ring
    rw [h2, show 1 + (p - 1) = p by omega, ← pow_succ]

private lemma sigmaPE_mul_sub_lt {p : ℕ} (hp : 1 ≤ p) (e : ℕ) :
    sigmaPE p e * (p - 1) < p * p ^ e := by
  have h := sigmaPE_mul_sub_add_one hp e
  rw [pow_succ'] at h
  omega

private lemma sigmaPE_mul_sub_lt_of_le {p b : ℕ} (hb : 2 ≤ b) (hbp : b ≤ p) (e : ℕ) :
    sigmaPE p e * (b - 1) < p ^ e * b := by
  have hp1 : 1 ≤ p := by omega
  have h1 : sigmaPE p e * (p - 1) < p * p ^ e := sigmaPE_mul_sub_lt hp1 e
  have h2 : (b - 1) * p ≤ b * (p - 1) := by
    have ha : (b - 1) * p + p = b * p := by
      have : b - 1 + 1 = b := by omega
      calc (b - 1) * p + p = (b - 1 + 1) * p := by ring
        _ = b * p := by rw [this]
    have hc : b * (p - 1) + b = b * p := by
      have : p - 1 + 1 = p := by omega
      calc b * (p - 1) + b = b * (p - 1 + 1) := by ring
        _ = b * p := by rw [this]
    omega
  have h3 : (sigmaPE p e * (b - 1)) * p < (p ^ e * b) * p := by
    calc (sigmaPE p e * (b - 1)) * p
        = sigmaPE p e * ((b - 1) * p) := by ring
      _ ≤ sigmaPE p e * (b * (p - 1)) := Nat.mul_le_mul_left _ h2
      _ = b * (sigmaPE p e * (p - 1)) := by ring
      _ < b * (p * p ^ e) := Nat.mul_lt_mul_of_pos_left h1 (by omega)
      _ = (p ^ e * b) * p := by ring
  exact Nat.lt_of_mul_lt_mul_right h3

private lemma sum_divisors_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ∑ d ∈ (a * b).divisors, d = (∑ d ∈ a.divisors, d) * (∑ d ∈ b.divisors, d) := by
  have h1 : (ArithmeticFunction.sigma 1) (a * b) =
      (ArithmeticFunction.sigma 1) a * (ArithmeticFunction.sigma 1) b :=
    ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h
  simpa [ArithmeticFunction.sigma_apply] using h1

private lemma coprime_prod_prime_pow {p : ℕ} {l : List (ℕ × ℕ)} (hp : p.Prime)
    (hl : ∀ x ∈ l, x.1.Prime ∧ p < x.1) :
    Nat.Coprime p (l.map fun (q, e) => q ^ e).prod := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.map_cons, List.prod_cons]
    have hhd := hl hd (List.mem_cons_self ..)
    have hcop_hd : Nat.Coprime p (hd.1 ^ hd.2) :=
      ((Nat.coprime_primes hp hhd.1).mpr (by omega)).pow_right hd.2
    exact hcop_hd.mul_right (ih fun x hx => hl x (List.mem_cons_of_mem _ hx))

private lemma sum_divisors_eq_prod_sigmaPE : ∀ (l : List (ℕ × ℕ)),
    (∀ x ∈ l, x.1.Prime) → l.Pairwise (fun x y => x.1 < y.1) →
    ∑ d ∈ (l.map fun ((p, e) : ℕ × ℕ) => p ^ e).prod.divisors, d =
      (l.map fun ((p, e) : ℕ × ℕ) => sigmaPE p e).prod
  | [], _, _ => by simp
  | (p, e) :: tl, hprimes, hpw => by
    simp only [List.map_cons, List.prod_cons]
    have hp : p.Prime := hprimes (p, e) (List.mem_cons_self ..)
    have hpw' := List.pairwise_cons.mp hpw
    have htl_primes : ∀ x ∈ tl, x.1.Prime := fun x hx => hprimes x (List.mem_cons_of_mem _ hx)
    have hcop : Nat.Coprime (p ^ e) (tl.map fun (q, k) => q ^ k).prod :=
      (coprime_prod_prime_pow hp fun x hx => ⟨htl_primes x hx, hpw'.1 x hx⟩).pow_left e
    rw [sum_divisors_mul_coprime hcop, sum_divisors_prime_pow_eq_sigmaPE hp e,
      sum_divisors_eq_prod_sigmaPE tl htl_primes hpw'.2]

/- ### Part 2: Exact tail prime caps from abundance -/

private lemma tail_ratio_bound {P q b1 e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hP : 1151 ≤ P) (hb1 : 2 ≤ b1) (hq : b1 ≤ q) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3) (hp2 : b2 ≤ p2) (hp3 : b3 ≤ p3) :
    (2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
      (1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155 <
    (1155 * P ^ e * q ^ a1 * p2 ^ a2 * p3 ^ a3) *
      (2304 * 1151 * b1 * b2 * b3) := by
  have hA : sigmaPE P e * 1150 < P ^ e * 1151 :=
    sigmaPE_mul_sub_lt_of_le (b := 1151) (by decide) hP e
  have hB : sigmaPE q a1 * (b1 - 1) < q ^ a1 * b1 :=
    sigmaPE_mul_sub_lt_of_le hb1 hq a1
  have h2 : sigmaPE p2 a2 * (b2 - 1) < p2 ^ a2 * b2 :=
    sigmaPE_mul_sub_lt_of_le hb2 hp2 a2
  have h3 : sigmaPE p3 a3 * (b3 - 1) < p3 ^ a3 * b3 :=
    sigmaPE_mul_sub_lt_of_le hb3 hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hA hB) h2) h3
  have hmul := Nat.mul_lt_mul_of_pos_left hm (by decide : 0 < 2304 * 1155)
  calc (2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3) *
        (1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155
      = (2304 * 1155) * ((((sigmaPE P e * 1150) * (sigmaPE q a1 * (b1 - 1))) *
          (sigmaPE p2 a2 * (b2 - 1))) * (sigmaPE p3 a3 * (b3 - 1))) := by ring
    _ < (2304 * 1155) * ((((P ^ e * 1151) * (q ^ a1 * b1)) *
          (p2 ^ a2 * b2)) * (p3 ^ a3 * b3)) := hmul
    _ = (1155 * P ^ e * q ^ a1 * p2 ^ a2 * p3 ^ a3) *
        (2304 * 1151 * b1 * b2 * b3) := by ring

private lemma excluded {P q b1 e a1 p2 a2 p3 a3 b2 b3 : ℕ}
    (hP : 1151 ≤ P) (hb1 : 2 ≤ b1) (hb2 : 2 ≤ b2) (hb3 : 2 ≤ b3)
    (hq : b1 ≤ q) (h2 : b2 ≤ p2) (h3 : b3 ≤ p3)
    (hconst : 2304 * 1151 * b1 * b2 * b3 ≤ 2 * (1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155)
    (hAb : 2 * (1155 * P ^ e * q ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3) :
    False := by
  have hlt := tail_ratio_bound (e := e) (a1 := a1) (a2 := a2) (a3 := a3) hP hb1 hq hb2 hb3 h2 h3
  set n := 1155 * P ^ e * q ^ a1 * p2 ^ a2 * p3 ^ a3
  set s := 2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3
  have hfin : s * ((1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155) <
      (2 * n) * ((1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155) := by
    calc s * ((1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155)
        = s * (1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155 := by ring
      _ < n * (2304 * 1151 * b1 * b2 * b3) := hlt
      _ ≤ n * (2 * (1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155) := Nat.mul_le_mul_left _ hconst
      _ = (2 * n) * ((1150 * (b1 - 1) * (b2 - 1) * (b3 - 1)) * 1155) := by ring
  exact (not_lt_of_ge hAb.le) (Nat.lt_of_mul_lt_mul_right hfin)

private lemma sigma_tail_lt_two {p2 a2 p3 a3 : ℕ} (hp2 : 1151 ≤ p2) (hp3 : 1151 ≤ p3) :
    sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) := by
  have hq2 : sigmaPE p2 a2 * 1150 < p2 ^ a2 * 1151 :=
    sigmaPE_mul_sub_lt_of_le (b := 1151) (by decide) hp2 a2
  have hq3 : sigmaPE p3 a3 * 1150 < p3 ^ a3 * 1151 :=
    sigmaPE_mul_sub_lt_of_le (b := 1151) (by decide) hp3 a3
  have hm := Nat.mul_lt_mul_of_lt_of_lt hq2 hq3
  have h1 : (sigmaPE p2 a2 * sigmaPE p3 a3) * (1150 * 1150) <
      (p2 ^ a2 * p3 ^ a3) * (1151 * 1151) := by
    calc (sigmaPE p2 a2 * sigmaPE p3 a3) * (1150 * 1150)
        = (sigmaPE p2 a2 * 1150) * (sigmaPE p3 a3 * 1150) := by ring
      _ < (p2 ^ a2 * 1151) * (p3 ^ a3 * 1151) := hm
      _ = (p2 ^ a2 * p3 ^ a3) * (1151 * 1151) := by ring
  have h2 : (p2 ^ a2 * p3 ^ a3) * (1151 * 1151) ≤ (2 * (p2 ^ a2 * p3 ^ a3)) * (1150 * 1150) := by
    calc (p2 ^ a2 * p3 ^ a3) * (1151 * 1151)
        ≤ (p2 ^ a2 * p3 ^ a3) * (2 * (1150 * 1150)) := Nat.mul_le_mul_left _ (by norm_num)
      _ = (2 * (p2 ^ a2 * p3 ^ a3)) * (1150 * 1150) := by ring
  exact Nat.lt_of_mul_lt_mul_right (lt_of_lt_of_le h1 h2)

/- ### Symmetric multiplicative prime-power lifting & complement pseudoperfectness -/

private lemma cover_mul_prime_pow_sym {A : Finset ℕ} {L p : ℕ}
    (hL : 0 < L) (hp : 2 ≤ p)
    (hndvd : ∀ d ∈ A, ¬ p ∣ d)
    (hstep : 2 * L + p * L ≤ (∑ d ∈ A, d) + 1)
    (hcov : ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) - L → ∃ T ⊆ A, ∑ d ∈ T, d = t)
    (a : ℕ) :
    ∃ B : Finset ℕ,
      (∀ d ∈ B, ∃ x ∈ A, ∃ j ≤ a, d = x * p ^ j) ∧
      ∑ d ∈ B, d = (∑ d ∈ A, d) * sigmaPE p a ∧
      ∀ t, L ≤ t → t ≤ (∑ d ∈ A, d) * sigmaPE p a - L → ∃ T ⊆ B, ∑ d ∈ T, d = t := by
  set S := ∑ d ∈ A, d
  have h2L : 2 * L ≤ S := by nlinarith
  induction a with
  | zero =>
    refine ⟨A, ?_, ?_, ?_⟩
    · intro d hd; exact ⟨d, hd, 0, le_rfl, by simp⟩
    · simp [sigmaPE, S]
    · simpa [sigmaPE, S] using hcov
  | succ k ih =>
    obtain ⟨Bk, hBk_el, hBk_sum, hBk_cov⟩ := ih
    set Sk := S * sigmaPE p k
    have hSk_ge : S ≤ Sk := Nat.le_mul_of_pos_right S (sigmaPE_pos p k)
    have h2L_k : 2 * L ≤ Sk := le_trans h2L hSk_ge
    let img := Bk.image (· * p)
    have hdisj : Disjoint A img := by
      rw [Finset.disjoint_left]
      intro d hd himg
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp himg
      exact hndvd (y * p) hd (dvd_mul_left p y)
    have hinj : ∀ x ∈ Bk, ∀ y ∈ Bk, x * p = y * p → x = y := fun x _ y _ h =>
      Nat.eq_of_mul_eq_mul_right (by omega : 0 < p) h
    have himg_sum : ∑ d ∈ img, d = p * Sk := by
      rw [Finset.sum_image hinj, ← Finset.sum_mul, hBk_sum]; ring
    refine ⟨A ∪ img, ?_, ?_, ?_⟩
    · intro d hd
      rcases Finset.mem_union.mp hd with hdA | hdI
      · exact ⟨d, hdA, 0, Nat.zero_le _, by simp⟩
      · obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hdI
        obtain ⟨x, hx, j, hj, rfl⟩ := hBk_el y hy
        exact ⟨x, hx, j + 1, Nat.succ_le_succ hj, by rw [mul_assoc, pow_succ]⟩
    · rw [Finset.sum_union hdisj, himg_sum]
      rw [sigmaPE_succ_eq]; dsimp only [Sk, S]; ring
    · intro t ht1 ht2
      have htot : S * sigmaPE p (k + 1) = S + p * Sk := by
        rw [sigmaPE_succ_eq]; dsimp only [Sk]; ring
      rw [htot] at ht2
      by_cases hlow : t ≤ S - L
      · obtain ⟨T, hT, hs⟩ := hcov t ht1 hlow
        exact ⟨T, Finset.Subset.trans hT Finset.subset_union_left, hs⟩
      · by_cases hmid : t ≤ p * (Sk - L) + (S - L)
        · have hpL : p * L + L ≤ t := by omega
          set q := min (Sk - L) ((t - L) / p)
          have hq_lo : L ≤ q := by
            apply le_min (by omega)
            rw [Nat.le_div_iff_mul_le (by omega : 0 < p)]
            have : L * p = p * L := Nat.mul_comm L p
            omega
          have hq_hi : q ≤ Sk - L := min_le_left _ _
          have hpq_le : p * q ≤ t - L := by
            have hdiv : q ≤ (t - L) / p := min_le_right _ _
            have h1 := Nat.mul_le_mul_left p hdiv
            exact le_trans h1 (Nat.mul_div_le (t - L) p)
          set r := t - p * q
          have hr_lo : L ≤ r := by omega
          have hr_hi : r ≤ S - L := by
            by_cases hcmp : (t - L) / p ≤ Sk - L
            · have hq_eq : q = (t - L) / p := min_eq_right hcmp
              have hmod : t - L = p * ((t - L) / p) + (t - L) % p := (Nat.div_add_mod (t - L) p).symm
              have hrem : (t - L) % p < p := Nat.mod_lt _ (by omega)
              have hr_lt : r ≤ L + p - 1 := by dsimp only [r]; rw [hq_eq]; omega
              have hp_le : p ≤ p * L := Nat.le_mul_of_pos_right p hL
              omega
            · have hq_eq : q = Sk - L := min_eq_left (by omega)
              dsimp only [r]; rw [hq_eq]; omega
          obtain ⟨T1, hT1, hs1⟩ := hcov r hr_lo hr_hi
          obtain ⟨T2, hT2, hs2⟩ := hBk_cov q hq_lo hq_hi
          let T2' := T2.image (· * p)
          have hT2'_sub : T2' ⊆ img := Finset.image_subset_image hT2
          have hdisjT : Disjoint T1 T2' := Disjoint.mono hT1 hT2'_sub hdisj
          have hT2'_sum : ∑ d ∈ T2', d = p * q := by
            rw [Finset.sum_image (fun x hx y hy h => hinj x (hT2 hx) y (hT2 hy) h),
              ← Finset.sum_mul, hs2]; ring
          refine ⟨T1 ∪ T2', Finset.union_subset_union hT1 hT2'_sub, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, hT2'_sum]; omega
        · have hpSk_add : p * (Sk - L) + p * L = p * Sk := by
            rw [← mul_add, Nat.sub_add_cancel (by omega : L ≤ Sk)]
          have ht_ge : p * Sk + L ≤ t := by omega
          have hr_lo : L ≤ t - p * Sk := by omega
          have hr_hi : t - p * Sk ≤ S - L := by omega
          obtain ⟨T1, hT1, hs1⟩ := hcov (t - p * Sk) hr_lo hr_hi
          have hdisjT : Disjoint T1 img := Finset.disjoint_of_subset_left hT1 hdisj
          refine ⟨T1 ∪ img, Finset.union_subset_union hT1 Finset.Subset.rfl, ?_⟩
          rw [Finset.sum_union hdisjT, hs1, himg_sum]; omega

private lemma pseudoperfect_of_complement {n : ℕ} (hn : 0 < n)
    (hAb : 2 * n < ∑ d ∈ n.divisors, d)
    {T : Finset ℕ} (hT : T ⊆ n.properDivisors)
    (hsum : ∑ d ∈ T, d = (∑ d ∈ n.divisors, d) - 2 * n) :
    n.Pseudoperfect := by
  have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
    rw [← Nat.insert_self_properDivisors hn.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
  refine ⟨hn, n.properDivisors \ T, Finset.sdiff_subset, ?_⟩
  have hsdiff := Finset.sum_sdiff (f := fun d : ℕ => d) hT
  omega

/- A bitset on the 24 small divisors and interval extension on the rest.
   The checked properties suffice independently of how the lists are made. -/

private def interleave : ℕ → List ℕ → List ℕ → List ℕ
  | 0, xs, ys => xs ++ ys
  | _+1, [], ys => ys
  | _+1, xs, [] => xs
  | k+1, x::xs, y::ys =>
    if y ≤ x then x :: interleave k xs (y::ys) else y :: interleave k (x::xs) ys

private def seed (p q : ℕ) : List ℕ :=
  let both := interleave 8 [7*p,5*p,3*p,p] [7*q,5*q,3*q,q]
  interleave 12 both [1155,385,231,165,105,77,55,35,33,21,15,11,7,5,3,1]

private def large (p q e a : ℕ) : List ℕ :=
  let ds := [1155,385,231,165,105,77,55,35,33,21,15,11]
  let allD := ds ++ [7,5,3,1]
  let bottom := interleave 64 (ds.map (· * p)) (ds.map (· * q))
  if e + a = 2 then interleave 64 (allD.tail.map (· * (p*q))) bottom else
    let extra := if e = 2 then p else q
    let middle := interleave 64 (allD.map (· * (p*q))) (allD.map (· * (extra*extra)))
    interleave 96 (allD.tail.map (· * (p*q*extra))) (interleave 64 middle bottom)

private def bits : List ℕ → ℕ
  | [] => 1
  | x :: xs => let m := bits xs; m ||| (m <<< x)

private def interval (i j : ℕ) : ℕ := (2 ^ (j+1) - 1) ^^^ (2 ^ i - 1)

private def hasRange (m i j : ℕ) : Bool := decide (m &&& interval i j = interval i j)

private def strictBelow : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, t => decide (x < t) && strictBelow xs x

private def extendOK : List ℕ → ℕ → Bool
  | [], _ => true
  | x :: xs, t => decide (x + 10400 ≤ t - x + 1) && extendOK xs (t - x)

private def flag : List ℕ → ℕ
  | [] => 0
  | x :: xs => 2 ^ x ||| flag xs

private def smallMask : ℕ := ((2 ^ (434*12) - 1) / 4095) * 64

private def holes : List ℕ := [2310,3486,3510]

private def smallOK (q m : ℕ) : Bool :=
  decide ((m ||| flag holes) &&& smallMask = smallMask) &&
    holes.all (fun t => m.testBit t ||
      (decide (1163 ≤ q) && decide (2295 ≤ t) && hasRange m (t-2295) (t-(q+2))))

private def checkPair (p q e a : ℕ) : Bool :=
  let B := seed p q
  let R := large p q e a
  let L := R ++ B
  let S := L.sum
  let d1 := 1155 * p ^ e * q ^ a
  let m := bits B
  strictBelow L d1 &&
  L.all (fun d => decide (d1 % d = 0)) &&
  decide (S + d1 = 2304 * sigmaPE p e * sigmaPE q a) &&
  decide (5200 ≤ d1) &&
  decide (1500000000 ≤ S) &&
  extendOK R S && decide (10400 ≤ B.sum) &&
  hasRange m 5200 (B.sum - 5200) && smallOK q m

private def checkQ (p q : ℕ) : Bool :=
  [(1, 1), (2, 1), (1, 2)].all (fun t => checkPair p q t.1 t.2)

private theorem strict_sound {L : List ℕ} {u : ℕ} (h : strictBelow L u = true) :
    L.Nodup ∧ ∀ x ∈ L, x < u := by
  induction L generalizing u with
  | nil => simp
  | cons x xs ih =>
    simp only [strictBelow, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hn, hb⟩ := ih h.2
    refine ⟨List.nodup_cons.mpr ⟨fun hx => (lt_irrefl x) (hb _ hx), hn⟩, ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact h.1
    exact lt_trans (hb _ hy) h.1

private theorem bits_sound {B : List ℕ} (hB : B.Nodup) {t : ℕ} (h : (bits B).testBit t = true) :
    ∃ T ⊆ B.toFinset, ∑ d ∈ T, d = t := by
  induction B generalizing t with
  | nil =>
    have he : t = 0 := by
      change ((2:ℕ)^0).testBit t = true at h
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at h
      omega
    subst t
    exact ⟨∅, Finset.empty_subset _, Finset.sum_empty⟩
  | cons x xs ih =>
    obtain ⟨hx, hxs⟩ := List.nodup_cons.mp hB
    simp only [bits, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq] at h
    rw [List.toFinset_cons]
    rcases h with h | ⟨hlt, h⟩
    · obtain ⟨T, ht, he⟩ := ih hxs h
      exact ⟨T, Finset.Subset.trans ht (Finset.subset_insert _ _), he⟩
    · obtain ⟨T, ht, he⟩ := ih hxs h
      have hnx : x ∉ T := fun hmem => hx (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert x T, Finset.insert_subset_insert x ht, ?_⟩
      rw [Finset.sum_insert hnx, he]
      omega

private theorem range_sound {B : List ℕ} (hB : B.Nodup) {i j : ℕ}
    (h : hasRange (bits B) i j = true) :
    ∀ t, i ≤ t → t ≤ j → ∃ T ⊆ B.toFinset, ∑ d ∈ T, d = t := by
  intro t h1 h2
  have ht : (interval i j).testBit t = true := by
    simp only [interval, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show t < j + 1 by omega), decide_eq_false (show ¬t < i by omega)]
    rfl
  unfold hasRange at h
  have he := congrArg (fun x : ℕ => x.testBit t) (of_decide_eq_true h)
  apply bits_sound hB
  simpa only [Nat.testBit_and, ht, Bool.and_true] using he

/-- Adding a coin x to a covered interval gives two intervals. The
    inequality in extendOK says the translated copy leaves no gap. -/
private theorem extend_sound {B R : List ℕ}
    (hB : ∀ t, 5200 ≤ t → t ≤ B.sum - 5200 → ∃ T ⊆ B.toFinset, ∑ d ∈ T, d = t)
    (hsize : 10400 ≤ B.sum)
    (hnd : (R ++ B).Nodup) (h : extendOK R (R ++ B).sum = true) :
    ∀ t, 5200 ≤ t → t ≤ (R ++ B).sum - 5200 →
      ∃ T ⊆ (R ++ B).toFinset, ∑ d ∈ T, d = t := by
  induction R with
  | nil => exact hB
  | cons x xs ih =>
    rw [List.cons_append, List.nodup_cons] at hnd
    simp only [List.cons_append, List.sum_cons, extendOK, Nat.add_sub_cancel_left,
      Bool.and_eq_true, decide_eq_true_eq] at h
    have hc := ih hnd.2 h.2
    have hs : 10400 ≤ (xs ++ B).sum := by rw [List.sum_append]; omega
    intro t ht1 ht2
    rw [List.cons_append, List.sum_cons] at ht2
    rw [List.cons_append, List.toFinset_cons]
    by_cases hsmall : t ≤ (xs ++ B).sum - 5200
    · obtain ⟨T, ht, he⟩ := hc t ht1 hsmall
      exact ⟨T, Finset.Subset.trans ht (Finset.subset_insert _ _), he⟩
    · obtain ⟨T, ht, he⟩ := hc (t - x) (by omega) (by omega)
      have hnx : x ∉ T := fun hmem => hnd.1 (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert x T, Finset.insert_subset_insert x ht, ?_⟩
      rw [Finset.sum_insert hnx, he]
      omega

private theorem flag_sound (n : ℕ) (xs : List ℕ) (h : (flag xs).testBit n = true) : n ∈ xs := by
  induction xs with
  | nil => simp [flag] at h
  | cons x xs ih =>
    simp only [flag, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow,
      decide_eq_true_eq] at h
    rcases h with ha | hb
    · subst x; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih hb)

private theorem mask_ok : (List.range 434).all
    (fun k => smallMask.testBit (6 + 12*k)) = true := by decide +kernel

private theorem small_sound {B : List ℕ} (hB : B.Nodup) {q r t : ℕ}
    (h : smallOK q (bits B) = true) (ht : t < 5200) (hm : t % 12 = 6)
    (hr : q+2 ≤ r) (hr' : 1163 ≤ q → r < 2296) :
    (∃ T ⊆ B.toFinset, ∑ d ∈ T, d = t) ∨
    (r ≤ t ∧ ∃ T ⊆ B.toFinset, ∑ d ∈ T, d = t-r) := by
  simp only [smallOK, Bool.and_eq_true, decide_eq_true_eq] at h
  have htbit : smallMask.testBit t = true := by
    have hk : (t-6)/12 ∈ List.range 434 := List.mem_range.mpr (by omega)
    have hbit := List.all_eq_true.mp mask_ok _ hk
    rw [show 6 + 12*((t-6)/12) = t by omega] at hbit
    exact hbit
  have hbit := congrArg (fun x : ℕ => x.testBit t) h.1
  simp only [Nat.testBit_and, htbit, Bool.and_true, Nat.testBit_or, Bool.or_eq_true] at hbit
  rcases hbit with ht0 | hf
  · exact Or.inl (bits_sound hB ht0)
  have hpat := List.all_eq_true.mp h.2 t (flag_sound _ _ hf)
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hpat
  rcases hpat with hbit | ⟨⟨hq, hlo⟩, hcov⟩
  · exact Or.inl (bits_sound hB hbit)
  · have := hr' hq
    exact Or.inr ⟨by omega, range_sound hB hcov (t-r) (by omega) (by omega)⟩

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

private def checkP (p : ℕ) : Bool :=
  (List.range' (p+2) (1734-(p+2))).all (fun q => !prB q || checkQ p q)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private theorem ok1151 : checkP 1151 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private theorem ok1153 : checkP 1153 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private theorem ok1163 : checkP 1163 = true := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 100000 in
private theorem ok1171 : checkP 1171 = true := by decide +kernel

private def primesP : List ℕ := [1151,1153,1163,1171]

private theorem all_ok {P q : ℕ} (hP : 1145 ≤ P) (hu : P < 1181) (hpr : P.Prime)
    (hq : P + 2 ≤ q) (hq' : q < 1734) (hpq : q.Prime) : checkQ P q = true := by
  have hlist : (List.range' 1145 36).all (fun p => !prB p || primesP.contains p) = true := by
    decide +kernel
  have hm : P ∈ List.range' 1145 36 := List.mem_range'.mpr ⟨P - 1145, by omega, by omega⟩
  have hh := List.all_eq_true.mp hlist P hm
  simp only [(prB_iff P).mpr hpr, Bool.not_true, Bool.false_or, List.contains_iff_mem] at hh
  have hall : primesP.all checkP = true := by
    simp only [primesP, List.all_cons, List.all_nil, ok1151, ok1153, ok1163, ok1171, Bool.and_self]
  have hP' := List.all_eq_true.mp hall P hh
  have hmem : q ∈ List.range' (P+2) (1734-(P+2)) :=
    List.mem_range'.mpr ⟨q-(P+2), by omega, by omega⟩
  have he := List.all_eq_true.mp hP' q hmem
  simpa only [(prB_iff q).mpr hpq, Bool.not_true, Bool.false_or] using he

set_option maxHeartbeats 6000000 in
private def box : Closes [(3,1,true),(5,1,true),(7,1,true),(11,1,true)] 1145 1181 4 (10^21) := by
  intro xs ys hu ⟨hxs, hys, hlen⟩ ⟨hprimes, hpw⟩ n hn_lt hweird _hPrim
  -- Unpack xs = [(3, 1), (5, 1), (7, 1), (11, 1)]
  rcases List.forall₂_cons_left_iff.mp hxs with ⟨⟨p3', e3⟩, xs1, h3, hxs1, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs1 with ⟨⟨p5', e5⟩, xs2, h5, hxs2, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs2 with ⟨⟨p7', e7⟩, xs3, h7, hxs3, rfl⟩
  rcases List.forall₂_cons_left_iff.mp hxs3 with ⟨⟨p11', e11⟩, xs4, h11, hxs4, rfl⟩
  rcases List.forall₂_nil_left_iff.mp hxs4 with rfl
  rcases h3 with ⟨_, rfl, _, he3_eq⟩
  rcases h5 with ⟨_, rfl, _, he5_eq⟩
  rcases h7 with ⟨_, rfl, _, he7_eq⟩
  rcases h11 with ⟨_, rfl, _, he11_eq⟩
  have he3 : e3 = 1 := (he3_eq rfl).symm
  have he5 : e5 = 1 := (he5_eq rfl).symm
  have he7 : e7 = 1 := (he7_eq rfl).symm
  have he11 : e11 = 1 := (he11_eq rfl).symm
  subst he3; subst he5; subst he7; subst he11
  rcases ys with _ | ⟨⟨P, e⟩, _ | ⟨⟨q, a1⟩, _ | ⟨⟨p2, a2⟩, _ | ⟨⟨p3, a3⟩, _ | _⟩⟩⟩⟩ <;> simp at hlen
  have hPu : P < 1181 := by simpa using hu
  simp only [List.foldr] at hys
  rcases hys with ⟨hP, _, hPp, hPodd, he_lo, hPq, _, hqp, hqodd, ha1_lo, hqr, _, hp2_p, hp2_odd, ha2_pos,
    hp23, _, hp3_p, hp3_odd, ha3_pos, _⟩
  have hP' : 1151 ≤ P := by
    by_contra! h
    clear * - hP hPp h
    interval_cases P <;> exact absurd ((prB_iff _).mpr hPp) (by decide +kernel)
  have noPrimeGap : ∀ u : ℕ, u.Prime → 1155 ≤ u → 1163 ≤ u := by
    intro u hu hlo
    by_contra! h
    clear * - hu h hlo
    interval_cases u <;> exact absurd ((prB_iff _).mpr hu) (by decide +kernel)
  have hq1153 : 1153 ≤ q := by omega
  have hp2_1163 : 1163 ≤ p2 := noPrimeGap p2 hp2_p (by omega)
  have hn_eq : n = 1155 * P ^ e * q ^ a1 * p2 ^ a2 * p3 ^ a3 := by
    dsimp only [n]; simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]; ring
  have hsig_eq : ∑ d ∈ n.divisors, d =
      2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    have h := sum_divisors_eq_prod_sigmaPE _ hprimes hpw
    dsimp only [n]
    rw [h]
    simp only [List.cons_append, List.nil_append, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    have hc : sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1 = 2304 := by decide
    calc sigmaPE 3 1 * (sigmaPE 5 1 * (sigmaPE 7 1 * (sigmaPE 11 1 *
          (sigmaPE P e * (sigmaPE q a1 * (sigmaPE p2 a2 * (sigmaPE p3 a3 * 1)))))))
        = (sigmaPE 3 1 * sigmaPE 5 1 * sigmaPE 7 1 * sigmaPE 11 1) *
          sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by ring
      _ = 2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by rw [hc]
  have hn_pos : 0 < n := by
    rw [hn_eq]
    have h1 := pow_pos hPp.pos e
    have h2 := pow_pos hqp.pos a1
    have h3 := pow_pos hp2_p.pos a2
    have h4 := pow_pos hp3_p.pos a3
    positivity
  have hAb_div : 2 * n < ∑ d ∈ n.divisors, d := by
    have hsplit : ∑ d ∈ n.divisors, d = (∑ d ∈ n.properDivisors, d) + n := by
      rw [← Nat.insert_self_properDivisors hn_pos.ne', Finset.sum_insert Nat.self_notMem_properDivisors]; omega
    have hAb : n < ∑ d ∈ n.properDivisors, d := hweird.1
    omega
  have hp3_1165 : 1165 ≤ p3 := by omega
  have hAb_raw : 2 * (1155 * P ^ e * q ^ a1 * p2 ^ a2 * p3 ^ a3) <
      2304 * sigmaPE P e * sigmaPE q a1 * sigmaPE p2 a2 * sigmaPE p3 a3 := by
    rw [← hn_eq, ← hsig_eq]; exact hAb_div
  have hq_lt : q < 1734 := by
    by_contra! h
    exact excluded (b1 := 1734) (b2 := 1734) (b3 := 1734) hP' (by decide) (by decide) (by decide)
      h (by omega) (by omega) (by decide) hAb_raw
  have hr_tight : 1163 ≤ q → p2 < 2296 := by
    intro hq
    by_contra! h
    exact excluded (b1 := 1163) (b2 := 2296) (b3 := 2296) hP' (by decide) (by decide) (by decide)
      hq h (by omega) (by decide) hAb_raw
  have hp3_lt : p3 < 270256 := by
    by_contra! h
    exact excluded (b1 := 1153) (b2 := 1163) (b3 := 270256) hP' (by decide) (by decide) (by decide)
      hq1153 hp2_1163 h (by decide) hAb_raw
  have hp2_lt : p2 < 270256 := by omega
  have hsq : sigmaPE p2 a2 * sigmaPE p3 a3 < 2 * (p2 ^ a2 * p3 ^ a3) :=
    sigma_tail_lt_two (by omega) (by omega)
  -- Exponent bounds from n < 10^21
  have hp2_le_pow : p2 ≤ p2 ^ a2 := by simpa using Nat.pow_le_pow_right hp2_p.pos ha2_pos
  have hp3_le_pow : p3 ≤ p3 ^ a3 := by simpa using Nat.pow_le_pow_right hp3_p.pos ha3_pos
  have hex : e + a1 + a2 + a3 ≤ 5 := by
    by_contra! h
    have hmin : 1155 * 1151 ^ 6 ≤ n := by
      calc 1155 * 1151 ^ 6 ≤ 1155 * 1151 ^ (e + a1 + a2 + a3) :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) h)
        _ ≤ n := by
          rw [hn_eq, pow_add, pow_add, pow_add, ← Nat.mul_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc]
          exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
            (Nat.mul_le_mul_left 1155 (Nat.pow_le_pow_left hP' e))
            (Nat.pow_le_pow_left (by omega) a1)) (Nat.pow_le_pow_left (by omega) a2))
            (Nat.pow_le_pow_left (by omega) a3)
    exact (not_lt_of_ge (le_trans (by decide : 10^21 ≤ 1155 * 1151 ^ 6) hmin)) hn_lt
  have hpair : (e, a1) ∈ [(1, 1), (2, 1), (1, 2)] := by
    have : (e = 1 ∧ a1 = 1) ∨ (e = 2 ∧ a1 = 1) ∨ (e = 1 ∧ a1 = 2) := by omega
    rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
  -- Modular congruence Δ % 12 = 6
  set Δ := (∑ d ∈ n.divisors, d) - 2 * n
  have hDel_mod12 : Δ % 12 = 6 := by
    have hn_odd : Odd n := by
      rw [hn_eq]
      exact ((((by decide : Odd 1155).mul (Odd.pow hPodd)).mul
        (Odd.pow hqodd)).mul (Odd.pow hp2_odd)).mul (Odd.pow hp3_odd)
    have h3_n : 3 ∣ n := by
      rw [hn_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 3 ∣ 1155) _) _) _) _
    have h12_sig : 12 ∣ ∑ d ∈ n.divisors, d := by
      rw [hsig_eq]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 2304) _) _) _) _
    rcases hn_odd with ⟨u, hu⟩
    rcases h3_n with ⟨v, hv⟩
    rcases h12_sig with ⟨w, hw⟩
    have hmod : n % 6 = 3 := by omega
    have hDel_add : Δ + 2 * n = 12 * w := by dsimp only [Δ]; omega
    omega
  -- Extract the certificate for the prime and exponent pair.
  have hqok := all_ok hP hPu hPp hPq hq_lt hqp
  have hck := List.all_eq_true.mp hqok (e, a1) hpair
  dsimp only [checkPair] at hck
  set B := seed P q
  set R := large P q e a1
  set L0 := R ++ B
  set S0 := L0.sum
  set d1 := 1155 * P ^ e * q ^ a1 with hd1_def
  simp only [Bool.and_eq_true] at hck
  rcases hck with ⟨⟨⟨⟨⟨⟨⟨⟨hst,hall_div⟩,hsig_b⟩,hd1_b⟩,hS0_b⟩,hext⟩,hsz⟩,hmain⟩,hsmall⟩
  obtain ⟨hnd, hlt⟩ := strict_sound hst
  have hBnd : B.Nodup := (List.nodup_append.mp hnd).2.1
  set A0 := L0.toFinset
  have hA0_sum : ∑ d ∈ A0, d = S0 := by
    dsimp only [A0, S0]; rw [List.sum_toFinset _ hnd]; simp
  have hB_sub : B.toFinset ⊆ A0 := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_append.mpr (Or.inr (List.mem_toFinset.mp hx)))
  have hA0_div : ∀ d ∈ A0, d ∣ d1 ∧ d < d1 := by
    intro d hd
    have hmem : d ∈ L0 := List.mem_toFinset.mp hd
    have hpair' := List.all_eq_true.mp hall_div d hmem
    exact ⟨Nat.dvd_of_mod_eq_zero (of_decide_eq_true hpair'), hlt d hmem⟩
  have hsig_d1 : S0 + d1 = 2304 * sigmaPE P e * sigmaPE q a1 := of_decide_eq_true hsig_b
  have hd1_ge : 5200 ≤ d1 := of_decide_eq_true hd1_b
  have hS0_ge : 1500000000 ≤ S0 := of_decide_eq_true hS0_b
  have hn_d1 : n = d1 * (p2 ^ a2 * p3 ^ a3) := by rw [hn_eq]; ring
  have hsig_d1' : ∑ d ∈ n.divisors, d = (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
    rw [hsig_eq, ← hsig_d1]; ring
  have hA0_cov_main : ∀ t, 5200 ≤ t → t ≤ (∑ d ∈ A0, d) - 5200 → ∃ T ⊆ A0, ∑ d ∈ T, d = t := by
    rw [hA0_sum]
    exact extend_sound (R := R) (range_sound hBnd hmain) (of_decide_eq_true hsz) hnd hext
  have hq_pos : 0 < p2 ^ a2 * p3 ^ a3 := Nat.mul_pos (pow_pos hp2_p.pos a2) (pow_pos hp3_p.pos a3)
  have hd1_le_n : d1 ≤ n := by rw [hn_d1]; exact Nat.le_mul_of_pos_right d1 hq_pos
  have hd1_dvd_n : d1 ∣ n := by rw [hn_d1]; exact dvd_mul_right d1 _
  have hA0_sub_n : A0 ⊆ n.properDivisors := by
    intro d hd
    obtain ⟨hd_dvd, hd_lt⟩ := hA0_div d hd
    rw [Nat.mem_properDivisors]
    exact ⟨dvd_trans hd_dvd hd1_dvd_n, lt_of_lt_of_le hd_lt hd1_le_n⟩
  -- p2 and p3 do not divide d1
  have hndvd_d1 : ∀ p, p.Prime → p2 ≤ p → ¬ p ∣ d1 := by
    intro p hp hp_ge hd
    rw [hd1_def] at hd
    rcases hp.dvd_mul.mp hd with h1 | hB
    · rcases hp.dvd_mul.mp h1 with h1155 | hA
      · have := Nat.le_of_dvd (by decide) h1155; omega
      · have := Nat.le_of_dvd hPp.pos (hp.dvd_of_dvd_pow hA); omega
    · have := Nat.le_of_dvd hqp.pos (hp.dvd_of_dvd_pow hB); omega
  have hndvd_d1_p2 : ¬ p2 ∣ d1 := hndvd_d1 p2 hp2_p (by omega)
  have hndvd_d1_p3 : ¬ p3 ∣ d1 := hndvd_d1 p3 hp3_p (by omega)
  -- Main case split: Δ ≥ 5200 (lifted interval) vs Δ < 5200 (direct, or insert p2)
  have hDel_cov : ∃ T ⊆ n.properDivisors, ∑ d ∈ T, d = Δ := by
    by_cases hDel_big : 5200 ≤ Δ
    · -- Lift A0 over p2^a2 then p3^a3
      have hndvd_A0_p2 : ∀ d ∈ A0, ¬ p2 ∣ d := fun d hd h => hndvd_d1_p2 (dvd_trans h (hA0_div d hd).1)
      have hstep2 : 2 * 5200 + p2 * 5200 ≤ (∑ d ∈ A0, d) + 1 := by
        rw [hA0_sum]; clear * - hp2_lt hS0_ge; omega
      obtain ⟨A1, hA1_el, hA1_sum, hA1_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp2_1163; omega) hndvd_A0_p2 hstep2 hA0_cov_main a2
      have hndvd_A1_p3 : ∀ d ∈ A1, ¬ p3 ∣ d := by
        intro d hd hdiv
        obtain ⟨x, hx, j, _, rfl⟩ := hA1_el d hd
        rcases hp3_p.dvd_mul.mp hdiv with hxd | hp2d
        · exact hndvd_d1_p3 (dvd_trans hxd (hA0_div x hx).1)
        · have := (Nat.prime_dvd_prime_iff_eq hp3_p hp2_p).mp (hp3_p.dvd_of_dvd_pow hp2d); omega
      have hS1_ge : 1500000000 ≤ ∑ d ∈ A1, d := by
        rw [hA1_sum, hA0_sum]
        exact le_trans hS0_ge (Nat.le_mul_of_pos_right S0 (sigmaPE_pos p2 a2))
      have hstep3 : 2 * 5200 + p3 * 5200 ≤ (∑ d ∈ A1, d) + 1 := by
        clear * - hp3_lt hS1_ge; omega
      obtain ⟨A2, hA2_el, hA2_sum, hA2_cov⟩ :=
        cover_mul_prime_pow_sym (by decide) (by clear * - hp3_1165; omega) hndvd_A1_p3 hstep3
          (fun t ht1 ht2 => hA1_cov t ht1 (by rw [← hA1_sum]; exact ht2)) a3
      have hA2_sub_n : A2 ⊆ n.properDivisors := by
        intro d hd
        obtain ⟨y, hy, k, hk, rfl⟩ := hA2_el d hd
        obtain ⟨x, hx, j, hj, rfl⟩ := hA1_el y hy
        obtain ⟨hx_dvd, hx_lt⟩ := hA0_div x hx
        rw [Nat.mem_properDivisors]
        have hn_d1' : n = d1 * p2 ^ a2 * p3 ^ a3 := by rw [hn_d1]; ring
        refine ⟨?_, ?_⟩
        · rw [hn_d1']
          exact Nat.mul_dvd_mul (Nat.mul_dvd_mul hx_dvd (Nat.pow_dvd_pow p2 hj)) (Nat.pow_dvd_pow p3 hk)
        · rw [hn_d1']
          have h1 : x * p2 ^ j < d1 * p2 ^ a2 := by
            have ha : x * p2 ^ j < d1 * p2 ^ j := Nat.mul_lt_mul_of_pos_right hx_lt (pow_pos hp2_p.pos j)
            have hb : d1 * p2 ^ j ≤ d1 * p2 ^ a2 := Nat.mul_le_mul_left d1 (Nat.pow_le_pow_right hp2_p.pos hj)
            exact lt_of_lt_of_le ha hb
          have ha : x * p2 ^ j * p3 ^ k < d1 * p2 ^ a2 * p3 ^ k :=
            Nat.mul_lt_mul_of_pos_right h1 (pow_pos hp3_p.pos k)
          have hb : d1 * p2 ^ a2 * p3 ^ k ≤ d1 * p2 ^ a2 * p3 ^ a3 :=
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hp3_p.pos hk)
          exact lt_of_lt_of_le ha hb
      have hS2_eq : (∑ d ∈ A1, d) * sigmaPE p3 a3 = S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by
        rw [hA1_sum, hA0_sum]; ring
      have hkey : d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 ≤ 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by
        have h := Nat.mul_le_mul_left d1 (show sigmaPE p2 a2 * sigmaPE p3 a3 + 1 ≤ 2 * (p2 ^ a2 * p3 ^ a3) from hsq)
        calc d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1
            = d1 * (sigmaPE p2 a2 * sigmaPE p3 a3 + 1) := by ring
          _ ≤ d1 * (2 * (p2 ^ a2 * p3 ^ a3)) := h
          _ = 2 * (d1 * (p2 ^ a2 * p3 ^ a3)) := by ring
      have hsplitS : (S0 + d1) * (sigmaPE p2 a2 * sigmaPE p3 a3) =
          S0 * (sigmaPE p2 a2 * sigmaPE p3 a3) + d1 * (sigmaPE p2 a2 * sigmaPE p3 a3) := by ring
      have hDel_hi : Δ ≤ (∑ d ∈ A1, d) * sigmaPE p3 a3 - 5200 := by
        rw [hS2_eq]
        dsimp only [Δ]
        rw [hsig_d1', hsplitS]
        rw [hn_d1]
        clear * - hkey hd1_ge
        omega
      obtain ⟨T, hT, hs⟩ := hA2_cov Δ hDel_big hDel_hi
      exact ⟨T, Finset.Subset.trans hT hA2_sub_n, hs⟩
    · rcases small_sound hBnd hsmall (by omega : Δ < 5200) hDel_mod12 hqr hr_tight with ⟨T, hT, hs⟩ | ⟨hD, T, hTB, hs⟩
      · exact ⟨T, Finset.Subset.trans (Finset.Subset.trans hT hB_sub) hA0_sub_n, hs⟩
      · have hT := Finset.Subset.trans hTB hB_sub
        have hp2_notMem : p2 ∉ T := fun hmem =>
          hndvd_d1_p2 (hA0_div p2 (hT hmem)).1
        have hp2_prop : p2 ∈ n.properDivisors := by
          rw [Nat.mem_properDivisors]
          have hp2_dvd : p2 ∣ p2 ^ a2 * p3 ^ a3 :=
            dvd_mul_of_dvd_left (dvd_pow_self p2 (by clear * - ha2_pos; omega)) _
          refine ⟨(by rw [hn_d1]; exact dvd_mul_of_dvd_right hp2_dvd d1), ?_⟩
          have hq_ge : p2 ≤ p2 ^ a2 * p3 ^ a3 :=
            le_trans hp2_le_pow (Nat.le_mul_of_pos_right _ (pow_pos hp3_p.pos a3))
          have h2 : 2 * (p2 ^ a2 * p3 ^ a3) ≤ d1 * (p2 ^ a2 * p3 ^ a3) :=
            Nat.mul_le_mul_right _ (by clear * - hd1_ge; omega)
          rw [hn_d1]; clear * - hq_ge h2 hq_pos; omega
        refine ⟨insert p2 T, Finset.insert_subset hp2_prop (Finset.Subset.trans hT hA0_sub_n), ?_⟩
        rw [Finset.sum_insert hp2_notMem, hs]
        clear * - hp2_lt hD; omega
  obtain ⟨T, hT, hTsum⟩ := hDel_cov
  exact hweird.2 (pseudoperfect_of_complement hn_pos hAb_div hT hTsum)

end Erdos470Range

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H3_R1_H3_R2_H3_R3_H2_R1_H2_R2_H3_R1_H1_R1.H1 := Erdos470Range.box
