import FormalConjectures.OEIS.«242775»

/-! Each prime suffix belongs to a family indexed by the signed displacement
3p - 10^D, where D is its number of decimal digits. Prepending a three
keeps the displacement fixed. We ask for a negative Möbius-log sum on some
interval beyond each cutoff, only for the least prime of each family.
This detects prime powers. The other input discards powers with exponent
at least two by a fixed-gap Diophantine estimate (a special case of the
weighted Pillai conjecture).

Conversely, iterating the original assertion gives the required negative
sums even without the minimality assumption. -/

namespace OMA.R_OeisA242775_conjecture_R3
open OeisA242775 Finset ArithmeticFunction
open scoped ArithmeticFunction

lemma three_concat (k p : ℕ) :
    3 * concatThrees k p + 10 ^ max 1 (Nat.digits 10 p).length =
      10 ^ k * 10 ^ max 1 (Nat.digits 10 p).length + 3*p := by
  have pos : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
  have rem : 10^k ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow k
  unfold Nat.ModEq at rem
  have eq : 3*((10^k-1)/3)+1 = 10^k := by omega
  unfold concatThrees
  set D := 10 ^ max 1 (Nat.digits 10 p).length
  nlinarith only [congrArg (fun x => x*D) eq]

lemma digits_concat {k : ℕ} (hk : 0 < k) (p : ℕ) :
    max 1 (Nat.digits 10 (concatThrees k p)).length =
      k + max 1 (Nat.digits 10 p).length := by
  let D := max 1 (Nat.digits 10 p).length
  have hp : p < 10^D :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) p).mp (le_max_right _ _)
  have f : 10^(k+D) = 10^(k+D-1)*10 := by
    rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ k+D)]
  have g : 10^D ≤ 10^(k+D-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have eq := three_concat k p
  change 3 * concatThrees k p + 10^D = 10^k * 10^D + 3*p at eq
  rw [← pow_add] at eq
  have hi : (Nat.digits 10 (concatThrees k p)).length ≤ k+D :=
    (Nat.digits_length_le_iff (by decide : 1 < 10) _).mpr (by omega)
  have lo : k+D-1 < (Nat.digits 10 (concatThrees k p)).length :=
    (Nat.lt_digits_length_iff (by decide : 1 < 10) _).mpr (by omega)
  change _ = k+D
  omega

lemma concat_add (j k p : ℕ) (hk : 0 < k) :
    concatThrees j (concatThrees k p) = concatThrees (j+k) p := by
  have e := three_concat j (concatThrees k p)
  rw [digits_concat hk, pow_add 10 k, ← mul_assoc, ← pow_add 10 j k] at e
  have f := three_concat (j+k) p
  have g := three_concat k p
  omega

lemma prime_index {p : ℕ} (prime : p.Prime) (lo : 7 ≤ p) :
    4 ≤ Nat.count Nat.Prime p + 1 := by
  have f : 3 ≤ Nat.count Nat.Prime p := by
    apply (Nat.nth_strictMono Nat.infinite_setOfPred_prime).le_iff_le.mp
    change Nat.nth Nat.Prime 3 ≤ Nat.nth Nat.Prime _
    rwa [Nat.nth_prime_three_eq_seven,Nat.nth_count prime]
  omega

lemma positive_iff (n : ℕ) (hn : 4 ≤ n) :
    0 < a n ↔ ∃ k : ℕ, 0 < k ∧ (concatThrees k (Nat.nth Nat.Prime (n-1))).Prime := by
  rw [a,if_neg (by omega : n ≠ 0)]
  let S := {k : ℕ | 0 < k ∧ (concatThrees k (Nat.nth Nat.Prime (n-1))).Prime}
  change 0 < sInf S ↔ S.Nonempty
  refine ⟨fun pos => ?_,fun ne => (Nat.sInf_mem ne).1⟩
  by_contra miss
  rw [Set.not_nonempty_iff_eq_empty.mp miss,Nat.sInf_empty] at pos
  omega

lemma many_of_positive (pos : ∀ n : ℕ, 4 ≤ n → 0 < a n)
    {p : ℕ} (prime : p.Prime) (lo : 7 ≤ p) (B : ℕ) :
    ∃ k > B, (concatThrees k p).Prime := by
  have step : ∀ q : ℕ, q.Prime → 7 ≤ q → ∃ j > 0, (concatThrees j q).Prime := by
    intro q hq h
    have e := (positive_iff _ (prime_index hq h)).mp (pos _ (prime_index hq h))
    rwa [Nat.add_sub_cancel,Nat.nth_count hq] at e
  induction B with
  | zero => exact step p prime lo
  | succ B ih =>
    obtain ⟨k,hk,hp⟩ := ih
    obtain ⟨j,hj,hjp⟩ := step _ hp (lo.trans (Nat.le_add_left _ _))
    rw [concat_add _ _ _ (by omega)] at hjp
    exact ⟨j+k,by omega,hjp⟩

lemma block_iff (p B : ℕ) :
    (∃ K > B, (∑ k ∈ Ioc B K, ∑ d ∈ (concatThrees k p).divisors,
      (moebius d : ℝ) * Real.log d) < 0) ↔
      ∃ k > B, IsPrimePow (concatThrees k p) := by
  simp only [← ArithmeticFunction.log_apply,sum_moebius_mul_log_eq,sum_neg_distrib,
    neg_lt_zero]
  constructor
  · rintro ⟨K,_,pos⟩
    by_contra! h
    apply pos.not_ge
    apply sum_nonpos
    intro k hk
    exact le_of_eq (vonMangoldt_eq_zero_iff.mpr (h k (mem_Ioc.mp hk).1))
  · rintro ⟨k,hk,pow⟩
    refine ⟨k,hk,lt_of_lt_of_le (vonMangoldt_pos_iff.mpr pow) ?_⟩
    exact single_le_sum (f:=fun i => Λ (concatThrees i p))
      (fun _ _ => vonMangoldt_nonneg) (mem_Ioc.mpr ⟨hk,le_rfl⟩)

lemma blocks_of_positive (pos : ∀ n : ℕ, 4 ≤ n → 0 < a n)
    {p : ℕ} (prime : p.Prime) (lo : 7 ≤ p) (B : ℕ) :
    ∃ K > B, (∑ k ∈ Ioc B K, ∑ d ∈ (concatThrees k p).divisors,
      (moebius d : ℝ) * Real.log d) < 0 := by
  obtain ⟨k,hk,hp⟩ := many_of_positive pos prime lo B
  exact (block_iff p B).mpr ⟨k,hk,hp.isPrimePow⟩

lemma transfer {p q k : ℕ}
    (eq : 3*q + 10^max 1 (Nat.digits 10 p).length =
      3*p + 10^max 1 (Nat.digits 10 q).length)
    (large : max 1 (Nat.digits 10 p).length < k) :
    ∃ j > 0, concatThrees j p = concatThrees k q := by
  let D := max 1 (Nat.digits 10 p).length
  let E := max 1 (Nat.digits 10 q).length
  let j := k+E-D
  have add : j+D = k+E := by unfold j D; omega
  have h := three_concat j p
  have g := three_concat k q
  rw [← pow_add,add] at h
  rw [← pow_add] at g
  exact ⟨j,by unfold j D; omega,by unfold E at h; linarith only [eq,h,g]⟩

lemma displacement (p D : ℕ) : 3*p ≠ 10^D := by
  have rem : 10^D ≡ 1 [MOD 3] := by
    simpa using (show 10 ≡ 1 [MOD 3] by decide).pow D
  unfold Nat.ModEq at rem
  omega

/-- A negative block of Möbius-log sums past each cutoff for the least
prime (at least seven) in each family. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 ≤ p →
    (∀ q : ℕ, q.Prime → 7 ≤ q →
      3*q + 10^max 1 (Nat.digits 10 p).length =
      3*p + 10^max 1 (Nat.digits 10 q).length → p ≤ q) →
    ∀ B : ℕ, ∃ K > B, (∑ k ∈ Ioc B K, ∑ d ∈ (concatThrees k p).divisors,
      (moebius d : ℝ) * Real.log d) < 0

/-- Only one base and two coefficients in weighted Pillai are needed. -/
def H2 : Prop :=
  ∀ c : ℕ, 0 < c → ∃ B : ℕ, ∀ n > B, ∀ x m : ℕ, 1 < x → 1 < m →
    3*x^m ≠ 10^n+c ∧ 10^n ≠ 3*x^m+c

theorem main : H1 → H2 → type_of% @OeisA242775.conjecture := by
  classical
  intro blocks gap n hn
  let p := Nat.nth Nat.Prime (n-1)
  have prime : p.Prime := Nat.prime_nth_prime _
  have lo : 7 ≤ p := by
    rw [← Nat.nth_prime_three_eq_seven]
    exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone (by omega : 3 ≤ n-1)
  let D := max 1 (Nat.digits 10 p).length
  let P := fun q : ℕ => q.Prime ∧ 7 ≤ q ∧
    3*q + 10^D = 3*p + 10^max 1 (Nat.digits 10 q).length
  have ex : ∃ q, P q := ⟨p,prime,lo,rfl⟩
  let q := Nat.find ex
  have spec : P q := Nat.find_spec ex
  obtain ⟨hq,lq,eq⟩ := spec
  have minq : ∀ r : ℕ, r.Prime → 7 ≤ r →
      3*r + 10^max 1 (Nat.digits 10 q).length =
        3*q + 10^max 1 (Nat.digits 10 r).length → q ≤ r := by
    intro r hr lr er
    exact Nat.find_min' ex ⟨hr,lr,by omega⟩
  let E := max 1 (Nat.digits 10 q).length
  let c := (3*q - 10^E) + (10^E - 3*q)
  obtain ⟨B,hB⟩ := gap c (by unfold c; have := displacement q E; omega)
  obtain ⟨k,hk,pow⟩ := (block_iff q (B+D)).mp (blocks q hq lq minq (B+D))
  obtain ⟨x,m,hx,hm,em⟩ := (isPrimePow_nat_iff _).mp pow
  have one : m = 1 := by
    by_contra miss
    obtain ⟨left,right⟩ := hB (k+E) (by omega) x m hx.one_lt (by omega)
    have f := three_concat k q
    rw [← em,← pow_add] at f
    unfold c E at left right
    omega
  rw [one,pow_one] at em
  obtain ⟨j,hj,h⟩ := transfer eq (by change D < k; omega)
  apply (positive_iff n hn).mpr
  exact ⟨j,hj,show (concatThrees j p).Prime by rwa [h,← em]⟩

end OMA.R_OeisA242775_conjecture_R3
