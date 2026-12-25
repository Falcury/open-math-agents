import OMAReductions.R_OeisA238568_conjecture_3_R2
import Mathlib

-- Credit: @Falcury
/-!
# A binomial certificate for the interval of shifted ranks

Put x = n² and h = π(x) − 2. Bound the contributions to (x+h choose h)
from primes at most x by two tests on smaller numbers.

* For primes through h the test uses the carries when adding x and h.
* For larger primes we sieve by small cofactors r ≥ 2. A prime in this
  test occurs at most once in the binomial coefficient since h² > x+h.

The tests imply that the product of primes in (x,x+h] is at least (11/10)^h.
Neither test needs primes above x. The estimates on the carries and the
cofactor sieve are still hypotheses.
-/
namespace OMA.R_OeisA238568_conjecture_3_R2_H2_R1

open Finset

lemma room {n : ℕ} (hn : 100 < n) :
    2*n+2 ≤ Nat.primeCounting (n^2) := by
  have hn' : 100 < (n : ℝ) := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := by linarith
  have sq : 1 < (n : ℝ)^2 := by nlinarith
  have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < n/64 by positivity)
  rw [Real.log_div np.ne' (by norm_num), show (64:ℝ) = 2^6 by norm_num,
    Real.log_pow] at h
  norm_num at h
  have upper : Real.log ((n : ℝ)^2) ≤ n/5 := by
    rw [Real.log_pow]
    norm_num
    linarith [Real.log_two_lt_d9]
  have next := Real.log_le_log (by positivity : 0 < (n : ℝ)^2 + 1)
    (show (n : ℝ)^2 + 1 ≤ 2*n^2 by linarith)
  rw [Real.log_mul (by norm_num) (by positivity)] at next
  have c := Chebyshev.pi_ge (n^2)
  rw [Nat.cast_pow] at c
  have lower : (2 : ℝ)*n + 2 ≤ Nat.primeCounting (n^2) := by
    apply le_trans _ c
    rw [le_div_iff₀ (Real.log_pos sq)]
    have t : (1:ℝ)/2 ≤ Real.log 2 := by linarith [Real.log_two_gt_d9]
    nlinarith [mul_le_mul_of_nonneg_left t (sq_nonneg (n : ℝ)),
      mul_le_mul_of_nonneg_left upper np.le,Real.log_two_lt_d9]
  exact_mod_cast lower

lemma twice_fact (h : ℕ) : 2^h * h.factorial ≤ (h+1)^h := by
  have bin (a k : ℕ) : a^(k+1)+(k+1)*a^k ≤ (a+1)^(k+1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hi := Nat.mul_le_mul_right (a+1) ih
      rw [← pow_succ] at hi
      refine le_trans ?_ hi
      simp only [pow_succ]
      linarith only [Nat.zero_le ((k+1)*a^k)]
  induction h with
  | zero => simp
  | succ h ih =>
    calc
      _ = 2*(h+1) * (2^h * h.factorial) := by rw [pow_succ,Nat.factorial_succ]; ring
      _ ≤ 2*(h+1) * (h+1)^h := Nat.mul_le_mul_left _ ih
      _ = (h+1)^(h+1)+(h+1)*(h+1)^h := by rw [pow_succ]; ring
      _ ≤ _ := bin _ _

lemma choose_lower (x h : ℕ) : (2*x)^h ≤ (h+1)^h * (x+h).choose h := by
  have lb : x^h ≤ (x+1).ascFactorial h := by
    rw [Nat.ascFactorial_eq_prod_range]
    calc
      _ = ∏ _i ∈ range h, x := by simp
      _ ≤ _ := prod_le_prod (by intros; omega) (by intros; omega)
  rw [Nat.ascFactorial_eq_factorial_mul_choose] at lb
  rw [mul_pow]
  exact (Nat.mul_le_mul_left _ lb).trans (by
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ (twice_fact h))

lemma cofactor {x h p : ℕ} (pos : 0 < x)
    (wide : x+h < h^2) (hp : p ∈ ((x+h).choose h).primeFactors)
    (gt : h < p) :
    ((x+h).choose h).factorization p = 1 ∧
      p ≤ x+h ∧ (p ≤ x → ∃ r ∈ Icc 2 ((x+h)/(h+1)), x < r*p ∧ r*p ≤ x+h) := by
  have pr := Nat.prime_of_mem_primeFactors hp
  have hi := wide.trans_le (Nat.pow_le_pow_left gt.le 2)
  have f : 0 < ((x+h).choose h).factorization p := by
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)
  have one := le_antisymm (Nat.factorization_choose_le_one hi) f
  refine ⟨one,?_,?_⟩
  · by_contra! hlt
    rw [Nat.factorization_choose_eq_zero_of_lt hlt] at f
    omega
  · intro px
    rw [Nat.factorization_choose' pr (Nat.log_lt_of_lt_pow (by omega) hi)] at f
    obtain ⟨i,hi⟩ := card_pos.mp f
    obtain ⟨hi,carry⟩ := mem_filter.mp hi
    have := mem_Ico.mp hi
    rw [show i = 1 by omega, pow_one,Nat.mod_eq_of_lt gt] at carry
    have div := Nat.div_add_mod x p
    have rem := Nat.mod_lt x pr.pos
    have eq : (x/p+1)*p = p*(x/p)+p := by ring
    have upper : (x/p+1)*p ≤ x+h := by omega
    refine ⟨x/p+1,mem_Icc.mpr ⟨?_,?_⟩,by omega,upper⟩
    · have := Nat.div_pos px pr.pos
      omega
    · exact (Nat.le_div_iff_mul_le (by omega)).mpr ((Nat.mul_le_mul_left _ gt).trans upper)

lemma three_parts {x h : ℕ} (pos : 0 < x) (wide : x+h < h^2) :
    (x+h).choose h ≤ (∏ p ∈ (Icc 2 h).filter Nat.Prime,
      p ^ ((Ico 1 (x+h)).filter fun i => p^i ≤ h % p^i + x % p^i).card) *
    ((∏ p ∈ (Ioc h x).filter (fun p => Nat.Prime p ∧
      ((Icc 2 ((x+h)/(h+1))).filter fun r => x < r*p ∧ r*p ≤ x+h).Nonempty), p) *
    (∏ p ∈ (Ioc x (x+h)).filter Nat.Prime, p)) := by
  let c := (x+h).choose h
  let S := c.primeFactors
  let T := S.filter fun p => ¬p ≤ h
  have eqc : c = ∏ p ∈ S, p ^ c.factorization p :=
    Nat.prod_primeFactors_pow_factorization (Nat.choose_pos (by omega : h ≤ x+h)).ne'
  change c ≤ _
  rw [eqc, ← prod_filter_mul_prod_filter_not S (· ≤ h),
    ← prod_filter_mul_prod_filter_not T (· ≤ x)]
  apply Nat.mul_le_mul
  · have eq : ∀ p ∈ S.filter (· ≤ h), p ^ c.factorization p =
        p ^ ((Ico 1 (x+h)).filter fun i => p^i ≤ h % p^i + x % p^i).card := by
      intro p hp
      have pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
      unfold c
      rw [Nat.factorization_choose' pr (Nat.log_lt_self p (by omega : x+h ≠ 0))]
    rw [prod_congr rfl eq]
    refine prod_le_prod_of_subset_of_one_le ?_ (by intros; omega) ?_
    · intro p hp
      obtain ⟨hp,le⟩ := mem_filter.mp hp
      have pr := Nat.prime_of_mem_primeFactors hp
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨pr.two_le,le⟩,pr⟩
    · intro p hp _
      exact Nat.one_le_pow _ _ (mem_filter.mp hp).2.pos
  · have big (p : ℕ) (hp : p ∈ T) := cofactor pos wide
      (mem_filter.mp hp).1 (lt_of_not_ge (mem_filter.mp hp).2)
    have prod_eq (P : ℕ → Prop) [DecidablePred P] :
        (∏ p ∈ T.filter P, p ^ c.factorization p) = ∏ p ∈ T.filter P, p := by
      apply prod_congr rfl
      intro p hp
      exact (congrArg (p ^ ·) (big p (mem_filter.mp hp).1).1).trans (pow_one _)
    rw [prod_eq, prod_eq]
    apply Nat.mul_le_mul
    · refine prod_le_prod_of_subset_of_one_le ?_ (by intros; omega) ?_
      · intro p hp
        obtain ⟨hp,le⟩ := mem_filter.mp hp
        obtain ⟨ps,gt⟩ := mem_filter.mp hp
        obtain ⟨r,hr,bounds⟩ := (big p hp).2.2 le
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le⟩,
          Nat.prime_of_mem_primeFactors ps,r,mem_filter.mpr ⟨hr,bounds⟩⟩
      · intro p hp _
        exact (mem_filter.mp hp).2.1.pos
    · refine prod_le_prod_of_subset_of_one_le ?_ (by intros; omega) ?_
      · intro p hp
        obtain ⟨hp,gt⟩ := mem_filter.mp hp
        exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,(big p hp).2.1⟩,
          Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1⟩
      · intro p hp _
        exact (mem_filter.mp hp).2.pos

lemma product_lower {x h : ℕ} (pos : 0 < x) (wide : x+h < h^2) (large : 8 ≤ h)
    (low : (∏ p ∈ (Icc 2 h).filter Nat.Prime,
      p ^ ((Ico 1 (x+h)).filter fun i => p^i ≤ h % p^i + x % p^i).card) ≤ 2^h)
    (mid : (5*h)^h * (∏ p ∈ (Ioc h x).filter (fun p => Nat.Prime p ∧
      ((Icc 2 ((x+h)/(h+1))).filter fun r => x < r*p ∧ r*p ≤ x+h).Nonempty), p) ≤ (4*x)^h) :
    11^h ≤ 10^h * (∏ p ∈ (Ioc x (x+h)).filter Nat.Prime, p) := by
  let L := (∏ p ∈ (Icc 2 h).filter Nat.Prime,
      p ^ ((Ico 1 (x+h)).filter fun i => p^i ≤ h % p^i + x % p^i).card)
  let M := (∏ p ∈ (Ioc h x).filter (fun p => Nat.Prime p ∧
      ((Icc 2 ((x+h)/(h+1))).filter fun r => x < r*p ∧ r*p ≤ x+h).Nonempty), p)
  let P := (∏ p ∈ (Ioc x (x+h)).filter Nat.Prime, p)
  have bd : (2*x)^h ≤ (h+1)^h * (L*(M*P)) :=
    (choose_lower x h).trans (Nat.mul_le_mul_left _ (three_parts pos wide))
  have small : (5*h)^h ≤ (4*(h+1))^h * P := by
    apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < (2*x)^h)
    calc
      _ ≤ ((h+1)^h * (L*(M*P))) * (5*h)^h := Nat.mul_le_mul_right _ bd
      _ = ((h+1)^h * P) * (L * ((5*h)^h * M)) := by ring
      _ ≤ ((h+1)^h * P) * (2^h * (4*x)^h) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul low mid)
      _ = _ := by simp only [mul_pow]; ring
  change 11^h ≤ 10^h * P
  apply Nat.le_of_mul_le_mul_right _ (by positivity : 0 < (4*(h+1))^h)
  calc
    _ = (11*(4*(h+1)))^h := (mul_pow _ _ _).symm
    _ ≤ (10*(5*h))^h := Nat.pow_le_pow_left (by omega) _
    _ = 10^h * (5*h)^h := mul_pow _ _ _
    _ ≤ 10^h * ((4*(h+1))^h * P) := Nat.mul_le_mul_left _ small
    _ = _ := by ring

/-- The carry contribution at primes through h. -/
def H1 : Prop :=
  ∀ n : ℕ, 100 < n →
    let x := n^2
    let h := Nat.primeCounting x - 2
    (∏ p ∈ (Icc 2 h).filter Nat.Prime,
      p ^ ((Ico 1 (x+h)).filter fun i => p^i ≤ h % p^i + x % p^i).card) ≤ 2^h

/-- The product over the union of the small-cofactor intervals. -/
def H2 : Prop :=
  ∀ n : ℕ, 100 < n →
    let x := n^2
    let h := Nat.primeCounting x - 2
    (5*h)^h * (∏ p ∈ (Ioc h x).filter (fun p => Nat.Prime p ∧
      ((Icc 2 ((x+h)/(h+1))).filter fun r => x < r*p ∧ r*p ≤ x+h).Nonempty), p) ≤ (4*x)^h

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R2.H2 := by
  intro low mid n hn
  let x := n^2
  let h := Nat.primeCounting x - 2
  have large : 2*n ≤ h := by have := room hn; unfold h x; omega
  have wide : x+h < h^2 := by unfold x; nlinarith
  have b := product_lower (show 0 < x by unfold x; positivity) wide (by omega) (low n hn) (mid n hn)
  have ex : ((Ioc x (x+h)).filter Nat.Prime).Nonempty := by
    by_contra no
    rw [not_nonempty_iff_eq_empty.mp no,prod_empty,mul_one] at b
    exact (not_le_of_gt (Nat.pow_lt_pow_left (by decide : 10 < 11)
      (by omega : h ≠ 0))) b
  obtain ⟨p,hp⟩ := ex
  obtain ⟨hp,pr⟩ := mem_filter.mp hp
  obtain ⟨lt,le⟩ := mem_Ioc.mp hp
  change ∃ j : ℕ, 1 ≤ j ∧ j < Nat.primeCounting x ∧ Nat.Prime (x+j-1)
  unfold h at le
  exact ⟨p-x+1,by omega,by omega,by rwa [show x+(p-x+1)-1 = p by omega]⟩


end OMA.R_OeisA238568_conjecture_3_R2_H2_R1
