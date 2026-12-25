import OMAReductions.R_oeis_a339709_R1
import Mathlib

-- Credit: @Falcury
/-!
# Many large values and two local tests for exact counts

Fix m ≥ 10 and put D = 2^m and L = 128 D m². Even if we restrict
the semiprime to 3q, a prime-counting bound and a fiber count give
at least 12 D m different positive k ≤ 2L with dec (2k) ≥ D.

For exact counts group the values into pairs {2b−1, 2b}. The first
crossing of a pair occurs at a record of the pair index. A skipped
pair and a missing parity are different obstructions. H1 bounds the
search for a skipped pair at a record and H2 bounds the search for
the other member of an occupied pair. Neither test quantifies over
an unbounded search for a witness. Together they imply an explicit
upper bound on the first input attaining each requested count.
-/
namespace OMA.R_oeis_a339709_R1_H4_R1

open Finset Nat

/-- A convenient form of the Chebyshev bound with integer rounding. -/
lemma primes_at_power {L b : ℕ} (big : 2 ≤ L) (hl : L < 2 ^ b) :
    L ≤ b * ((L.primesLE.erase 2).card + 2) := by
  have two : 2 ∈ L.primesLE := mem_primesLE.mpr ⟨big,by decide⟩
  have shift : (L.primesLE.erase 2).card + 1 = primeCounting L := by
    rw [card_erase_add_one two,primesLE_card_eq_primeCounting]
  have logtwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have bound : Real.log ((L:ℝ) + 1) ≤ (b:ℝ) * Real.log 2 := by
    rw [← Real.log_pow]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show L + 1 ≤ 2 ^ b by omega)
  have bound' : Real.log L ≤ (b:ℝ) * Real.log 2 := by
    exact (Real.log_le_log (by positivity) (show (L:ℝ) ≤ L+1 by linarith)).trans bound
  have h := (Chebyshev.psi_ge L).trans (Chebyshev.psi_le_primeCounting_mul_log L)
  have h' := h.trans (mul_le_mul_of_nonneg_left bound' (by positivity))
  have final : (L:ℝ) ≤ (b:ℝ) * (primeCounting L + (1:ℝ)) := by
    apply le_of_mul_le_mul_right _ logtwo
    linarith
  have int : L ≤ b * (primeCounting L + 1) := by exact_mod_cast final
  rw [← shift] at int
  exact int

lemma prime_supply (m : ℕ) (hm : 10 ≤ m) :
    let D := 2 ^ m
    let L := 128 * D * m^2
    24 * D * m ≤ (L.primesLE.erase 2).card := by
  intro D L
  have hd : 1 ≤ D := by unfold D; change 0 < 2 ^ m; positivity
  have hlo : 128 * m^2 ≤ L := by
    unfold L
    exact Nat.mul_le_mul_right _ (by omega)
  have hb : 2 ≤ L := by nlinarith
  have hl : L < 2 ^ (4*m) := by
    calc
      L < 128 * D * D^2 := by
        unfold L
        exact Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (Nat.lt_two_pow_self) (by decide))
          (by positivity)
      _ = 2 ^ (7 + m + m * 2) := by
        unfold D
        rw [pow_add,pow_add,pow_mul]; norm_num
      _ ≤ 2 ^ (4*m) := Nat.pow_le_pow_right (by decide) (by omega)
  have le := primes_at_power hb hl
  change 128 * D * m^2 ≤ 4*m * ((L.primesLE.erase 2).card + 2) at le
  have aux : 2 ≤ 8 * D * m := by nlinarith
  apply Nat.le_of_mul_le_mul_left _ (show 0 < 4*m by omega)
  nlinarith [Nat.mul_le_mul_left (4*m) aux]

open OMA.S_oeis_a339709

/-- Count a subfamily p + 3q. Projection to p is injective within each fiber. -/
theorem abundant (m : ℕ) (hm : 10 ≤ m) :
    let D := 2 ^ m
    let L := 128 * D * m^2
    12 * D * m ≤ ((Icc 1 (2 * L)).filter fun k => D ≤ dec (2 * k)).card := by
  intro D L
  let P := L.primesLE.erase 2
  let K := Icc 1 (2 * L)
  let T := K.filter fun k => D ≤ dec (2*k)
  let W := P ×ˢ P
  let f (z : ℕ × ℕ) := (z.1 + 3*z.2)/2
  let F (k : ℕ) := W.filter fun z => f z = k
  have prop {p : ℕ} (h : p ∈ P) : p ≤ L ∧ p.Prime ∧ p ≠ 2 := by
    obtain ⟨hne,hp⟩ := mem_erase.mp h
    exact ⟨le_of_mem_primesLE hp,prime_of_mem_primesLE hp,hne⟩
  have exact_sum (z) (hz : z ∈ W) : 2 * f z = z.1 + 3*z.2 := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨_,pa,na⟩ := prop ha
    obtain ⟨_,pb,nb⟩ := prop hb
    obtain ⟨a,ea⟩ := pa.odd_of_ne_two na
    obtain ⟨b,eb⟩ := pb.odd_of_ne_two nb
    unfold f
    omega
  have into (z) (hz : z ∈ W) : f z ∈ K := by
    obtain ⟨ha,hb⟩ := mem_product.mp hz
    obtain ⟨la,pa,_⟩ := prop ha
    obtain ⟨lb,_,_⟩ := prop hb
    have := pa.two_le
    have := exact_sum z hz
    apply mem_Icc.mpr
    omega
  have inj (k) : Set.InjOn Prod.fst (F k : Set (ℕ × ℕ)) := by
    intro a ha b hb eq
    obtain ⟨ma,ea⟩ := mem_filter.mp ha
    obtain ⟨mb,eb⟩ := mem_filter.mp hb
    have := exact_sum a ma
    have := exact_sum b mb
    exact Prod.ext eq (by omega)
  have bdP (k) : (F k).card ≤ P.card := by
    rw [← card_image_iff.mpr (inj k)]
    apply card_le_card
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    exact (mem_product.mp (mem_filter.mp hz).1).1
  have bd (k) : (F k).card ≤ dec (2*k) := by
    rw [← card_image_iff.mpr (inj k)]
    unfold dec
    apply card_le_card
    intro p hp
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hp
    obtain ⟨zw,eq⟩ := mem_filter.mp hz
    have e := exact_sum z zw
    obtain ⟨ha,hb⟩ := mem_product.mp zw
    obtain ⟨_,pa,na⟩ := prop ha
    obtain ⟨_,pb,_⟩ := prop hb
    have := pb.two_le
    refine mem_filter.mpr ⟨mem_range.mpr (by omega),pa,na,?_⟩
    rw [show 2*k - z.1 = 3*z.2 by omega,
      ArithmeticFunction.cardFactors_mul (by decide) pb.ne_zero,
      ArithmeticFunction.cardFactors_apply_prime (by decide : Nat.Prime 3),
      ArithmeticFunction.cardFactors_apply_prime pb]
  have sum : (∑ k ∈ K, (F k).card) = P.card * P.card := by
    have h := Finset.sum_fiberwise_of_maps_to into (fun _ => (1 : ℕ))
    simp only [Finset.sum_const,smul_eq_mul,mul_one] at h
    exact h.trans (card_product P P)
  have top : P.card * P.card ≤ 2 * L * D + T.card * P.card := by
    have sz : K.card = 2 * L := by simp [K]
    rw [← sum,← sz,← smul_eq_mul,← smul_eq_mul,← sum_const,← sum_const]
    unfold T
    rw [sum_filter,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    split
    · exact (bdP k).trans (Nat.le_add_left _ _)
    · have := bd k
      omega
  have supply : 24 * D * m ≤ P.card := prime_supply m hm
  have lower : 4 * L * D ≤ P.card * P.card := by
    refine le_trans ?_ (Nat.mul_le_mul supply supply)
    unfold L
    ring_nf
    omega
  change 12 * D * m ≤ T.card
  have hd : 0 < D := by unfold D; positivity
  have pos : 0 < P.card := lt_of_lt_of_le (by positivity) supply
  have : P.card ≤ 2 * T.card := by
    apply Nat.le_of_mul_le_mul_right _ pos
    nlinarith
  rw [show 24 * D * m = 2 * (12 * D * m) by ring] at supply
  exact Nat.le_of_mul_le_mul_left (supply.trans this) (by decide)

/-- If a new record passes right over a pair indexed by b, that pair
occurs before the input grows by a factor of four. -/
def H1 : Prop :=
  ∀ k b : ℕ, 0 < k → 400 < b →
    (∀ i : ℕ, 0 < i → i < k → (dec (2*i) + 1)/2 < b) →
    b < (dec (2*k) + 1)/2 →
    ∃ j : ℕ, k < j ∧ j ≤ 4*k ∧ (dec (2*j) + 1)/2 = b

/-- Starting at the first occupied position for a pair above the cutoff,
a bounded search finds its other parity. -/
def H2 : Prop :=
  ∀ k : ℕ, 0 < k → 800 < dec (2*k) →
    (∀ i : ℕ, 0 < i → i < k → (dec (2*i) + 1)/2 ≠ (dec (2*k) + 1)/2) →
    ∃ j : ℕ, k < j ∧ j ≤ 4*k ∧ (dec (2*j) + 1)/2 = (dec (2*k) + 1)/2 ∧
      dec (2*j) % 2 ≠ dec (2*k) % 2

/-- Unconditionally, the count crosses n within an explicit range. -/
theorem crossing (n : ℕ) (hn : 800 < n) :
    ∃ k : ℕ, 0 < k ∧ k ≤ 512 * n * (Nat.log 2 n + 1)^2 ∧ n < dec (2*k) := by
  let m := Nat.log 2 n + 1
  let D := 2^m
  have hm : 10 ≤ m := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 2)
    (show 2^9 ≤ n from by norm_num; omega))
  have greater : n < D := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have smaller : D ≤ 2*n := by
    unfold D m
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by omega))
  have cnt := abundant m hm
  obtain ⟨k,hk⟩ := Finset.card_pos.mp (lt_of_lt_of_le (by positivity) cnt)
  obtain ⟨hk,high⟩ := mem_filter.mp hk
  obtain ⟨lo,hi⟩ := mem_Icc.mp hk
  refine ⟨k,lo,hi.trans ?_,greater.trans_le high⟩
  change 2 * (128 * D * m^2) ≤ 512 * n * m^2
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (by omega)

theorem bounded (jump : H1) (flip : H2) (n : ℕ) (hn : 800 < n) :
    ∃ k : ℕ, 0 < k ∧ dec (2*k) = n ∧ 2*k ≤ 16384 * n * (Nat.log 2 n + 1)^2 := by
  let b := (n+1)/2
  have hb : 400 < b := by unfold b; omega
  obtain ⟨t,pt,lt',high⟩ := crossing n hn
  have above : ∃ k : ℕ, 0 < k ∧ b ≤ (dec (2*k)+1)/2 :=
    ⟨t,pt,by unfold b; omega⟩
  let k := Nat.find above
  obtain ⟨pk,kb⟩ := Nat.find_spec above
  have kt : k ≤ t := Nat.find_min' above ⟨pt,by unfold b; omega⟩
  have before (i) (pi : 0 < i) (ik : i < k) : (dec (2*i)+1)/2 < b :=
    lt_of_not_ge (fun h => Nat.find_min above ik ⟨pi,h⟩)
  have ex : ∃ j : ℕ, 0 < j ∧ j ≤ 4*k ∧ (dec (2*j)+1)/2 = b := by
    rcases (show b ≤ (dec (2*k)+1)/2 from kb).eq_or_lt with he|hl
    · exact ⟨k,pk,by omega,he.symm⟩
    obtain ⟨j,hj,hb',e⟩ := jump k b pk hb before hl
    exact ⟨j,pk.trans hj,hb',e⟩
  let j := Nat.find ex
  obtain ⟨pj,lim,hit⟩ : 0 < j ∧ j ≤ 4*k ∧ (dec (2*j)+1)/2 = b := Nat.find_spec ex
  have first (i) (pi : 0 < i) (ij : i < j) : (dec (2*i)+1)/2 ≠ (dec (2*j)+1)/2 :=
    fun e => Nat.find_min ex ij ⟨pi,by omega,e.trans hit⟩
  have bound : 2 * (4*j) ≤ 16384 * n * (Nat.log 2 n + 1)^2 := by
    rw [mul_assoc 512] at lt'
    rw [mul_assoc 16384]
    omega
  by_cases eq : OMA.S_oeis_a339709.dec (2*j) = n
  · exact ⟨j,pj,eq,by omega⟩
  obtain ⟨i,ji,ij,half,diff⟩ := flip j pj (by omega) first
  exact ⟨i,pj.trans ji,by unfold b at hit; omega,by omega⟩

theorem main : H1 → H2 → OMA.R_oeis_a339709_R1.H4 := by
  intro jump flip n hn
  obtain ⟨k,pk,e,_⟩ := bounded jump flip n hn
  exact ⟨k,pk,e⟩

end OMA.R_oeis_a339709_R1_H4_R1
