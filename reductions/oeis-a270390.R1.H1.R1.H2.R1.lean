import OMAReductions.R_oeis_a270390_R1_H1_R1

-- Reduction oeis-a270390.R1.H1.R1.H2.R1 of step oeis-a270390.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a270390_R1_H1_R1_H2_R1

open Finset
open scoped Classical

/-- Each prime obstruction has a unique exponent in the small-divisor
range. This is purely a consequence of the sizes of the multipliers. -/
private lemma unique {p r k l : ℕ} (hp : p.Prime) (hr : r.Prime)
    (h : k*p = l*r) (hk : k < p) (hl : l < r) (hk0 : 0 < k) (hl0 : 0 < l) : p = r := by
  by_contra hn
  have hd : p ∣ l*r := by rw [← h]; exact dvd_mul_left _ _
  have he : r ∣ k*p := by rw [h]; exact dvd_mul_left _ _
  have hpl := hp.dvd_mul.mp hd |>.resolve_right (fun hpr => hn ((Nat.prime_dvd_prime_iff_eq hp hr).mp hpr))
  have hrk := hr.dvd_mul.mp he |>.resolve_right (fun hrp => hn ((Nat.prime_dvd_prime_iff_eq hr hp).mp hrp).symm)
  have := Nat.le_of_dvd hl0 hpl
  have := Nat.le_of_dvd hk0 hrk
  omega

private lemma product_bound (w : ℕ → ℕ) (hw : ∀ p : ℕ, w p ≠ 1 →
    ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ w p = 2*k*p+1 ∧ (w p).Prime ∧
      w p ∣ 2^p - 1 ∧ w p ∣ 5^p - 1) (Y : ℕ) :
    ∏ p ∈ Nat.primesLE Y, w p ≤
      Nat.gcd (primorial (Y^2)) (∏ p ∈ Nat.primesLE Y, Nat.gcd (2^p-1) (5^p-1)) := by
  let S := (Nat.primesLE Y).filter fun p => w p ≠ 1
  have inj : Set.InjOn w S := by
    intro p hp r hr he
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨hr, hr'⟩ := mem_filter.mp hr
    obtain ⟨k, hk, hk', ek, _⟩ := hw p hp'
    obtain ⟨l, hl, hl', el, _⟩ := hw r hr'
    exact unique (Nat.prime_of_mem_primesLE hp) (Nat.prime_of_mem_primesLE hr)
      (by omega : 2*k*p = 2*l*r) hk' hl' (by omega) (by omega)
  have sub : S.image w ⊆ Nat.primesLE (Y^2) := by
    intro q hq
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hq
    obtain ⟨hp, hp'⟩ := mem_filter.mp hp
    obtain ⟨k, hk, hk', ek, hq, _⟩ := hw p hp'
    refine Nat.mem_primesLE.mpr ⟨le_trans ?_ (Nat.pow_le_pow_left (Nat.le_of_mem_primesLE hp) 2), hq⟩
    nlinarith
  apply Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (primorial_pos _))
  apply Nat.dvd_gcd
  · have eq : ∏ p ∈ S, w p = ∏ p ∈ Nat.primesLE Y, w p :=
      prod_filter_of_ne (fun _ _ h => h)
    rw [← eq, primorial_eq_prod_primesLE]
    have h := prod_dvd_prod_of_subset _ _ (fun x => x) sub
    rw [prod_image inj] at h
    exact h
  · apply prod_dvd_prod_of_dvd
    intro p _
    by_cases h : w p = 1
    · rw [h]; exact one_dvd _
    obtain ⟨_, _, _, _, _, h2, h5⟩ := hw p h
    exact Nat.dvd_gcd h2 h5

/-- If every dyadic interval from a given point has at least as many
failures as successes, the running primorial is bounded by the square
of the product of the witnesses, up to a fixed initial factor. -/
private lemma accumulate (w : ℕ → ℕ) (hw : ∀ p, w p = 1 ∨ 2*p < w p)
    (N : ℕ) (hN : 0 < N)
    (bad : ∀ X, N ≤ X →
      let P := (Ioc X (2*X)).filter Nat.Prime
      2 * (P.filter fun p => w p = 1).card ≤ P.card)
    (m : ℕ) (hm : N ≤ m) :
    primorial (2^m) ≤ primorial (2^N) * (∏ p ∈ Nat.primesLE (2^m), w p)^2 := by
  induction m, hm using Nat.le_induction with
  | base =>
    have h : 0 < ∏ p ∈ Nat.primesLE (2^N), w p :=
      prod_pos (fun p _ => by rcases hw p with h | h <;> omega)
    exact Nat.le_mul_of_pos_right _ (by positivity)
  | succ m hm ih =>
    let X : ℕ := 2^m
    let P := (Ioc X (2*X)).filter Nat.Prime
    let B := P.filter fun p => w p ≠ 1
    have hx : N ≤ X := hm.trans (Nat.lt_two_pow_self).le
    have hcard : P.card ≤ 2 * B.card := by
      have hh := bad X hx
      have ht := card_filter_add_card_filter_not (s := P) (fun p => w p = 1)
      change 2 * (P.filter fun p => w p = 1).card ≤ P.card at hh
      change (P.filter fun p => w p = 1).card + B.card = P.card at ht
      omega
    have hlow : (2*X)^B.card ≤ ∏ p ∈ P, w p := by
      have he : ∏ p ∈ B, w p = ∏ p ∈ P, w p := prod_filter_of_ne (fun _ _ h => h)
      rw [← he, ← prod_const]
      apply prod_le_prod'
      intro p hp
      obtain ⟨hp, hw'⟩ := mem_filter.mp hp
      have := (mem_Ioc.mp (mem_filter.mp hp).1).1
      have := (hw p).resolve_left hw'
      omega
    have hup : ∏ p ∈ P, p ≤ (∏ p ∈ P, w p)^2 := by
      calc
        _ ≤ ∏ _p ∈ P, 2 * X := prod_le_prod' (fun p hp => (mem_Ioc.mp (mem_filter.mp hp).1).2)
        _ = (2*X)^P.card := prod_const _
        _ ≤ (2*X)^(2 * B.card) := Nat.pow_le_pow_right (by omega) hcard
        _ = ((2*X)^B.card)^2 := by rw [Nat.mul_comm 2 B.card, pow_mul]
        _ ≤ _ := Nat.pow_le_pow_left hlow 2
    have hu : Nat.primesLE (2^(m+1)) = Nat.primesLE X ∪ P := by
      rw [pow_succ', show 2^m = X from rfl]
      ext p
      simp only [Nat.mem_primesLE, mem_union, P, mem_filter, mem_Ioc]
      grind
    have dis : Disjoint (Nat.primesLE X) P := by
      refine disjoint_left.mpr fun p hp h => ?_
      exact (not_lt_of_ge (Nat.le_of_mem_primesLE hp)) (mem_Ioc.mp (mem_filter.mp h).1).1
    rw [primorial_eq_prod_primesLE, hu, prod_union dis, prod_union dis, mul_pow, ← mul_assoc]
    exact Nat.mul_le_mul ih hup

/-- A weak primorial lower bound at powers of two. -/
def H1 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m → 2^(2^m) ≤ primorial (2^m)

/-- Along unbounded dyadic endpoints, bound the product of distinct
primes up to Y² dividing any of the common divisors at prime exponents
up to Y. This condition has no dyadic interval or majority test. -/
def H2 : Prop :=
  ∀ K : ℕ, ∃ m : ℕ, K ≤ m ∧
    let Y := 2^m
    (Nat.gcd (primorial (Y^2)) (∏ p ∈ Nat.primesLE Y, Nat.gcd (2^p-1) (5^p-1)))^3 ≤ 2^Y

theorem main : H1 → H2 → OMA.R_oeis_a270390_R1_H1_R1.H2 := by
  intro h1 h2 N hN
  let good := fun p : ℕ => ∀ k ∈ Icc 1 ((p - 1) / 2),
    (∃ y ∈ Ico 0 (2*k*p+1), (y ^ (2*k)) % (2*k*p+1) = 2) →
    (∃ z ∈ Ico 0 (2*k*p+1), (z ^ (2*k)) % (2*k*p+1) = 5) →
    ¬ ((2*k*p+1).Prime ∧ (2*k*p+1) ∣ 2^p-1 ∧ (2*k*p+1) ∣ 5^p-1)
  have pick (p : ℕ) : ∃ q : ℕ, (q = 1 ↔ good p) ∧ (q ≠ 1 →
      ∃ k : ℕ, 0 < k ∧ 2*k < p ∧ q = 2*k*p+1 ∧ q.Prime ∧ q ∣ 2^p-1 ∧ q ∣ 5^p-1) := by
    by_cases h : good p
    · exact ⟨1, iff_of_true rfl h, fun h' => (h' rfl).elim⟩
    have hh := h
    unfold good at hh
    push Not at hh
    obtain ⟨k, hk, _, _, hq, ha, hb⟩ := hh
    obtain ⟨hl, hu⟩ := mem_Icc.mp hk
    refine ⟨2*k*p+1, iff_of_false hq.ne_one h, fun _ => ⟨k, hl, by omega, rfl, hq, ha, hb⟩⟩
  choose w hg hw using pick
  have large (p) : w p = 1 ∨ 2*p < w p := by
    by_cases h : w p = 1
    · exact Or.inl h
    obtain ⟨k, hk, _, he, _⟩ := hw p h
    right
    nlinarith
  by_contra hn
  have bad (X : ℕ) (hx : N ≤ X) :
      let P := (Ioc X (2*X)).filter Nat.Prime
      2 * (P.filter fun p => w p = 1).card ≤ P.card := by
    intro P
    have eq : (P.filter fun p => w p = 1) = P.filter good := by
      ext p
      simp only [mem_filter, hg]
    rw [eq]
    exact le_of_not_gt (fun h => hn ⟨X,hx,h⟩)
  obtain ⟨K, hK⟩ := h1
  let P := primorial (2^N)
  obtain ⟨m, hm, hu⟩ := h2 (K+N+P^3)
  let W := ∏ p ∈ Nat.primesLE (2^m), w p
  have hw3 : W^3 ≤ 2^(2^m) := (Nat.pow_le_pow_left (product_bound w hw (2^m)) 3).trans hu
  have hmid : 2^(2^m) ≤ P * W^2 :=
    (hK m (by omega)).trans (accumulate w large N (by omega) bad m (by omega))
  have top : P^3 < 2^(2^m) :=
    (show P^3 ≤ m by omega).trans_lt ((show m < 2^m from Nat.lt_two_pow_self).trans Nat.lt_two_pow_self)
  have hwP : P < W := lt_of_not_ge (fun he => top.not_ge (hmid.trans (by
    calc
      _ ≤ P * P^2 := Nat.mul_le_mul_left P (Nat.pow_le_pow_left he 2)
      _ = P^3 := by ring)))
  have strict : P * W^2 < W^3 := by
    rw [pow_succ' W 2]
    exact Nat.mul_lt_mul_of_pos_right hwP (pow_pos (by omega) _)
  exact strict.not_ge (hw3.trans hmid)

end OMA.R_oeis_a270390_R1_H1_R1_H2_R1
