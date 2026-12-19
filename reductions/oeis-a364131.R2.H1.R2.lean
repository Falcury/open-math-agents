import OMAReductions.R_oeis_a364131_R2

-- Reduction oeis-a364131.R2.H1.R2 of step oeis-a364131.R2.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a364131_R2_H1_R2

open Finset ArithmeticFunction

private lemma capacity {p r k A B : ℕ} (hp : p.Prime)
    (h : A ∣ B * p ^ k) (hle : ¬ A ∣ B * p ^ (r - 1)) : p ^ r ∣ A := by
  obtain ⟨a, b, ha, hb, rfl⟩ := dvd_mul.mp h
  obtain ⟨i, _, rfl⟩ := (Nat.dvd_prime_pow hp).mp hb
  by_cases hi : r ≤ i
  · exact dvd_mul_of_dvd_right (pow_dvd_pow p hi) a
  exact False.elim (hle (mul_dvd_mul ha (pow_dvd_pow p (by omega))))

private lemma geomDiv (p : ℕ) {r k : ℕ} (hr : r ∣ k) :
    (∑ i ∈ range r, p ^ i) ∣ ∑ i ∈ range k, p ^ i := by
  obtain ⟨b, rfl⟩ := hr
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Nat.mul_succ, sum_range_add]
    refine dvd_add ih ?_
    simp_rw [pow_add, ← mul_sum]
    exact dvd_mul_left _ _

private lemma geomLt {p q : ℕ} (hp : 1 < p) (hq : p < q) (r : ℕ) :
    (∑ i ∈ range r, p ^ i) < q ^ r := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ, pow_succ q]
    have := Nat.pow_le_pow_left hq.le r
    exact (add_lt_add_of_lt_of_le ih this).trans_le (by
      rw [← mul_two]; exact Nat.mul_le_mul_left _ (by omega))

private lemma obstruction {S : Finset ℕ} {L Q : ℕ → ℕ} {A : ℕ}
    (hQ : ∀ p ∈ S, (Q p).Prime) (hi : Set.InjOn Q (S : Set ℕ))
    (hL : ∀ p ∈ S, 1 < L p)
    (hd : A ∣ ∏ t ∈ S, Q t ^ (L t - 1))
    (q : ℕ) (hq : q.Prime) (ha : q ∣ A)
    (hb : ∀ p ∈ S, q = Q p → q ^ L p ∣ A) : False := by
  obtain ⟨p, hp, he⟩ : ∃ p ∈ S, q = Q p := by
    by_contra! h
    have hc : Nat.Coprime q (∏ t ∈ S, Q t ^ (L t - 1)) :=
      Nat.Coprime.prod_right (fun t ht =>
        ((Nat.coprime_primes hq (hQ t ht)).mpr (h t ht)).pow_right _)
    exact hq.not_dvd_one (by simpa [hc.gcd_eq_one] using Nat.dvd_gcd (dvd_refl q) (ha.trans hd))
  have hc : Nat.Coprime q (∏ t ∈ S.erase p, Q t ^ (L t - 1)) := by
    apply Nat.Coprime.prod_right
    intro t ht
    obtain ⟨hne, ht⟩ := mem_erase.mp ht
    exact ((Nat.coprime_primes hq (hQ t ht)).mpr
      (fun e => hne (hi ht hp (e.symm.trans he)))).pow_right _
  rw [← mul_prod_erase _ _ hp, ← he] at hd
  have hh := (hc.pow_left (L p)).dvd_of_dvd_mul_right ((hb p hp he).trans hd)
  exact (not_le_of_gt (show L p - 1 < L p by have := hL p hp; omega))
    ((Nat.pow_dvd_pow_iff_le_right hq.one_lt).mp hh)

/-- A single base only needs the prime-length perfect power exclusion. -/
def H1 : Prop := ∀ p r : ℕ, p.Prime → Odd p → r.Prime → Odd r →
    ∀ b : ℕ, b < r → (∑ i ∈ range r, p ^ i) ≠
      (Nat.nth Nat.Prime (Nat.primeCounting' p + 1)) ^ b

/-- For several bases, test only assignments that resist *all* one-coordinate
shortenings. Exhibit a prime missing from the list of successors, or one
whose required exponent exceeds its available capacity. -/
def H2 : Prop := ∀ (S : Finset ℕ) (L : ℕ → ℕ), 2 ≤ S.card →
    (∀ p ∈ S, p.Prime ∧ Odd p ∧ 1 < L p ∧ Odd (L p)) →
    let Q := fun p : ℕ => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
    let G := fun p r : ℕ => ∑ i ∈ range r, p ^ i
    (∀ p ∈ S, ∀ r : ℕ, r ∣ L p → r < L p →
      Q p ^ r ∣ G p r * ∏ t ∈ S.erase p, G t (L t)) →
    ∃ q : ℕ, q.Prime ∧ q ∣ (∏ t ∈ S, G t (L t)) ∧
      ∀ p ∈ S, q = Q p → q ^ L p ∣ (∏ t ∈ S, G t (L t))

theorem main : H1 → H2 → OMA.R_oeis_a364131_R2.H1 := by
  classical
  intro single many s ho hs _ hd
  let Q := fun p : ℕ => Nat.nth Nat.Prime (Nat.primeCounting' p + 1)
  let G := fun p r : ℕ => ∑ i ∈ range r, p ^ i
  have pq (p : ℕ) : (Q p).Prime :=
    Nat.nth_mem_of_infinite Nat.infinite_setOfPred_prime _
  have ps (p : ℕ) (hp : p.Prime) : Nat.nth Nat.Prime (Nat.primeCounting' p) = p :=
    Nat.nth_count hp
  have mono := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  let Good := fun M : ℕ => ∃ (S : Finset ℕ) (L : ℕ → ℕ), S.Nonempty ∧
    (∀ p ∈ S, p.Prime ∧ Odd p ∧ 1 < L p ∧ Odd (L p)) ∧ S.sum L = M ∧
    (∏ t ∈ S, G t (L t)) ∣ ∏ t ∈ S, Q t ^ (L t - 1)
  have ex : ∃ M, Good M := by
    let l := fun p => 2 * s.factorization p + 1
    refine ⟨_, s.primeFactors, l, Nat.nonempty_primeFactors.mpr hs, ?_, rfl, ?_⟩
    · intro p hp
      obtain ⟨pr, dv, _⟩ := Nat.mem_primeFactors.mp hp
      have h := pr.factorization_pos_of_dvd (by omega : s ≠ 0) dv
      exact ⟨pr, ho.of_dvd_nat dv, by unfold l; omega, s.factorization p, by unfold l; ring⟩
    · rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul
        (pow_ne_zero 2 (by omega : s ≠ 0)), Nat.primeFactors_pow _ (by decide : 2 ≠ 0),
        Nat.factorization_pow] at hd
      change _ ∣ (∏ p ∈ s.primeFactors, Q p ^ s.factorization p) ^ 2 at hd
      rw [← prod_pow] at hd
      simpa only [G, l, Finsupp.smul_apply, smul_eq_mul, mul_one, Nat.add_sub_cancel,
        ← pow_mul, mul_comm 2] using hd
  obtain ⟨S, L, hn, hL, he, hdv⟩ := Nat.find_spec ex

  -- A shorter divisor gives a smaller product of geometric sums. Only
  -- the capacity of Q p changes. At r=1 we remove p from the support.
  have test (p : ℕ) (hp : p ∈ S) (r : ℕ) (hr : r ∣ L p) (hrl : r < L p)
      (keep : 1 < r ∨ 2 ≤ S.card) :
      Q p ^ r ∣ G p r * ∏ t ∈ S.erase p, G t (L t) := by
    have hl := (hL p hp).2.2.1
    have hor := (hL p hp).2.2.2.of_dvd_nat hr
    have hpos := Nat.pos_of_dvd_of_pos hr (by omega : 0 < L p)
    have hfull := hdv
    rw [← mul_prod_erase _ _ hp, ← prod_erase_mul S (fun t => Q t ^ (L t - 1)) hp] at hfull
    apply capacity (pq p) ((mul_dvd_mul (geomDiv p hr) dvd_rfl).trans hfull)
    intro bad
    have hsum : (S.erase p).sum L + L p = Nat.find ex := (sum_erase_add S L hp).trans he
    by_cases h : r = 1
    · subst r
      simp only [G, sum_range_one, pow_zero, one_mul, Nat.sub_self, mul_one] at bad
      have hne : (S.erase p).Nonempty := by
        rw [← card_pos, card_erase_of_mem hp]
        omega
      exact Nat.find_min ex (show (S.erase p).sum L < Nat.find ex by
        rw [← hsum]; exact Nat.lt_add_of_pos_right (by omega))
        ⟨S.erase p, L, hne, fun t ht => hL t (mem_erase.mp ht).2, rfl, bad⟩
    let l := Function.update L p r
    have hlp : l p = r := Function.update_self _ _ _
    have hlt : ∀ t ∈ S.erase p, l t = L t :=
      fun t ht => Function.update_of_ne (mem_erase.mp ht).1 _ _
    have hltot : S.sum l < Nat.find ex := by
      rw [← sum_erase_add S l hp, sum_congr rfl hlt, hlp, ← hsum]
      exact Nat.add_lt_add_left hrl _
    apply Nat.find_min ex hltot
    refine ⟨S, l, hn, ?_, rfl, ?_⟩
    · intro t ht
      by_cases htp : t = p
      · subst t
        rw [hlp]
        exact ⟨(hL p hp).1, (hL p hp).2.1, by omega, hor⟩
      rw [hlt t (mem_erase.mpr ⟨htp, ht⟩)]
      exact hL t ht
    · rw [← mul_prod_erase _ _ hp, ← prod_erase_mul S (fun t => Q t ^ (l t - 1)) hp, hlp,
        prod_congr (s₁ := S.erase p) rfl (fun t ht => congrArg (G t) (hlt t ht)),
        prod_congr (s₁ := S.erase p) rfl
          (fun t ht => congrArg (fun u => Q t ^ (u - 1)) (hlt t ht))]
      exact bad

  by_cases hcard : 2 ≤ S.card
  · have hi : Set.InjOn Q (S : Set ℕ) := by
      intro p hp t ht heq
      have hi := mono.injective heq
      have hj := Nat.succ.inj hi
      exact (ps p (hL p hp).1).symm.trans
        ((congrArg (Nat.nth Nat.Prime) hj).trans (ps t (hL t ht).1))
    obtain ⟨q, hq, ha, hb⟩ :=
      many S L hcard hL (fun p hp r hr hlt => test p hp r hr hlt (Or.inr hcard))
    exact obstruction (fun p _ => pq p) hi (fun p hp => (hL p hp).2.2.1) hdv q hq ha hb
  have hc := card_pos.mpr hn
  obtain ⟨p, rfl⟩ := card_eq_one.mp (show S.card = 1 by omega)
  have hp := mem_singleton_self p
  obtain ⟨pr, op, hl, ol⟩ := hL p hp
  have hpr : (L p).Prime := by
    by_contra h
    obtain ⟨r, hr, hpos, hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt hl).mp h
    have hh := test p hp r hr hlt (Or.inl hpos)
    simp only [erase_singleton, prod_empty, mul_one] at hh
    have hg : 0 < G p r := by
      unfold G
      exact sum_pos (fun i _ => pow_pos pr.pos _) (nonempty_range_iff.mpr (by omega))
    have hq : p < Q p := (ps p pr).symm.trans_lt (mono (Nat.lt_succ_self _))
    exact (not_le_of_gt (geomLt pr.one_lt hq r)) (Nat.le_of_dvd hg hh)
  simp only [prod_singleton] at hdv
  obtain ⟨b, hb, hpow⟩ := (Nat.dvd_prime_pow (pq p)).mp hdv
  exact single p (L p) pr op hpr ol b (by omega) hpow

end OMA.R_oeis_a364131_R2_H1_R2
