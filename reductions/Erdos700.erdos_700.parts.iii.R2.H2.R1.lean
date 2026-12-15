import OMAReductions.R_Erdos700_erdos_700_parts_iii_R2

-- Reduction Erdos700.erdos_700.parts.iii.R2.H2.R1 of step Erdos700.erdos_700.parts.iii.R2.H2
-- Credit: @Falcury

namespace OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1

open Erdos700 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f41304017133fccde6b8f5259c02a82e423942b5/reductions/Erdos700.erdos_700.parts.iii.R1.lean (via LTS Wiki)
-- Reuse the earlier reduction's Lucas iteration for a full prime-power component.
lemma choose_prime_pow_modEq {p : ℕ} (hp : p.Prime) :
    ∀ (a n : ℕ), p ^ a ∣ n → n.choose (p ^ a) ≡ n / p ^ a [MOD p] := by
  have : Fact p.Prime := ⟨hp⟩
  intro a
  induction a with
  | zero =>
    intro n _
    rw [pow_zero, Nat.choose_one_right, Nat.div_one]
  | succ a ih =>
    intro n hn
    have hpn : p ∣ n := (dvd_pow_self p (Nat.succ_ne_zero a)).trans hn
    have hlucas : n.choose (p ^ (a + 1)) ≡
        (n % p).choose (p ^ (a + 1) % p) * (n / p).choose (p ^ (a + 1) / p) [MOD p] :=
      Choose.choose_modEq_choose_mod_mul_choose_div_nat
    have h1 : n % p = 0 := Nat.mod_eq_zero_of_dvd hpn
    have h2 : p ^ (a + 1) % p = 0 := Nat.mod_eq_zero_of_dvd (dvd_pow_self p (Nat.succ_ne_zero a))
    have h3 : p ^ (a + 1) / p = p ^ a := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ hp.pos
    rw [h1, h2, h3, Nat.choose_zero_right, one_mul] at hlucas
    have hdiv : p ^ a ∣ n / p := Nat.dvd_div_of_mul_dvd (by rw [← pow_succ']; exact hn)
    have hih := ih (n / p) hdiv
    rw [Nat.div_div_eq_div_mul, ← pow_succ'] at hih
    exact hlucas.trans hih

/-- Any divisor coprime to this binomial coefficient is saved in full. -/
private lemma saving {n j d : ℕ} (hn : 0 < n) (hj : 1 < j) (hj' : j ≤ n/2)
    (hd : d ∣ n) (hc : Nat.Coprime d (n.choose j)) : f n * d ≤ n := by
  refine (Nat.mul_le_mul_right d (f_le n j hj hj')).trans (Nat.le_of_dvd hn ?_)
  rw [mul_comm]
  exact (hc.of_dvd_right (Nat.gcd_dvd_right n _)).mul_dvd_of_dvd_of_dvd hd
    (Nat.gcd_dvd_left _ _)

/-- A large component suffices, even if it is the entire number. -/
private lemma large {n d p : ℕ} (hn : 1 < n) (hcomp : ¬ n.Prime)
    (hm : p ∈ n.primeFactors) (hd : d^2 ≤ p ^ n.factorization p) : f n * d ≤ n := by
  obtain ⟨hp, hpn, hn0⟩ := Nat.mem_primeFactors.mp hm
  let a := n.factorization p
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpn
  have hv : 1 < p^a := Nat.one_lt_pow (by omega) hp.one_lt
  by_cases eq : n = p^a
  · have ha2 : 2 ≤ a := by
      by_contra! h
      rw [show a = 1 by omega, pow_one] at eq
      exact hcomp (eq.symm ▸ hp)
    have hsq : p^2 ≤ p^a := Nat.pow_le_pow_right hp.pos ha2
    change d^2 ≤ p^a at hd
    rw [eq, erdos_700.variants.prime_pow p a hp ha2]
    nlinarith [sq_nonneg ((p : ℤ) - d)]
  have dv : p^a ∣ n := Nat.ordProj_dvd n p
  have half : p^a ≤ n/2 := by
    obtain ⟨w, hw⟩ := dv
    have hw2 : 2 ≤ w := by
      by_contra! h
      interval_cases w <;> simp_all
    have := Nat.mul_le_mul_left (p^a) hw2
    omega
  have no : ¬ p ∣ n.choose (p^a) := by
    intro hh
    apply Nat.not_dvd_ordCompl hp hn0
    exact Nat.dvd_of_mod_eq_zero
      (Eq.trans (show (n / p^a) % p = n.choose (p^a) % p from (choose_prime_pow_modEq hp a n dv).symm) (Nat.mod_eq_zero_of_dvd hh))
  exact (Nat.mul_le_mul_left _ (show d ≤ p^a from (Nat.le_self_pow (by decide : 2 ≠ 0) d).trans hd)).trans
    (saving (by omega) hv half dv (((hp.coprime_iff_not_dvd).mpr no).pow_left a))

/-- A common carry-free split saves at least the product of the selected primes. -/
private lemma simultaneous {n j L k : ℕ} (hn : 1 < n) (hj : 1 < j) (hj' : j ≤ n/2)
    (s : Finset ℕ) (hs : s ⊆ n.primeFactors) (hcard : s.card = 2*k)
    (hsize : ∀ p ∈ s, L ≤ p^2)
    (hc : ∀ p ∈ s, ∀ i ∈ Ico 1 (Nat.log p n + 1),
      j % p^i + (n-j) % p^i < p^i) : f n * L^k ≤ n := by
  have hd : (∏ p ∈ s, p) ∣ n :=
    (prod_dvd_prod_of_subset _ _ id hs).trans (Nat.prod_primeFactors_dvd n)
  have hc' : Nat.Coprime (∏ p ∈ s, p) (n.choose j) := by
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    have prime := (Nat.mem_primeFactors.mp (hs hp)).1
    apply prime.coprime_iff_not_dvd.mpr
    intro h
    have le := (prime.dvd_iff_one_le_factorization
      (Nat.choose_ne_zero (show j ≤ n by omega))).mp h
    rw [Nat.factorization_choose prime (by omega) (Nat.lt_succ_self _)] at le
    obtain ⟨i, hi⟩ := card_pos.mp le
    exact (hc p hp i (mem_filter.mp hi).1).not_ge (mem_filter.mp hi).2
  have sqle : (L^k)^2 ≤ (∏ p ∈ s, p)^2 := by
    rw [← pow_mul, mul_comm k, ← hcard, ← prod_const, ← prod_pow]
    exact prod_le_prod' hsize
  have le : L^k ≤ ∏ p ∈ s, p :=
    le_of_not_gt fun h => sqle.not_gt (Nat.pow_lt_pow_left h (by decide))
  exact (Nat.mul_le_mul_left _ le).trans (saving (by omega) hj hj' hd hc')

/-- Elementary growth comparison, independent of prime factors. -/
def H1 : Prop := ∀ k : ℕ, ∃ N : ℕ, ∀ L r : ℕ, N ≤ L → r^2 ≤ 4*L →
    (L^(2*k))^r < 2^L

/-- Only the many-base regime remains. Find one index, with the bases free to vary.
The final line says that addition of the two parts has no carries in any selected base. -/
def H2 : Prop := ∀ k : ℕ, ∃ N : ℕ, ∀ n : ℕ, 1 < n → ¬ n.Prime → N ≤ Nat.log 2 n →
    (∀ p ∈ n.primeFactors, p ^ n.factorization p < Nat.log 2 n ^ (2*k)) →
    4 * Nat.log 2 n < n.primeFactors.card ^ 2 →
    ∃ j : ℕ, 1 < j ∧ j ≤ n/2 ∧ ∃ s : Finset ℕ, s ⊆ n.primeFactors ∧ s.card = 2*k ∧
      (∀ p ∈ s, Nat.log 2 n ≤ p^2) ∧
      ∀ p ∈ s, ∀ i ∈ Ico 1 (Nat.log p n + 1), j % p^i + (n-j) % p^i < p^i

theorem main : H1 → H2 → OMA.R_Erdos700_erdos_700_parts_iii_R2.H2 := by
  intro growth digits k
  obtain ⟨A, hA⟩ := growth k
  obtain ⟨B, hB⟩ := digits k
  let M := max A B + 1
  refine ⟨M^k, ?_⟩
  intro n hcomp hn
  let L := Nat.log 2 n
  by_cases h : L < M
  · have h4 : 4 ≤ n := by
      by_contra! hl
      interval_cases n <;> norm_num at *
    have le : f n ≤ n := (f_le n 2 (by decide) (by omega)).trans
      (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left _ _))
    rw [mul_comm (M^k)]
    exact Nat.mul_le_mul le (Nat.pow_le_pow_left h.le _)
  have mpos : 0 < M := Nat.succ_pos _
  refine le_trans (b := n) ?_ (Nat.le_mul_of_pos_left _ (pow_pos mpos _))
  by_cases small : ∀ p ∈ n.primeFactors, p ^ n.factorization p < L ^ (2*k)
  · have many : 4 * L < n.primeFactors.card ^ 2 := by
      by_contra! few
      have bound : n ≤ (L^(2*k))^n.primeFactors.card := by
        calc
          n = ∏ p ∈ n.primeFactors, p ^ n.factorization p :=
            Nat.prod_primeFactors_pow_factorization (by omega)
          _ ≤ ∏ _p ∈ n.primeFactors, L^(2*k) := prod_le_prod' fun p hp => (small p hp).le
          _ = _ := prod_const _
      have hAL : A ≤ L := by unfold M at h; omega
      exact (bound.trans_lt (hA L _ hAL few)).not_ge (Nat.pow_log_le_self _ (by omega))
    obtain ⟨j,hj,hj',s,hs,hcard,hsize,hc⟩ :=
      hB n hn hcomp (show B ≤ L by unfold M at h; omega) small many
    exact simultaneous hn hj hj' s hs hcard hsize hc
  · push Not at small
    obtain ⟨p,hp,hlarge⟩ := small
    exact large hn hcomp hp (by rw [← pow_mul, mul_comm k]; exact hlarge)

end OMA.R_Erdos700_erdos_700_parts_iii_R2_H2_R1
