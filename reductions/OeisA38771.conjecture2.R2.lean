import FormalConjectures.OEIS.«38771»

/- A fourth moment criterion for semiprime shifts of primorials.

Let p be the next prime after the factors of Q. In the interval
[Q+p²,Q+p³), compare counts in the p-1 nonzero classes modulo p.
A large enough total and a small enough fourth moment of the deficits
give more than (p-1)/20 primes in EVERY nonzero class. The class of Q
gives composite shifts directly. No upper estimate for prime pairs is
needed. The two estimates below are hypotheses.
-/
namespace OMA.R_OeisA38771_conjecture2_R2

open Finset

/-- Primes in a short interval at the primorial. -/
def H1 : Prop := ∀ n : ℕ,
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let S := (Ico (p^2) (p^3)).filter fun c => (Q+c).Prime
  4*(p-1)^2 < 5*S.card

/-- One-sided fourth moment, with counts scaled by the number of reduced
classes. Natural subtraction retains only the shortfall from the mean. -/
def H2 : Prop := ∀ n : ℕ,
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let S := (Ico (p^2) (p^3)).filter fun c => (Q+c).Prime
  256 * (∑ b ∈ Ico 1 p, (S.card - (p-1)*(S.filter fun c => (Q+c)%p=b).card)^4)
    ≤ 81*(p-1)^8

lemma class_lower_bound (p Q : ℕ) (S : Finset ℕ)
    (many : 4*(p-1)^2 < 5*S.card)
    (moment : 256 * (∑ b ∈ Ico 1 p,
      (S.card - (p-1)*(S.filter fun c => (Q+c)%p=b).card)^4) ≤ 81*(p-1)^8)
    {b : ℕ} (hb : b ∈ Ico 1 p) :
    p-1 < 20*(S.filter fun c => (Q+c)%p=b).card := by
  let count := fun r => (S.filter fun c => (Q+c)%p=r).card
  let loss := fun r => S.card - (p-1)*count r
  have single : loss b ^ 4 ≤ ∑ r ∈ Ico 1 p, loss r ^ 4 :=
    single_le_sum (f := fun r => loss r ^ 4) (fun _ _ => Nat.zero_le _) hb
  have scaled : (4*loss b)^4 ≤ (3*(p-1)^2)^4 := by
    calc
      _ = 256 * loss b ^ 4 := by ring
      _ ≤ 256 * ∑ r ∈ Ico 1 p, loss r ^ 4 := Nat.mul_le_mul_left _ single
      _ ≤ 81*(p-1)^8 := moment
      _ = _ := by ring
  have short : 4*loss b ≤ 3*(p-1)^2 := by
    by_contra! h
    exact (Nat.pow_lt_pow_left h (by decide : 4 ≠ 0)).not_ge scaled
  change p-1 < 20*count b
  by_contra! h
  have bad : 20*((p-1)*count b) ≤ (p-1)^2 := by
    rw [sq,← mul_assoc,mul_comm 20, mul_assoc]
    exact Nat.mul_le_mul_left _ h
  unfold loss at short
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/reductions/OeisA38771.conjecture2.R1.H2.R1.lean#L19-L34 (via LTS Wiki)
lemma rough_shift {n c q : ℕ} (hc0 : 0<c) (hq : q.Prime) (hd : q ∣ c)
    (hs : ((∏ i ∈ Finset.range n, Nat.nth Nat.Prime i)+c).Prime) :
    Nat.nth Nat.Prime n ≤ q := by
  let Q := ∏ i ∈ Finset.range n, Nat.nth Nat.Prime i
  have hQ : 0 < Q := Finset.prod_pos fun i _ => (Nat.prime_nth_prime i).pos
  change (Q+c).Prime at hs
  by_contra! h
  obtain ⟨j,hj⟩ := Nat.subset_range_nth (p := Nat.Prime) hq
  have hjn : j < n := (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mp (hj.symm ▸ h)
  have hqQ : q ∣ Q := hj ▸ Finset.dvd_prod_of_mem (Nat.nth Nat.Prime)
    (Finset.mem_range.mpr hjn)
  have hdiv := dvd_add hqQ hd
  have eq := (Nat.dvd_prime hs).mp hdiv
  have hq1 := hq.one_lt
  have hle := Nat.le_of_dvd hQ hqQ
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/reductions/OeisA38771.conjecture2.R1.H2.R1.lean#L36-L57 (via LTS Wiki)
lemma semiprime_of_rough {c p : ℕ} (hc : 1<c) (hcomp : ¬ c.Prime) (hlt : c < p^3)
    (hr : ∀ q, q.Prime → q ∣ c → p ≤ q) : c.IsSemiprime := by
  let r := c.minFac
  have hrp : r.Prime := Nat.minFac_prime (by omega)
  obtain ⟨d,hd⟩ := Nat.minFac_dvd c
  change c=r*d at hd
  have hrd : r ∣ c := ⟨d,hd⟩
  have hdd : d ∣ c := hd ▸ dvd_mul_left d r
  have hpr := hr r hrp hrd
  have hd2 : 1 < d := by
    by_contra! h
    interval_cases d <;> simp_all
  have hpD : d.Prime := by
    by_contra hnd
    have hs := Nat.minFac_prime (show d ≠ 1 by omega)
    have hps := hr _ hs (dvd_trans (Nat.minFac_dvd d) hdd)
    have hs2 := Nat.minFac_sq_le_self (by omega : 0 < d) hnd
    have low : p^3 ≤ r*d := by
      calc p^3 = p * p^2 := by ring
           _ ≤ r*d := Nat.mul_le_mul hpr ((Nat.pow_le_pow_left hps 2).trans hs2)
    omega
  exact hd ▸ hrp.mul_isAlmostPrime_two hpD

lemma below_cube {n c : ℕ} (hc : 1 < c) (hcomp : ¬ c.Prime)
    (h : ((∏ i ∈ range n, Nat.nth Nat.Prime i)+c).Prime)
    (hu : c < (Nat.nth Nat.Prime n)^3) : (OeisA38771.a n).IsSemiprime := by
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let D : Set ℕ := {x | (1<x ∧ ¬ x.Prime) ∧ (Q+x).Prime}
  have hm : c ∈ D := ⟨⟨hc,hcomp⟩,h⟩
  have hd := Nat.sInf_mem (show D.Nonempty from ⟨c,hm⟩)
  change (sInf D).IsSemiprime
  exact semiprime_of_rough hd.1.1 hd.1.2 (lt_of_le_of_lt (Nat.sInf_le hm) hu)
    (fun q hq hdiv => rough_shift (lt_trans Nat.zero_lt_one hd.1.1) hq hdiv hd.2)

theorem main : H1 → H2 → type_of% @OeisA38771.conjecture2 := by
  intro many moment n
  let p := Nat.nth Nat.Prime n
  let Q := ∏ i ∈ range n, Nat.nth Nat.Prime i
  let S := (Ico (p^2) (p^3)).filter fun c => (Q+c).Prime
  have hp : p.Prime := Nat.prime_nth_prime n
  have hcop : p.Coprime Q := by
    refine Nat.Coprime.prod_right fun i hi => hp.coprime_iff_not_dvd.mpr ?_
    have smaller : Nat.nth Nat.Prime i < p :=
      (Nat.nth_lt_nth Nat.infinite_setOfPred_prime).mpr (mem_range.mp hi)
    exact Nat.not_dvd_of_pos_of_lt (Nat.prime_nth_prime i).pos smaller
  have res : Q%p ∈ Ico 1 p := by
    have ne := hp.coprime_iff_not_dvd.mp hcop
    exact mem_Ico.mpr ⟨by omega,Nat.mod_lt _ hp.pos⟩
  have count := class_lower_bound p Q S (many n) (moment n) res
  obtain ⟨c,hc⟩ := card_pos.mp (show 0 < (S.filter fun c => (Q+c)%p=Q%p).card by omega)
  obtain ⟨inS,eq⟩ := mem_filter.mp hc
  obtain ⟨bounds,prime⟩ := mem_filter.mp inS
  obtain ⟨lo,hi⟩ := mem_Ico.mp bounds
  have hd : p ∣ c := by
    have he : Q ≡ Q+c [MOD p] := eq.symm
    simpa using (Nat.modEq_iff_dvd' (Nat.le_add_right Q c)).mp he
  have two := hp.two_le
  have lt : p < c := by nlinarith
  exact below_cube (n := n) (by omega : 1 < c) (Nat.not_prime_of_dvd_of_lt hd two lt) prime hi

end OMA.R_OeisA38771_conjecture2_R2
