import OMAReductions.R_oeis_a236552_R1

-- Reduction oeis-a236552.R1.H2.R1 of step oeis-a236552.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a236552_R1_H2_R1

open Finset Nat

/-- Lower sieve at exponent 6/13. The count includes composites. -/
def H1 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let A := (Ico 1 n).filter fun k =>
      (6*k-1).Prime ∧ (6*k+1).Prime ∧ (6*k+5).Prime
    let R := A.filter fun k =>
      let y := nth Nat.Prime (n-k-1) + 6
      y^6 < y.minFac^13
    7*A.card ≤ 3*(Nat.log 2 (n+1) + 3)*R.card

/-- Upper bound for balanced prime pairs. Index the shifted prime by its rank.
Quantification over finite sets avoids any cutoff on the factors. -/
def H2 : Prop :=
  ∀ n : ℕ, 3000 < n →
    let A := (Ico 1 n).filter fun k =>
      (6*k-1).Prime ∧ (6*k+1).Prime ∧ (6*k+5).Prime
    ∀ B : Finset (ℕ × ℕ), (∀ x ∈ B,
      x.1.Prime ∧ x.2.Prime ∧ x.1 ≤ x.2 ∧ x.2^6 < x.1^7 ∧
      (x.1*x.2-6).Prime ∧ n - primeCounting (x.1*x.2-6) ∈ A) →
      (Nat.log 2 (n+1) + 3)*B.card ≤ 2*A.card

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4c8e7807980b40dd7ca201bd118e7d4ae0346690/proofs/mo-376217.lean#L8-L12 (via LTS Wiki)
private lemma primeCounting_nth_prime (N : ℕ) :
    primeCounting (nth Nat.Prime N) = N + 1 := by
  rw [primeCounting_eq_primeCounting'_succ, primeCounting',
    count_succ, ← primeCounting', primeCounting'_nth_eq,
    if_pos (prime_nth_prime N)]

/-- A composite surviving the sieve has two prime factors, including multiplicity. -/
theorem balanced {y : ℕ} (hy : 2 ≤ y) (np : ¬ y.Prime) (surv : y^6 < y.minFac^13) :
    let q := y.minFac
    let r := y / q
    q.Prime ∧ r.Prime ∧ q ≤ r ∧ r^6 < q^7 ∧ q*r = y := by
  let q := y.minFac
  let r := y / q
  have pq : q.Prime := minFac_prime (by omega)
  have qr : q ≤ r := minFac_le_div (by omega) np
  have eq : q*r = y := Nat.mul_div_cancel' (minFac_dvd y)
  have bal : r^6 < q^7 := by
    apply lt_of_mul_lt_mul_left _ (Nat.zero_le (q^6))
    rw [← mul_pow,eq,← pow_add]
    exact surv
  refine ⟨pq, ?_, qr, bal, eq⟩
  have rp : 2 ≤ r := pq.two_le.trans qr
  by_contra h
  have small : q ≤ r.minFac := minFac_le_of_dvd
    (minFac_prime (by omega : r ≠ 1)).two_le ((minFac_dvd r).trans ⟨q,by rw [mul_comm,eq]⟩)
  have rs : q^2 ≤ r := le_trans (Nat.pow_le_pow_left small 2) (minFac_sq_le_self (by omega) h)
  apply (not_le_of_gt bal)
  calc
    q^7 ≤ q^(2*6) := pow_le_pow_right₀ pq.one_lt.le (by decide)
    _ = (q^2)^6 := pow_mul q 2 6
    _ ≤ r^6 := Nat.pow_le_pow_left rs 6

/-- The two estimates give a lower bound for the full representation count. -/
theorem many (lo : H1) (hi : H2) (n : ℕ) (hn : 3000 < n) :
    let A := (Ico 1 n).filter fun k =>
      (6*k-1).Prime ∧ (6*k+1).Prime ∧ (6*k+5).Prime
    let W := A.filter fun k => (nth Nat.Prime (n-k-1) + 6).Prime
    A.card ≤ 3*(Nat.log 2 (n+1) + 3)*W.card := by
  let A := (Ico 1 n).filter fun k =>
    (6*k-1).Prime ∧ (6*k+1).Prime ∧ (6*k+5).Prime
  let y (k : ℕ) := nth Nat.Prime (n-k-1) + 6
  let R := A.filter fun k => (y k)^6 < (y k).minFac^13
  let W := A.filter fun k => (y k).Prime
  let C := R.filter fun k => ¬ (y k).Prime
  let f (k : ℕ) := ((y k).minFac, y k / (y k).minFac)
  let L := Nat.log 2 (n+1) + 3
  have split (k : ℕ) (hk : k ∈ C) :
      (f k).1.Prime ∧ (f k).2.Prime ∧ (f k).1 ≤ (f k).2 ∧
        (f k).2^6 < (f k).1^7 ∧ (f k).1*(f k).2 = y k := by
    obtain ⟨hr,np⟩ := mem_filter.mp hk
    exact balanced (by unfold y; omega) np (mem_filter.mp hr).2
  have mem (k : ℕ) (hk : k ∈ C) : k ∈ A :=
    (mem_filter.mp (mem_filter.mp hk).1).1
  have recover (k : ℕ) (hk : k ∈ C) :
      n - primeCounting ((f k).1*(f k).2-6) = k := by
    have kn := (mem_Ico.mp (mem_filter.mp (mem k hk)).1).2
    rw [(split k hk).2.2.2.2]
    unfold y
    rw [Nat.add_sub_cancel,primeCounting_nth_prime]
    omega
  have inj : Set.InjOn f ↑C := by
    intro i hi j hj e
    have a := recover i hi
    rw [e,recover j hj] at a
    exact a.symm
  have upper : L*(C.image f).card ≤ 2*A.card := by
    apply hi n hn
    intro x hx
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
    obtain ⟨p,q,o,b,e⟩ := split k hk
    refine ⟨p,q,o,b,?_,by rw [recover k hk]; exact mem k hk⟩
    rw [e]
    unfold y
    rw [Nat.add_sub_cancel]
    exact prime_nth_prime _
  rw [Finset.card_image_of_injOn inj] at upper
  have cover : R ⊆ W ∪ C := by
    intro k hk
    by_cases h : (y k).Prime
    · exact mem_union_left _ (mem_filter.mpr ⟨(mem_filter.mp hk).1,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hk,h⟩)
  have size := (Finset.card_le_card cover).trans (Finset.card_union_le W C)
  have lower : 7*A.card ≤ 3*L*R.card := lo n hn
  change A.card ≤ 3*L*W.card
  nlinarith only [lower,upper,Nat.mul_le_mul_left L size]

theorem main : H1 → H2 → OMA.R_oeis_a236552_R1.H2 := by
  intro lo hi n hn
  let A := (Ico 1 n).filter fun k =>
    (6*k-1).Prime ∧ (6*k+1).Prime ∧ (6*k+5).Prime
  let W := A.filter fun k => (nth Nat.Prime (n-k-1) + 6).Prime
  have ha : 1 ∈ A := mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,by omega⟩,by decide⟩
  have bound : A.card ≤ 3*(Nat.log 2 (n+1) + 3)*W.card := many lo hi n hn
  have pos := card_pos.mpr (show A.Nonempty from ⟨1,ha⟩)
  have wp : 0 < W.card := by
    by_contra! h
    rw [show W.card = 0 by omega,mul_zero] at bound
    omega
  obtain ⟨k,hk⟩ := card_pos.mp wp
  obtain ⟨hk,prime⟩ := mem_filter.mp hk
  obtain ⟨h,p,q,r⟩ := mem_filter.mp hk
  exact ⟨k,(mem_Ico.mp h).1,(mem_Ico.mp h).2,p,q,r,prime⟩

end OMA.R_oeis_a236552_R1_H2_R1
