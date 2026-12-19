import OMAReductions.R_oeis_a352189_R1
import Mathlib

/-!
# Inversions and the prime divisors of prefix products

Credit: @Falcury
Source: https://oeis.org/A352189 and https://oeis.org/A352187

Separate an upper bound on the number of earlier values larger than a
composite from an obstruction to covering every small prime by the
divisors of a prefix. A prime after the seeds also divides its predecessor.
That saves one index, which matters at the initial boundary m = 4.
-/

namespace OMA.R_oeis_a352189_R1_H2_R2

open OMA.S_oeis_a352189 Finset

/-- At most one quarter of a composite value in earlier larger terms. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, Greedy a → ∀ i, 1 < a i → ¬(a i).Prime →
    4 * #{k ∈ range i | a i < a k} ≤ a i

/-- For composite t the first ⌊5t/4⌋ − 2 terms cannot together cover all primes below t. -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, Greedy a → ∀ t : ℕ, 4 ≤ t → ¬ t.Prime →
    ¬ ((∏ p ∈ (range t).filter Nat.Prime, p) ∣ (∏ k ∈ range (5*t/4 - 2), a k))

lemma term_pos {a : ℕ → ℕ} (g : Greedy a) (i : ℕ) : 0 < a i := by
  match i with
  | 0 => simp [g.1]
  | 1 => simp [g.2.1]
  | n+2 => exact (g.2.2 n).1.1.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ebe85fe0a757731705957084d5dfae1be0f1c563/proofs/oeis-a352189.R1.H1.lean#L78-L252 (via LTS Wiki)
-- Reuse the injectivity and prime occurrence argument with preferred expanded.

namespace GreedyFactors

variable {a : ℕ → ℕ} (g : Greedy a)

include g in
private lemma unused {i j : ℕ} (h : i < j) : a i ≠ a j := by
  cases j with
  | zero => omega
  | succ j =>
    cases j with
    | zero =>
      have hi : i = 0 := by omega
      simp [hi, g.1, g.2.1]
    | succ n => exact (g.2.2 n).1.1.2.1 i h

include g in
private lemma inj : Function.Injective a := by
  intro i j e
  rcases lt_trichotomy i j with h | h | h
  · exact ((unused g h) e).elim
  · exact h
  · exact ((unused g h) e.symm).elim

private lemma eligiblePrime {n m : ℕ} (hm : Eligible a n m) :
    ∃ q : ℕ, q.Prime ∧ q ∣ m ∧ q ∣ a (n+1) := by
  obtain ⟨q,hq,hd⟩ := Nat.exists_prime_and_dvd (ne_of_gt hm.2.2)
  exact ⟨q,hq,hd.trans (Nat.gcd_dvd_left _ _),hd.trans (Nat.gcd_dvd_right _ _)⟩

private lemma fresh_candidate {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (fresh : ∀ i < n+2, ¬ p ∣ a i) (hlast : q ∣ a (n+1)) :
    Eligible a n (p*q) := by
  refine ⟨Nat.mul_pos hp.pos hq.pos, fun i hi he => fresh i hi (he ▸ dvd_mul_right p q), ?_⟩
  exact hq.one_lt.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left _ (Nat.mul_pos hp.pos hq.pos))
    (Nat.dvd_gcd (dvd_mul_left q p) hlast))

private lemma fresh_preferred {p q n : ℕ} (hp : p.Prime) (hq : q.Prime)
    (fresh : ∀ i < n+2, ¬ p ∣ a i) (hlast : q ∣ a (n+1))
    (hc : (∃ u, Eligible a n u ∧ u.Coprime (a n)) → q.Coprime (a n)) :
    Eligible a n (p*q) ∧ ((∃ u, Eligible a n u ∧ u.Coprime (a n)) → (p*q).Coprime (a n)) :=
  ⟨fresh_candidate hp hq fresh hlast,
    fun h => (hp.coprime_iff_not_dvd.mpr (fresh n (by omega))).mul_left (hc h)⟩

include g in
/-- A prime's first occurrence as a divisor forces it to be the next term.
Any smaller prime must already have divided an earlier term. -/
private lemma first {p n : ℕ} (hp : p.Prime) (hd : p ∣ a (n+2))
    (fresh : ∀ i < n+2, ¬ p ∣ a i) :
    a (n+3) = p ∧ ∀ r, r.Prime → r < p → ∃ i < n+2, r ∣ a i := by
  have hg : IsLeast {m | Eligible a n m ∧
        ((∃ u, Eligible a n u ∧ u.Coprime (a n)) → m.Coprime (a n))} (a (n+2)) := g.2.2 n
  obtain ⟨q,hq,hqm,hql⟩ := eligiblePrime hg.1.1
  have hpc : p.Coprime q := hp.coprime_iff_not_dvd.mpr
    fun h => fresh (n+1) (by omega) (h.trans hql)
  have cop (h : ∃ m, Eligible a n m ∧ m.Coprime (a n)) : q.Coprime (a n) :=
    (hg.1.2 h).coprime_dvd_left hqm
  have eq : a (n+2) = p*q := le_antisymm
    (hg.2 (fresh_preferred hp hq fresh hql cop))
    (Nat.le_of_dvd hg.1.1.1 (hpc.mul_dvd_of_dvd_of_dvd hd hqm))
  constructor
  · have pp : Eligible a (n+1) p := by
      refine ⟨hp.pos, ?_, ?_⟩
      · intro i hi he
        by_cases heq : i = n+2
        · subst i
          rw [eq] at he
          have := Nat.mul_lt_mul_of_pos_left hq.one_lt hp.pos
          omega
        · exact fresh i (by omega) (he ▸ dvd_refl p)
      · rw [Nat.gcd_eq_left hd]
        exact hp.one_lt
    have cp := hp.coprime_iff_not_dvd.mpr (fresh (n+1) (by omega))
    have hg' : IsLeast {m | Eligible a (n+1) m ∧
        ((∃ u, Eligible a (n+1) u ∧ u.Coprime (a (n+1))) → m.Coprime (a (n+1)))} (a (n+3)) := g.2.2 (n+1)
    apply le_antisymm (hg'.2 ⟨pp,fun _ => cp⟩)
    have hEl : Eligible a (n+1) (a (n+3)) := hg'.1.1
    obtain ⟨r,hr,hrm,hrl⟩ := eligiblePrime hEl
    change r ∣ a (n+2) at hrl
    rw [eq] at hrl
    rcases hr.dvd_mul.mp hrl with hh | hh
    · have er := (Nat.dvd_prime hp).mp hh
      have : r = p := er.resolve_left hr.ne_one
      exact Nat.le_of_dvd hEl.1 (this ▸ hrm)
    · have er := (Nat.dvd_prime hq).mp hh
      have : r = q := er.resolve_left hr.ne_one
      have hcop := hg'.1.2 ⟨p,pp,cp⟩
      exact ((hq.coprime_iff_not_dvd.mp (hcop.coprime_dvd_left (this ▸ hrm))) hql).elim
  · intro r hr hrp
    by_contra! hn
    have hle := hg.2 (fresh_preferred hr hq hn hql cop)
    rw [eq] at hle
    exact (not_le_of_gt (Nat.mul_lt_mul_of_pos_right hrp hq.pos)) hle

include g in
private lemma occurs_before {p j : ℕ} (hp : p.Prime) (hd : p ∣ a j) :
    ∃ i ≤ j+1, a i = p := by
  let h : ∃ i, p ∣ a i := ⟨j,hd⟩
  have hs := Nat.find_spec h
  have hmin := Nat.find_min' h hd
  have ff (k : ℕ) (hk : k < Nat.find h) : ¬p ∣ a k := Nat.find_min h hk
  generalize Nat.find h = k at hs hmin ff
  cases k with
  | zero => exact (hp.not_dvd_one (g.1 ▸ hs)).elim
  | succ k =>
    cases k with
    | zero =>
      rw [g.2.1] at hs
      exact ⟨1,by omega, g.2.1.trans (((Nat.dvd_prime Nat.prime_two).mp hs).resolve_left hp.ne_one).symm⟩
    | succ k =>
      exact ⟨k+3,by omega,(first g hp hs ff).1⟩

include g in
private lemma every (p : ℕ) (hp : p.Prime) : ∃ i, a i = p := by
  by_contra! habs
  have nodvd (i : ℕ) : ¬p ∣ a i := fun hd => by
    obtain ⟨j,_,hj⟩ := occurs_before g hp hd
    exact habs j hj
  have small_factor {n} {q : ℕ} (hq : q.Prime) (hd : q ∣ a (n+1)) : q < p := by
    by_contra! hn
    rcases hn.eq_or_lt with he | hlt
    · exact nodvd (n+1) (he ▸ hd)
    · let h : ∃ k, q ∣ a k := ⟨n+1,hd⟩
      have hs := Nat.find_spec h
      have ff (k : ℕ) (hk : k < Nat.find h) : ¬q ∣ a k := Nat.find_min h hk
      generalize Nat.find h = k at hs ff
      cases k with
      | zero => exact (hq.not_dvd_one (g.1 ▸ hs)).elim
      | succ k =>
        cases k with
        | zero =>
          rw [g.2.1] at hs
          have := ((Nat.dvd_prime Nat.prime_two).mp hs).resolve_left hq.ne_one
          have := hp.two_le
          omega
        | succ k =>
          obtain ⟨i,_,hi⟩ := (first g hq hs ff).2 p hp hlt
          exact nodvd i hi
  have bounded (n : ℕ) : a (n+2) ≤ p*p := by
    have hg : IsLeast {m | Eligible a n m ∧
        ((∃ u, Eligible a n u ∧ u.Coprime (a n)) → m.Coprime (a n))} (a (n+2)) := g.2.2 n
    obtain ⟨q,hq,hd,hl⟩ := eligiblePrime hg.1.1
    have cp (h : ∃ m, Eligible a n m ∧ m.Coprime (a n)) : q.Coprime (a n) :=
      (hg.1.2 h).coprime_dvd_left hd
    exact (hg.2 (fresh_preferred hp hq (fun i _ => nodvd i) hl cp)).trans
      (Nat.mul_le_mul_left p (small_factor hq hl).le)
  let f : Fin (p*p+2) → Fin (p*p+1) := fun i => ⟨a (i.val+2), Nat.lt_succ_of_le (bounded i)⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Fin.ext
    have hh := inj g (congrArg Fin.val h)
    omega
  have hc := Fintype.card_le_of_injective f hf
  simp at hc

end GreedyFactors

open GreedyFactors

/-- Counting earlier values in [1,a i) bounds the index without a
surjectivity assumption. -/
lemma rank_bound {a : ℕ → ℕ} (g : Greedy a) (i : ℕ) :
    i ≤ a i - 1 + #{k ∈ range i | a i < a k} := by
  let L := (range i).filter fun k => ¬a i < a k
  have hL : L.card ≤ (Ico 1 (a i)).card := by
    refine card_le_card_of_injOn a ?_ (inj g).injOn
    intro k hk
    obtain ⟨hl,hu⟩ := mem_filter.mp hk
    have ne := unused g (mem_range.mp hl)
    exact mem_Ico.mpr ⟨term_pos g k, by omega⟩
  rw [Nat.card_Ico] at hL
  have split := card_filter_add_card_filter_not (s := range i) (fun k => a i < a k)
  rw [card_range] at split
  unfold L at hL
  omega

lemma earlier_factor {a : ℕ → ℕ} (g : Greedy a) {p j K : ℕ} (hp : p.Prime)
    (hj : a j = p) (hK : 2 ≤ K) (hjK : j ≤ K) :
    p ∣ ∏ k ∈ range K, a k := by
  cases j with
  | zero => exact (hp.ne_one (hj.symm.trans g.1)).elim
  | succ j =>
    cases j with
    | zero =>
      rw [← hj]
      exact dvd_prod_of_mem a (mem_range.mpr (by omega))
    | succ n =>
      have hd : 1 < (a (n+2)).gcd (a (n+1)) := (g.2.2 n).1.1.2.2
      rw [hj] at hd
      have eq := ((Nat.dvd_prime hp).mp (Nat.gcd_dvd_left p (a (n+1)))).resolve_left
        (ne_of_gt hd)
      have hdvd : p ∣ a (n+1) := eq ▸ Nat.gcd_dvd_right p (a (n+1))
      exact hdvd.trans (dvd_prod_of_mem a (mem_range.mpr (by omega)))

theorem main : H1 → H2 → OMA.R_oeis_a352189_R1.H2 := by
  intro inversions missing a g m i hm hc hi
  have hm4 : 4 ≤ m := by
    by_contra! h
    interval_cases m <;> exact hc (by decide)
  have excess := inversions a g i (hi ▸ hm) (hi ▸ hc)
  have rank := rank_bound g i
  rw [hi] at excess rank
  let K := 5*m/4 - 2
  have hK : 2 ≤ K := by unfold K; omega
  have hik : i ≤ K+1 := by unfold K; omega
  by_contra! none
  let A := ∏ k ∈ range K, a k
  have hA : A ≠ 0 := (prod_pos (fun k _ => term_pos g k)).ne'
  apply missing a g m hm4 hc
  have sub : (range m).filter Nat.Prime ⊆ A.primeFactors := by
    intro p hp
    obtain ⟨hlt,hpr⟩ := mem_filter.mp hp
    have lt := mem_range.mp hlt
    obtain ⟨j,hj⟩ := every g p hpr
    have hji : j ≠ i := fun e => lt.ne (hj.symm.trans (e ▸ hi))
    have hjle := none p j hpr lt hj
    exact Nat.mem_primeFactors.mpr ⟨hpr, earlier_factor g hpr hj hK (by omega), hA⟩
  exact (prod_dvd_prod_of_subset _ _ _ sub).trans (Nat.prod_primeFactors_dvd A)

end OMA.R_oeis_a352189_R1_H2_R2
