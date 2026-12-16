import OMAReductions.R_oeis_a063790_R1_H2_R1

/-!
# Twin-prime gaps in prime rank

Read the primes in order, marking each prime which starts a twin pair.
At every index i strictly after a mark and at or before another mark in
the prefix, record the distance to the last strictly earlier mark.
Ignore incomplete runs at both ends. This statistic is meaningful even
for a word with only finitely many marks.

For *any* collection of disjoint skipped intervals bracketed by marks,
the sum of the fifth powers of their lengths is at most five times the
sum of the fourth powers of these distances. In particular a gap spanning
several square windows pays for all of them simultaneously.
-/

-- Credit: @Falcury
namespace OMA.R_oeis_a063790_R1_H2_R1_H2_R1

open Finset

lemma step_five (n : ℕ) : (n+1)^5 ≤ n^5 + 5*(n+1)^4 := by
  nlinarith only [show 0 ≤ n^3 by omega, show 0 ≤ n^2 by omega, Nat.zero_le n]

lemma interval_charge (f : ℕ → Prop) [DecidablePred f] (J l r : ℕ)
    (hl : ∃ a ≤ l, f a) (hr : ∃ b ∈ Ico r J, f b)
    (free : ∀ u ∈ Ioo l r, ¬ f u) :
    let A := fun i : ℕ => if (∃ h ∈ range (i+1), f h) ∧ (∃ h ∈ Ico (i+1) J, f h)
      then ((range (i+1)).filter fun h => ∀ u ∈ Ioc h i, ¬ f u).card else 0
    (r-l)^5 ≤ 5 * ∑ i ∈ Ico l r, (A i)^4 := by
  intro A
  obtain ⟨a,hal,ha⟩ := hl
  obtain ⟨b,hb,hfb⟩ := hr
  rw [mem_Ico] at hb
  have lower (i : ℕ) (hi : i ∈ Ico l r) : i + 1 - l ≤ A i := by
    obtain ⟨li,ir⟩ := mem_Ico.mp hi
    have e : (∃ h ∈ range (i+1), f h) ∧ (∃ h ∈ Ico (i+1) J, f h) :=
      ⟨⟨a,mem_range.mpr (by omega),ha⟩,⟨b,mem_Ico.mpr (by omega),hfb⟩⟩
    unfold A
    rw [if_pos e, ← Nat.card_Ico]
    apply card_le_card
    intro h hh
    obtain ⟨lh,ih⟩ := mem_Ico.mp hh
    refine mem_filter.mpr ⟨mem_range.mpr ih,?_⟩
    intro u hu
    exact free u (mem_Ioo.mpr (by rw [mem_Ioc] at hu; omega))
  have telescope (t : ℕ) : t^5 ≤ 5 * ∑ i ∈ range t, (i+1)^4 := by
    induction t with
    | zero => simp
    | succ t ih =>
      rw [sum_range_succ, mul_add]
      exact (step_five t).trans (Nat.add_le_add_right ih _)
  rw [sum_Ico_eq_sum_range]
  refine (telescope _).trans (Nat.mul_le_mul_left _ (sum_le_sum ?_))
  intro i hi
  rw [mem_range] at hi
  have hh := lower (l+i) (mem_Ico.mpr (by omega))
  exact Nat.pow_le_pow_left (by omega) _

/-- The estimate adds over disjoint runs, even if several lie in the
same gap. The interval boundaries may come from any monotone counting
function, in particular the count of primes below successive squares. -/
theorem packing (f : ℕ → Prop) [DecidablePred f] (J : ℕ)
    (F : ℕ → ℕ) (mono : Monotone F) (s : Finset ℕ)
    (hl : ∀ n ∈ s, ∃ a ≤ F n, f a)
    (hr : ∀ n ∈ s, ∃ b ∈ Ico (F (n+1)) J, f b)
    (free : ∀ n ∈ s, ∀ u ∈ Ioo (F n) (F (n+1)), ¬ f u) :
    let A := fun i : ℕ => if (∃ h ∈ range (i+1), f h) ∧ (∃ h ∈ Ico (i+1) J, f h)
      then ((range (i+1)).filter fun h => ∀ u ∈ Ioc h i, ¬ f u).card else 0
    ∑ n ∈ s, (F (n+1) - F n)^5 ≤ 5 * ∑ i ∈ range J, (A i)^4 := by
  intro A
  let T (n : ℕ) := Ico (F n) (F (n+1))
  have hd : (s : Set ℕ).PairwiseDisjoint T := by
    intro m _ n _ ne
    apply disjoint_left.mpr
    intro i hi hj
    simp only [T, mem_Ico] at hi hj
    rcases lt_or_gt_of_ne ne with h|h
    · exact (not_lt.mpr ((mono (Nat.succ_le_of_lt h)).trans hj.1)) hi.2
    · exact (not_lt.mpr ((mono (Nat.succ_le_of_lt h)).trans hi.1)) hj.2
  have sub : s.biUnion T ⊆ range J := by
    intro i hi
    obtain ⟨n,hn,hin⟩ := mem_biUnion.mp hi
    obtain ⟨b,hb,_⟩ := hr n hn
    exact mem_range.mpr ((mem_Ico.mp hin).2.trans_le (mem_Ico.mp hb).1 |>.trans
      (mem_Ico.mp hb).2)
  calc
    _ ≤ ∑ n ∈ s, 5 * ∑ i ∈ T n, (A i)^4 :=
      sum_le_sum fun n hn => interval_charge f J _ _ (hl n hn) (hr n hn) (free n hn)
    _ = 5 * ∑ i ∈ s.biUnion T, (A i)^4 := by rw [← mul_sum, sum_biUnion hd]
    _ ≤ _ := Nat.mul_le_mul_left _ (sum_le_sum_of_subset sub)

/-- An ordinary prime count in a square interval. This involves no
conditions at distance two. The fifth power is compared with the
square of a prefix length, so the scale is about n^(4/5) up to logs. -/
def H1 : Prop :=
  ∀ n : ℕ, 20001 ≤ n →
    let F (k : ℕ) := Nat.count Nat.Prime (k^2)
    (F (n+2) + 20000000)^2 < (F (n+1) - F n)^5

/-- An aggregate estimate in the binary word of twin starts, independent
of the location of squares. A complete run of rank gap g contributes
1^4 + ... + g^4, and no incomplete run contributes. -/
def H2 : Prop :=
  ∀ J : ℕ,
    let f := fun u => (Nat.nth Nat.Prime u + 2).Prime
    let A := fun i : ℕ => if (∃ h ∈ range (i+1), f h) ∧ (∃ h ∈ Ico (i+1) J, f h)
      then ((range (i+1)).filter fun h => ∀ u ∈ Ioc h i, ¬ f u).card else 0
    5 * ∑ i ∈ range J, (A i)^4 ≤ (J + 20000000)^2

theorem main : H1 → H2 → OMA.R_oeis_a063790_R1_H2_R1.H2 := by
  intro density gaps a b large ab pa qa pb qb next
  by_contra! h
  let n := b.sqrt - 1
  have ha : 20000 ≤ a.sqrt := Nat.le_sqrt'.mpr (by norm_num; omega)
  have hn : 20001 ≤ n := by omega
  have left : a < n^2 := Nat.sqrt_lt'.mp (by omega)
  have right : (n+1)^2 ≤ b := Nat.le_sqrt'.mp (by omega)
  have last : b < (n+2)^2 := Nat.sqrt_lt'.mp (by omega)
  let F (k : ℕ) := Nat.count Nat.Prime (k^2)
  let f (i : ℕ) := (Nat.nth Nat.Prime i + 2).Prime
  have mono : Monotone F := fun _ _ le =>
    Nat.count_monotone _ (Nat.pow_le_pow_left le _)
  have lo : ∃ i ≤ F n, f i :=
    ⟨Nat.count Nat.Prime a,(Nat.count_strict_mono pa left).le,by
      unfold f
      rwa [Nat.nth_count pa]⟩
  have hi : ∃ j ∈ Ico (F (n+1)) (F (n+2)), f j :=
    ⟨Nat.count Nat.Prime b,mem_Ico.mpr
      ⟨Nat.count_monotone _ right,Nat.count_strict_mono pb last⟩,by
        unfold f
        rwa [Nat.nth_count pb]⟩
  have empty (u : ℕ) (hu : u ∈ Ioo (F n) (F (n+1))) : ¬ f u := by
    obtain ⟨lu,ur⟩ := mem_Ioo.mp hu
    have l := (Nat.count_le_iff_le_nth Nat.infinite_setOf_prime).mp
      (show Nat.count Nat.Prime (n^2) ≤ u from lu.le)
    have r := Nat.nth_lt_of_lt_count (show u < Nat.count Nat.Prime ((n+1)^2) from ur)
    exact fun e => next _ (left.trans_le l) (r.trans_le right)
      ⟨Nat.nth_mem_of_infinite Nat.infinite_setOf_prime _,e⟩
  have pack := packing f (F (n+2)) F mono {n}
    (by simpa only [mem_singleton, forall_eq] using lo)
    (by simpa only [mem_singleton, forall_eq] using hi)
    (by simpa only [mem_singleton, forall_eq] using empty)
  have bound := pack.trans (gaps (F (n+2)))
  rw [sum_singleton] at bound
  exact (not_lt.mpr bound) (density n hn)

end OMA.R_oeis_a063790_R1_H2_R1_H2_R1
