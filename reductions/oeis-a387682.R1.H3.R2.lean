import OMAReductions.R_oeis_a387682_R1

-- Reduction oeis-a387682.R1.H3.R2 of step oeis-a387682.R1.H3
-- Credit: @Falcury
-- Thanks to @vavo (desk note 3114017) for the observation about covering a drop.

/-!
# A prime debut and two small divisors

When a new prime q follows a smaller odd multiple of three, the greedy rule
forces the next two terms to be 3q and 2q, in that order. Thus a single such
event late enough handles every bounded target prime to six. For the other
targets it suffices to find late increasing pairs of even numbers and of
multiples of three. No bound on gaps between any of the events is needed.
-/

namespace OMA.R_oeis_a387682_R1_H3_R2

open OMA.S_oeis_a387682

lemma common {d z w : ℕ} (hd : 1 < d) (hz : 0 < z) (h : d ∣ z) (h' : d ∣ w) :
    1 < Nat.gcd z w :=
  hd.trans_le (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left w hz) (Nat.dvd_gcd h h'))

lemma rise {x y z : ℕ} {l : List ℕ} (hlt : x < y)
    (hz : 0 < z) (hf : z ∉ y :: x :: l) (hy : 1 < Nat.gcd z y) (hx : 1 < Nat.gcd z x)
    (least : ∀ t : ℕ, 0 < t → t ∉ y :: x :: l → 1 < Nat.gcd t y →
      1 < Nat.gcd t x → z ≤ t) : next (y :: x :: l) = z := by
  let S := {t : ℕ | 0 < t ∧ t ∉ y :: x :: l ∧ 1 < Nat.gcd t y ∧ 1 < Nat.gcd t x}
  have hm : z ∈ S := ⟨hz,hf,hy,hx⟩
  have hs := Nat.sInf_mem (show S.Nonempty from ⟨z,hm⟩)
  unfold next
  rw [if_pos (show (y :: x :: l).getD 1 0 < (y :: x :: l).getD 0 0 from hlt)]
  exact le_antisymm (Nat.sInf_le hm) (least _ hs.1 hs.2.1 hs.2.2.1 hs.2.2.2)

lemma mult {q t : ℕ} (hp : q.Prime) (ht : 1 < Nat.gcd t q) : q ∣ t := by
  by_contra hn
  have h : Nat.gcd t q = 1 := (hp.coprime_iff_not_dvd.mpr hn).symm
  omega

lemma debut {q x : ℕ} {l : List ℕ} (hp : q.Prime) (hlt : x < q)
    (ho : ¬ 2 ∣ x) (h3 : 3 ∣ x) (fresh : ∀ t ∈ x :: l, ¬ q ∣ t) :
    next (q :: x :: l) = 3*q ∧ next (3*q :: q :: x :: l) = 2*q := by
  have hq := hp.one_lt
  have hf : ∀ r : ℕ, r*q ∉ x :: l := fun r h => fresh _ h (dvd_mul_left _ _)
  have small : ∀ t : ℕ, 0 < t → t ≠ q → 1 < Nat.gcd t q → 2*q ≤ t := by
    intro t ht hn hg
    obtain ⟨r,rfl⟩ := mult hp hg
    have hr : 2 ≤ r := by
      by_contra! h
      interval_cases r <;> simp at ht hn
    nlinarith
  constructor
  · apply rise hlt (by omega) (by exact List.mem_cons.not.mpr (not_or.mpr ⟨by omega,hf 3⟩))
      (common hq (by omega) (dvd_mul_left q 3) (dvd_refl q))
      (common (by decide : 1 < 3) (by omega) (dvd_mul_right 3 q) h3)
    intro t ht hn hg hg'
    have h2 := small t ht (fun e => hn (List.mem_cons.mpr (.inl e))) hg
    have hc : Nat.gcd (2*q) x = 1 := (Nat.prime_two.coprime_iff_not_dvd.mpr ho).mul_left
      (hp.coprime_iff_not_dvd.mpr (fresh x (by simp)))
    obtain ⟨r,rfl⟩ := mult hp hg
    have hr : 3 ≤ r := by
      by_contra! h
      interval_cases r <;> simp [Nat.mul_comm q 2] at h2 hg' <;> omega
    nlinarith
  · apply rise (by omega : q < 3*q) (by omega)
      (by exact List.mem_cons.not.mpr (not_or.mpr ⟨by omega,List.mem_cons.not.mpr (not_or.mpr ⟨by omega,hf 2⟩)⟩))
      (common hq (by omega) (dvd_mul_left q 2) (dvd_mul_left q 3))
      (common hq (by omega) (dvd_mul_left q 2) (dvd_refl q))
    intro t ht hn _ hg
    exact small t ht (fun e => hn (by simp [e])) hg

lemma grow {m i j : ℕ} (h : i ≤ j) (hm : m ∈ terms i) : m ∈ terms j := by
  induction h with
  | refl => exact hm
  | step h ih => rw [terms]; exact List.mem_cons_of_mem _ ih

lemma cutoff (B : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, ∀ z ≤ B, z ∈ terms (n+1) → z ∈ terms n := by
  suffices ∃ N : ℕ, ∀ z ≤ B, (∃ i, z ∈ terms i) → z ∈ terms N by
    obtain ⟨N,h⟩ := this
    exact ⟨N, fun n hn z hz hm => grow hn (h z hz ⟨_,hm⟩)⟩
  induction B with
  | zero =>
    by_cases h : ∃ i, 0 ∈ terms i
    · obtain ⟨i,hi⟩ := h
      exact ⟨i,fun z hz _ => by rwa [show z = 0 by omega]⟩
    · exact ⟨0,fun z hz hm => False.elim (h (by rwa [show 0 = z by omega]))⟩
  | succ B ih =>
    obtain ⟨N,h⟩ := ih
    by_cases e : ∃ i, B+1 ∈ terms i
    · obtain ⟨i,hi⟩ := e
      refine ⟨N+i, fun z hz hm => ?_⟩
      rcases eq_or_lt_of_le hz with rfl | hl
      · exact grow (by omega : i ≤ N+i) hi
      · exact grow (by omega : N ≤ N+i) (h z (by omega) hm)
    · refine ⟨N, fun z hz hm => h z ?_ hm⟩
      by_contra! h'
      exact e (by rwa [show B+1 = z by omega])

lemma cover {n m : ℕ} (stable : ∀ z ≤ m, z ∈ terms (n+1) → z ∈ terms n)
    (pos : 0 < m)
    (fit : if (terms n).getD 1 0 < (terms n).getD 0 0 then
        1 < Nat.gcd m ((terms n).getD 0 0) ∧ 1 < Nat.gcd m ((terms n).getD 1 0)
      else Nat.gcd m ((terms n).getD 0 0) = 1 ∧ Nat.gcd m ((terms n).getD 1 0) = 1) :
    m ∈ terms n := by
  by_contra miss
  suffices ∃ S : Set ℕ, next (terms n) = sInf S ∧ m ∈ S ∧ ∀ z ∈ S, z ∉ terms n by
    obtain ⟨S,h,hm,hu⟩ := this
    apply hu _ (Nat.sInf_mem (show S.Nonempty from ⟨m,hm⟩))
    apply stable _ (Nat.sInf_le hm)
    rw [terms, h]
    simp
  unfold next
  split_ifs at fit ⊢ with h <;> exact ⟨_,rfl,⟨pos,miss,fit⟩,fun _ hz => hz.2.1⟩

lemma entry {m n : ℕ} (hm : m ∈ terms n) : ∃ i : ℕ, 1 ≤ i ∧ a i = m := by
  have len : ∀ k, (terms k).reverse.length = k + 3 := by
    intro k
    rw [List.length_reverse]
    induction k with
    | zero => rfl
    | succ k ih => rw [terms, List.length_cons, ih]
  have ext : ∀ i j k : ℕ, i < j+3 →
      (terms (j+k)).reverse.getD i 0 = (terms j).reverse.getD i 0 := by
    intro i j k hi
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [← Nat.add_assoc, terms, List.reverse_cons]
      have h : i < (terms (j+k)).reverse.length := by rw [len]; omega
      rw [List.getD_eq_getElem _ _ (by rw [List.length_append]; omega),
        List.getElem_append_left h, ← List.getD_eq_getElem _ _ h, ih]
  obtain ⟨i,hi,e⟩ := List.getElem_of_mem (List.mem_reverse.mpr hm)
  refine ⟨i+1, by omega, ?_⟩
  unfold a
  rw [if_neg (by omega), Nat.add_sub_cancel, ← ext i (i+1) n (by omega), Nat.add_comm (i+1),
    ext i n (i+1) (by rwa [len] at hi), List.getD_eq_getElem _ _ hi, e]

/-- Arbitrarily late first appearances as divisors, at an increasing edge
from an odd multiple of three to the new prime. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ n ≥ B, ∃ (q x : ℕ) (l : List ℕ), terms n = q :: x :: l ∧
    B < q ∧ q.Prime ∧ x < q ∧ ¬ 2 ∣ x ∧ 3 ∣ x ∧ ∀ t ∈ x :: l, ¬ q ∣ t

/-- Recurrent increasing pairs in each of two arithmetic progressions. -/
def H2 : Prop :=
  ∀ d : ℕ, d = 2 ∨ d = 3 → ∀ B : ℕ, ∃ n ≥ B, ∃ (x y : ℕ) (l : List ℕ),
    terms n = y :: x :: l ∧ x < y ∧ d ∣ x ∧ d ∣ y

theorem main : H1 → H2 → OMA.R_oeis_a387682_R1.H3 := by
  intro event pairs m hm
  change 1 ≤ m at hm
  obtain ⟨N,hs⟩ := cutoff m
  have hits : ∀ d, d = 2 ∨ d = 3 → d ∣ m → ∃ i, 1 ≤ i ∧ a i = m := by
    intro d hd hdm
    obtain ⟨n,hn,x,y,l,e,hxy,hx,hy⟩ := pairs d hd N
    apply entry (n := n)
    apply cover (hs n hn) hm
    rw [e, if_pos (show (y :: x :: l).getD 1 0 < (y :: x :: l).getD 0 0 from hxy)]
    exact ⟨common (by omega) hm hdm hy, common (by omega) hm hdm hx⟩
  by_cases h2 : 2 ∣ m
  · exact hits 2 (.inl rfl) h2
  by_cases h3 : 3 ∣ m
  · exact hits 3 (.inr rfl) h3
  obtain ⟨n,hn,q,x,l,e,hq,hp,hx,ho,ht,hf⟩ := event (N+m)
  obtain ⟨h₁,h₂⟩ := debut hp hx ho ht hf
  have hc := (hp.coprime_iff_not_dvd.mpr (show ¬ q ∣ m from
    fun h => by have := Nat.le_of_dvd hm h; omega)).symm
  have h2c := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have h3c := (Nat.prime_three.coprime_iff_not_dvd.mpr h3).symm
  apply entry (n := n+2)
  apply cover (hs (n+2) (by omega)) hm
  have hist : terms (n+2) = 2*q :: 3*q :: q :: x :: l := by
    rw [terms, terms, e, h₁, h₂]
  rw [hist]
  change if 3*q < 2*q then _ else _
  rw [if_neg (by omega)]
  exact ⟨h2c.mul_right hc, h3c.mul_right hc⟩

end OMA.R_oeis_a387682_R1_H3_R2
