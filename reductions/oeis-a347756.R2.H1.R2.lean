import OMAReductions.R_oeis_a347756_R2

-- Reduction oeis-a347756.R2.H1.R2 of step oeis-a347756.R2.H1
-- Credit: @Falcury

/-!
# Counting transitions in A347113

Following the observation in Alper Ferudun's permutation proof, Lemma 1
(https://oeis.org/A347113/a347113_1.txt), mark a transition when its input
plus one is divisible by a fixed factor p of c. As long as c is missed, each
mark must produce an output below c, with at most one exception. We split
the required quantitative estimate into a lower count on inputs and an
upper count by output size. The latter is independent of the time cutoff.

The cutoffs are suggested by the million-term table for A347113. Only a
short initial segment is needed in the proof, and its transitions are
verified directly against the defining minimum.
-/

namespace OMA.R_oeis_a347756_R2_H1_R2
open Finset
open OMA.S_oeis_a347756
open OMA.R_oeis_a347756_R2

/-- Verify a short prefix by checking admissibility and excluding every smaller
candidate at every transition. Indices of terms start at zero. -/
private lemma initial {c : ℕ} (hc : 8 ≤ c) (hu : c < 58) (hp : ¬ c.Prime) :
    c ∈ terms (3 * c / 2 + 1) := by
  let L : List ℕ :=
    [1, 4, 10, 22, 46, 94, 5, 2, 6, 14, 3, 8, 12, 26, 9, 15, 18,
     38, 13, 7, 16, 34, 20, 24, 30, 62, 21, 11, 27, 32, 36, 74, 25, 28,
     58, 118, 17, 33, 40, 82, 166, 334, 35, 39, 42, 86, 29, 44, 48, 56, 19,
     45, 23, 50, 54, 60, 122, 41, 49, 52, 106, 214, 43, 55, 63, 66, 134, 51,
     64, 70, 142, 65, 57]
  have steps : ∀ i < 72,
      let l := (L.take (i + 1)).reverse
      let k := (L.take (i + 2)).reverse.headD 0
      (L.take (i + 2)).reverse = k :: l ∧
      (0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ Nat.gcd k (l.headD 0 + 1) ≠ 1) ∧
      ∀ m < k, ¬ (0 < m ∧ m ∉ l ∧ m ≠ l.headD 0 + 1 ∧ Nat.gcd m (l.headD 0 + 1) ≠ 1) := by
    unfold L
    decide +kernel
  have initial_eq (i : ℕ) (hi : i ≤ 72) : terms i = (L.take (i + 1)).reverse := by
    induction i with
    | zero => rfl
    | succ i ih =>
      obtain ⟨hl, hk, hmin⟩ := steps i (by omega)
      rw [terms, ih (by omega), next_eq _ _ hk hmin]
      exact hl.symm
  have hits : ∀ x < 58, 8 ≤ x → ¬ Nat.Prime x →
      x ∈ (L.take (min (3 * x / 2 + 1) 72 + 1)).reverse := by
    unfold L
    decide +kernel
  apply terms_mono (min_le_left _ 72)
  rw [initial_eq _ (min_le_right _ _)]
  exact hits c hu hc hp

/-- No two transitions have the same head, so the forbidden equality j = c
can remove at most one opportunity to choose c. -/
private lemma head_injective : Function.Injective (fun i => (terms i).headD 0) := by
  have earlier {i j : ℕ} (h : i < j) : (terms i).headD 0 ≠ (terms j).headD 0 := by
    obtain _ | j := j
    · omega
    rw [terms, List.headD_cons]
    intro he
    exact (next_cand _ (head_pos j)).2.1 (he ▸ terms_mono (Nat.le_of_lt_succ h) _ (head_mem i))
  intro i j h
  exact le_antisymm (le_of_not_gt fun hji => earlier hji h.symm)
    (le_of_not_gt fun hij => earlier hij h)

/-- Before c appears, every transition marked by a divisor of c consumes a
smaller number, except possibly the single transition from c-1. -/
private lemma missed {c d N : ℕ} (hc : 0 < c) (hd : 1 < d) (hdc : d ∣ c)
    (hm : c ∉ terms N) :
    let S := (range N).filter fun i => d ∣ (terms i).headD 0 + 1
    S.card ≤ (S.filter fun i => next (terms i) < c).card + 1 := by
  intro S
  have blocked (i : ℕ) (hi : i ∈ S) (hlarge : ¬ next (terms i) < c) :
      (terms i).headD 0 + 1 = c := by
    obtain ⟨hit, hdiv⟩ := mem_filter.mp hi
    have hle : i + 1 ≤ N := mem_range.mp hit
    have hmiss : c ∉ terms (i + 1) := fun h => hm (terms_mono hle _ h)
    rw [terms, List.mem_cons, not_or] at hmiss
    by_contra hne
    have hg : Nat.gcd c ((terms i).headD 0 + 1) ≠ 1 := by
      intro he
      have h := Nat.dvd_gcd hdc hdiv
      rw [he, Nat.dvd_one] at h
      omega
    have hmin : next (terms i) ≤ c := Nat.sInf_le
      (show c ∈ {k : ℕ | 0 < k ∧ k ∉ terms i ∧ k ≠ (terms i).headD 0 + 1 ∧
        Nat.gcd k ((terms i).headD 0 + 1) ≠ 1} from ⟨hc, hmiss.2, Ne.symm hne, hg⟩)
    exact hmiss.1 (le_antisymm (le_of_not_gt hlarge) hmin)
  have hexc : (S.filter fun i => ¬ next (terms i) < c).card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi, hni⟩ := mem_filter.mp hi
    obtain ⟨hj, hnj⟩ := mem_filter.mp hj
    exact head_injective (Nat.add_right_cancel ((blocked i hi hni).trans (blocked j hj hnj).symm))
  have := card_filter_add_card_filter_not (s := S) (fun i => next (terms i) < c)
  omega

/-- Lower bound on occurrences of the residue -1 in an initial segment.
Here p is the least prime factor and q is the complementary factor. -/
def H1 : Prop :=
  ∀ c : ℕ, 58 ≤ c → ¬ c.Prime →
    let p := c.minFac
    let q := c / p
    let B := if p = 2 then q else 5 * q / 4
    B + 1 < ((range (3 * c / 2 + 1)).filter fun i => p ∣ (terms i).headD 0 + 1).card

/-- Upper bound on how many small outputs come from that residue.
The time horizon is arbitrary. -/
def H2 : Prop :=
  ∀ c : ℕ, 58 ≤ c → ¬ c.Prime → ∀ N : ℕ,
    let p := c.minFac
    let q := c / p
    let B := if p = 2 then q else 5 * q / 4
    let S := (range N).filter fun i => p ∣ (terms i).headD 0 + 1
    (S.filter fun i => next (terms i) < c).card ≤ B

theorem main : H1 → H2 → OMA.R_oeis_a347756_R2.H1 := by
  intro low high c hc hp
  rcases lt_or_ge c 58 with hu | hu
  · exact initial hc hu hp
  by_contra hm
  have hd := (Nat.minFac_prime (show c ≠ 1 by omega)).one_lt
  exact (not_lt_of_ge ((missed (by omega : 0 < c) hd (Nat.minFac_dvd c) hm).trans
    (Nat.add_le_add_right (high c hu hp _) 1))) (low c hu hp)

end OMA.R_oeis_a347756_R2_H1_R2
