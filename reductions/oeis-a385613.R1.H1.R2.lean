import OMAReductions.R_oeis_a385613_R1

/-!
Select the longest odd prime prefix of the ternary expansion of p²−1
whose next digit is nonzero. This skips all intermediate composite and
even values, including the decrement before division. We prove that a
trajectory avoiding [0,3] and 122827 forces such a prime path with no
self-edges. The two remaining tests are for finite paths of this graph.
They would suffice for the other residue class of p as well.
-/

-- Credit: @Falcury

namespace OMA.R_oeis_a385613_R1_H1_R2

open OMA.S_oeis_a385613 Function

lemma ternary_prefix (x k : ℕ) :
    (fun n : ℕ => 2 * (n / 2) / 3)^[k+1] x = 2 * (x / 3^k / 2) / 3 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', ih, pow_succ, ← Nat.div_div_eq_div_mul]
    omega

lemma extract_digit (x k : ℕ)
    (ho : Odd ((fun n : ℕ => 2 * (n / 2) / 3)^[k+1] x)) :
    (fun n : ℕ => 2 * (n / 2) / 3)^[k+1] x = x / 3^(k+1) := by
  rw [ternary_prefix, Nat.odd_iff] at ho
  rw [ternary_prefix, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

lemma digit (x k : ℕ) :
    let t := (fun n : ℕ => 2 * (n / 2) / 3)^[k+1] x
    let q := x / 3^(k+1)
    t.Prime ∧ Odd t ↔ q.Prime ∧ Odd q ∧ x / 3^k % 3 ≠ 0 := by
  dsimp only
  rw [ternary_prefix, pow_succ, ← Nat.div_div_eq_div_mul]
  generalize x / 3^k = a
  simp only [Nat.odd_iff]
  have h : 2 * (a / 2) / 3 % 2 = 1 ↔ a / 3 % 2 = 1 ∧ a % 3 ≠ 0 := by omega
  by_cases e : 2 * (a / 2) / 3 % 2 = 1
  · have eq : 2 * (a / 2) / 3 = a / 3 := by omega
    rw [h, eq]
  · rw [h] at e
    tauto

lemma no_self (p d : ℕ) (hp : 3 < p) (hd : 0 < d) :
    (p^2 - 1) / d ≠ p := by
  intro eq
  have h := (Nat.le_div_iff_mul_le hd).mp (le_of_eq eq.symm)
  have h' := (Nat.div_lt_iff_lt_mul hd).mp (show (p^2 - 1) / d < p + 1 by omega)
  have t : p^2 - 1 + 1 = p^2 := Nat.sub_add_cancel (by nlinarith)
  have a : d < p := by
    by_contra! hle
    nlinarith [Nat.mul_le_mul_left p hle]
  nlinarith [Nat.mul_le_mul_left (p + 1) a]

lemma first_hit (P : ℕ → Prop) (large : ∀ n, P n → 3 < n)
    (step : ∀ n, P n → P (f n)) (x : ℕ) (hx : P x) :
    let T := fun n : ℕ => 2 * (n / 2) / 3
    ∃ i : ℕ, P (T^[i] x) ∧ (T^[i] x).Prime ∧ Odd (T^[i] x) ∧
      ∀ j < i, ¬ ((T^[j] x).Prime ∧ Odd (T^[j] x)) := by
  let T := fun n : ℕ => 2 * (n / 2) / 3
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases h : x.Prime ∧ Odd x
    · exact ⟨0, hx, h.1, h.2, by simp⟩
    have lt : T x < x := by
      have := large x hx
      unfold T
      omega
    have ht : P (T x) := by
      have hf := step x hx
      rw [f, if_neg h] at hf
      by_cases he : Even x
      · rw [if_pos he] at hf
        rwa [show T x = x / 3 by unfold T; rw [Nat.even_iff] at he; omega]
      · rw [if_neg he] at hf
        rw [Nat.even_iff] at he
        have hn : Even (x - 1) := Nat.even_iff.mpr (by omega)
        have hff := step _ hf
        rw [OMA.R_oeis_a385613_R1.even_step _ hn] at hff
        rwa [show T x = (x - 1) / 3 by unfold T; omega]
    obtain ⟨i, hi, hp, ho, hm⟩ := ih (T x) lt ht
    refine ⟨i+1, ?_⟩
    rw [iterate_succ_apply]
    refine ⟨hi, hp, ho, ?_⟩
    rintro (_|j) hj
    · exact h
    · rw [iterate_succ_apply]
      exact hm j (by omega)

lemma path_of_avoidance (P : ℕ → Prop) (large : ∀ n, P n → 3 < n)
    (step : ∀ n, P n → P (f n)) (x : ℕ) (hx : P x) :
    let hit := fun a k : ℕ =>
      (a / 3^(k+1)).Prime ∧ Odd (a / 3^(k+1)) ∧ a / 3^k % 3 ≠ 0
    let edge := fun p q : ℕ =>
      ∃ k : ℕ, hit (p^2-1) k ∧ q = (p^2-1) / 3^(k+1) ∧ ∀ j < k, ¬ hit (p^2-1) j
    ∃ Q : ℕ → ℕ, ∀ i, P (Q i) ∧ (Q i).Prime ∧ Q 0 ≤ Q i ∧
      Q (i+1) ≠ Q i ∧ edge (Q i) (Q (i+1)) := by
  classical
  let hit := fun a k : ℕ =>
    (a / 3^(k+1)).Prime ∧ Odd (a / 3^(k+1)) ∧ a / 3^k % 3 ≠ 0
  let edge := fun p q : ℕ =>
    ∃ k : ℕ, hit (p^2-1) k ∧ q = (p^2-1) / 3^(k+1) ∧ ∀ j < k, ¬ hit (p^2-1) j
  let S := fun p : ℕ => P p ∧ p.Prime ∧ Odd p
  have ex : ∃ p, S p := by
    obtain ⟨i, h, hp, ho, _⟩ := first_hit P large step x hx
    exact ⟨_, h, hp, ho⟩
  have nextPrime : ∀ a : Subtype S, ∃ b : Subtype S, edge a b := by
    rintro ⟨p, hp, pp, op⟩
    have hx' := step p hp
    rw [f, if_pos (And.intro pp op)] at hx'
    obtain ⟨i, h, pr, od, hm⟩ := first_hit P large step _ hx'
    cases i with
    | zero =>
      change Odd (p ^ 2 - 1) at od
      have e : Odd (p ^ 2) := op.pow
      simp only [Nat.odd_iff] at od e
      omega
    | succ k =>
      refine ⟨⟨_, h, pr, od⟩, k, (digit _ _).mp ⟨pr, od⟩, extract_digit _ _ od, ?_⟩
      intro j hj hj'
      exact hm (j+1) (by omega) ((digit _ _).mpr hj')
  choose g hg using nextPrime
  let a : Subtype S := ⟨Nat.find ex, Nat.find_spec ex⟩
  let Q := fun i : ℕ => g^[i] a
  refine ⟨fun i => (Q i).val, fun i => ?_⟩
  have h : edge (Q i) (Q (i+1)) := by
    unfold Q
    rw [iterate_succ_apply']
    exact hg _
  refine ⟨(Q i).property.1, (Q i).property.2.1, Nat.find_min' ex (Q i).property, ?_, h⟩
  obtain ⟨k, _, eq, _⟩ := h
  dsimp only
  rw [eq]
  exact no_self _ _ (large _ (Q i).property.1) (by positivity)

/-- Every closed walk of length at least two on primes above 3
passes through the recorded cycle. -/
def H1 : Prop :=
  let hit := fun a k : ℕ =>
    (a / 3^(k+1)).Prime ∧ Odd (a / 3^(k+1)) ∧ a / 3^k % 3 ≠ 0
  let edge := fun p q : ℕ =>
    ∃ k : ℕ, hit (p^2-1) k ∧ q = (p^2-1) / 3^(k+1) ∧ ∀ j < k, ¬ hit (p^2-1) j
  ∀ (Q : ℕ → ℕ) (n : ℕ), 2 ≤ n → Q n = Q 0 →
    (∀ i < n, 3 < Q i ∧ (Q i).Prime ∧ edge (Q i) (Q (i+1))) →
    ∃ i < n, Q i = 122827

/-- At each fixed prime floor there is a finite depth beyond which
a path starting at the floor, avoiding 122827 and never descending
below that floor, must have a repeated vertex. -/
def H2 : Prop :=
  let hit := fun a k : ℕ =>
    (a / 3^(k+1)).Prime ∧ Odd (a / 3^(k+1)) ∧ a / 3^k % 3 ≠ 0
  let edge := fun p q : ℕ =>
    ∃ k : ℕ, hit (p^2-1) k ∧ q = (p^2-1) / 3^(k+1) ∧ ∀ j < k, ¬ hit (p^2-1) j
  ∀ p : ℕ, 3 < p → p.Prime → p ≠ 122827 →
    ∃ n : ℕ, ∀ Q : ℕ → ℕ, Q 0 = p →
      (∀ i ≤ n, p ≤ Q i ∧ Q i ≠ 122827) →
      (∀ i < n, edge (Q i) (Q (i+1))) →
      ∃ i j : ℕ, i < j ∧ j ≤ n ∧ Q i = Q j

theorem main : H1 → H2 → OMA.R_oeis_a385613_R1.H1 := by
  intro cycles depth u hu _ _
  let P := fun x : ℕ => ∀ k : ℕ, 3*u+1 < f^[k] x ∧ f^[k] x ≠ 122827
  by_contra bad
  have hx : P (u^2 + 2*u/3) := by
    intro k
    exact ⟨lt_of_not_ge (fun h => bad ⟨k, Or.inl h⟩), fun e => bad ⟨k, Or.inr e⟩⟩
  have large (x : ℕ) (h : P x) : 3 < x :=
    lt_trans (by omega : 3 < 3*u+1) (h 0).1
  have step (x : ℕ) (h : P x) : P (f x) := by
    intro k
    simpa only [iterate_succ_apply] using h (k+1)
  obtain ⟨Q, hQ⟩ := path_of_avoidance P large step _ hx
  have ne (i : ℕ) : Q i ≠ 122827 := ((hQ i).1 0).2
  obtain ⟨n, hn⟩ := depth (Q 0) (large _ (hQ 0).1) (hQ 0).2.1 (ne 0)
  obtain ⟨i, j, ij, _, eq⟩ := hn Q rfl (fun k _ => ⟨(hQ k).2.2.1, ne k⟩)
    (fun k _ => (hQ k).2.2.2.2)
  have gap : 2 ≤ j - i := by
    have h : j ≠ i + 1 := fun e => (hQ i).2.2.2.1 (e ▸ eq.symm)
    omega
  have loop : Q (i + (j-i)) = Q (i+0) := by rw [Nat.add_sub_of_le ij.le, Nat.add_zero, eq]
  obtain ⟨l, _, hl⟩ := cycles (fun k => Q (i+k)) (j-i) gap loop
    (fun k _ => ⟨large _ (hQ _).1, (hQ _).2.1, (hQ (i+k)).2.2.2.2⟩)
  exact ne _ hl

end OMA.R_oeis_a385613_R1_H1_R2
