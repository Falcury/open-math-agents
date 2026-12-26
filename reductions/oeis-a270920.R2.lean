import OMAStatements.S_oeis_a270920
import Mathlib

-- Reduction oeis-a270920.R2
-- Credit: @Falcury
-- The norm and positivity lemmas are from my A262956 and A260411 reductions.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379290
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/379322

namespace OMA.R_oeis_a270920_R2

/-- A collision in the square box gives a nonzero norm below 3p.
If the norm is 2p, interchange the coordinates and halve the even one. -/
private theorem split_norm {p : ℕ} (hp : p.Prime) (hz : IsSquare (-2 : ZMod p)) :
    ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨z, hz⟩ := hz
  let f : Fin (p.sqrt + 1) × Fin (p.sqrt + 1) → ZMod p :=
    fun i => i.1.val + z * i.2.val
  have hn : ¬ Function.Injective f := by
    intro h
    have hc := Fintype.card_le_of_injective f h
    rw [Fintype.card_prod, Fintype.card_fin, ZMod.card] at hc
    exact (Nat.not_le_of_lt (Nat.lt_succ_sqrt p)) hc
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨i, j, he, hij⟩ := hn
  let a := (i.1.val : ℤ) - j.1.val
  let b := (i.2.val : ℤ) - j.2.val
  have hzero : (a : ZMod p) + z * b = 0 := by
    dsimp [a, b]
    push_cast
    dsimp [f] at he
    linear_combination he
  have hd : (p : ℤ) ∣ a ^ 2 + 2 * b ^ 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [eq_neg_of_add_eq_zero_left hzero]
    linear_combination - (b : ZMod p) ^ 2 * hz
  have hpos : 0 < a ^ 2 + 2 * b ^ 2 := by
    by_cases ha : a = 0
    · have hb : b ≠ 0 := by
        intro hb
        apply hij
        dsimp [a] at ha
        dsimp [b] at hb
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))
      nlinarith [sq_pos_of_ne_zero hb]
    · nlinarith [sq_pos_of_ne_zero ha]
  have hs : p.sqrt * p.sqrt < p := by
    refine lt_of_le_of_ne (Nat.sqrt_le p) ?_
    exact fun h => (Nat.prime_iff.mp hp).not_isSquare ⟨_, h.symm⟩
  have bound (u v : Fin (p.sqrt + 1)) : ((u.val : ℤ) - v.val) ^ 2 < p := by
    have hu := u.isLt
    have hv := v.isLt
    have ht : (p.sqrt : ℤ) * p.sqrt < p := by exact_mod_cast hs
    nlinarith [mul_nonneg (show 0 ≤ (p.sqrt : ℤ) + (u.val - (v.val : ℤ)) by omega)
      (show 0 ≤ (p.sqrt : ℤ) - (u.val - (v.val : ℤ)) by omega)]
  have ha : a ^ 2 < p := bound _ _
  have hb : b ^ 2 < p := bound _ _
  obtain ⟨t, ht⟩ := hd
  have hp0 : 0 < (p : ℤ) := by exact_mod_cast hp.pos
  have ht0 : 0 < t := by nlinarith
  have ht3 : t < 3 := by nlinarith
  rcases (show t = 1 ∨ t = 2 by omega) with rfl | rfl
  · exact ⟨a, b, by linarith⟩
  · have hae : Even (a ^ 2) := ⟨(p : ℤ) - b ^ 2, by linarith⟩
    obtain ⟨c, hc⟩ := (Int.even_pow.mp hae).1
    refine ⟨b, c, ?_⟩
    rw [hc] at ht
    linarith

private theorem mul_norm {m n : ℕ}
    (hm : ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2)
    (hn : ∃ a b : ℤ, (n : ℤ) = a ^ 2 + 2 * b ^ 2) :
    ∃ a b : ℤ, ((m * n : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  obtain ⟨a, b, ha⟩ := hm
  obtain ⟨c, d, hc⟩ := hn
  refine ⟨a*c - 2*b*d, a*d + b*c, ?_⟩
  push_cast
  rw [ha, hc]
  ring

private theorem sieve_norm {m : ℕ} (hm : m ≠ 0)
    (hs : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even (m.factorization p)) :
    ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  have hpw (p : ℕ) (hp : p.Prime) :
      ∃ a b : ℤ, ((p ^ m.factorization p : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
    by_cases h : p % 8 = 5 ∨ p % 8 = 7
    · obtain ⟨k, hk⟩ := hs p hp h
      refine ⟨(p : ℤ) ^ k, 0, ?_⟩
      rw [hk, pow_add]
      push_cast
      ring
    have hr : ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 := by
      rcases hp.eq_two_or_odd with h2 | ho
      · subst p
        exact ⟨0, 1, by norm_num⟩
      · let : Fact p.Prime := ⟨hp⟩
        apply split_norm hp
        rw [ZMod.exists_sq_eq_neg_two_iff (by omega)]
        omega
    induction m.factorization p with
    | zero => exact ⟨1, 0, by norm_num⟩
    | succ k ih => rw [pow_succ]; exact mul_norm ih hr
  have hprod (s : Finset ℕ) (h : s ⊆ m.primeFactors) :
      ∃ a b : ℤ, ((∏ p ∈ s, p ^ m.factorization p : ℕ) : ℤ) = a ^ 2 + 2 * b ^ 2 := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, 0, by norm_num⟩
    | @insert p s hn ih =>
      rw [Finset.prod_insert hn]
      exact mul_norm (hpw p (Nat.mem_primeFactors.mp (h (by simp))).1)
        (ih (fun _ hx => h (Finset.mem_insert_of_mem hx)))
  have ht := hprod m.primeFactors (by rfl)
  rwa [← Nat.prod_primeFactors_pow_factorization hm] at ht

private theorem triangular {m : ℕ} {a b : ℤ}
    (h : ((8*m+1 : ℕ) : ℤ) = a^2 + 2*b^2) :
    ∃ w y : ℕ, m = w^2 + y*(y+1)/2 ∧ a.natAbs = 2*y+1 := by
  have hn : 8*m+1 = a.natAbs^2 + 2*b.natAbs^2 := by
    have hh : ((8*m+1 : ℕ) : ℤ) = (a.natAbs : ℤ)^2 + 2*(b.natAbs : ℤ)^2 := by
      rwa [Int.natAbs_sq, Int.natAbs_sq]
    exact_mod_cast hh
  rcases Nat.even_or_odd a.natAbs with ⟨k, hk⟩ | ⟨y, hy⟩
  · rw [hk] at hn
    ring_nf at hn
    omega
  rw [hy] at hn
  rcases Nat.even_or_odd b.natAbs with ⟨w, hw⟩ | ⟨k, hk⟩
  · refine ⟨w, y, ?_, hy⟩
    rw [hw] at hn
    ring_nf at hn ⊢
    omega
  · rw [hk] at hn
    ring_nf at hn
    omega

private theorem positive_pair {m : ℕ} (hm : ∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2)
    (h : ∃ a b : ℤ, ((8*m+1 : ℕ) : ℤ) = a^2 + 2*b^2) :
    ∃ y z : ℕ, 0 < y ∧ 0 < z ∧ m = y^2 + z*(z+1)/2 := by
  obtain ⟨a, b, hab⟩ := h
  obtain ⟨y, z, he, _⟩ := triangular hab
  refine ⟨y, z, ?_, ?_, he⟩
  · by_contra! hy
    have hy0 : y = 0 := by omega
    rw [hy0, zero_pow (by decide : 2 ≠ 0), zero_add] at he
    have ht := Nat.even_mul_succ_self z
    obtain ⟨k, hk⟩ := ht
    have hsq : (2*z+1)^2 = 8*m+1 := by
      have hh : z*(z+1) = 2*m := by omega
      nlinarith
    exact (hm (2*z+1)).2 hsq.symm
  · by_contra! hz
    have hz0 : z = 0 := by omega
    simp [hz0] at he
    exact (hm y).1 he

private theorem norm_residue (a b : ℕ) :
    (a^2 + 2*b^2) % 8 ≠ 5 ∧ (a^2 + 2*b^2) % 8 ≠ 7 := by
  have aux : ∀ i j : Fin 8, (i.val^2 + 2*j.val^2) % 8 ≠ 5 ∧
      (i.val^2 + 2*j.val^2) % 8 ≠ 7 := by decide
  have h := aux ⟨a%8, Nat.mod_lt _ (by decide)⟩ ⟨b%8, Nat.mod_lt _ (by decide)⟩
  have he : (a^2 + 2*b^2) % 8 = ((a%8)^2 + 2*(b%8)^2) % 8 := by
    rw [Nat.add_mod, Nat.mul_mod, Nat.pow_mod a, Nat.pow_mod b]
    exact (by rw [Nat.add_mod ((a%8)^2) _ 8, Nat.mul_mod 2 ((b%8)^2)])
  rw [he]
  exact h

/-- There cannot be just one inert prime of odd valuation.
Multiplying once by that prime would give a norm in a forbidden residue. -/
private theorem not_single {m p : ℕ} (hp : p.Prime)
    (hr : p % 8 = 5 ∨ p % 8 = 7) (ho : (8*m+1).factorization p % 2 = 1)
    (honly : ∀ q : ℕ, q.Prime → q % 8 = 5 ∨ q % 8 = 7 →
      (8*m+1).factorization q % 2 = 1 → q = p) : False := by
  have hs : ∀ q : ℕ, q.Prime → q % 8 = 5 ∨ q % 8 = 7 →
      Even (((8*m+1)*p).factorization q) := by
    intro q hq hqr
    rw [Nat.factorization_mul (by omega) hp.ne_zero, Finsupp.add_apply, Nat.even_iff]
    by_cases h : q = p
    · subst q
      rw [hp.factorization_self]
      omega
    · have hq0 : (8*m+1).factorization q % 2 ≠ 1 :=
        fun e => h (honly q hq hqr e)
      rw [hp.factorization, Finsupp.single_eq_of_ne h]
      omega
  obtain ⟨a, b, hab⟩ := sieve_norm (Nat.mul_ne_zero (by omega) hp.ne_zero) hs
  have h : (8*m+1)*p = a.natAbs^2 + 2*b.natAbs^2 := by
    rw [← Int.natAbs_sq a, ← Int.natAbs_sq b] at hab
    exact_mod_cast hab
  have hu := norm_residue a.natAbs b.natAbs
  rw [← h, Nat.mul_mod, show (8*m+1)%8 = 1 by omega, one_mul, Nat.mod_mod] at hu
  omega

/-- At least one signed shift survives the small-prime sieve and the
two square exclusions. The input 9 is handled directly. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≠ 9 → ∃ m : ℕ,
    (∃ z : ℤ, |z^5| ≤ (n : ℤ) ∧ (n : ℤ) = m + z^5) ∧
    (∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2) ∧
    (∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → p^6 ≤ 8*m+1 →
      Even ((8*m+1).factorization p))

/-- Among survivors, bound the first moment of large inert prime
obstructions. A survivor with four distinct obstructions counts four times. -/
def H2 : Prop := ∀ (n : ℕ) (s : Finset ℕ), 0 < n → n ≠ 9 →
    (∀ m : ℕ, m ∈ s ↔ (∃ z : ℤ, |z^5| ≤ (n : ℤ) ∧ (n : ℤ) = m + z^5) ∧
    (∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2) ∧
    (∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → p^6 ≤ 8*m+1 →
      Even ((8*m+1).factorization p))) →
    s.Nonempty →
    (∑ m ∈ s, ((8*m+1).primeFactors.filter (fun p =>
      (p % 8 = 5 ∨ p % 8 = 7) ∧ 8*m+1 < p^6 ∧ (8*m+1).factorization p % 2 = 1)).card) < 2 * s.card

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a270920.main := by
  classical
  intro h1 h2 n hn
  by_cases hn9 : n = 9
  · subst n
    exact ⟨1, 3, -1, by decide, by decide, by norm_num, by norm_num⟩
  let ok (m : ℕ) : Prop :=
    (∃ z : ℤ, |z^5| ≤ (n : ℤ) ∧ (n : ℤ) = m + z^5) ∧
    (∀ u : ℕ, m ≠ u^2 ∧ 8*m+1 ≠ u^2) ∧
    (∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → p^6 ≤ 8*m+1 →
      Even ((8*m+1).factorization p))
  let s := (Finset.range (2*n+1)).filter ok
  have hs (m : ℕ) : m ∈ s ↔ ok m := by
    unfold s
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨z, hz, he⟩ := h.1
    have := (abs_le.mp hz).1
    omega
  have hne : s.Nonempty := by
    obtain ⟨m, hm⟩ := h1 n hn hn9
    exact ⟨m, (hs m).mpr hm⟩
  let bad (m : ℕ) := ((8*m+1).primeFactors.filter (fun p =>
      (p % 8 = 5 ∨ p % 8 = 7) ∧ 8*m+1 < p^6 ∧ (8*m+1).factorization p % 2 = 1))
  have hav : (∑ m ∈ s, (bad m).card) < 2 * s.card := h2 n s hn hn9 hs hne
  obtain ⟨m, hm, hcard⟩ : ∃ m ∈ s, (bad m).card < 2 := by
    by_contra! h
    have hle : (∑ _m ∈ s, 2) ≤ ∑ m ∈ s, (bad m).card := Finset.sum_le_sum h
    simp only [Finset.sum_const, smul_eq_mul, mul_comm s.card] at hle
    omega
  obtain ⟨⟨z, hz, he⟩, hsq, hsmall⟩ := (hs m).mp hm
  have mem (p : ℕ) (hp : p.Prime) (hr : p % 8 = 5 ∨ p % 8 = 7)
      (ho : (8*m+1).factorization p % 2 = 1) : p ∈ bad m := by
    have hd : p ∣ 8*m+1 := by
      by_contra h
      rw [Nat.factorization_eq_zero_of_not_dvd h] at ho
      omega
    have hlt : 8*m+1 < p^6 := by
      by_contra! h
      have := Nat.even_iff.mp (hsmall p hp hr h)
      omega
    exact Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hd, by omega⟩, hr, hlt, ho⟩
  have hall : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 →
      Even ((8*m+1).factorization p) := by
    intro p hp hr
    rw [Nat.even_iff]
    by_contra h
    have ho : (8*m+1).factorization p % 2 = 1 := by omega
    apply not_single hp hr ho
    intro q hq hqr hqo
    exact Finset.card_le_one.mp (show (bad m).card ≤ 1 by omega)
      q (mem q hq hqr hqo) p (mem p hp hr ho)
  obtain ⟨y, x, hy, hx, hxy⟩ := positive_pair hsq (sieve_norm (by omega) hall)
  refine ⟨x, y, z, hx, hy, hz, ?_⟩
  rw [he, hxy, add_comm (y^2)]
  push_cast
  rfl

end OMA.R_oeis_a270920_R2
