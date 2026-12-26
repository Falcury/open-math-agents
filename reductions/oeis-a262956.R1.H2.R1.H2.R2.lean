import OMAReductions.R_oeis_a262956_R1_H2_R1
import Mathlib

-- Reduction oeis-a262956.R1.H2.R1.H2.R2 of step oeis-a262956.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a262956_R1_H2_R1_H2_R2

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

/-- If the trivial representation has composite norm, divide it by a
prime norm, then conjugate one factor to get a new real coordinate. -/
private theorem change_norm {m : ℕ} (hm : 1 < m) (hc : ¬ m.Prime)
    (v : ℤ) (hv : (m : ℤ) = 1 + 2 * v ^ 2) :
    ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2 ∧ a.natAbs ≠ 1 := by
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hm.ne'
  have hdiv : (p : ℤ) ∣ 1 + 2 * v ^ 2 := hv ▸ Int.ofNat_dvd.mpr hd
  have hz : IsSquare (-2 : ZMod p) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd] at hdiv
    push_cast at hdiv
    refine ⟨2 * (v : ZMod p), ?_⟩
    linear_combination -2 * hdiv
  obtain ⟨u, w, hu⟩ := split_norm hp hz
  have hprod : (p : ℤ) ∣ (u + 2*w*v) * (u - 2*w*v) := by
    rw [show (u + 2*w*v) * (u - 2*w*v) = (p : ℤ) - 2*w^2*(1+2*v^2) by rw [hu]; ring]
    exact dvd_sub (dvd_refl _) (dvd_mul_of_dvd_right hdiv _)
  obtain ⟨a, b, hab, hdab⟩ :
      ∃ a b : ℤ, (p : ℤ) = a ^ 2 + 2 * b ^ 2 ∧ (p : ℤ) ∣ a + 2*b*v := by
    rcases (Nat.prime_iff_prime_int.mp hp).dvd_or_dvd hprod with hl | hr
    · exact ⟨u, w, hu, hl⟩
    · exact ⟨u, -w, by simpa using hu, by rwa [show u + 2*(-w)*v = u - 2*w*v by ring]⟩
  have hd' : (p : ℤ) ∣ a*v - b := by
    rw [show a*v - b = v*(a + 2*b*v) - b*(1+2*v^2) by ring]
    exact dvd_sub (dvd_mul_of_dvd_right hdab v) (dvd_mul_of_dvd_right hdiv b)
  obtain ⟨c, he⟩ := hdab
  obtain ⟨d, hf⟩ := hd'
  have hp0 : (p : ℤ) ≠ 0 := by exact_mod_cast hp.ne_zero
  have hr : a*c - 2*b*d = 1 := by
    apply mul_left_cancel₀ hp0
    linear_combination -a * he + 2*b * hf - hab
  have hi : a*d + b*c = v := by
    apply mul_left_cancel₀ hp0
    linear_combination -b * he - a * hf - v * hab
  have hn : (m : ℤ) = (a*c - 2*b*d)^2 + 2*(a*d + b*c)^2 := by
    rw [hr, hi, hv, one_pow]
  refine ⟨a*c + 2*b*d, a*d - b*c, hn.trans (by ring), ?_⟩
  intro h
  rw [Int.natAbs_eq_iff] at h
  norm_num at h
  have hbd : b*d = 0 := by
    rw [mul_assoc 2 b d] at hr h
    omega
  have hac : a*c = 1 := by rw [mul_assoc 2 b d, hbd] at hr; linarith
  rcases mul_eq_zero.mp hbd with hb | hd0
  · rw [hb] at hab
    rcases Int.eq_one_or_neg_one_of_mul_eq_one hac with h1 | h1 <;>
      rw [h1] at hab <;> norm_num at hab <;> have := hp.one_lt <;> omega
  · have hmp : (m : ℤ) = p := by
      rw [hn, hd0, hab]
      rcases Int.eq_one_or_neg_one_of_mul_eq_one (mul_comm a c ▸ hac : c*a = 1) with h1 | h1 <;>
        rw [h1] <;> ring
    exact hc (by rwa [show m = p by exact_mod_cast hmp])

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

private theorem finish {n x m : ℕ}
    (ht : n = x^4 + m ∨ (n+1 = x^4 + m ∧
      (∀ t : ℕ, m = t^2 → 0 < t ∧ ¬ (8*m+1).Prime)))
    (hs : ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 →
      Even ((8*m+1).factorization p)) :
    ∃ x w y : ℕ, 0 < y ∧ (n = x ^ 4 + w ^ 2 + y * (y + 1) / 2 ∨
      n + 1 = x ^ 4 + w ^ 2 + y * (y + 1) / 2) := by
  obtain ⟨a, b, hab⟩ := sieve_norm (by omega) hs
  obtain ⟨w, y, hw, hy⟩ := triangular hab
  by_cases h : y = 0
  · subst y
    simp at hw hy
    rcases ht with he | ⟨he, hgood⟩
    · exact ⟨x, w, 1, by decide, Or.inr (by rw [he, hw])⟩
    obtain ⟨hw0, hcomp⟩ := hgood w hw
    have hm : 1 < 8*m+1 := by rw [hw]; nlinarith
    have ha : a^2 = 1 := by rw [← Int.natAbs_sq, hy]; norm_num
    rw [ha] at hab
    obtain ⟨c, d, hcd, hc⟩ := change_norm hm hcomp b hab
    obtain ⟨u, t, hu, ht⟩ := triangular hcd
    exact ⟨x, u, t, by omega, Or.inr (by rw [he, hu, add_assoc])⟩
  · refine ⟨x, w, y, Nat.pos_of_ne_zero h, ?_⟩
    rw [add_assoc, ← hw]
    exact ht.imp_right And.left

/-- Find a fourth-power shift passing the norm sieve at one endpoint. -/
def H1 : Prop := ∀ n : ℕ, 450 < n →
  ∃ x m : ℕ, (n = x^4 + m ∨ n+1 = x^4 + m) ∧
    ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even ((8*m+1).factorization p)

/-- Only on the thin family n+1 = x⁴+w² with 8w²+1 prime or 1,
find a sieve hit avoiding that obstruction at the upper endpoint. -/
def H2 : Prop := ∀ x w : ℕ, 451 < x^4 + w^2 →
  (w = 0 ∨ (8*w^2+1).Prime) →
  ∃ z m : ℕ, (x^4 + w^2 = z^4 + m + 1 ∨
    (x^4 + w^2 = z^4 + m ∧ (∀ t : ℕ, m = t^2 → 0 < t ∧ ¬ (8*m+1).Prime))) ∧
    ∀ p : ℕ, p.Prime → p % 8 = 5 ∨ p % 8 = 7 → Even ((8*m+1).factorization p)

theorem main : H1 → H2 → OMA.R_oeis_a262956_R1_H2_R1.H2 := by
  intro h1 h2 n hn _
  obtain ⟨x, m, he, hs⟩ := h1 n hn
  rcases he with he | he
  · exact finish (.inl he) hs
  by_cases hg : ∀ t : ℕ, m = t^2 → 0 < t ∧ ¬ (8*m+1).Prime
  · exact finish (.inr ⟨he, hg⟩) hs
  push Not at hg
  obtain ⟨w, rfl, hw⟩ := hg
  obtain ⟨z, r, hr, hsr⟩ := h2 x w (by omega)
    (or_iff_not_imp_left.mpr fun h => hw (Nat.pos_of_ne_zero h))
  rcases hr with hr | ⟨hr, hg⟩
  · exact finish (x := z) (.inl (by omega)) hsr
  · exact finish (x := z) (.inr ⟨by omega, hg⟩) hsr

end OMA.R_oeis_a262956_R1_H2_R1_H2_R2
