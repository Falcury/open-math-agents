import FormalConjectures.ErdosProblems.«317»

-- Reduction Erdos317.erdos_317.variants.claim2.R3 of Erdős Problem 317 — claim2
-- Credit: @Falcury
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_Erdos317_erdos_317_variants_claim2_R3

open Finset Filter

lemma numerator {n : ℕ} (δ : Fin n → ℚ) (hd : δ '' Set.univ ⊆ {-1,0,1})
    (h0 : |∑ k, δ k / (k + 1)| ≠ 0)
    (hle : |∑ k, δ k / (k + 1)| ≤ 1 / ((Icc 1 n).lcm id : ℕ)) :
    ∃ u : Fin n → ℤ, (∀ i, |u i| ≤ 1) ∧
      ∑ i, u i * (((Icc 1 n).lcm id / (i.val+1) : ℕ) : ℤ) = 1 := by
  let L := (Icc 1 n).lcm id
  have hp : 0 < L := Nat.pos_of_ne_zero (by simp [L, Finset.lcm_eq_zero_iff])
  have hl : (0 : ℚ) < L := by exact_mod_cast hp
  have hu (i : Fin n) : ∃ t : ℤ, |t| ≤ 1 ∧ δ i = t := by
    rcases hd ⟨i, trivial, rfl⟩ with hi|hi|hi
    · exact ⟨-1, by norm_num, by simpa using hi⟩
    · exact ⟨0, by norm_num, by simpa using hi⟩
    · exact ⟨1, by norm_num, by simpa using hi⟩
  choose u hbound hδ using hu
  let z := ∑ i, u i * ((L / (i.val+1) : ℕ) : ℤ)
  have he : (z : ℚ) = (∑ k, δ k / (k + 1)) * L := by
    dsimp only [z]
    rw [Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    have hi : i.val+1 ∣ L := dvd_lcm (f := id) (mem_Icc.mpr ⟨by omega,by omega⟩)
    have hq : (↑(L / (i.val+1) : ℕ) : ℚ) * (i.val + 1 : ℚ) = L := by
      exact_mod_cast Nat.div_mul_cancel hi
    rw [Int.cast_mul, Int.cast_natCast, hδ, div_mul_eq_mul_div,
      eq_div_iff (by positivity), mul_assoc, hq]
  have h1 : |z| ≤ 1 := by
    have hh := (le_div_iff₀ hl).mp hle
    rw [← abs_of_pos hl, ← abs_mul, ← he] at hh
    exact_mod_cast hh
  have hz : z ≠ 0 := by
    intro hz
    have hh := mul_ne_zero (abs_ne_zero.mp h0) hl.ne'
    exact hh (by rw [← he,hz,Int.cast_zero])
  rw [abs_le] at h1
  rcases show z = 1 ∨ z = -1 by omega with h|h
  · exact ⟨u,hbound,h⟩
  · refine ⟨fun i => -u i, fun i => by simpa using hbound i, ?_⟩
    simp only [neg_mul, sum_neg_distrib]
    change -z = 1
    omega

lemma entry {n : ℕ} (u : Fin n → ℤ) (hu : ∀ i, |u i| ≤ 1) (d : ℕ) :
    |∑ i, if i.val + 1 = d then u i else 0| ≤ 1 := by
  by_cases h : ∃ i : Fin n, i.val + 1 = d
  · obtain ⟨j,rfl⟩ := h
    simpa [← Fin.ext_iff] using hu j
  · push Not at h
    simp [h]

lemma row {n L p : ℕ} [Fact p.Prime] (hp : p ≤ n) (hl : n < 4*p)
    (hu : ∀ d ∈ Icc 1 n, d ∣ L)
    (u : Fin n → ℤ) (h : ∀ i, |u i| ≤ 1)
    (he : ∑ i, u i * ((L / (i.val+1) : ℕ) : ℤ) = 1) :
    ∃ t : ℤ, |t| ≤ 11 ∧ (6 : ZMod p) = (t : ZMod p) * ↑(L/p) := by
  let f := fun (d : ℕ) (i : Fin n) => if i.val + 1 = d then u i else 0
  let t := fun i => 6 * f p i + 3 * f (2*p) i + 2 * f (3*p) i
  have ht : |∑ i, t i| ≤ 11 := by
    have hh (d : ℕ) : |∑ i, f d i| ≤ 1 := entry u h d
    simp only [t, sum_add_distrib, ← mul_sum]
    rw [abs_le]
    have h₁ := abs_le.mp (hh p)
    have h₂ := abs_le.mp (hh (2*p))
    have h₃ := abs_le.mp (hh (3*p))
    omega
  have hprime := (Fact.out : p.Prime)
  have hdiv : p ∣ L := hu p (mem_Icc.mpr ⟨hprime.one_lt.le, hp⟩)
  have each (i : Fin n) :
      6 * ((u i : ZMod p) * ↑(L / (i.val+1))) = (t i : ZMod p) * ↑(L/p) := by
    have hi := hu (i.val+1) (mem_Icc.mpr ⟨by omega,by omega⟩)
    by_cases hpi : p ∣ i.val + 1
    · obtain ⟨m,hm⟩ := hpi
      have hm' : 0 < m ∧ m < 4 := by
        have hmp : 0 < m := Nat.pos_of_ne_zero (by intro hz; rw [hz,mul_zero] at hm; omega)
        exact ⟨hmp,lt_of_mul_lt_mul_left (by rw [← hm,mul_comm p 4]; omega) (Nat.zero_le p)⟩
      have hd : L / p = m * (L / (i.val+1)) := by
        apply Nat.eq_of_mul_eq_mul_left hprime.pos
        rw [Nat.mul_div_cancel' hdiv, ← mul_assoc, ← hm, Nat.mul_div_cancel' hi]
      obtain ⟨hm1,hm4⟩ := hm'
      have hpos := hprime.pos
      interval_cases m <;>
        simp only [hd, t, f, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat] <;>
        split_ifs <;> first | omega | push_cast; ring
    · have hq : p ∣ L / (i.val+1) :=
        (hprime.dvd_mul.mp (show p ∣ (i.val+1) * (L / (i.val+1)) by
          rwa [Nat.mul_div_cancel' hi])).resolve_left hpi
      have hn (k : ℕ) : i.val+1 ≠ k*p := by
        intro heq
        exact hpi (heq ▸ dvd_mul_left _ _)
      have hp1 : i.val+1 ≠ p := by simpa using hn 1
      simp [t, f, hp1, hn 2, hn 3, (ZMod.natCast_eq_zero_iff _ _).mpr hq]
  refine ⟨∑ i, t i, ht, ?_⟩
  have H := congrArg (fun z : ℤ => (z : ZMod p)) he
  simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Int.cast_one] at H
  rw [← mul_one (6 : ZMod p), ← H, mul_sum, Int.cast_sum, sum_mul]
  exact sum_congr rfl fun i _ => each i

lemma endpoints {p w : ℕ} [Fact p.Prime] (hp : 440 ≤ p)
    (t : ℤ) (ht : |t| ≤ 11) (he : (6 : ZMod p) = (t : ZMod p) * w) :
    let r := ((6 : ZMod p) * (w : ZMod p)⁻¹).val
    40 * (p*r) ≤ 40 * r^2 + p^2 := by
  have hw : (w : ZMod p) ≠ 0 := by
    intro hz
    have hh : ((6 : ℕ) : ZMod p) = 0 := by push_cast; rw [he, hz, mul_zero]
    have := Nat.le_of_dvd (by decide : 0 < 6) ((ZMod.natCast_eq_zero_iff _ _).mp hh)
    omega
  have hh : ((6 : ZMod p) * (w : ZMod p)⁻¹) = t := by
    rw [he, mul_assoc, mul_inv_cancel₀ hw, mul_one]
  rw [hh]
  let r := (t : ZMod p).val
  have hv : (r : ℤ) = t % (p : ℤ) := ZMod.val_intCast t
  have hr : r < p := ZMod.val_lt _
  have hor : r ≤ 11 ∨ p ≤ r + 11 := by
    rw [abs_le] at ht
    rcases le_or_gt 0 t with ht'|ht'
    · rw [Int.emod_eq_of_lt ht' (by omega)] at hv
      omega
    · have h' : (t+p) % (p : ℤ) = t + p := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod_right] at h'
      omega
  change 40 * (p*r) ≤ 40 * r^2 + p^2
  rcases hor with h|h
  · nlinarith
  · nlinarith [Nat.mul_le_mul_right r h]

-- The first and second normalized moments, with weights p².
-- No individual prime or choice of signs occurs in either estimate.
def H1 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let L := (Icc 1 n).lcm id
    let P := (Nat.primesLE n).filter fun p => n < 4*p
    let r := fun p : ℕ => ((6 : ZMod p) * ((↑(L/p : ℕ) : ZMod p)⁻¹)).val
    2 * (∑ p ∈ P, p^2) ≤ 5 * ∑ p ∈ P, p * r p

def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    let L := (Icc 1 n).lcm id
    let P := (Nat.primesLE n).filter fun p => n < 4*p
    let r := fun p : ℕ => ((6 : ZMod p) * ((↑(L/p : ℕ) : ZMod p)⁻¹)).val
    8 * (∑ p ∈ P, (r p)^2) < 3 * ∑ p ∈ P, p^2

theorem main : H1 → H2 → type_of% @Erdos317.erdos_317.variants.claim2 := by
  intro first second
  unfold H1 at first
  unfold H2 at second
  filter_upwards [first, second, eventually_ge_atTop (1760 : ℕ)] with n h₁ h₂ hn
  intro δ hd h0
  by_contra! hle
  obtain ⟨u, h, he⟩ := numerator δ hd h0 hle
  let L := (Icc 1 n).lcm id
  let P := (Nat.primesLE n).filter fun p => n < 4*p
  let r := fun p : ℕ => ((6 : ZMod p) * ((↑(L/p : ℕ) : ZMod p)⁻¹)).val
  change 2 * (∑ p ∈ P, p^2) ≤ 5 * ∑ p ∈ P, p * r p at h₁
  change 8 * (∑ p ∈ P, (r p)^2) < 3 * ∑ p ∈ P, p^2 at h₂
  have hall (p : ℕ) (hp : p ∈ P) : 40 * (p*r p) ≤ 40 * (r p)^2 + p^2 := by
    obtain ⟨hp',hl⟩ := mem_filter.mp hp
    obtain ⟨hp₂,hp₁⟩ := Nat.mem_primesLE.mp hp'
    letI : Fact p.Prime := ⟨hp₁⟩
    have hu : ∀ d ∈ Icc 1 n, d ∣ L := fun d hd' => dvd_lcm (f := id) hd'
    obtain ⟨t,ht,heq⟩ := row hp₂ hl hu u h he
    exact endpoints (by omega : 440 ≤ p) t ht heq
  have total := sum_le_sum hall
  rw [sum_add_distrib, ← mul_sum, ← mul_sum] at total
  omega

end OMA.R_Erdos317_erdos_317_variants_claim2_R3
