import OMAReductions.R_Erdos30_erdos_30_R2_H1_R2_H2_R1

/-!
Two exceptional-set counts for square Sidon capacities F(m)=h(m²).
Each new unit of deficit above w forces a different strict record
with no prime in (m−w,m]. This uses the Ruzsa bound from the ancestor.
For the opposite sign, only odd indices matter. Every blocked prime
chord costs a distinct exceptional index because its two endpoints
lie on opposite sides of the centre.
-/

-- Credit: @Falcury

namespace OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1

open Filter Finset Erdos30
open OMA.R_Erdos30_erdos_30_R2 (prime_lower h_mono)
open scoped Classical

lemma crossing {n w j : ℕ} (hj : h (n^2) + w + j < n) :
    ∃ m ≤ n, h (m^2) + w + j + 1 = m ∧
      (∀ i < m, i + h (m^2) < m + h (i^2)) ∧
      ∀ p ≤ m, Nat.Prime p → p + w ≤ m := by
  have ex : ∃ t : ℕ, h (t^2) + w + j < t := ⟨n, hj⟩
  let m := Nat.find ex
  have hm : h (m^2) + w + j < m := Nat.find_spec ex
  have before (i : ℕ) (hi : i < m) : i ≤ h (i^2) + w + j :=
    le_of_not_gt (Nat.find_min ex hi)
  have last := before (m-1) (by omega)
  have mono := h_mono (Nat.pow_le_pow_left (Nat.sub_le m 1) 2)
  refine ⟨m, Nat.find_min' ex hj, by omega, ?_, ?_⟩
  · intro i hi
    have := before i hi
    omega
  · intro p hp hpr
    have lb : p ≤ h (p^2) + 1 := by exact_mod_cast prime_lower p hpr
    have := h_mono (Nat.pow_le_pow_left hp 2)
    omega

lemma count_crossings (n w : ℕ)
    (hs : ((Icc 0 n).filter (fun m =>
      (∀ i < m, i + h (m^2) < m + h (i^2)) ∧
      ∀ p ≤ m, Nat.Prime p → p + w ≤ m)).card ≤ w) :
    n ≤ h (n^2) + 2*w := by
  by_contra! hbad
  have witnesses : ∀ j ∈ range (w+1), ∃ m ≤ n, h (m^2) + w + j + 1 = m ∧
      (∀ i < m, i + h (m^2) < m + h (i^2)) ∧
      ∀ p ≤ m, Nat.Prime p → p + w ≤ m := by
    intro j hj
    rw [mem_range] at hj
    exact crossing (by omega)
  choose! g hg using witnesses
  have le : (range (w+1)).card ≤ w := by
    refine le_trans (card_le_card_of_injOn g ?_ ?_) hs
    · intro j hj
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.zero_le _, (hg j hj).1⟩, (hg j hj).2.2⟩
    · intro j hj k hk he
      have a := (hg j hj).2.1
      have b := (hg k hk).2.1
      rw [he] at a
      omega
  rw [card_range] at le
  omega

lemma free_chord (n w : ℕ) (hn : 2 ≤ n)
    (hs : ((Icc 0 (2*n)).filter (fun m => m % 2 = 1 ∧ m + w < h (m^2))).card <
      ((Ioc n (2*n)).filter Nat.Prime).card) :
    ∃ u p : ℕ, Nat.Prime p ∧ n < p ∧ u+p = 2*n ∧
      h (u^2) ≤ u+w ∧ h (p^2) ≤ p+w := by
  by_contra hb
  let g := fun p : ℕ => if p+w < h (p^2) then p else 2*n-p
  apply (not_le_of_gt hs)
  refine card_le_card_of_injOn g ?_ ?_
  · intro p hp
    obtain ⟨hl, pr⟩ := mem_filter.mp hp
    obtain ⟨lo, hi⟩ := mem_Ioc.mp hl
    have odd := pr.eq_two_or_odd
    apply mem_filter.mpr
    dsimp [g]
    split
    · exact ⟨mem_Icc.mpr ⟨by omega, hi⟩, by omega, by assumption⟩
    · refine ⟨mem_Icc.mpr ⟨by omega, by omega⟩, by omega, ?_⟩
      by_contra! hsmall
      exact hb ⟨2*n-p, p, pr, lo, by omega, hsmall, by omega⟩
  · intro p hp q hq he
    have a := mem_Ioc.mp (mem_filter.mp hp).1
    have b := mem_Ioc.mp (mem_filter.mp hq).1
    dsimp [g] at he
    split_ifs at he <;> omega

/-- Count strict records at the end of a prime-free window. -/
def H1 : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    let w := ⌊(n : ℝ)^e / 6⌋₊
    ((Icc 0 n).filter (fun m =>
      (∀ i < m, i + h (m^2) < m + h (i^2)) ∧
      ∀ p ≤ m, Nat.Prime p → p + w ≤ m)).card ≤ w

/-- Compare the number of odd exceptional lengths with the supply of primes.
No correlation between the two sets is assumed. -/
def H2 : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1 / 2 → ∀ᶠ n : ℕ in atTop,
    let w := ⌊(n : ℝ)^e / 6⌋₊
    ((Icc 0 (2*n)).filter (fun m => m % 2 = 1 ∧ m + w < h (m^2))).card <
      ((Ioc n (2*n)).filter Nat.Prime).card

theorem main : H1 → H2 → OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1.H2 := by
  intro low high e he he'
  filter_upwards [low e he he', high e he he', eventually_ge_atTop (2 : ℕ)]
    with n hlo hhi hn
  intro _
  let w := ⌊(n : ℝ)^e / 6⌋₊
  have lower := count_crossings n w hlo
  obtain ⟨u, p, pr, hp, eq, hu, hp'⟩ := free_chord n w hn hhi
  refine ⟨u, p, pr, hp, eq, ?_⟩
  have cmp : h (u^2) + h (p^2) ≤ 2*h (n^2) + 6*w := by omega
  have bound : 6 * (w : ℝ) ≤ (n : ℝ)^e := by
    have le : (w : ℝ) ≤ (n : ℝ)^e / 6 := Nat.floor_le (by positivity)
    linarith
  exact le_trans (by exact_mod_cast cmp) (add_le_add_right bound _)

end OMA.R_Erdos30_erdos_30_R2_H1_R2_H2_R1_H2_R1
