import OMAReductions.R_Erdos417_erdos_417_parts_ii_R1

-- Reduction Erdos417.erdos_417.parts.ii.R1.H3.R2 of step Erdos417.erdos_417.parts.ii.R1.H3
-- Credit: @Falcury

namespace OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R2

open Nat Set Filter

/-- Global count suggested by Ford, The distribution of totients, §5,
(5.13)–(5.19) with d = 54. No restriction to a moving output window. -/
def H1 : Prop :=
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let G (x : ℝ) := {v : ℕ | (v : ℝ) ≤ x ∧ ∃ n : ℕ, 0 < n ∧
    v = 54 * totient n ∧ (∑ p ∈ n.primeFactors, (1 : ℝ) / p) ≤ 1 / 4 ∧
    ∀ m : ℕ, totient m = v ↔ m = 81*n ∨ m = 162*n}
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ x in atTop, c * (D x).ncard ≤ ((G x).ncard : ℝ)

/-- Elementary Euler product estimate for the rough part of the preimage. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → (∑ p ∈ n.primeFactors, (1 : ℝ) / p) ≤ 1 / 4 →
    3 * n ≤ 4 * totient n

/-- Very weak growth, for which even the values φ(p) = p-1 on primes suffice. -/
def H3 : Prop :=
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  Tendsto (fun k : ℕ => ((D ((3/2 : ℝ)^k)).ncard : ℝ) / (6/5 : ℝ)^k) atTop atTop

lemma rises {a : ℕ → ℝ} (ha : Tendsto a atTop atTop) :
    ∃ᶠ k in atTop, a k < a (k+1) := by
  apply frequently_atTop.mpr
  intro k
  by_contra! h
  have hb (m : ℕ) (hm : k ≤ m) : a m ≤ a k := by
    induction m, hm using Nat.le_induction with
    | base => exact le_rfl
    | succ m hm ih => exact (h m hm).trans ih
  obtain ⟨m, hm, hgt⟩ :=
    ((eventually_ge_atTop k).and (ha.eventually (eventually_gt_atTop (a k)))).exists
  exact (not_lt_of_ge (hb m hm)) hgt

lemma bounded_finite (x : ℝ) : {v : ℕ | (v : ℝ) ≤ x}.Finite := by
  exact (Set.finite_le_nat ⌊x⌋₊).subset fun _ hv => Nat.le_floor hv

theorem main : H1 → H2 → H3 → OMA.R_Erdos417_erdos_417_parts_ii_R1.H3 := by
  intro hford hphi hgrowth
  let D (x : ℝ) := totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  let G (x : ℝ) := {v : ℕ | (v : ℝ) ≤ x ∧ ∃ n : ℕ, 0 < n ∧
    v = 54 * totient n ∧ (∑ p ∈ n.primeFactors, (1 : ℝ) / p) ≤ 1 / 4 ∧
    ∀ m : ℕ, totient m = v ↔ m = 81*n ∨ m = 162*n}
  let E (x : ℝ) := (({v : ℕ | (v : ℝ) ≤ x} ∩ D (2*x)) \ D x) ∩
    {v : ℕ | x/2 < (v : ℝ)}
  let X (k : ℕ) := (3/2 : ℝ)^k
  let R (k : ℕ) := (6/5 : ℝ)^k
  obtain ⟨c, hc, hcount⟩ := hford
  change ∀ᶠ x in atTop, c * (D x).ncard ≤ ((G x).ncard : ℝ) at hcount
  change Tendsto (fun k => ((D (X k)).ncard : ℝ) / R k) atTop atTop at hgrowth
  have hX : Tendsto X atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 3/2)
  have hR (k : ℕ) : 0 < R k := by unfold R; positivity
  have hG : Tendsto (fun k => ((G (X k)).ncard : ℝ) / R k) atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [hX.eventually hcount, hgrowth.eventually (eventually_ge_atTop (b/c))]
      with k hk hb
    change b / c ≤ ((D (X k)).ncard : ℝ) / R k at hb
    rw [div_le_div_iff₀ hc (hR k)] at hb
    exact (le_div_iff₀ (hR k)).2 (hb.trans (by rw [mul_comm]; exact hk))
  refine ⟨c / 6, by positivity, frequently_atTop.2 ?_⟩
  intro A
  have hXs : Tendsto (fun k : ℕ => X (k+1)) atTop atTop := hX.comp (tendsto_add_atTop_nat 1)
  obtain ⟨k, hk, hck, ha, hone⟩ := ((rises hG).and_eventually
    ((hXs.eventually hcount).and ((hXs.eventually (eventually_ge_atTop A)).and
      (hXs.eventually (eventually_ge_atTop 1))))).exists
  refine ⟨X (k+1), ha, ?_⟩
  change 1 ≤ X (k+1) at hone
  have hx : X (k+1) = X k * (3/2) := pow_succ _ _
  have hr : R (k+1) = R k * (6/5) := pow_succ _ _
  have hsub : G (X (k+1)) ⊆ G (X k) ∪ E (X (k+1)) := by
    rintro v ⟨hv, hvw⟩
    by_cases h : (v : ℝ) ≤ X k
    · exact Or.inl ⟨h, hvw⟩
    obtain ⟨n, hn, rfl, hs, hf⟩ := hvw
    have hu : 81*n ≤ 2*(54*totient n) := by
      have := hphi n hn hs
      omega
    have hl : 3*(54*totient n) ≤ 2*(81*n) := by
      have := Nat.totient_le n
      omega
    have hu' : ((81*n : ℕ) : ℝ) ≤ 2*((54*totient n : ℕ) : ℝ) := by exact_mod_cast hu
    have hl' : 3*((54*totient n : ℕ) : ℝ) ≤ 2*((81*n : ℕ) : ℝ) := by exact_mod_cast hl
    have hbig : X (k+1) < ((81*n : ℕ) : ℝ) := by linarith
    right
    refine ⟨⟨⟨hv, 81*n, ⟨by omega, by linarith⟩, (hf _).2 (Or.inl rfl)⟩, ?_⟩, ?_⟩
    · rintro ⟨m, ⟨_, hm⟩, hmv⟩
      have hmn : 81*n ≤ m := by have := (hf m).1 hmv; omega
      exact (not_lt_of_ge ((Nat.cast_le.mpr hmn).trans hm)) hbig
    · change X (k+1)/2 < ((54*totient n : ℕ) : ℝ)
      linarith
  have hfg : (G (X k)).Finite := (bounded_finite _).subset fun _ hv => hv.1
  have hfe : (E (X (k+1))).Finite := (bounded_finite _).subset fun _ hv => hv.1.1.1
  have hcard : ((G (X (k+1))).ncard : ℝ) ≤ (G (X k)).ncard + ((E (X (k+1))).ncard : ℝ) := by
    exact_mod_cast (ncard_le_ncard hsub (hfg.union hfe)).trans (ncard_union_le _ _)
  have hd' : (D (X (k+1))).Finite :=
    ((bounded_finite (X (k+1))).subset (show {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ X (k+1)} ⊆ _
      from fun _ hm => hm.2)).image _
  have hdp' : 0 < ((D (X (k+1))).ncard : ℝ) := by
    exact_mod_cast (ncard_pos hd').2 ⟨totient 1, 1, ⟨le_rfl, by simpa using hone⟩, rfl⟩
  change ((G (X k)).ncard : ℝ) / R k < ((G (X (k+1))).ncard : ℝ) / R (k+1) at hk
  rw [hr, div_lt_div_iff₀ (hR k) (by positivity)] at hk
  rw [← mul_assoc, mul_right_comm] at hk
  have hinc := (mul_lt_mul_iff_left₀ (hR k)).mp hk
  change c / 6 ≤ ((E (X (k+1))).ncard : ℝ) / (D (X (k+1))).ncard
  apply (le_div_iff₀ hdp').2
  change c * ((D (X (k+1))).ncard : ℝ) ≤ ((G (X (k+1))).ncard : ℝ) at hck
  linarith

end OMA.R_Erdos417_erdos_417_parts_ii_R1_H3_R2
