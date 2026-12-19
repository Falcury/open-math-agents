import OMAReductions.R_oeis_a236439_R1

-- Reduction oeis-a236439.R1.H2.R1 of step oeis-a236439.R1.H2
-- Credit: @Falcury
-- Source: https://oeis.org/A236440/b236440.txt (candidate indices for the search)
-- The 200 tabulated indices give shifted-prime representations for
-- 1001 through 131222 except for the following 23 inputs. This search
-- only motivates H2. The exceptional totients are checked below.

namespace OMA.R_oeis_a236439_R1_H2_R1

open OMA.S_oeis_a236439

private lemma shifted {m p n : ℕ} (hp : p.Prime) (hm : (q m ^ 2 + r m ^ 2).Prime)
    (h : (2 < p ∧ p < n ∧ 2 * n = 2 * m + p + 1) ∨
      (2 < p ∧ 2 * p < n ∧ 2 * n = 2 * m + 3 * p + 1) ∨
      (3 < p ∧ 3 * p < n ∧ n = m + 2 * p + 1)) :
    ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧ 2 * m = 2 * k + Nat.totient (n - k) ∧
      (q m ^ 2 + r m ^ 2).Prime := by
  rcases h with ⟨hl, hu, he⟩ | ⟨hl, hu, he⟩ | ⟨hl, hu, he⟩
  · refine ⟨n - p, m, by omega, by omega, ?_, hm⟩
    rw [Nat.sub_sub_self hu.le, Nat.totient_prime hp]
    omega
  · refine ⟨n - 2 * p, m, by omega, by omega, ?_, hm⟩
    have hc : Nat.Coprime 2 p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hl)).symm
    rw [Nat.sub_sub_self hu.le, Nat.totient_mul hc, Nat.totient_prime hp,
      Nat.totient_prime Nat.prime_two]
    omega
  · refine ⟨n - 3 * p, m, by omega, by omega, ?_, hm⟩
    have hc : Nat.Coprime 3 p := (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by decide) hl)).symm
    rw [Nat.sub_sub_self hu.le, Nat.totient_mul hc, Nat.totient_prime hp,
      Nat.totient_prime (by decide : Nat.Prime 3)]
    omega

private lemma peel {p t : ℕ} (h : Nat.Prime p) :
    Nat.totient (p * t) = (if p ∣ t then p else p - 1) * Nat.totient t := by
  split
  · exact Nat.totient_mul_of_prime_of_dvd h (by assumption)
  · exact Nat.totient_mul_of_prime_of_not_dvd h (by assumption)

set_option maxHeartbeats 1400000 in
private lemma exceptional (n : ℕ) (h : n ∈ [1027, 1061, 1181, 1204, 1265, 1319, 1330, 1335, 1342, 1357, 1360,
      1429, 1467, 1510, 1567, 1633, 1974, 2868, 3198, 3297, 4125, 4818, 4978])
    (ha : (q 559 ^ 2 + r 559 ^ 2).Prime) (hb : (q 1077 ^ 2 + r 1077 ^ 2).Prime)
    (hc : (q 1386 ^ 2 + r 1386 ^ 2).Prime) :
    ∃ k m : ℕ, 0 < k ∧ k + 2 < n ∧ 2 * m = 2 * k + Nat.totient (n - k) ∧
      (q m ^ 2 + r m ^ 2).Prime := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · refine ⟨487, 559, by decide, by decide, ?_, ha⟩
    rw [show 1027 - 487 = (2 * (2 * (3 * (3 * (3 * (5 * 1)))))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨415, 559, by decide, by decide, ?_, ha⟩
    rw [show 1061 - 415 = (2 * (17 * (19 * 1))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨1061, 1077, by decide, by decide, ?_, hb⟩
    rw [show 1181 - 1061 = (2 * (2 * (2 * (3 * (5 * 1))))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨241, 559, by decide, by decide, ?_, ha⟩
    rw [show 1204 - 241 = (3 * (3 * (107 * 1))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨1017, 1077, by decide, by decide, ?_, hb⟩
    rw [show 1265 - 1017 = (2 * (2 * (2 * (31 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨367, 559, by decide, by decide, ?_, ha⟩
    rw [show 1319 - 367 = (2 * (2 * (2 * (7 * (17 * 1))))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨295, 559, by decide, by decide, ?_, ha⟩
    rw [show 1330 - 295 = (3 * (3 * (5 * (23 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨1029, 1077, by decide, by decide, ?_, hb⟩
    rw [show 1335 - 1029 = (2 * (3 * (3 * (17 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨271, 559, by decide, by decide, ?_, ha⟩
    rw [show 1342 - 271 = (3 * (3 * (7 * (17 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨403, 559, by decide, by decide, ?_, ha⟩
    rw [show 1357 - 403 = (2 * (3 * (3 * (53 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨247, 559, by decide, by decide, ?_, ha⟩
    rw [show 1360 - 247 = (3 * (7 * (53 * 1))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨439, 559, by decide, by decide, ?_, ha⟩
    rw [show 1429 - 439 = (2 * (3 * (3 * (5 * (11 * 1))))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨319, 559, by decide, by decide, ?_, ha⟩
    rw [show 1467 - 319 = (2 * (2 * (7 * (41 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨717, 1077, by decide, by decide, ?_, hb⟩
    rw [show 1510 - 717 = (13 * (61 * 1)) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨391, 559, by decide, by decide, ?_, ha⟩
    rw [show 1567 - 391 = (2 * (2 * (2 * (3 * (7 * (7 * 1)))))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨379, 559, by decide, by decide, ?_, ha⟩
    rw [show 1633 - 379 = (2 * (3 * (11 * (19 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨633, 1077, by decide, by decide, ?_, hb⟩
    rw [show 1974 - 633 = (3 * (3 * (149 * 1))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨1146, 1386, by decide, by decide, ?_, hc⟩
    rw [show 2868 - 1146 = (2 * (3 * (7 * (41 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨21, 1077, by decide, by decide, ?_, hb⟩
    rw [show 3198 - 21 = (3 * (3 * (353 * 1))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨7, 559, by decide, by decide, ?_, ha⟩
    rw [show 3297 - 7 = (2 * (5 * (7 * (47 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨15, 559, by decide, by decide, ?_, ha⟩
    rw [show 4125 - 15 = (2 * (3 * (5 * (137 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨762, 1386, by decide, by decide, ?_, hc⟩
    rw [show 4818 - 762 = (2 * (2 * (2 * (3 * (13 * (13 * 1)))))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide
  · refine ⟨670, 1386, by decide, by decide, ?_, hc⟩
    rw [show 4978 - 670 = (2 * (2 * (3 * (359 * 1)))) by decide]
    simp (disch := norm_num) only [peel, Nat.totient_one]
    decide

/-- Only three independent partition norm certificates are needed for the exceptions. -/
def H1 : Prop :=
  (q 559 ^ 2 + r 559 ^ 2).Prime ∧ (q 1077 ^ 2 + r 1077 ^ 2).Prime ∧
    (q 1386 ^ 2 + r 1386 ^ 2).Prime

/-- An additive problem on A236440 and primes. There is no totient constraint. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → n ∉ [1027, 1061, 1181, 1204, 1265, 1319, 1330, 1335, 1342, 1357, 1360,
      1429, 1467, 1510, 1567, 1633, 1974, 2868, 3198, 3297, 4125, 4818, 4978] →
    ∃ m p : ℕ, Nat.Prime p ∧ (q m ^ 2 + r m ^ 2).Prime ∧
      ((2 < p ∧ p < n ∧ 2 * n = 2 * m + p + 1) ∨
      (2 < p ∧ 2 * p < n ∧ 2 * n = 2 * m + 3 * p + 1) ∨
      (3 < p ∧ 3 * p < n ∧ n = m + 2 * p + 1))

theorem main : H1 → H2 → OMA.R_oeis_a236439_R1.H2 := by
  intro h1 h2 n hn
  by_cases h : n ∈ [1027, 1061, 1181, 1204, 1265, 1319, 1330, 1335, 1342, 1357, 1360,
      1429, 1467, 1510, 1567, 1633, 1974, 2868, 3198, 3297, 4125, 4818, 4978]
  · exact exceptional n h h1.1 h1.2.1 h1.2.2
  obtain ⟨m, p, hp, hm, he⟩ := h2 n hn h
  exact shifted hp hm he

end OMA.R_oeis_a236439_R1_H2_R1
