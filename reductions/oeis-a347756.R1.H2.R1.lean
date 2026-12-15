import OMAReductions.R_oeis_a347756_R1

-- Reduction oeis-a347756.R1.H2.R1 of step oeis-a347756.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a347756_R1_H2_R1

open OMA.S_oeis_a347756 OMA.R_oeis_a347756_R1

/-- While c is missing, any term v above the cutoff (measured by v+1)
must be a double of a prime whose predecessor has already appeared. -/
def H1 : Prop := ∀ c n : ℕ, 29 ≤ c → ¬ c.Prime → Odd c → c ∉ terms n →
  ∀ v ∈ terms n, 4*c < 3*(v+1) →
    ∃ p : ℕ, p.Prime ∧ v = 2*p ∧ p-1 ∈ terms n

/-- A finite prime sieve independent of the greedy sequence. Eliminate
q with (3q-1)/2 prime and divisors of the first composite after each
Cunningham chain of length at least two crossing the cutoff. -/
def H2 : Prop := ∀ c : ℕ, 29 ≤ c → ¬ c.Prime → Odd c →
  ∃ q : ℕ, q.Prime ∧ 2*c < 3*q ∧ q < c ∧ ¬ ((3*q-1)/2).Prime ∧
    ∀ p : ℕ, 3*p ≤ 4*c → 4*c < 3*(2*p+1) →
      ∀ k : ℕ, 2 ≤ k → k < p →
        (∀ i < k, Nat.Prime (2^i*(p+1)-1)) →
        ¬ Nat.Prime (2^k*(p+1)-1) → ¬ q ∣ 2^k*(p+1)-1

-- Adapted to the closed form from firstKindTerm_odd_prime_witness.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f41304017133fccde6b8f5259c02a82e423942b5/reductions/CunninghamChain.infinitely_many_firstKind_chains.R1.H2.R1.lean#L75-L86 (via LTS Wiki)
lemma chain_limit (p k : ℕ) (hp : 2 < p)
    (chain : ∀ i < k, Nat.Prime (2^i*(p+1)-1)) : k < p := by
  by_contra! h
  have prime : p.Prime := by simpa using chain 0 (by omega)
  have ht := chain (p-1) (by omega)
  have hpow := Nat.ModEq.pow_card_sub_one_eq_one prime
    ((Nat.coprime_primes Nat.prime_two prime).mpr (by omega))
  have hsucc : p+1 ≡ 1 [MOD p] := by simp [Nat.ModEq]
  have hgt : 1 < (2:ℕ)^(p-1) := one_lt_pow₀ (by decide) (by omega)
  have hb := Nat.mul_le_mul_right (p+1) (show 2 ≤ (2:ℕ)^(p-1) by omega)
  have hmod : 2^(p-1)*(p+1)-1 + 1 ≡ 0 + 1 [MOD p] := by
    rw [Nat.sub_add_cancel (by omega)]
    simpa using hpow.mul hsucc
  have dvd := Nat.modEq_zero_iff_dvd.mp (Nat.ModEq.add_right_cancel' 1 hmod)
  rcases (Nat.dvd_prime ht).mp dvd with r | r <;> omega

/-- Go back from v along the prime doublings until just below the cutoff.
The first jump across the cutoff determines the interval for the seed. -/
lemma unwind (c n : ℕ) (hc : 29 ≤ c)
    (growth : ∀ v ∈ terms n, 4*c < 3*(v+1) →
      ∃ p : ℕ, p.Prime ∧ v = 2*p ∧ p-1 ∈ terms n)
    (v : ℕ) (hv : v ∈ terms n) (large : 4*c < 3*(v+1)) :
    ∃ p k : ℕ, 3*p ≤ 4*c ∧ 4*c < 3*(2*p+1) ∧ 1 ≤ k ∧
      (∀ i < k, Nat.Prime (2^i*(p+1)-1)) ∧ v+2 = 2^k*(p+1) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    obtain ⟨r,hr,eq,mem⟩ := growth v hv large
    by_cases small : 3*r ≤ 4*c
    · refine ⟨r,1,small,by omega,le_rfl,?_,by simp [eq]; omega⟩
      intro i hi
      simpa [show i = 0 by omega] using hr
    obtain ⟨p,k,lo,hi,hk,chain,last⟩ := ih (r-1) (by omega) mem (by omega)
    refine ⟨p,k+1,lo,hi,by omega,?_,?_⟩
    · intro i h
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ h) with l | rfl
      · exact chain i l
      rw [← last,show r-1+2-1 = r by omega]
      exact hr
    · rw [pow_succ',Nat.mul_assoc,← last]
      omega

lemma extend_terms (i : ℕ) (l : List ℕ) (k : ℕ) (hl : terms i = l)
    (ok : 0 < k ∧ k ∉ l ∧ k ≠ l.headD 0 + 1 ∧ Nat.gcd k (l.headD 0 + 1) ≠ 1)
    (first : ∀ m < k, ¬ (0 < m ∧ m ∉ l ∧ m ≠ l.headD 0 + 1 ∧ Nat.gcd m (l.headD 0 + 1) ≠ 1)) :
    terms (i+1) = k :: l := by
  rw [terms,hl,next_eq l k ok first]

lemma prefix14 : terms 14 = [9,26,12,8,3,14,6,2,5,94,46,22,10,4,1] := by
  have t8 := terms_8
  have t9 := extend_terms 8 _ 14 t8 (by decide) (by decide)
  have t10 := extend_terms 9 _ 3 t9 (by decide) (by decide)
  have t11 := extend_terms 10 _ 8 t10 (by decide) (by decide)
  have t12 := extend_terms 11 _ 12 t11 (by decide) (by decide)
  have t13 := extend_terms 12 _ 26 t12 (by decide) (by decide)
  have t14 := extend_terms 13 _ 9 t13 (by decide) (by decide)
  exact t14

lemma prefix15 : terms 15 = [15,9,26,12,8,3,14,6,2,5,94,46,22,10,4,1] := by
  have t14 := prefix14
  have t15 := extend_terms 14 _ 15 t14 (by decide) (by decide)
  exact t15

lemma prefix32 : terms 32 = [25,74,36,32,27,11,21,62,30,24,20,34,16,7,13,38,18,15,9,26,12,8,3,14,6,2,5,94,46,22,10,4,1] := by
  have t15 := prefix15
  have t16 := extend_terms 15 _ 18 t15 (by decide) (by decide)
  have t17 := extend_terms 16 _ 38 t16 (by decide) (by decide)
  have t18 := extend_terms 17 _ 13 t17 (by decide) (by decide)
  have t19 := extend_terms 18 _ 7 t18 (by decide) (by decide)
  have t20 := extend_terms 19 _ 16 t19 (by decide) (by decide)
  have t21 := extend_terms 20 _ 34 t20 (by decide) (by decide)
  have t22 := extend_terms 21 _ 20 t21 (by decide) (by decide)
  have t23 := extend_terms 22 _ 24 t22 (by decide) (by decide)
  have t24 := extend_terms 23 _ 30 t23 (by decide) (by decide)
  have t25 := extend_terms 24 _ 62 t24 (by decide) (by decide)
  have t26 := extend_terms 25 _ 21 t25 (by decide) (by decide)
  have t27 := extend_terms 26 _ 11 t26 (by decide) (by decide)
  have t28 := extend_terms 27 _ 27 t27 (by decide) (by decide)
  have t29 := extend_terms 28 _ 32 t28 (by decide) (by decide)
  have t30 := extend_terms 29 _ 36 t29 (by decide) (by decide)
  have t31 := extend_terms 30 _ 74 t30 (by decide) (by decide)
  have t32 := extend_terms 31 _ 25 t31 (by decide) (by decide)
  exact t32

/-- Cover a range of missing values using one explicit prefix. -/
lemma prefix_cover (c n m q : ℕ) (miss : c ∉ terms n) (seen : c ∈ terms m)
    (safe : ∀ v ∈ terms m, ¬ (2*q ≤ v+1 ∧ q ∣ v+1)) :
    ∀ v ∈ terms n, ¬ (2*q ≤ v+1 ∧ q ∣ v+1) := by
  have lt : n < m := lt_of_not_ge (fun h => miss (terms_mono h c seen))
  exact fun v h => safe v (terms_mono lt.le v h)

theorem main : H1 → H2 → OMA.R_oeis_a347756_R1.H2 := by
  intro growth sieve c n hc composite odd miss
  by_cases small : c < 29
  · have cases : c = 9 ∨ c = 15 ∨ c = 21 ∨ c = 25 ∨ c = 27 := by
      have e : ∀ a : Fin 29, 9 ≤ a.val → ¬ a.val.Prime → a.val % 2 = 1 →
          a.val = 9 ∨ a.val = 15 ∨ a.val = 21 ∨ a.val = 25 ∨ a.val = 27 := by decide
      exact e ⟨c,small⟩ hc composite (Nat.odd_iff.mp odd)
    rcases cases with rfl | rfl | rest
    · exact ⟨7,by decide,by decide,by decide,prefix_cover 9 n 14 7 miss
        (by rw [prefix14]; decide) (by rw [prefix14]; decide)⟩
    · exact ⟨13,by decide,by decide,by decide,prefix_cover 15 n 15 13 miss
        (by rw [prefix15]; decide) (by rw [prefix15]; decide)⟩
    · refine ⟨17,by decide,by omega,by omega,prefix_cover c n 32 17 miss ?_ ?_⟩
      · rw [prefix32]
        rcases rest with rfl | rfl | rfl <;> decide
      · rw [prefix32]; decide
  have hc' : 29 ≤ c := by omega
  obtain ⟨q,hq,lo,hi,hshort,hlong⟩ := sieve c hc' composite odd
  refine ⟨q,hq,by omega,hi,?_⟩
  intro v hv h
  obtain ⟨lower,dvd⟩ := h
  obtain ⟨p,k,a,b,hk,chain,eq⟩ :=
    unwind c n hc' (growth c n hc' composite odd miss) v hv (by omega)
  have notprime : ¬ (v+1).Prime := by
    intro pr
    rcases (Nat.dvd_prime pr).mp dvd with r | r <;> omega
  by_cases short : k = 1
  · have hp : p.Prime := by simpa using chain 0 hk
    rw [short,pow_one,Nat.mul_add,Nat.mul_one] at eq
    obtain ⟨t,ht⟩ := dvd
    have low : 2 ≤ t := by
      by_contra! h
      have := Nat.mul_le_mul_left q (show t ≤ 1 by omega)
      omega
    have high : t < 4 := by
      by_contra! h
      have := Nat.mul_le_mul_left q h
      omega
    rcases (show t = 2 ∨ t = 3 by omega) with rfl | rfl
    · omega
    · exact hshort (by rwa [show (3*q-1)/2 = p by omega])
  have ht := chain_limit p k (by omega) chain
  have last : 2^k*(p+1)-1 = v+1 := by omega
  exact hlong p a b k (by omega) ht chain (last ▸ notprime) (last ▸ dvd)

end OMA.R_oeis_a347756_R1_H2_R1
