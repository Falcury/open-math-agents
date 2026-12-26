import OMAReductions.R_OeisA1157_conjecture_R1_H2_R1

-- Reduction OeisA1157.conjecture.R1.H2.R1.H1.R2
-- Credit: @Falcury

/-!
For fixed even inputs with unequal two-adic valuations, at most two exponents
can give a collision. Neither candidate requires any higher divisor sums to
compute. For even k use the two-adic valuation of the odd divisor count, and
for odd k use that of the ordinary divisor sum. Divide the absolute difference
of these valuations by the difference in the input valuations.

The local computations use a doubling identity for even powers and a rectangle
of geometric sums with the two factors interchanged for odd powers.
-/

namespace OMA.R_OeisA1157_conjecture_R1_H2_R1_H1_R2

open ArithmeticFunction Finset

lemma geo_pos {r : ℕ} (hr : 0 < r) (x : ℕ) : 0 < ∑ i ∈ range r, x^i := by
  exact sum_pos' (fun _ _ => Nat.zero_le _) ⟨0,mem_range.mpr hr,by simp⟩

lemma geo_odd {x r : ℕ} (hx : x % 2 = 1) (hr : r % 2 = 1) :
    (∑ i ∈ range r, x^i).factorization 2 = 0 := by
  have h : (∑ i ∈ range r, x^i) ≡ r [MOD 2] := by
    clear hr
    induction r with
    | zero => simp [Nat.ModEq]
    | succ r ih =>
      rw [sum_range_succ]
      exact ih.add (by simpa using (show x ≡ 1 [MOD 2] from hx).pow r)
  apply Nat.factorization_eq_zero_of_not_dvd
  unfold Nat.ModEq at h
  omega

lemma geo_two {x r : ℕ} (hx : x % 4 = 1) (hr : 0 < r) :
    (∑ i ∈ range r, x^i).factorization 2 = r.factorization 2 := by
  induction r using Nat.strong_induction_on with
  | h r ih =>
    by_cases ho : r % 2 = 1
    · rw [geo_odd (by omega : x % 2 = 1) ho, Nat.factorization_eq_zero_of_not_dvd (by omega : ¬2 ∣ r)]
    obtain ⟨s,rfl⟩ : ∃ s, r = s+s := ⟨r/2, by omega⟩
    have hs : 0 < s := by omega
    have he : x^s ≡ 1 [MOD 4] := by
      simpa using (show x ≡ 1 [MOD 4] from hx).pow s
    unfold Nat.ModEq at he
    obtain ⟨a,ha,ha'⟩ : ∃ a : ℕ, 1 + x^s = 2*a ∧ ¬2 ∣ a :=
      ⟨(1+x^s)/2, by omega, by omega⟩
    have eg : (∑ i ∈ range (s+s), x^i) = (1 + x^s) * ∑ i ∈ range s, x^i := by
      rw [sum_range_add, add_mul, one_mul, Finset.mul_sum]
      simp only [pow_add]
    rw [eg, ha, show s+s = 2*s by omega,
      Nat.factorization_mul (by omega : 2*a ≠ 0) (geo_pos hs x).ne',
      Nat.factorization_mul (by decide : 2 ≠ 0) (by omega : a ≠ 0),
      Nat.factorization_mul (by decide : 2 ≠ 0) hs.ne']
    simp only [Finsupp.add_apply, Nat.factorization_eq_zero_of_not_dvd ha', add_zero,
      ih s (by omega) hs]

lemma geo_swap {p k r : ℕ} (hp : 1 < p) (hpo : p % 2 = 1)
    (hk : k % 2 = 1) (hr : 0 < r) :
    (∑ i ∈ range r, (p^k)^i).factorization 2 = (∑ i ∈ range r, p^i).factorization 2 := by
  have hk' : 0 < k := by omega
  have he : (∑ i ∈ range r, (p^k)^i) * (∑ i ∈ range k, p^i) =
      (∑ i ∈ range k, (p^r)^i) * (∑ i ∈ range r, p^i) := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < p-1 by omega)
    rw [mul_assoc, mul_assoc (∑ i ∈ range k, (p^r)^i),
      geom_sum_mul_of_one_le hp.le k, geom_sum_mul_of_one_le hp.le r,
      geom_sum_mul_of_one_le (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ p^k),
      geom_sum_mul_of_one_le (by exact Nat.succ_le_of_lt (by positivity) : 1 ≤ p^r), ← pow_mul, ← pow_mul, Nat.mul_comm k r]
  have h := congrArg (fun z : ℕ => z.factorization 2) he
  have hpr : p^r % 2 = 1 := by rw [Nat.pow_mod, hpo, one_pow]; decide
  simp only [Nat.factorization_mul (geo_pos hr (p^k)).ne' (geo_pos hk' p).ne',
    Nat.factorization_mul (geo_pos hk' (p^r)).ne' (geo_pos hr p).ne',
    Finsupp.add_apply, geo_odd hpo hk, geo_odd hpr hk, zero_add, add_zero] at h
  exact h

lemma sigma_val {n k : ℕ} (hn : 0 < n) (hk : 0 < k) :
    (sigma k n).factorization 2 = ∑ p ∈ n.primeFactors.erase 2,
      (∑ i ∈ range (n.factorization p+1), (p^k)^i).factorization 2 := by
  let G := fun p : ℕ => ∑ i ∈ range (n.factorization p+1), (p^k)^i
  have he : sigma k n = ∏ p ∈ n.primeFactors, G p := by
    rw [sigma_eq_prod_primeFactors_sum_range_factorization_pow_mul hn.ne']
    refine prod_congr rfl fun p _ => sum_congr rfl fun i _ => ?_
    rw [← pow_mul, Nat.mul_comm]
  have h2 : (G 2).factorization 2 = 0 := by
    apply Nat.factorization_eq_zero_of_not_dvd
    unfold G
    rw [sum_range_succ', pow_zero]
    have hd : 2 ∣ ∑ i ∈ range (n.factorization 2), (2^k)^(i+1) := by
      exact dvd_sum fun i _ => (dvd_pow_self 2 hk.ne').trans (dvd_pow_self _ (by omega))
    omega
  rw [he, Nat.factorization_prod_apply (fun p _ => (geo_pos (by omega) (p^k)).ne')]
  symm
  apply sum_subset (erase_subset _ _)
  intro p hp hnp
  have heq : p = 2 := Classical.byContradiction fun h => hnp (mem_erase.mpr ⟨h,hp⟩)
  subst p
  exact h2

lemma val_even {n k : ℕ} (hn : 0 < n) (hk : 0 < k) (he : Even k) :
    (sigma k n).factorization 2 =
      ∑ p ∈ n.primeFactors.erase 2, (n.factorization p+1).factorization 2 := by
  rw [sigma_val hn hk]
  refine sum_congr rfl fun p hp => geo_two ?_ (by omega)
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  have ho := (Nat.prime_of_mem_primeFactors hp).odd_of_ne_two hne
  have h : p^2 % 4 = 1 := by
    obtain ⟨a,ha⟩ := ho
    rw [ha, show (2*a+1)^2 = 1 + 4*(a*a+a) by ring, Nat.add_mul_mod_self_left]
  obtain ⟨a,rfl⟩ := he
  rw [← two_mul, pow_mul, Nat.pow_mod, h, one_pow]; decide

lemma val_odd {n k : ℕ} (hn : 0 < n) (hk : k % 2 = 1) :
    (sigma k n).factorization 2 = (sigma 1 n).factorization 2 := by
  rw [sigma_val hn (by omega : 0 < k), sigma_val hn (by decide : 0 < 1)]
  refine sum_congr rfl fun p hp => ?_
  obtain ⟨hne,hp⟩ := mem_erase.mp hp
  have h := Nat.prime_of_mem_primeFactors hp
  simp only [pow_one]
  exact geo_swap h.one_lt (Nat.odd_iff.mp (h.odd_of_ne_two hne)) hk (by omega)

lemma force {n m k : ℕ} (hn : 0 < n) (hm : 0 < m)
    (hne : n.factorization 2 ≠ m.factorization 2)
    (eq : sigma k n * m^k = sigma k m * n^k) :
    Nat.dist ((sigma k n).factorization 2) ((sigma k m).factorization 2) /
      Nat.dist (n.factorization 2) (m.factorization 2) = k := by
  have h := congrArg (fun z : ℕ => z.factorization 2) eq
  simp only [Nat.factorization_mul ((sigma_pos_iff (k := k)).mpr hn).ne' (pow_ne_zero k hm.ne'),
    Nat.factorization_mul ((sigma_pos_iff (k := k)).mpr hm).ne' (pow_ne_zero k hn.ne'),
    Nat.factorization_pow, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at h
  have hd : Nat.dist ((sigma k n).factorization 2) ((sigma k m).factorization 2) =
      Nat.dist (k*n.factorization 2) (k*m.factorization 2) := by
    unfold Nat.dist
    omega
  rw [hd, Nat.dist_mul_left, Nat.mul_div_cancel _ (by unfold Nat.dist; omega)]

def H1 : Prop :=
  ∀ n m : ℕ,
    let A := fun x : ℕ => ∑ p ∈ x.primeFactors.erase 2, (x.factorization p+1).factorization 2
    let k := Nat.dist (A n) (A m) / Nat.dist (n.factorization 2) (m.factorization 2)
    Even k → 2 ≤ k → 0 < n → 0 < m → 2 ∣ n → 2 ∣ m →
    n.factorization 2 ≠ m.factorization 2 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (k * (m.factorization p - n.factorization p)) ∣ sigma k (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (k * (n.factorization p - m.factorization p)) ∣ sigma k (n / p ^ n.factorization p)) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

def H2 : Prop :=
  ∀ n m : ℕ,
    let A := fun x : ℕ => (sigma 1 x).factorization 2
    let k := Nat.dist (A n) (A m) / Nat.dist (n.factorization 2) (m.factorization 2)
    k % 2 = 1 → 2 ≤ k → 0 < n → 0 < m → 2 ∣ n → 2 ∣ m →
    n.factorization 2 ≠ m.factorization 2 →
    ¬ n ∣ m → ¬ m ∣ n → n.primeFactors ≠ m.primeFactors →
    2 ≤ n.primeFactors.card → 2 ≤ m.primeFactors.card →
    (∀ p ∈ n.primeFactors, p ∈ m.primeFactors → n.factorization p ≠ m.factorization p) →
    (∀ p : ℕ, p.Prime → n.factorization p < m.factorization p →
      p ^ (k * (m.factorization p - n.factorization p)) ∣ sigma k (m / p ^ m.factorization p)) →
    (∀ p : ℕ, p.Prime → m.factorization p < n.factorization p →
      p ^ (k * (n.factorization p - m.factorization p)) ∣ sigma k (n / p ^ n.factorization p)) →
    sigma k n * m ^ k ≠ sigma k m * n ^ k

theorem main : H1 → H2 → OMA.R_OeisA1157_conjecture_R1_H2_R1.H1 := by
  intro h₁ h₂ k n m hk hn hm dn dm ne a b c d e f g h eq
  have key := force hn hm ne eq
  by_cases ev : Even k
  · rw [val_even hn (by omega) ev, val_even hm (by omega) ev] at key
    specialize h₁ n m
    dsimp only at h₁
    rw [key] at h₁
    exact h₁ ev hk hn hm dn dm ne a b c d e f g h eq
  · have ho : k % 2 = 1 := by rw [Nat.even_iff] at ev; omega
    rw [val_odd hn ho, val_odd hm ho] at key
    specialize h₂ n m
    dsimp only at h₂
    rw [key] at h₂
    exact h₂ ho hk hn hm dn dm ne a b c d e f g h eq

end OMA.R_OeisA1157_conjecture_R1_H2_R1_H1_R2
