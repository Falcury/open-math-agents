import OMAReductions.R_oeis_a000166_R1_H3_R4

/-! High odd exponents in the derangement problem. Each prime factor of
the index shift m = n−1 contributes at most k/6 copies, forcing m⁶ to
divide the derangement number. Use the signed period from A000166 to
test repeated primes, then normalize the base in the remaining case. -/

-- Reduction oeis-a000166.R1.H3.R4.H3.R1 of step oeis-a000166.R1.H3.R4.H3
-- Credit: @Falcury

namespace OMA.R_oeis_a000166_R1_H3_R4_H3_R1

open A000166

/-- A power dividing the index shift also divides the cofactor if
the prime power contributed by the exponent is sufficiently large. -/
theorem lift_cofactor {m c p r a k : ℕ} (hm : 0 < m) (ha : 1 < a)
    (hp : p.Prime) (hr : 0 < r) (hd : p^r ∣ m)
    (hs : m * p^r < p^k) (eq : m*c = a^k) : p^r ∣ c := by
  have pm : p ∣ m := (dvd_pow_self p hr.ne').trans hd
  have pa : p ∣ a := hp.dvd_of_dvd_pow (eq ▸ dvd_mul_of_dvd_left pm c : p ∣ a^k)
  have hc : c ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at eq
    exact (pow_ne_zero _ (by omega : a ≠ 0)) eq.symm
  have hv : p^(m.factorization p) ≤ m :=
    Nat.le_of_dvd hm (Nat.ordProj_dvd m p)
  have lt : m.factorization p + r < k := by
    by_contra! h
    have hu := Nat.pow_le_pow_right hp.pos h
    rw [pow_add] at hu
    exact hs.not_ge (hu.trans (Nat.mul_le_mul_right _ hv))
  have pk : p^k ∣ m*c := eq.symm ▸ pow_dvd_pow_of_dvd pa k
  have val := (hp.pow_dvd_iff_le_factorization (mul_ne_zero hm.ne' hc)).mp pk
  rw [Nat.factorization_mul hm.ne' hc, Finsupp.add_apply] at val
  exact (hp.pow_dvd_iff_le_factorization hc).mpr (by omega)

/-- Periodicity converts divisibility of the cofactor into a test
depending only on the modulus, including for nonprime moduli. -/
theorem residue {u z : ℕ} (hz : 0 < z) (hd : z ∣ u+1)
    (hc : z ∣ numDerangements u + numDerangements (u+1)) :
    (-1:ℤ)^(z-1) * numDerangements (z-1) ≡ 1 [ZMOD (z:ℤ)] := by
  obtain ⟨j,hj⟩ := hd
  have jp : j ≠ 0 := by intro h; rw [h, mul_zero] at hj; omega
  obtain ⟨t,rfl⟩ := Nat.exists_eq_succ_of_ne_zero jp
  have hu : u = z-1 + z*t := by rw [Nat.mul_succ] at hj; omega
  have l := signed_mod_multiple z (z-1) t
  rw [← hu] at l
  have h := signed_mod_multiple z 0 (t+1)
  rw [zero_add, ← hj, signedDerangements_zero] at h
  have add : ((numDerangements u : ℤ) + numDerangements (u+1)) ≡ 0 [ZMOD (z:ℤ)] := by
    rw [Int.modEq_zero_iff_dvd, ← Nat.cast_add]
    exact Int.natCast_dvd_natCast.mpr hc
  apply l.symm.trans
  refine Int.ModEq.trans ?_ h
  rw [Int.modEq_iff_dvd, pow_succ]
  rw [Int.modEq_zero_iff_dvd] at add
  rw [show (-1:ℤ)^u * -1 * numDerangements (u+1) - (-1:ℤ)^u * numDerangements u =
      -((-1:ℤ)^u) * ((numDerangements u:ℤ) + numDerangements (u+1)) by ring]
  exact dvd_mul_of_dvd_right add _

set_option maxHeartbeats 2000000 in
theorem tiny : ∀ p : Fin 64, p.val.Prime →
    ((-1:ℤ)^(p.val-1) * numDerangements (p.val-1) ≡ 1 [ZMOD (p.val:ℤ)]) →
    p.val = 3 ∨ p.val = 11 := by decide +kernel

theorem exp_bound {n k : ℕ} (big : 10000 < n) (lt : n < 2^k) :
    14 ≤ k ∧ n * 121 < 3^k := by
  have hk : 14 ≤ k := by
    by_contra! h
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show k ≤ 13 by omega)
    norm_num at this
    omega
  refine ⟨hk, ?_⟩
  have growth : 2^k * 121 ≤ 3^k := by
    clear lt
    induction k, hk using Nat.le_induction with
    | base => decide
    | succ k h ih =>
      rw [pow_succ, pow_succ]
      omega
  omega

theorem small_caps {u a k : ℕ} (ha : 1 < a)
    (hs : (u+2) * 121 < 3^k) (eq : numDerangements (u+2) = a^k) :
    ¬ 27 ∣ u+1 ∧ ¬ 121 ∣ u+1 := by
  rw [numDerangements_add_two] at eq
  constructor
  · intro hd
    have hc := lift_cofactor (by omega : 0 < u+1) ha Nat.prime_three
      (by decide : 0 < 3) hd (by norm_num; omega) eq
    exact (by decide +kernel : ¬ ((-1:ℤ)^26 * numDerangements 26 ≡ 1 [ZMOD 27]))
      (residue (by decide : 0 < 27) hd hc)
  · intro hd
    have hi := Nat.pow_le_pow_left (by decide : 3 ≤ 11) k
    have hc := lift_cofactor (by omega : 0 < u+1) ha (by decide : Nat.Prime 11)
      (by decide : 0 < 2) hd (by norm_num; omega) eq
    exact (by decide +kernel : ¬ ((-1:ℤ)^120 * numDerangements 120 ≡ 1 [ZMOD 121]))
      (residue (by decide : 0 < 121) hd hc)

/-- For every index prime the exponent budget is at most one sixth
of k. This bound needs no classification of large exceptional primes. -/
theorem budget {m k : ℕ} (hm : 0 < m) (hk : 14 ≤ k) (lt : m < 2^k)
    (caps : ¬ 27 ∣ m ∧ ¬ 121 ∣ m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m →
       (-1:ℤ)^(p-1) * numDerangements (p-1) ≡ 1 [ZMOD (p:ℤ)])
    (p r : ℕ) (hp : p.Prime) (hd : p^r ∣ m) : 6*r ≤ k := by
  by_cases hr : r = 0
  · omega
  by_cases h : p < 64
  · have pm := (dvd_pow_self p hr).trans hd
    have t : p = 3 ∨ p = 11 := tiny ⟨p,h⟩ hp (supp p hp pm)
    rcases t with rfl | rfl
    · by_contra! h
      exact caps.1 ((pow_dvd_pow 3 (show 3 ≤ r by omega)).trans hd)
    · by_contra! h
      exact caps.2 ((pow_dvd_pow 11 (show 2 ≤ r by omega)).trans hd)
  · have hi : 2^(6*r) < 2^k := by
      rw [pow_mul]
      exact lt_of_le_of_lt ((Nat.pow_le_pow_left (by omega : 2^6 ≤ p) r).trans
        (Nat.le_of_dvd hm hd)) lt
    exact le_of_not_gt fun bad => hi.not_ge (Nat.pow_le_pow_right (by decide) bad.le)

theorem sixth {m a k : ℕ} (hm : 0 < m) (ha : 1 < a) (hmk : m ∣ a^k)
    (cap : ∀ p r : ℕ, p.Prime → p^r ∣ m → 6*r ≤ k) : m^6 ∣ a^k := by
  apply (Nat.factorization_le_iff_dvd (pow_ne_zero _ hm.ne')
    (pow_ne_zero _ (by omega : a ≠ 0))).mp
  intro p
  rw [Nat.factorization_pow, Nat.factorization_pow, Finsupp.smul_apply,
    Finsupp.smul_apply, smul_eq_mul, smul_eq_mul]
  by_cases hp : p.Prime
  · by_cases pd : p ∣ m
    · have ad := hp.dvd_of_dvd_pow (pd.trans hmk)
      have ha1 := hp.factorization_pos_of_dvd (by omega : a ≠ 0) ad
      exact (cap p _ hp (Nat.ordProj_dvd m p)).trans (Nat.le_mul_of_pos_right _ ha1)
    · simp [Nat.factorization_eq_zero_of_not_dvd pd]
  · simp [Nat.factorization_eq_zero_of_not_prime m hp]

theorem beyond {m : ℕ} (hm : 99 < m) (caps : ¬ 27 ∣ m ∧ ¬ 121 ∣ m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m →
       (-1:ℤ)^(p-1) * numDerangements (p-1) ≡ 1 [ZMOD (p:ℤ)]) :
    ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ 64 ≤ p := by
  by_contra! h
  have div : m ∣ 99 := by
    apply (Nat.dvd_iff_prime_pow_dvd_dvd 99 m).mpr
    intro p r hp hd
    by_cases hr : r = 0
    · simp [hr]
    have pm := (dvd_pow_self p hr).trans hd
    have t : p = 3 ∨ p = 11 := tiny ⟨p,h p hp pm⟩ hp (supp p hp pm)
    rcases t with rfl | rfl
    · have hlt : r < 3 := lt_of_not_ge fun ge => caps.1 ((pow_dvd_pow 3 ge).trans hd)
      exact (pow_dvd_pow 3 (show r ≤ 2 by omega)).trans (by decide)
    · have hlt : r < 2 := lt_of_not_ge fun ge => caps.2 ((pow_dvd_pow 11 ge).trans hd)
      exact (pow_dvd_pow 11 (show r ≤ 1 by omega)).trans (by decide)
  exact hm.not_ge (Nat.le_of_dvd (by decide) div)

/-- If no large prime is repeated, the full index shift divides
three times the base. Only the prime three can cost a factor. -/
theorem base_div {m a k : ℕ} (hm : m ∣ a^k)
    (caps : ¬ 27 ∣ m ∧ ¬ 121 ∣ m)
    (supp : ∀ p : ℕ, p.Prime → p ∣ m →
       (-1:ℤ)^(p-1) * numDerangements (p-1) ≡ 1 [ZMOD (p:ℤ)])
    (simple : ∀ p : ℕ, p.Prime → 64 ≤ p → ¬ p^2 ∣ m) : m ∣ 3*a := by
  apply (Nat.dvd_iff_prime_pow_dvd_dvd (3*a) m).mpr
  intro p r hp hd
  by_cases hr : r = 0
  · simp [hr]
  have pm := (dvd_pow_self p hr).trans hd
  have pa := hp.dvd_of_dvd_pow (pm.trans hm)
  by_cases h : 2 ≤ r
  · have ps := (pow_dvd_pow p h).trans hd
    have low : p < 64 := lt_of_not_ge fun ge => simple p hp ge ps
    have alt : p = 3 ∨ p = 11 := tiny ⟨p,low⟩ hp (supp p hp pm)
    rcases alt with rfl | rfl
    · have hlt : r < 3 := lt_of_not_ge fun ge => caps.1 ((pow_dvd_pow 3 ge).trans hd)
      rw [show r = 2 by omega, pow_two]
      exact Nat.mul_dvd_mul_left _ pa
    · exact caps.2 ps |>.elim
  · rw [show r = 1 by omega, pow_one]
    exact dvd_mul_of_dvd_right pa _

/-- A repeated large prime must pass a test at its square as well
as at the prime. Retain the original power question only on these indices. -/
def H1 : Prop :=
  ∀ n a k : ℕ, 10000 < n → Even n → k.Prime → Odd k → n < 2^k → 1 < a →
    (∀ p : ℕ, p.Prime → p ∣ n-1 →
      (-1:ℤ)^(p-1) * numDerangements (p-1) ≡ 1 [ZMOD (p:ℤ)]) →
    ¬ 27 ∣ n-1 → ¬ 121 ∣ n-1 → (n-1)^6 ∣ numDerangements n →
    (∃ p : ℕ, p.Prime ∧ 64 ≤ p ∧ p^2 ∣ n-1 ∧
      (-1:ℤ)^(p^2-1) * numDerangements (p^2-1) ≡ 1 [ZMOD ((p^2:ℕ):ℤ)]) →
    numDerangements n ≠ a^k

/-- Without a repeated large prime, remove the known sixth power.
The remaining equation uses b = 3a/(n−1), an integer. -/
def H2 : Prop :=
  ∀ n k : ℕ, 10000 < n → Even n → k.Prime → Odd k → n < 2^k →
    (∀ p : ℕ, p.Prime → p ∣ n-1 →
      (-1:ℤ)^(p-1) * numDerangements (p-1) ≡ 1 [ZMOD (p:ℤ)]) →
    ¬ 27 ∣ n-1 → ¬ 121 ∣ n-1 → (n-1)^6 ∣ numDerangements n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n-1 ∧ 64 ≤ p) →
    (∀ p : ℕ, p.Prime → 64 ≤ p → ¬ p^2 ∣ n-1) →
    ∀ b : ℕ, 3^k * (numDerangements n / (n-1)^6) ≠ (n-1)^(k-6)*b^k

theorem main : H1 → H2 → OMA.R_oeis_a000166_R1_H3_R4.H3 := by
  intro repeated simple n a k big even prime odd lt ha supp eq
  obtain ⟨u,rfl⟩ : ∃ u : ℕ, n = u+2 := ⟨n-2, by omega⟩
  have pm : 0 < u+1 := by omega
  obtain ⟨hk,hs⟩ := exp_bound big lt
  have caps := small_caps ha hs eq
  have hmk : u+1 ∣ a^k := by rw [← eq, numDerangements_add_two]; exact dvd_mul_right _ _
  have cap := budget pm hk (show u+1 < 2^k by omega) caps supp
  have high : (u+1)^6 ∣ numDerangements (u+2) := by
    rw [eq]
    exact sixth pm ha hmk cap
  by_cases multi : ∃ p : ℕ, p.Prime ∧ 64 ≤ p ∧ p^2 ∣ u+1
  · obtain ⟨p,hp,ge,ps⟩ := multi
    apply repeated _ _ _ big even prime odd lt ha supp caps.1 caps.2 high _ eq
    refine ⟨p,hp,ge,ps,residue (by positivity : 0 < p^2) ps ?_⟩
    rw [numDerangements_add_two, show (u+1)^6 = (u+1)*(u+1)^5 by ring] at high
    exact ps.trans ((dvd_pow_self _ (by decide : 5 ≠ 0)).trans
      ((Nat.mul_dvd_mul_iff_left pm).mp high))
  · push Not at multi
    obtain ⟨b,hb⟩ := base_div hmk caps supp multi
    have large := beyond (by omega : 99 < u+1) caps supp
    apply simple _ _ big even prime odd lt supp caps.1 caps.2 high large multi b
    change 3^k * (numDerangements (u+2) / (u+1)^6) = (u+1)^(k-6)*b^k
    apply Nat.eq_of_mul_eq_mul_left (by positivity : 0 < (u+1)^6)
    rw [mul_left_comm, Nat.mul_div_cancel' high, eq, ← mul_pow, hb, mul_pow,
      ← mul_assoc, ← pow_add, Nat.add_sub_of_le (by omega : 6 ≤ k)]

end OMA.R_oeis_a000166_R1_H3_R4_H3_R1
