import OMAReductions.R_oeis_a223942_R1

-- Reduction oeis-a223942.R1.H2.R1 of step oeis-a223942.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a223942_R1_H2_R1

/-- Adapted from @GearoidDC, oeis-a223942.R2 (PR 174681), retaining minimality.
Least positive escape from the subgroup defined by x^e = 1.
The Euclidean division argument gives q(q-1) ≤ p. -/
theorem small_prime_outside_power_kernel {p e : ℕ} (hp : p.Prime)
    (hex : ∃ n : ℕ, 0 < n ∧ n < p ∧ (n : ZMod p) ^ e ≠ 1) :
    ∃ q : ℕ, q.Prime ∧ q < p ∧ (q : ZMod p) ^ e ≠ 1 ∧ (∀ b : ℕ, 0 < b → b < q → (b : ZMod p) ^ e = 1) ∧ q * (q - 1) ≤ p := by
  classical
  let q := Nat.find hex
  obtain ⟨hq0, hqp, hbad⟩ := Nat.find_spec hex
  change 0 < q at hq0
  change q < p at hqp
  change (q : ZMod p) ^ e ≠ 1 at hbad
  have hq2 : 2 ≤ q := by
    by_contra! h
    have h1 : q = 1 := by omega
    simp [h1] at hbad
  have good (m : ℕ) (hm : 0 < m) (hmq : m < q) : (m : ZMod p) ^ e = 1 := by
    by_contra h
    exact Nat.find_min hex hmq ⟨hm, hmq.trans hqp, h⟩
  have hprime : q.Prime := by
    refine Nat.prime_def_lt'.mpr ⟨hq2, ?_⟩
    rintro a ha haq ⟨b, hb⟩
    have hb0 : 0 < b := by by_contra! hz; simp_all
    have hbq : b < q := by nlinarith
    apply hbad
    rw [hb, Nat.cast_mul, mul_pow, good a (by omega) haq, good b hb0 hbq, one_mul]
  refine ⟨q, hprime, hqp, hbad, good, ?_⟩
  have hrlt := Nat.mod_lt p hq0
  have hrpos : 0 < p % q := by
    by_contra! hz
    have hd := Nat.dvd_of_mod_eq_zero (by omega : p % q = 0)
    exact (ne_of_lt hqp) ((Nat.prime_dvd_prime_iff_eq hprime hp).mp hd)
  let t := p / q + 1
  let b := q - p % q
  have hb : 0 < b := by dsimp [b]; omega
  have hbq : b < q := by dsimp [b]; omega
  have hdiv := Nat.mod_add_div p q
  have hprod : q * t = p + b := by dsimp [t,b]; rw [Nat.mul_add, Nat.mul_one]; omega
  have ht : q ≤ t := by
    by_contra! h
    have hc := congrArg (fun n : ℕ => (n : ZMod p)) hprod
    push_cast at hc
    simp only [ZMod.natCast_self, zero_add] at hc
    have hz := congrArg (fun z : ZMod p => z ^ e) hc
    simp only [mul_pow, good t (Nat.succ_pos _) h, mul_one, good b hb hbq] at hz
    exact hbad hz
  have hle : q - 1 ≤ p / q := by dsimp [t] at ht; omega
  exact (Nat.mul_le_mul_left q hle).trans (by omega)

/-- The order of the least nonresidue cannot be six. For q > 3, the
sixth cyclotomic relation would make 3q a square, but 3 is a residue. -/
theorem no_six {p q m : ℕ} (hp : p.Prime) (low : 29 ≤ p) (hm : p-1 = 2*m)
    (hs : q + 1 < p) (bad : (q : ZMod p)^m ≠ 1)
    (good : ∀ b : ℕ, 0 < b → b < q → (b : ZMod p)^m = 1) :
    (q : ZMod p)^3 ≠ -1 := by
  letI : Fact p.Prime := ⟨hp⟩
  intro hc
  have large : 3 < q := by
    by_contra! h
    have hz : ((q^3+1 : ℕ) : ZMod p) = 0 := by push_cast; rw [hc]; simp
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    have hl := Nat.le_of_dvd (by positivity : 0 < q^3+1) hd
    have hx : q^3 ≤ 3^3 := Nat.pow_le_pow_left h 3
    omega
  have hn : (q : ZMod p)+1 ≠ 0 := by
    intro h
    have hz : ((q+1 : ℕ) : ZMod p) = 0 := by simpa using h
    have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz
    exact (not_le_of_gt hs) (Nat.le_of_dvd (by omega) hd)
  have he : ((q : ZMod p)+1)^2 = 3*q := by
    apply mul_left_cancel₀ hn
    linear_combination hc
  have h3 : (3 : ZMod p)^m = 1 := by simpa using good 3 (by decide) large
  have hF := ZMod.pow_card_sub_one_eq_one hn
  rw [hm, pow_mul, he, mul_pow, h3, one_mul] at hF
  exact bad hF

theorem maximal_order {p m t : ℕ} (hp : p.Prime) (low : 29 ≤ p) (hm : p-1 = 2*m)
    (ht : t.Prime) (bound : t^2 ≤ 7*p) (bad : (t : ZMod p)^m ≠ 1)
    (esc : ∀ r : ℕ, r.Prime → r ∣ m → (t : ZMod p)^(m/r) ≠ -1) :
    orderOf (t : ZMod p) = p-1 := by
  letI : Fact p.Prime := ⟨hp⟩
  have lt : t < p := by nlinarith
  have hn : (t : ZMod p) ≠ 0 := by
    intro h
    exact (not_le_of_gt lt) (Nat.le_of_dvd ht.pos ((ZMod.natCast_eq_zero_iff _ _).mp h))
  refine orderOf_eq_of_pow_and_pow_div_prime (by omega)
    (ZMod.pow_card_sub_one_eq_one hn) ?_
  intro r hr hd
  rw [hm] at hd ⊢
  rcases hr.dvd_mul.mp hd with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hr Nat.prime_two).mp h
    subst r
    simpa using bad
  · rw [Nat.mul_div_assoc 2 h, mul_comm, pow_mul]
    intro hx
    have hy := (sq_eq_one_iff.mp hx).resolve_right (esc r hr h)
    apply bad
    conv_lhs => rw [← Nat.div_mul_cancel h, pow_mul, hy, one_pow]

/-- The least nonresidue lies in the cubes. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p → p % 4 = 3 →
    ∀ d : ℕ, 5 ≤ d → p/2 = d*3 →
    ∀ q : ℕ, q.Prime → q * (q-1) ≤ p →
    (∀ b : ℕ, 0 < b → b < q → (b : ZMod p)^(p/2) = 1) →
    (q : ZMod p)^(p/2) ≠ 1 → (q : ZMod p)^d = -1 →
    ∃ t : ℕ, q < t ∧ t.Prime ∧ t^2 ≤ 7*p ∧ (t : ZMod p)^(p/2) ≠ 1 ∧
      ∀ l : ℕ, l.Prime → l ∣ p/2 → (t : ZMod p)^((p/2)/l) ≠ -1

/-- The first obstruction is a prime at least five. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 29 ≤ p → p % 4 = 3 →
    ∀ d r : ℕ, 5 ≤ d → r.Prime → 5 ≤ r → p/2 = d*r →
    ∀ q : ℕ, (∀ l : ℕ, l.Prime → l ∣ p/2 → l < r → (q : ZMod p)^((p/2)/l) ≠ -1) →
    q.Prime → q * (q-1) ≤ p →
    (∀ b : ℕ, 0 < b → b < q → (b : ZMod p)^(p/2) = 1) →
    (q : ZMod p)^(p/2) ≠ 1 → (q : ZMod p)^d = -1 →
    ∃ t : ℕ, q < t ∧ t.Prime ∧ t^2 ≤ 7*p ∧ (t : ZMod p)^(p/2) ≠ 1 ∧
      ∀ l : ℕ, l.Prime → l ∣ p/2 → (t : ZMod p)^((p/2)/l) ≠ -1

theorem main : H1 → H2 → OMA.R_oeis_a223942_R1.H2 := by
  classical
  intro cube higher p hp low mod4
  letI : Fact p.Prime := ⟨hp⟩
  let m := p/2
  have hm : p-1 = 2*m := by dsimp [m]; omega
  have odd : Odd m := ⟨m/2, by omega⟩
  have hneg : ((p-1 : ℕ) : ZMod p) = -1 := by
    rw [Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  have hne : (-1 : ZMod p) ≠ 1 := by
    intro he
    have hc : ((2 : ℕ) : ZMod p) = 0 := by push_cast; linear_combination -he
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hc
    have := Nat.le_of_dvd (by decide : 0 < 2) hd
    omega
  have hex : ∃ n : ℕ, 0 < n ∧ n < p ∧ (n : ZMod p)^m ≠ 1 :=
    ⟨p-1, by omega, by omega, by rw [hneg, odd.neg_one_pow]; exact hne⟩
  obtain ⟨q, hq, lt, bad, good, hb⟩ := small_prime_outside_power_kernel hp hex
  have hq2 := hq.two_le
  have hmul : q * (q-1) + q = q^2 := by
    have := Nat.sub_add_cancel (by omega : 1 ≤ q)
    nlinarith only [congrArg (fun n => q * n) this]
  have hs : q+1 < p := by nlinarith
  have bound : q^2 ≤ 7*p := by omega
  by_cases obs : ∃ r : ℕ, r.Prime ∧ r ∣ m ∧ (q : ZMod p)^(m/r) = -1
  · let r := Nat.find obs
    obtain ⟨hr, hd, he⟩ := Nat.find_spec obs
    change r.Prime at hr
    change r ∣ m at hd
    let d := m/r
    change (q : ZMod p)^d = -1 at he
    have shape : m = d*r := (Nat.div_mul_cancel hd).symm
    have hpodd := odd
    rw [shape, Nat.odd_mul] at hpodd
    have big : 5 ≤ d := by
      have h1 : d ≠ 1 := by
        intro e
        rw [e, pow_one] at he
        have hz : ((q+1 : ℕ) : ZMod p) = 0 := by push_cast; rw [he]; simp
        exact (not_le_of_gt hs) (Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff _ _).mp hz))
      have h3 : d ≠ 3 := by
        intro e
        rw [e] at he
        exact no_six hp low hm hs bad good he
      obtain ⟨k, hk⟩ := hpodd.1
      omega
    have next : ∃ t : ℕ, q < t ∧ t.Prime ∧ t^2 ≤ 7*p ∧ (t : ZMod p)^m ≠ 1 ∧
        ∀ l : ℕ, l.Prime → l ∣ m → (t : ZMod p)^(m/l) ≠ -1 := by
      by_cases e : r = 3
      · rw [e] at shape
        exact cube p hp low mod4 d big shape q hq hb good bad he
      · obtain ⟨k, hk⟩ := hpodd.2
        have hr2 := hr.two_le
        refine higher p hp low mod4 d r big hr (by omega) shape q ?_ hq hb good bad he
        intro l hl hdiv small hx
        exact Nat.find_min obs small ⟨hl, hdiv, hx⟩
    obtain ⟨t, _, ht, bt, nt, passes⟩ := next
    exact ⟨t, ht, maximal_order hp low hm ht bt nt passes, bt⟩
  · exact ⟨q, hq, maximal_order hp low hm hq bound bad
      (fun r hr hd he => obs ⟨r, hr, hd, he⟩), bound⟩

end OMA.R_oeis_a223942_R1_H2_R1
