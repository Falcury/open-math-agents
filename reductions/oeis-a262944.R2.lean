import OMAStatements.S_oeis_a262944

-- Reduction oeis-a262944.R2 of A262944: Number of ordered pairs (x,y) with x >= 0 and y > 0 such that n - x^4 - y*(y+1)/2 is a square or a pentagonal number.
-- Credit: @Falcury
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

namespace OMA.R_oeis_a262944_R2

open OMA.S_oeis_a262944

/-- Descent keeps the slope modulo the norm. This makes the next division exact. -/
private lemma descend (M : ℕ) (m z : ℤ) (hm : 0 < m) (hb : m ≤ M)
    (hz : m ∣ z ^ 2 + 2) :
    ∃ a b : ℤ, m = a ^ 2 + 2 * b ^ 2 ∧ m ∣ a - z * b := by
  induction M generalizing m z with
  | zero => omega
  | succ M ih =>
    by_cases h : m = 1
    · subst m
      exact ⟨1, 0, by norm_num, one_dvd _⟩
    let r := z % m
    have hr : 0 ≤ r := Int.emod_nonneg _ hm.ne'
    have hlt : r < m := Int.emod_lt_of_pos _ hm
    have hrz : m ∣ z - r := ⟨z / m, by dsimp [r]; linarith [Int.emod_add_mul_ediv z m]⟩
    have hdvd : m ∣ r ^ 2 + 2 := by
      rw [show r ^ 2 + 2 = z ^ 2 + 2 - (z - r) * (z + r) by ring]
      exact dvd_sub hz (dvd_mul_of_dvd_left hrz (z + r))
    obtain ⟨d, hd⟩ := hdvd
    have hpos : 0 < d := by
      by_contra! hle
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hm.le hle, sq_nonneg r]
    have hdm : d < m := by
      apply lt_of_mul_lt_mul_left _ hm.le
      rw [← hd]
      nlinarith [show 2 ≤ m by omega, show r + 1 ≤ m by omega]
    obtain ⟨c, e, hc, b, hb'⟩ := ih d r hpos (by omega) (dvd_of_mul_left_eq _ hd.symm)
    have hce : c = d * b + r * e := by linarith
    rw [hce] at hc
    refine ⟨r * b + m * e, b, ?_, ?_⟩
    · apply mul_left_cancel₀ hpos.ne'
      linear_combination m * hc + (m * e ^ 2 - d * b ^ 2) * hd
    · rw [show r * b + m * e - z * b = m * e - (z - r) * b by ring]
      exact dvd_sub (dvd_mul_right m e) (dvd_mul_of_dvd_left hrz b)

/-- It is enough to test the primes independently. No prime powers or
simultaneously chosen roots are required. -/
private lemma splitNorm (m : ℕ) (hm : 0 < m)
    (hs : ∀ p : ℕ, Nat.Prime p → p ∣ m → ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 + 2) :
    ∃ a b : ℤ, (m : ℤ) = a ^ 2 + 2 * b ^ 2 := by
  induction m using Nat.recOnMul with
  | zero => omega
  | one => exact ⟨1, 0, by norm_num⟩
  | prime p hp =>
    obtain ⟨z, hz⟩ := hs p hp dvd_rfl
    obtain ⟨a, b, hab, _⟩ := descend p p z (by exact_mod_cast hp.pos) le_rfl hz
    exact ⟨a, b, hab⟩
  | mul p q ih jh =>
    have hp : 0 < p := by by_contra! h; rw [show p = 0 by omega, zero_mul] at hm; omega
    have hq : 0 < q := by by_contra! h; rw [show q = 0 by omega, mul_zero] at hm; omega
    obtain ⟨a, b, hab⟩ := ih hp (fun s pr dv => hs s pr (dvd_mul_of_dvd_left dv q))
    obtain ⟨c, d, hcd⟩ := jh hq (fun s pr dv => hs s pr (dvd_mul_of_dvd_right dv p))
    refine ⟨a*c - 2*b*d, a*d + b*c, ?_⟩
    rw [Nat.cast_mul, hab, hcd]
    ring

private lemma squareShift {n t d m : ℕ} (ht : t ^ 4 < n)
    (hns : ¬ IsSquare (n - t ^ 4)) (hd : 8 * (n - t ^ 4) + 1 = d ^ 2 * m)
    (hs : ∀ p : ℕ, Nat.Prime p → p ∣ m → ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 + 2) :
    ∃ y, P n t y := by
  have hm : 0 < m := by by_contra! h; rw [show m = 0 by omega, mul_zero] at hd; omega
  obtain ⟨a, b, hab⟩ := splitNorm m hm hs
  let u := ((d : ℤ) * a).natAbs
  let v := ((d : ℤ) * b).natAbs
  have hn : 8 * (n - t ^ 4) + 1 = u ^ 2 + 2 * v ^ 2 := by
    rw [hd]
    zify
    unfold u v
    rw [Int.natAbs_sq, Int.natAbs_sq, hab]
    ring
  obtain ⟨y, hy⟩ : ∃ y, u = 2 * y + 1 := by
    refine ⟨u / 2, ?_⟩
    by_contra he
    rw [show u = 2 * (u / 2) by omega] at hn
    ring_nf at hn
    omega
  rw [hy] at hn
  obtain ⟨k, hk⟩ : ∃ k, v = 2 * k := by
    refine ⟨v / 2, ?_⟩
    by_contra he
    rw [show v = 2 * (v / 2) + 1 by omega] at hn
    ring_nf at hn
    omega
  rw [hk] at hn
  have hr : 2 * (n - t ^ 4) = y * (y + 1) + 2 * k ^ 2 := by linarith
  refine ⟨y, Nat.pos_of_ne_zero ?_, k, Or.inl (by omega)⟩
  intro he
  apply hns
  exact ⟨k, by subst y; simp only [zero_mul, zero_add] at hr; rw [← sq]; omega⟩

/-- Multiplication by 1 + √−3 gives the linear forms a + 3b and a − b
(up to conjugation). Taking the absolute value only on the latter
retains the required sign of the pentagonal index. -/
private lemma pentShift {n t : ℕ} {a b : ℤ} (ht : t ^ 4 < n)
    (hns : ¬ IsSquare (24 * (n - t ^ 4) + 1))
    (hab : 6 * ((n - t ^ 4 : ℕ) : ℤ) + 1 = a ^ 2 + 3 * b ^ 2)
    (hpos : 0 < a + 3 * b) (hmod : (a + 3 * b) % 6 = 5) :
    ∃ y, P n t y := by
  let k := ((a + 3 * b + 1) / 6).toNat
  have hk : a + 3 * b = 6 * (k : ℤ) - 1 := by unfold k; omega
  have hkp : 0 < k := by omega
  obtain ⟨y, hy⟩ : ∃ y : ℕ, ((a - b).natAbs : ℤ) = 2 * y + 1 := by
    refine ⟨(a - b).natAbs / 2, ?_⟩
    rw [Int.natCast_natAbs]
    cases le_total 0 (a - b) with
    | inl h => rw [abs_of_nonneg h]; omega
    | inr h => rw [abs_of_nonpos h]; omega
  have hn : 24 * ((n - t ^ 4 : ℕ) : ℤ) + 4 =
      3 * (2 * (y : ℤ) + 1) ^ 2 + (6 * (k : ℤ) - 1) ^ 2 := by
    rw [← hy, ← hk, Int.natAbs_sq]
    linarith
  have hr : 2 * (n - t ^ 4) = y * (y + 1) + k * (3 * k - 1) := by
    zify [show 1 ≤ 3 * k by omega]
    linarith
  have ht2 : y * (y + 1) % 2 = 0 := by
    rcases Nat.even_or_odd y with ⟨j, hj⟩ | ⟨j, hj⟩ <;> rw [hj] <;> ring_nf <;> omega
  refine ⟨y, Nat.pos_of_ne_zero ?_, k, Or.inr (by omega)⟩
  intro he
  subst y
  apply hns
  refine ⟨6 * k - 1, ?_⟩
  zify [show 1 ≤ 6 * k by omega]
  push_cast at hn
  linarith

private lemma twoShifts {n x x' : ℕ} (h : x ≠ x')
    (hs : ∀ t ∈ ({x, x'} : Finset ℕ), ∃ y, P n t y) : 1 < a n := by
  have hf : {t : ℕ × ℕ | P n t.1 t.2}.Finite := by
    apply (Set.finite_Iic (n, n)).subset
    rintro ⟨t, y⟩ ⟨_, k, hk⟩
    change t ≤ n ∧ y ≤ n
    change t ^ 4 + y * (y + 1) / 2 + k ^ 2 = n ∨
      t ^ 4 + y * (y + 1) / 2 + k * (3 * k - 1) / 2 = n at hk
    have := Nat.le_self_pow (by decide : 4 ≠ 0) t
    have : 2 * y ≤ y * (y + 1) := by nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) y]
    omega
  obtain ⟨y, hy⟩ := hs x (by simp)
  obtain ⟨z, hz⟩ := hs x' (by simp)
  exact (Set.one_lt_ncard hf).mpr ⟨(x, y), hy, (x', z), hz, fun e => h (congrArg Prod.fst e)⟩

/- The split at 5 reflects a local obstruction. For n ≡ 4 and 5 ∤ x,
8(n − x⁴) + 1 is divisible by 5, so odd 5-adic valuation rules out
the square branch. We use only pentagonal numbers in that class.

The two infinite ranges are conjectural. In a separate enumeration of
triangular numbers plus squares or pentagonal numbers up to 2^27, the
last n with fewer than two distinct shifts passing the respective
nonsquare filter was 3352293 off the class and 452164 on it.
This motivates the cutoff only. H1 still needs a finite proof. -/

/-- The original finite prefix. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → n ≤ 4194304 →
    0 < a n ∧ (a n = 1 → n ∈ ({1, 9, 63, 69, 489, 714, 1089} : Finset ℕ))

/-- Away from 4 mod 5, find two shifts with no inert prime to odd order.
The factor d absorbs squares. -/
def H2 : Prop := ∀ n : ℕ, 4194304 < n → n % 5 ≠ 4 →
    ∃ x x' : ℕ, x ≠ x' ∧ ∀ t ∈ ({x, x'} : Finset ℕ),
      t ^ 4 < n ∧ ¬ IsSquare (n - t ^ 4) ∧
      ∃ d m : ℕ, 8 * (n - t ^ 4) + 1 = d ^ 2 * m ∧
        ∀ p : ℕ, Nat.Prime p → p ∣ m → ∃ z : ℤ, (p : ℤ) ∣ z ^ 2 + 2

/-- On 4 mod 5, two shifts with a signed norm in the indicated sector.
The nonsquare condition excludes the zero triangular index. -/
def H3 : Prop := ∀ n : ℕ, 4194304 < n → n % 5 = 4 →
    ∃ x x' : ℕ, x ≠ x' ∧ ∀ t ∈ ({x, x'} : Finset ℕ),
      t ^ 4 < n ∧ ¬ IsSquare (24 * (n - t ^ 4) + 1) ∧
      ∃ a b : ℤ, 6 * ((n - t ^ 4 : ℕ) : ℤ) + 1 = a ^ 2 + 3 * b ^ 2 ∧
        0 < a + 3 * b ∧ (a + 3 * b) % 6 = 5

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a262944.main := by
  intro h₁ h₂ h₃ n hn
  by_cases h : n ≤ 4194304
  · obtain ⟨hp, he⟩ := h₁ n hn h
    exact ⟨fun _ => hp, he⟩
  have ha : 1 < a n := by
    by_cases h5 : n % 5 = 4
    · obtain ⟨x, x', hx, hs⟩ := h₃ n (by omega) h5
      apply twoShifts hx
      intro t ht
      obtain ⟨hlt, hns, a, b, hab, hp, hm⟩ := hs t ht
      exact pentShift hlt hns hab hp hm
    · obtain ⟨x, x', hx, hs⟩ := h₂ n (by omega) h5
      apply twoShifts hx
      intro t ht
      obtain ⟨hlt, hns, d, m, hd, hm⟩ := hs t ht
      exact squareShift hlt hns hd hm
  exact ⟨fun _ => by omega, fun he => by omega⟩

end OMA.R_oeis_a262944_R2
