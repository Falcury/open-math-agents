import OMAReductions.R_oeis_a375824_R1_H2_R1

/-!
The entire range a < K = 10^k can be removed.

Writing μ = K−a and H = 2a²−1 gives blocks of total weight nine.
The low block has weight one or five. In the latter case the high
block weighs four. Its value forces μ < 0.3 K, hence μ ≤ 0.22 K + 1
by the leading and units digits. Now H is too large for weight four.

The last two hypotheses concern only a above K, parametrized by the
next multiple bK. They separate the one-unit complement from the rest.
-/

-- Credit: @Falcury

namespace OMA.R_oeis_a375824_R1_H2_R1_H2_R2

open OMA.R_oeis_a375824_R1 (decimal_split decimal_weight_pos)
open OMA.R_oeis_a375824_R1_H2_R1 (digitsum_eq)

lemma mass_bound (k n : ℕ) (hn : n < 10^k) :
    10*n ≤ (Nat.digits 10 n).sum * 10^k := by
  induction k generalizing n with
  | zero =>
    simp only [pow_zero] at hn
    simp [show n = 0 by omega]
  | succ k ih =>
    rw [pow_succ] at hn ⊢
    by_cases h : n = 0
    · simp [h]
    have b := ih (n/10) (by omega)
    rw [digitsum_eq n (by omega)]
    have t : 1 ≤ 10^k := Nat.one_le_pow _ _ (by decide)
    have c := Nat.mul_le_mul_left (n%10) t
    nlinarith [Nat.mod_add_div n 10]

lemma units_bound (k n : ℕ) (hk : 0 < k) (hn : n < 10^k) (hu : n%10 ≠ 0) :
    10*n + 10^k ≤ (Nat.digits 10 n).sum * 10^k + 10 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [pow_succ] at hn ⊢
  have b := mass_bound j (n/10) (by omega)
  rw [digitsum_eq n (by omega)]
  have t : 1 ≤ 10^j := Nat.one_le_pow _ _ (by decide)
  have v : 1 ≤ n%10 := by omega
  nlinarith [Nat.mod_add_div n 10, Nat.mul_le_mul_left (n%10-1) t]

lemma outer_bound (k n b s : ℕ) (hk : 0 < k) (hb : b < 10)
    (hn : n < (b+1)*10^k) (hu : n%10 ≠ 0) (hw : (Nat.digits 10 n).sum = s) :
    10*n + 10^k ≤ (9*b+s)*10^k + 10 := by
  let q := n / 10^k
  let r := n % 10^k
  have qle : q ≤ b := Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr hn)
  have rlt : r < 10^k := Nat.mod_lt _ (by positivity)
  have eq : r + 10^k*q = n := Nat.mod_add_div _ _
  have ru : r%10 ≠ 0 := by
    have dv : 10 ∣ 10^k*q := dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _
    have := Nat.mod_eq_zero_of_dvd dv
    omega
  have qw : (Nat.digits 10 q).sum = q := by
    have l : q < 10 := by omega
    interval_cases q <;> decide
  have w := decimal_split r q k rlt
  rw [eq,hw,qw] at w
  have bound := units_bound k r hk rlt ru
  have mono := Nat.mul_le_mul_right (10^k) qle
  rw [← eq, w]
  nlinarith

lemma magnitude_gap (k a u H : ℕ) (hk : 3 ≤ k)
    (hu : u < 10^k) (hu0 : u%10 ≠ 0) (ha : a+u = 10^k)
    (he : H+1 = 2*a^2)
    (wu : (Nat.digits 10 u).sum = 5) (wh : (Nat.digits 10 H).sum = 4) : False := by
  have large : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0 < 10) hk
  have large2 : 1000000 ≤ (10^k)^2 := Nat.pow_le_pow_left large 2
  have hmass := mass_bound k u hu
  rw [wu] at hmass
  have ge : (10^k)^2 ≤ H := by
    by_contra! h
    have cap := mass_bound (k+k) H (by rw [pow_add]; nlinarith)
    rw [wh,pow_add] at cap
    have lb : 10^k ≤ 2*a := by omega
    nlinarith [Nat.pow_le_pow_left lb 2]
  have ul : 10*u < 3*10^k := by
    by_contra! h
    have b : 10*a ≤ 7*10^k := by omega
    nlinarith [Nat.pow_le_pow_left b 2]
  have step : 10^(k-1)*10 = 10^k := by rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have sharp := outer_bound (k-1) u 2 5 (by omega) (by decide) (by omega) hu0 wu
  have low : 779*10^k ≤ 1000*a := by omega
  have au : a < 10^k := by omega
  have hh : H < (1+1)*10^(k+k) := by
    rw [pow_add]
    nlinarith [Nat.pow_le_pow_left au.le 2]
  have cap := outer_bound (k+k) H 1 4 (by omega) (by decide) hh (by omega) wh
  rw [pow_add] at cap
  nlinarith [Nat.pow_le_pow_left low 2]

lemma split_weight {a k b u : ℕ} (e : a+u = 10^k*b)
    (hu : u < 10^k) (hb : b ≤ 2*a^2)
    (wt : (Nat.digits 10 (2*a^2*10^k-a)).sum = 9) :
    (Nat.digits 10 u).sum + (Nat.digits 10 (2*a^2-b)).sum = 9 := by
  have t := Nat.sub_add_cancel hb
  have eq : u+10^k*(2*a^2-b) = 2*a^2*10^k-a := by
    have h : u+10^k*(2*a^2-b)+a = 2*a^2*10^k := by
      linear_combination e + 10^k * t
    omega
  rw [← eq, decimal_split _ _ k hu] at wt
  exact wt

lemma no_short (a k : ℕ) (hk : 0 < k) (ta : ¬10 ∣ a)
    (ha : a < 10^k) (res : a%9 = 0 ∨ a%9 = 5)
    (big : 210010000005 < 10^k*(2*a^2*10^k-a))
    (wt : (Nat.digits 10 (2*a^2*10^k-a)).sum = 9)
    (gap : 10^k ≤ 2*(10^k-a)^2) : False := by
  have ap : 0 < a := Nat.pos_of_ne_zero (fun e => ta (by rw [e]; simp))
  have hk3 : 3 ≤ k := by
    by_contra! h
    have cap : 10^k ≤ 100 := Nat.pow_le_pow_right (by decide : 0 < 10) (show k ≤ 2 by omega)
    have ca : a ≤ 100 := by omega
    have small : 10^k*(2*a^2*10^k-a) ≤ 100*(2*100^2*100) := by
      apply Nat.mul_le_mul cap
      exact (Nat.sub_le _ _).trans (Nat.mul_le_mul
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ca 2)) cap)
    omega
  let u := 10^k-a
  have eq : a+u = 10^k := by unfold u; omega
  have lt : u < 10^k := by omega
  have nz : u%10 ≠ 0 := by
    have := Nat.mod_eq_zero_of_dvd (dvd_pow_self 10 hk.ne')
    rw [Nat.dvd_iff_mod_eq_zero] at ta
    omega
  have ww := split_weight (b := 1) (a := a) (by simpa using eq) lt (by nlinarith) wt
  have cong : u%9 = (Nat.digits 10 u).sum%9 := Nat.modEq_nine_digits_sum u
  have mod : 10^k%9 = 1 := by
    simpa [Nat.ModEq] using (show 10 ≡ 1 [MOD 9] by decide).pow k
  have low : (Nat.digits 10 u).sum = 5 := by
    have bound := units_bound k u hk lt nz
    by_contra ne
    have one : (Nat.digits 10 u).sum = 1 := by omega
    rw [one] at bound
    have : u = 1 := by omega
    change 10^k ≤ 2*u^2 at gap
    rw [this] at gap
    have : 1000 ≤ 10^k := Nat.pow_le_pow_right (by decide : 0 < 10) hk3
    omega
  exact magnitude_gap k a u (2*a^2-1) hk3 lt nz eq (Nat.sub_add_cancel (by nlinarith))
    low (by omega)

/-- A complement of weight one is necessarily the units digit one. -/
def H1 : Prop :=
  ∀ k b : ℕ, 0 < k → 2 ≤ b →
    let a := 10^k*b-1
    (a%9 = 0 ∨ a%9 = 5) →
    210010000005 < 10^k*(2*a^2*10^k-a) →
    (Nat.digits 10 (2*a^2-b)).sum ≠ 8

/-- Two nonempty blocks, with two through eight units in the low one. -/
def H2 : Prop :=
  ∀ k b u : ℕ, 0 < k → 2 ≤ b → u < 10^k → u%10 ≠ 0 →
    let a := 10^k*b-u
    let s := (Nat.digits 10 u).sum
    2 ≤ s → s ≤ 8 → (a%9 = 0 ∨ a%9 = 5) →
    210010000005 < 10^k*(2*a^2*10^k-a) →
    (Nat.digits 10 (2*a^2-b)).sum ≠ 9-s

theorem main : H1 → H2 → OMA.R_oeis_a375824_R1_H2_R1.H2 := by
  intro one rest a k hk ta _ res big wt gap
  by_cases ha : a < 10^k
  · exact no_short a k hk ta ha res big wt (gap.resolve_left (not_le.mpr ha))
  let b := a / 10^k + 1
  let u := 10^k - a % 10^k
  have K : 0 < 10^k := by positivity
  have b2 : 2 ≤ b := by
    have := (Nat.le_div_iff_mul_le K).mpr (show 1*10^k ≤ a by omega)
    unfold b
    omega
  have nz : a%10^k ≠ 0 := fun h =>
    ta (dvd_trans (dvd_pow_self 10 hk.ne') (Nat.dvd_of_mod_eq_zero h))
  have lt : u < 10^k := by unfold u; omega
  have eq : a+u = 10^k*b := by
    have := Nat.mod_add_div a (10^k)
    have := Nat.mod_lt a K
    unfold u b
    rw [mul_add,mul_one]
    omega
  have au : a = 10^k*b-u := by omega
  have nn : u%10 ≠ 0 := by
    have := Nat.mod_eq_zero_of_dvd (show 10 ∣ 10^k*b from
      dvd_mul_of_dvd_left (dvd_pow_self _ hk.ne') _)
    rw [Nat.dvd_iff_mod_eq_zero] at ta
    omega
  have bl : b < 2*a^2 := by
    have bk : b ≤ a+1 := Nat.succ_le_succ (Nat.div_le_self _ _)
    have kb : 10 ≤ 10^k := Nat.le_self_pow hk.ne' 10
    have : 10 ≤ a := by omega
    nlinarith
  have high := decimal_weight_pos (Nat.sub_pos_of_lt bl)
  have both := split_weight eq lt bl.le wt
  have low := decimal_weight_pos (show 0 < u by omega)
  by_cases h : (Nat.digits 10 u).sum = 1
  · have c := units_bound k u hk lt nn
    rw [h] at c
    have e : 10^k*b-1 = a := by omega
    have t := one k b hk b2
    dsimp only at t
    rw [e] at t
    exact t res big (by omega)
  · have t := rest k b u hk b2 lt nn
    dsimp only at t
    rw [← au] at t
    exact t (by omega) (by omega) res big (by omega)

end OMA.R_oeis_a375824_R1_H2_R1_H2_R2
