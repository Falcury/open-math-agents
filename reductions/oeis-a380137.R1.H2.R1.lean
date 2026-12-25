import OMAReductions.R_oeis_a380137_R1
import Mathlib

-- Credit: @Falcury
/-!
# An adaptive index for odd-digit products containing five

Use scale t when 10^(t−1) ≤ a+b+c < 10^t. An odd suffix lifts congruences
modulo 5^k to congruences modulo 10^k. Together with the valuation of
differences of powers this supplies two uniqueness results.

* For b < 6t+2, fix b,c and the residue of a modulo 4·5^t. There is
  at most one a below 10^t passing the last t+2 digit tests.
* For b ≥ 6t+2, fix a,c. There is at most one b below 10^t passing
  the last 4t+2 digit tests.

Thus each scale needs at most (6t+1)·10^t·(4·5^t) + 10^(2t) candidate
checks instead of a cubic box. The two remaining hypotheses test the
least survivor in each nonempty row. They ask whether its digit product
is small or its next product is even, conditional on all digits being odd.
The even case forces a zero because the factor five persists.
-/
namespace OMA.R_oeis_a380137_R1_H2_R1

open Finset

-- Adapted from @William7743's lift_suffix, with parity tests only on the suffix.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/7578b50af7579f85e64afcbcd65c98b7393bf922/reductions/Arxiv.2110.04263.multiplicative_persistence_conjecture.R1.H2.R1.H2.R2.lean#L162-L196 (via LTS Wiki)
lemma lift_suffix (k : ℕ) {x y : ℕ}
    (hx : ∀ i < k, x / 10^i % 2 = 1)
    (hy : ∀ i < k, y / 10^i % 2 = 1)
    (h : x ≡ y [MOD 5^k]) : x ≡ y [MOD 10^k] := by
  induction k generalizing x y with
  | zero => simp [Nat.ModEq,Nat.mod_one]
  | succ k ih =>
    have units : x % 10 = y % 10 := by
      have r : x % 5 = y % 5 := h.of_dvd (dvd_pow_self _ (Nat.succ_ne_zero _))
      have ax := hx 0 (by omega)
      have ay := hy 0 (by omega)
      simp only [pow_zero,Nat.div_one] at ax ay
      omega
    have old : 10 * (x / 10) ≡ 10 * (y / 10) [MOD 5^(k+1)] := by
      apply Nat.ModEq.add_left_cancel (show x % 10 ≡ y % 10 [MOD 5^(k+1)] from units ▸ .rfl)
      simpa only [Nat.mod_add_div] using h
    have div : x / 10 ≡ y / 10 [MOD 5^k] := by
      apply Nat.ModEq.cancel_left_of_coprime
        (show (5 ^ k).gcd 2 = 1 from (show Nat.Coprime 5 2 by decide).pow_left k)
      apply Nat.ModEq.mul_left_cancel' (by decide : 5 ≠ 0)
      simpa only [← mul_assoc, pow_succ', show 5 * 2 = 10 by decide] using old
    have lifted := ih (x := x/10) (y := y/10)
      (fun i hi => by rw [Nat.div_div_eq_div_mul,← pow_succ']; exact hx _ (by omega))
      (fun i hi => by rw [Nat.div_div_eq_div_mul,← pow_succ']; exact hy _ (by omega)) div
    have r := (Nat.ModEq.mul_left' 10 lifted).add_left (x % 10)
    rw [Nat.mod_add_div, units, Nat.mod_add_div, ← pow_succ'] at r
    exact r

lemma odd_places {x : ℕ} (h : ∀ d ∈ Nat.digits 10 x, Odd d) (i : ℕ)
    (hi : 10 ^ i ≤ x) : x / 10 ^ i % 2 = 1 := by
  induction i generalizing x with
  | zero =>
    simp only [pow_zero,Nat.div_one] at *
    rw [Nat.digits_def' (by decide) hi] at h
    have := Nat.odd_iff.mp (h _ List.mem_cons_self)
    omega
  | succ i ih =>
    rw [pow_succ'] at hi ⊢
    have : 0 < 10^i := by positivity
    rw [Nat.digits_def' (by decide) (show 0 < x by omega)] at h
    rw [← Nat.div_div_eq_div_mul]
    exact ih (fun d hd => h d (List.mem_cons_of_mem _ hd))
      ((Nat.le_div_iff_mul_le (by decide)).mpr (by omega))

/-- For either base the valuation of the power difference is exactly
two more than the valuation of the (even) exponent difference. -/
lemma spacing {u d t : ℕ} (kind : u = 3 ∨ u = 5) (pos : 0 < d) (even : Even d)
    (cong : 1 ≡ u^d [MOD 2^(t+2)]) : 2^t ∣ d := by
  have large : 1 < u := by omega
  have odd : ¬ 2 ∣ u := by omega
  have grow : 1 < u^d := one_lt_pow₀ large pos.ne'
  have dv := (Nat.modEq_iff_dvd' grow.le).mp cong
  have h := (padicValNat_dvd_iff_le (by omega : u^d-1 ≠ 0)).mp dv
  have e := padicValNat.pow_two_sub_one large odd pos.ne' even
  have value : padicValNat 2 (u+1) + padicValNat 2 (u-1) = 3 := by
    have val (a r : ℕ) (nz : a ≠ 0) (lo : 2^r ∣ a) (hi : ¬ 2^(r+1) ∣ a) :
        padicValNat 2 a = r := by
      have := (padicValNat_dvd_iff_le nz).mp lo
      have : ¬ r+1 ≤ padicValNat 2 a := fun e => hi ((padicValNat_dvd_iff_le nz).mpr e)
      omega
    have e2 := val 2 1 (by decide) (by decide) (by decide)
    have e4 := val 4 2 (by decide) (by decide) (by decide)
    have e6 := val 6 1 (by decide) (by decide) (by decide)
    rcases kind with rfl|rfl <;> norm_num [e2,e4,e6]
  apply (padicValNat_dvd_iff_le pos.ne').mpr
  omega

lemma strip {u v i j t : ℕ} (ue : Nat.Coprime 2 u) (ve : Nat.Coprime 2 v) (hij : i ≤ j)
    (h : u^i * v ≡ u^j * v [MOD 10^t]) :
    1 ≡ u^(j-i) [MOD 2^t] := by
  apply Nat.ModEq.cancel_left_of_coprime (show Nat.gcd (2^t) (u^i) = 1 from
    (ue.pow_left t).pow_right i)
  rw [mul_one,← pow_add,Nat.add_sub_of_le hij]
  apply Nat.ModEq.cancel_right_of_coprime (show Nat.gcd (2^t) v = 1 from ve.pow_left t)
  exact h.of_dvd (pow_dvd_pow_of_dvd (by decide : 2 ∣ 10) t)

lemma low_unique {a a' b c t : ℕ} (hb : 0 < b) (ha : a ≤ a') (bound : a' < 10^t)
    (res : a ≡ a' [MOD 4*5^t])
    (hx : ∀ i < t+2, (3^a * 5^b * 7^c) / 10^i % 2 = 1)
    (hy : ∀ i < t+2, (3^a' * 5^b * 7^c) / 10^i % 2 = 1) :
    a = a' := by
  by_contra ne
  have div := (Nat.modEq_iff_dvd' ha).mp res
  have e : Even (a'-a) := even_iff_two_dvd.mpr
    (dvd_trans (dvd_mul_of_dvd_left (by decide : 2 ∣ 4) _) div)
  have old : 3^a ≡ 3^a' [MOD 5^(t+1)] := by
    have d : Nat.totient (5^(t+1)) ∣ a'-a := by
      rw [Nat.totient_prime_pow_succ (by decide : Nat.Prime 5),mul_comm]
      exact div
    obtain ⟨k,hk⟩ := d
    have h := (Nat.ModEq.pow_totient ((show Nat.Coprime 3 5 by decide).pow_right (t+1))).pow k
    rw [← pow_mul,← hk,one_pow] at h
    simpa only [← pow_add,Nat.add_sub_of_le ha,mul_one] using h.symm.mul_left (3^a)
  have align : 3^a * 5^b * 7^c ≡ 3^a' * 5^b * 7^c [MOD 5^(t+2)] := by
    have h := (old.mul_right' (5^b)).mul_right (7^c)
    rw [← pow_add] at h
    exact h.of_dvd (pow_dvd_pow _ (by omega))
  have lift := lift_suffix _ hx hy align
  rw [mul_assoc,mul_assoc] at lift
  have gap := strip (by decide : Nat.Coprime 2 3)
    (((show Nat.Coprime 2 5 by decide).pow_right b).mul_right
      ((show Nat.Coprime 2 7 by decide).pow_right c)) ha lift
  have dd := spacing (Or.inl rfl) (by omega) e gap
  have d5 := dvd_trans (dvd_mul_left (5^t) 4) div
  have d10 : 10^t ∣ a'-a := by
    rw [show (10:ℕ) = 2*5 by decide,mul_pow]
    exact (((show Nat.Coprime 2 5 by decide).pow_left t).pow_right t).mul_dvd_of_dvd_of_dvd dd d5
  exact (not_le_of_gt bound) ((Nat.le_of_dvd (by omega) d10).trans (Nat.sub_le _ _))

lemma high_unique {a b b' c t : ℕ} (ht : 2 ≤ t) (hb : 6*t+2 ≤ b) (le : b ≤ b')
    (bound : b' < 10^t)
    (hx : ∀ i < 4*t+2, (3^a * 5^b * 7^c) / 10^i % 2 = 1)
    (hy : ∀ i < 4*t+2, (3^a * 5^b' * 7^c) / 10^i % 2 = 1) :
    b = b' := by
  by_contra ne
  have align : 3^a * 5^b * 7^c ≡ 3^a * 5^b' * 7^c [MOD 5^(4*t+2)] := by
    refine Nat.ModEq.trans (b := 0) ?_ (Nat.ModEq.symm ?_)
    all_goals
      apply Nat.modEq_zero_iff_dvd.mpr
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _) _
  have lift := lift_suffix _ hx hy align
  rw [mul_comm (3^a),mul_comm (3^a),mul_assoc,mul_assoc] at lift
  have gap := strip (by decide : Nat.Coprime 2 5)
    (((show Nat.Coprime 2 3 by decide).pow_right a).mul_right
      ((show Nat.Coprime 2 7 by decide).pow_right c)) le lift
  have even : Even (b'-b) := by
    by_contra h
    obtain ⟨q,hq⟩ := Nat.not_even_iff_odd.mp h
    have test : 1 ≡ 5^(b'-b) [MOD 8] :=
      gap.of_dvd (show 2^3 ∣ 2^(4*t+2) from pow_dvd_pow _ (by omega))
    rw [hq,pow_succ,pow_mul] at test
    have one := ((show (5:ℕ)^2 ≡ 1 [MOD 8] by decide).pow q).mul_right 5
    rw [one_pow,one_mul] at one
    exact (by decide : ¬ (1:ℕ) ≡ 5 [MOD 8]) (test.trans one)
  have size := Nat.le_of_dvd (by omega) (spacing (Or.inr rfl) (by omega) even gap)
  have limit : 10^t ≤ 2^(4*t) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left (by decide) _
  omega

lemma scale_size (t : ℕ) (ht : 2 ≤ t) : 3 * (t + 1) ≤ 10^(t-1) := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [show t+1-1 = t-1+1 by omega,pow_succ]
    omega

lemma low_length (a b c t : ℕ) (ht : 2 ≤ t) (lo : 10^(t-1) ≤ a+b+c) :
    10^(t+1) ≤ 3^a * 5^b * 7^c := by
  calc
    _ ≤ ((3:ℕ)^3)^(t+1) := Nat.pow_le_pow_left (by decide) _
    _ ≤ 3^(a+b+c) := by
      rw [← pow_mul]
      exact Nat.pow_le_pow_right (by decide) ((scale_size t ht).trans lo)
    _ ≤ _ := by
      rw [pow_add,pow_add]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _))
        (Nat.pow_le_pow_left (by decide) _)

lemma high_length (a b c t : ℕ) (hb : 6*t+2 ≤ b) :
    10^(4*t+1) ≤ 3^a * 5^b * 7^c := by
  calc
    _ = (10^4)^t * 10 := by rw [pow_succ,pow_mul]
    _ ≤ (5^6)^t * 5^2 := Nat.mul_le_mul (Nat.pow_le_pow_left (by decide) _) (by decide)
    _ ≤ 5^b := by rw [← pow_mul,← pow_add]; exact Nat.pow_le_pow_right (by decide) hb
    _ ≤ _ := by
      have ha : 0 < 3^a := by positivity
      have hc : 0 < 7^c := by positivity
      exact (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_mul_of_pos_right _ hc)

open OMA.S_oeis_a380137

lemma iter_shift (x k : ℕ) : iterDigitProduct x (k+1) = iterDigitProduct (digitProduct x) k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg digitProduct ih

lemma fives {x : ℕ} (p : 0 < x) (d : 5 ∣ x) : 5 ∣ digitProduct x := by
  rw [digitProduct, Nat.digits_def' (by decide) p, List.prod_cons]
  exact dvd_mul_of_dvd_left ((Nat.dvd_mod_iff (by decide : 5 ∣ 10)).mpr d) _

lemma stop {x : ℕ} (p : 0 < x) (d : 5 ∣ x)
    (test : digitProduct x < 10 ∨ Even (digitProduct (digitProduct x))) :
    iterDigitProduct x 10 < 10 := by
  rw [iter_shift]
  by_cases small : digitProduct x < 10
  · have table : ∀ i : Fin 10, iterDigitProduct i.val 9 < 10 := by decide +kernel
    exact table ⟨_,small⟩
  have two := even_iff_two_dvd.mp (test.resolve_left small)
  have both : 10 ∣ digitProduct (digitProduct x) :=
    (show Nat.Coprime 2 5 by decide).mul_dvd_of_dvd_of_dvd two
      (fives (by omega) (fives p d))
  rw [iter_shift]
  generalize digitProduct (digitProduct x) = y at both ⊢
  by_cases hy : y = 0
  · subst y
    decide +kernel
  have hz : digitProduct y = 0 := by
    rw [digitProduct,Nat.digits_def' (by decide) (Nat.pos_of_ne_zero hy),Nat.mod_eq_zero_of_dvd both]
    simp
  rw [iter_shift,hz]
  decide +kernel

/-- At small b only the least survivor at each residue of a needs checking. -/
def H1 : Prop :=
  ∀ t b c r : ℕ, 2 ≤ t → 0 < b → b < 6*t+2 → c < 10^t → r < 4*5^t →
    let S := (range (10^t)).filter fun a =>
      a % (4*5^t) = r ∧ 12 < a+b+c ∧ 10^(t-1) ≤ a+b+c ∧ a+b+c < 10^t ∧
        ∀ i < t+2, (3^a * 5^b * 7^c) / 10^i % 2 = 1
    ∀ h : S.Nonempty,
      let x := 3^(S.min' h) * 5^b * 7^c
      (∀ d ∈ Nat.digits 10 x, Odd d) →
      digitProduct x < 10 ∨ Even (digitProduct (digitProduct x))

/-- At large b there is a single row for each pair a,c. -/
def H2 : Prop :=
  ∀ t a c : ℕ, 2 ≤ t → a < 10^t → c < 10^t →
    let S := (range (10^t)).filter fun b =>
      6*t+2 ≤ b ∧ 12 < a+b+c ∧ 10^(t-1) ≤ a+b+c ∧ a+b+c < 10^t ∧
        ∀ i < 4*t+2, (3^a * 5^b * 7^c) / 10^i % 2 = 1
    ∀ h : S.Nonempty,
      let x := 3^a * 5^(S.min' h) * 7^c
      (∀ d ∈ Nat.digits 10 x, Odd d) →
      digitProduct x < 10 ∨ Even (digitProduct (digitProduct x))

theorem main : H1 → H2 → OMA.R_oeis_a380137_R1.H2 := by
  intro low high a b c hb hh x odd
  let t := Nat.log 10 (a+b+c) + 1
  have ht : 2 ≤ t := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide : 1 < 10)
    (show 10^1 ≤ a+b+c by simpa using (show 10 ≤ a+b+c by omega)))
  have lo : 10^(t-1) ≤ a+b+c := Nat.pow_log_le_self _ (by omega)
  have hi : a+b+c < 10^t := Nat.lt_pow_succ_log_self (by decide : 1 < 10) _
  apply stop (by positivity) (dvd_mul_of_dvd_left
    (dvd_mul_of_dvd_right (dvd_pow_self 5 hb.ne') _) _)
  by_cases tiny : b < 6*t+2
  · let r := a % (4*5^t)
    let S := (range (10^t)).filter fun u =>
      u % (4*5^t) = r ∧ 12 < u+b+c ∧ 10^(t-1) ≤ u+b+c ∧ u+b+c < 10^t ∧
        ∀ i < t+2, (3^u * 5^b * 7^c) / 10^i % 2 = 1
    have suf : ∀ i < t+2, x / 10^i % 2 = 1 :=
      fun i hi => odd_places odd _ ((Nat.pow_le_pow_right (by decide : 0 < 10)
        (show i ≤ t+1 by omega)).trans (low_length a b c t ht lo))
    have mem : a ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),rfl,hh,lo,hi,suf⟩
    have ne : S.Nonempty := ⟨a,mem⟩
    obtain ⟨_,eq,_,_,_,sx⟩ := mem_filter.mp (S.min'_mem ne)
    have uniq : S.min' ne = a := low_unique hb (S.min'_le a mem) (by omega) eq sx suf
    have ans := low t b c r ht hb tiny (by omega) (Nat.mod_lt _ (by positivity)) ne
    change (∀ d ∈ Nat.digits 10 (3^(S.min' ne) * 5^b * 7^c), Odd d) →
      digitProduct (3^(S.min' ne) * 5^b * 7^c) < 10 ∨
        Even (digitProduct (digitProduct (3^(S.min' ne) * 5^b * 7^c))) at ans
    rw [uniq] at ans
    exact ans odd
  · have big : 6*t+2 ≤ b := by omega
    let S := (range (10^t)).filter fun u =>
      6*t+2 ≤ u ∧ 12 < a+u+c ∧ 10^(t-1) ≤ a+u+c ∧ a+u+c < 10^t ∧
        ∀ i < 4*t+2, (3^a * 5^u * 7^c) / 10^i % 2 = 1
    have suf : ∀ i < 4*t+2, x / 10^i % 2 = 1 :=
      fun i hi => odd_places odd _ ((Nat.pow_le_pow_right (by decide : 0 < 10)
        (show i ≤ 4*t+1 by omega)).trans (high_length a b c t big))
    have mem : b ∈ S := mem_filter.mpr ⟨mem_range.mpr (by omega),big,hh,lo,hi,suf⟩
    have ne : S.Nonempty := ⟨b,mem⟩
    obtain ⟨_,ge,_,_,_,sx⟩ := mem_filter.mp (S.min'_mem ne)
    have uniq : S.min' ne = b := high_unique ht ge (S.min'_le b mem) (by omega) sx suf
    have ans := high t a c ht (by omega) (by omega) ne
    change (∀ d ∈ Nat.digits 10 (3^a * 5^(S.min' ne) * 7^c), Odd d) →
      digitProduct (3^a * 5^(S.min' ne) * 7^c) < 10 ∨
        Even (digitProduct (digitProduct (3^a * 5^(S.min' ne) * 7^c))) at ans
    rw [uniq] at ans
    exact ans odd

end OMA.R_oeis_a380137_R1_H2_R1
