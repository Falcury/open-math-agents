import OMAReductions.R_Erdos891_erdos_891_variants_case_k_2_R1

-- Reduction Erdos891.erdos_891.variants.case_k_2.R1.H4.R2 of step Erdos891.erdos_891.variants.case_k_2.R1.H4
-- Credit: @Falcury

namespace OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R2

open Finset Filter ArithmeticFunction
open scoped ArithmeticFunction.omega

-- Credit: @drobison00
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0321cb8de3e0fde7cce7f93a55a1d48ff91a804/reductions/oeis-a325480.R1.H2.R1.lean#L114-L165 (via LTS Wiki)
private lemma power_gap (k e : ℕ) (h : 2^k+1=3^e ∨ 3^e+1=2^k) : 2^k≤8 ∧ 3^e≤9 := by
  by_cases small : k≤3
  · have b := pow_le_pow_right₀ (by decide : 1≤(2:ℕ)) small
    norm_num at b
    omega
  have tw (t : ℕ) : 2^(t+4)%80=16 ∨ 2^(t+4)%80=32 ∨ 2^(t+4)%80=64 ∨ 2^(t+4)%80=48 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [show t+1+4=(t+4)+1 by omega,pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have th (t : ℕ) : 3^t%80=1 ∨ 3^t%80=3 ∨ 3^t%80=9 ∨ 3^t%80=27 := by
    induction t with
    | zero => decide
    | succ t ih =>
      rw [pow_succ,Nat.mul_mod]
      rcases ih with h|h|h|h <;> rw [h] <;> decide
  have a := tw (k-4)
  rw [show k-4+4=k by omega] at a
  have b := th e
  omega

private lemma prime_choice {a : ℕ} (h : a ∈ Nat.smoothNumbers 4) {p : ℕ}
    (hp : p.Prime) (d : p∣a) : p=2 ∨ p=3 := by
  have s := Nat.mem_smoothNumbers'.1 h p hp d
  have big := hp.two_le
  omega

private lemma pure {a p q : ℕ} (hz : a ≠ 0) (h : ∀ r, r.Prime → r∣a → r=p ∨ r=q)
    (nd : ¬q∣a) : ∃ k : ℕ, a=p^k := by
  refine ⟨_,Nat.eq_prime_pow_of_unique_prime_dvd hz ?_⟩
  intro r pr d
  exact (h r pr d).resolve_right (by rintro rfl; exact nd d)

private lemma consecutive_smooth {a b : ℕ} (ha : a ∈ Nat.smoothNumbers 4)
    (hb : b ∈ Nat.smoothNumbers 4) (adj : a+1=b ∨ b+1=a) : a≤9 ∧ b≤9 := by
  have odd_side {x y : ℕ} (hx : x ∈ Nat.smoothNumbers 4) (hy : y ∈ Nat.smoothNumbers 4)
      (odd : ¬2∣x) (one : x+1=y ∨ y+1=x) : x≤9 ∧ y≤9 := by
    obtain ⟨e,he⟩ := pure hx.1 (fun r pr d => (prime_choice hx pr d).symm) odd
    by_cases ez : e=0
    · simp [ez] at he
      omega
    have three : 3∣x := he ▸ dvd_pow_self 3 ez
    have nd : ¬3∣y := by omega
    obtain ⟨k,hk⟩ := pure hy.1 (fun r pr d => prime_choice hy pr d) nd
    have h := power_gap k e (by omega)
    omega
  by_cases xodd : ¬2∣a
  · exact odd_side ha hb xodd adj
  · have yodd : ¬2∣b := by omega
    have h := odd_side hb ha yodd adj.symm
    omega

-- Credit: @EmadY
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0321cb8de3e0fde7cce7f93a55a1d48ff91a804/reductions/oeis-a064708.R1.lean#L168-L173 (via LTS Wiki)
lemma not_dvd_23 {q : ℕ} (hq : q.Prime) (h2 : q ≠ 2) (h3 : q ≠ 3) (x y : ℕ) :
    ¬ q ∣ 2 ^ x * 3 ^ y := by
  intro h
  rcases (Nat.Prime.dvd_mul hq).1 h with h | h
  · exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).1 (hq.dvd_of_dvd_pow h))
  · exact h3 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_three).1 (hq.dvd_of_dvd_pow h))

-- Adapted from @ordinarybob. We allow all positive exponents, assuming
-- only a lower bound on the product. Use reduction modulo 3 for squares.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0321cb8de3e0fde7cce7f93a55a1d48ff91a804/reductions/oeis-a064708.R1.H2.R2.lean#L24-L139 (via LTS Wiki)
private theorem small_cubic_factor {value twos threes : ℕ} (divides : value*(value+1)+1 ∣ 2^twos*3^threes) :
    value ≤ 1 := by
  let factor := value*(value+1)+1
  have evenProduct := (Nat.even_mul_succ_self value).two_dvd
  have oddFactor : ¬ 2 ∣ factor := by dsimp [factor]; omega
  have onlyThree : factor ∣ 3^threes := ((Nat.prime_two.coprime_iff_not_dvd.mpr oddFactor).pow_left twos).symm.dvd_of_dvd_mul_left divides
  obtain ⟨degree, _, power⟩ := (Nat.dvd_prime_pow Nat.prime_three).mp onlyThree
  have modNine := Nat.mod_modEq value 9
  have same := (modNine.mul (modNine.add_right 1)).add_right 1
  have table : ∀ r ∈ Finset.range 9, (r*(r+1)+1)%9 ≠ 0 := by decide
  have wrong : ¬ 9 ∣ factor := fun hd => table _ (Finset.mem_range.mpr (Nat.mod_lt _ (by decide)))
    (same.trans (Nat.modEq_zero_iff_dvd.mpr hd))
  have degreeSmall : degree ≤ 1 := by
    by_contra large
    apply wrong; rw [power]; exact pow_dvd_pow 3 (show 2 ≤ degree by omega)
  have low := Nat.pow_le_pow_right (by decide : 0 < 3) degreeSmall
  dsimp [factor] at power
  nlinarith [Nat.zero_le value]

private theorem no_square_neighbour {base twos threes : ℕ} (hu : 1 ≤ twos) (hv : 1 ≤ threes) (large : 288 < 2^twos*3^threes)
    (near : base^2+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = base^2) : False := by
  let smooth := 2^twos*3^threes
  have even : 2 ∣ smooth := (dvd_pow_self 2 (show twos ≠ 0 by omega)).trans (dvd_mul_right _ _)
  have three : 3 ∣ smooth := (dvd_pow_self 3 (show threes ≠ 0 by omega)).trans (dvd_mul_left _ _)
  change 288 < smooth at large
  rcases near with plus | minus
  · have zero : (smooth : ZMod 3) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr three
    have eq := congrArg (fun n : ℕ => (n : ZMod 3)) (show base^2+1 = smooth from plus)
    have bad : (base : ZMod 3)^2+1 = 0 := by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, zero] using eq
    exact (by decide : ∀ r : ZMod 3, r^2+1 ≠ 0) _ bad
  · change smooth+1 = base^2 at minus
    have oddBase : Odd base := Nat.not_even_iff_odd.mp (by
      intro evenBase
      have evenSquare := evenBase.two_dvd.trans (dvd_pow_self base (by decide : 2 ≠ 0))
      omega)
    obtain ⟨half, spec⟩ := oddBase
    have product : smooth = 4*half*(half+1) := by nlinarith [minus, spec]
    have first : half ∣ smooth := ⟨4*(half+1), by rw [product]; ring⟩
    have second : half+1 ∣ smooth := ⟨4*half, by rw [product]; ring⟩
    have sm {z : ℕ} (d : z ∣ smooth) : z ∈ Nat.smoothNumbers 4 := by
      apply Nat.mem_smoothNumbers'.mpr
      intro r hr hrz
      by_contra! h
      exact not_dvd_23 hr (by omega) (by omega) twos threes (hrz.trans d)
    have high : half ≤ 8 := by
      have := (consecutive_smooth (sm first) (sm second) (.inl rfl)).2
      omega
    have limit : smooth ≤ 288 := product ▸ Nat.mul_le_mul (Nat.mul_le_mul_left 4 high) (Nat.succ_le_succ high)
    omega

private theorem no_cube_neighbour {base twos threes : ℕ} (_hu : 1 ≤ twos) (_hv : 1 ≤ threes) (large : 288 < 2^twos*3^threes)
    (near : base^3+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = base^3) : False := by
  let smooth := 2^twos*3^threes
  change 288 < smooth at large
  cases base with
  | zero => change 0^3+1 = smooth ∨ smooth+1 = 0^3 at near; omega
  | succ prev =>
    rcases near with plus | minus
    · change (prev+1)^3+1 = smooth at plus
      have factor : prev*(prev+1)+1 ∣ smooth := ⟨prev+2, by rw [← plus]; ring⟩
      have bound := small_cubic_factor factor
      have upper := Nat.pow_le_pow_left (show prev+1 ≤ 2 by omega) 3
      omega
    · change smooth+1 = (prev+1)^3 at minus
      have factor : (prev+1)*(prev+1+1)+1 ∣ smooth := ⟨prev, by nlinarith [minus]⟩
      have bound := small_cubic_factor factor
      have upper := Nat.pow_le_pow_left bound 3
      omega

private theorem no_larger_power {base exponent twos threes : ℕ} (baseLarge : 1 < base)
    (prime : exponent.Prime) (degree : 3 < exponent) (hu : 1 ≤ twos) (hv : 1 ≤ threes)
    (near : base^exponent+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = base^exponent) : False := by
  let modulus := 2^twos*3^threes
  let elt := (base : ZMod modulus)^2
  have zero : (modulus : ZMod modulus) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr dvd_rfl
  have root : elt^exponent = 1 := by
    dsimp only [elt]; rw [← pow_mul, Nat.mul_comm 2 exponent, pow_mul]
    rcases near with plus | minus
    · have eq := congrArg (fun n : ℕ => (n : ZMod modulus)) (show base^exponent+1 = modulus from plus)
      have signed : (base : ZMod modulus)^exponent = -1 := eq_neg_iff_add_eq_zero.mpr (by
        simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, zero] using eq)
      simp [signed]
    · have eq := congrArg (fun n : ℕ => (n : ZMod modulus)) (show modulus+1 = base^exponent from minus)
      have signed : (base : ZMod modulus)^exponent = 1 := by simpa only [Nat.cast_add, Nat.cast_pow, Nat.cast_one, zero, zero_add] using eq.symm
      simp [signed]
  have finite := isOfFinOrder_iff_pow_eq_one.mpr ⟨exponent, prime.pos, root⟩
  have euler : elt^modulus.totient = 1 := by
    exact (show (finite.unit : ZMod modulus)^modulus.totient = 1 by
      simpa only [Units.val_pow_eq_pow_val, Units.val_one] using
        congrArg (fun unit : (ZMod modulus)ˣ => (unit : ZMod modulus)) (ZMod.pow_totient finite.unit))
  have phi : modulus.totient = 2^twos*3^(threes-1) := by
    obtain ⟨left, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show twos ≠ 0 by omega)
    obtain ⟨right, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show threes ≠ 0 by omega)
    rw [show modulus = 2^(left+1)*3^(right+1) by rfl, Nat.totient_mul (((by decide : Nat.Coprime 2 3).pow_left _).pow_right _),
      Nat.totient_prime_pow_succ Nat.prime_two, Nat.totient_prime_pow_succ Nat.prime_three, pow_succ 2]
    simp; ring
  rcases (Nat.dvd_prime prime).mp (orderOf_dvd_of_pow_eq_one root) with trivial | full
  · have eq : ((base^2 : ℕ) : ZMod modulus) = (1 : ℕ) := by simpa [elt] using orderOf_eq_one_iff.mp trivial
    have div := (Nat.modEq_iff_dvd' (Nat.one_le_pow 2 base (by omega))).mp ((ZMod.natCast_eq_natCast_iff _ _ _).mp eq).symm
    have pos : 0 < base^2-1 := Nat.sub_pos_of_lt (one_lt_pow₀ baseLarge (by decide))
    have upper := Nat.le_of_dvd pos div
    have growth := Nat.pow_lt_pow_of_lt baseLarge (show 2 < exponent by omega)
    change base^exponent+1 = modulus ∨ modulus+1 = base^exponent at near; omega
  · have div := orderOf_dvd_of_pow_eq_one euler
    rw [full, phi] at div
    exact not_dvd_23 prime (by omega) (by omega) _ _ div

theorem smooth_neighbour_prime {value twos threes : ℕ} (hu : 1 ≤ twos) (hv : 1 ≤ threes) (large : 288 < 2^twos*3^threes)
    (near : value+1 = 2^twos*3^threes ∨ 2^twos*3^threes+1 = value)
    (power : IsPrimePow value) : value.Prime := by
  obtain ⟨base, degree, prime, positive, rfl⟩ := (isPrimePow_nat_iff _).mp power
  by_cases one : degree = 1
  · simpa [one] using prime
  obtain ⟨exponent, exponentPrime, factor⟩ := Nat.exists_prime_and_dvd one
  obtain ⟨multiple, split⟩ := factor
  have nonzero : multiple ≠ 0 := by rintro rfl; simp at split; omega
  rw [split, Nat.mul_comm exponent multiple, pow_mul] at near
  by_cases two : exponent = 2
  · subst exponent; exact (no_square_neighbour hu hv large near).elim
  by_cases three : exponent = 3
  · subst exponent; exact (no_cube_neighbour hu hv large near).elim
  have low := exponentPrime.two_le
  exact (no_larger_power (one_lt_pow₀ prime.one_lt nonzero) exponentPrime (by omega) hu hv near).elim

theorem prime_piece {t x y u v : ℕ} (ht : t = 2^x*3^y) (hx : 1 ≤ x) (hy : 1 ≤ y)
    (large : 288 < t) (near : v+1=t ∨ t+1=v)
    (hu : 1 < u) (cop : u.Coprime v) (bad : ω (u*v) < 3) : v.Prime := by
  have wu := cardDistinctFactors_pos.mpr hu
  have wv := cardDistinctFactors_pos.mpr (show 1 < v by omega)
  rw [cardDistinctFactors_mul cop] at bad
  subst t
  exact smooth_neighbour_prime hx hy large near (cardDistinctFactors_eq_one_iff.mp (by omega))

theorem small_factor {p n : ℕ} (h : n.Prime) (hp : 1 < p) (hn : p < n) :
    ¬ p ∣ n := fun d => ((Nat.dvd_prime h).mp d).elim (by omega) (by omega)

theorem square_case {M a b : ℕ} (ha : 0 < a) (hb : 0 < b) (eq : M = 2^a*3^b)
    (size : 100000 ≤ M) (evenA : Even a) (evenB : Even b)
    (h2 : (M/2-1).Prime) (h3 : (M/3+1).Prime) (bad : ω (M-1) < 3) : False := by
  obtain ⟨x,xe⟩ := evenA
  obtain ⟨y,ye⟩ := evenB
  let t := 2^x*3^y
  have sq : M = t^2 := by rw [eq,xe,ye,pow_add,pow_add]; unfold t; ring
  have big : 288 < t := by
    by_contra! h
    have := Nat.pow_le_pow_left h 2
    omega
  have et : 2 ∣ t := dvd_mul_of_dvd_left (dvd_pow_self 2 (show x ≠ 0 by omega)) _
  have cop : Nat.Coprime (t-1) (t+1) := by
    rw [show t+1 = (t-1)+2 by omega, Nat.coprime_self_add_right]
    exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega) |>.symm
  have prod : M-1 = (t-1)*(t+1) := by
    have := Nat.sq_sub_sq t 1
    rw [one_pow,mul_comm] at this
    exact sq ▸ this
  rw [prod] at bad
  have left := prime_piece (t := t) (x := x) (y := y) rfl (by omega) (by omega)
    big (Or.inl (show t-1+1=t by omega)) (by omega : 1 < t+1) cop.symm (by rwa [mul_comm])
  have right := prime_piece (t := t) (x := x) (y := y) rfl (by omega) (by omega)
    big (Or.inr rfl) (by omega : 1 < t-1) cop bad
  have hL := small_factor left (by decide : 1 < 7) (by omega)
  have hR := small_factor right (by decide : 1 < 7) (by omega)
  have hH := small_factor h2 (by decide : 1 < 7) (by omega)
  have hT := small_factor h3 (by decide : 1 < 7) (by omega)
  have h2' : ¬7 ∣ 2*(M/2-1) := fun h =>
    ((by decide : Nat.Prime 7).dvd_mul.mp h).elim (by decide) hH
  have h3' : ¬7 ∣ 3*(M/3+1) := fun h =>
    ((by decide : Nat.Prime 7).dvd_mul.mp h).elim (by decide) hT
  have em : 2 ∣ M := by rw [eq]; exact dvd_mul_of_dvd_left (dvd_pow_self _ ha.ne') _
  have tm : 3 ∣ M := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have nm : ¬7 ∣ M := by rw [eq]; exact not_dvd_23 (by decide) (by decide) (by decide) a b
  have r : M%7 = (t%7)^2%7 := by rw [sq,Nat.pow_mod]
  have lt := Nat.mod_lt t (by decide : 0 < 7)
  interval_cases ht : t%7 <;> norm_num at r <;> omega

theorem parity_case {M a b : ℕ} (eq : M = 2^a*3^b)
    (res : M%5 = 1 ∨ M%5 = 4) : (Even a ∧ Even b) ∨ (Odd a ∧ Odd b) := by
  have h1 : (M : ZMod 5)^2 = 1 := by
    have e : (M : ZMod 5) = ((M%5 : ℕ) : ZMod 5) :=
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr (Nat.mod_modEq M 5).symm
    rw [e]
    rcases res with h | h <;> rw [h] <;> decide
  rw [eq,Nat.cast_mul,Nat.cast_pow,Nat.cast_pow,mul_pow,← pow_mul,← pow_mul,
    Nat.mul_comm a 2,Nat.mul_comm b 2,pow_mul,pow_mul,
    show ((2 : ℕ) : ZMod 5)^2 = -1 by decide,show ((3 : ℕ) : ZMod 5)^2 = -1 by decide] at h1
  rcases Nat.even_or_odd a with ha|ha <;> rcases Nat.even_or_odd b with hb|hb
  · exact .inl ⟨ha,hb⟩
  · rw [ha.neg_one_pow,hb.neg_one_pow] at h1
    exact absurd h1 (by decide)
  · rw [ha.neg_one_pow,hb.neg_one_pow] at h1
    exact absurd h1 (by decide)
  · exact .inr ⟨ha,hb⟩

-- The low-exponent boundary.
def H1 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 0 < a → 0 < b → M = 2^a*3^b →
    (a ≤ 2 ∨ b = 1) → ∀ i : ℕ, i ≤ 2 → ∃ m ∈ Ico (M-i) (M-i+6), 3 ≤ ω m

-- For offsets zero and one only the three positive prime shifts survive.
def H2 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 3 ≤ a → 2 ≤ b → M = 2^a*3^b →
    M%5 = 4 → (M/2+1).Prime → (M/3+1).Prime → (M/4+1).Prime →
    3 ≤ ω (M+1) ∨ (3 ≤ ω (M+5) ∧ 3 ≤ ω (M-1))

-- At offset two the surviving exponents are both odd, with twin primes around M/2.
def H3 : Prop :=
  ∀ᶠ M : ℕ in atTop, ∀ a b : ℕ, 3 ≤ a → 2 ≤ b → M = 2^a*3^b →
    Odd a → Odd b → (M%5 = 1 ∨ M%5 = 4) →
    (M/2-1).Prime → (M/2+1).Prime → (M/3+1).Prime →
    3 ≤ ω (M-1) ∨ 3 ≤ ω (M+1)

theorem main : H1 → H2 → H3 → OMA.R_Erdos891_erdos_891_variants_case_k_2_R1.H4 := by
  intro boundary forward middle
  filter_upwards [boundary,forward,middle,eventually_ge_atTop 100000] with M edge fwd mid size
  intro a b ha hb eq i hi
  by_cases low : a ≤ 2 ∨ b = 1
  · exact edge a b ha hb eq low i hi
  have ha3 : 3 ≤ a := by omega
  have hb2 : 2 ≤ b := by omega
  by_contra fail
  have bad (m : ℕ) (hl : M-i ≤ m) (hr : m < M-i+6) : ω m < 3 :=
    lt_of_not_ge fun good => fail ⟨m,mem_Ico.mpr ⟨hl,hr⟩,good⟩
  have half : M/2 = 2^(a-1)*3^b := by
    have e : M = 2*(2^(a-1)*3^b) := by
      conv_lhs => rw [eq,show a = a-1+1 by omega,pow_succ]
      ring
    omega
  have third : M/3 = 2^a*3^(b-1) := by
    have e : M = 3*(2^a*3^(b-1)) := by
      conv_lhs => rw [eq,show b = b-1+1 by omega,pow_succ]
      ring
    omega
  have quarter : M/4 = 2^(a-2)*3^b := by
    have e : M = 4*(2^(a-2)*3^b) := by
      conv_lhs => rw [eq,show a = a-2+2 by omega,pow_add]
      ring
    omega
  have e2 : 2 ∣ M/2 := by rw [half]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have e3 : 3 ∣ M/3 := by rw [third]; exact dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _
  have e4 : 2 ∣ M/4 := by rw [quarter]; exact dvd_mul_of_dvd_left (dvd_pow_self _ (by omega)) _
  have dm : 4 ∣ M := by
    rw [eq]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 (show 2 ≤ a by omega)) _
  have tm : 3 ∣ M := by rw [eq]; exact dvd_mul_of_dvd_right (dvd_pow_self _ hb.ne') _
  have nm : ¬5 ∣ M := by rw [eq]; exact not_dvd_23 (by decide) (by decide) (by decide) a b
  have p2 : (M/2+1).Prime := by
    apply prime_piece half (by omega) hb (by omega) (.inr rfl) (by decide : 1 < 2)
    · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
    · exact bad _ (by omega) (by omega)
  have p3 : (M/3+1).Prime := by
    apply prime_piece third ha (by omega) (by omega) (.inr rfl) (by decide : 1 < 3)
    · exact Nat.prime_three.coprime_iff_not_dvd.mpr (by omega)
    · exact bad _ (by omega) (by omega)
  have nm2 : ¬5 ∣ 2*(M/2+1) := fun h =>
    ((by decide : Nat.Prime 5).dvd_mul.mp h).elim (by decide) (small_factor p2 (by decide) (by omega))
  have nm3 : ¬5 ∣ 3*(M/3+1) := fun h =>
    ((by decide : Nat.Prime 5).dvd_mul.mp h).elim (by decide) (small_factor p3 (by decide) (by omega))
  have sieve (n : ℕ) (h0 : ¬5 ∣ n) (h2 : ¬5 ∣ n+2) (h3 : ¬5 ∣ n+3) :
      n%5 = 1 ∨ n%5 = 4 := by
    have r := Nat.mod_lt n (by decide : 0 < 5)
    interval_cases s : n%5 <;> omega
  rw [show 2*(M/2+1) = M+2 by omega] at nm2
  rw [show 3*(M/3+1) = M+3 by omega] at nm3
  have res := sieve M nm nm2 nm3
  have bp := bad (M+1) (by omega) (by omega)
  by_cases h : i = 2
  · have pm : (M/2-1).Prime := by
      apply prime_piece half (by omega) hb (by omega) (.inl (by omega)) (by decide : 1 < 2)
      · exact Nat.prime_two.coprime_iff_not_dvd.mpr (by omega)
      · exact bad _ (by omega) (by omega)
    have bm := bad (M-1) (by omega) (by omega)
    rcases parity_case eq res with ⟨ea,eb⟩|⟨oa,ob⟩
    · exact square_case ha hb eq size ea eb pm p3 bm
    · have := mid a b ha3 hb2 eq oa ob res pm p2 p3
      omega
  · have p4 : (M/4+1).Prime := by
      apply prime_piece quarter (by omega) hb (by omega) (.inr rfl) (by decide : 1 < 4)
      · exact (Nat.prime_two.coprime_iff_not_dvd.mpr (show ¬2 ∣ M/4+1 by omega)).pow_left 2
      · exact bad _ (by omega) (by omega)
    have nm4 : ¬5 ∣ 4*(M/4+1) := fun d =>
      ((by decide : Nat.Prime 5).dvd_mul.mp d).elim (by decide) (small_factor p4 (by decide) (by omega))
    rw [show 4*(M/4+1) = M+4 by omega] at nm4
    have r4 : M%5 = 4 := res.resolve_left fun he => nm4 ⟨M/5+1,by omega⟩
    have ans := fwd a b ha3 hb2 eq r4 p2 p3 p4
    by_cases z : i = 0
    · have := bad (M+5) (by omega) (by omega)
      omega
    · have := bad (M-1) (by omega) (by omega)
      omega

end OMA.R_Erdos891_erdos_891_variants_case_k_2_R1_H4_R2
