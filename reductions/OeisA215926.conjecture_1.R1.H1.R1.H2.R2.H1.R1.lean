import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R2

-- Reduction OeisA215926.conjecture_1.R1.H1.R1.H2.R2.H1.R1 of step OeisA215926.conjecture_1.R1.H1.R1.H2.R2.H1
-- Credit: @Falcury

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R2_H1_R1

open Finset ArithmeticFunction

/-- Least prime five, with at least seven further primes. -/
def H1 : Prop :=
  ∀ m : ℕ, Odd m → IsSquare m → 7 ≤ m.primeFactors.card →
    (∀ q ∈ m.primeFactors, 5 < q) → 1 + 31 * sigma 1 m ≠ 50 * m

/-- All other possible least primes require at least 114 further primes. -/
def H2 : Prop :=
  ∀ p m : ℕ, p.Prime → (p % 24 = 5 ∨ p % 24 = 23) → 23 ≤ p →
    Odd m → IsSquare m → 114 ≤ m.primeFactors.card → (∀ q ∈ m.primeFactors, p < q) →
    1 + (1 + p + p ^ 2) * sigma 1 m ≠ 2 * (p ^ 2 * m)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0321cb8de3e0fde7cce7f93a55a1d48ff91a804/reductions/OeisA215926.conjecture_2.R1.H1.R1.H1.R1.lean#L111-L121 (via LTS Wiki)
theorem divisor_eight {q x : ℕ} (ho : Odd q) (h : 2*x^2 ≡ 1 [MOD q]) :
    q%8=1 ∨ q%8=7 := by
  have cast_h : (2*(x:ℤ)^2) ≡ 1 [ZMOD (q:ℤ)] := by exact_mod_cast h
  have j := jacobiSym.mod_left' cast_h
  rw [jacobiSym.mul_left,jacobiSym.pow_left,jacobiSym.one_left,
    jacobiSym.at_two ho,ZMod.χ₈_nat_eq_if_mod_eight] at j
  have odd : q%2 ≠ 0 := by have := Nat.odd_iff.mp ho; omega
  rw [if_neg odd] at j
  by_contra no
  rw [if_neg no] at j
  nlinarith [sq_nonneg (jacobiSym (x:ℤ) q)]

-- Credit: @mejiasd3v, adapted from @woshuajolk
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d0321cb8de3e0fde7cce7f93a55a1d48ff91a804/reductions/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.lean#L31-L72 (via LTS Wiki)
lemma sigma_prime_pow_mul_pred_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    ArithmeticFunction.sigma 1 (p ^ a) * (p - 1) + 1 = p ^ (a + 1) := by
  rw [sigma_one_apply_prime_pow hp]
  have h := geom_sum_mul_add (p - 1) (a + 1)
  have hp1 : p - 1 + 1 = p := Nat.sub_add_cancel hp.one_lt.le
  rw [hp1] at h
  exact h

/-- The general bound `σ(n) ∏_{p|n} (p-1) < n ∏_{p|n} p` for `n ≥ 2`. -/
theorem sigma_mul_prod_pred_lt (n : ℕ) (hn : 2 ≤ n) :
    ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1) <
      n * ∏ p ∈ n.primeFactors, p := by
  have hn0 : n ≠ 0 := by omega
  have hσ : ArithmeticFunction.sigma 1 n =
      ∏ p ∈ n.primeFactors, ArithmeticFunction.sigma 1 (p ^ n.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization _ hn0, Finsupp.prod,
      Nat.support_factorization]
  have hnprod : n = ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hn0]
    rw [Finsupp.prod, Nat.support_factorization]
  have hne : n.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr (by omega)
  calc ArithmeticFunction.sigma 1 n * ∏ p ∈ n.primeFactors, (p - 1)
      = ∏ p ∈ n.primeFactors,
          (ArithmeticFunction.sigma 1 (p ^ n.factorization p) * (p - 1)) := by
        rw [hσ, Finset.prod_mul_distrib]
    _ < ∏ p ∈ n.primeFactors, (p ^ n.factorization p * p) := by
        apply Finset.prod_lt_prod_of_nonempty
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          have h2 : 2 ≤ p ^ (n.factorization p + 1) :=
            le_trans hpp.two_le (Nat.le_self_pow (by omega) p)
          omega
        · intro p hp
          have hpp := Nat.prime_of_mem_primeFactors hp
          have h := sigma_prime_pow_mul_pred_add_one hpp (n.factorization p)
          rw [pow_succ] at h
          omega
        · exact hne
    _ = (∏ p ∈ n.primeFactors, p ^ n.factorization p) * ∏ p ∈ n.primeFactors, p := by
        rw [Finset.prod_mul_distrib]
    _ = n * ∏ p ∈ n.primeFactors, p := by rw [← hnprod]

theorem compare_support {S T : Finset ℕ} {B : ℕ} (hB : 1 < B)
    (ht : ∀ q ∈ T, 1 < q ∧ q ≤ B) (hs : ∀ q ∈ S, 1 < q)
    (outside : ∀ q ∈ S, q ∉ T → B ≤ q) (size : S.card ≤ T.card) :
    (∏ q ∈ S, q)*(∏ q ∈ T, (q-1)) ≤ (∏ q ∈ T, q)*(∏ q ∈ S, (q-1)) := by
  let r (q : ℕ) := (q : ℚ) / ((q-1 : ℕ) : ℚ)
  have pos (q : ℕ) (hq : 1 < q) : 0 < ((q-1 : ℕ) : ℚ) :=
    Nat.cast_pos.mpr (by omega)
  have anti (a b : ℕ) (ha : 1 < a) (ab : a ≤ b) : r b ≤ r a := by
    apply (div_le_div_iff₀ (pos b (by omega)) (pos a ha)).mpr
    rw [Nat.cast_sub (by omega : 1 ≤ a),Nat.cast_sub (by omega : 1 ≤ b),Nat.cast_one]
    have : (a : ℚ) ≤ b := by exact_mod_cast ab
    nlinarith
  have one : 1 ≤ r B := (one_le_div (pos B hB)).mpr (by exact_mod_cast Nat.sub_le B 1)
  have nn (q : ℕ) : 0 ≤ r q := by unfold r; positivity
  have bound : ∏ q ∈ S \ T, r q ≤ ∏ q ∈ T \ S, r q := by
    calc
      _ ≤ ∏ _q ∈ S \ T, r B := by
        apply prod_le_prod (fun q _ => nn q)
        intro q hq
        exact anti _ _ hB (outside q (mem_sdiff.mp hq).1 (mem_sdiff.mp hq).2)
      _ ≤ ∏ _q ∈ T \ S, r B := by
        rw [prod_const,prod_const]
        exact pow_le_pow_right₀ one (card_sdiff_le_card_sdiff_iff.mpr size)
      _ ≤ _ := by
        apply prod_le_prod (fun _ _ => nn B)
        intro q hq
        exact anti _ _ (ht q (mem_sdiff.mp hq).1).1 (ht q (mem_sdiff.mp hq).1).2
  have h : ∏ q ∈ S, r q ≤ ∏ q ∈ T, r q := by
    have left : (∏ q ∈ S \ T, r q)*(∏ q ∈ S ∩ T, r q) = ∏ q ∈ S, r q := by
      simpa using prod_sdiff (f := r) (inter_subset_left : S ∩ T ⊆ S)
    have right : (∏ q ∈ T \ S, r q)*(∏ q ∈ S ∩ T, r q) = ∏ q ∈ T, r q := by
      rw [inter_comm]
      simpa using prod_sdiff (f := r) (inter_subset_left : T ∩ S ⊆ T)
    rw [← left,← right]
    exact mul_le_mul_of_nonneg_right bound (prod_nonneg fun q _ => nn q)
  unfold r at h
  rw [prod_div_distrib,prod_div_distrib] at h
  have c := (div_le_div_iff₀ (prod_pos fun q hq => pos q (hs q hq))
    (prod_pos fun q hq => pos q (ht q hq).1)).mp h
  apply (Nat.cast_le (α := ℚ)).mp
  simp only [Nat.cast_mul,Nat.cast_prod]
  exact c

theorem need_more {p m B : ℕ} (hm : 2 ≤ m)
    (eq : 1 + (1+p+p^2)*sigma 1 m = 2*(p^2*m)) (T : Finset ℕ)
    (hB : 1 < B) (ht : ∀ q ∈ T, 1 < q ∧ q ≤ B)
    (outside : ∀ q ∈ m.primeFactors, q ∉ T → B ≤ q)
    (weak : (1+p+p^2)*(∏ q ∈ T, q) < 2*p^2*(∏ q ∈ T, (q-1))) :
    T.card < m.primeFactors.card := by
  by_contra! h
  let P := ∏ q ∈ m.primeFactors, q
  let D := ∏ q ∈ m.primeFactors, (q-1)
  let A := ∏ q ∈ T, q
  let B' := ∏ q ∈ T, (q-1)
  have dp : 0 < D := prod_pos fun q hq => Nat.sub_pos_of_lt (Nat.prime_of_mem_primeFactors hq).one_lt
  have dm : D ≤ m := by
    apply le_trans _ (Nat.le_of_dvd (by omega : 0 < m) (Nat.prod_primeFactors_dvd m))
    exact prod_le_prod (by intros; omega) (fun q _ => Nat.sub_le q 1)
  have cmp : P*B' ≤ A*D := compare_support hB ht
    (fun q hq => (Nat.prime_of_mem_primeFactors hq).one_lt) outside h
  have bp : 0 < B' := prod_pos fun q hq => Nat.sub_pos_of_lt (ht q hq).1
  have gap : (1+p+p^2)*P < 2*p^2*D := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le B')
    change (1+p+p^2)*A < 2*p^2*B' at weak
    nlinarith only [Nat.mul_le_mul_left (1+p+p^2) cmp,Nat.mul_lt_mul_of_pos_right weak dp]
  have sg : sigma 1 m * D < m * P := sigma_mul_prod_pred_lt m hm
  nlinarith only [congrArg (· * D) eq, dm,
    Nat.mul_lt_mul_of_pos_left sg (show 0 < 1+p+p^2 by positivity),
    Nat.mul_le_mul_left m (Nat.succ_le_of_lt gap)]

theorem six_shape {m : ℕ} (hm : 2 ≤ m)
    (least : ∀ q ∈ m.primeFactors, 5 < q)
    (eq : 1 + (1+5+5^2)*sigma 1 m = 2*(5^2*m)) (low : m.primeFactors.card ≤ 6) :
    ({7,11,13,17,19} : Finset ℕ) ⊆ m.primeFactors ∧
    (23 ∈ m.primeFactors ∨ 29 ∈ m.primeFactors) := by
  have large (q : ℕ) (hq : q ∈ m.primeFactors) :
      q ∈ ({7,11,13,17,19,23,29} : Finset ℕ) ∨ 31 ≤ q := by
    have test : ∀ n ∈ range 31, 5 < n → n.Prime → n ∈ ({7,11,13,17,19,23,29} : Finset ℕ) := by decide
    by_cases h : q < 31
    · exact .inl (test q (mem_range.mpr h) (least q hq) (Nat.prime_of_mem_primeFactors hq))
    · exact .inr (by omega)
  constructor
  · intro r hr
    by_contra miss
    let T := ({7,11,13,17,19,23,29} : Finset ℕ).erase r
    have table : ∀ t ∈ ({7,11,13,17,19} : Finset ℕ),
        let A := ({7,11,13,17,19,23,29} : Finset ℕ).erase t
        A.card = 6 ∧ (∀ q ∈ A, 1 < q ∧ q ≤ 29) ∧
          (1+5+5^2)*(∏ q ∈ A, q) < 2*5^2*(∏ q ∈ A, (q-1)) := by decide +kernel
    obtain ⟨card,lim,gap⟩ := table r hr
    have outside : ∀ q ∈ m.primeFactors, q ∉ T → 29 ≤ q := by
      intro q hq ho
      rcases large q hq with mem|big
      · exact (ho (mem_erase.mpr ⟨fun e => miss (e ▸ hq),mem⟩)).elim
      · omega
    have := need_more hm eq T (by decide : 1 < 29) lim outside gap
    change T.card = 6 at card
    omega
  · by_contra! h
    let T : Finset ℕ := {7,11,13,17,19,31}
    have outside : ∀ q ∈ m.primeFactors, q ∉ T → 31 ≤ q := by
      intro q hq ho
      rcases large q hq with mem|big
      · simp [T] at mem ho
        grind
      · exact big
    have := need_more hm eq T (by decide : 1 < 31) (by decide) outside (by decide +kernel)
    have card : T.card = 6 := by decide
    omega

theorem large_divisor {m b : ℕ} (hm : 2 ≤ m)
    (eq : 1 + (1+5+5^2)*sigma 1 m = 2*(5^2*m)) (hb : b ∣ m)
    (gap : 50*b < 31*sigma 1 b) : False := by
  have bp := Nat.pos_of_dvd_of_pos hb (by omega : 0 < m)
  have h := Nat.abundancyIndex_le_of_dvd (by omega : m ≠ 0) hb
  rw [Nat.abundancyIndex,Nat.abundancyIndex,← sigma_one_apply,← sigma_one_apply] at h
  have cmp : sigma 1 b * m ≤ sigma 1 m * b := by
    exact_mod_cast (div_le_div_iff₀ (Nat.cast_pos.mpr bp)
      (Nat.cast_pos.mpr (by omega : 0 < m))).mp h
  nlinarith only [Nat.mul_lt_mul_of_pos_right gap (show 0 < m by omega),
    Nat.mul_le_mul_left 31 cmp,congrArg (· * b) eq, bp]

theorem seven {m : ℕ} (hm : 2 ≤ m) (sq : IsSquare m)
    (least : ∀ q ∈ m.primeFactors, 5 < q)
    (eq : 1 + (1+5+5^2)*sigma 1 m = 2*(5^2*m)) : 7 ≤ m.primeFactors.card := by
  by_contra! h
  obtain ⟨base,tail⟩ := six_shape hm least eq (by omega)
  have hm0 : m ≠ 0 := by omega
  have high (q : ℕ) (hq : q ∈ m.primeFactors) :
      q^2 ∣ m ∧ (¬ sigma 1 (q^2) ∣ sigma 1 m → q^4 ∣ m) := by
    have pr := Nat.prime_of_mem_primeFactors hq
    have par : Even (m.factorization q) := by
      obtain ⟨a,ha⟩ := sq
      have ha0 : a ≠ 0 := by intro h0; simp [h0] at ha; omega
      rw [ha,Nat.factorization_mul ha0 ha0,Finsupp.add_apply]
      exact ⟨a.factorization q,rfl⟩
    have ep := pr.factorization_pos_of_dvd hm0 (Nat.dvd_of_mem_primeFactors hq)
    obtain ⟨a,ha⟩ := par
    refine ⟨(pr.pow_dvd_iff_le_factorization hm0).mpr (by omega), fun no => ?_⟩
    apply (pr.pow_dvd_iff_le_factorization hm0).mpr
    by_contra! low
    apply no
    have split := Nat.ordProj_mul_ordCompl_eq_self m q
    have co := (Nat.coprime_ordCompl pr hm0).pow_left (m.factorization q)
    rw [show 2 = m.factorization q by omega]
    exact ⟨sigma 1 (m / q^(m.factorization q)),by
      rw [← isMultiplicative_sigma.map_mul_of_coprime co,split]⟩
  have seven4 : 7^4 ∣ m := by
    apply (high 7 (base (by decide))).2
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 7)]
    intro hd
    have d : 3 ∣ sigma 1 m := dvd_trans (by decide) hd
    obtain ⟨x,hx⟩ := sq
    have red : 2*(5*x)^2 ≡ 1 [MOD 3] := by
      rw [show 2*(5*x)^2 = 1 + (1+5+5^2)*sigma 1 m by rw [eq,hx]; ring]
      exact (Nat.modEq_iff_dvd' (by omega)).mpr
        (by simpa only [Nat.add_sub_cancel_left] using dvd_mul_of_dvd_right d (1+5+5^2)) |>.symm
    have := divisor_eight (by decide : Odd 3) red
    omega
  have eleven4 : 11^4 ∣ m := by
    apply (high 11 (base (by decide))).2
    rw [sigma_one_apply_prime_pow (by decide : Nat.Prime 11)]
    intro hd
    have d : 7 ∣ sigma 1 m := dvd_trans (by decide) hd
    have d' : 7 ∣ m := Nat.dvd_of_mem_primeFactors (base (by decide))
    omega
  have d13 := (high 13 (base (by decide))).1
  have d17 := (high 17 (base (by decide))).1
  have d19 := (high 19 (base (by decide))).1
  have join {a b s t : ℕ} (ha : a ∣ m ∧ sigma 1 a = s) (hb : b ∣ m ∧ sigma 1 b = t)
      (hc : Nat.Coprime a b) : a*b ∣ m ∧ sigma 1 (a*b) = s*t := by
    exact ⟨hc.mul_dvd_of_dvd_of_dvd ha.1 hb.1, by
      rw [isMultiplicative_sigma.map_mul_of_coprime hc,ha.2,hb.2]⟩
  have part (p k : ℕ) (pr : p.Prime) (hd : p^k ∣ m) :
      p^k ∣ m ∧ sigma 1 (p^k) = ∑ i ∈ range (k+1), p^i :=
    ⟨hd, sigma_one_apply_prime_pow pr⟩
  have d := join (join (join (join (part 7 4 (by decide) seven4)
      (part 11 4 (by decide) eleven4) (by decide))
      (part 13 2 (by decide) d13) (by decide))
      (part 17 2 (by decide) d17) (by decide))
      (part 19 2 (by decide) d19) (by decide)
  have finish {a s : ℕ} (h : a ∣ m ∧ sigma 1 a = s) (hs : 50*a < 31*s) : False :=
    large_divisor hm eq h.1 (h.2.symm ▸ hs)
  rcases tail with h23 | h29
  · exact finish (join d (part 23 2 (by decide) (high 23 h23).1) (by decide)) (by decide +kernel)
  · exact finish (join d (part 29 2 (by decide) (high 29 h29).1) (by decide)) (by decide +kernel)

theorem test_table :
    let T := ((range 677).filter fun q => 23 < q ∧ q.Prime)
    T.card = 113 ∧
    (1+23+23^2)*(∏ q ∈ T, q) < 2*23^2*(∏ q ∈ T, (q-1)) := by
  decide +kernel

theorem big_case {p m : ℕ} (hp : 23 ≤ p) (hm : 2 ≤ m)
    (least : ∀ q ∈ m.primeFactors, p < q)
    (eq : 1 + (1+p+p^2)*sigma 1 m = 2*(p^2*m)) : 114 ≤ m.primeFactors.card := by
  let T := ((range 677).filter fun q => 23 < q ∧ q.Prime)
  have card : T.card = 113 := test_table.1
  have gap : (1+23+23^2)*(∏ q ∈ T, q) < 2*23^2*(∏ q ∈ T, (q-1)) := test_table.2
  have anti : (1+p+p^2)*23^2 ≤ (1+23+23^2)*p^2 := by
    nlinarith [Nat.mul_le_mul_left p hp]
  have weak : (1+p+p^2)*(∏ q ∈ T, q) < 2*p^2*(∏ q ∈ T, (q-1)) := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ (23:ℕ)^2 by decide)
    nlinarith only [Nat.mul_le_mul_right (∏ q ∈ T, q) anti,
      Nat.mul_lt_mul_of_pos_right gap (show 0 < p^2 by positivity)]
  have outside : ∀ q ∈ m.primeFactors, q ∉ T → 677 ≤ q := by
    intro q hq ho
    by_contra! h
    exact ho (mem_filter.mpr ⟨mem_range.mpr h,lt_of_le_of_lt hp (least q hq),
      Nat.prime_of_mem_primeFactors hq⟩)
  have := need_more hm eq T (by decide : 1 < 677) (fun q hq =>
    ⟨(mem_filter.mp hq).2.2.one_lt,(mem_range.mp (mem_filter.mp hq).1).le⟩) outside weak
  omega

theorem residues {p m : ℕ} (hp : p.Prime) (po : Odd p) (sq : IsSquare m)
    (eq : 1 + (1+p+p^2)*sigma 1 m = 2*(p^2*m)) : p%24 = 5 ∨ p%24 = 23 := by
  obtain ⟨x,hx⟩ := sq
  have eqn : 2*(p*x)^2 = 1 + (p^2+p+1)*sigma 1 m := by
    rw [add_comm (p^2+p) 1,add_comm (p^2) p,← add_assoc,eq,hx]
    ring
  have red (q : ℕ) (hq : q ∣ p^2+p+1) : 2*(p*x)^2 ≡ 1 [MOD q] := by
    rw [eqn]
    exact (Nat.modEq_iff_dvd' (by omega)).mpr
      (by simpa using dvd_mul_of_dvd_left hq (sigma 1 m)) |>.symm
  have odd : Odd (p^2+p+1) := (po.pow.add_odd po).add_one
  have eight := divisor_eight odd (red _ dvd_rfl)
  have no_one : p%3 ≠ 1 := by
    intro h1
    have d : 3 ∣ (p^2+p+1) := by
      apply Nat.dvd_of_mod_eq_zero
      rw [Nat.add_mod,Nat.add_mod (p^2) p,Nat.pow_mod,h1]
    have := divisor_eight (by decide : Odd 3) (red 3 d)
    omega
  have psq : p^2%8=1 := by
    have := Nat.odd_iff.mp po
    rw [pow_two,Nat.mul_mod]
    rcases (show p%8=1 ∨ p%8=3 ∨ p%8=5 ∨ p%8=7 by omega) with h|h|h|h <;> rw [h]
  rw [show (p^2+p+1)%8 = (p+2)%8 by omega] at eight
  have no_zero : p%3 ≠ 0 := by
    intro h
    have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three hp).mp (Nat.dvd_of_mod_eq_zero h)
    omega
  omega

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R2.H1 := by
  intro small big p m hp po mo sq count least eq
  have hm : 2 ≤ m := by
    by_contra! h
    interval_cases m <;> simp at count
  have res := residues hp po sq eq
  by_cases h : p = 5
  · subst p
    apply small m mo sq (seven hm sq least eq) least
    nlinarith only [eq]
  · have large : 23 ≤ p := by omega
    exact big p m hp res large mo sq (big_case large hm least eq) least eq

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R2_H1_R1
