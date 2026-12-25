import OMAReductions.R_Erdos417_erdos_417_parts_i_R2_H2_R1
import Mathlib

-- Credit: @Falcury
/-!
# Tightness for totient preimages from two coarse growth estimates

V(x) below counts distinct positive totients up to x. Dropping one odd
prime p from an input n replaces v = φ(n) by u = φ(n/p) with v/u equal
to p or p−1. For fixed n the resulting u are distinct. Charge the logarithm
of n/v to the row of divisors u of v which are themselves totients, with
weight u/v. Summing by columns costs at most a harmonic sum per u.

The two remaining growth estimates concern only the distribution of values,
independently of their preimages. They are motivated by K. Ford, The
distribution of totients, arXiv:1104.3264v2, Theorem 1.
-/
namespace OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R1_H2_R1

open Finset Filter
open scoped Classical

lemma charge_sum {s t : Finset ℕ} (f : ℕ → ℕ) (g h : ℕ → ℝ)
    (mem : ∀ i ∈ s, f i ∈ t) (inj : Set.InjOn f ↑s)
    (le : ∀ i ∈ s, g i ≤ h (f i)) (pos : ∀ j ∈ t, 0 ≤ h j) :
    ∑ i ∈ s, g i ≤ ∑ j ∈ t, h j := by
  calc
    _ ≤ ∑ i ∈ s, h (f i) := sum_le_sum le
    _ = ∑ j ∈ s.image f, h j := (sum_image inj).symm
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (image_subset_iff.mpr mem)
      (fun j hj _ => pos j hj)

lemma log_product {n : ℕ} (hn : 0 < n) :
    Real.log ((n : ℝ) / n.totient) ≤ ∑ p ∈ n.primeFactors, 2 / (p : ℝ) := by
  have ht := Nat.totient_pos.mpr hn
  have pr (p : ℕ) (hp : p ∈ n.primeFactors) : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
  have nz (p : ℕ) (hp : p ∈ n.primeFactors) : (p : ℝ)-1 ≠ 0 := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast pr p hp
    linarith
  have e : (n : ℝ) / n.totient = ∏ p ∈ n.primeFactors, (p : ℝ) / (p-1 : ℝ) := by
    rw [prod_div_distrib, div_eq_div_iff (by positivity) (prod_ne_zero_iff.mpr nz), mul_comm _ (n.totient : ℝ)]
    have key := congrArg (Nat.cast : ℕ → ℝ) (Nat.totient_mul_prod_primeFactors n).symm
    push_cast at key
    convert key using 2
    apply prod_congr rfl
    intro p hp
    rw [Nat.cast_sub (show 1 ≤ p by have := pr p hp; omega), Nat.cast_one]
  rw [e, Real.log_prod (fun p hp => div_ne_zero (by have := pr p hp; positivity) (nz p hp))]
  refine sum_le_sum fun p hp => ?_
  have ph : (2 : ℝ) ≤ p := by exact_mod_cast pr p hp
  have pa : (0 : ℝ) < p := by linarith
  have pb : (0 : ℝ) < p-1 := by linarith
  refine (Real.log_le_sub_one_of_pos (div_pos pa pb)).trans ?_
  field_simp
  linarith

lemma drop_prime {n p : ℕ} (hp : p ∈ n.primeFactors) :
    n.totient = p * (n/p).totient ∨ n.totient = (p-1) * (n/p).totient := by
  have prime := Nat.prime_of_mem_primeFactors hp
  have eq := Nat.mul_div_cancel' (Nat.dvd_of_mem_primeFactors hp)
  by_cases dv : p ∣ n/p
  · exact Or.inl ((congrArg Nat.totient eq).symm.trans (Nat.totient_mul_of_prime_of_dvd prime dv))
  · exact Or.inr ((congrArg Nat.totient eq).symm.trans (Nat.totient_mul_of_prime_of_not_dvd prime dv))

variable (V : ℝ → Finset ℕ)
    (spec : ∀ x : ℝ, ∀ u : ℕ, u ∈ V x ↔ 0 < u ∧ (u : ℝ) ≤ x ∧ u ∈ Set.range Nat.totient)
include spec

lemma row_estimate {n : ℕ} {x : ℝ} (hn : 0 < n) (hx : (n.totient : ℝ) ≤ x) :
    Real.log ((n : ℝ)/n.totient) ≤
      1 + 2 * ∑ u ∈ V x, if u ∣ n.totient then (u : ℝ)/n.totient else 0 := by
  let S := n.primeFactors.erase 2
  have ht := Nat.totient_pos.mpr hn
  have sub (p : ℕ) (hp : p ∈ S) : p ∈ n.primeFactors := (mem_erase.mp hp).2
  have odd (p : ℕ) (hp : p ∈ S) : Odd p :=
    (Nat.prime_of_mem_primeFactors (sub p hp)).odd_of_ne_two (mem_erase.mp hp).1
  have facts (p : ℕ) (hp : p ∈ S) :
      0 < (n/p).totient ∧ (n/p).totient ∣ n.totient ∧
        n.totient ≤ p * (n/p).totient := by
    have d := Nat.dvd_of_mem_primeFactors (sub p hp)
    have h := Nat.totient_dvd_of_dvd (Nat.div_dvd_of_dvd d)
    refine ⟨Nat.pos_of_dvd_of_pos h ht,h,?_⟩
    rcases drop_prime (sub p hp) with e|e
    · exact e.le
    · exact e.le.trans (Nat.mul_le_mul_right _ (Nat.sub_le _ _))
  have split : (∑ p ∈ n.primeFactors, 2 / (p : ℝ)) ≤
      1 + ∑ p ∈ S, 2 / (p : ℝ) := by
    by_cases h : 2 ∈ n.primeFactors
    · unfold S
      rw [← add_sum_erase _ _ h]
      norm_num
    · rw [show S = n.primeFactors from erase_eq_of_notMem h]
      linarith
  refine (log_product hn).trans (split.trans (add_le_add le_rfl ?_))
  rw [mul_sum]
  apply charge_sum (fun p => (n/p).totient)
  · intro p hp
    obtain ⟨pos,dv,_⟩ := facts p hp
    exact (spec _ _).mpr ⟨pos,(Nat.cast_le.mpr (Nat.le_of_dvd ht dv)).trans hx,_,rfl⟩
  · intro p hp q hq eq
    change (n/p).totient = (n/q).totient at eq
    have ep := drop_prime (sub p hp)
    rw [eq] at ep
    have eq' := drop_prime (sub q hq)
    have inj {r s : ℕ} (e : r * (n/q).totient = s * (n/q).totient) : r = s :=
      Nat.eq_of_mul_eq_mul_right (facts q hq).1 e
    obtain ⟨i,hi⟩ := odd p hp
    obtain ⟨j,hj⟩ := odd q hq
    rcases ep with ep|ep <;> rcases eq' with eq'|eq' <;>
      have := inj (ep.symm.trans eq') <;> omega
  · intro p hp
    obtain ⟨_,dvd,bd⟩ := facts p hp
    rw [if_pos dvd,← mul_div_assoc]
    have pp := (Nat.prime_of_mem_primeFactors (sub p hp)).pos
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    have h : (n.totient : ℝ) ≤ p * ((n/p).totient : ℝ) := by exact_mod_cast bd
    linarith
  · intro u _
    split <;> positivity

lemma column_estimate {x : ℝ} {u : ℕ} (hu : u ∈ V x) :
    (∑ v ∈ V x, if u ∣ v then (u : ℝ)/v else 0) ≤ 1 + Real.log (x/u) := by
  obtain ⟨pos,le,_⟩ := (spec x u).mp hu
  have up : 0 < (u : ℝ) := by positivity
  have hb := harmonic_floor_le_one_add_log (x/u) ((one_le_div up).mpr le)
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at hb
  rw [← sum_filter]
  refine le_trans ?_ hb
  apply charge_sum (fun v => v/u)
  · intro v hv
    obtain ⟨hv,dv⟩ := mem_filter.mp hv
    obtain ⟨vp,vx,_⟩ := (spec x v).mp hv
    have eq := Nat.div_mul_cancel dv
    refine mem_Icc.mpr ⟨Nat.pos_of_ne_zero (by intro h; rw [h,zero_mul] at eq; omega),?_⟩
    apply Nat.le_floor
    rw [le_div_iff₀ up,← Nat.cast_mul,eq]
    exact vx
  · intro v hv w hw he
    change v/u = w/u at he
    exact (Nat.div_mul_cancel (mem_filter.mp hv).2).symm.trans
      ((congrArg (· * u) he).trans (Nat.div_mul_cancel (mem_filter.mp hw).2))
  · intro v hv
    have dv := (mem_filter.mp hv).2
    have eq : ((v/u : ℕ) : ℝ) * u = v := by exact_mod_cast Nat.div_mul_cancel dv
    have vp := ((spec x v).mp (mem_filter.mp hv).1).1
    have hp : (0 : ℝ) < ((v/u : ℕ) : ℝ) := by
      exact_mod_cast Nat.div_pos (Nat.le_of_dvd vp dv) pos
    rw [← one_div,div_le_div_iff₀ (by positivity) hp]
    linarith
  · intro v _
    positivity

lemma log_budget {B : ℝ} (hb : 1 ≤ B)
    (half : ∀ x : ℝ, 0 < x → 2 * (V (x/B)).card ≤ (V x).card) (x : ℝ) (hx : 0 < x) :
    ∑ u ∈ V x, (1 + Real.log (x/u)) ≤ 2 * (1 + Real.log B) * (V x).card := by
  induction h : (V x).card using Nat.strong_induction_on generalizing x with
  | h k ih =>
    by_cases zero : k = 0
    · have h0 := card_eq_zero.mp (h.trans zero)
      rw [h0, sum_empty, zero, Nat.cast_zero, mul_zero]
    have bp : 0 < B := by linarith
    have yp := div_pos hx bp
    have yx := div_le_self hx.le hb
    have bs := Real.log_nonneg hb
    have hhalf := half x hx
    have hy := ih (V (x/B)).card (by omega) (x/B) yp rfl
    have sub : V (x/B) ⊆ V x := by
      intro u hu
      obtain ⟨p,l,r⟩ := (spec _ _).mp hu
      exact (spec _ _).mpr ⟨p,l.trans yx,r⟩
    have step : ∀ u ∈ V x, 1 + Real.log (x/u) ≤
        (1 + Real.log B) + if u ∈ V (x/B) then 1 + Real.log (x/B/u) else 0 := by
      intro u hu
      obtain ⟨p,_,r⟩ := (spec _ _).mp hu
      have pu : (0 : ℝ) < u := by positivity
      split
      · rw [Real.log_div hx.ne' pu.ne',Real.log_div yp.ne' pu.ne',
          Real.log_div hx.ne' bp.ne']
        linarith
      · rename_i no
        have lo : x/B < (u : ℝ) := lt_of_not_ge (fun h => no ((spec _ _).mpr ⟨p,h,r⟩))
        have le : x/u < B := by rwa [div_lt_iff₀ pu, mul_comm,← div_lt_iff₀ bp]
        linarith [Real.log_le_log (div_pos hx pu) le.le]
    refine (sum_le_sum step).trans ?_
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← sum_filter,
      filter_mem_eq_inter, inter_eq_right.mpr sub,h]
    have hreal : 2 * ((V (x/B)).card : ℝ) ≤ k := by exact_mod_cast hhalf.trans_eq h
    nlinarith [mul_le_mul_of_nonneg_left hreal (show 0 ≤ 1 + Real.log B by linarith)]

lemma tail_bound {B : ℝ} (hb : 1 ≤ B)
    (half : ∀ x : ℝ, 0 < x → 2 * (V (x/B)).card ≤ (V x).card)
    (δ : ℝ) (hd : 0 < δ) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ x : ℝ, 0 < x →
      (((V x).filter (fun v => v ∉ Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ k*x})).card : ℝ)
        ≤ δ * (V x).card := by
  let C := 1 + 4*(1 + Real.log B)
  have hc : 0 < C := by unfold C; linarith [Real.log_nonneg hb]
  obtain ⟨k,hk⟩ := exists_nat_gt (Real.exp (C/δ))
  have kp := lt_trans (Real.exp_pos _) hk
  have large := (Real.lt_log_iff_exp_lt kp).mpr hk
  refine ⟨k,by exact_mod_cast (show 0 < k by exact_mod_cast kp),?_⟩
  intro x hx
  let T := (V x).filter (fun v => v ∉ Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ k*x})
  let w := fun v u : ℕ => if u ∣ v then (u : ℝ)/v else 0
  let W := fun v => 1 + 2 * ∑ u ∈ V x, w v u
  have point (v : ℕ) (hv : v ∈ T) : C/δ ≤ W v := by
    obtain ⟨hv,miss⟩ := mem_filter.mp hv
    obtain ⟨pos,le,n,rfl⟩ := (spec x v).mp hv
    have np := Nat.totient_pos.mp pos
    have out : k*x < (n : ℝ) :=
      lt_of_not_ge fun h => miss ⟨n,⟨np,h⟩,rfl⟩
    have div : (k : ℝ) ≤ (n : ℝ)/n.totient := by
      rw [le_div_iff₀ (by positivity)]
      exact (mul_le_mul_of_nonneg_left le kp.le).trans out.le
    exact large.le.trans ((Real.log_le_log kp div).trans (row_estimate V spec np le))
  have upper : ∑ v ∈ V x, W v ≤ C * (V x).card := by
    unfold W
    rw [sum_add_distrib, sum_const, nsmul_eq_mul, ← mul_sum, sum_comm]
    have cols := (sum_le_sum (s := V x) (fun u hu => column_estimate V spec hu)).trans
      (log_budget V spec hb half x hx)
    unfold w C
    linarith
  have total : (T.card : ℝ) * (C/δ) ≤ C * (V x).card := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum point).trans
    refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) upper
    intro v _ _
    have nw : 0 ≤ ∑ u ∈ V x, w v u := by
      apply sum_nonneg
      intro u _
      unfold w
      split <;> positivity
    unfold W
    positivity
  rw [← mul_div_assoc,div_le_iff₀ hd] at total
  change (T.card : ℝ) ≤ _
  exact le_of_mul_le_mul_right (by linarith : (T.card : ℝ)*C ≤ δ * (V x).card * C) hc

lemma grows {B : ℝ} (hb : 1 ≤ B)
    (half : ∀ x : ℝ, 0 < x → 2 * (V (x/B)).card ≤ (V x).card)
    (j : ℕ) : ∀ᶠ x in atTop, j < (V x).card := by
  have bp : 0 < B := by linarith
  induction j with
  | zero =>
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
    apply card_pos.mpr
    exact ⟨1,(spec x 1).mpr ⟨by decide,by simpa using hx,1,Nat.totient_one⟩⟩
  | succ j ih =>
    obtain ⟨r,hr⟩ := eventually_atTop.1 ih
    filter_upwards [eventually_ge_atTop (r*B),eventually_gt_atTop (0 : ℝ)] with x hx pos
    have := hr (x/B) ((le_div_iff₀ bp).mpr hx)
    have := half x pos
    omega

omit spec in
lemma card_split (s : Finset ℕ) (D : Set ℕ) (fin : D.Finite) :
    (s.card : ℝ) ≤ D.ncard + ((s.filter (· ∉ D)).card : ℝ) := by
  have sub : (↑(s.filter (· ∈ D)) : Set ℕ) ⊆ D :=
    fun _ hu => (mem_filter.mp hu).2
  have le := Set.ncard_le_ncard sub fin
  rw [Set.ncard_coe_finset] at le
  exact_mod_cast (show s.card ≤ D.ncard + (s.filter (· ∉ D)).card by
    have := card_filter_add_card_filter_not (s := s) (fun u => u ∈ D)
    omega)

/-- Some fixed dilation at least doubles the number of positive values. -/
def H1 : Prop :=
  let A := fun x : ℝ => (Icc 1 ⌊x⌋₊).filter (fun u => u ∈ Set.range Nat.totient)
  ∃ B : ℝ, 1 ≤ B ∧ ∀ x : ℝ, 0 < x → 2 * (A (x/B)).card ≤ (A x).card

/-- Each fixed integral dilation has bounded growth at infinity. -/
def H2 : Prop :=
  let A := fun x : ℝ => (Icc 1 ⌊x⌋₊).filter (fun u => u ∈ Set.range Nat.totient)
  ∀ k : ℕ, 1 ≤ k → ∃ C : ℝ, 0 < C ∧
    ∀ᶠ x in atTop, ((A x).card : ℝ) ≤ C * (A (x/k)).card

omit spec in
theorem main : H1 → H2 → OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R1.H2 := by
  let A := fun x : ℝ => (Icc 1 ⌊x⌋₊).filter (fun u => u ∈ Set.range Nat.totient)
  let D := fun x : ℝ => Nat.totient '' {m : ℕ | 1 ≤ m ∧ (m : ℝ) ≤ x}
  have sp (x : ℝ) (u : ℕ) :
      u ∈ A x ↔ 0 < u ∧ (u : ℝ) ≤ x ∧ u ∈ Set.range Nat.totient := by
    simp only [A,mem_filter,mem_Icc]
    constructor
    · rintro ⟨⟨p,h⟩,r⟩
      have xpos : 0 ≤ x := by
        by_contra! neg
        rw [Nat.floor_of_nonpos neg.le] at h
        omega
      exact ⟨p,(Nat.le_floor_iff xpos).mp h,r⟩
    · rintro ⟨p,h,r⟩
      exact ⟨⟨p,Nat.le_floor h⟩,r⟩
  have fin (x : ℝ) : (D x).Finite := by
    apply Set.Finite.image
    exact (Set.finite_Iic ⌊x⌋₊).subset fun _ h => Nat.le_floor h.2
  intro lower upper ε he
  obtain ⟨B,hb,half⟩ := lower
  obtain ⟨q,hq,cut⟩ := tail_bound A sp hb half (1/2) (by norm_num)
  obtain ⟨C,hc,scale⟩ := upper q hq
  let δ := ε / (8*C)
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨k,hk,small⟩ := tail_bound A sp hb half δ hd
  obtain ⟨j,hj⟩ := exists_nat_gt (1/δ)
  refine ⟨k,hk,?_⟩
  filter_upwards [scale, grows A sp hb half j, eventually_gt_atTop (0 : ℝ)] with x hs hjx hx
  have qp : (0 : ℝ) < q := by exact_mod_cast hq
  have bd := cut (x/q) (div_pos hx qp)
  rw [mul_div_cancel₀ _ qp.ne'] at bd
  have cmp : ((A (x/q)).card : ℝ) ≤ 2 * (D x).ncard := by
    have split := card_split (A (x/q)) (D x) (fin x)
    change (((A (x/q)).filter (· ∉ D x)).card : ℝ) ≤ 1/2 * (A (x/q)).card at bd
    linarith
  have major : ((A x).card : ℝ) ≤ C * (2 * (D x).ncard) :=
    hs.trans (mul_le_mul_of_nonneg_left cmp hc.le)
  have one : 1 < δ * (A x).card := by
    rw [mul_comm,← div_lt_iff₀ hd]
    exact hj.trans (by exact_mod_cast hjx)
  have prod : δ * (A x).card ≤ ε/4 * (D x).ncard := by
    refine (mul_le_mul_of_nonneg_left major hd.le).trans_eq ?_
    unfold δ
    field_simp
    ring
  have dp : 0 < ((D x).ncard : ℝ) := by
    by_contra! neg
    nlinarith
  let T := (A x).filter (· ∉ D (k*x))
  let S := {v : ℕ | v ∈ Set.range Nat.totient ∧ (v : ℝ) ≤ x ∧ 4 ∣ v} \ D (k*x)
  have sub : S ⊆ (↑(insert 0 T) : Set ℕ) := by
    rintro v ⟨⟨r,l,_⟩,miss⟩
    by_cases hv : v = 0
    · exact mem_insert.mpr (.inl hv)
    · exact mem_insert.mpr (.inr (mem_filter.mpr
        ⟨(sp _ _).mpr ⟨Nat.pos_of_ne_zero hv,l,r⟩,miss⟩))
  have card : S.ncard ≤ T.card + 1 := by
    have b := Set.ncard_le_ncard sub (insert 0 T).finite_toSet
    rw [Set.ncard_coe_finset] at b
    exact b.trans (card_insert_le _ _)
  have low : (T.card : ℝ) ≤ δ * (A x).card := small x hx
  change (S.ncard : ℝ) / (D x).ncard < ε
  rw [div_lt_iff₀ dp]
  have atMost : (S.ncard : ℝ) ≤ T.card + 1 := by exact_mod_cast card
  linarith

end OMA.R_Erdos417_erdos_417_parts_i_R2_H2_R1_H2_R1
