import OMAStatements.S_oeis_a377466
import Mathlib

/-! # Two perfect powers in a short prime gap give a high-quality abc triple -/

-- Reduction oeis-a377466.R1
-- Credit: @Falcury
-- Source: https://oeis.org/A377466

namespace OMA.R_oeis_a377466_R1
open UniqueFactorizationMonoid OMA.S_oeis_a377466

/-- In a sufficiently short interval the two exponents cannot both be two.
The product of the bases therefore costs only 1/2 + 1/3 of the height. -/
private theorem bases {u v i j x y : ℕ} (hu : 2 ≤ u) (hv : 2 ≤ v)
    (hi : 2 ≤ i) (hj : 2 ≤ j) (hx : x = u^i) (hy : y = v^j)
    (hxy : x < y) (hd : (y-x)^10 < y) : (u*v)^6 ≤ y^5 := by
  have hu2 : u^2 ≤ y := (Nat.pow_le_pow_right (by omega) hi).trans (by omega)
  have hv2 : v^2 ≤ y := (Nat.pow_le_pow_right (by omega) hj).trans hy.ge
  by_cases hi3 : 3 ≤ i
  · have hu3 : u^3 ≤ y := (Nat.pow_le_pow_right (by omega) hi3).trans (by omega)
    rw [mul_pow, show u^6 = (u^3)^2 by ring, show v^6 = (v^2)^3 by ring,
      show y^5 = y^2*y^3 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hu3 _) (Nat.pow_le_pow_left hv2 _)
  by_cases hj3 : 3 ≤ j
  · have hv3 : v^3 ≤ y := (Nat.pow_le_pow_right (by omega) hj3).trans hy.ge
    rw [mul_pow, show u^6 = (u^2)^3 by ring, show v^6 = (v^3)^2 by ring,
      show y^5 = y^3*y^2 by ring]
    exact Nat.mul_le_mul (Nat.pow_le_pow_left hu2 _) (Nat.pow_le_pow_left hv3 _)
  rw [show i = 2 by omega] at hx
  rw [show j = 2 by omega] at hy
  have huv : u+1 ≤ v := by
    by_contra! h
    have := Nat.pow_le_pow_left (show v ≤ u by omega) 2
    omega
  have hdiff : v ≤ y-x := by
    nlinarith [Nat.sub_add_cancel hxy.le, Nat.mul_le_mul_right v huv,
      Nat.mul_le_mul_left u (show u ≤ v by omega)]
  have hpow : v^2 ≤ (y-x)^10 :=
    (Nat.pow_le_pow_left hdiff 2).trans (Nat.pow_le_pow_right (by omega) (by decide))
  omega

private theorem radical_bound {a b c u v i j : ℕ} (hu : 0 < u) (hv : 0 < v)
    (hb : 0 < b) (ha : a ∣ u^i) (hc : c ∣ v^j) :
    radical (a*b*c) ≤ u*v*b := by
  have ra : radical a ∣ u :=
    (radical_dvd_radical ha (by positivity)).trans (radical_pow_dvd.trans radical_dvd_self)
  have rc : radical c ∣ v :=
    (radical_dvd_radical hc (by positivity)).trans (radical_pow_dvd.trans radical_dvd_self)
  rw [mul_right_comm u v b]
  exact Nat.le_of_dvd (by positivity) (radical_mul_dvd.trans
    (mul_dvd_mul (radical_mul_dvd.trans (mul_dvd_mul ra radical_dvd_self)) rc))

private theorem quality {g b c y d w R : ℕ} (hg : 0 < g) (hw : 0 < w)
    (hy : c*g = y) (hd : b*g = d) (hd10 : d^10 < y)
    (hw6 : w^6 ≤ y^5) (hr : R ≤ w*b) : R^15 < c^14 := by
  have hrg : R*g ≤ w*d := by
    rw [← hd, ← mul_assoc]
    exact Nat.mul_le_mul_right _ hr
  have strict : (R*g)^30 < y^28 := by
    calc
      _ ≤ (w*d)^30 := Nat.pow_le_pow_left hrg _
      _ = (w^6)^5 * (d^10)^3 := by ring
      _ < (w^6)^5 * y^3 := Nat.mul_lt_mul_of_pos_left
        (Nat.pow_lt_pow_left hd10 (by decide)) (by positivity)
      _ ≤ (y^5)^5 * y^3 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hw6 _)
      _ = y^28 := by ring
  by_contra! h
  apply strict.not_ge
  calc
    y^28 = (c^14)^2 * g^28 := by rw [← hy]; ring
    _ ≤ (R^15)^2 * g^30 := Nat.mul_le_mul (Nat.pow_le_pow_left h _)
      (Nat.pow_le_pow_right hg (by decide))
    _ = (R*g)^30 := by ring

/-- A close pair produces a primitive triple, with the original height
bounded by the square of the reduced height. No coprimality of the
two original powers is assumed. -/
theorem close_pair {x y : ℕ} (hx : IsPerfectPower x) (hy : IsPerfectPower y)
    (hlt : x < y) (hd : (y-x)^10 < y) :
    ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ a.Coprime b ∧ a+b = c ∧
      y < c^2 ∧ radical (a*b*c)^15 < c^14 := by
  obtain ⟨u,i,hu,hi,hx⟩ := hx
  obtain ⟨v,j,hv,hj,hy⟩ := hy
  have hx0 : 0 < x := by rw [hx]; positivity
  let g := x.gcd (y-x)
  let a := x / g
  let b := (y-x) / g
  let c := a+b
  have hg : 0 < g := Nat.gcd_pos_of_pos_left _ hx0
  have ha : a*g = x := Nat.div_mul_cancel (Nat.gcd_dvd_left _ _)
  have hb : b*g = y-x := Nat.div_mul_cancel (Nat.gcd_dvd_right _ _)
  have hc : c*g = y := by unfold c; rw [add_mul, ha, hb]; omega
  have ha0 : 0 < a := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at ha; omega)
  have hb0 : 0 < b := Nat.pos_of_ne_zero (by intro h; rw [h, zero_mul] at hb; omega)
  have hgd : g ≤ y-x := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  have hgg : g^2 < y := lt_of_le_of_lt
    ((Nat.pow_le_pow_right hg (show 2 ≤ 10 by decide)).trans (Nat.pow_le_pow_left hgd _)) hd
  refine ⟨a, b, c, ha0, hb0, Nat.coprime_div_gcd_div_gcd hg, rfl, ?_, ?_⟩
  · have hgc : g < c := by nlinarith
    nlinarith
  · have hr := radical_bound (a := a) (c := c) (u := u) (v := v)
      (i := i) (j := j) (by omega) (by omega) hb0
      ⟨g, by rw [ha, hx]⟩ ⟨g, by rw [hc, hy]⟩
    exact quality hg (by positivity) hc hb hd (bases hu hv hi hj hx hy hlt hd) hr

/-- An eventual tenth-power bound for consecutive prime gaps. -/
def H1 : Prop := ∃ K : ℕ, ∀ k ≥ K,
  (Nat.nth Nat.Prime k - Nat.nth Nat.Prime (k-1))^10 ≤ Nat.nth Nat.Prime (k-1)

/-- The fixed-exponent abc estimate needed here, only for large c. -/
def H2 : Prop := ∃ C : ℕ, ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b →
  a+b = c → C ≤ c → c^14 ≤ radical (a*b*c)^15

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a377466.main := by
  rintro ⟨K, gap⟩ ⟨C, abc⟩
  apply (Set.finite_Iio (max K (C^2))).subset
  intro k hk
  change k < max K (C^2)
  by_contra! h
  obtain ⟨hkK, hkC⟩ := max_le_iff.mp h
  let p := Nat.nth Nat.Prime (k-1)
  let q := Nat.nth Nat.Prime k
  have hp : C^2 ≤ p := by
    have := Nat.add_two_le_nth_prime (k-1)
    unfold p
    omega
  have hg : (q-p)^10 ≤ p := gap k hkK
  have impossible (x y : ℕ) (hx : p < x ∧ x < q ∧ IsPerfectPower x)
      (hy : p < y ∧ y < q ∧ IsPerfectPower y) (hlt : x < y) : False := by
    have hd : (y-x)^10 < y :=
      lt_of_le_of_lt ((Nat.pow_le_pow_left (show y-x ≤ q-p by omega) 10).trans hg) hy.1
    obtain ⟨a,b,c,ha,hb,hab,he,hc,hr⟩ := close_pair hx.2.2 hy.2.2 hlt hd
    have hcC : C ≤ c := by
      by_contra! hlt'
      have := Nat.pow_le_pow_left hlt'.le 2
      omega
    exact hr.not_ge (abc a b c ha hb hab he hcC)
  let T := {x : ℕ // p < x ∧ x < q ∧ IsPerfectPower x}
  have ht : 1 < Nat.card T := hk.2
  let : Finite T := Nat.finite_of_card_ne_zero (by omega)
  apply ht.not_ge
  refine Finite.card_le_one_iff_subsingleton.mpr ⟨fun x y => Subtype.ext ?_⟩
  rcases lt_trichotomy x.val y.val with hlt | he | hgt
  · exact (impossible _ _ x.property y.property hlt).elim
  · exact he
  · exact (impossible _ _ y.property x.property hgt).elim

end OMA.R_oeis_a377466_R1
