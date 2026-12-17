import OMAReductions.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.IntervalCases

/-!
# Reduced ratios and surplus sieve for three fifth powers

We use the pair cancellation and cyclotomic criteria of eoin-or in the parent
reduction. Each reduced ratio (a+b)/(y-c) has matching residues modulo 5.
A prime outside 1 mod 5 in a reduced entry also forces its fourth power there
and its fifth power in the original entry. Modulo 3 and weighted convexity
give quantitative separation. Finally we enumerate the surplus and y-c,
recovering two necessary squares without enumerating y.
-/

-- Reduction LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three.R2.H1.R1 of step LanderParkinSelfridge.lander_parkin_selfridge.variants.five_three.R2.H1
-- Credit: @Falcury

namespace OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2_H1_R1

open OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2

namespace QuinticRatio

/-- Weighted convexity with integer coefficients. -/
lemma tangent (x t : ℕ) : 5 * x * t^4 ≤ x^5 + 4*t^5 := by
  have h : (0:ℤ) ≤ ((x:ℤ)-t)^2 * ((x:ℤ)^3 + 2*x^2*(t:ℤ) + 3*x*t^2 + 4*t^3) := by
    positivity
  zify
  linarith

lemma holder (a b c y : ℕ) (hy : 0 < y)
    (eq : a^5 + b^5 + c^5 = y^5) : a + 6*b + 6*c < 11*y := by
  let L := a+6*b+6*c
  have h1 := tangent (19*a) L
  have h2 := tangent (38*b) (3*L)
  have h3 := tangent (38*c) (3*L)
  have h : L^5 ≤ 130321*a^5 + 154455*(b^5+c^5) := by
    dsimp [L] at *
    nlinarith only [h1,h2,h3,Nat.zero_le (b^5),Nat.zero_le (c^5)]
  have he : L^5 < (11*y)^5 := by
    have := Nat.pow_pos hy (n:=5)
    nlinarith only [h,eq,this,Nat.zero_le (a^5),Nat.zero_le (b^5),Nat.zero_le (c^5)]
  exact lt_of_not_ge (fun e => (not_le_of_gt he) (Nat.pow_le_pow_left e _))

lemma add_form (a b : ℕ) (ha : 0 < a) :
    ∃ F : ℕ, (a+b)*F = a^5+b^5 ∧ F+a^3*b+a*b^3 = a^4+a^2*b^2+b^4 := by
  have h := show (a+b)*(a^3*b+a*b^3) + (a^5+b^5) =
      (a+b)*(a^4+a^2*b^2+b^4) by ring
  have hd : (a+b) ∣ a^5+b^5 := by
    apply (Nat.dvd_add_right (dvd_mul_right (a+b) (a^3*b+a*b^3))).mp
    rw [h]; exact dvd_mul_right _ _
  obtain ⟨F,hF⟩ := hd
  refine ⟨F,hF.symm,?_⟩
  apply Nat.eq_of_mul_eq_mul_left (show 0 < a+b by omega)
  linarith

lemma sub_form (c y : ℕ) (hy : c < y) :
    ∃ G : ℕ, (y-c)*G + c^5 = y^5 ∧ G = y^4+y^3*c+y^2*c^2+y*c^3+c^4 := by
  refine ⟨_,?_,rfl⟩
  zify [hy.le]
  ring

lemma test5 (a b F : ℕ) (ha : ¬5 ∣ a) (hb : ¬5 ∣ b)
    (h : F+a^3*b+a*b^3 = a^4+a^2*b^2+b^4) :
    (5 ∣ a+b → F%25 = 5) ∧ (¬ 5 ∣ a+b → F%5 = 1) := by
  have aux : ∀ x < 25, ∀ y < 25, x%5 ≠ 0 → y%5 ≠ 0 →
      (if (x+y)%5 = 0 then (x^4+x^2*y^2+y^4)%25 = (5+x^3*y+x*y^3)%25
       else (x^4+x^2*y^2+y^4)%5 = (1+x^3*y+x*y^3)%5) := by decide +kernel
  have hc := aux (a%25) (Nat.mod_lt _ (by decide)) (b%25) (Nat.mod_lt _ (by decide))
    (by omega) (by omega)
  split at hc
  · have hs : (F+a^3*b+a*b^3)%25 = (5+a^3*b+a*b^3)%25 := by
      rw [h]; simpa only [Nat.pow_mod, Nat.mul_mod, Nat.add_mod, Nat.mod_mod] using hc
    omega
  · have hs : (F+a^3*b+a*b^3)%5 = (1+a^3*b+a*b^3)%5 := by
      rw [h]; simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod,
        Nat.mod_mod_of_dvd _ (show 5 ∣ 25 by decide)] using hc
    omega

lemma test5G (c y G : ℕ) (hc : ¬5 ∣ c) (hy : ¬5 ∣ y) (le : c < y)
    (h : G = y^4+y^3*c+y^2*c^2+y*c^3+c^4) :
    (5 ∣ y-c → G%25 = 5) ∧ (¬ 5 ∣ y-c → G%5 = 1) := by
  have aux : ∀ x < 25, ∀ z < 25, x%5 ≠ 0 → z%5 ≠ 0 →
      (if x%5 = z%5 then (x^4+x^3*z+x^2*z^2+x*z^3+z^4)%25 = 5
       else (x^4+x^3*z+x^2*z^2+x*z^3+z^4)%5 = 1) := by decide +kernel
  have he := aux (y%25) (Nat.mod_lt _ (by decide)) (c%25) (Nat.mod_lt _ (by decide))
    (by omega) (by omega)
  split at he
  · have hs : G%25 = 5 := by
      rw [h]; simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] using he
    omega
  · have hs : G%5 = 1 := by
      rw [h]; simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod,
        Nat.mod_mod_of_dvd _ (show 5 ∣ 25 by decide)] using he
    omega


lemma same_five (a b c y F G m n : ℕ)
    (ha : ¬5 ∣ a) (hb : ¬5 ∣ b) (hc : ¬5 ∣ c) (hy : ¬5 ∣ y)
    (lt : c < y) (sur : 5 ∣ (a+b+c-y)) (sl : y < a+b+c)
    (hf : F+a^3*b+a*b^3 = a^4+a^2*b^2+b^4)
    (hg : G = y^4+y^3*c+y^2*c^2+y*c^3+c^4)
    (eq : m*F=n*G) (cop : Nat.Coprime m n) :
    m%5 = n%5 ∧ ¬ 5 ∣ m ∧ ¬ 5 ∣ n := by
  have f := test5 a b F ha hb hf
  have g := test5G c y G hc hy lt hg
  have h : m%5 = n%5 := by
    by_cases h5 : 5 ∣ a+b
    · have hF := f.1 h5
      have hG := g.1 (by omega)
      have e := congrArg (· % 25) eq
      rw [Nat.mul_mod, Nat.mul_mod n, hF,hG] at e
      omega
    have hF := f.2 h5
    have hG := g.2 (by omega)
    have e := congrArg (· % 5) eq
    rw [Nat.mul_mod, Nat.mul_mod n,hF,hG] at e
    simpa using e
  have no : ¬(5 ∣ m ∧ 5 ∣ n) := by
    rintro ⟨hm,hn⟩
    have := Nat.dvd_gcd hm hn
    rw [cop.gcd_eq_one] at this
    omega
  omega

lemma lift_four (p X Y u v : ℕ) (pr : p.Prime) (e : u*X=v*Y)
    (h : p^4 ∣ Y) (nh : ¬ p ∣ X) : p^4 ∣ u := by
  apply ((pr.coprime_iff_not_dvd.mpr nh).pow_left 4).dvd_of_dvd_mul_right
  rw [e]
  exact dvd_mul_of_dvd_right h v

lemma force (m n g a b c y F G : ℕ)
    (ha : 0 < a) (lt : c < y)
    (hprim : Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1)
    (hf : (a+b)*F = a^5+b^5) (hf' : F+a^3*b+a*b^3 = a^4+a^2*b^2+b^4)
    (hg : (y-c)*G + c^5 = y^5) (hg' : G = y^4+y^3*c+y^2*c^2+y*c^3+c^4)
    (hA : a+b = g*m) (hD : y-c = g*n) (eq : m*F=n*G)
    (cop : Nat.Coprime m n) (hm : ¬5 ∣ m) (hn : ¬5 ∣ n) :
    (∀ p : ℕ, p.Prime → p ∣ m → p%5 = 1 ∨ p^4 ∣ m ∧ p ∣ g ∧ p ∣ y ∧ p ∣ c) ∧
    (∀ p : ℕ, p.Prime → p ∣ n → p%5 = 1 ∨ p^4 ∣ n ∧ p ∣ g ∧ p ∣ a ∧ p ∣ b) := by
  have dis (p : ℕ) (pr : p.Prime) (hh : p ≠ 5) (res : p%5 ≠ 1) :
      (p ∣ F → p ∣ a ∧ p ∣ b) ∧ (p ∣ G → p ∣ y ∧ p ∣ c) ∧ ¬(p ∣ F ∧ p ∣ G) := by
    have f (h : p ∣ F) : p ∣ a ∧ p ∣ b := by
      by_contra hf0
      have := euler_cyclotomic_five_add pr hf0 (by
        rw [← hf,Nat.mul_div_cancel_left _ (by omega)]; exact h)
      exact res (this.resolve_left hh)
    have g' (h : p ∣ G) : p ∣ y ∧ p ∣ c := by
      by_contra hg0
      have := euler_cyclotomic_five_sub pr lt hg0 (by
        rw [← hg,Nat.add_sub_cancel,Nat.mul_div_cancel_left _ (by omega)]; exact h)
      exact res (this.resolve_left hh)
    refine ⟨f,g',?_⟩
    rintro ⟨u,v⟩
    have d := Nat.dvd_gcd (f u).1 (Nat.dvd_gcd (f u).2 (Nat.dvd_gcd (g' v).2 (g' v).1))
    rw [hprim] at d
    exact pr.not_dvd_one d
  constructor
  · intro p pr hp
    by_cases r : p%5 = 1
    · exact Or.inl r
    obtain ⟨_,u,no⟩ := dis p pr (by rintro rfl; contradiction) r
    have pd : p ∣ G := dvd_trans hp (cop.dvd_of_dvd_mul_left (by rw [← eq]; exact dvd_mul_right _ _))
    obtain ⟨py,pc⟩ := u pd
    have np : ¬p ∣ n := fun h => pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd hp h)
    have pg : p ∣ g := (pr.dvd_mul.mp (hD ▸ Nat.dvd_sub py pc)).resolve_right np
    refine Or.inr ⟨lift_four p F G m n pr eq ?_ (fun h => no ⟨h,pd⟩),pg,py,pc⟩
    obtain ⟨s,hs⟩ := py
    obtain ⟨t,ht⟩ := pc
    exact ⟨s^4+s^3*t+s^2*t^2+s*t^3+t^4,by rw [hg',hs,ht];ring⟩
  intro p pr hp
  by_cases r : p%5 = 1
  · exact Or.inl r
  obtain ⟨u,_,no⟩ := dis p pr (by rintro rfl; contradiction) r
  have pd : p ∣ F := dvd_trans hp (cop.symm.dvd_of_dvd_mul_left (by rw [eq]; exact dvd_mul_right _ _))
  obtain ⟨pa,pb⟩ := u pd
  have np : ¬p ∣ m := fun h => pr.not_dvd_one (cop.gcd_eq_one ▸ Nat.dvd_gcd h hp)
  have pg : p ∣ g := (pr.dvd_mul.mp (hA ▸ dvd_add pa pb)).resolve_right np
  refine Or.inr ⟨lift_four p G F n m pr eq.symm ?_ (fun h => no ⟨pd,h⟩),pg,pa,pb⟩
  obtain ⟨s,hs⟩ := pa
  obtain ⟨t,ht⟩ := pb
  obtain ⟨T,_,he⟩ := add_form s t (by nlinarith)
  exact ⟨T,by rw [hs,ht] at hf'; linarith [congrArg (p^4 * ·) he]⟩


lemma ratio (a b c y : ℕ) (ha : 0 < a) (lt : c < y) (sl : y < a+b+c)
    (hprim : Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1)
    (a5 : ¬5 ∣ a) (b5 : ¬5 ∣ b) (c5 : ¬5 ∣ c) (y5 : ¬5 ∣ y)
    (sur : 5 ∣ (a+b+c-y)) (sol : a^5+b^5+c^5=y^5) :
    let g := Nat.gcd (a+b) (y-c)
    let m := (a+b)/g
    let n := (y-c)/g
    m%5 = n%5 ∧ ¬5 ∣ m ∧ ¬5 ∣ n ∧
    (∀ p : ℕ, p.Prime → p ∣ m → p%5 = 1 ∨ p^4 ∣ m ∧ p ∣ g ∧ p ∣ y ∧ p ∣ c) ∧
    (∀ p : ℕ, p.Prime → p ∣ n → p%5 = 1 ∨ p^4 ∣ n ∧ p ∣ g ∧ p ∣ a ∧ p ∣ b) := by
  intro g m n
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have cop : Nat.Coprime m n := Nat.coprime_div_gcd_div_gcd gp
  have hm : a+b = g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hn : y-c = g*n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  obtain ⟨F,hF,hF'⟩ := add_form a b ha
  obtain ⟨G,hG,hG'⟩ := sub_form c y lt
  have eq : m * F = n * G := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [← mul_assoc,← mul_assoc,← hm,← hn,hF]
    omega
  obtain ⟨h5,hm5,hn5⟩ := same_five a b c y F G m n a5 b5 c5 y5 lt sur sl hF' hG' eq cop
  exact ⟨h5,hm5,hn5,force m n g a b c y F G ha lt hprim hF hF' hG hG' hm hn eq cop hm5 hn5⟩

lemma high (u g : ℕ) (h : 1 < u)
    (prime : ∀ p : ℕ, p.Prime → p ∣ u → p%5 = 1 ∨ p^4 ∣ u ∧ p ∣ g) :
    11 ≤ u ∧ ∃ q : ℕ, q.Prime ∧ q ∣ u ∧ (q%5 = 1 ∨ q^5 ∣ g*u) := by
  obtain ⟨q,hq,d⟩ := Nat.exists_prime_and_dvd (by omega : u ≠ 1)
  rcases prime q hq d with he | ⟨hp,hg⟩
  · have l : 11 ≤ q := by
      by_contra! hq'
      interval_cases q <;> first | omega | norm_num at hq
    exact ⟨l.trans (Nat.le_of_dvd (by omega) d),q,hq,d,Or.inl he⟩
  have hx : 16 ≤ q^4 := Nat.pow_le_pow_left hq.two_le 4
  have := Nat.le_of_dvd (by omega) hp
  exact ⟨by omega,q,hq,d,Or.inr (by rw [pow_succ'];exact Nat.mul_dvd_mul hg hp)⟩

lemma gap5 (a b c y : ℕ) (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (lt : c < y)
    (sol : a^5+b^5+c^5=y^5) :
    4*(y-c) ≤ a+b+c-y := by
  have lo : (a+b)*c^4 ≥ a^5+b^5 := by
    rw [add_mul,pow_succ' a,pow_succ' b]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (ab.trans bc) _))
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left bc _))
  have hi : 5*(y-c)*c^4 ≤ a^5+b^5 := by
    have := tangent y c
    zify [lt.le] at *
    linarith
  have h := Nat.le_of_mul_le_mul_right (hi.trans lo) (pow_pos (show 0 < c by omega) 4)
  omega


lemma three (a b c y g m n : ℕ) (ha : 0 < a) (lt : c < y)
    (hprim : Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1)
    (hm : a+b = g*m) (hn : y-c = g*n) (gp : 0 < g)
    (sol : a^5+b^5+c^5=y^5) (sl : y < a+b+c) (sur : 3 ∣ a+b+c-y)
    (m3 : m%3 ≠ 0) (n3 : n%3 ≠ 0) : m%3 = n%3 := by
  by_cases hg : 3 ∣ g
  · have ab := dvd_trans hg (show g ∣ a+b from ⟨m,hm⟩)
    have cy := dvd_trans hg (show g ∣ y-c from ⟨n,hn⟩)
    obtain ⟨F,hF,hF'⟩ := add_form a b ha
    obtain ⟨G,hG,hG'⟩ := sub_form c y lt
    have eq : m * F = n * G := by
      apply Nat.eq_of_mul_eq_mul_left gp
      rw [← mul_assoc,← mul_assoc,← hm,← hn,hF]
      omega
    have tab : ∀ x < 3, ∀ z < 3, ∀ w < (3:ℕ), ((x+z)%3 = 0 ∧
        (w+x^3*z+x*z^3)%3 = (x^4+x^2*z^2+z^4)%3) →
        (w = 0 ∧ x = 0 ∧ z = 0) ∨ w = 2 := by
      intro x hx z hz w hw
      interval_cases x <;> interval_cases z <;> interval_cases w <;> decide
    have tab' : ∀ x < 3, ∀ z < 3, x = z →
        let w := (x^4+x^3*z+x^2*z^2+x*z^3+z^4)%3
        (w = 0 ∧ x = 0 ∧ z = 0) ∨ w = 2 := by decide +kernel
    have ef := tab (a%3) (by omega) (b%3) (by omega) (F%3) (by omega) ⟨by omega,by
      have hh : (F+a^3*b+a*b^3)%3 = (a^4+a^2*b^2+b^4)%3 := by rw [hF']
      simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] using hh⟩
    have eg : (G%3 = 0 ∧ y%3 = 0 ∧ c%3 = 0) ∨ G%3 = 2 := by
      rw [hG']
      simpa only [Nat.pow_mod,Nat.mul_mod,Nat.add_mod,Nat.mod_mod] using
        tab' (y%3) (by omega) (c%3) (by omega) (by omega)
    have e := congrArg (· % 3) eq
    rw [Nat.mul_mod, Nat.mul_mod n] at e
    rcases ef with ⟨f,x,z⟩ | f <;> rcases eg with ⟨j,r,s⟩ | j
    · have h : 3 ∣ Nat.gcd a (Nat.gcd b (Nat.gcd c y)) :=
        Nat.dvd_gcd (by omega) (Nat.dvd_gcd (by omega) (Nat.dvd_gcd (by omega) (by omega)))
      omega
    all_goals rw [f,j] at e; omega
  have e : (g*m)%3 = (g*n)%3 := by rw [← hm,← hn]; omega
  rw [Nat.mul_mod,Nat.mul_mod g n] at e
  rcases (show g%3=1 ∨ g%3=2 by omega) with h | h <;> rw [h] at e <;> omega

lemma small (u : ℕ) (lo : 1 < u) (hi : u < 31)
    (prime : ∀ p : ℕ, p.Prime → p ∣ u → p%5 = 1 ∨ p^4 ∣ u) :
    u = 11 ∨ u = 16 := by
  have t : ∀ v < (31:ℕ), (1 < v ∧ (∀ p < (31:ℕ), Nat.Prime p ∧ p ∣ v → p%5 = 1 ∨ p^4 ∣ v)) →
      v = 11 ∨ v = 16 := by decide +kernel
  exact t u hi ⟨lo,fun p _ z => prime p z.1 z.2⟩

lemma total (a b c y : ℕ) (hy : 0 < y) (eq : a^5+b^5+c^5=y^5) :
    7*(a+b+c) < 17*y := by
  let L := a+b+c
  have h : L^5 ≤ 81*y^5 := by
    have t := tangent (3*a) L
    have u := tangent (3*b) L
    have v := tangent (3*c) L
    dsimp [L] at *
    nlinarith only [t,u,v,eq]
  have e : (7*L)^5 < (17*y)^5 := by
    nlinarith only [h,Nat.pow_pos hy (n:=5)]
  exact lt_of_not_ge (fun z => (not_le_of_gt e) (Nat.pow_le_pow_left z _))


set_option maxHeartbeats 1600000 in
lemma strict_bounds (a b c y : ℕ) (ha : 0 < a) (lt : c < y) (sl : y < a+b+c)
    (hprim : Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1)
    (a5 : ¬5 ∣ a) (b5 : ¬5 ∣ b) (c5 : ¬5 ∣ c) (y5 : ¬5 ∣ y)
    (sur : 30 ∣ (a+b+c-y)) (sol : a^5+b^5+c^5=y^5) :
    let g := Nat.gcd (a+b) (y-c)
    (5 ∣ a+b → 25 ∣ a+b+c-y) ∧
    (16*g ≤ a+b ∧ ∃ q : ℕ, q.Prime ∧ q ∣ (a+b)/g ∧ (q%5 = 1 ∨ q^5 ∣ a+b)) ∧
    (y-c = g → b < c ∧ (a+b)/g % 5 = 1 ∧ ((a+b)/g % 3 = 1 ∨ 81 ∣ (a+b)/g)) ∧
    (y-c ≠ g → 31*g ≤ a+b ∧ 11*g ≤ y-c ∧ ∃ q : ℕ, q.Prime ∧ q ∣ (y-c)/g ∧ (q%5 = 1 ∨ q^5 ∣ y-c)) := by
  intro g
  let m := (a+b)/g
  let n := (y-c)/g
  have gp : 0 < g := Nat.gcd_pos_of_pos_left _ (by omega)
  have hm : a+b = g*m := (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
  have hn : y-c = g*n := (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
  obtain ⟨eq,h5,_,u,v⟩ := ratio a b c y ha lt sl hprim a5 b5 c5 y5 (by omega) sol
  change m%5 = n%5 at eq
  have greater : n < m := Nat.lt_of_mul_lt_mul_left (by rw [← hm,← hn]; omega : g*n < g*m)
  have pos : 0 < n := Nat.pos_of_mul_pos_left (show 0 < g*n by omega)
  obtain ⟨big,q,hq,d,alt⟩ := high m g (by omega)
    (fun p hp h => (u p hp h).imp_right fun z => ⟨z.1,z.2.1⟩)
  have e3 := three a b c y g m n ha lt hprim hm hn gp sol sl (by omega)
  have both : m < 31 → m = 16 ∧ n = 1 := by
    intro low
    have ms := small m (by omega) low (fun p hp h => (u p hp h).imp_right And.left)
    have ns : n = 1 ∨ n = 11 ∨ n = 16 := by
      by_cases h : n = 1
      · exact Or.inl h
      exact Or.inr (small n (by omega) (by omega) (fun p hp z => (v p hp z).imp_right And.left))
    have := e3 (by omega) (by omega)
    omega
  have large : 16 ≤ m := by omega
  refine ⟨?_,⟨?_,q,hq,d,by rwa [← hm] at alt⟩,?_,?_⟩
  · intro h
    have hg : 5 ∣ g := Nat.dvd_gcd h (by omega)
    have hmn : 5 ∣ m-n := by omega
    have h25 := Nat.mul_dvd_mul hg hmn
    rw [Nat.mul_sub,← hm,← hn] at h25
    omega
  · have := Nat.mul_le_mul_left g large
    rw [← hm,mul_comm g] at this
    exact this
  · intro h
    have one : n = 1 := Nat.eq_of_mul_eq_mul_left gp (by rw [← hn,mul_one,h])
    have upper := holder a b c y (by omega) sol
    have mul := Nat.mul_le_mul_left g large
    rw [← hm,mul_comm g] at mul
    change b < c ∧ m%5 = 1 ∧ (m%3 = 1 ∨ 81 ∣ m)
    refine ⟨by omega,by omega,?_⟩
    by_cases h3 : m%3 = 0
    · exact Or.inr ((u 3 (by decide) (Nat.dvd_of_mod_eq_zero h3)).resolve_left (by decide)).1
    have := e3 h3 (by omega)
    omega
  intro neq
  have n2 : 1 < n := by
    by_contra! h
    rw [show n=1 by omega,mul_one] at hn
    contradiction
  have mul := Nat.mul_le_mul_left g (show 31 ≤ m by omega)
  rw [← hm,mul_comm g] at mul
  obtain ⟨lb,r,pr,rd,rr⟩ := high n g n2
    (fun p hp h => (v p hp h).imp_right fun z => ⟨z.1,z.2.1⟩)
  have l := Nat.mul_le_mul_left g lb
  rw [← hn,mul_comm g] at l
  exact ⟨mul,l,r,pr,rd,by rwa [← hn] at rr⟩


lemma mask_ok (M p : ℕ) (hp : 0 < p)
    (test : ∀ i < p, (M >>> (i^2%p)) &&& 1 = 1) (z : ℕ) :
    (M >>> (z^2%p)) &&& 1 = 1 := by
  rw [Nat.pow_mod]; exact test _ (Nat.mod_lt z hp)

lemma squares (a b c y : ℕ) (lt : c < y) (sol : a^5+b^5+c^5=y^5) :
    let T := a^5+b^5
    let d := y-c
    T%d = 0 ∧ (4*(T/d)+d^4)/5 = (y^2+c^2)^2 ∧
      2*(y^2+c^2)-d^2 = (y+c)^2 := by
  intro T d
  obtain ⟨G,hG,e⟩ := sub_form c y lt
  have E : T = d*G := by dsimp [T,d]; omega
  have dp : 0 < d := Nat.sub_pos_of_lt lt
  rw [E,Nat.mul_mod_right,Nat.mul_div_cancel_left _ dp]
  have h1 : 4*G+d^4 = 5*(y^2+c^2)^2 := by rw [e]; unfold d; zify [lt.le]; ring
  have h2 : (y+c)^2+d^2=2*(y^2+c^2) := by unfold d; zify [lt.le]; ring
  rw [h1,Nat.mul_div_cancel_left _ (by decide),← h2,Nat.add_sub_cancel]
  exact ⟨rfl,rfl,rfl⟩

set_option maxHeartbeats 0 in
lemma exclusion (K : ℕ)
    (checked :
    (List.range' 1 K).all (fun k =>
      let S := 150*k
      (List.range' 1 (S/4)).all (fun d =>
        let g := Nat.gcd (S+d) d
        let m := (S+d)/g
        let n := d/g
        !(m % 5 == n % 5) ||
        (m % 5 == 0) ||
        !(([2,3,7,13,17,19,23,29,37,43,47,53,59,67,73,79,83,89,97,103,107,109]).all (fun p =>
          (!(m%p == 0) || ((m%(p^4) == 0) && (g%p == 0))) &&
          (!(n%p == 0) || ((n%(p^4) == 0) && (g%p == 0))))) ||
        (List.range' 1 ((S+d)/2)).all (fun a =>
          let b := S+d-a
          (a%5 == 0) || (b%5 == 0) ||
          let T := a^5+b^5
          !(T%d == 0) ||
          let W := (4*(T/d)+d^4)/5
          !((144680414395695635 >>> (W%64)) &&& 1 == 1) ||
          !((288872697407275667 >>> (W%63)) &&& 1 == 1) ||
          !((20863489977805260307 >>> (W%65)) &&& 1 == 1) ||
          !((571 >>> (W%11)) &&& 1 == 1) ||
          !((107287 >>> (W%17)) &&& 1 == 1) ||
          !((199411 >>> (W%19)) &&& 1 == 1) ||
          !((340831 >>> (W%23)) &&& 1 == 1) ||
          !((332473075 >>> (W%29)) &&& 1 == 1) ||
          !((303908791 >>> (W%31)) &&& 1 == 1) ||
          !((96068509339 >>> (W%37)) &&& 1 == 1) ||
          !((1870503675703 >>> (W%41)) &&& 1 == 1) ||
          !((3678700564051 >>> (W%43)) &&& 1 == 1) ||
          !(Nat.sqrt W ^ 2 == W) ||
          let Z := 2*Nat.sqrt W - d^2
          !(Nat.sqrt Z ^ 2 == Z)))) = true)
    (a b c y : ℕ) (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (lt : c < y)
    (sl : y < a+b+c) (hprim : Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1)
    (a5 : ¬5 ∣ a) (b5 : ¬5 ∣ b) (c5 : ¬5 ∣ c) (y5 : ¬5 ∣ y)
    (sur : 150 ∣ a+b+c-y) (sol : a^5+b^5+c^5=y^5) :
    150*K < a+b+c-y := by
  by_contra! hsmall
  have hgap := gap5 a b c y ha ab bc lt sol
  obtain ⟨k,hk⟩ := sur
  have hc := List.all_eq_true.mp checked k (by rw [List.mem_range'_1]; omega)
  let d := y-c
  have hs : 150*k+d=a+b := by dsimp [d]; omega
  have hd : d ∈ List.range' 1 (150*k/4) := by rw [List.mem_range'_1]; dsimp [d]; omega
  dsimp only at hc
  have h := List.all_eq_true.mp hc d hd
  rw [hs] at h
  let g := Nat.gcd (a+b) d
  let m := (a+b)/g
  let n := d/g
  obtain ⟨he,h5,_,u,v⟩ := ratio a b c y ha lt sl hprim a5 b5 c5 y5 (by omega) sol
  have hp : ([2,3,7,13,17,19,23,29,37,43,47,53,59,67,73,79,83,89,97,103,107,109] : List ℕ).all (fun p =>
      (!(m%p == 0) || ((m%(p^4) == 0) && (g%p == 0))) &&
      (!(n%p == 0) || ((n%(p^4) == 0) && (g%p == 0)))) = true := by
    have good : ∀ p ∈ ([2,3,7,13,17,19,23,29,37,43,47,53,59,67,73,79,83,89,97,103,107,109] : List ℕ), Nat.Prime p ∧ p%5 ≠ 1 := by decide +kernel
    apply List.all_eq_true.mpr
    intro p hmem
    obtain ⟨pr,hne⟩ := good p hmem
    simp only [Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq,beq_eq_false_iff_ne]
    constructor
    · by_cases hm : m%p = 0
      · have ht := (u p pr (Nat.dvd_of_mod_eq_zero hm)).resolve_left hne
        exact Or.inr ⟨Nat.mod_eq_zero_of_dvd ht.1,Nat.mod_eq_zero_of_dvd ht.2.1⟩
      exact Or.inl hm
    by_cases hn : n%p = 0
    · have ht := (v p pr (Nat.dvd_of_mod_eq_zero hn)).resolve_left hne
      exact Or.inr ⟨Nat.mod_eq_zero_of_dvd ht.1,Nat.mod_eq_zero_of_dvd ht.2.1⟩
    exact Or.inl hn
  change m%5 = n%5 at he
  change ¬5 ∣ m at h5
  have hne : (m%5 == 0) = false := by simp; omega
  have ht : (m%5 == n%5) = true := beq_iff_eq.mpr he
  dsimp only [m,n,g] at ht hp hne
  rw [ht,hne,hp] at h
  simp only [Bool.not_true,Bool.false_or] at h
  have hx := List.all_eq_true.mp h a (by rw [List.mem_range'_1]; omega)
  rw [show a+b-a=b by omega] at hx
  obtain ⟨dvd,sq,dbl⟩ := squares a b c y lt sol
  change (a^5+b^5)%d = 0 at dvd
  change (4*((a^5+b^5)/d)+d^4)/5 = (y^2+c^2)^2 at sq
  change 2*(y^2+c^2)-d^2 = (y+c)^2 at dbl
  rw [dvd,sq,Nat.sqrt_eq',dbl,Nat.sqrt_eq'] at hx
  rw [mask_ok 144680414395695635 64 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 288872697407275667 63 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 20863489977805260307 65 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 571 11 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 107287 17 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 199411 19 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 340831 23 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 332473075 29 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 303908791 31 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 96068509339 37 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 1870503675703 41 (by decide) (by decide +kernel)] at hx
  rw [mask_ok 3678700564051 43 (by decide) (by decide +kernel)] at hx
  simp [Nat.dvd_iff_mod_eq_zero] at a5 b5
  simp [a5,b5] at hx


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
lemma finite :
    (List.range' 1 5).all (fun k =>
      let S := 150*k
      (List.range' 1 (S/4)).all (fun d =>
        let g := Nat.gcd (S+d) d
        let m := (S+d)/g
        let n := d/g
        !(m % 5 == n % 5) ||
        (m % 5 == 0) ||
        !(([2,3,7,13,17,19,23,29,37,43,47,53,59,67,73,79,83,89,97,103,107,109]).all (fun p =>
          (!(m%p == 0) || ((m%(p^4) == 0) && (g%p == 0))) &&
          (!(n%p == 0) || ((n%(p^4) == 0) && (g%p == 0))))) ||
        (List.range' 1 ((S+d)/2)).all (fun a =>
          let b := S+d-a
          (a%5 == 0) || (b%5 == 0) ||
          let T := a^5+b^5
          !(T%d == 0) ||
          let W := (4*(T/d)+d^4)/5
          !((144680414395695635 >>> (W%64)) &&& 1 == 1) ||
          !((288872697407275667 >>> (W%63)) &&& 1 == 1) ||
          !((20863489977805260307 >>> (W%65)) &&& 1 == 1) ||
          !((571 >>> (W%11)) &&& 1 == 1) ||
          !((107287 >>> (W%17)) &&& 1 == 1) ||
          !((199411 >>> (W%19)) &&& 1 == 1) ||
          !((340831 >>> (W%23)) &&& 1 == 1) ||
          !((332473075 >>> (W%29)) &&& 1 == 1) ||
          !((303908791 >>> (W%31)) &&& 1 == 1) ||
          !((96068509339 >>> (W%37)) &&& 1 == 1) ||
          !((1870503675703 >>> (W%41)) &&& 1 == 1) ||
          !((3678700564051 >>> (W%43)) &&& 1 == 1) ||
          !(Nat.sqrt W ^ 2 == W) ||
          let Z := 2*Nat.sqrt W - d^2
          !(Nat.sqrt Z ^ 2 == Z)))) = true := by
  apply List.all_eq_true.mpr
  intro k hk
  rw [List.mem_range'_1] at hk
  obtain ⟨hl,hu⟩ := hk
  norm_num at hu
  interval_cases k <;> decide +kernel


/- Restrictions on any primitive solution with all four variables prime to five. -/
set_option maxHeartbeats 1600000 in
theorem necessary (a b c y : ℕ) (ha : 0 < a) (ab : a ≤ b) (bc : b ≤ c) (lt : c < y)
    (hp : Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1)
    (a5 : ¬5 ∣ a) (b5 : ¬5 ∣ b) (c5 : ¬5 ∣ c) (y5 : ¬5 ∣ y)
    (sol : a^5+b^5+c^5=y^5) :
    let g := Nat.gcd (a+b) (y-c)
    let h := Nat.gcd (a+c) (y-b)
    let j := Nat.gcd (b+c) (y-a)
    (630 < y ∧ 900 ≤ a+b+c-y ∧ 150 ∣ a+b+c-y ∧ 4*(y-c) ≤ a+b+c-y ∧
    31*h ≤ a+c ∧ 11*h ≤ y-b ∧ 31*j ≤ b+c ∧ 11*j ≤ y-a ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (a+c)/h ∧ (q%5 = 1 ∨ q^5 ∣ a+c)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (y-b)/h ∧ (q%5 = 1 ∨ q^5 ∣ y-b)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (b+c)/j ∧ (q%5 = 1 ∨ q^5 ∣ b+c)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (y-a)/j ∧ (q%5 = 1 ∨ q^5 ∣ y-a)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (a+b)/g ∧ (q%5 = 1 ∨ q^5 ∣ a+b))) ∧
    ((y-c = g ∧ b < c ∧ 16*g ≤ a+b ∧ (a+b)/g % 5 = 1 ∧ ((a+b)/g % 3 = 1 ∨ 81 ∣ (a+b)/g)) ∨
     (31*g ≤ a+b ∧ 11*g ≤ y-c ∧ (∃ q : ℕ, q.Prime ∧ q ∣ (y-c)/g ∧ (q%5 = 1 ∨ q^5 ∣ y-c)))) := by
  intro g h j
  obtain ⟨sl,sur,_⟩ := surplus_pos_and_dvd_thirty ha (ha.trans_le ab) (ha.trans_le (ab.trans bc)) sol
  have E : a+c+b = a+b+c := add_right_comm _ _ _
  have E' : b+c+a = a+b+c := by rw [add_comm (b+c) a,add_assoc]
  have B : a^5+c^5+b^5 = y^5 := by rw [add_right_comm,sol]
  have C : b^5+c^5+a^5 = y^5 := by rw [add_comm (b^5+c^5) (a^5),←add_assoc,sol]
  obtain ⟨u,⟨lb,qp⟩,one,many⟩ := strict_bounds a b c y ha lt sl hp a5 b5 c5 y5 sur sol
  obtain ⟨v,⟨_,q1⟩,one1,many1⟩ := strict_bounds a c b y ha (bc.trans_lt lt) (E.symm ▸ sl : y < a+c+b)
    (by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using hp)
    a5 c5 b5 y5 (by rw [E]; exact sur) B
  obtain ⟨w,⟨_,q2⟩,one2,many2⟩ := strict_bounds b c a y (ha.trans_le ab) ((ab.trans bc).trans_lt lt) (by rw [E']; exact sl)
    (by simpa only [Nat.gcd_assoc,Nat.gcd_comm,Nat.gcd_left_comm] using hp)
    b5 c5 a5 y5 (by rw [E']; exact sur) C
  have s : 150 ∣ a+b+c-y := by
    rw [show 150 = Nat.lcm 30 25 by decide]
    apply Nat.lcm_dvd sur
    rcases pair_cancel_five sol with x|x|x
    · exact u x
    · rw [← E]
      exact v x
    rw [← E']
    exact w x
  have large := exclusion 5 finite a b c y ha ab bc lt sl hp a5 b5 c5 y5 s sol
  have sum := total a b c y ((ha.trans_le (ab.trans bc)).trans lt) sol
  have bounds : 630 < y ∧ 900 ≤ a+b+c-y := by
    clear * - s large sum
    obtain ⟨k,hk⟩ := s
    omega
  obtain ⟨m1,n1,t1⟩ := many1 (fun e => (not_lt_of_ge bc) (one1 e).1)
  obtain ⟨m2,n2,t2⟩ := many2 (fun e => (not_lt_of_ge (ab.trans bc)) (one2 e).1)
  refine ⟨⟨bounds.1,bounds.2,s,gap5 a b c y ha ab bc lt sol,m1,n1,m2,n2,q1,t1,q2,t2,qp⟩,?_⟩
  by_cases e : y-c = g
  · exact Or.inl ⟨e,(one e).1,lb,(one e).2⟩
  exact Or.inr (many e)

end QuinticRatio

/-- Integral ratio for the two smallest summands. -/
def H1 : Prop :=
  ∀ a b c y : ℕ, 0 < a → a ≤ b → b ≤ c → c < y →
    Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1 →
    ¬5 ∣ a → ¬5 ∣ b → ¬5 ∣ c → ¬5 ∣ y →
    (
    let g := Nat.gcd (a+b) (y-c)
    let h := Nat.gcd (a+c) (y-b)
    let j := Nat.gcd (b+c) (y-a)
    (630 < y ∧ 900 ≤ a+b+c-y ∧ 150 ∣ a+b+c-y ∧ 4*(y-c) ≤ a+b+c-y ∧
    31*h ≤ a+c ∧ 11*h ≤ y-b ∧ 31*j ≤ b+c ∧ 11*j ≤ y-a ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (a+c)/h ∧ (q%5 = 1 ∨ q^5 ∣ a+c)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (y-b)/h ∧ (q%5 = 1 ∨ q^5 ∣ y-b)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (b+c)/j ∧ (q%5 = 1 ∨ q^5 ∣ b+c)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (y-a)/j ∧ (q%5 = 1 ∨ q^5 ∣ y-a)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (a+b)/g ∧ (q%5 = 1 ∨ q^5 ∣ a+b))) ∧
    (y-c = g ∧ b < c ∧ 16*g ≤ a+b ∧ (a+b)/g % 5 = 1 ∧ ((a+b)/g % 3 = 1 ∨ 81 ∣ (a+b)/g))) →
    a^5+b^5+c^5 ≠ y^5

/-- All three ratios have nontrivial denominators. -/
def H2 : Prop :=
  ∀ a b c y : ℕ, 0 < a → a ≤ b → b ≤ c → c < y →
    Nat.gcd a (Nat.gcd b (Nat.gcd c y)) = 1 →
    ¬5 ∣ a → ¬5 ∣ b → ¬5 ∣ c → ¬5 ∣ y →
    (
    let g := Nat.gcd (a+b) (y-c)
    let h := Nat.gcd (a+c) (y-b)
    let j := Nat.gcd (b+c) (y-a)
    (630 < y ∧ 900 ≤ a+b+c-y ∧ 150 ∣ a+b+c-y ∧ 4*(y-c) ≤ a+b+c-y ∧
    31*h ≤ a+c ∧ 11*h ≤ y-b ∧ 31*j ≤ b+c ∧ 11*j ≤ y-a ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (a+c)/h ∧ (q%5 = 1 ∨ q^5 ∣ a+c)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (y-b)/h ∧ (q%5 = 1 ∨ q^5 ∣ y-b)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (b+c)/j ∧ (q%5 = 1 ∨ q^5 ∣ b+c)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (y-a)/j ∧ (q%5 = 1 ∨ q^5 ∣ y-a)) ∧
    (∃ q : ℕ, q.Prime ∧ q ∣ (a+b)/g ∧ (q%5 = 1 ∨ q^5 ∣ a+b))) ∧
    (31*g ≤ a+b ∧ 11*g ≤ y-c ∧ (∃ q : ℕ, q.Prime ∧ q ∣ (y-c)/g ∧ (q%5 = 1 ∨ q^5 ∣ y-c)))) →
    a^5+b^5+c^5 ≠ y^5

theorem main : H1 → H2 → OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2.H1 := by
  intro h1 h2 a b c y ha ab bc lt _ _ hp a5 b5 c5 y5 _ _ _ _ _ _ _ sol
  obtain ⟨common,h | h⟩ := QuinticRatio.necessary a b c y ha ab bc lt hp a5 b5 c5 y5 sol
  · exact h1 a b c y ha ab bc lt hp a5 b5 c5 y5 ⟨common,h⟩ sol
  exact h2 a b c y ha ab bc lt hp a5 b5 c5 y5 ⟨common,h⟩ sol

end OMA.R_LanderParkinSelfridge_lander_parkin_selfridge_variants_five_three_R2_H1_R1
