import OMAReductions.R_oeis_a235230_R1
import Mathlib

-- Reduction oeis-a235230.R1.H2.R1 of step oeis-a235230.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a235230_R1_H2_R1


/-
Fold U modulo the odd modulus C. The high band sum is a sine
quotient. Odd distances contribute a signed reciprocal plus an
error bounded below by -1/(10C). The even nonzero distances cost
at most 3/(4C). The conditions below use only rational weights.
-/

open Finset Real

lemma no_diag (r i : ℕ) (hr : 0 < r) : r*r ≠ 2*i*i := by
  intro h
  have hi : 0 < i := by
    by_contra! h'
    have : i = 0 := by omega
    rw [this] at h
    nlinarith
  apply irrational_sqrt_two.ne_rational r i
  push_cast
  rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by positivity)]
  have he : (r:ℝ)*r = 2*i*i := by exact_mod_cast h
  field_simp
  nlinarith

lemma odd_cut (r : ℕ) (hr : 0 < r) :
    let f := fun i : ℕ => Nat.sqrt (r*r-i*i)
    let c := 2*r - ((range r).filter (fun i ↦ f i*f i = r*r-i*i)).card
    0 < c ∧ c%2 = 1 := by
  intro f c
  let S := (range r).filter (fun i ↦ f i*f i = r*r-i*i)
  let T := S.erase 0
  have z : 0 ∈ S := mem_filter.mpr ⟨mem_range.mpr hr, by simp [f,Nat.sqrt_eq]⟩
  have prop (i : ℕ) (hi : i ∈ T) : f i ∈ T ∧ f (f i) = i ∧ f i ≠ i := by
    obtain ⟨ne,h⟩ := mem_erase.mp hi
    obtain ⟨lt,e⟩ := mem_filter.mp h
    have a := Nat.mul_self_lt_mul_self_iff.mpr (mem_range.mp lt)
    have b : 0 < i*i := Nat.mul_pos (by omega) (by omega)
    have g : f i*f i < r*r := by omega
    have l := Nat.mul_self_lt_mul_self_iff.mp g
    have p : f i ≠ 0 := by
      intro q
      rw [q,zero_mul] at e
      omega
    have back : r*r-f i*f i = i*i := by omega
    have inv : f (f i) = i := by
      change Nat.sqrt (r*r-f i*f i) = i
      rw [back,Nat.sqrt_eq]
    refine ⟨mem_erase.mpr ⟨p,mem_filter.mpr ⟨mem_range.mpr l, by rw [inv,back]⟩⟩,inv,?_⟩
    intro q
    apply no_diag r i hr
    rw [q] at e
    rw [mul_assoc]
    omega
  have pair : (T.filter (fun i ↦ f i < i)).card = (T.filter (fun i ↦ ¬ f i < i)).card := by
    apply card_bij (fun i _ ↦ f i)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨u,v,_⟩ := prop i a
      exact mem_filter.mpr ⟨u,by rw [v]; omega⟩
    · intro i hi j hj e
      exact (prop i (mem_filter.mp hi).1).2.1.symm.trans
        ((congrArg f e).trans (prop j (mem_filter.mp hj).1).2.1)
    · intro i hi
      obtain ⟨a,b⟩ := mem_filter.mp hi
      obtain ⟨u,v,w⟩ := prop i a
      exact ⟨f i,mem_filter.mpr ⟨u,by rw [v]; omega⟩,v⟩
  have eq := card_filter_add_card_filter_not (s:=T) (fun i ↦ f i < i)
  have ub : S.card ≤ r := (card_filter_le _ _).trans (card_range r).le
  have count : T.card = S.card - 1 := card_erase_of_mem z
  have pos := card_pos.mpr (show S.Nonempty from ⟨0,z⟩)
  change 0 < 2*r-S.card ∧ (2*r-S.card)%2 = 1
  omega

lemma fold_cos (c u h : ℕ) (hc : 0 < c) :
    cos (2 * π * u * h / c) = cos (2 * π * (min (u%c) (c-u%c) : ℕ) * h / c) := by
  have cc : (c:ℝ) ≠ 0 := by positivity
  have e : (u:ℝ) = ↑(u%c) + c * (↑(u/c):ℝ) := by exact_mod_cast (Nat.mod_add_div u c).symm
  have t : 2 * π * u * h / c =
      2 * π * (u%c:ℕ) * h / c + (↑((u/c)*h):ℝ) * (2*π) := by
    conv_lhs => rw [e]
    push_cast
    field_simp
  rw [t,cos_add_nat_mul_two_pi]
  rcases min_choice (u%c) (c-u%c) with a|a
  · rw [a]
  rw [a,Nat.cast_sub (Nat.mod_lt u hc).le]
  rw [show 2*π*((c:ℝ)-↑(u%c))*h/c = h*(2*π)-2*π*↑(u%c)*h/c by field_simp,
    cos_nat_mul_two_pi_sub]

lemma kernel (c d : ℕ) (hc : 0 < c) :
    let x := π*d/(2*c)
    sin (2*x) * (∑ h ∈ Ico (c/4+1) (c-c/4), cos (2*π*d*h/c)) =
      -sin ((4*↑(c/4)+2)*x) := by
  intro x
  have cc : (c:ℝ) ≠ 0 := by positivity
  let f (h : ℕ) := sin ((4*h-2)*x)
  have he (h : ℕ) :
      2 * sin (2*x) * cos (2*π*d*h/c) = f (h+1) - f h := by
    unfold f
    rw [sin_sub_sin]
    push_cast
    rw [show ((4*((h:ℝ)+1)-2)*x - (4*h-2)*x)/2 = 2*x by ring,
      show ((4*((h:ℝ)+1)-2)*x + (4*h-2)*x)/2 = 2*π*d*h/c by unfold x; ring]
  apply mul_left_cancel₀ (show (2:ℝ) ≠ 0 by norm_num)
  rw [← mul_assoc, mul_sum]
  simp_rw [he]
  rw [sum_Ico_eq_sub _ (show c/4+1 ≤ c-c/4 by omega),sum_range_sub,sum_range_sub]
  have e1 : f (c-c/4) = -sin ((4*↑(c/4)+2)*x) := by
    unfold f
    rw [Nat.cast_sub (by omega : c/4 ≤ c)]
    rw [show (4*((c:ℝ)-↑(c/4))-2)*x = d*(2*π) - (4*↑(c/4)+2)*x by
      unfold x; field_simp; ring, sin_nat_mul_two_pi_sub]
  have e2 : f (c/4+1) = sin ((4*↑(c/4)+2)*x) := by
    unfold f
    push_cast
    ring_nf
  rw [e1,e2]
  ring

lemma phase (c d : ℕ) (odd : c%2 = 1) (x : ℝ)
    (hx : c*x = π*d/2) (pos : 0 ≤ sin x) :
    let z := sin ((4*↑(c/4)+2)*x)
    (d%4 = 1 → z = cos x) ∧ (d%4 = 3 → z = -cos x) ∧
      (d%2 = 0 → z ≤ sin x) := by
  intro z
  let y := (4*↑(c/4)+2)*x - c*x
  have cases : y = x ∨ y = -x := by
    rcases (show 4*(c/4)+2 = c+1 ∨ 4*(c/4)+2+1 = c by omega) with a|a
    · have h : 4*(↑(c/4):ℝ)+2 = (c:ℝ)+1 := by exact_mod_cast a
      left; unfold y; rw [h]; ring
    · have h : 4*(↑(c/4):ℝ)+2+1 = (c:ℝ) := by exact_mod_cast a
      right; unfold y; linear_combination x*h
  have e : z = sin (y+↑(d%4)*π/2) := by
    have dd : (d:ℝ) = ↑(d%4)+4*↑(d/4) := by exact_mod_cast (Nat.mod_add_div d 4).symm
    have angle : (4*↑(c/4)+2)*x = (y+↑(d%4)*π/2)+↑(d/4)*(2*π) := by
      unfold y
      linear_combination hx + (π/2)*dd
    unfold z
    rw [angle,sin_add_nat_mul_two_pi]
  rw [e]
  refine ⟨?_,?_,?_⟩
  · intro h
    rw [h,Nat.cast_one,one_mul,sin_add_pi_div_two]
    rcases cases with a|a
    · rw [a]
    · rw [a,cos_neg]
  · intro h
    rw [h,show (↑(3:ℕ):ℝ)*π/2 = π/2+π by push_cast; ring,← add_assoc,sin_add_pi,
      sin_add_pi_div_two]
    rcases cases with a|a <;> rw [a] <;> simp
  · intro h
    rcases (show d%4 = 0 ∨ d%4 = 2 by omega) with a|a
    · rw [a,Nat.cast_zero,zero_mul,zero_div,add_zero]
      rcases cases with b|b <;> rw [b] <;> simp <;> linarith
    · rw [a,show (↑(2:ℕ):ℝ)*π/2 = π by push_cast; ring,sin_add_pi]
      rcases cases with b|b <;> rw [b] <;> simp <;> linarith

lemma lower_aux (c d : ℕ) (pos : 0 < c) (odd : c%2 = 1) (hd : 0 < d)
    (small : 2*d ≤ c) (x Y : ℝ) (hx : x = π*d/(2*c))
    (hk : sin (2*x)*Y = -sin ((4*↑(c/4)+2)*x)) :
    -3/4 + 13/20 * (if d%2 = 1 then 1 else 0) -
      (if d%4 = 1 then 1/(d:ℝ) else if d%4 = 3 then -1/(d:ℝ) else 0) / π * c ≤ Y := by
  have cp : (0:ℝ) < c := by positivity
  have dp : (0:ℝ) < d := by positivity
  have xp : 0 < x := by rw [hx]; positivity
  have e : c*x = π*d/2 := by rw [hx]; field_simp
  have le : x ≤ π/4 := by
    rw [hx]
    apply (div_le_iff₀ (by positivity : 0 < (2:ℝ)*c)).mpr
    have ds : 2*(d:ℝ) ≤ c := by exact_mod_cast small
    nlinarith [mul_le_mul_of_nonneg_left ds Real.pi_pos.le]
  have sp := sin_pos_of_pos_of_lt_pi xp (by linarith [Real.pi_pos])
  have co : 2/3 ≤ cos x := by
    refine le_trans ?_ (cos_le_cos_of_nonneg_of_le_pi xp.le (by linarith [Real.pi_pos]) le)
    rw [cos_pi_div_four]
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]
  have cq : 0 < cos x := by linarith
  obtain ⟨h1,h3,h0⟩ := phase c d odd x e sp.le
  rw [sin_two_mul] at hk
  have two : 0 < 2 * sin x * cos x := by positivity
  have xy : 1/d / π * c = 1 / (2*x) := by rw [hx]; field_simp
  rcases (show d%4 = 1 ∨ d%4 = 3 ∨ d%2 = 0 by omega) with a|a|a
  · rw [if_pos (show d%2=1 by omega),if_pos a,xy]
    rw [h1 a] at hk
    have val : Y = -1/(2*sin x) := by
      apply mul_left_cancel₀ two.ne'
      rw [hk]; field_simp
    have x1 : x ≤ 1 := by linarith [Real.pi_lt_four]
    have h : x - x^2/6 ≤ sin x := by
      nlinarith [sin_ge_sub_cube xp.le,mul_le_mul_of_nonneg_left x1 (sq_nonneg x)]
    rw [val]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left h xp.le,
      mul_le_mul_of_nonneg_left x1 (sq_nonneg x)]
  · rw [if_pos (show d%2=1 by omega),if_neg (show d%4≠1 by omega),if_pos a,
      show -1/(d:ℝ)/π*c = -(1/(d:ℝ)/π*c) by ring,xy]
    rw [h3 a,neg_neg] at hk
    have val : Y = 1/(2*sin x) := by
      apply mul_left_cancel₀ two.ne'
      rw [hk]; field_simp
    have inv : 1/(2*x) ≤ 1/(2*sin x) := by
      apply one_div_le_one_div_of_le (by positivity)
      linarith [Real.sin_le xp.le]
    linarith
  · rw [if_neg (show d%2 ≠ 1 by omega),if_neg (show d%4≠1 by omega),
      if_neg (show d%4≠3 by omega)]
    apply le_of_mul_le_mul_left _ two
    rw [hk,zero_div,zero_mul]
    nlinarith [h0 a,mul_le_mul_of_nonneg_left co sp.le]

lemma band (c u : ℕ) (hc : 0 < c) (odd : c%2 = 1) :
    let d := min (u%c) (c-u%c)
    let w : ℝ := if d = 0 then -157/100 else
      if d%4 = 1 then 1/(d:ℝ) else if d%4 = 3 then -1/(d:ℝ) else 0
    (-3/4) * (1/(c:ℝ)) + (13/20) * (if d%2 = 1 then 1/(c:ℝ) else 0) - w / π ≤
      ∑ h ∈ (range c).erase 0 with 4 * min h (c-h) > c,
        cos (2 * π * u * h / c) / c := by
  intro d w
  have iv : ((range c).erase 0).filter (fun h ↦ 4 * min h (c-h) > c) =
      Ico (c/4+1) (c-c/4) := by
    ext h
    simp only [mem_filter,mem_erase,mem_range,mem_Ico]
    omega
  rw [iv, ← sum_div]
  simp_rw [fold_cos c u _ hc]
  have cp : (0:ℝ) < c := by positivity
  apply (le_div_iff₀ cp).mpr
  change _ ≤ ∑ h ∈ Ico (c/4+1) (c-c/4), cos (2*π*d*h/c)
  by_cases hd : d = 0
  · have ww : w = -157/100 := by unfold w; rw [if_pos hd]
    rw [ww,hd]
    simp only [Nat.cast_zero,mul_zero,zero_mul,zero_div,Real.cos_zero,sum_const,nsmul_eq_mul,
      mul_one,Nat.zero_mod,zero_ne_one,↓reduceIte,Nat.card_Ico]
    have count : (c:ℝ) ≤ 2*↑(c-c/4-(c/4+1))+1 := by
      exact_mod_cast (show c ≤ 2*(c-c/4-(c/4+1))+1 by omega)
    have term : 157/100/π ≤ (1:ℝ)/2 := by
      rw [div_le_iff₀ Real.pi_pos]
      linarith [Real.pi_gt_d2]
    have h : (-3/4 * (1/(c:ℝ)) + 0 - -157/100/π)*c =
        -3/4 + (157/100/π)*c := by field_simp; ring
    rw [h]
    linarith [mul_le_mul_of_nonneg_right term cp.le]
  · have small : 2*d ≤ c := by unfold d; omega
    have low := lower_aux c d hc odd (by omega) small _ _ rfl (kernel c d hc)
    refine le_trans (le_of_eq ?_) low
    unfold w
    rw [if_neg hd]
    split_ifs <;> field_simp <;> ring

/-- Odd folded distances account for at least 5/12 of the harmonic mass,
up to a bounded loss. -/
def H1 : Prop :=
  let F := fun r i : ℕ => Nat.sqrt (r*r-i*i)
  let C := fun r : ℕ => 2*r - ((range r).filter fun i => F r i*F r i = r*r-i*i).card
  let U := fun r : ℕ => ∑ i ∈ range r, F r (i+1)
  let D := fun r : ℕ => min (U r % C r) (C r - U r % C r)
  let O := fun r : ℕ => if D r%2 = 1 then 1/(C r:ℝ) else 0
  ∃ E : ℝ, ∀ N : ℕ, (5/12) * (∑ i ∈ range N, 1/(C (i+1):ℝ)) ≤
    E + ∑ i ∈ range N, O (i+1)

/-- Signed reciprocal discrepancy with a rational weight for exact hits. -/
def H2 : Prop :=
  let F := fun r i : ℕ => Nat.sqrt (r*r-i*i)
  let C := fun r : ℕ => 2*r - ((range r).filter fun i => F r i*F r i = r*r-i*i).card
  let U := fun r : ℕ => ∑ i ∈ range r, F r (i+1)
  let D := fun r : ℕ => min (U r % C r) (C r - U r % C r)
  let W := fun r : ℕ => if D r = 0 then (-157/100 : ℝ) else
    if D r%4 = 1 then 1/(D r:ℝ) else if D r%4 = 3 then -1/(D r:ℝ) else 0
  ∃ B : ℝ, ∀ N : ℕ, (∑ i ∈ range N, W (i+1)) ≤
    B + (1/32) * (∑ i ∈ range N, 1/(C (i+1):ℝ))

theorem main : H1 → H2 → OMA.R_oeis_a235230_R1.H2 := by
  intro h₁ h₂
  let F := fun r i : ℕ => Nat.sqrt (r*r-i*i)
  let C := fun r : ℕ => 2*r - ((range r).filter fun i => F r i*F r i = r*r-i*i).card
  let U := fun r : ℕ => ∑ i ∈ range r, F r (i+1)
  let D := fun r : ℕ => min (U r % C r) (C r - U r % C r)
  let O := fun r : ℕ => if D r%2 = 1 then 1/(C r:ℝ) else 0
  let W := fun r : ℕ => if D r = 0 then (-157/100 : ℝ) else
    if D r%4 = 1 then 1/(D r:ℝ) else if D r%4 = 3 then -1/(D r:ℝ) else 0
  let A := fun r : ℕ => ∑ h ∈ (range (C r)).erase 0 with 4 * min h (C r-h) > C r,
    Real.cos (2 * Real.pi * (U r:ℝ) * h / (C r)) / (C r)
  obtain ⟨E,he⟩ := h₁
  obtain ⟨B,hb⟩ := h₂
  refine ⟨1/100, (13/20)*E + B/π, by norm_num, ?_⟩
  intro N
  let H := ∑ i ∈ range N, 1/(C (i+1):ℝ)
  have he' : (5/12)*H ≤ E + ∑ i ∈ range N, O (i+1) := he N
  have hb' : (∑ i ∈ range N, W (i+1)) ≤ B + (1/32)*H := hb N
  have point (i : ℕ) (_ : i ∈ range N) :
      (-3/4) * (1/(C (i+1):ℝ)) + (13/20) * O (i+1) - W (i+1)/π ≤ A (i+1) := by
    obtain ⟨pos,odd⟩ := odd_cut (i+1) (by omega)
    exact band (C (i+1)) (U (i+1)) pos odd
  have total := sum_le_sum point
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,← mul_sum,← sum_div] at total
  have nn : 0 ≤ H := by unfold H; positivity
  have gain : (∑ i ∈ range N, W (i+1))/π ≤ B/π + H/96 := by
    refine (div_le_div_of_nonneg_right hb' Real.pi_pos.le).trans ?_
    rw [add_div]
    refine add_le_add le_rfl ?_
    rw [div_le_iff₀ Real.pi_pos]
    nlinarith [mul_le_mul_of_nonneg_left Real.pi_gt_three.le nn]
  change (1/100-1/2)*H ≤ (13/20)*E+B/π + ∑ i ∈ range N, A (i+1)
  change (-3/4)*H + (13/20)*(∑ i ∈ range N, O (i+1)) -
    (∑ i ∈ range N, W (i+1))/π ≤ ∑ i ∈ range N, A (i+1) at total
  linarith only [gain,nn,he',total]

end OMA.R_oeis_a235230_R1_H2_R1
