import Mathlib
import OMAStatements.S_oeis_a048963

/-! Patterns inside individual reciprocals, complementing the project work
on normality of the concatenation by vick33, perturbedmuffin and ABlyh-LEO.
All counts below are elementary and include composite denominators. -/
namespace ReciprocalPeriodPatterns

private def avoiding (b w : ℕ) : ℕ → Finset ℕ
  | 0 => {0}
  | k+1 => ((avoiding b w k).product ((Finset.range b).erase w)).image (fun z => b*z.1+z.2)

private lemma avoiding_card (b w k : ℕ) (hw : w<b) :
    (avoiding b w k).card ≤ (b-1)^k := by
  induction k with
  | zero => simp [avoiding]
  | succ k ih =>
    calc
      _ ≤ ((avoiding b w k).product ((Finset.range b).erase w)).card := Finset.card_image_le
      _ = (avoiding b w k).card*(b-1) := by
        change ((avoiding b w k) ×ˢ ((Finset.range b).erase w)).card = _
        rw [Finset.card_product,Finset.card_erase_of_mem (Finset.mem_range.mpr hw),Finset.card_range]
      _ ≤ _ := by rw [pow_succ]; exact Nat.mul_le_mul_right _ ih

private lemma mem_avoiding (b w k z : ℕ) (hb : 0<b) (hz : z<b^k)
    (h : ∀ i<k, z/b^i%b≠w) : z∈avoiding b w k := by
  induction k generalizing z with
  | zero =>
    have zz : z=0 := by simpa using hz
    simp [zz,avoiding]
  | succ k ih =>
    have up : z/b<b^k := (Nat.div_lt_iff_lt_mul hb).mpr (by simpa [pow_succ] using hz)
    have tail (i : ℕ) (hi : i<k) : z/b/b^i%b≠w := by
      simpa only [Nat.div_div_eq_div_mul,← pow_succ'] using h (i+1) (by omega)
    have last : z%b∈(Finset.range b).erase w :=
      Finset.mem_erase.mpr ⟨by simpa using h 0 (by omega),Finset.mem_range.mpr (Nat.mod_lt _ hb)⟩
    exact Finset.mem_image.mpr ⟨(z/b,z%b),Finset.mem_product.mpr ⟨ih _ up tail,last⟩,
      by simp [Nat.div_add_mod]⟩

private lemma quotient_strict {p q X : ℕ} (hp : 0<p) (hpq : p<q) (hq : q≤X) :
    X^2/q < X^2/p := by
  have qp : 0<q := by omega
  let t := X^2/q
  have tlarge : X≤t := (Nat.le_div_iff_mul_le qp).mpr (by nlinarith [Nat.mul_le_mul_left X hq])
  have le : t*q≤X^2 := Nat.div_mul_le_self ..
  change t+1≤X^2/p
  apply (Nat.le_div_iff_mul_le hp).mpr
  nlinarith [Nat.mul_le_mul_left t (show p+1≤q by omega)]

/-- The block of base-b digits ending at fractional place e of 1/p, treating
b as one digit. Set b=10^w to count aligned decimal words of length w. -/
def digit (b p e : ℕ) := (b^e/p)%b

private lemma shift {b k i p : ℕ} (hb : 0<b) (hi : i≤2*k) :
    (b^k)^2/p/b^i%b = digit b p (2*k-i) := by
  unfold digit
  have eq : (b^k)^2 = b^(2*k-i)*b^i := by rw [← pow_mul,← pow_add]; congr 1; omega
  rw [eq,Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ (pow_pos hb i)]

def bandSet (b w k : ℕ) :=
  (Finset.Icc 1 (b^k)).filter fun p => b^k≤b*p ∧
    ∀ i ∈ Finset.range k, digit b p (2*k-i)≠w

private lemma band_mem (b w k p : ℕ) : p∈bandSet b w k ↔
    p∈Finset.Icc 1 (b^k) ∧ b^k≤b*p ∧ ∀ i∈Finset.range k, digit b p (2*k-i)≠w := by
  simp only [bandSet,Finset.mem_filter]

/-- Among denominators p in [b^(k-1),b^k], at most (b+1)(b-1)^k miss
the digit w at all fractional places k+1 through 2k. This bound applies
to every fixed-width word of decimal digits by grouping digits. -/
theorem individual_avoidance (b w k : ℕ) (hb : 1<b) (hw : w<b) :
    (bandSet b w k).card ≤ (b+1)*(b-1)^k := by
  classical
  let X := b^k
  let Q := fun p : ℕ => X^2/p
  let T := (Finset.range (b+1)).product (avoiding b w k)
  have xp : 0<X := pow_pos (by omega) _
  have into (p : ℕ) (h1 : 1≤p) (hp : X≤b*p)
      (avoid : ∀ i ∈ Finset.range k, digit b p (2*k-i)≠w) :
      (Q p/X,Q p%X)∈T := by
    have low : Q p≤b*X := by
      have u := Nat.div_mul_le_self (X^2) p
      change X^2/p ≤ b*X
      by_contra! h
      nlinarith [Nat.mul_le_mul_left X hp,Nat.mul_lt_mul_of_pos_right h h1]
    have big : Q p/X≤b := by
      calc Q p/X ≤ (b*X)/X := Nat.div_le_div_right low
           _ = b := Nat.mul_div_cancel _ xp
    refine Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
      mem_avoiding _ _ _ _ (by omega) (Nat.mod_lt _ xp) ?_⟩
    intro i hi
    have dvd : b^(i+1) ∣ X := pow_dvd_pow _ (by omega)
    have congr := (Nat.mod_modEq (Q p) X).of_dvd dvd
    have deq : (Q p%X)/b^i%b=Q p/b^i%b := by
      change (Q p%X)%(b^(i+1))=Q p%(b^(i+1)) at congr
      rw [pow_succ] at congr
      simpa only [Nat.mod_mul_right_div_self] using congrArg (fun z : ℕ => z/b^i) congr
    rw [deq]
    change (b^k)^2/p/b^i%b≠w
    rw [shift (by omega) (by omega)]
    exact avoid i (Finset.mem_range.mpr hi)
  have inj (p q : ℕ) (hp : p∈Finset.Icc 1 X) (hq : q∈Finset.Icc 1 X)
      (h : (Q p/X,Q p%X)=(Q q/X,Q q%X)) : p=q := by
    have eq : Q p=Q q := by
      simpa [Nat.div_add_mod] using congrArg (fun z : ℕ×ℕ => X*z.1+z.2) h
    obtain ⟨p1,pX⟩ := Finset.mem_Icc.mp hp
    obtain ⟨q1,qX⟩ := Finset.mem_Icc.mp hq
    rcases lt_trichotomy p q with l | e | g
    · exact False.elim ((quotient_strict p1 l qX).ne eq.symm)
    · exact e
    · exact False.elim ((quotient_strict q1 g pX).ne eq)
  calc
    _ ≤ T.card := Finset.card_le_card_of_injOn (fun p => (Q p/X,Q p%X)) (by
      intro p hp
      obtain ⟨h,hp,miss⟩ := Finset.mem_filter.mp hp
      exact into p (Finset.mem_Icc.mp h).1 hp miss) (by
      intro p hp q hq h
      exact inj p q (Finset.mem_filter.mp hp).1 (Finset.mem_filter.mp hq).1 h)
    _ ≤ _ := by simpa [T] using Nat.mul_le_mul_left (b+1) (avoiding_card b w k hw)
open Filter Real

open Classical in
/-- All positive denominators up to x missing the aligned digit w forever. -/
noncomputable def exceptional (b w x : ℕ) :=
  (Finset.Icc 1 x).filter fun p => ∀ e : ℕ, 0<e → digit b p e≠w

private lemma exceptional_mono (b w : ℕ) {x y : ℕ} (h : x≤y) :
    exceptional b w x ⊆ exceptional b w y := by
  classical
  intro p hp
  obtain ⟨hl,ha⟩ := Finset.mem_filter.mp hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
    ⟨(Finset.mem_Icc.mp hl).1,(Finset.mem_Icc.mp hl).2.trans h⟩,ha⟩

theorem cumulative_avoidance (b w k : ℕ) (hb : 1<b) (hw : w<b) :
    (exceptional b w (b^k)).card ≤ (b+1)*(k+1)*(b-1)^k := by
  classical
  induction k with
  | zero =>
    calc
      _ ≤ (Finset.Icc 1 (b^0)).card := Finset.card_filter_le ..
      _ ≤ _ := by simp
  | succ k ih =>
    let shell := bandSet b w (k+1)
    have split : exceptional b w (b^(k+1)) ⊆ exceptional b w (b^k) ∪ shell := by
      intro p hp
      obtain ⟨hI,avoid⟩ := Finset.mem_filter.mp hp
      by_cases small : p≤b^k
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hI).1,small⟩,avoid⟩)
      · exact Finset.mem_union_right _ ((band_mem ..).mpr ⟨hI,
          by rw [pow_succ']; exact Nat.mul_le_mul_left _ (by omega),
          fun i hi => avoid _ (by have := Finset.mem_range.mp hi; omega)⟩)
    have h := (Finset.card_le_card split).trans (Finset.card_union_le ..)
    have m : (b-1)^k ≤ (b-1)^(k+1) := Nat.pow_le_pow_right (by omega) (by omega)
    have s := individual_avoidance b w (k+1) hb hw
    change shell.card ≤ _ at s
    exact h.trans ((Nat.add_le_add (ih.trans (Nat.mul_le_mul_left _ m)) s).trans
      (by rw [show (b+1)*(k+1+1)*(b-1)^(k+1)=(b+1)*(k+1)*(b-1)^(k+1)+(b+1)*(b-1)^(k+1) by ring]))

private lemma quadratic {k : ℕ} (hk : 4≤k) : k^2≤2^k := by
  induction k,hk using Nat.le_induction with
  | base => decide
  | succ k hk ih => rw [pow_succ 2]; nlinarith

private lemma prime_bound (b k : ℕ) (hb : 1<b) (hk : 8*b+8≤k) :
    (b:ℝ)^k ≤ 4*(k:ℝ)*b*((b^k).primeCounting:ℝ) := by
  let X := b^k
  have bpos : 0<(b:ℝ) := by positivity
  have bbig : 1<(b:ℝ) := by exact_mod_cast hb
  have kpos : 0<k := by omega
  have Xpos : 1<X := Nat.one_lt_pow kpos.ne' hb
  have Xr : 1<(X:ℝ) := by exact_mod_cast Xpos
  have q : (k:ℝ)^2≤(X:ℝ) := by
    exact_mod_cast (quadratic (by omega : 4≤k)).trans (Nat.pow_le_pow_left (by omega : 2≤b) k)
  have hk' : 8*(b:ℝ)+8≤k := by exact_mod_cast hk
  have L := Real.log_le_log (by positivity : 0<(X:ℝ)+1) (show (X:ℝ)+1≤2*X by linarith)
  have logX : Real.log (X:ℝ)=k*Real.log b := by simp [X,Real.log_pow]
  rw [Real.log_mul (by norm_num) (by positivity),logX] at L
  have lx := Real.log_le_sub_one_of_pos bpos
  have L1 : Real.log ((X:ℝ)+1) ≤ (X:ℝ)/4 := by
    nlinarith [Real.log_two_lt_d9,mul_nonneg (Nat.cast_nonneg k : 0≤(k:ℝ)) (sub_nonneg.mpr hk'),
      mul_le_mul_of_nonneg_left lx (Nat.cast_nonneg k)]
  have cp := (div_le_iff₀ (Real.log_pos Xr)).mp (Chebyshev.pi_ge X)
  rw [logX] at cp
  have pc : 0≤(X.primeCounting:ℝ) := by positivity
  have lb : (X:ℝ)/4 ≤ (X.primeCounting:ℝ)*(k*Real.log b) := by
    nlinarith [mul_le_mul_of_nonneg_left (show (1/2:ℝ) ≤ Real.log 2 by linarith [Real.log_two_gt_d9]) (Nat.cast_nonneg X)]
  have ub := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (show Real.log b≤b by linarith) (Nat.cast_nonneg k)) pc
  change (b:ℝ)^k ≤ 4*(k:ℝ)*b*(X.primeCounting:ℝ)
  rw [show (b:ℝ)^k=(X:ℝ) by simp [X]]
  nlinarith

/-- Even counting exceptional composite denominators, their count is little-o
of the number of primes. In particular almost every prime reciprocal contains
any prescribed finite decimal word, at an aligned position. -/
theorem density_relative_to_primes (b w : ℕ) (hb : 1<b) (hw : w<b) :
    Tendsto (fun x : ℕ => ((exceptional b w x).card:ℝ)/(x.primeCounting:ℝ)) atTop (nhds 0) := by
  let r : ℝ := ((b-1:ℕ):ℝ)/b
  have bp : 0<(b:ℝ) := by positivity
  have hr : 0≤r := by dsimp [r]; positivity
  have hr1 : r<1 := (div_lt_one bp).mpr (by exact_mod_cast (show b-1<b by omega))
  let C : ℝ := 12*b*(b+1)*(b-1:ℕ)
  have tends : Tendsto (fun k : ℕ => C*((k:ℝ)^2*r^k)) atTop (nhds 0) := by
    simpa using (tendsto_pow_const_mul_const_pow_of_lt_one 2 hr hr1).const_mul C
  have lg : Tendsto (Nat.log b) atTop atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [eventually_ge_atTop (b^m)] with x hx
    have pos := pow_pos (by omega : 0<b) m
    exact (Nat.le_log_iff_pow_le hb (by omega)).mpr hx
  apply squeeze_zero' (Eventually.of_forall fun x => by positivity) _ (tends.comp lg)
  filter_upwards [lg.eventually_ge_atTop (8*b+8),eventually_ge_atTop 1] with x hk hx
  let k := Nat.log b x
  change 8*b+8≤k at hk
  have low : b^k≤x := (Nat.le_log_iff_pow_le hb (by omega)).mp le_rfl
  have high : x<b^(k+1) := (Nat.log_lt_iff_lt_pow hb (by omega)).mp (by omega)
  have ct := (Finset.card_le_card (exceptional_mono b w high.le)).trans (cumulative_avoidance b w (k+1) hb hw)
  have ct' : ((exceptional b w x).card:ℝ) ≤ (b+1:ℝ)*((k:ℝ)+2)*((b-1:ℕ):ℝ)^(k+1) := by
    exact_mod_cast ct
  have low' := prime_bound b k hb hk
  have pc := Nat.monotone_primeCounting low
  have pc' : ((b^k).primeCounting:ℝ) ≤ x.primeCounting := by exact_mod_cast pc
  have pb : (b:ℝ)^k ≤ 4*(k:ℝ)*b*(x.primeCounting:ℝ) :=
    low'.trans (mul_le_mul_of_nonneg_left pc' (by positivity))
  have px : 0<(x.primeCounting:ℝ) := by
    by_contra! h
    have := pow_pos bp k
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (show 0≤4*(k:ℝ)*b by positivity) h]
  change ((exceptional b w x).card:ℝ)/(x.primeCounting:ℝ) ≤ C*((k:ℝ)^2*r^k)
  apply (div_le_iff₀ px).mpr
  rw [show r^k=((b-1:ℕ):ℝ)^k/(b:ℝ)^k by simp [r,div_pow]]
  field_simp [bp.ne']
  have k2 : (k:ℝ)+2 ≤ 3*k := by exact_mod_cast (show k+2≤3*k by omega)
  rw [pow_succ] at ct'
  have ct'' := ct'.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left k2 (by positivity : 0≤(b+1:ℝ))) (by positivity))
  have both := mul_le_mul ct'' pb (by positivity) (by positivity)
  dsimp [C]
  nlinarith only [both]

/-- The project encodes the repetend of a nonexceptional prime p by the
integer below, padded to the full period length. -/
noncomputable def period (p : ℕ) := orderOf (10 : ZMod p)
noncomputable def numeral (p : ℕ) := (10^period p-1)/p

private theorem numeral_eq (p : ℕ) : p*numeral p+1=10^period p := by
  have cong : 10^period p ≡ 1 [MOD p] := (ZMod.natCast_eq_natCast_iff ..).mp (by
    simp only [Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one,period,pow_orderOf_eq_one])
  have pos : 1≤10^period p := Nat.one_le_pow _ _ (by decide)
  have dvd := (Nat.modEq_iff_dvd' pos).mp cong.symm
  have eq := Nat.mul_div_cancel' dvd
  unfold numeral
  omega

private theorem period_large {p t : ℕ} (hp : p.Prime) (hp10 : 10<p) (ht : 10^t<p) :
    t≤period p := by
  let _ : Fact p.Prime := ⟨hp⟩
  have base : (10 : ZMod p)≠0 := by
    change ((10:ℕ):ZMod p)≠0
    exact fun h => Nat.not_dvd_of_pos_of_lt (by decide) hp10 ((ZMod.natCast_eq_zero_iff ..).mp h)
  have dpos : 0<period p := orderOf_pos_iff.mpr (isUnit_iff_ne_zero.mpr base).isOfFinOrder
  have large := Nat.pow_lt_pow_right (by decide : 1<10) dpos
  have eq := numeral_eq p
  have digitpos : 0<numeral p := by
    by_contra! h
    have hz : numeral p=0 := by omega
    rw [hz] at eq
    simp at eq
    omega
  by_contra! h
  have le := Nat.pow_le_pow_right (by decide : 0<10) h.le
  nlinarith [Nat.le_mul_of_pos_right p digitpos]

/-- Every sufficiently long prime repetend has the negative modular inverse
of its denominator as its trailing t-digit word. -/
theorem suffix_inverse {p t : ℕ} (ht : t≤period p) :
    (p : ZMod (10^t))*(numeral p : ZMod (10^t)) = -1 := by
  have dvd : 10^t ∣ 10^period p := pow_dvd_pow _ ht
  have zero := (ZMod.natCast_eq_zero_iff (10^period p) (10^t)).mpr dvd
  rw [← numeral_eq p] at zero
  push_cast at zero
  linear_combination zero

/-- Each unit residue of any width occurs at the end of arbitrarily large
prime repetends. The prime denominator can be chosen beyond any bound. -/
theorem prescribed_suffix (w t L : ℕ) (hw : w<10^t) (cop : w.Coprime (10^t)) :
    ∃ p>L, p.Prime ∧ 10<p ∧ t≤period p ∧ numeral p%10^t=w := by
  let B := 10^t
  have bp : 0<B := by dsimp [B]; positivity
  let _ : NeZero B := ⟨bp.ne'⟩
  let u := ZMod.unitOfCoprime w cop
  let v : (ZMod B)ˣ := -u⁻¹
  obtain ⟨p,hp,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (L+B+10) bp.ne'
    (ZMod.val_coe_unit_coprime v)
  have big := period_large prime (by omega) (by change B<p; omega)
  have pv : (p : ZMod B)=(v : ZMod B) := by
    rw [← ZMod.natCast_zmod_val (v : ZMod B)]
    exact (ZMod.natCast_eq_natCast_iff ..).mpr cong
  have e : (v : ZMod B)*(numeral p : ZMod B) = -1 := pv ▸ suffix_inverse big
  have ew : (v : ZMod B)*(w : ZMod B) = -1 := by
    change (↑(-u⁻¹) : ZMod B)*(u : ZMod B) = -1
    simp
  have same := v.isUnit.mul_left_cancel (e.trans ew.symm)
  have res := (ZMod.natCast_eq_natCast_iff ..).mp same
  change numeral p%B=w%B at res
  rw [Nat.mod_eq_of_lt hw] at res
  exact ⟨p,by omega,prime,by omega,big,res⟩

/-- The suffix congruence determines the actual digits of the project's
fixed-width row, including zeros inside the prescribed word. -/
theorem row_has_suffix (w t L : ℕ) (hw : w<10^t) (cop : w.Coprime (10^t)) :
    ∃ n : ℕ, L<Nat.nth Nat.Prime n ∧
      t≤(OMA.S_oeis_a048963.primeReciprocalPeriodDigits n).length ∧
      ∀ j<t, (OMA.S_oeis_a048963.primeReciprocalPeriodDigits n).getD
        ((OMA.S_oeis_a048963.primeReciprocalPeriodDigits n).length-1-j) 0 =
          w/10^j%10 := by
  obtain ⟨p,hL,hp,hp10,big,suf⟩ := prescribed_suffix w t L hw cop
  refine ⟨Nat.count Nat.Prime p,by rwa [Nat.nth_count hp],?_⟩
  let d := period p
  let row := List.ofFn (fun i : Fin d => numeral p/10^(d-1-i.val)%10)
  have project : OMA.S_oeis_a048963.primeReciprocalPeriodDigits (Nat.count Nat.Prime p)=row := by
    unfold OMA.S_oeis_a048963.primeReciprocalPeriodDigits
    rw [Nat.nth_count hp]
    simp only [show ¬ (p=2 ∨ p=5) by omega,if_false]
    rfl
  rw [project]
  have len : row.length=d := List.length_ofFn
  rw [len]
  refine ⟨big,?_⟩
  intro j hj
  have dj : j<d := hj.trans_le big
  have idx : d-1-j<row.length := by rw [len]; omega
  rw [List.getD_eq_getElem row 0 idx]
  change (List.ofFn _)[d-1-j]=_
  rw [List.getElem_ofFn]
  simp only [show d-1-(d-1-j)=j by omega]
  have dvd : 10^(j+1)∣10^t := pow_dvd_pow _ (by omega)
  have eq := congrArg (fun z : ℕ => z%(10^(j+1))) suf
  change (numeral p%10^t)%10^(j+1)=w%10^(j+1) at eq
  rw [Nat.mod_mod_of_dvd _ dvd,pow_succ] at eq
  simpa only [Nat.mod_mul_right_div_self] using congrArg (fun z : ℕ => z/10^j) eq

/-- Width-t decimal block at fractional positions s+1 through s+t. -/
def block (p t s : ℕ) := (10^(s+t)/p)%10^t

private theorem scaled_division {A B C p : ℕ} (hp : 1<p) (hb : 0<B)
    (h : p*A+1=B*C) : A/B=C/p := by
  let k := A/B
  have lower : k*B ≤ A := Nat.div_mul_le_self ..
  have upper : A+1≤B*(k+1) := Nat.lt_mul_div_succ _ hb
  apply Eq.symm
  apply Nat.div_eq_of_lt_le
  · have l := Nat.mul_le_mul_left p lower
    exact Nat.le_of_mul_le_mul_left (show B*(k*p)≤B*C by nlinarith) hb
  · have u := Nat.mul_le_mul_left p upper
    exact Nat.lt_of_mul_lt_mul_left (show B*C<B*((k+1)*p) by nlinarith)

private theorem extract_prefix {p e : ℕ} (hp : 1<p) (hd : e≤period p) :
    numeral p/10^(period p-e)=10^e/p := by
  apply scaled_division hp (by positivity)
  rw [numeral_eq,←pow_add,Nat.sub_add_cancel hd]

/-- Numerically, a block wholly inside the period is obtained by shifting
the project's padded period numeral by the remaining decimal places. -/
theorem read_row_block {p t s : ℕ} (hp : 1<p) (hd : s+t≤period p) :
    block p t s = numeral p/10^(period p-(s+t))%10^t := by
  rw [extract_prefix hp hd]
  rfl

private lemma block_period {p t s : ℕ} (hp : 0<p) :
    block p t (s+period p)=block p t s := by
  let A := 10^(s+t)
  have rearrange : 10^(s+period p+t) = A+p*(A*numeral p) := by
    rw [show s+period p+t=s+t+period p by omega,pow_add,← numeral_eq p]
    dsimp [A]
    ring
  have dvd : 10^t∣A*numeral p := dvd_mul_of_dvd_left (pow_dvd_pow _ (by omega)) _
  unfold block
  rw [rearrange,Nat.add_mul_div_left _ _ hp]
  exact Nat.ModEq.add_right_cancel' 0 (by
    simp [Nat.ModEq,Nat.add_mod,Nat.mod_eq_zero_of_dvd dvd,A])

private lemma reduce_block {p t s : ℕ} (hp : 0<p) :
    block p t s=block p t (s%period p) := by
  have rep (j : ℕ) : block p t (s%period p+j*period p)=block p t (s%period p) := by
    induction j with
    | zero => simp
    | succ j ih => rw [Nat.succ_mul,← Nat.add_assoc,block_period hp,ih]
  have eq : s%period p+(s/period p)*period p=s := by rw [Nat.mul_comm (s/period p),Nat.mod_add_div]
  simpa only [eq] using rep (s/period p)

/-- Two consecutive copies guarantee one occurrence wholly within a single
period, even if the original occurrence crosses the end of the row. -/
private lemma inside {p t s w : ℕ} (hp : 0<p) (long : 2*t≤period p) (ht : 0<t)
    (first : block p t s=w) (second : block p t (s+t)=w) :
    ∃ j : ℕ, j+t≤period p ∧ block p t j=w := by
  let d := period p
  let j := s%d
  have dp : 0<d := by dsimp [d]; omega
  have jl : j<d := Nat.mod_lt _ dp
  by_cases ok : j+t≤d
  · exact ⟨j,ok,(reduce_block hp).symm.trans first⟩
  · have eq : (s+t)%d=j+t-d := by
      rw [← Nat.mod_add_mod]
      rw [Nat.mod_eq_sub_mod (by omega : d ≤ s%d+t),Nat.mod_eq_of_lt (by change j+t-d<d; dsimp [d] at *; omega)]
    refine ⟨(s+t)%d,?_,(reduce_block hp).symm.trans second⟩
    rw [eq]
    change j+t-d+t≤d
    dsimp [d] at *
    omega

private lemma split_double_word {p t e w : ℕ} (ht : 0<t) (he : 0<e) (hw : w<10^t)
    (hit : digit (10^(2*t)) p e = w*(10^t+1)) :
    ∃ s : ℕ, block p t s=w ∧ block p t (s+t)=w := by
  let B := 10^t
  have bp : 0<B := by dsimp [B]; positivity
  let s := 2*t*e-2*t
  have start : s+t+t=2*t*e := by
    dsimp [s]
    have := Nat.le_mul_of_pos_right (2*t) he
    omega
  have N : (10^(2*t))^e=10^(s+t+t) := by rw [← pow_mul,start]
  have base : 10^(2*t)=B*B := by dsimp [B]; rw [show 2*t=t+t by omega,pow_add]
  have hit' : (10^(s+t+t)/p)%(B*B)=w*(B+1) := by
    unfold digit at hit
    rwa [N,base] at hit
  have low := congrArg (fun z : ℕ => z%B) hit'
  have high := congrArg (fun z : ℕ => z/B) hit'
  have wB : w<B := hw
  change _%(B*B)%B=(w*(B+1))%B at low
  rw [Nat.mod_mod_of_dvd _ (dvd_mul_right ..),Nat.mul_add,Nat.mul_one,Nat.mul_comm w B,Nat.mul_add_mod,
    Nat.mod_eq_of_lt wB] at low
  change _%(B*B)/B=(w*(B+1))/B at high
  rw [Nat.mod_mul_right_div_self,Nat.mul_add,Nat.mul_one,Nat.mul_comm w B,Nat.mul_add_div bp,
    Nat.div_eq_of_lt wB,Nat.add_zero] at high
  have split : 10^(s+t+t)/p/B=10^(s+t)/p := by
    rw [pow_add (10:ℕ) (s+t) t,Nat.div_div_eq_div_mul]
    exact Nat.mul_div_mul_right _ _ bp
  rw [split] at high
  exact ⟨s,high,low⟩

open Classical in
/-- Denominators with no occurrence inside their first full period. -/
noncomputable def missingRows (t w x : ℕ) := (Finset.Icc 1 x).filter fun p =>
  p.Prime ∧ ¬∃ j : ℕ, j+t≤period p ∧ block p t j=w

/-- Almost every prime has the word inside its own finite repetend, with no
wraparound. Counts are taken among primes in their usual order. -/
theorem individual_rows_density (t w : ℕ) (ht : 0<t) (hw : w<10^t) :
    Tendsto (fun x : ℕ => ((missingRows t w x).card:ℝ)/(x.primeCounting:ℝ)) atTop (nhds 0) := by
  classical
  let B := 10^t
  let M := 10^(2*t)
  let W := w*(B+1)
  have bpos : 0<B := by dsimp [B]; positivity
  have m : M=B*B := by dsimp [M,B]; rw [show 2*t=t+t by omega,pow_add]
  have mb : 1<M := Nat.one_lt_pow (by omega) (by decide)
  have wB : w<B := hw
  have wm : W<M := by
    dsimp [W]; rw [m]
    have := Nat.mul_le_mul_right (B+1) (show w+1≤B by omega)
    nlinarith
  have small (x : ℕ) : missingRows t w x ⊆ Finset.Icc 1 (M+10) ∪ exceptional M W x := by
    intro p hp
    obtain ⟨hi,prime,miss⟩ := Finset.mem_filter.mp hp
    by_cases tiny : p≤M+10
    · exact Finset.mem_union_left _ (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hi).1,tiny⟩)
    apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hi,?_⟩
    intro e he hit
    obtain ⟨s,h1,h2⟩ := split_double_word ht he hw hit
    exact miss (inside prime.pos (period_large prime (by omega) (by change M<p; omega)) ht h1 h2)
  have negligible : Tendsto (fun x : ℕ => (((Finset.Icc 1 (M+10)).card:ℕ):ℝ)/(x.primeCounting:ℝ))
      atTop (nhds 0) := by
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.comp Nat.tendsto_primeCounting)
  have sum := negligible.add (density_relative_to_primes M W mb wm)
  apply squeeze_zero (fun x => by positivity) _ (by simpa using sum)
  intro x
  rw [← add_div]
  have bc : (missingRows t w x).card ≤ M+10+(exceptional M W x).card := by
    simpa using (Finset.card_le_card (small x)).trans (Finset.card_union_le ..)
  exact div_le_div_of_nonneg_right (by simpa using (show ((missingRows t w x).card:ℝ) ≤ (M+10:ℕ)+(exceptional M W x).card by exact_mod_cast bc)) (by positivity)

end ReciprocalPeriodPatterns
