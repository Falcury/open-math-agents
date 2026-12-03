import OMAStatements.S_oeis_a271365

/-! Local representations for the mixed-power problem in OEIS A271365. -/
namespace MixedPowerCongruences

open Finset
open scoped Pointwise

private def powers (p d : ℕ) [NeZero p] : Finset (ZMod p) :=
  univ.image (fun z : ZMod p => z^d)

private theorem image_bound (p d : ℕ) [Fact p.Prime] (hd : 0 < d) :
    p ≤ d * (powers p d).card := by
  have h := FiniteField.card_image_polynomial_eval
    (p := (Polynomial.X : Polynomial (ZMod p))^d) (by simpa using hd)
  simpa [powers, hd.ne'] using h

private theorem powers_nonempty (p d : ℕ) [NeZero p] : (powers p d).Nonempty :=
  univ_nonempty.image _

private def Smooth (p : ℕ) [NeZero p] : Prop :=
  ∀ n : ZMod p, ∃ u v x : ZMod p,
    u^2 + v^3 + x^4 = n ∧ (2*u ≠ 0 ∨ 3*v^2 ≠ 0)

private theorem large_prime (p : ℕ) (hp : p.Prime) (hl : 36 ≤ p) : @Smooth p ⟨hp.ne_zero⟩ := by
  let : Fact p.Prime := ⟨hp⟩
  let A := (powers p 2).erase 0
  let B := powers p 3
  let C := powers p 4
  have hA : A.Nonempty := by
    refine ⟨1, mem_erase.mpr ⟨one_ne_zero, ?_⟩⟩
    exact mem_image.mpr ⟨1, mem_univ _, by simp⟩
  have hB : B.Nonempty := powers_nonempty _ _
  have hC : C.Nonempty := powers_nonempty _ _
  have hAB := ZMod.cauchy_davenport hp hA hB
  have hABC := ZMod.cauchy_davenport hp (hA.add hB) hC
  have ha := image_bound p 2 (by decide)
  have he : A.card = (powers p 2).card - 1 := by
    apply card_erase_of_mem
    exact mem_image.mpr ⟨0, mem_univ _, by norm_num⟩
  have hb : p ≤ 3 * B.card := image_bound p 3 (by decide)
  have hc : p ≤ 4 * C.card := image_bound p 4 (by decide)
  have full : A+B+C = univ := by
    apply eq_univ_of_card
    rw [ZMod.card]
    have hpos := hC.card_pos
    have hu : (A+B+C).card ≤ p := (card_le_univ _).trans_eq (ZMod.card p)
    omega
  intro n
  have hn : n ∈ A+B+C := full ▸ mem_univ n
  obtain ⟨ab,hab,c,hc',rfl⟩ := mem_add.mp hn
  obtain ⟨a,ha',b,hb',rfl⟩ := mem_add.mp hab
  obtain ⟨anz, ha'⟩ := mem_erase.mp ha'
  obtain ⟨u,_,rfl⟩ := mem_image.mp ha'
  obtain ⟨v,_,rfl⟩ := mem_image.mp hb'
  obtain ⟨x,_,rfl⟩ := mem_image.mp hc'
  have two : (2 : ZMod p) ≠ 0 := by
    change ((2:ℕ) : ZMod p) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt (by decide) (by omega)
  exact ⟨u,v,x,rfl,Or.inl (mul_ne_zero two (by contrapose! anz; simp [anz]))⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
private theorem prime_smooth (p : ℕ) (hp : p.Prime) : @Smooth p ⟨hp.ne_zero⟩ := by
  by_cases h : 36 ≤ p
  · exact large_prime p hp h
  have : p ≤ 35 := by omega
  interval_cases p <;> norm_num at hp <;> unfold Smooth <;> decide

private def weight {R : Type*} [CommRing R] (u v x : R) : R := u^2 + v^3 + x^4

/-- Solve one linear congruence using a nonzero derivative. -/
private theorem correction {p : ℕ} [Fact p.Prime] (w d : ℤ)
    (hd : (d : ZMod p) ≠ 0) : ∃ t : ℤ, (p : ℤ) ∣ w - d*t := by
  let a := (w : ZMod p) / (d : ZMod p)
  refine ⟨a.val, (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp ?_⟩
  push_cast
  rw [ZMod.natCast_zmod_val]
  dsimp [a]
  field_simp
  ring

private theorem lift_smooth (p : ℕ) (hp : p.Prime) (k : ℕ) (n : ℤ) :
    ∃ u v x : ℤ, (p:ℤ)^(k+1) ∣ n - weight u v x ∧
      (2*(u:ZMod p) ≠ 0 ∨ 3*(v:ZMod p)^2 ≠ 0) := by
  let : Fact p.Prime := ⟨hp⟩
  induction k with
  | zero =>
    obtain ⟨u,v,x,eq,der⟩ := prime_smooth p hp n
    refine ⟨u.val,v.val,x.val,?_,?_⟩
    · rw [pow_one, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp [weight, eq]
    · simpa using der
  | succ k ih =>
    obtain ⟨u,v,x,⟨w,hw⟩,der⟩ := ih
    let P : ℤ := (p:ℤ)^(k+1)
    have hP : (P : ZMod p) = 0 := by simp [P]
    change n - weight u v x = P*w at hw
    have widen (r : ℤ) (hr : (p:ℤ) ∣ r) : (p:ℤ)^(k+1+1) ∣ P*r := by
      obtain ⟨b,rfl⟩ := hr
      exact ⟨b, by dsimp [P]; ring⟩
    rcases der with du | dv
    · have dd : ((2*u : ℤ) : ZMod p) ≠ 0 := by simpa using du
      obtain ⟨t,ht⟩ := correction w (2*u) dd
      refine ⟨u+P*t,v,x,?_,Or.inl (by simpa [hP] using du)⟩
      have hh : (p:ℤ) ∣ w-2*u*t-P*t^2 := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
        push_cast at h ⊢
        simpa [hP] using h
      convert widen _ hh using 1
      unfold weight at hw ⊢
      linear_combination hw
    · have dd : ((3*v^2 : ℤ) : ZMod p) ≠ 0 := by simpa using dv
      obtain ⟨t,ht⟩ := correction w (3*v^2) dd
      refine ⟨u,v+P*t,x,?_,Or.inr (by simpa [hP] using dv)⟩
      have hh : (p:ℤ) ∣ w-3*v^2*t-P*(3*v*t^2+P*t^3) := by
        apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
        have h := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr ht
        push_cast at h ⊢
        simpa [hP] using h
      convert widen _ hh using 1
      unfold weight at hw ⊢
      linear_combination hw

/-- Every residue modulo a positive integer is a square plus a cube plus a fourth power. -/
theorem local_three (m : ℕ) : 0 < m → ∀ n : ZMod m,
    ∃ u v x : ZMod m, u^2 + v^3 + x^4 = n := by
  induction m using Nat.recOnPosPrimePosCoprime with
  | zero => omega
  | one => exact fun _ _ => ⟨0,0,0,Subsingleton.elim _ _⟩
  | prime_pow p k hp hk =>
    obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    let : NeZero (p^(j+1)) := ⟨pow_ne_zero _ hp.ne_zero⟩
    intro _ n
    obtain ⟨u,v,x,h,_⟩ := lift_smooth p hp j n.val
    have hc := (ZMod.intCast_eq_intCast_iff_dvd_sub (weight u v x) (n.val:ℤ) (p^(j+1))).2
      (by exact_mod_cast h)
    exact ⟨u,v,x,by simpa [weight] using hc⟩
  | coprime a b ha hb hab ia ib =>
    intro _ n
    let e := ZMod.chineseRemainder hab
    obtain ⟨ua,va,xa,ea⟩ := ia (by omega) (e n).1
    obtain ⟨ub,vb,xb,eb⟩ := ib (by omega) (e n).2
    refine ⟨e.symm (ua,ub),e.symm (va,vb),e.symm (xa,xb),e.injective ?_⟩
    simp only [map_add, map_pow, RingEquiv.apply_symm_apply]
    exact Prod.ext ea eb

/-- The fifth and sixth coordinates may be prescribed independently. -/
theorem prescribed_last_two (m : ℕ) (hm : 0 < m) (n y z : ZMod m) :
    ∃ u v x : ZMod m, u^2+v^3+x^4+y^5+z^6 = n := by
  obtain ⟨u,v,x,h⟩ := local_three m hm (n-y^5-z^6)
  exact ⟨u,v,x,by rw [h]; abel⟩

abbrev Triple := ℕ × ℕ × ℕ

def tripleWeight (q : Triple) : ℕ := q.1^2 + q.2.1^3 + q.2.2^4

/-- An arithmetic progression of S distinct positive coordinates. -/
private def coords (m r S : ℕ) : Finset ℕ :=
  (range S).image fun i => m*(S+i)+r

private theorem coords_card {m r S : ℕ} (hm : 0 < m) : (coords m r S).card = S := by
  unfold coords
  rw [card_image_of_injective, card_range]
  intro i j h
  have he := Nat.add_right_cancel h
  have := Nat.eq_of_mul_eq_mul_left hm he
  omega

private theorem coords_bounds {m r S a : ℕ} (hm : 0 < m) (hr : r < m) (hs : 0 < S)
    (ha : a ∈ coords m r S) : S ≤ a ∧ a ≤ (3*m)*S ∧ (a : ZMod m) = (r : ZMod m) := by
  obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
  have hi' := mem_range.mp hi
  have lo : S ≤ m*S := by simpa using Nat.mul_le_mul_right S hm
  have up : m*(S+i) ≤ m*(S+S) := Nat.mul_le_mul_left m (by omega)
  have tail : m ≤ m*S := by simpa using Nat.mul_le_mul_left m hs
  rw [Nat.mul_add] at up ⊢
  constructor
  · omega
  constructor
  · nlinarith
  · simp

/-- In every residue class there are arbitrarily large integers with arbitrarily
many distinct representations using only a positive square, a cube, and a fourth power. -/
theorem many_three (m : ℕ) (hm : 0 < m) (r : ZMod m) (N K : ℕ) :
    ∃ n ≥ N, (n : ZMod m) = r ∧ ∃ S : Finset Triple, K ≤ S.card ∧
      ∀ q ∈ S, 0 < q.1 ∧ tripleWeight q = n := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u,v,x,h⟩ := local_three m hm r
  obtain ⟨D,hD⟩ : ∃ D : ℕ, D = 3*m := ⟨_,rfl⟩
  obtain ⟨C,hC⟩ : ∃ C : ℕ, C = 3*D^4 := ⟨_,rfl⟩
  obtain ⟨T,eqT⟩ : ∃ T : ℕ, T = (N+1)+(C+1)*(K+1) := ⟨_,rfl⟩
  have hT : 0 < T := eqT ▸ (Nat.succ_pos N).trans_le (Nat.le_add_right _ _)
  let U := coords m u.val (T^6)
  let V := coords m v.val (T^4)
  let X := coords m x.val (T^3)
  let box : Finset Triple := U ×ˢ V ×ˢ X
  have boxCard : box.card = T^13 := by
    simp [box,U,V,X,coords_card hm]
    ring
  have features (q : Triple) (hq : q ∈ box) :
      0 < q.1 ∧ N ≤ tripleWeight q ∧ tripleWeight q ≤ C*T^12 ∧ (tripleWeight q : ZMod m) = r := by
    obtain ⟨a,b,c⟩ := q
    obtain ⟨ha,hb,hc⟩ := mem_product.mp hq |>.imp_right mem_product.mp
    obtain ⟨alo,aup,ares⟩ := coords_bounds hm u.val_lt (pow_pos hT _) ha
    obtain ⟨_,bup,bres⟩ := coords_bounds hm v.val_lt (pow_pos hT _) hb
    obtain ⟨_,cup,cres⟩ := coords_bounds hm x.val_lt (pow_pos hT _) hc
    rw [← hD] at aup
    rw [← hD] at bup
    rw [← hD] at cup
    change 0 < a ∧ N ≤ a^2+b^3+c^4 ∧ a^2+b^3+c^4 ≤ C*T^12 ∧ _
    have ltA : N ≤ a := calc
      N ≤ T := eqT ▸ (Nat.le_succ N).trans (Nat.le_add_right _ _)
      _ ≤ T^6 := Nat.le_self_pow (by decide) _
      _ ≤ a := alo
    refine ⟨(pow_pos hT 6).trans_le alo, (ltA.trans (Nat.le_self_pow (by decide : 2 ≠ 0) a)).trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _)), ?_, ?_⟩
    · have hDpos : 0 < D := hD ▸ Nat.mul_pos (by decide) hm
      have h2 : D^2 ≤ D^4 := Nat.pow_le_pow_right hDpos (by decide)
      have h3 : D^3 ≤ D^4 := Nat.pow_le_pow_right hDpos (by decide)
      calc
        a^2+b^3+c^4 ≤ (D*T^6)^2+(D*T^4)^3+(D*T^3)^4 := Nat.add_le_add (Nat.add_le_add (Nat.pow_le_pow_left aup 2) (Nat.pow_le_pow_left bup 3)) (Nat.pow_le_pow_left cup 4)
        _ = (D^2+D^3+D^4)*T^12 := by ring
        _ ≤ C*T^12 := Nat.mul_le_mul_right _ (calc
          D^2+D^3+D^4 ≤ D^4+D^4+D^4 := Nat.add_le_add_right (Nat.add_le_add h2 h3) _
          _ = C := by rw [hC]; ring)
    · simpa [tripleWeight, ares, bres, cres] using h
  have capacity : (C*T^12+1)*(K+1) ≤ T^13 := calc
    _ ≤ ((C+1)*T^12)*(K+1) := by
      apply Nat.mul_le_mul_right
      have ht := pow_pos hT 12
      rw [Nat.add_mul, one_mul]
      exact Nat.add_le_add_left ht _
    _ = ((C+1)*(K+1))*T^12 := by ring
    _ ≤ T*T^12 := Nat.mul_le_mul_right _ (eqT ▸ Nat.le_add_left _ _)
    _ = T^13 := by ring
  obtain ⟨n,_,hn⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := box) (t := range (C*T^12+1)) (f := tripleWeight)
    (fun q hq => mem_range.mpr (Nat.lt_succ_of_le (features q hq).2.2.1))
    (nonempty_range_add_one) (n := K+1) (by rwa [card_range,boxCard])
  let S := box.filter fun q => tripleWeight q = n
  have size : K+1 ≤ S.card := hn
  obtain ⟨q,hq⟩ := card_pos.mp ((Nat.succ_pos K).trans_le size)
  obtain ⟨hb,he⟩ := mem_filter.mp hq
  have good := features q hb
  refine ⟨n,he ▸ good.2.1,he ▸ good.2.2.2,S,(Nat.le_succ K).trans size,?_⟩
  intro t ht
  obtain ⟨hb',he'⟩ := mem_filter.mp ht
  exact ⟨(features t hb').1,he'⟩

/-- For the original OEIS representation count, the values in each individual
arithmetic progression are unbounded. The witnesses can even share prescribed
fifth- and sixth-power coordinates. -/
theorem progression_count (m : ℕ) (hm : 0 < m) (r : ZMod m) (N K y z : ℕ) :
    ∃ n ≥ N, (n : ZMod m) = r ∧ K ≤ OMA.S_oeis_a271365.a n ∧
      ∃ S : Finset Triple, K ≤ S.card ∧
        ∀ q ∈ S, 0 < q.1 ∧ tripleWeight q+y^5+z^6 = n := by
  obtain ⟨b,hb,hr,S,hS,rep⟩ := many_three m hm (r-(y:ZMod m)^5-(z:ZMod m)^6) N K
  let n := b+y^5+z^6
  have above : N ≤ n := hb.trans ((Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
  have residue : (n : ZMod m) = r := by dsimp [n]; push_cast; rw [hr]; abel
  have shared (q : Triple) (hq : q ∈ S) : 0 < q.1 ∧ tripleWeight q+y^5+z^6 = n := by
    obtain ⟨hu,hw⟩ := rep q hq
    exact ⟨hu,by rw [hw]⟩
  refine ⟨n,above,residue,?_,S,hS,shared⟩
  let F : Set (ℕ × ℕ × ℕ × ℕ × ℕ) := {w | 0 < w.1 ∧
    w.1^2+w.2.1^3+w.2.2.1^4+w.2.2.2.1^5+w.2.2.2.2^6 = n}
  have fin : F.Finite := by
    apply (Set.finite_Iic ((n,n,n,n,n) : ℕ × ℕ × ℕ × ℕ × ℕ)).subset
    rintro ⟨a,b,c,d,e⟩ ⟨_,hw⟩
    change a^2+b^3+c^4+d^5+e^6 = n at hw
    change a ≤ n ∧ b ≤ n ∧ c ≤ n ∧ d ≤ n ∧ e ≤ n
    exact ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) a).trans (by omega),
      (Nat.le_self_pow (by decide : 3 ≠ 0) b).trans (by omega),
      (Nat.le_self_pow (by decide : 4 ≠ 0) c).trans (by omega),
      (Nat.le_self_pow (by decide : 5 ≠ 0) d).trans (by omega),
      (Nat.le_self_pow (by decide : 6 ≠ 0) e).trans (by omega)⟩
  let extend (q : Triple) := (q.1,q.2.1,q.2.2,y,z)
  have lower := Set.ncard_le_ncard_of_injOn (s := (S : Set Triple)) (t := F) extend
    (fun q hq => shared q hq)
    (fun ⟨a,b,c⟩ _ ⟨a',b',c'⟩ _ h => by simpa [extend] using h) fin
  change K ≤ F.ncard
  exact hS.trans (by simpa only [Set.ncard_coe_finset] using lower)

end MixedPowerCongruences
