import Mathlib
import FormalConjectures.Wikipedia.Schinzel
import OMAStatements.S_oeis_a283450

/-! Simultaneous prime bases for A283450, conditional on Schinzel's hypothesis.
The OEIS entry attributes the single-index implication to the generalized Dickson
conjecture. We verify irreducibility by bounding the absolute constant term of
each integer factor by its leading coefficient, and allow several indices at once. -/
namespace PrimePolynomialFamilies
open Polynomial

private theorem disk_product (s : Multiset ℂ) (h : ∀ z ∈ s, ‖z‖ < 1) :
    ‖s.prod‖ ≤ 1 ∧ (s ≠ 0 → ‖s.prod‖ < 1) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons z s ih =>
    have hz := h z (by simp)
    have hs := ih (fun w hw => h w (Multiset.mem_cons_of_mem hw))
    rw [Multiset.prod_cons, norm_mul]
    have lt : ‖z‖ * ‖s.prod‖ < 1 :=
      (mul_le_of_le_one_right (norm_nonneg _) hs.1).trans_lt hz
    exact ⟨lt.le, fun _ => lt⟩

private noncomputable abbrev cm (g : ℤ[X]) := g.map (Int.castRingHom ℂ)

private theorem factor_gap (g : ℤ[X]) (hg : 0 < g.natDegree)
    (roots : ∀ z : ℂ, (cm g).IsRoot z → ‖z‖ < 1) :
    (g.coeff 0).natAbs < g.leadingCoeff.natAbs := by
  have hn : g ≠ 0 := by intro h; simp [h] at hg
  have hi : Function.Injective (Int.castRingHom ℂ) := Int.cast_injective
  have degree : (cm g).natDegree = g.natDegree := natDegree_map_eq_of_injective hi _
  have split := IsAlgClosed.splits (cm g)
  have nonempty : (cm g).roots ≠ 0 := by
    intro he
    rw [← degree, split.natDegree_eq_card_roots, he] at hg
    simp at hg
  have h := (disk_product _ (fun z hz => roots z (isRoot_of_mem_roots hz))).2 nonempty
  have lead : 0 < ‖(cm g).leadingCoeff‖ := by
    apply norm_pos_iff.mpr
    rw [leadingCoeff_map_of_injective hi]
    exact fun e => (leadingCoeff_ne_zero.mpr hn) (hi (e.trans (map_zero _).symm))
  have ratio := congrArg (fun z : ℂ => ‖z‖) split.coeff_zero_eq_leadingCoeff_mul_prod_roots
  simp only [norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at ratio
  have less : ‖(cm g).coeff 0‖ < ‖(cm g).leadingCoeff‖ := by
    rw [ratio]; exact mul_lt_of_lt_one_right lead h
  change ‖(g.map _).coeff 0‖ < ‖(g.map _).leadingCoeff‖ at less
  rw [coeff_map,leadingCoeff_map_of_injective hi] at less
  change ‖((g.coeff 0 : ℤ) : ℂ)‖ < ‖((g.leadingCoeff : ℤ) : ℂ)‖ at less
  simpa only [Complex.norm_intCast,Int.norm_eq_abs,← Int.cast_abs,← Int.natCast_natAbs,
    Int.cast_natCast,Nat.cast_lt] using less

/-- An integer polynomial with a unit value at one and all roots in the open
unit disk is irreducible if its absolute leading and constant coefficients
differ by one and the constant coefficient is nonzero. -/
theorem irreducible_of_disk_gap (f : ℤ[X]) (deg : 0 < f.natDegree)
    (atOne : IsUnit (f.eval 1)) (hzero : 0 < (f.coeff 0).natAbs)
    (gap : f.leadingCoeff.natAbs = (f.coeff 0).natAbs+1)
    (disk : ∀ z : ℂ, (cm f).IsRoot z → ‖z‖ < 1) : Irreducible f := by
  refine ⟨fun h => (Nat.ne_of_gt deg) (natDegree_eq_zero_of_isUnit h), ?_⟩
  intro g h eq
  have hu : IsUnit (g.eval 1) ∧ IsUnit (h.eval 1) := by
    simpa [eq] using atOne
  have constUnit (k : ℤ[X]) (hd : k.natDegree=0) (hk : IsUnit (k.eval 1)) : IsUnit k := by
    rw [eq_C_of_natDegree_eq_zero hd] at hk ⊢
    rw [eval_C] at hk
    exact hk.map C
  by_cases dg : g.natDegree=0
  · exact Or.inl (constUnit g dg hu.1)
  by_cases dh : h.natDegree=0
  · exact Or.inr (constUnit h dh hu.2)
  have gp := factor_gap g (Nat.pos_of_ne_zero dg) (fun z hz => disk z (by
    change (cm f).eval z=0; rw [eq]; simp [cm, show (cm g).eval z=0 from hz]))
  have hp := factor_gap h (Nat.pos_of_ne_zero dh) (fun z hz => disk z (by
    change (cm f).eval z=0; rw [eq]; simp [cm, show (cm h).eval z=0 from hz]))
  rw [eq,leadingCoeff_mul,mul_coeff_zero,Int.natAbs_mul,Int.natAbs_mul] at gap
  rw [eq,mul_coeff_zero,Int.natAbs_mul] at hzero
  have pos := Nat.pos_of_mul_pos_right hzero
  have bound := Nat.mul_le_mul (Nat.succ_le_of_lt gp) (Nat.succ_le_of_lt hp)
  exfalso; nlinarith

/-- The coefficient and exponent vary independently. -/
noncomputable def poly (a d : ℕ) : ℤ[X] :=
  C ((a : ℤ)+2) * X^(d+1) - C ((a : ℤ)+1)

private lemma poly_degrees (a d : ℕ) :
    (poly a d).natDegree=d+1 ∧ (poly a d).leadingCoeff=(a:ℤ)+2 := by
  have hn : (a:ℤ)+2 ≠ 0 := by positivity
  have dlt : (C ((a:ℤ)+1)).degree < (C ((a:ℤ)+2) * X^(d+1)).degree := by
    apply degree_lt_degree
    rw [natDegree_C,natDegree_C_mul_X_pow _ _ hn]; omega
  exact ⟨by rw [poly,natDegree_sub_C,natDegree_C_mul_X_pow _ _ hn],
    by rw [poly,leadingCoeff_sub_of_degree_lt dlt,leadingCoeff_C_mul_X_pow]⟩

private lemma poly_one (a d : ℕ) : (poly a d).eval 1 = 1 := by simp [poly]

theorem binomial_irreducible (a d : ℕ) : Irreducible (poly a d) := by
  obtain ⟨deg,lc⟩ := poly_degrees a d
  have c : (poly a d).coeff 0 = -((a:ℤ)+1) := by
    simp [coeff_zero_eq_eval_zero,poly]
  have mag : (poly a d).leadingCoeff.natAbs=a+2 := by rw [lc]; rfl
  have small : ((poly a d).coeff 0).natAbs=a+1 := by rw [c,Int.natAbs_neg]; rfl
  apply irreducible_of_disk_gap _ (by omega) (by rw [poly_one]; exact isUnit_one)
      (by omega) (by omega)
  intro z hz
  change (cm (poly a d)).eval z=0 at hz
  have e : ((a:ℂ)+2)*z^(d+1)=(a:ℂ)+1 := by
    simpa [cm,poly,sub_eq_zero] using hz
  have norms := congrArg (fun z : ℂ => ‖z‖) e
  have e2 : ((a:ℝ)+2)*‖z‖^(d+1)=(a:ℝ)+1 := by
    have h2 : (a:ℂ)+2=((a+2:ℕ):ℂ) := by push_cast; ring
    have h1 : (a:ℂ)+1=((a+1:ℕ):ℂ) := by push_cast; ring
    change ‖((a:ℂ)+2)*z^(d+1)‖=‖(a:ℂ)+1‖ at norms
    rw [norm_mul,norm_pow,h2,h1,Complex.norm_natCast,Complex.norm_natCast] at norms
    simpa only [Nat.cast_add,Nat.cast_ofNat,Nat.cast_one] using norms
  by_contra! h
  have hp := one_le_pow₀ h (n:=d+1)
  nlinarith [mul_nonneg (by positivity : 0 ≤ (a:ℝ)+2) (sub_nonneg.mpr hp)]

private theorem binomial_shape (a d : ℕ) : BunyakovskyCondition (poly a d) := by
  obtain ⟨degree,lead⟩ := poly_degrees a d
  refine ⟨?_,binomial_irreducible a d,by rw [lead]; positivity⟩
  have nz : poly a d ≠ 0 := by intro h; simp [h] at degree
  rw [degree_eq_natDegree nz,degree]
  exact_mod_cast (Nat.succ_le_succ (Nat.zero_le d))

noncomputable def family (S : Finset (ℕ × ℕ)) : Finset ℤ[X] :=
  insert X (S.image (fun i => poly i.1 i.2))

private theorem shape (S : Finset (ℕ×ℕ)) (f : ℤ[X]) (hf : f∈family S) :
    BunyakovskyCondition f := by
  rcases Finset.mem_insert.mp hf with rfl | hf
  · exact ⟨(degree_X).ge,irreducible_X,by simp⟩
  · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact binomial_shape _ _

private theorem local_condition (S : Finset (ℕ×ℕ)) : SchinzelCondition (family S) := by
  intro p hp
  refine ⟨1,fun f hf => ?_⟩
  have eqone : f.eval (1:ℤ)=1 := by
    rcases Finset.mem_insert.mp hf with rfl | hf
    · simp
    · obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
      exact poly_one _ _
  rw [Nat.cast_one,eqone]
  exact_mod_cast (fun h => hp.ne_one (Nat.dvd_one.mp h) : ¬p∣1)

/-- Unconditionally, arbitrarily large prime bases make every value in the
two-parameter family congruent to one modulo any prescribed positive modulus. -/
theorem simultaneous_congruences (M L : ℕ) (hM : M ≠ 0) :
    ∃ p > L, p.Prime ∧ ∀ a d : ℕ, a*(p^d-1)+1 ≡ 1 [MOD M] := by
  obtain ⟨p,hp,hL,hm⟩ := Nat.exists_prime_gt_modEq_one L hM
  refine ⟨p,hL,hp,?_⟩
  intro a d
  have poweq : 1 ≡ p^d [MOD M] := by simpa using hm.symm.pow d
  have hd : M ∣ a*(p^d-1) := dvd_mul_of_dvd_right poweq.dvd' a
  simpa using (Nat.modEq_zero_iff_dvd.mpr hd).add_right 1

/-- Given Schinzel's hypothesis, the same arbitrarily large prime base works
for every coefficient and exponent in any prescribed finite family. -/
theorem simultaneous (hypothesis : type_of% @Schinzel.schinzel_conjecture)
    (S : Finset (ℕ×ℕ)) (L : ℕ) :
    ∃ p > L, p.Prime ∧ ∀ i∈S, ((i.1+2)*(p^(i.2+1)-1)+1).Prime := by
  have H := hypothesis (family S) (shape S) (local_condition S)
  obtain ⟨p,hp,hL⟩ := (Set.infinite_coe_iff.mp H).exists_gt (L+1)
  have prime := hp X (Finset.mem_insert_self _ _)
  have ph : p.Prime := by simpa using prime
  refine ⟨p,by omega,ph,?_⟩
  intro i hi
  have g := hp (poly i.1 i.2) (Finset.mem_insert_of_mem
    (Finset.mem_image.mpr ⟨i,hi,rfl⟩))
  have pos : 1 ≤ p^(i.2+1) := Nat.one_le_pow _ _ ph.pos
  have he : (poly i.1 i.2).eval (p:ℤ) = (((i.1+2)*(p^(i.2+1)-1)+1:ℕ):ℤ) := by
    simp [poly,Nat.cast_sub pos]; ring
  simpa only [he,Int.natAbs_natCast] using g

theorem project_conditional (hypothesis : type_of% @Schinzel.schinzel_conjecture) :
    type_of% @OMA.S_oeis_a283450.main := by
  intro n hn
  by_cases he : n=1
  · subst n; exact ⟨2,Nat.prime_two,by decide⟩
  obtain ⟨p,_,hp,hw⟩ := simultaneous hypothesis {(n-2,n-1)} 0
  have h := hw (n-2,n-1) (by simp)
  have h1 : n-2+2=n := by omega
  have h2 : n-1+1=n := by omega
  exact ⟨p,hp,by simpa only [h1,h2] using h⟩
end PrimePolynomialFamilies
