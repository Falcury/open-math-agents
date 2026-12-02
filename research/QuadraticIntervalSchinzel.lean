import Mathlib
import FormalConjectures.Wikipedia.Schinzel
import OMAStatements.S_mo_388795

/-!
# Schinzel's hypothesis H and the quadratic interval conjecture

For `value n = (n² - n + 4)/2`, the twelve progressions found by sieving the
width-50 window each admit fifteen distinct prime values under Schinzel's
hypothesis. The kernel checks all small-prime conditions. For primes greater
than 30, the proof uses the root bound for a degree-30 polynomial over a field.
The conjecture is passed as a hypothesis, so no unproved assertion is used.

The twelve residue classes also appear in @artificialkral's independent
width-50 reduction on the Left to Solve desk for mo-388795.R2.H1.
-/

namespace QuadraticIntervals
open Polynomial

def value (n : ℕ) := (n^2-n+4)/2

theorem twice_value (n : ℕ) : 2*value n + n = n^2+4 := by
  have hsq : n ≤ n^2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
  have hd : 2 ∣ n^2-n := by simpa [Nat.mul_sub_left_distrib, pow_two] using Nat.two_dvd_mul_sub_one n
  have ha : 2 ∣ n^2-n+4 := dvd_add hd (by decide)
  have he := Nat.mul_div_cancel' ha
  dsimp [value]; omega

private noncomputable def numerator (q j : ℕ) : (ZMod q)[X] :=
  X^2 + (C (2*(j : ZMod q)-1)*X + C ((j : ZMod q)^2-j+4))

private theorem degree_two (q j : ℕ) [Fact q.Prime] : (numerator q j).natDegree = 2 := by
  unfold numerator
  compute_degree!

/-- Fifteen quadratic polynomials cannot cover a field of more than thirty elements by their roots. -/
private theorem good_residue (J : Finset ℕ) (hJ : J.card ≤ 15) (q : ℕ) (hp : q.Prime)
    (hq : 30 < q) : ∃ x : ZMod q, ∀ j ∈ J, (x+j)^2 - (x+j) + 4 ≠ 0 := by
  let : Fact q.Prime := ⟨hp⟩
  let P := ∏ j ∈ J, numerator q j
  have hfac (j : ℕ) : numerator q j ≠ 0 := by
    intro hz
    have := degree_two q j
    simp [hz] at this
  have hP : P ≠ 0 := Finset.prod_ne_zero_iff.mpr fun j _ => hfac j
  have hdeg : P.natDegree ≤ 30 := by
    calc P.natDegree ≤ ∑ j ∈ J, (numerator q j).natDegree := Polynomial.natDegree_prod_le J _
         _ = J.card * 2 := by simp [degree_two]
         _ ≤ 30 := by omega
  obtain ⟨x,hx⟩ := P.exists_eval_ne_zero_of_natDegree_lt_card hP (by
    rw [Cardinal.mk_fintype, ZMod.card, Nat.cast_lt]; omega)
  refine ⟨x, fun j hj hzero => hx ?_⟩
  rw [show P = ∏ j ∈ J, numerator q j from rfl, Polynomial.eval_prod]
  apply Finset.prod_eq_zero hj
  simpa [numerator] using (show x^2 + ((2*(j : ZMod q)-1)*x + ((j : ZMod q)^2-j+4)) = 0 by
    linear_combination hzero)

/-- In a progression coprime to q, the same finite-field argument supplies an integral witness. -/
theorem admissible_large (J : Finset ℕ) (hJ : J.card ≤ 15) (r q : ℕ) (hp : q.Prime)
    (hq : 30 < q) : ∃ t : ℕ, ∀ j ∈ J, ¬ q ∣ value (r+445740*t+j) := by
  let : Fact q.Prime := ⟨hp⟩
  have hm : (445740 : ZMod q) ≠ 0 := by
    change ((445740 : ℕ) : ZMod q) ≠ 0
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro hd
    have hmem : q ∈ (445740 : ℕ).primeFactors := Nat.mem_primeFactors.mpr ⟨hp,hd,by decide⟩
    have he : (445740 : ℕ).primeFactors = {2,3,5,17,19,23} := by decide +kernel
    rw [he] at hmem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
    omega
  obtain ⟨x,hx⟩ := good_residue J hJ q hp hq
  let u := (x-(r : ZMod q))/445740
  refine ⟨u.val, fun j hj hd => hx j hj ?_⟩
  have hu : (r : ZMod q) + 445740*u = x := by dsimp [u]; field_simp; ring
  let n := r+445740*u.val+j
  have hn : (n : ZMod q) = x+j := by dsimp [n]; push_cast; rw [ZMod.natCast_zmod_val,hu]
  have hv : (value n : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have he := congrArg (fun z : ℕ => (z : ZMod q)) (twice_value n)
  push_cast at he
  rw [hv,hn] at he
  linear_combination -he


def offsets366 : List ℕ := [0,1,4,9,13,16,21,24,25,28,33,36,40,45,49]
def offsets606 : List ℕ := [0,4,9,13,16,21,24,25,28,33,36,40,45,48,49]

def families : List (ℕ × List ℕ) :=
  ([26886,40146,201306,214566,298206,388986] : List ℕ).map (fun r => (r,offsets366)) ++
  ([56706,147486,231126,244386,405546,418806] : List ℕ).map (fun r => (r,offsets606))

private theorem small_primes : ∀ F ∈ families, ∀ q : Fin 31, q.val.Prime →
    ∃ t : Fin 31, ∀ j ∈ F.2, ¬ q.val ∣ value (F.1+445740*t.val+j) := by decide +kernel

private theorem size_and_content : ∀ F ∈ families, F.2.toFinset.card = 15 ∧
    ∀ j ∈ F.2, (value (F.1+j)).Coprime 99342073800 := by decide +kernel

/-- The integer polynomial taking `t` to the original value at position `445740*t+b`. -/
noncomputable def poly (b : ℕ) : ℤ[X] := C 99342073800*X^2 +
  C (222870*(2*(b : ℤ)-1))*X + C (value b : ℤ)

theorem eval_poly (b t : ℕ) : (poly b).eval (t : ℤ) = (value (445740*t+b) : ℤ) := by
  have h₁ := twice_value b
  have h₂ := twice_value (445740*t+b)
  zify at h₁ h₂
  simp [poly]
  nlinarith

noncomputable def polys (F : ℕ × List ℕ) : Finset ℤ[X] := F.2.toFinset.image fun j => poly (F.1+j)

theorem local_conditions {F : ℕ × List ℕ} (hF : F ∈ families) : SchinzelCondition (polys F) := by
  intro q hq
  obtain ⟨t,ht⟩ : ∃ t : ℕ, ∀ j ∈ F.2, ¬ q ∣ value (F.1+445740*t+j) := by
    by_cases h : q < 31
    · obtain ⟨t,ht⟩ := small_primes F hF ⟨q,h⟩ hq
      exact ⟨t.val,ht⟩
    · obtain ⟨t,ht⟩ := admissible_large F.2.toFinset (le_of_eq (size_and_content F hF).1) F.1 q hq (by omega)
      exact ⟨t, fun j hj => ht j (List.mem_toFinset.mpr hj)⟩
  refine ⟨t, ?_⟩
  intro f hf
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hf
  rw [eval_poly]
  exact_mod_cast (show ¬ q ∣ value (445740*t+(F.1+j)) by simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using ht j (List.mem_toFinset.mp hj))

private theorem poly_primitive (b : ℕ) (h : (value b).Coprime 99342073800) : (poly b).IsPrimitive := by
  have hc : IsCoprime (value b : ℤ) 99342073800 := Int.isCoprime_iff_nat_coprime.mpr h
  intro d hd
  apply hc.isUnit_of_dvd'
  · have hh := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 0
    simpa [poly] using hh
  · have hh := (Polynomial.C_dvd_iff_dvd_coeff _ _).mp hd 2
    simpa [poly,Polynomial.coeff_C_mul,Polynomial.coeff_one] using hh

private theorem polynomial_shape (b : ℕ) (h : (value b).Coprime 99342073800) :
    BunyakovskyCondition (poly b) := by
  have hd : (poly b).natDegree = 2 := by unfold poly; compute_degree!
  have hl : (poly b).leadingCoeff = 99342073800 := by
    rw [Polynomial.leadingCoeff,hd]
    simp [poly,Polynomial.coeff_one]
  refine ⟨?_,?_,by rw [hl]; norm_num⟩
  · rw [Polynomial.degree_eq_natDegree (by intro hz; simp [hz] at hd), hd]; decide
  · rw [Polynomial.IsPrimitive.Int.irreducible_iff_irreducible_map_cast (poly_primitive b h)]
    let g := (poly b).map (Int.castRingHom ℚ)
    have deg : g.natDegree = 2 := by
      exact (Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℚ) Int.cast_injective _).trans hd
    apply (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (show 2 ≤ g.natDegree by omega) (by omega)).2
    apply Multiset.eq_zero_of_forall_notMem
    intro x hx
    have g0 : g ≠ 0 := by intro hz; simp [hz] at deg
    have hr := (Polynomial.mem_roots g0).mp hx
    change g.eval x = 0 at hr
    simp [g,poly] at hr
    have he := twice_value b
    have he' : (2 : ℚ)*(value b : ℕ) + (b : ℕ) = (b : ℚ)^2 + 4 := by exact_mod_cast he
    nlinarith [sq_nonneg (891480*x + 2*(b : ℚ) - 1)]

theorem bunyakovsky_conditions {F : ℕ × List ℕ} (hF : F ∈ families) :
    ∀ f ∈ polys F, BunyakovskyCondition f := by
  intro f hf
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hf
  exact polynomial_shape _ ((size_and_content F hF).2 j (List.mem_toFinset.mp hj))


private theorem offsets_lt : ∀ F ∈ families, ∀ j ∈ F.2, j < 50 := by decide +kernel

/-- Assuming Schinzel's hypothesis, each of the twelve progressions produces infinitely many
counterexamples to the proposed width-50 bound. The hypothesis is an explicit argument. -/
theorem infinitely_many_windows (hypothesis : type_of% @Schinzel.schinzel_conjecture)
    {F : ℕ × List ℕ} (hF : F ∈ families) : Set.Infinite {t : ℕ |
      15 ≤ OMA.S_mo_388795.C (F.1+445740*t) (F.1+445740*t+49)} := by
  have h := hypothesis (polys F) (bunyakovsky_conditions hF) (local_conditions hF)
  apply (Set.infinite_coe_iff.mp h).mono
  intro t ht
  change ∀ f ∈ polys F, (f.eval (t : ℤ)).natAbs.Prime at ht
  let a := F.1+445740*t
  change 15 ≤ OMA.S_mo_388795.C a (a+49)
  rw [← (size_and_content F hF).1]
  apply Finset.card_le_card_of_injOn (fun j => a+j)
  · intro j hj
    have hj' := List.mem_toFinset.mp hj
    have hlt := offsets_lt F hF j hj'
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_Icc.mpr ⟨show a ≤ a+j by omega, show a+j ≤ a+49 by omega⟩,?_⟩
    have hp := ht (poly (F.1+j)) (Finset.mem_image.mpr ⟨j,hj,rfl⟩)
    rw [eval_poly,Int.natAbs_natCast] at hp
    change (value (F.1+445740*t+j)).Prime
    simpa [Nat.add_comm,Nat.add_left_comm,Nat.add_assoc] using hp
  · intro i _ j _ he
    exact Nat.add_left_cancel he

/-- The MathOverflow conjecture and Schinzel's hypothesis H cannot both hold. -/
theorem incompatible (hypothesis : type_of% @Schinzel.schinzel_conjecture) :
    ¬ (type_of% @OMA.S_mo_388795.main) := by
  intro universal
  have hmem : (26886,offsets366) ∈ families := by decide +kernel
  obtain ⟨t,ht⟩ := (infinitely_many_windows hypothesis hmem).nonempty
  change 15 ≤ OMA.S_mo_388795.C (26886+445740*t) (26886+445740*t+49) at ht
  let a := 26886+445740*t
  have bound := universal a (a+49) (by dsimp [a]; omega) (by omega)
  have width : a+49-a+1 = 50 := by omega
  have initial : OMA.S_mo_388795.C 1 50 = 14 := by decide +kernel
  rw [width,initial] at bound
  change 15 ≤ OMA.S_mo_388795.C a (a+49) at ht
  omega

end QuadraticIntervals
