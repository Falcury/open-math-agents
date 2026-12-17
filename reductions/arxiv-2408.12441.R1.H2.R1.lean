import OMAReductions.R_arxiv_2408_12441_R1
import Mathlib

-- Reduction arxiv-2408.12441.R1.H2.R1 of step arxiv-2408.12441.R1.H2
-- Credit: @Falcury
-- The family and prime-value strategy follows A. Entin, arXiv:2408.12441, §3.2.
-- The prime-degree argument below requires only transitivity in the family.

namespace OMA.R_arxiv_2408_12441_R1_H2_R1
open NumberField OMA.S_arxiv_2408_12441 Matrix
open scoped NumberField
namespace OnePrime
variable {F L : Type} [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]
  [FiniteDimensional F L] [IsGalois F L] {n : ℕ}

/-- If the adjugate of a matrix vanishes modulo its nonzero determinant,
then the matrix has an integral inverse. -/
lemma unit_det {R : Type} [CommRing R] [IsDomain R]
    (M : Matrix (Fin n) (Fin n) R) (ne : M.det ≠ 0)
    (div : ∀ i j, M.det ∣ M.adjugate i j) : IsUnit M.det := by
  choose b hb using div
  let B : Matrix (Fin n) (Fin n) R := Matrix.of b
  have e : M.adjugate = M.det • B := Matrix.ext fun i j => hb i j
  have h := Matrix.mul_adjugate M
  rw [e,Matrix.mul_smul] at h
  have inv : M * B = 1 := by
    ext i j
    exact mul_left_cancel₀ ne (congrArg (fun A => A i j) h)
  have h1 : M.det * B.det = 1 := by rw [← Matrix.det_mul,inv,Matrix.det_one]
  exact ⟨⟨_,B.det,h1,(mul_comm _ _).trans h1⟩,rfl⟩

/-- If no single deletion removes all coincidences, every cofactor vanishes. -/
lemma missing_row {R : Type} [CommRing R] (r : Fin n → R)
    (bad : ¬ ∃ k, ∀ i j, i ≠ k → j ≠ k → r i = r j → i = j) :
    (vandermonde r).adjugate = 0 := by
  push Not at bad
  ext i j
  obtain ⟨a,b,ha,hb,e,ne⟩ := bad j
  rw [adjugate_apply]
  apply det_zero_of_row_eq ne
  simp [Matrix.updateRow_ne ha,Matrix.updateRow_ne hb,funext (fun k =>
    show vandermonde r a k = vandermonde r b k by simp [e])]

lemma map_vander {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (r : Fin n → R) :
    f.mapMatrix (vandermonde r) = vandermonde (f ∘ r) := by
  ext i j
  simp [vandermonde_apply]

lemma deletion {R S : Type} [CommRing R] [CommRing S] [IsDomain R] [Algebra R S]
    (r : Fin n → S) (M : Matrix (Fin n) (Fin n) R)
    (e : (algebraMap R S).mapMatrix M = (vandermonde r)ᵀ * (vandermonde r))
    (hne : M.det ≠ 0) (nu : ¬ IsUnit M.det)
    (P : Ideal S) [P.LiesOver (Ideal.span {M.det})] :
    ∃ k, ∀ i j, i ≠ k → j ≠ k → r i - r j ∈ P → i = j := by
  let f := Ideal.Quotient.mk P
  by_contra bad
  have v : (vandermonde (f ∘ r)).adjugate = 0 := by
    apply missing_row
    rintro ⟨k,h⟩
    exact bad ⟨k,fun i j a b t => h i j a b ((Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr t)⟩
  have z : f.mapMatrix ((algebraMap R S).mapMatrix M.adjugate) = 0 := by
    rw [RingHom.map_adjugate,e,adjugate_mul_distrib,map_mul,RingHom.map_adjugate,map_vander,v,zero_mul]
  apply nu
  apply unit_det M hne
  intro i j
  rw [← Ideal.mem_span_singleton,Ideal.mem_of_liesOver P (Ideal.span {M.det}),
    ← Ideal.Quotient.eq_zero_iff_mem]
  exact congrArg (fun A => A i j) z

lemma gram (r : Fin n → 𝓞 L) (ρ : Gal(L/F) →* Equiv.Perm (Fin n))
    (act : ∀ g i, r (ρ g i) = g • r i) :
    ∃ M : Matrix (Fin n) (Fin n) (𝓞 F),
      (algebraMap (𝓞 F) (𝓞 L)).mapMatrix M = (vandermonde r)ᵀ * (vandermonde r) := by
  have entry (i j : Fin n) : ∃ a : 𝓞 F, algebraMap (𝓞 F) (𝓞 L) a =
      ((vandermonde r)ᵀ * vandermonde r) i j := by
    apply Algebra.IsInvariant.isInvariant (G := Gal(L/F))
    intro g
    rw [vandermonde_transpose_mul_vandermonde,Finset.smul_sum]
    simp_rw [smul_pow',← act]
    exact Equiv.sum_comp (ρ g) (fun k => r k ^ (i.val + j.val))
  choose b hb using entry
  exact ⟨Matrix.of b,Matrix.ext fun i j => hb i j⟩

lemma ram_count (p : Ideal (𝓞 F)) [p.IsMaximal] (P : Ideal (𝓞 L)) [P.IsPrime]
    [P.LiesOver p] :
    Nat.card (P.inertia Gal(L/F)) = P.ramificationIdx (𝓞 F) := by
  rw [Ideal.card_inertia_eq_ramificationIdxIn p P,
    Ideal.ramificationIdxIn_eq_ramificationIdx p P Gal(L/F)]

lemma inertial_move (δ : 𝓞 F) (ne : δ ≠ 0) (m : (Ideal.span {δ}).IsMaximal)
    (u : 𝓞 L) (hu : algebraMap (𝓞 F) (𝓞 L) δ = u^2) :
    ∃ (P : Ideal (𝓞 L)), P.IsPrime ∧ P.LiesOver (Ideal.span {δ}) ∧
      ∃ g : Gal(L/F), g ≠ 1 ∧ g ∈ P.inertia Gal(L/F) := by
  let p := Ideal.span {δ}
  have z : p ≠ ⊥ := by simpa [p] using ne
  obtain ⟨P,hP,eq⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := 𝓞 L) p
    (by
      intro x hx
      have ex : x = 0 := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)
        ((RingHom.mem_ker.mp hx).trans (map_zero _).symm)
      rw [ex]; exact p.zero_mem)
  have ov : P.LiesOver p := ⟨eq.symm⟩
  have above : p.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := Ideal.map_le_iff_le_comap.mpr eq.ge
  have ram : P.ramificationIdx (𝓞 F) ≠ 1 := by
    rw [← Ideal.ramificationIdx'_eq_ramificationIdx p P z,Ideal.ramificationIdx'_ne_one_iff above]
    have v := above
    unfold p at v ⊢
    rw [Ideal.map_span,Set.image_singleton,hu,Ideal.span_singleton_le_iff_mem] at v ⊢
    exact Ideal.pow_mem_pow (hP.isPrime.mem_of_pow_mem 2 v) _
  refine ⟨P,hP.isPrime,ov,?_⟩
  by_contra! h
  apply ram
  rw [← ram_count p P,Nat.card_eq_one_iff_exists]
  exact ⟨1,fun g => Subtype.ext (by
    by_contra ne'
    exact h g.val ne' g.property)⟩

lemma one_swap (σ : Equiv.Perm (Fin n)) (ne : σ ≠ 1)
    (k : Fin n) (cond : ∀ i, i ≠ k → σ i ≠ k → σ i = i) : σ.IsSwap := by
  have move : σ k ≠ k := by
    intro h
    apply ne
    ext i : 1
    by_cases e : i = k
    · subst i; exact h
    exact cond i e (fun he => e (σ.injective (he.trans h.symm)))
  have twice : σ (σ k) = k := by
    by_contra h
    exact move (σ.injective (cond (σ k) move h))
  refine ⟨σ k,k,move,?_⟩
  ext i : 1
  rw [Equiv.swap_apply_def]
  split_ifs with h h'
  · subst i; exact twice
  · subst i; rfl
  exact cond i h' (fun e => h (σ.injective (e.trans twice.symm)))

lemma symmetric (r : Fin n → 𝓞 L) (ρ : Gal(L/F) →* Equiv.Perm (Fin n))
    (inj : Function.Injective ρ) (act : ∀ g i, r (ρ g i) = g • r i)
    (tr : ∀ i j, ∃ g, ρ g i = j) (hn : n.Prime)
    (M : Matrix (Fin n) (Fin n) (𝓞 F))
    (e : (algebraMap (𝓞 F) (𝓞 L)).mapMatrix M = (vandermonde r)ᵀ * (vandermonde r))
    (pr : Prime M.det) : Nonempty (Gal(L/F) ≃* Equiv.Perm (Fin n)) := by
  have m : (Ideal.span {M.det}).IsMaximal :=
    ((Ideal.span_singleton_prime pr.ne_zero).mpr pr).isMaximal (by simpa using pr.ne_zero)
  have he : algebraMap (𝓞 F) (𝓞 L) M.det = (vandermonde r).det^2 := by
    rw [RingHom.map_det,e,det_mul,det_transpose,sq]
  obtain ⟨P,hP,ov,g,ne,hg⟩ := inertial_move M.det pr.ne_zero m _ he
  obtain ⟨k,hk⟩ := deletion r M e pr.ne_zero pr.not_isUnit P
  have sw : (ρ g).IsSwap := by
    refine one_swap _ (fun h => ne (inj (h.trans (map_one ρ).symm))) k ?_
    intro i a b
    exact hk (ρ g i) i b a (by rw [act]; exact hg _)
  have trans : MulAction.IsPretransitive ρ.range (Fin n) := by
    constructor
    intro i j
    obtain ⟨h,hh⟩ := tr i j
    exact ⟨⟨ρ h,h, rfl⟩,hh⟩
  have prim : MulAction.IsPreprimitive ρ.range (Fin n) :=
    MulAction.IsPreprimitive.of_prime_card (by simpa using hn)
  have full : ρ.range = ⊤ :=
    Equiv.Perm.subgroup_eq_top_of_isPreprimitive_of_isSwap_mem prim _ sw ⟨g,rfl⟩
  exact ⟨MulEquiv.ofBijective ρ ⟨inj,MonoidHom.range_eq_top.mp full⟩⟩

lemma good_prime (r : Fin n → 𝓞 L) (ρ : Gal(L/F) →* Equiv.Perm (Fin n))
    (inj : Function.Injective ρ) (act : ∀ g i, r (ρ g i) = g • r i)
    (δ : 𝓞 F) (e : algebraMap (𝓞 F) (𝓞 L) δ = (vandermonde r).det^2)
    (p : Ideal (𝓞 F)) [p.IsMaximal] (h : δ ∉ p) : Algebra.IsUnramifiedIn (𝓞 L) p := by
  rw [Algebra.isUnramifiedIn_iff_forall_ramificationIdx_eq_one]
  intro P hp ov
  let f := Ideal.Quotient.mk P
  have iv : Function.Injective (f ∘ r) := by
    apply det_vandermonde_ne_zero_iff.mp
    intro hz
    apply h
    rw [Ideal.mem_of_liesOver P p,e,← Ideal.Quotient.eq_zero_iff_mem]
    rw [← map_vander,← RingHom.map_det] at hz
    exact (map_pow f _ _).trans (by rw [hz]; simp)
  rw [← ram_count p P,Nat.card_eq_one_iff_exists]
  refine ⟨1,fun g => Subtype.ext (inj ?_)⟩
  change ρ g.val = ρ 1
  rw [map_one]
  apply Equiv.ext
  intro i
  apply iv
  change f (r (ρ g.val i)) = f (r i)
  rw [act]
  exact (Ideal.Quotient.mk_eq_mk_iff_sub_mem _ _).mpr (g.property _)

lemma support (r : Fin n → 𝓞 L) (ρ : Gal(L/F) →* Equiv.Perm (Fin n))
    (inj : Function.Injective ρ) (act : ∀ g i, r (ρ g i) = g • r i)
    (δ : 𝓞 F) (e : algebraMap (𝓞 F) (𝓞 L) δ = (vandermonde r).det^2)
    (pr : Prime δ) (real : ∀ w : InfinitePlace F, w.IsUnramifiedIn L) :
    (ramifiedPlaces F L).Subsingleton := by
  have m : (Ideal.span {δ}).IsMaximal :=
    ((Ideal.span_singleton_prime pr.ne_zero).mpr pr).isMaximal (by simpa using pr.ne_zero)
  have only (p : IsDedekindDomain.HeightOneSpectrum (𝓞 F))
      (h : ¬ Algebra.IsUnramifiedIn (𝓞 L) p.asIdeal) : Ideal.span {δ} = p.asIdeal := by
    apply m.eq_of_le (Ideal.IsPrime.ne_top inferInstance)
    rw [Ideal.span_singleton_le_iff_mem]
    by_contra hn
    exact h (good_prime r ρ inj act δ e p.asIdeal hn)
  rintro (p|w) h (q|v) k
  · exact congrArg Sum.inl (IsDedekindDomain.HeightOneSpectrum.ext ((only p h).symm.trans (only q k)))
  · exact (k (real v)).elim
  · exact (h (real w)).elim
  · exact (h (real w)).elim

lemma agree {E : Type} [CommRing E] (r : Fin n → 𝓞 L)
    (gen : Algebra.adjoin F (Set.range fun i => (r i : L)) = ⊤)
    (a b : L →+* E)
    (base : ∀ x : F, a (algebraMap F L x) = b (algebraMap F L x))
    (roots : ∀ i, a (r i) = b (r i)) : a = b := by
  apply RingHom.ext
  intro x
  have hx : x ∈ Algebra.adjoin F (Set.range fun i => (r i : L)) := by rw [gen]; trivial
  apply Algebra.adjoin_induction (p := fun y _ => a y = b y) _ base _ _ hx
  · rintro _ ⟨i,rfl⟩; exact roots i
  · intro y z _ _ hy hz; rw [map_add,map_add,hy,hz]
  · intro y z _ _ hy hz; rw [map_mul,map_mul,hy,hz]

lemma at_infinity (r : Fin n → 𝓞 L)
    (gen : Algebra.adjoin F (Set.range fun i => (r i : L)) = ⊤)
    (real : ∀ φ : L →+* ℂ, ComplexEmbedding.IsReal (φ.comp (algebraMap F L)) →
      ∀ i, ComplexEmbedding.conjugate φ (r i) = φ (r i)) :
    ∀ w : InfinitePlace F, w.IsUnramifiedIn L := by
  intro w v hw
  rw [InfinitePlace.isUnramified_iff]
  rcases InfinitePlace.isReal_or_isComplex (v.comap (algebraMap F L)) with h|h
  · left
    rw [← InfinitePlace.mk_embedding v,InfinitePlace.comap_mk,InfinitePlace.isReal_mk_iff] at h
    rw [InfinitePlace.isReal_iff,ComplexEmbedding.isReal_iff]
    apply agree r gen _ _ _ (real v.embedding h)
    rw [ComplexEmbedding.isReal_iff,← ComplexEmbedding.conjugate_comp] at h
    exact fun x => DFunLike.congr_fun h x
  exact Or.inr h

lemma permute (r : Fin n → 𝓞 L) (inj : Function.Injective r)
    (gen : Algebra.adjoin F (Set.range fun i => (r i : L)) = ⊤)
    (stable : ∀ g : Gal(L/F), ∀ i, ∃ j, r j = g • r i)
    (orbit : ∀ i j, ∃ g : Gal(L/F), g • r i = r j) :
    ∃ ρ : Gal(L/F) →* Equiv.Perm (Fin n), Function.Injective ρ ∧
      (∀ g i, r (ρ g i) = g • r i) ∧ (∀ i j, ∃ g, ρ g i = j) := by
  choose t ht using stable
  let ρ : Gal(L/F) →* Equiv.Perm (Fin n) := {
    toFun := fun g => {
      toFun := t g
      invFun := t g⁻¹
      left_inv := fun i => inj (by rw [ht,ht,inv_smul_smul])
      right_inv := fun i => inj (by rw [ht,ht,smul_inv_smul]) }
    map_one' := Equiv.ext fun i => inj (show r (t 1 i) = r i by rw [ht,one_smul])
    map_mul' := fun g h => Equiv.ext fun i => inj (show r (t (g*h) i) = r (t g (t h i)) by
      rw [ht,ht,ht,mul_smul]) }
  have act (g i) : r (ρ g i) = g • r i := ht g i
  refine ⟨ρ,?_,act,?_⟩
  · intro g h eq
    have e : g.toRingHom = h.toRingHom := by
      apply agree r gen
      · intro x; exact (g.commutes x).trans (h.commutes x).symm
      intro i
      have a : g • r i = h • r i := by rw [← act,← act,eq]
      exact congrArg (fun x : 𝓞 L => (x : L)) a
    exact AlgEquiv.ext (fun x => DFunLike.congr_fun e x)
  intro i j
  obtain ⟨g,hg⟩ := orbit i j
  exact ⟨g,inj ((act g i).trans hg)⟩

/-- A prime norm condition alone forces a transposition. In prime degree,
the resulting Galois group and the ramification support are determined. -/
theorem prime_norm (hn : n.Prime) (r : Fin n → 𝓞 L)
    (gen : Algebra.adjoin F (Set.range fun i => (r i : L)) = ⊤)
    (stable : ∀ g : Gal(L/F), ∀ i, ∃ j, r j = g • r i)
    (orbit : ∀ i j, ∃ g : Gal(L/F), g • r i = r j)
    (real : ∀ φ : L →+* ℂ, ComplexEmbedding.IsReal (φ.comp (algebraMap F L)) →
      ∀ i, ComplexEmbedding.conjugate φ (r i) = φ (r i))
    (δ : 𝓞 F) (e : algebraMap (𝓞 F) (𝓞 L) δ = (vandermonde r).det^2)
    (norm : Nat.Prime (Ideal.absNorm (Ideal.span {δ}))) :
    Nonempty (Gal(L/F) ≃* Equiv.Perm (Fin n)) ∧ (ramifiedPlaces F L).Subsingleton := by
  have ne : δ ≠ 0 := by
    intro hz
    exact norm.ne_zero (by simp [hz])
  have pr : Prime δ := Ideal.prime_of_irreducible_absNorm_span ne
    (Nat.irreducible_iff_prime.mpr (Nat.prime_iff.mp norm))
  have f := FaithfulSMul.algebraMap_injective (𝓞 F) (𝓞 L)
  have ir : Function.Injective r := by
    apply det_vandermonde_ne_zero_iff.mp
    intro hz
    exact ne (f (by rw [e,hz]; simp))
  obtain ⟨ρ,inj,act,tr⟩ := permute r ir gen stable orbit
  obtain ⟨M,eq⟩ := gram r ρ act
  have md : M.det = δ := f (by rw [RingHom.map_det,eq,det_mul,det_transpose,e,sq])
  exact ⟨symmetric r ρ inj act tr hn M eq (md.symm ▸ pr),
    support r ρ inj act δ e pr (at_infinity r gen real)⟩

open Polynomial

lemma no_fixed_divisor (P : ℤ[X]) (irr : Irreducible P) (pos : 0 < P.natDegree)
    (small : ∀ p : ℕ, Nat.Prime p → p ≤ P.natDegree → ∃ t : ℕ, ¬ (p:ℤ) ∣ P.eval (t:ℤ)) :
    ∀ p : ℕ, Nat.Prime p → ∃ t : ℕ, ¬ (p:ℤ) ∣ P.eval (t:ℤ) := by
  intro p hp
  rcases le_or_gt p P.natDegree with le|gt
  · exact small p hp le
  let _ : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom (ZMod p)
  by_contra! h
  have vanish (x : ZMod p) : (P.map f).eval x = 0 := by
    have e : f (x.val : ℤ) = x := by simp [f]
    conv_lhs => arg 1; rw [← e]
    rw [Polynomial.eval_map_apply]
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (h x.val)
  have z : P.map f = 0 :=
    Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ Function.injective_id
      vanish (by rw [ZMod.card]; exact natDegree_map_le.trans_lt gt)
  have u : IsUnit (p:ℤ) := by
    apply isPrimitive_iff_isUnit_of_C_dvd.mp (irr.isPrimitive pos.ne')
    rw [C_dvd_iff_dvd_coeff]
    intro i
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    change f (P.coeff i) = 0
    rw [← coeff_map,z,coeff_zero]
  have lt := hp.one_lt
  rw [Int.isUnit_iff] at u
  omega

end OnePrime

open Polynomial

/-- Single-polynomial prime values, restricted to even degree with square
leading coefficient. Absolute values make the sign convention immaterial. -/
def H1 : Prop :=
  ∀ P : ℤ[X], Irreducible P → 0 < P.natDegree → Even P.natDegree →
    IsSquare P.leadingCoeff →
    (∀ p : ℕ, Nat.Prime p → ∃ t : ℕ, ¬ (p:ℤ) ∣ P.eval (t:ℤ)) →
    ∀ T : ℕ, ∃ t ≥ T, Nat.Prime (P.eval (t:ℤ)).natAbs

/-- An arithmetic progression of specializations, with a transitive orbit
of integral generators and real roots over each real embedding. The norm
polynomial has only finitely many local tests. No prime value is required. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (N : ℕ),
    ∃ n ≥ N, Nat.Prime n ∧ ∃ P : ℤ[X], Irreducible P ∧ 0 < P.natDegree ∧
      Even P.natDegree ∧ IsSquare P.leadingCoeff ∧
      (∀ p : ℕ, Nat.Prime p → p ≤ P.natDegree → ∃ t : ℕ, ¬ (p:ℤ) ∣ P.eval (t:ℤ)) ∧
      ∃ T : ℕ, ∀ t ≥ T, ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
        (_ : FiniteDimensional F L) (_ : IsGalois F L) (r : Fin n → 𝓞 L) (δ : 𝓞 F),
        Algebra.adjoin F (Set.range fun i => (r i : L)) = ⊤ ∧
        (∀ g : Gal(L/F), ∀ i, ∃ j, r j = g • r i) ∧
        (∀ i j, ∃ g : Gal(L/F), g • r i = r j) ∧
        (∀ φ : L →+* ℂ, ComplexEmbedding.IsReal (φ.comp (algebraMap F L)) →
          ∀ i, ComplexEmbedding.conjugate φ (r i) = φ (r i)) ∧
        algebraMap (𝓞 F) (𝓞 L) δ = (vandermonde r).det^2 ∧
        Ideal.absNorm (Ideal.span {δ}) = (P.eval (t:ℤ)).natAbs

theorem main : H1 → H2 → OMA.R_arxiv_2408_12441_R1.H2 := by
  intro primes family F fld nf N
  obtain ⟨n,large,hn,P,irr,pos,ev,sq,small,T,atT⟩ := family F N
  obtain ⟨t,ht,prime⟩ := primes P irr pos ev sq (OnePrime.no_fixed_divisor P irr pos small) T
  obtain ⟨L,lf,ln,alg,dim,gal,r,δ,gen,stable,orbit,real,e,norm⟩ := atT t ht
  rw [← norm] at prime
  exact ⟨n,large,L,lf,ln,alg,dim,gal,OnePrime.prime_norm hn r gen stable orbit real δ e prime⟩

end OMA.R_arxiv_2408_12441_R1_H2_R1
