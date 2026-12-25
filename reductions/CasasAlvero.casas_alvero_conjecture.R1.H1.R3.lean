import OMAReductions.R_CasasAlvero_casas_alvero_conjecture_R1
import Mathlib

-- Reduction CasasAlvero.casas_alvero_conjecture.R1.H1.R3 of step CasasAlvero.casas_alvero_conjecture.R1.H1
-- Credit: @Falcury

namespace OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R3

/-
For every prime p, the support T below the leading degree has to
contain a nonempty subset U of indices with nonzero binomial residues.
If U has one element its binomial residue must be 1. If U has two
elements a specific integer determinant must vanish modulo p for
every pair of compatible exponents, e.g. (n-m,n-l) divided by
their gcd, and a degenerate binomial difference forces residue 1.
These tests can be run on T before looking for any characteristic
zero coefficients, with no bound on degree or number of terms.
Any two lower indices share a binomial prime, so at least three
are needed. The first residual problem has exactly three.
-/

open Polynomial CasasAlvero
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c89e022f396be9d0ba248a86df11574fa167be25/proofs/CasasAlvero.casas_alvero_conjecture.R2.H2.R2.H2.lean (via LTS Wiki)
private lemma exists_valuationSubring_charP {L : Type*} [Field L] [CharZero L] {p : ℕ}
    (hp : p.Prime) : ∃ V : ValuationSubring L, CharP (IsLocalRing.ResidueField V) p := by
  let : Fact p.Prime := ⟨hp⟩
  let f := Int.castRingHom L
  let A := f.range
  let e : ℤ ≃+* A := RingEquiv.ofBijective f.rangeRestrict
    ⟨fun _ _ h => Int.cast_injective (congrArg Subtype.val h), f.rangeRestrict_surjective⟩
  let g : A →+* ZMod p := (Int.castRingHom (ZMod p)).comp e.symm.toRingHom
  have hpker : (p : A) ∈ RingHom.ker g := by
    rw [RingHom.mem_ker, map_natCast, CharP.cast_eq_zero]
  obtain ⟨V, _, hV⟩ := Ideal.image_subset_nonunits_valuationSubring (RingHom.ker g)
    (RingHom.ker_ne_top g)
  refine ⟨V, (CharP.charP_iff_prime_eq_zero hp).2 ?_⟩
  rw [← map_natCast (IsLocalRing.residue V), IsLocalRing.residue_eq_zero_iff,
    ← V.coe_mem_nonunits_iff]
  exact hV ⟨(p : A), hpker, by simp⟩

private lemma taylor_linear_factor {A : Type*} [CommRing A] (x y : A) :
    taylor x (X - C y) = X + C (x - y) := by
  rw [taylor_apply, sub_comp, X_comp, C_comp, map_sub, add_sub_assoc]

/-- Translating the product at a point in the changed coordinates scales each Taylor
coefficient by the corresponding power of the scale factor. -/
private lemma taylor_affine_product {A L : Type*} [CommRing A] [Field L]
    (f : A →+* L) (s : Multiset A) (a c : L) (x : A) :
    taylor (f x * c + a) (s.map (fun y => X - C (f y * c + a))).prod =
      ((taylor x (s.map (X - C ·)).prod).map f).scaleRoots c := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons y s ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, taylor_mul, Polynomial.map_mul,
      mul_scaleRoots_of_noZeroDivisors, ← ih, taylor_linear_factor, Polynomial.map_add,
      map_X, map_C, X_add_C_scaleRoots]
    rw [map_sub f, show f x * c + a - (f y * c + a) = (f x - f y) * c by ring]

lemma keep_support {L : Type} [Field L] [CharZero L] (P : L[X])
    (hP : P.Monic) (hsplits : P.Splits) (ha : (0:L) ∈ P.roots)
    (hdiff : ∃ b ∈ P.roots, b ≠ 0) (hca : HasCasasAlveroPropᵣ P)
    (p : ℕ) (hp : p.Prime) :
    ∃ (F : Type) (_ : Field F) (_ : CharP F p) (Q : F[X]),
      Q.Monic ∧ Q.natDegree = P.natDegree ∧ Q.IsRoot 0 ∧ Q.IsRoot 1 ∧
        HasCasasAlveroPropᵣ Q ∧ Q.support ⊆ P.support := by
  classical
  let a : L := 0
  have hcard : P.roots.card = P.natDegree := hsplits.natDegree_eq_card_roots.symm
  have hprod : P = (P.roots.map (X - C ·)).prod := by
    simpa only [Multiset.map_id'] using hsplits.eq_prod_roots_of_monic hP
  obtain ⟨V, hchar⟩ := exists_valuationSubring_charP (L := L) hp
  -- As in `CasasAlvero.casas_alvero.prime_power`, use a root difference of maximal
  -- valuation to make the normalized roots integral.
  obtain ⟨b, hb, hmax⟩ := P.roots.toFinset.exists_max_image (fun r => V.valuation (r - a))
    ⟨a, Multiset.mem_toFinset.mpr ha⟩
  let c := b - a
  have hintegral (r : {r // r ∈ P.roots}) : ∃ u : V, (u : L) * c = (r : L) - a :=
    (V.valuation_le_iff _ _).mp (hmax r.1 (Multiset.mem_toFinset.mpr r.2))
  have hc : c ≠ 0 := by
    intro hzero
    have hall (r : L) (hr : r ∈ P.roots) : r = a := by
      obtain ⟨u, hu⟩ := hintegral ⟨r, hr⟩
      rw [hzero, mul_zero] at hu
      exact sub_eq_zero.mp hu.symm
    obtain ⟨b,hb,ne⟩ := hdiff
    exact ne (hall b hb)
  let normalize (r : {r // r ∈ P.roots}) : V := (hintegral r).choose
  have hnormalize (r : {r // r ∈ P.roots}) : (normalize r : L) * c + a = r := by
    rw [(hintegral r).choose_spec, sub_add_cancel]
  let rootsV := P.roots.attach.map normalize
  have hrecover : (rootsV.map fun y => X - C (V.subtype y * c + a)).prod = P := by
    simp only [rootsV, Multiset.map_map]
    calc
      _ = (P.roots.attach.map fun r : {r // r ∈ P.roots} => X - C r.1).prod := by
        apply congrArg Multiset.prod
        exact Multiset.map_congr rfl fun r _ => congrArg (fun z => X - C z) (hnormalize r)
      _ = P := by rw [Multiset.attach_map_val' P.roots (X - C ·), ← hprod]
  let T : V[X] := (rootsV.map (X - C ·)).prod
  let π := IsLocalRing.residue V
  let Q := T.map π
  have hT : T.Monic := monic_multiset_prod_of_monic _ _ fun r _ => monic_X_sub_C r
  have hdeg : Q.natDegree = P.natDegree := by
    change (T.map π).natDegree = P.natDegree
    rw [hT.natDegree_map]
    change (rootsV.map (X - C ·)).prod.natDegree = P.natDegree
    rw [natDegree_multiset_prod_X_sub_C_eq_card]
    simp only [rootsV, Multiset.card_map, Multiset.card_attach, hcard]
  have hcoeff (x : V) (i : ℕ) (hz : (P.taylor ((x : L) * c + a)).coeff i = 0) :
      (Q.taylor (π x)).coeff i = 0 := by
    have he := taylor_affine_product V.subtype rootsV a c x
    rw [hrecover] at he
    change P.taylor ((x : L) * c + a) = ((T.taylor x).map V.subtype).scaleRoots c at he
    have h := congrArg (fun f : L[X] => f.coeff i) he
    rw [hz, coeff_scaleRoots, coeff_map] at h
    have hzero : (T.taylor x).coeff i = 0 := by
      apply V.subtype_injective
      rw [map_zero]
      exact (mul_eq_zero.mp h.symm).resolve_right (pow_ne_zero _ hc)
    change ((T.map π).taylor (π x)).coeff i = 0
    rw [← map_taylor, coeff_map, hzero, map_zero]
  refine ⟨IsLocalRing.ResidueField V, inferInstance, hchar, Q, hT.map π, hdeg, ?_, ?_, ?_, ?_⟩
  · rw [IsRoot.def, ← taylor_coeff_zero]
    simpa only [map_zero] using hcoeff 0 0 (by
      simpa [a,taylor_coeff_zero,IsRoot.def,coeff_zero_eq_eval_zero] using (mem_roots hP.ne_zero).mp ha)
  · rw [IsRoot.def, ← taylor_coeff_zero]
    simpa only [map_one] using hcoeff 1 0 (by
      simpa [a,taylor_coeff_zero, c, IsRoot.def] using
        (mem_roots hP.ne_zero).mp (Multiset.mem_toFinset.mp hb))
  · intro i hi
    rw [hdeg] at hi
    obtain ⟨r, hr, hri⟩ := hca i hi
    let r' : {r // r ∈ P.roots} := ⟨r, (mem_roots hP.ne_zero).mpr hr⟩
    refine ⟨π (normalize r'), ?_, ?_⟩
    · rw [IsRoot.def, ← taylor_coeff_zero]
      exact hcoeff (normalize r') 0 (by rw [hnormalize r', taylor_coeff_zero]; exact hr)
    · rw [IsRoot.def, ← taylor_coeff]
      exact hcoeff (normalize r') i (by rw [hnormalize r', taylor_coeff]; exact hri)
  · intro j hj
    apply mem_support_iff.mpr
    intro hz
    have hc' := hcoeff 0 j (by simpa [a] using hz)
    exact (mem_support_iff.mp hj) (by simpa using hc')

lemma binomial_support {F : Type} [Field F] (Q : F[X]) (h : HasCasasAlveroPropᵣ Q)
    (i : ℕ) (hi : (Q.natDegree.choose i : F) = 0) : Q.coeff i = 0 := by
  suffices aux : ∀ b j : ℕ, b = Q.natDegree - j →
      (Q.natDegree.choose j : F) = 0 → Q.coeff j = 0 from aux _ i rfl hi
  intro b
  induction b using Nat.strong_induction_on with
  | _ b ih =>
    intro j hb hj
    rcases lt_trichotomy j Q.natDegree with lt | eq | gt
    · have const : Q.hasseDeriv j = C (Q.coeff j) := by
        ext t
        rw [hasseDeriv_coeff,coeff_C]
        by_cases ht : t = 0
        · subst t; simp
        rw [if_neg ht]
        by_cases hl : Q.natDegree < t+j
        · rw [coeff_eq_zero_of_natDegree_lt hl,mul_zero]
        have choose := congrArg (fun a : ℕ => (a:F)) (Nat.choose_mul
          (n:=Q.natDegree) (k:=t+j) (s:=j) (by omega))
        simp only [Nat.cast_mul,hj,zero_mul] at choose
        rcases mul_eq_zero.mp choose with e | e
        · rw [ih (Q.natDegree - (t+j)) (by omega) _ rfl e,mul_zero]
        · rw [e,zero_mul]
      obtain ⟨x,_,hx⟩ := h j (Finset.mem_range.mpr lt)
      simpa only [IsRoot.def,const,eval_C] using hx
    · simp [eq] at hj
    · exact coeff_eq_zero_of_natDegree_lt gt

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c89e022f396be9d0ba248a86df11574fa167be25/reductions/CasasAlvero.casas_alvero_conjecture.R1.H1.R2.lean (via LTS Wiki)
-- Credit: @osvo
-- See also the support approach in arXiv:2608.14726.
variable {K : Type} [Field K]

lemma weighted_eval (P : K[X]) (i : ℕ) (w : K) :
    (hasseDeriv i P).eval w * w ^ i =
      ∑ j ∈ P.support, (j.choose i : K) * P.coeff j * w ^ j := by
  rw [hasseDeriv_apply, sum_def, eval_finsetSum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eval_monomial]
  by_cases hij : i ≤ j
  · rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hij]
  · simp [Nat.choose_eq_zero_of_lt (lt_of_not_ge hij)]

lemma root_equations (P : K[X]) (n : ℕ) (hn : P.coeff n = 1) (i : ℕ) (w : K)
    (he : (hasseDeriv i P).eval w = 0) :
    (n.choose i : K) * w ^ n +
      (∑ j ∈ P.support.erase n, (j.choose i : K) * P.coeff j * w ^ j) = 0 := by
  have hmem : n ∈ P.support := mem_support_iff.mpr (by rw [hn]; exact one_ne_zero)
  have h := weighted_eval P i w
  rw [he, zero_mul, ← Finset.add_sum_erase _ _ hmem, hn, mul_one] at h
  exact h.symm

lemma rescale (n i : ℕ) (T : Finset ℕ) (a : ℕ → K) (z w : K)
    (hz : z ≠ 0) (hw : w ≠ 0) (hle : ∀ j ∈ T, j ≤ n)
    (he : (n.choose i : K) * w ^ n + (∑ j ∈ T, (j.choose i : K) * a j * w ^ j) = 0) :
    (n.choose i : K) +
      (∑ j ∈ T, (j.choose i : K) * (a j / z ^ (n - j)) * (z / w) ^ (n - j)) = 0 := by
  apply mul_right_cancel₀ (pow_ne_zero n hw)
  rw [zero_mul, add_mul, Finset.sum_mul, ← he]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [div_pow, show w ^ n = w ^ (n - j) * w ^ j from
    (by rw [← pow_add, Nat.sub_add_cancel (hle j hj)])]
  field_simp

lemma normalize_top
    (n : ℕ) (T : Finset ℕ) (a : ℕ → K) (hne : T.Nonempty)
    (hidx : ∀ j ∈ T, 0 < j ∧ j + 1 < n ∧ a j ≠ 0)
    (hwit : ∀ i ∈ T, ∃ w : K, w ≠ 0 ∧ ∀ k : ℕ, k = 0 ∨ k = i →
      (n.choose k : K) * w ^ n + (∑ j ∈ T, (j.choose k : K) * a j * w ^ j) = 0) :
    ∃ l ∈ T, ∃ S : Finset ℕ, ∃ c : ℕ → K,
      S = T.erase l ∧ (∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0) ∧
      (∑ j ∈ S, c j) = (n.choose l : K) - 1 ∧
      (∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
        1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
        (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
          (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) := by
  let l := T.max' hne
  have hl : l ∈ T := Finset.max'_mem T hne
  let S := T.erase l
  have below (j : ℕ) (hj : j ∈ S) : j < l :=
    lt_of_le_of_ne (Finset.le_max' T j (Finset.mem_erase.mp hj).2) (Finset.mem_erase.mp hj).1
  obtain ⟨z, hz, hzw⟩ := hwit l hl
  let c := fun j : ℕ => a j / z ^ (n - j)
  have trans (k : ℕ) (w : K) (hw : w ≠ 0)
      (he : (n.choose k : K) * w ^ n + (∑ j ∈ T, (j.choose k : K) * a j * w ^ j) = 0) :
      (n.choose k : K) + (l.choose k : K) * c l * (z / w) ^ (n - l) +
        (∑ j ∈ S, (j.choose k : K) * c j * (z / w) ^ (n - j)) = 0 := by
    have hle : ∀ j ∈ T, j ≤ n := fun j hj => by
      have := (hidx j hj).2.1
      omega
    have h := rescale n k T a z w hz hw hle he
    rw [← Finset.add_sum_erase _ _ hl, ← add_assoc] at h
    exact h
  have top : c l = -(n.choose l : K) := by
    have h := trans l z hz (hzw l (Or.inr rfl))
    have hvan : (∑ j ∈ S, (j.choose l : K) * c j * (z / z) ^ (n - j)) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Nat.choose_eq_zero_of_lt (below j hj), Nat.cast_zero, zero_mul, zero_mul]
    rw [hvan, add_zero, Nat.choose_self, Nat.cast_one, one_mul, div_self hz,
      one_pow, mul_one] at h
    exact eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans h)
  refine ⟨l,hl,S,c,rfl,?_,?_,?_⟩
  · intro j hj
    have hj' := hidx j (Finset.mem_erase.mp hj).2
    exact ⟨hj'.1, below j hj, div_ne_zero hj'.2.2 (pow_ne_zero _ hz)⟩
  · have h := trans 0 z hz (hzw 0 (Or.inl rfl))
    simp only [Nat.choose_zero_right, Nat.cast_one, one_mul, div_self hz,
      one_pow, mul_one, top] at h
    linear_combination h
  · intro i hi
    obtain ⟨w, hw, he⟩ := hwit i (Finset.mem_erase.mp hi).2
    refine ⟨z / w, div_ne_zero hz hw, ?_, ?_⟩
    · simpa only [Nat.choose_zero_right, Nat.cast_one, one_mul, top, neg_mul,
        sub_eq_add_neg] using trans 0 w hw (he 0 (Or.inl rfl))
    · simpa only [top, mul_neg, neg_mul, sub_eq_add_neg] using trans i w hw (he i (Or.inr rfl))

lemma eliminate (m l n : ℕ)
    (p : ℕ) [CharP K p] (t : K)
    (h : 1 - (n.choose l : K) * t ^ (n - l) +
      ((n.choose l : K) - 1) * t ^ (n - m) = 0)
    (g : (n.choose m : K) - (l.choose m : K) * n.choose l * t ^ (n - l) +
      ((n.choose l : K) - 1) * t ^ (n - m) = 0) : 
    let A : ℤ := n.choose m
    let B : ℤ := l.choose m
    let D : ℤ := n.choose l
    ((p:ℤ) ∣ B - 1 → (p:ℤ) ∣ A - 1) ∧
    ∀ a b : ℕ, (n-m)*b = (n-l)*a →
      (p:ℤ) ∣ (D*(B-1))^a*(A-B)^b - (A-1)^a*((D-1)*(B-1))^b := by
  intro A B D
  have e : (n.choose l : K) * ((l.choose m : K) - 1) * t ^ (n - l) =
      (n.choose m : K) - 1 := by
    linear_combination h - g
  have f : ((n.choose l : K) - 1) * ((l.choose m : K) - 1) * t ^ (n - m) =
      (n.choose m : K) - l.choose m := by
    linear_combination (l.choose m : K) * h - g
  constructor
  · intro hb
    have hh := (CharP.intCast_eq_zero_iff K p _).mpr hb
    apply (CharP.intCast_eq_zero_iff K p _).mp
    unfold B at hh
    unfold A
    push_cast at hh ⊢
    rw [← e, hh, mul_zero, zero_mul]
  intro a b hab
  apply (CharP.intCast_eq_zero_iff K p _).mp
  unfold A B D
  push_cast
  rw [← e, ← f, mul_pow (_ * _) (t ^ (n - m)), mul_pow (_ * _) (t ^ (n - l)),
    ← pow_mul, ← pow_mul, hab]
  ring

lemma sieve [CharZero K] (P : K[X]) (n : ℕ) (T : Finset ℕ)
    (hm : P.Monic) (hd : P.natDegree = n) (hs : P.Splits)
    (h0 : (0:K) ∈ P.roots) (hz : ∃ b ∈ P.roots, b ≠ 0)
    (ht : T = P.support.erase n) (idx : ∀ i ∈ T, 0 < i ∧ i+1 < n ∧ P.coeff i ≠ 0)
    (ca : HasCasasAlveroPropᵣ P) :
    ∀ p : ℕ, p.Prime →
      ∃ l ∈ T, ¬ p ∣ n.choose l ∧
        ((p:ℤ) ∣ ((n.choose l:ℤ)-1) ∨
          ∃ m ∈ T, m < l ∧ ¬ p ∣ n.choose m ∧
            ((let A : ℤ := n.choose m
              let B : ℤ := l.choose m
              let D : ℤ := n.choose l
              ((p:ℤ) ∣ B - 1 → (p:ℤ) ∣ A - 1) ∧
              ∀ a b : ℕ, (n-m)*b = (n-l)*a →
                (p:ℤ) ∣ (D*(B-1))^a*(A-B)^b - (A-1)^a*((D-1)*(B-1))^b) ∨
             ∃ i ∈ T, i ≠ m ∧ i < l ∧ ¬ p ∣ n.choose i)) := by
  intro p hp
  obtain ⟨F,fieldF,charF,Q,mq,dq,_,one,cq,sub⟩ := keep_support P hm hs h0 hz ca p hp
  have qdeg := dq.trans hd
  have qlead : Q.coeff n = 1 := qdeg ▸ mq.coeff_natDegree
  let U := Q.support.erase n
  have ut : U ⊆ T := by
    rw [ht]
    intro i hi
    exact Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hi).1,sub (Finset.mem_erase.mp hi).2⟩
  have ui (i : ℕ) (hi : i ∈ U) : 0 < i ∧ i+1 < n ∧ Q.coeff i ≠ 0 :=
    ⟨(idx i (ut hi)).1,(idx i (ut hi)).2.1,mem_support_iff.mp (Finset.mem_erase.mp hi).2⟩
  have good (i : ℕ) (hi : i ∈ U) : ¬ p ∣ n.choose i := by
    intro h
    apply (ui i hi).2.2
    exact binomial_support Q cq i (by rw [qdeg]; exact (CharP.cast_eq_zero_iff F p _).mpr h)
  have non : U.Nonempty := by
    by_contra ht'
    have h := root_equations Q n qlead 0 1 (by rw [hasseDeriv_zero']; exact one)
    rw [show Q.support.erase n = ∅ from Finset.not_nonempty_iff_eq_empty.mp ht'] at h
    simp at h
  have witness (i : ℕ) (hi : i ∈ U) : ∃ w : F, w ≠ 0 ∧ ∀ k : ℕ, k=0 ∨ k=i →
      (n.choose k : F)*w^n + (∑ j ∈ U, (j.choose k : F)*Q.coeff j*w^j) = 0 := by
    obtain ⟨w,hw,hw'⟩ := cq i (Finset.mem_range.mpr (by rw [qdeg]; have := (ui i hi).2.1; omega))
    have nw : w ≠ 0 := by
      intro e
      subst w
      apply (ui i hi).2.2
      simpa [IsRoot.def,← taylor_coeff] using hw'
    refine ⟨w,nw,fun k hk => root_equations Q n qlead k w ?_⟩
    rcases hk with rfl | rfl
    · rw [hasseDeriv_zero']; exact hw
    · exact hw'
  obtain ⟨l,hl,S,c,hS,cs,sum,heq⟩ := normalize_top n U Q.coeff non ui witness
  refine ⟨l,ut hl,good l hl,?_⟩
  have ss : S ⊆ U := hS.symm ▸ Finset.erase_subset _ _
  rcases S.eq_empty_or_nonempty with emp | ⟨m,hm'⟩
  · left
    rw [emp,Finset.sum_empty] at sum
    apply (CharP.intCast_eq_zero_iff F p _).mp
    push_cast
    exact sum.symm
  right
  refine ⟨m,ut (ss hm'),(cs m hm').2.1,good m (ss hm'),?_⟩
  by_cases singleton : S = {m}
  · left
    obtain ⟨t,_,h,g⟩ := heq m hm'
    rw [singleton,Finset.sum_singleton] at sum
    rw [singleton,Finset.sum_singleton,sum] at h
    rw [singleton,Finset.sum_singleton,Nat.choose_self,Nat.cast_one,one_mul,sum] at g
    exact eliminate m l n p t h g
  · right
    have other : ∃ i ∈ S, i ≠ m := by
      by_contra! h
      exact singleton (Finset.ext fun i => by
        rw [Finset.mem_singleton]; exact ⟨h i,fun e => e.symm ▸ hm'⟩)
    obtain ⟨i,hi,ne⟩ := other
    exact ⟨i,ut (ss hi),ne,(cs i hi).2.1,good i (ss hi)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c89e022f396be9d0ba248a86df11574fa167be25/proofs/CasasAlvero.casas_alvero_conjecture.R1.H1.R2.H1.lean (via LTS Wiki)
/-- `C(n-m, l-m) < C(n, l)` for `0 < m < l` and `l + 1 < n`. -/
theorem small_lt (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l + 1 < n) :
    (n - m).choose (l - m) < n.choose l := by
  have h1 : (n - m).choose (l - m) = (n - m).choose (n - l) := by
    rw [← Nat.choose_symm (show l - m ≤ n - m by omega)]
    congr 1
    omega
  have h2 : n.choose l = n.choose (n - l) := (Nat.choose_symm (by omega)).symm
  rw [h1, h2]
  have h3 : (n - m).choose (n - l) ≤ (n - 1).choose (n - l) :=
    Nat.choose_le_choose _ (by omega)
  have h4 : (n - 1).choose (n - l) < n.choose (n - l) := by
    obtain ⟨a, ha⟩ : ∃ a, n = a + 1 := ⟨n - 1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, n - l = b + 1 := ⟨n - l - 1, by omega⟩
    rw [hb, ha, Nat.choose_succ_succ', show a + 1 - 1 = a by omega]
    have : 0 < a.choose b := Nat.choose_pos (by omega)
    omega
  omega

/-- Erdos-Szekeres: `C(n, l)` and `C(n, m)` share a prime factor. -/
theorem common_prime (m l n : ℕ) (hm : 0 < m) (hml : m < l) (hln : l + 1 < n) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n.choose l ∧ p ∣ n.choose m := by
  have key : n.choose l * l.choose m = n.choose m * (n - m).choose (l - m) :=
    Nat.choose_mul (by omega)
  have hE : 0 < (n - m).choose (l - m) := Nat.choose_pos (by omega)
  by_contra hno
  have hcop : Nat.Coprime (n.choose l) (n.choose m) := by
    by_contra hc
    obtain ⟨p, hp, h1, h2⟩ := Nat.Prime.not_coprime_iff_dvd.mp hc
    exact hno ⟨p, hp, h1, h2⟩
  have hdvd : n.choose l ∣ (n - m).choose (l - m) :=
    hcop.dvd_of_dvd_mul_left ⟨l.choose m, by rw [← key]⟩
  have := Nat.le_of_dvd hE hdvd
  have := small_lt m l n hm hml hln
  omega

def H1 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (n : ℕ) (T : Finset ℕ),
    T.card = 3 → (∀ j ∈ T, 0 < j ∧ j+1 < n) →
    (∀ p : ℕ, p.Prime →
      ∃ l ∈ T, ¬ p ∣ n.choose l ∧
        ((p:ℤ) ∣ ((n.choose l:ℤ)-1) ∨
          ∃ m ∈ T, m < l ∧ ¬ p ∣ n.choose m ∧
            ((let A : ℤ := n.choose m
              let B : ℤ := l.choose m
              let D : ℤ := n.choose l
              ((p:ℤ) ∣ B - 1 → (p:ℤ) ∣ A - 1) ∧
              ∀ a b : ℕ, (n-m)*b = (n-l)*a →
                (p:ℤ) ∣ (D*(B-1))^a*(A-B)^b - (A-1)^a*((D-1)*(B-1))^b) ∨
             ∃ i ∈ T, i ≠ m ∧ i < l ∧ ¬ p ∣ n.choose i))) →
    ∀ l ∈ T, ∀ S : Finset ℕ, ∀ c : ℕ → K,
      S = T.erase l → (∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0) →
      (∑ j ∈ S, c j) = (n.choose l : K) - 1 →
      (∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
        1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
        (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
          (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) → False

def H2 : Prop :=
  ∀ {K : Type} [Field K] [CharZero K] (n : ℕ) (T : Finset ℕ),
    4 ≤ T.card → (∀ j ∈ T, 0 < j ∧ j+1 < n) →
    (∀ p : ℕ, p.Prime →
      ∃ l ∈ T, ¬ p ∣ n.choose l ∧
        ((p:ℤ) ∣ ((n.choose l:ℤ)-1) ∨
          ∃ m ∈ T, m < l ∧ ¬ p ∣ n.choose m ∧
            ((let A : ℤ := n.choose m
              let B : ℤ := l.choose m
              let D : ℤ := n.choose l
              ((p:ℤ) ∣ B - 1 → (p:ℤ) ∣ A - 1) ∧
              ∀ a b : ℕ, (n-m)*b = (n-l)*a →
                (p:ℤ) ∣ (D*(B-1))^a*(A-B)^b - (A-1)^a*((D-1)*(B-1))^b) ∨
             ∃ i ∈ T, i ≠ m ∧ i < l ∧ ¬ p ∣ n.choose i))) →
    ∀ l ∈ T, ∀ S : Finset ℕ, ∀ c : ℕ → K,
      S = T.erase l → (∀ j ∈ S, 0 < j ∧ j < l ∧ c j ≠ 0) →
      (∑ j ∈ S, c j) = (n.choose l : K) - 1 →
      (∀ i ∈ S, ∃ t : K, t ≠ 0 ∧
        1 - (n.choose l : K) * t ^ (n - l) + (∑ j ∈ S, c j * t ^ (n - j)) = 0 ∧
        (n.choose i : K) - (l.choose i : K) * n.choose l * t ^ (n - l) +
          (∑ j ∈ S, (j.choose i : K) * c j * t ^ (n - j)) = 0) → False

theorem main : H1 → H2 → OMA.R_CasasAlvero_casas_alvero_conjecture_R1.H1 := by
  intro hs hd K _ _ s hsum hzero hdist
  classical
  let P : K[X] := (s.map (fun r => X - C r)).prod
  let n := s.card
  let T := P.support.erase n
  have hpos : 0 < n := Multiset.card_pos_iff_exists_mem.mpr ⟨0, hzero⟩
  have hmonic : P.Monic := monic_multisetProd_X_sub_C s
  have hdeg : P.natDegree = n := natDegree_multiset_prod_X_sub_C_eq_card s
  have hlead : P.coeff n = 1 := hdeg ▸ hmonic.coeff_natDegree
  have root (x : K) (hx : x ∈ s) : P.eval x = 0 := by
    apply (mem_roots hmonic.ne_zero).mp
    rwa [show P.roots = s from roots_multiset_prod_X_sub_C s]
  have hconst : P.coeff 0 = 0 := by simpa only [coeff_zero_eq_eval_zero] using root 0 hzero
  have hnext : P.coeff (n - 1) = 0 := by
    rw [show P.coeff (n - 1) = -s.sum from multiset_prod_X_sub_C_coeff_card_pred s hpos,
      hsum, neg_zero]
  have hidx (j : ℕ) (hj : j ∈ T) : 0 < j ∧ j + 1 < n ∧ P.coeff j ≠ 0 := by
    obtain ⟨hne, hmem⟩ := Finset.mem_erase.mp hj
    have hle := (le_natDegree_of_mem_supp j hmem).trans hdeg.le
    have hc := mem_support_iff.mp hmem
    have h0 : j ≠ 0 := fun h => hc (h ▸ hconst)
    have h1 : j ≠ n - 1 := fun h => hc (h ▸ hnext)
    exact ⟨by omega, by omega, hc⟩
  have hne : T.Nonempty := by
    by_contra ht
    obtain ⟨x, hx, _, _, hx0, _⟩ := hdist
    have he := root_equations P n hlead 0 x (by rw [hasseDeriv_zero', root x hx])
    rw [show P.support.erase n = ∅ from Finset.not_nonempty_iff_eq_empty.mp ht,
      Finset.sum_empty, add_zero, Nat.choose_zero_right, Nat.cast_one, one_mul] at he
    exact pow_ne_zero n hx0 he
  by_contra hfail
  have ca : HasCasasAlveroPropᵣ P := by
    intro i hi
    by_contra hb
    apply hfail
    have lt := Finset.mem_range.mp hi
    rw [hdeg] at lt
    refine ⟨i,lt,?_,?_⟩
    · intro hz
      apply hb
      refine ⟨0,root 0 hzero,?_⟩
      rw [IsRoot.def,← taylor_coeff]
      simpa using hz
    · intro w hw _ he
      rw [← OMA.R_CasasAlvero_casas_alvero_conjecture_R1.translate_product,taylor_coeff] at he
      exact hb ⟨w,root w hw,he⟩
  have hr : P.roots = s := roots_multiset_prod_X_sub_C s
  have split : P.Splits := by
    rw [splits_iff_card_roots, hr, hdeg]
  have h0r : (0:K) ∈ P.roots := by rwa [hr]
  have diff : ∃ b ∈ P.roots, b ≠ 0 := by
    rw [hr]
    obtain ⟨a,ha,_,_,ha0,_⟩:=hdist
    exact ⟨a,ha,ha0⟩
  have test := sieve P n T hmonic hdeg split h0r diff rfl hidx ca
  have wit : ∀ i ∈ T, ∃ w : K, w ≠ 0 ∧ ∀ k : ℕ, k=0 ∨ k=i →
      (n.choose k : K)*w^n + (∑ j ∈ T, (j.choose k : K)*P.coeff j*w^j) = 0 := by
    intro i hi
    obtain ⟨_, hil, hic⟩ := hidx i hi
    obtain ⟨w, hw, he⟩ := ca i (Finset.mem_range.mpr (by rw [hdeg]; omega))
    have nw : w ≠ 0 := by
      intro e
      subst w
      apply hic
      simpa [IsRoot.def,← taylor_coeff] using he
    refine ⟨w,nw,fun k hk => root_equations P n hlead k w ?_⟩
    rcases hk with rfl | rfl
    · rw [hasseDeriv_zero']; exact hw
    · exact he
  obtain ⟨l,hl,S,c,e,cs,sum,heq⟩ := normalize_top n T P.coeff hne hidx wit
  have idx (i : ℕ) (hi : i ∈ T) := And.intro (hidx i hi).1 (hidx i hi).2.1
  have large : 3 ≤ T.card := by
    have hn : n.choose l ≠ 1 := by
      have := idx l hl
      intro h
      rcases Nat.choose_eq_one_iff.mp h with h | h <;> omega
    obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd hn
    obtain ⟨m,hm,pm,_⟩ := test p hp
    have nm : m ≠ l := by rintro rfl; exact pm pd
    have mlt := (cs m (by rw [e]; exact Finset.mem_erase.mpr ⟨nm,hm⟩)).2.1
    obtain ⟨q,hq,ql,qm⟩ := common_prime m l n (idx m hm).1 mlt (idx l hl).2
    obtain ⟨i,hi,qi,_⟩ := test q hq
    have il : i ≠ l := by rintro rfl; exact qi ql
    have im : i ≠ m := by rintro rfl; exact qi qm
    have sub : ({i,m,l} : Finset ℕ) ⊆ T := by
      intro j hj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl | rfl
      · exact hi
      · exact hm
      · exact hl
    simpa [im,il,nm] using Finset.card_le_card sub
  rcases le_or_gt T.card 3 with h|h
  · exact hs (K:=K) n T (le_antisymm h large) idx test l hl S c e cs sum heq
  · exact hd (K:=K) n T h idx test l hl S c e cs sum heq

end OMA.R_CasasAlvero_casas_alvero_conjecture_R1_H1_R3
