import OMAReductions.R_arxiv_2309_16252_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @Falcury
/-!
# Removing the high-dimensional linear and alternating families

Two conjugate copies of the alternating permutation group generate SL over
every finite field in dimension at least five. A primitive transvection
provides the conjugator. The commutator of two paired differences cancels
the auxiliary transvections on a spare pair of indices.

Use this to trade these factors in the Frattini problem for simultaneous
alternating lifts. The threshold 21 is motivated by the A21 approach of
@magnusbjorklof in note 2905298. No lifting result from that note is assumed
without a hypothesis. The other input tests words only in finite groups.
We use @Ethant35's merged full_product and free-product lemmas from the parent.
-/
namespace OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R3
namespace TwoAlternating
open Matrix Equiv
variable {n : ℕ} {F : Type} [Field F]

lemma alt_exists (n : ℕ) (F : Type) [Field F] :
    ∃ ρ : alternatingGroup (Fin n) →* Matrix.SpecialLinearGroup (Fin n) F,
      ∀ g, (ρ g).1 = (g.val⁻¹).permMatrix F := by
  refine ⟨{
    toFun g := ⟨(g.val⁻¹).permMatrix F, by
      have hg : Perm.sign g.val = 1 := g.property
      simp [Matrix.det_permutation, hg]⟩
    map_one' := Subtype.ext (by change ((1 : Perm (Fin n))⁻¹).permMatrix F = 1; simp)
    map_mul' σ τ := Subtype.ext (by
      change ((σ.val * τ.val)⁻¹).permMatrix F =
        (σ.val⁻¹).permMatrix F * (τ.val⁻¹).permMatrix F
      rw [_root_.mul_inv_rev, Matrix.permMatrix_mul]) }, fun _ => rfl⟩

lemma move (ρ : alternatingGroup (Fin n) →* Matrix.SpecialLinearGroup (Fin n) F)
    (hρ : ∀ g, (ρ g).1 = (g.val⁻¹).permMatrix F) (hn : 5 ≤ n) {i j k l : Fin n} (h : i ≠ j) (h' : k ≠ l) (a : F) :
    ∃ g : alternatingGroup (Fin n), ρ g * SpecialLinearGroup.transvection h a * (ρ g)⁻¹ = SpecialLinearGroup.transvection h' a := by
  let := alternatingGroup.isMultiplyPretransitive (Fin n)
  have ht : MulAction.IsMultiplyPretransitive (alternatingGroup (Fin n)) (Fin n) 2 :=
    MulAction.isMultiplyPretransitive_of_le (n := Nat.card (Fin n) - 2)
      (by simp; omega) (Nat.sub_le _ _)
  obtain ⟨g,hi,hj⟩ := MulAction.is_two_pretransitive_iff.mp ht h h'
  change g.val i = k at hi
  change g.val j = l at hj
  subst k; subst l
  refine ⟨g,?_⟩
  rw [← map_inv]
  apply Subtype.ext
  change (ρ g).1 * (1 + Matrix.single i j a) * (ρ g⁻¹).1 = _
  rw [hρ,hρ]
  change (g.val⁻¹).permMatrix F * (1 + Matrix.single i j a) *
    ((g.val⁻¹)⁻¹).permMatrix F = 1 + Matrix.single (g.val i) (g.val j) a
  rw [inv_inv, Perm.permMatrix, Perm.permMatrix, PEquiv.toMatrix_toPEquiv_mul,
    PEquiv.mul_toMatrix_toPEquiv]
  ext r s
  simp [Matrix.submatrix_apply, Matrix.one_apply, Matrix.single_apply, Perm.inv_def,
    Equiv.eq_symm_apply]

lemma cross {i j k u v : Fin n}
    (ij : i ≠ j) (jk : j ≠ k) (ik : i ≠ k) (uv : u ≠ v)
    (ju : j ≠ u) (ku : k ≠ u) (vi : v ≠ i) (vj : v ≠ j) (a b c d : F) :
    SpecialLinearGroup.transvection ij a * SpecialLinearGroup.transvection uv c * (SpecialLinearGroup.transvection jk b * SpecialLinearGroup.transvection uv d) =
      SpecialLinearGroup.transvection ik (a*b) * (SpecialLinearGroup.transvection jk b * SpecialLinearGroup.transvection uv d) * (SpecialLinearGroup.transvection ij a * SpecialLinearGroup.transvection uv c) := by
  apply Subtype.ext
  change (1 + Matrix.single i j a) * (1 + Matrix.single u v c) *
      ((1 + Matrix.single j k b) * (1 + Matrix.single u v d)) =
    (1 + Matrix.single i k (a*b)) * ((1 + Matrix.single j k b) * (1 + Matrix.single u v d)) *
      ((1 + Matrix.single i j a) * (1 + Matrix.single u v c))
  simp only [
    mul_add, add_mul, one_mul, mul_one, Matrix.single_mul_single_same,
    Matrix.single_mul_single_of_ne _ _ _ _ jk.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ ik.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ uv.symm,
    Matrix.single_mul_single_of_ne _ _ _ _ ju,
    Matrix.single_mul_single_of_ne _ _ _ _ ku,
    Matrix.single_mul_single_of_ne _ _ _ _ vi,
    Matrix.single_mul_single_of_ne _ _ _ _ vj, add_zero]
  abel

-- Adapted from Mo515472Proof, generalized from ZMod p to an arbitrary field.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4437932473f5f04a53213bb5c0d51b567dde292/proofs/mo-515472.R1.H1.lean#L547-L554 (via LTS Wiki)
lemma transvec_mul_apply (u v r s : Fin n) (c : F)
    (M : Matrix (Fin n) (Fin n) F) :
    (Matrix.transvection u v c * M) r s = M r s + if r = u then c * M v s else 0 := by
  by_cases hru : r = u
  · subst hru
    simp
  · rw [if_neg hru, add_zero]
    exact Matrix.transvection_mul_apply_of_ne u v r s hru c M

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e4437932473f5f04a53213bb5c0d51b567dde292/proofs/mo-515472.R1.H1.lean#L615-L667 (via LTS Wiki)
lemma diag_pair_eq_transvections {i j : Fin n} (hij : i ≠ j)
    {a : F} (ha : a ≠ 0) :
    Matrix.diagonal (fun k => if k = i then a else if k = j then a⁻¹ else 1) =
      (Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a) *
      (Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1)) := by
  have hassoc :
      (Matrix.transvection i j a * Matrix.transvection j i (-a⁻¹) * Matrix.transvection i j a) *
        (Matrix.transvection i j (-1) * Matrix.transvection j i 1 * Matrix.transvection i j (-1)) =
      Matrix.transvection i j a *
        (Matrix.transvection j i (-a⁻¹) *
          (Matrix.transvection i j a *
            (Matrix.transvection i j (-1) *
              (Matrix.transvection j i 1 * Matrix.transvection i j (-1))))) := by
    simp [Matrix.mul_assoc]
  rw [hassoc]
  refine Matrix.ext fun r s => ?_
  simp_rw [transvec_mul_apply]
  simp only [Matrix.transvection, Matrix.single, Matrix.diagonal, Matrix.add_apply,
    Matrix.one_apply, Matrix.of_apply]
  by_cases hri : r = i
  · subst hri
    by_cases hsi : s = r
    · subst hsi
      simp only [hij, hij.symm, ↓reduceIte, and_self, and_false]
      field_simp [ha]
      ring
    · by_cases hsj : j = s
      · subst hsj
        simp only [hij, hij.symm, ↓reduceIte, and_self, false_and]
        field_simp [ha]
        ring
      · simp only [hij, hij.symm, Ne.symm hsi, hsj, ↓reduceIte, and_self, and_false]
        field_simp [ha]
        ring
  · by_cases hrj : r = j
    · subst hrj
      by_cases hsi : i = s
      · subst hsi
        simp only [hij, hij.symm, ↓reduceIte, and_self, and_false]
        field_simp [ha]
        ring
      · by_cases hsj : s = r
        · subst hsj
          simp only [hij, hij.symm, ↓reduceIte, and_self, false_and]
          field_simp [ha]
          ring
        · simp only [hij, hij.symm, hsi, Ne.symm hsj, ↓reduceIte, and_self, and_false]
          field_simp [ha]
          ring
    · by_cases hrs : r = s
      · subst hrs
        simp only [hri, Ne.symm hri, hrj, ↓reduceIte, false_and, add_zero]
      · simp only [hrs, hri, Ne.symm hri, hrj, ↓reduceIte, false_and, add_zero]

theorem full [Nontrivial (Fin n)] (K : Subgroup (Matrix.SpecialLinearGroup (Fin n) F))
    (ht : ∀ i j : Fin n, ∀ h : i ≠ j, ∀ a : F, SpecialLinearGroup.transvection h a ∈ K) : K = ⊤ := by
  apply top_unique
  intro M _
  refine SpecialLinearGroup.diagonal_transvection_induction' (fun g ↦ g ∈ K) M ?_ ht
    (fun _ _ h h' ↦ K.mul_mem h h')
  intro i j h c hc
  have he : SpecialLinearGroup.diag2n h c hc =
      (SpecialLinearGroup.transvection h c * SpecialLinearGroup.transvection h.symm (-c⁻¹) * SpecialLinearGroup.transvection h c) *
      (SpecialLinearGroup.transvection h (-1) * SpecialLinearGroup.transvection h.symm 1 * SpecialLinearGroup.transvection h (-1)) :=
    Subtype.ext (diag_pair_eq_transvections h hc)
  rw [he]
  repeat' first | apply K.mul_mem | apply ht

lemma step {K : Subgroup (Matrix.SpecialLinearGroup (Fin n) F)} {X Y Z : (Matrix.SpecialLinearGroup (Fin n) F)} (hX : X ∈ K) (hY : Y ∈ K)
    (e : X * Y = Z * Y * X) : Z ∈ K := by
  have he := K.mul_mem (K.mul_mem (K.mul_mem hX hY) (K.inv_mem hX)) (K.inv_mem hY)
  simpa only [e, mul_inv_cancel_right] using he

/-- Two conjugate alternating permutation groups generate SL over any finite field. -/
theorem two_alt (hn : 5 ≤ n) (F : Type) [Field F] [Finite F]
    (ρ : alternatingGroup (Fin n) →* Matrix.SpecialLinearGroup (Fin n) F)
    (hρ : ∀ g, (ρ g).1 = (g.val⁻¹).permMatrix F) :
    ∃ t : Matrix.SpecialLinearGroup (Fin n) F,
      ∀ K : Subgroup (Matrix.SpecialLinearGroup (Fin n) F),
        (∀ g, ρ g ∈ K) → (∀ g, t * ρ g * t⁻¹ ∈ K) → K = ⊤ := by
  obtain ⟨z,hz⟩ := IsCyclic.exists_monoid_generator (α := Fˣ)
  let a : F := z.val
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  let k : Fin n := ⟨2,by omega⟩
  let u : Fin n := ⟨3,by omega⟩
  let v : Fin n := ⟨4,by omega⟩
  have ij : i ≠ j := by simp [i,j]
  have jk : j ≠ k := by simp [j,k]
  have ik : i ≠ k := by simp [i,k]
  have uv : u ≠ v := by simp [u,v]
  have ju : j ≠ u := by simp [j,u]
  have ku : k ≠ u := by simp [k,u]
  have vi : v ≠ i := by simp [v,i]
  have vj : v ≠ j := by simp [v,j]
  let : Nontrivial (Fin n) := ⟨i,j,ij⟩
  refine ⟨SpecialLinearGroup.transvection ij a,?_⟩
  intro K hA hB
  have dif {x y : Fin n} (xy : x ≠ y) : SpecialLinearGroup.transvection ij a * (SpecialLinearGroup.transvection xy a)⁻¹ ∈ K := by
    obtain ⟨g,hg⟩ := move ρ hρ hn ij xy a
    rw [← hg, _root_.mul_inv_rev, inv_inv, _root_.mul_inv_rev, ← _root_.mul_assoc, ← _root_.mul_assoc]
    exact K.mul_mem (hB g) (K.inv_mem (hA g))
  have dif' {x y : Fin n} (xy : x ≠ y) : SpecialLinearGroup.transvection xy a * SpecialLinearGroup.transvection uv (-a) ∈ K := by
    rw [← SpecialLinearGroup.transvection_inv]
    have := K.mul_mem (K.inv_mem (dif xy)) (dif uv)
    simpa [_root_.mul_assoc] using this
  have pow_mem (m : ℕ) {x y : Fin n} (xy : x ≠ y) : SpecialLinearGroup.transvection xy (a^(m+2)) ∈ K := by
    induction m generalizing x y with
    | zero =>
      have h := step (K := K) (dif' ij) (dif' jk) (cross ij jk ik uv ju ku vi vj a a (-a) (-a))
      obtain ⟨g,hg⟩ := move ρ hρ hn ik xy (a*a)
      rw [show 0 + 2 = 2 from rfl, pow_two, ← hg]
      exact K.mul_mem (K.mul_mem (hA g) h) (K.inv_mem (hA g))
    | succ m ih =>
      have h1 := K.mul_mem (ih ij) (show SpecialLinearGroup.transvection uv (0 : F) ∈ K by
        rw [SpecialLinearGroup.transvection_coeff_zero]; exact K.one_mem)
      have h := step h1 (dif' jk) (cross ij jk ik uv ju ku vi vj (a^(m+2)) a 0 (-a))
      obtain ⟨g,hg⟩ := move ρ hρ hn ik xy (a^(m+2)*a)
      rw [show m.succ + 2 = m+2+1 by omega, pow_succ, ← hg]
      exact K.mul_mem (K.mul_mem (hA g) h) (K.inv_mem (hA g))
  apply full
  intro x y xy b
  by_cases hb : b = 0
  · rw [hb, SpecialLinearGroup.transvection_coeff_zero]; exact K.one_mem
  obtain ⟨m,hm⟩ := hz (Units.mk0 b hb / z^2)
  change z^m = Units.mk0 b hb / z^2 at hm
  have he : z^(m+2) = Units.mk0 b hb := by rw [pow_add,hm,div_mul_cancel]
  have he' : a^(m+2) = b := by simpa [a] using congrArg Units.val he
  rw [← he']
  exact pow_mem m xy

/-- In particular this works for the projective quotient. -/
theorem quotient (hn : 5 ≤ n) [Finite F] {Q : Type} [Group Q]
    (π : (Matrix.SpecialLinearGroup (Fin n) F) →* Q) (onto : Function.Surjective π) :
    ∃ f g : alternatingGroup (Fin n) →* Q, f.range ⊔ g.range = ⊤ := by
  obtain ⟨ρ,hρ⟩ := alt_exists n F
  obtain ⟨t,ht⟩ := two_alt hn F ρ hρ
  let f := π.comp (ρ)
  let g := π.comp ((MulAut.conj t).toMonoidHom.comp (ρ))
  refine ⟨f,g,?_⟩
  let K := f.range ⊔ g.range
  have he : K.comap π = ⊤ := by
    refine ht _ (fun σ ↦ ?_) (fun σ ↦ ?_)
    · exact (show f.range ≤ K from le_sup_left) (show f σ ∈ f.range from ⟨σ,rfl⟩)
    · exact (show g.range ≤ K from le_sup_right) (show g σ ∈ g.range from ⟨σ,rfl⟩)
  apply top_unique
  intro q _
  obtain ⟨x,rfl⟩ := onto q
  exact (show x ∈ K.comap π from he.symm ▸ Subgroup.mem_top x)

end TwoAlternating

open Function Monoid OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1

/-- Uniform subdirect lifting for alternating groups. Repetitions are permitted. -/
def H1 : Prop :=
  ∃ (A : Type) (_ : Group A), Group.FG A ∧ commutator A = ⊤ ∧
    ∀ (I : Type) [Finite I] (n : I → ℕ), (∀ i, 21 ≤ n i) →
    ∀ (E : Type) [Group E] [Finite E] (p : E →* ∀ i, alternatingGroup (Fin (n i))),
      Surjective p → ∃ f : A →* E, ∀ i, Surjective fun x => p (f x) i

/-- A fixed list of words for two-generator Frattini extensions over the remaining factors.
Only the projections of the tuple need generate. -/
def H2 : Prop :=
  ∃ (m : ℕ) (w : Fin m → commutator (FreeGroup (Fin m))),
    ∀ (J : Type) [Finite J] (S : J → Type) [∀ i, Group (S i)]
      [∀ i, Finite (S i)] [∀ i, IsSimpleGroup (S i)],
    (∀ i, commutator (S i) = ⊤) → (∀ i j, i ≠ j → ¬ Nonempty (S i ≃* S j)) →
    (∀ i (n : ℕ), 21 ≤ n →
      (∀ a : alternatingGroup (Fin n) →* S i, ¬ Surjective a) ∧
      (∀ (F : Type) [Field F] [Finite F] (π : Matrix.SpecialLinearGroup (Fin n) F →* S i),
        ¬ Surjective π)) →
    ∀ (E : Type) [Group E] [Finite E] (p : E →* ∀ i, S i), Surjective p →
      p.ker ≤ frattini E → commutator E = ⊤ →
      (∃ s : Finset E, s.card ≤ 2 ∧ Subgroup.closure (s : Set E) = ⊤) →
      ∃ f : FreeGroup (Fin m) →* E, (∀ i, f (FreeGroup.of i) = f (w i).val) ∧
        ∀ j, Surjective fun x => p (f x) j

theorem word_source {m : ℕ} (w : Fin m → commutator (FreeGroup (Fin m))) :
    ∃ (D : Type) (_ : Group D), Group.FG D ∧ commutator D = ⊤ ∧
      ∀ (E : Type) [Group E] (f : FreeGroup (Fin m) →* E),
        (∀ i, f (FreeGroup.of i) = f (w i).val) → ∃ g : D →* E, f.range ≤ g.range := by
  let R := Set.range fun i => (FreeGroup.of i)⁻¹ * (w i).val
  let N := Subgroup.normalClosure R
  let D := FreeGroup (Fin m) ⧸ N
  let p := QuotientGroup.mk' N
  have hp := QuotientGroup.mk'_surjective N
  refine ⟨D, inferInstance, Group.fg_of_surjective hp, ?_, ?_⟩
  · have eq : (commutator (FreeGroup (Fin m))).map p = commutator D := by
      rw [map_commutator_eq, MonoidHom.range_eq_top.mpr hp, commutator_def]
    apply top_unique
    rw [← MonoidHom.range_eq_top.mpr (show Surjective p from hp), MonoidHom.range_eq_map,
        ← FreeGroup.closure_range_of, MonoidHom.map_closure]
    rw [Subgroup.closure_le]
    rintro _ ⟨_,⟨i,rfl⟩,rfl⟩
    rw [← eq]
    exact ⟨(w i).val, (w i).property, (QuotientGroup.eq.mpr
      (Subgroup.subset_normalClosure (show (FreeGroup.of i)⁻¹ * (w i).val ∈ R from ⟨i,rfl⟩))).symm⟩
  · intro E _ f h
    have hn : N ≤ f.ker := by
      apply Subgroup.normalClosure_le_normal
      rintro _ ⟨i,rfl⟩
      change f ((FreeGroup.of i)⁻¹ * (w i).val) = 1
      rw [map_mul, map_inv, h, inv_mul_cancel]
    refine ⟨QuotientGroup.lift N f hn, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact ⟨p x,rfl⟩

theorem join_sources {A D : Type} [Group A] [Group D]
    (ha : Group.FG A) (pa : commutator A = ⊤) (hd : Group.FG D) (pd : commutator D = ⊤) :
    ∃ (Γ : Type) (_ : Group Γ), Group.FG Γ ∧ commutator Γ = ⊤ ∧
      ∀ (E : Type) [Group E] (f g : A →* E) (h : D →* E),
      f.range ⊔ g.range ⊔ h.range = ⊤ → ∃ u : Γ →* E, Surjective u := by
  have hp : commutator (A × D) = ⊤ := by
    have e : (⊤ : Subgroup (A × D)) = (⊤ : Subgroup A).prod (⊤ : Subgroup D) :=
      le_antisymm (fun x _ => ⟨Subgroup.mem_top _, Subgroup.mem_top _⟩) le_top
    rw [commutator_def, e, Subgroup.commutator_prod_prod, ← commutator_def,
        ← commutator_def, pa, pd]
  refine ⟨CoprodI (fun _ : Fin 3 => A × D), inferInstance,
    copies_fg 3 inferInstance, copies_perfect 3 hp, ?_⟩
  intro E _ f g h top
  let k : Fin 3 → A × D →* E :=
    ![f.comp (MonoidHom.fst A D), g.comp (MonoidHom.fst A D), h.comp (MonoidHom.snd A D)]
  apply copies_onto k
  apply top_unique
  rw [← top]
  refine sup_le (sup_le ?_ ?_) ?_
  · rintro _ ⟨x,rfl⟩
    exact (le_iSup (fun i => (k i).range) 0) (show f x ∈ (k 0).range from ⟨(x,1),rfl⟩)
  · rintro _ ⟨x,rfl⟩
    exact (le_iSup (fun i => (k i).range) 1) (show g x ∈ (k 1).range from ⟨(x,1),rfl⟩)
  · rintro _ ⟨x,rfl⟩
    exact (le_iSup (fun i => (k i).range) 2) (show h x ∈ (k 2).range from ⟨(1,x),rfl⟩)

theorem restrict_lift {L Q : Type} [Group L] [Finite L] [Group Q]
    (p : L →* Q) (hp : Surjective p) (pq : commutator Q = ⊤)
    (gen : ∃ s : Finset L, s.card ≤ 2 ∧ Subgroup.closure (s : Set L) = ⊤) :
    ∃ U : Subgroup L, Surjective (p.comp U.subtype) ∧ (p.comp U.subtype).ker ≤ frattini U ∧
      commutator U = ⊤ ∧ (∃ s : Finset U, s.card ≤ 2 ∧ Subgroup.closure (s : Set U) = ⊤) := by
  classical
  obtain ⟨U,hu,hmin⟩ := minimal_lift p hp ⊤
  let r := p.comp U.subtype
  have hr : r.range = ⊤ := by rw [MonoidHom.range_comp, Subgroup.range_subtype, hu]
  have onto := MonoidHom.range_eq_top.mp hr
  have hm (K : Subgroup U) (h : K.map r = r.range) : K = ⊤ := hmin K (h.trans hr)
  refine ⟨U,onto,minimal_kernel hm,minimal_perfect hm ?_,?_⟩
  · rw [hr, ← commutator_def, pq]
  obtain ⟨s,hc,hs⟩ := gen
  let t : L → U := surjInv onto ∘ p
  have eq : r ∘ t = p := funext fun x => rightInverse_surjInv onto (p x)
  refine ⟨s.image t,Finset.card_image_le.trans hc,hmin _ ?_⟩
  change Subgroup.map r _ = ⊤
  rw [Finset.coe_image, MonoidHom.map_closure, Set.image_image,
      show (fun x => r (t x)) = p from eq, ← MonoidHom.map_closure, hs,
      ← MonoidHom.range_eq_map, MonoidHom.range_eq_top.mpr hp]

theorem covered_or_residual {S : Type} [Group S]
    (h : ¬ ∃ (n : ℕ) (a b : alternatingGroup (Fin n) →* S),
      21 ≤ n ∧ a.range ⊔ b.range = ⊤) (n : ℕ) (hn : 21 ≤ n) :
    (∀ a : alternatingGroup (Fin n) →* S, ¬ Surjective a) ∧
    (∀ (F : Type) [Field F] [Finite F] (π : Matrix.SpecialLinearGroup (Fin n) F →* S),
      ¬ Surjective π) := by
  constructor
  · intro a ha
    exact h ⟨n,a,a,hn,by rw [sup_idem, MonoidHom.range_eq_top.mpr ha]⟩
  · intro F _ _ π hπ
    obtain ⟨a,b,hab⟩ := TwoAlternating.quotient (by omega : 5 ≤ n) π hπ
    exact h ⟨n,a,b,hn,hab⟩

theorem main : H1 → H2 → OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1.H3 := by
  classical
  rintro ⟨A,ga,ha,pa,liftAlt⟩ ⟨m,w,test⟩
  obtain ⟨D,gd,hd,pd,factor⟩ := word_source w
  obtain ⟨Γ,gΓ,hΓ,pΓ,assemble⟩ := join_sources ha pa hd pd
  refine ⟨Γ,gΓ,hΓ,pΓ,?_⟩
  rintro L _ _ _ gen ⟨I,fi,S,gs,fs,ss,perf,dis,q,onto,hker⟩
  let P (i : I) := ∃ (n : ℕ) (a b : alternatingGroup (Fin n) →* S i),
      21 ≤ n ∧ a.range ⊔ b.range = ⊤
  have families (i : I) : ∃ (n : ℕ) (a b : alternatingGroup (Fin n) →* S i),
      21 ≤ n ∧ (P i → a.range ⊔ b.range = ⊤) := by
    by_cases h : P i
    · obtain ⟨n,a,b,hn,hab⟩ := h
      exact ⟨n,a,b,hn,fun _ => hab⟩
    · exact ⟨21,1,1,le_rfl,fun hi => (h hi).elim⟩
  choose n a b hab using families
  let π (i : I) := (Pi.evalMonoidHom S i).comp q
  have liftFamily (c : ∀ i, alternatingGroup (Fin (n i)) →* S i) :
      ∃ f : A →* L, ∀ i, (c i).range ≤ f.range.map (π i) := by
    let B := ∀ i, alternatingGroup (Fin (n i))
    let δ : B →* ∀ i, S i := MonoidHom.pi fun i =>
      (c i).comp (Pi.evalMonoidHom (fun j => alternatingGroup (Fin (n j))) i)
    let U := (δ.comp (MonoidHom.fst B L)).eqLocus (q.comp (MonoidHom.snd B L))
    let p := (MonoidHom.fst B L).comp U.subtype
    let r := (MonoidHom.snd B L).comp U.subtype
    have hu : Surjective p := by
      intro x
      obtain ⟨y,hy⟩ := onto (δ x)
      exact ⟨⟨(x,y),hy.symm⟩,rfl⟩
    obtain ⟨v,hv⟩ := liftAlt I n (fun i => (hab i).1) U p hu
    refine ⟨r.comp v, ?_⟩
    rintro i _ ⟨x,rfl⟩
    obtain ⟨t,rfl⟩ := hv i x
    exact ⟨r (v t),⟨t,rfl⟩,congrFun (show δ (p (v t)) = q (r (v t)) from (v t).property).symm i⟩
  obtain ⟨f,hf⟩ := liftFamily a
  obtain ⟨g,hg⟩ := liftFamily b
  let J := {i : I // ¬ P i}
  let T (j : J) := S j.val
  let p : L →* ∀ j, T j := MonoidHom.pi fun j => π j.val
  have hs : Surjective p := by
    intro x
    obtain ⟨t,ht⟩ := onto (fun i => if h : ¬ P i then x ⟨i,h⟩ else 1)
    refine ⟨t,funext fun j => ?_⟩
    change q t j.val = x j
    simp only [ht, dif_pos j.property]
    rfl
  obtain ⟨V,hv,hk,vp,vg⟩ := restrict_lift p hs (product_perfect (S := T) (fun j => perf j.val)) gen
  obtain ⟨u,hu,proj⟩ := test J T (fun j => perf j.val)
    (fun j k hjk => dis _ _ (fun h => hjk (Subtype.ext h)))
    (fun j => covered_or_residual j.property) V (p.comp V.subtype) hv hk vp vg
  obtain ⟨h,hh⟩ := factor L (V.subtype.comp u) (fun i => congrArg V.subtype (hu i))
  apply assemble L f g h
  let K := f.range ⊔ g.range ⊔ h.range
  let σ (i : I) := (π i).comp K.subtype
  have ontoK (i : I) : Surjective (σ i) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp, Subgroup.range_subtype]
    by_cases hi : P i
    · dsimp only [K]
      rw [Subgroup.map_sup, Subgroup.map_sup]
      apply top_unique
      apply le_trans _ le_sup_left
      rw [← (hab i).2 hi]
      exact sup_le_sup (hf i) (hg i)
    · apply top_unique
      intro y _
      obtain ⟨t,ht⟩ := proj ⟨i,hi⟩ y
      have htV : V.subtype (u t) ∈ (V.subtype.comp u).range := ⟨t,rfl⟩
      exact ⟨V.subtype (u t),(show h.range ≤ K from le_sup_right) (hh htV),ht⟩
  have sep (i j : I) (hij : i ≠ j) (hk : (σ j).ker ≤ (σ i).ker) : False :=
    dis j i hij.symm (iso_of_included_kernels (σ i) (σ j) (ontoK i) (ontoK j) hk)
  have total : Surjective (q.comp K.subtype) := full_product σ perf ontoK sep
  have eq := MonoidHom.range_eq_top.mpr total
  rw [MonoidHom.range_comp, Subgroup.range_subtype] at eq
  have key : K ⊔ q.ker = ⊤ := by rw [← Subgroup.comap_map_eq, eq, Subgroup.comap_top]
  apply frattini_nongenerating (K := K)
  exact top_unique (key.ge.trans (sup_le_sup le_rfl hker))

end OMA.R_arxiv_2309_16252_R3_H2_R1_H3_R1_H3_R3
