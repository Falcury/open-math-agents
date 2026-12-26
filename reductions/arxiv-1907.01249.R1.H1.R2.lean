import OMAReductions.R_arxiv_1907_01249_R1

-- Reduction arxiv-1907.01249.R1.H1.R2 of step arxiv-1907.01249.R1.H1
-- Credit: @Falcury

/-!
# Inclusion-exclusion for unrestricted prime walks

Use one color per vertex and one per desired difference. For each mask s, iterate
the transfer operator that permits a move iff all colors of the move belong to s.
This counts walks with arbitrary repetitions, including loops. The alternating
sum extracts exactly the walks using every color. We prove the support implication
directly by peeling off the first step, without expanding a sum over all words.

The endpoint filters come from summing the differences modulo four: changing
an even difference's sign does not change it modulo four, so the displacement
is congruent to n(n-1). The two tests thus concern different endpoint blocks
of the transfer power. The total number of colors is odd, so each full cover
contributes with negative sign. Only nonvanishing is required.
-/

namespace OMA.R_arxiv_1907_01249_R1_H1_R2

open OMA.S_arxiv_1907_01249

lemma cancel {K : Type} [Fintype K] [DecidableEq K] (S : Finset K) (b : ℤ)
    (x : K) (hx : x ∉ S) :
    (∑ s : Finset K, if S ⊆ s then (-1 : ℤ)^s.card * b else 0) = 0 := by
  let flip := fun s : Finset K => if x ∈ s then s.erase x else insert x s
  apply Finset.sum_ninvolution flip
  · intro s
    by_cases h : x ∈ s
    · have h' : S ⊆ s.erase x ↔ S ⊆ s := by
        exact ⟨fun he => he.trans (Finset.erase_subset _ _),
          fun he y hy => Finset.mem_erase.mpr ⟨by rintro rfl; contradiction,he hy⟩⟩
      simp only [flip, if_pos h, h']
      rw [show s.card = (s.erase x).card + 1 from (Finset.card_erase_add_one h).symm, pow_succ]
      split <;> ring
    · have h' : S ⊆ insert x s ↔ S ⊆ s := by
        refine ⟨fun he y hy => ?_, fun he => he.trans (Finset.subset_insert _ _)⟩
        rcases Finset.mem_insert.mp (he hy) with rfl | hys
        · contradiction
        · exact hys
      simp only [flip, if_neg h, h', Finset.card_insert_of_notMem h, pow_succ]
      split <;> ring
  · intro s _ e
    have := congrArg (fun t => x ∈ t) e
    by_cases h : x ∈ s <;> simp [flip,h] at this
  · intro s
    exact Finset.mem_univ _
  · intro s
    by_cases h : x ∈ s
    · simp [flip,h,Finset.insert_erase h]
    · simp [flip,h]

lemma extract {K V : Type} [Fintype K] [DecidableEq K] [Fintype V]
    (mark : V → V → Finset K) (last : V → ℤ) (r : ℕ) (u : V) (S : Finset K)
    (hn : (∑ s : Finset K, if S ⊆ s then (-1 : ℤ)^s.card *
       (((fun (g : V → ℤ) i => ∑ j : V, if mark i j ⊆ s then g j else 0)^[r] last) u)
       else 0) ≠ 0) :
    ∃ f : Fin (r+1) → V, f 0 = u ∧ ∀ x : K, x ∈ S ∨
      ∃ i : Fin r, x ∈ mark (f i.castSucc) (f i.succ) := by
  induction r generalizing u S with
  | zero =>
    refine ⟨fun _ => u, rfl, fun x => Or.inl ?_⟩
    by_contra hx
    exact hn (cancel S (last u) x hx)
  | succ r ih =>
    let T := fun (s : Finset K) (g : V → ℤ) i => ∑ j : V, if mark i j ⊆ s then g j else 0
    have hh : (∑ j : V, ∑ s : Finset K, if S ∪ mark u j ⊆ s then
        (-1 : ℤ)^s.card * (T s)^[r] last j else 0) ≠ 0 := by
      rw [Finset.sum_comm]
      apply ne_of_eq_of_ne _ hn
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Function.iterate_succ_apply']
      by_cases h : S ⊆ s
      · simp only [T, Finset.union_subset_iff, h, true_and, if_true, Finset.mul_sum, mul_ite, mul_zero]
      · simp [Finset.union_subset_iff, h]
    obtain ⟨j,_,hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hh
    obtain ⟨f,hf,hcov⟩ := ih j (S ∪ mark u j) hj
    refine ⟨Fin.cons u f, rfl, fun x => ?_⟩
    rcases hcov x with h | ⟨i,hi⟩
    · rcases Finset.mem_union.mp h with h | h
      · exact Or.inl h
      · right
        refine ⟨0, ?_⟩
        simpa [hf] using h
    · right
      refine ⟨i.succ, ?_⟩
      simpa only [← Fin.succ_castSucc, Fin.cons_succ] using hi

lemma from_cover {m : ℕ} (f : Fin (m+1) → Fin (m+1))
    (cov : ∀ x : Fin (m+1) ⊕ Fin m, x ∈ ({Sum.inl (f 0)} : Finset _) ∨
      ∃ i : Fin m, x ∈ (fun i j : Fin (m+1) => insert (Sum.inl j)
        ((Finset.univ.filter (fun k : Fin m =>
          Int.natAbs ((oddPrime j.val : ℤ) - oddPrime i.val) = 2*(k.val+1))).image
            (Sum.inr : Fin m → Fin (m+1) ⊕ Fin m))) (f i.castSucc) (f i.succ)) :
    ∃ σ : Equiv.Perm (Fin (m+1)), IsElegantPath (m+1) σ := by
  have onto : Function.Surjective f := by
    intro u
    have := cov (.inl u)
    simp only [Finset.mem_singleton, Sum.inl.injEq, Finset.mem_insert, Finset.mem_image,
      reduceCtorEq, and_false, exists_const_iff, or_false] at this
    rcases this with e | ⟨i,e⟩
    · exact ⟨0,e.symm⟩
    · exact ⟨i.succ,e.symm⟩
  let D := fun i : Fin m =>
    Int.natAbs ((oddPrime (f i.succ).val : ℤ) - oddPrime (f i.castSucc).val)
  have gaps : ∀ k : Fin m, ∃ i, D i = 2*(k.val+1) := by
    intro k
    simpa [D] using cov (.inr k)
  choose g hg using gaps
  have inj : Function.Injective g := by
    intro i j he
    have h := hg i
    rw [he, hg j] at h
    exact Fin.ext (by omega)
  have sur : Function.Surjective g := Finite.injective_iff_surjective.mp inj
  refine ⟨Equiv.ofBijective f ⟨Finite.injective_iff_surjective.mpr onto,onto⟩, ?_⟩
  ext d
  constructor
  · rintro ⟨i,j,hij,rfl⟩
    let a : Fin m := ⟨i.val,by omega⟩
    obtain ⟨k,hk⟩ := sur a
    refine ⟨k.val+1,by omega,by omega,?_⟩
    have h := hg k
    unfold D at h
    rw [hk, show a.succ = j by ext; simp [a,hij], show a.castSucc = i from rfl] at h
    exact h
  · rintro ⟨k,hlo,hhi,rfl⟩
    let a : Fin m := ⟨k-1,by omega⟩
    refine ⟨(g a).castSucc,(g a).succ,rfl,?_⟩
    have h := hg a
    rw [show a.val+1 = k by simp [a]; omega] at h
    exact h.symm

/-- Equal endpoint residues modulo four for 4a vertices. -/
def H1 : Prop :=
  ∀ m : ℕ, 6 ≤ m+1 → (m+1) % 4 = 0 →
    (∑ u : Fin (m+1), ∑ s : Finset (Fin (m+1) ⊕ Fin m),
      if ({Sum.inl u} : Finset _) ⊆ s then (-1 : ℤ)^s.card *
        (((fun (g : Fin (m+1) → ℤ) i => ∑ j : Fin (m+1),
            if (fun i j : Fin (m+1) => insert (Sum.inl j)
        ((Finset.univ.filter (fun k : Fin m =>
          Int.natAbs ((oddPrime j.val : ℤ) - oddPrime i.val) = 2*(k.val+1))).image
            (Sum.inr : Fin m → Fin (m+1) ⊕ Fin m))) i j ⊆ s then g j else 0)^[m]
            (fun v => if oddPrime u.val % 4 = oddPrime v.val % 4 then 1 else 0)) u)
      else 0) ≠ 0

/-- Opposite endpoint residues modulo four for 4a + 2 vertices. -/
def H2 : Prop :=
  ∀ m : ℕ, 6 ≤ m+1 → (m+1) % 4 = 2 →
    (∑ u : Fin (m+1), ∑ s : Finset (Fin (m+1) ⊕ Fin m),
      if ({Sum.inl u} : Finset _) ⊆ s then (-1 : ℤ)^s.card *
        (((fun (g : Fin (m+1) → ℤ) i => ∑ j : Fin (m+1),
            if (fun i j : Fin (m+1) => insert (Sum.inl j)
        ((Finset.univ.filter (fun k : Fin m =>
          Int.natAbs ((oddPrime j.val : ℤ) - oddPrime i.val) = 2*(k.val+1))).image
            (Sum.inr : Fin m → Fin (m+1) ⊕ Fin m))) i j ⊆ s then g j else 0)^[m]
            (fun v => if oddPrime u.val % 4 ≠ oddPrime v.val % 4 then 1 else 0)) u)
      else 0) ≠ 0

theorem main : H1 → H2 → OMA.R_arxiv_1907_01249_R1.H1 := by
  intro h₁ h₂ n hn he
  obtain _ | m := n
  · omega
  obtain ⟨a,ha⟩ := he
  by_cases h : (m+1) % 4 = 0
  · obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₁ m hn h)
    obtain ⟨f,hf,hcov⟩ := extract (fun i j : Fin (m+1) => insert (Sum.inl j)
        ((Finset.univ.filter (fun k : Fin m =>
          Int.natAbs ((oddPrime j.val : ℤ) - oddPrime i.val) = 2*(k.val+1))).image
            (Sum.inr : Fin m → Fin (m+1) ⊕ Fin m)))
      (fun v => if oddPrime u.val % 4 = oddPrime v.val % 4 then 1 else 0) m u {Sum.inl u} hu
    rw [← hf] at hcov
    exact from_cover f hcov
  · obtain ⟨u,_,hu⟩ := Finset.exists_ne_zero_of_sum_ne_zero (h₂ m hn (by omega))
    obtain ⟨f,hf,hcov⟩ := extract (fun i j : Fin (m+1) => insert (Sum.inl j)
        ((Finset.univ.filter (fun k : Fin m =>
          Int.natAbs ((oddPrime j.val : ℤ) - oddPrime i.val) = 2*(k.val+1))).image
            (Sum.inr : Fin m → Fin (m+1) ⊕ Fin m)))
      (fun v => if oddPrime u.val % 4 ≠ oddPrime v.val % 4 then 1 else 0) m u {Sum.inl u} hu
    rw [← hf] at hcov
    exact from_cover f hcov

end OMA.R_arxiv_1907_01249_R1_H1_R2
