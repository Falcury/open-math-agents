import OMAReductions.R_Green21_green_21_variants_fox_kleitman_modular_R3

-- Reduction Green21.green_21.variants.fox_kleitman_modular.R3.H2.R1 of step Green21.green_21.variants.fox_kleitman_modular.R3.H2
-- Credit: @Falcury

namespace OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1

open Finset

-- Only injective tuples with no proper nonempty vanishing weighted subsum
-- need be considered. J labels the distinct values used in the tuple.
def H1 : Prop :=
  ∃ C : ℕ, ∀ (k p : ℕ), p.Prime → ∀ (J : Finset (Fin k)), J.Nonempty → J.card ≤ 3 →
    ∀ b : Fin k → ℤ, (∀ I ⊆ J, (p : ℤ) ∣ ∑ i ∈ I, b i → I = ∅) →
    ∃ col : (ZMod p)ˣ → Fin C, ∀ x : Fin k → (ZMod p)ˣ,
      Set.InjOn x J → (∀ i ∈ J, ∀ j ∈ J, col (x i) = col (x j)) →
      (∀ I ⊂ J, I.Nonempty → ∑ i ∈ I, (b i : ZMod p) * (x i : ZMod p) ≠ 0) →
      ∑ i ∈ J, (b i : ZMod p) * (x i : ZMod p) ≠ 0

def H2 : Prop :=
  ∃ g : ℕ → ℕ, ∀ (k p : ℕ), p.Prime → ∀ (J : Finset (Fin k)), 4 ≤ J.card →
    ∀ b : Fin k → ℤ, (∀ I ⊆ J, (p : ℤ) ∣ ∑ i ∈ I, b i → I = ∅) →
    ∃ col : (ZMod p)ˣ → Fin (g J.card), ∀ x : Fin k → (ZMod p)ˣ,
      Set.InjOn x J → (∀ i ∈ J, ∀ j ∈ J, col (x i) = col (x j)) →
      (∀ I ⊂ J, I.Nonempty → ∑ i ∈ I, (b i : ZMod p) * (x i : ZMod p) ≠ 0) →
      ∑ i ∈ J, (b i : ZMod p) * (x i : ZMod p) ≠ 0

/-- Pull a sum over a subset of labels back to the original indices. -/
lemma pull_sum {k : ℕ} {M : Type} [AddCommMonoid M] (S I : Finset (Fin k))
    (f : Fin k → Fin k) (v : Fin k → M) :
    (∑ j ∈ I, ∑ i ∈ S with f i = j, v i) = ∑ i ∈ S with f i ∈ I, v i := by
  have hm : ∀ i ∈ S.filter (fun i => f i ∈ I), f i ∈ I :=
    fun _ hi => (mem_filter.mp hi).2
  rw [← sum_fiberwise_of_maps_to hm v]
  refine sum_congr rfl fun j hj => ?_
  have he : (S.filter (fun i => f i ∈ I)).filter (fun i => f i = j) =
      S.filter (fun i => f i = j) := by
    ext i
    simp only [mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, h.2.symm ▸ hj⟩, h.2⟩⟩
  rw [he]

lemma pull_nonempty {k : ℕ} {S I : Finset (Fin k)} {f : Fin k → Fin k}
    (hi : I ⊆ S.image f) (hn : I.Nonempty) :
    (S.filter (fun i => f i ∈ I)).Nonempty := by
  obtain ⟨j, hj⟩ := hn
  obtain ⟨i, his, rfl⟩ := mem_image.mp (hi hj)
  exact ⟨i, mem_filter.mpr ⟨his, hj⟩⟩

lemma pull_proper {k : ℕ} {S I : Finset (Fin k)} {f : Fin k → Fin k}
    (hi : I ⊂ S.image f) : S.filter (fun i => f i ∈ I) ⊂ S := by
  refine ⟨filter_subset _ _, fun h => hi.2 ?_⟩
  intro j hj
  obtain ⟨i, his, rfl⟩ := mem_image.mp hj
  exact (mem_filter.mp (h his)).2

theorem main : H1 → H2 → OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3.H2 := by
  classical
  rintro ⟨C, hsmall⟩ ⟨g, hlarge⟩
  let T (k : ℕ) := Finset (Fin k) × (Fin k → Fin k)
  let N (k : ℕ) (t : T k) := C + g (t.1.image t.2).card + 1
  refine ⟨fun k => Fintype.card ((t : T k) → Fin (N k t)), ?_⟩
  intro k p hk hp a ha _hne
  let : Nonempty (Fin k) := ⟨⟨0,hk⟩⟩
  let b (t : T k) (j : Fin k) := ∑ i ∈ t.1 with t.2 i = j, a i
  have aux (t : T k) : ∃ c : (ZMod p)ˣ → Fin (N k t),
      ∀ x : Fin k → (ZMod p)ˣ, Set.InjOn x (t.1.image t.2) →
      (∀ i ∈ t.1.image t.2, ∀ j ∈ t.1.image t.2, c (x i) = c (x j)) →
      (∀ I ⊂ t.1.image t.2, I.Nonempty → ∑ i ∈ I, (b t i : ZMod p) * (x i : ZMod p) ≠ 0) →
      (t.1.image t.2).Nonempty →
      ∑ i ∈ t.1.image t.2, (b t i : ZMod p) * (x i : ZMod p) ≠ 0 := by
    let J := t.1.image t.2
    by_cases hj : J.Nonempty
    · have hcoeff : ∀ I ⊆ J, (p : ℤ) ∣ ∑ i ∈ I, b t i → I = ∅ := by
        intro I hi hd
        unfold b at hd
        rw [pull_sum] at hd
        by_contra hn
        exact (pull_nonempty hi (nonempty_iff_ne_empty.mpr hn)).ne_empty (ha _ hd)
      by_cases h3 : J.card ≤ 3
      · obtain ⟨c, hc⟩ := hsmall k p hp J hj h3 (b t) hcoeff
        have hle : C ≤ N k t := by unfold N; omega
        refine ⟨fun z => Fin.castLE hle (c z), fun x hx hm hs _ => hc x hx ?_ hs⟩
        intro i hi j hj'
        exact Fin.ext (congrArg (@Fin.val (N k t)) (hm i hi j hj'))
      · obtain ⟨c, hc⟩ := hlarge k p hp J (by omega) (b t) hcoeff
        have hle : g J.card ≤ N k t := by unfold N J; omega
        refine ⟨fun z => Fin.castLE hle (c z), fun x hx hm hs _ => hc x hx ?_ hs⟩
        intro i hi j hj'
        exact Fin.ext (congrArg (@Fin.val (N k t)) (hm i hi j hj'))
    · exact ⟨fun _ => ⟨0, Nat.zero_lt_succ _⟩, fun _ _ _ _ h => (hj h).elim⟩
  choose c hc using aux
  let encode := Fintype.equivFin ((t : T k) → Fin (N k t))
  refine ⟨fun z => encode (fun t => c t z), ?_⟩
  intro x hm hz
  let v (i : Fin k) := (a i : ZMod p) * (x i : ZMod p)
  let candidates := (univ : Finset (Finset (Fin k))).filter
    (fun S => S.Nonempty ∧ ∑ i ∈ S, v i = 0)
  have hall : univ ∈ candidates := mem_filter.mpr ⟨mem_univ _, univ_nonempty, hz⟩
  obtain ⟨S, hS, hmin⟩ := exists_min_image candidates Finset.card ⟨_, hall⟩
  obtain ⟨hpos, hzero⟩ := (mem_filter.mp hS).2
  let f : Fin k → Fin k := fun i => Function.invFun x (x i)
  have hrep (i : Fin k) : x (f i) = x i := Function.invFun_eq ⟨i, rfl⟩
  let t : T k := (S, f)
  have hinj : Set.InjOn x (S.image f) := by
    intro i hi j hj hij
    obtain ⟨u, _, rfl⟩ := mem_image.mp hi
    obtain ⟨w, _, rfl⟩ := mem_image.mp hj
    rw [hrep, hrep] at hij
    exact congrArg (Function.invFun x) hij
  have hsum (I : Finset (Fin k)) :
      ∑ j ∈ I, (b t j : ZMod p) * (x j : ZMod p) = ∑ i ∈ S with f i ∈ I, v i := by
    rw [← pull_sum]
    refine sum_congr rfl fun j _ => ?_
    change ((∑ i ∈ S with f i = j, a i : ℤ) : ZMod p) * _ = _
    rw [Int.cast_sum, sum_mul]
    refine sum_congr rfl fun i hi => ?_
    rw [← (mem_filter.mp hi).2, hrep]
  apply hc t x hinj (fun i _ j _ => congrFun (encode.injective (hm i j)) t) _ (hpos.image f)
  · rw [hsum]
    change ∑ i ∈ S with f i ∈ S.image f, v i = 0
    rw [filter_true_of_mem (fun i hi => mem_image_of_mem f hi)]
    exact hzero
  · intro I hi hn he
    rw [hsum] at he
    have hcand : S.filter (fun i => f i ∈ I) ∈ candidates :=
      mem_filter.mpr ⟨mem_univ _, pull_nonempty hi.1 hn, he⟩
    exact (Nat.not_lt_of_ge (hmin _ hcand)) (card_lt_card (pull_proper hi))

end OMA.R_Green21_green_21_variants_fox_kleitman_modular_R3_H2_R1
