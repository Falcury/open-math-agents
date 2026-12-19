import OMAReductions.R_wpc_evasiveness_conjecture_R1_H2_R1

-- Reduction wpc-evasiveness-conjecture.R1.H2.R1.H2.R1 of step wpc-evasiveness-conjecture.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H2_R1

open OMA.S_wpc_evasiveness_conjecture Finset
open scoped Classical

/-- Label every graph by an available pair skipped on its path. On
each face with at least two free coordinates, a free direction is absent
among its labels. Induct with the available coordinates S, so that
repeated queries and queries of loops cause no problem. -/
private theorem skipped {n : ℕ} (t : DTree n) (S : Finset (Sym2 (Fin n)))
    (hs : t.depth < S.card) :
    ∃ f : SimpleGraph (Fin n) → Sym2 (Fin n),
      (∀ G, f G ∈ S) ∧
      (∀ G H : SimpleGraph (Fin n), (∀ e, e ≠ f G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
        f G = f H ∧ t.eval G = t.eval H) ∧
      ∀ (T : Finset (Sym2 (Fin n))) (A : SimpleGraph (Fin n)), 1 < T.card →
        ∃ e ∈ T, ∀ G : SimpleGraph (Fin n), (∀ b ∉ T, b ∈ G.edgeSet ↔ b ∈ A.edgeSet) → f G ≠ e := by
  induction t generalizing S with
  | leaf b =>
    obtain ⟨s, hs⟩ := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hs)
    refine ⟨fun _ => s, fun _ => hs, fun _ _ _ => ⟨rfl, rfl⟩, ?_⟩
    intro T A ht
    obtain ⟨e, he, d, hd, hne⟩ := one_lt_card.mp ht
    by_cases h : s = e
    · exact ⟨d, hd, fun _ _ => fun hd' => hne (h.symm.trans hd')⟩
    · exact ⟨e, he, fun _ _ => h⟩
  | node s l r il ir =>
    rw [DTree.depth] at hs
    have hc : S.card ≤ (S.erase s).card + 1 := by
      by_cases h : s ∈ S
      · rw [card_erase_of_mem h]; omega
      rw [erase_eq_of_notMem h]; omega
    obtain ⟨f, hf, pf, af⟩ := il (S.erase s) (by omega)
    obtain ⟨g, hg, pg, ag⟩ := ir (S.erase s) (by omega)
    let z := fun G : SimpleGraph (Fin n) => if s ∈ G.edgeSet then g G else f G
    have hz (G) : z G ∈ S.erase s := by
      unfold z
      split
      · exact hg G
      · exact hf G
    refine ⟨z, fun G => (mem_erase.mp (hz G)).2, ?_, ?_⟩
    · intro G H h
      have hh := h s (mem_erase.mp (hz G)).1.symm
      by_cases hG : s ∈ G.edgeSet
      · have hH := hh.mp hG
        simp only [z, DTree.eval, hG, hH, if_true] at h ⊢
        exact pg G H h
      · have hH := mt hh.mpr hG
        simp only [z, DTree.eval, hG, hH, if_false] at h ⊢
        exact pf G H h
    · intro T A ht
      by_cases h : s ∈ T
      · exact ⟨s, h, fun G _ => (mem_erase.mp (hz G)).1⟩
      by_cases hA : s ∈ A.edgeSet
      · obtain ⟨e, he, hne⟩ := ag T A ht
        refine ⟨e, he, fun G hG => ?_⟩
        rw [show z G = g G by exact if_pos ((hG s h).mpr hA)]
        exact hne G hG
      · obtain ⟨e, he, hne⟩ := af T A ht
        refine ⟨e, he, fun G hG => ?_⟩
        rw [show z G = f G by exact if_neg (mt (hG s h).mp hA)]
        exact hne G hG

private lemma obstruct {n : ℕ} (P : SimpleGraph (Fin n) → Prop) (t : DTree n)
    (ht : ∀ G, t.eval G = true ↔ P G) (depth : t.depth < n.choose 2)
    (rainbow : ∀ f : SimpleGraph (Fin n) → Sym2 (Fin n),
        (∀ G, f G ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset) →
        (∀ G H : SimpleGraph (Fin n), (∀ e, e ≠ f G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
          f G = f H ∧ (P G ↔ P H)) →
        ∃ (T : Finset (Sym2 (Fin n))) (A : SimpleGraph (Fin n)), 1 < T.card ∧
          ∀ e ∈ T, ∃ G : SimpleGraph (Fin n), (∀ b ∉ T, b ∈ G.edgeSet ↔ b ∈ A.edgeSet) ∧ f G = e) : False := by
  obtain ⟨f, hf, hpair, hgap⟩ := skipped t (⊤ : SimpleGraph (Fin n)).edgeFinset (by
    rwa [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin])
  obtain ⟨T, A, htc, hall⟩ := rainbow f hf (fun G H he =>
    ⟨(hpair G H he).1, by rw [← ht G, ← ht H, (hpair G H he).2]⟩)
  obtain ⟨e, he, hne⟩ := hgap T A htc
  obtain ⟨G, hG, eG⟩ := hall e he
  exact hne G hG eG

private lemma fromDual {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (dual : ∀ f : SimpleGraph (Fin n) → Sym2 (Fin n),
        (∀ G, f G ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset) →
        (∀ G H : SimpleGraph (Fin n), (∀ e, e ≠ f G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
          f G = f H ∧ (¬ P Gᶜ ↔ ¬ P Hᶜ)) →
        ∃ (T : Finset (Sym2 (Fin n))) (A : SimpleGraph (Fin n)), 1 < T.card ∧
          ∀ e ∈ T, ∃ G : SimpleGraph (Fin n), (∀ b ∉ T, b ∈ G.edgeSet ↔ b ∈ A.edgeSet) ∧ f G = e) :
    ∀ f : SimpleGraph (Fin n) → Sym2 (Fin n),
        (∀ G, f G ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset) →
        (∀ G H : SimpleGraph (Fin n), (∀ e, e ≠ f G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
          f G = f H ∧ (P G ↔ P H)) →
        ∃ (T : Finset (Sym2 (Fin n))) (A : SimpleGraph (Fin n)), 1 < T.card ∧
          ∀ e ∈ T, ∃ G : SimpleGraph (Fin n), (∀ b ∉ T, b ∈ G.edgeSet ↔ b ∈ A.edgeSet) ∧ f G = e := by
  intro f hf hp
  let g := fun G : SimpleGraph (Fin n) => f Gᶜ
  have hc (G H : SimpleGraph (Fin n)) (e : Sym2 (Fin n)) (h : e ∈ G.edgeSet ↔ e ∈ H.edgeSet) :
      e ∈ Gᶜ.edgeSet ↔ e ∈ Hᶜ.edgeSet := by
    induction e using Sym2.ind with
    | _ u v =>
      change G.Adj u v ↔ H.Adj u v at h
      simp [SimpleGraph.compl_adj, h]
  obtain ⟨T, A, hT, ha⟩ := dual g (fun G => hf Gᶜ) (by
    intro G H he
    obtain ⟨h1, h2⟩ := hp Gᶜ Hᶜ (fun e h => hc G H e (he e h))
    exact ⟨h1, not_congr h2⟩)
  refine ⟨T, Aᶜ, hT, ?_⟩
  intro e he
  obtain ⟨G, hG, hg⟩ := ha e he
  exact ⟨Gᶜ, fun b hb => hc G A b (hG b hb), hg⟩

-- Duality lemma by @jrobert1430-cyber (via LTS Wiki).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a31f404d1aa3b5e378603037cf72d16d40cf5715/reductions/wpc-evasiveness-conjecture.R1.H2.R1.lean#L4793-L4808
private lemma nontrivialMonotone_dual {n : ℕ} (P : SimpleGraph (Fin n) → Prop)
    (hP : NontrivialMonotoneProperty n P) :
    NontrivialMonotoneProperty n (fun G => ¬ P Gᶜ) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro G H ⟨iso⟩
    refine not_congr (hP.1 Gᶜ Hᶜ ⟨⟨iso.toEquiv, ?_⟩⟩)
    intro u v
    simp only [SimpleGraph.compl_adj, iso.toEquiv.injective.ne_iff]
    exact and_congr_right fun _ => not_congr (iso.map_rel_iff (a := u) (b := v))
  · intro G H hGH hG hHc
    exact hG (hP.2.1 Hᶜ Gᶜ (compl_le_compl hGH) hHc)
  · rcases hP.2.2.2 with ⟨G, hG⟩
    exact ⟨Gᶜ, by simpa [compl_compl] using hG⟩
  · rcases hP.2.2.1 with ⟨G, hG⟩
    exact ⟨Gᶜ, by simpa [compl_compl] using hG⟩

/-- Self-dual properties. Every perfect matching of graphs along edges of the
Boolean cube that preserves the property has a face with at least two
free directions in which every free direction occurs as a label. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ q r : ℕ, Nat.Prime q → Nat.Prime r → 2 < r → r < q →
      (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) → n ≠ q * r) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      (∀ G, P G ↔ ¬ P Gᶜ) →
      ∀ f : SimpleGraph (Fin n) → Sym2 (Fin n),
        (∀ G, f G ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset) →
        (∀ G H : SimpleGraph (Fin n), (∀ e, e ≠ f G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
          f G = f H ∧ (P G ↔ P H)) →
        ∃ (T : Finset (Sym2 (Fin n))) (A : SimpleGraph (Fin n)), 1 < T.card ∧
          ∀ e ∈ T, ∃ G : SimpleGraph (Fin n), (∀ b ∉ T, b ∈ G.edgeSet ↔ b ∈ A.edgeSet) ∧ f G = e

/-- Properties rejecting a complementary pair. Every perfect matching of graphs along edges of the
Boolean cube that preserves the property has a face with at least two
free directions in which every free direction occurs as a label. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Odd n → ¬ IsPrimePow n →
    (∀ q r : ℕ, Nat.Prime q → Nat.Prime r → 2 < r → r < q →
      (∃ a : ℕ, q - 1 = 2 ^ a) → (∃ b : ℕ, r - 1 = 2 ^ b) → n ≠ q * r) →
    ∀ P : SimpleGraph (Fin n) → Prop, NontrivialMonotoneProperty n P →
      (∃ G, ¬ P G ∧ ¬ P Gᶜ) →
      ∀ f : SimpleGraph (Fin n) → Sym2 (Fin n),
        (∀ G, f G ∈ (⊤ : SimpleGraph (Fin n)).edgeFinset) →
        (∀ G H : SimpleGraph (Fin n), (∀ e, e ≠ f G → (e ∈ G.edgeSet ↔ e ∈ H.edgeSet)) →
          f G = f H ∧ (P G ↔ P H)) →
        ∃ (T : Finset (Sym2 (Fin n))) (A : SimpleGraph (Fin n)), 1 < T.card ∧
          ∀ e ∈ T, ∃ G : SimpleGraph (Fin n), (∀ b ∉ T, b ∈ G.edgeSet ↔ b ∈ A.edgeSet) ∧ f G = e

theorem main : H1 → H2 → OMA.R_wpc_evasiveness_conjecture_R1_H2_R1.H2 := by
  intro h1 h2 n hn ho hnp no P hP t ht
  by_contra! hlt
  by_cases h : ∀ G, P G ↔ ¬ P Gᶜ
  · exact obstruct P t ht hlt (h1 n hn ho hnp no P hP h)
  by_cases hd : ∃ G, ¬ P G ∧ ¬ P Gᶜ
  · exact obstruct P t ht hlt (h2 n hn ho hnp no P hP hd)
  have hacc : ∃ G, P G ∧ P Gᶜ := by
    by_contra! hnone
    apply h
    intro G
    constructor
    · exact hnone G
    intro hh
    by_contra hneg
    exact hd ⟨G, hneg, hh⟩
  obtain ⟨G, hG, hc⟩ := hacc
  have hD : ∃ H, ¬ (¬ P Hᶜ) ∧ ¬ (¬ P Hᶜᶜ) :=
    ⟨G, not_not.mpr hc, not_not.mpr (by simpa using hG)⟩
  exact obstruct P t ht hlt
    (fromDual P (h2 n hn ho hnp no (fun H => ¬ P Hᶜ) (nontrivialMonotone_dual P hP) hD))

end OMA.R_wpc_evasiveness_conjecture_R1_H2_R1_H2_R1
