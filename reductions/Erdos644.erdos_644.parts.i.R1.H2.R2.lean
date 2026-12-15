import OMAReductions.R_Erdos644_erdos_644_parts_i_R1
import Mathlib

/-! Critical finite obstructions for the seven-set transversal problem. -/
-- Reduction Erdos644.erdos_644.parts.i.R1.H2.R2 of step Erdos644.erdos_644.parts.i.R1.H2
-- Credit: @Falcury

namespace OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R2

open Finset

-- The Bollobás set-pairs bound with two (possibly different) size caps.
def H1 : Prop :=
  ∀ (V : Type) (k b : ℕ) (G : Finset (Finset V)) (T : Finset V → Finset V),
    (∀ e ∈ G, e.card ≤ k ∧ (T e).card ≤ b ∧ Disjoint e (T e)) →
    (∀ e ∈ G, ∀ f ∈ G, f ≠ e → ∃ z ∈ T e, z ∈ f) →
    G.card ≤ (k+b).choose k

-- A bounded critical system on more than 7⌊b/3⌋ vertices, with every pair
-- lying on a minimum cover, should exhibit a seven-edge obstruction.
def H2 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ K : ℕ, ∀ k ≥ K, ∀ (V : Type) [DecidableEq V]
    (U : Finset V) (G : Finset (Finset V)) (T : Finset V → Finset V),
    let b := (3*m+4)*k/(4*m)
    U = G.biUnion id → 7*(b/3) < U.card → G.card ≤ (k+b).choose k →
    (∀ e ∈ G, e.Nonempty ∧ e.card ≤ k ∧ T e ⊆ U ∧ (T e).card = b ∧ Disjoint e (T e)) →
    (∀ e ∈ G, ∀ f ∈ G, f ≠ e → ∃ z ∈ T e, z ∈ f) →
    (∀ x ∈ U, ∀ y ∈ U, x ≠ y → ∃ S : Finset V, S.card ≤ b+1 ∧ x ∈ S ∧ y ∈ S ∧
      ∀ e ∈ G, ∃ z ∈ S, z ∈ e) →
    ¬ (G : Set (Finset V)).HasFiniteTransversal b →
    ∃ E : Finset (Finset V), E ⊆ G ∧ E.card ≤ 7 ∧ ¬ (E : Set (Finset V)).HasFiniteTransversal 2

-- uses note #479223 (@SantaDemolisher), the lower conjunct of the parent step.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/reductions/Erdos644.erdos_644.parts.i.R1.H2.R1.lean#L32-L47 (via LTS Wiki)
lemma exists_few_misses {N k t : ℕ} (E : Finset (Finset (Fin N)))
    (hunif : ∀ e ∈ E, e.card = k) (h : E.card * (N-k) < N*t) :
    ∃ x : Fin N, (E.filter (fun e => x ∉ e)).card < t := by
  classical
  by_contra! bad
  have bound := Finset.card_nsmul_le_card_nsmul (r := fun (x : Fin N) (e : Finset (Fin N)) => x ∉ e)
    (s := Finset.univ) (t := E) (m := t) (n := N-k)
    (fun x _ => bad x) (by
      intro e he
      have eq : (Finset.univ : Finset (Fin N)).bipartiteBelow (fun x (a : Finset (Fin N)) => x ∉ a) e = eᶜ := by
        ext x
        simp
      rw [eq, Finset.card_compl, Fintype.card_fin, hunif e he]
      exact le_rfl)
  simp only [Finset.card_univ, Fintype.card_fin, smul_eq_mul] at bound
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/reductions/Erdos644.erdos_644.parts.i.R1.H2.R1.lean#L49-L90 (via LTS Wiki)
lemma seven_set_lower (m : ℕ) (_hm : 1 ≤ m) : ∃ K : ℕ, ∀ k : ℕ, K ≤ k →
    ∃ (V : Type) (F : Set (Finset V)),
      (∀ e ∈ F, e.card = k) ∧
      (∀ E : Finset (Finset V), (E : Set (Finset V)) ⊆ F → E.card ≤ 7 →
        ∃ S : Finset V, S.card ≤ 2 ∧ ∀ e ∈ E, ∃ x ∈ S, x ∈ e) ∧
      ∀ T : Finset V, (∀ e ∈ F, ∃ x ∈ T, x ∈ e) → 3 * m * k ≤ 4 * m * T.card + 4 * k := by
  classical
  refine ⟨1, ?_⟩
  intro k hk
  let N := k + (3*k-1)/4
  refine ⟨Fin N, {e | e.card = k}, fun _ h => h, ?_, ?_⟩
  · intro E hE h7
    have uniform : ∀ e ∈ E, e.card = k := fun _ he => hE he
    obtain ⟨x, hx⟩ := exists_few_misses (t := 3) E uniform (by
      have := Nat.mul_le_mul_right (N-k) h7
      dsimp [N] at *
      omega)
    let left := E.filter (fun e => x ∉ e)
    have hleft : left.card ≤ 2 := by simpa [left] using Nat.le_of_lt_succ hx
    obtain ⟨y, hy⟩ := exists_few_misses (t := 1) left
      (fun e he => uniform e (Finset.mem_filter.mp he).1) (by
        have := Nat.mul_le_mul_right (N-k) hleft
        dsimp [N] at *
        omega)
    refine ⟨{x,y}, Finset.card_le_two, ?_⟩
    intro e he
    by_cases hxe : x ∈ e
    · exact ⟨x, by simp, hxe⟩
    · refine ⟨y, by simp, ?_⟩
      by_contra hye
      have hmemb : e ∈ left.filter (fun a => y ∉ a) := by simp [left, he, hxe, hye]
      have := Finset.card_pos.mpr ⟨e, hmemb⟩
      omega
  · intro T hits
    have small : Tᶜ.card < k := by
      by_contra! large
      obtain ⟨e, hsub, hcard⟩ := Finset.exists_subset_card_eq large
      obtain ⟨x, hxT, hxe⟩ := hits e hcard
      exact (Finset.mem_compl.mp (hsub hxe)) hxT
    rw [Finset.card_compl, Fintype.card_fin] at small
    have base : 3*k ≤ 4*T.card := by dsimp [N] at small; omega
    nlinarith [Nat.mul_le_mul_left m base]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/88b34d8a2fbade5183c1a1119a6c27006a3119f2/reductions/Erdos644.erdos_644.parts.i.R1.H2.R1.lean#L93-L141 (via LTS Wiki)
private theorem finiteWitness {V : Type} (b : ℕ) (F : Set (Finset V))
    (bad : ¬ F.HasFiniteTransversal b) :
    ∃ G : Finset (Finset V), (G : Set (Finset V)) ⊆ F ∧
      ¬ (G : Set (Finset V)).HasFiniteTransversal b := by
  classical
  have inhabited : F.Nonempty := by
    by_contra! empty
    exact bad ⟨∅, by simp, by simp [empty]⟩
  obtain ⟨a, ha⟩ := inhabited
  induction b generalizing F a with
  | zero =>
    refine ⟨{a}, by simpa, ?_⟩
    rintro ⟨s, hs, cover⟩
    obtain ⟨x, hx, _⟩ := cover a (by simp)
    have := Finset.card_pos.mpr ⟨x, hx⟩
    omega
  | succ b ih =>
    have subBad (x : V) : ¬ ({e ∈ F | x ∉ e} : Set (Finset V)).HasFiniteTransversal b := by
      rintro ⟨s, hs, hit⟩
      refine bad ⟨insert x s, (Finset.card_insert_le x s).trans (by omega), ?_⟩
      intro e he
      by_cases hx : x ∈ e
      · exact ⟨x, by simp, hx⟩
      · obtain ⟨y, hy, ye⟩ := hit e ⟨he,hx⟩
        exact ⟨y, Finset.mem_insert_of_mem hy, ye⟩
    have witnesses (x : V) : ∃ G : Finset (Finset V),
        (G : Set (Finset V)) ⊆ {e ∈ F | x ∉ e} ∧
        ¬ (G : Set (Finset V)).HasFiniteTransversal b := by
      have ex : ∃ e ∈ F, x ∉ e := by
        by_contra! h
        exact bad ⟨{x}, by simp, fun e he => ⟨x, by simp, h e he⟩⟩
      obtain ⟨e, he, hx⟩ := ex
      exact ih _ (subBad x) e ⟨he,hx⟩
    choose piece inside fails using witnesses
    refine ⟨insert a (a.biUnion piece), ?_, ?_⟩
    · intro e he
      rcases Finset.mem_insert.mp he with rfl | he
      · exact ha
      · obtain ⟨x, _, hxe⟩ := Finset.mem_biUnion.mp he
        exact (inside x hxe).1
    · rintro ⟨t, ht, cover⟩
      obtain ⟨x, hx, hxa⟩ := cover a (Finset.mem_insert_self _ _)
      refine fails x ⟨t.erase x, ?_, ?_⟩
      · rw [Finset.card_erase_of_mem hx]
        omega
      · intro e he
        obtain ⟨y, hy, hye⟩ := cover e (Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨x,hxa,he⟩))
        have ne : y ≠ x := fun eq => (inside x he).2 (eq ▸ hye)
        exact ⟨y, Finset.mem_erase.mpr ⟨ne,hy⟩, hye⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30773b93d728e710f61444eab157900a0a71f290/proofs/Erdos644.erdos_644.parts.i.R1.H2.R1.H2.lean#L8-L22 (via LTS Wiki)
private lemma pair_cover {V : Type*} [DecidableEq V] {F : Finset (Finset V)}
    (hne : F.Nonempty) (h : (F : Set (Finset V)).HasFiniteTransversal 2) :
    ∃ x y : V, ∀ e ∈ F, x ∈ e ∨ y ∈ e := by
  obtain ⟨S, hS, hits⟩ := h
  obtain ⟨e, he⟩ := hne
  obtain ⟨x, hx, _⟩ := hits e he
  let : Nonempty V := ⟨x⟩
  have hs : (S.erase x).card ≤ 1 := by rw [card_erase_of_mem hx]; omega
  obtain ⟨y, hy⟩ := card_le_one_iff_subset_singleton.mp hs
  refine ⟨x, y, fun f hf => ?_⟩
  obtain ⟨z, hz, hzf⟩ := hits f hf
  by_cases hzx : z = x
  · exact Or.inl (hzx ▸ hzf)
  · have hzy := mem_singleton.mp (hy (mem_erase.mpr ⟨hzx, hz⟩))
    exact Or.inr (hzy ▸ hzf)

-- Partition into seven colors of capacity ⌊b/3⌋ and use the cyclic Fano lines.
lemma fano_bound {V : Type} [DecidableEq V] {b : ℕ} (U : Finset V) (G : Finset (Finset V))
    (inside : ∀ e ∈ G, e ⊆ U)
    (seven : ∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2)
    (bad : ¬ (G : Set (Finset V)).HasFiniteTransversal b) :
    7*(b/3) < U.card := by
  classical
  by_contra! h
  obtain ⟨p⟩ : Nonempty (↥U ↪ Fin 7 × Fin (b/3)) :=
    Function.Embedding.nonempty_of_card_le (by simpa using h)
  let c (x : V) : Fin 7 := if hx : x ∈ U then (p ⟨x,hx⟩).1 else 0
  let slot (x : V) : ℕ := if hx : x ∈ U then (p ⟨x,hx⟩).2.val else 0
  let C (i : Fin 7) := U.filter fun x => c x = i
  have cap (i : Fin 7) : (C i).card ≤ b/3 := by
    refine le_trans (card_le_card_of_injOn (t := range (b/3)) slot ?_ ?_) (card_range _).le
    · intro x hx
      have hu := (mem_filter.mp (mem_coe.mp hx)).1
      rw [mem_coe, mem_range]
      simpa only [slot, dif_pos hu] using (p ⟨x,hu⟩).2.isLt
    · intro x hx y hy he
      obtain ⟨xu, xc⟩ := mem_filter.mp (mem_coe.mp hx)
      obtain ⟨yu, yc⟩ := mem_filter.mp (mem_coe.mp hy)
      have eq : c x = c y := xc.trans yc.symm
      simp only [c, slot, dif_pos xu, dif_pos yu] at eq he
      exact congrArg Subtype.val (p.injective
        (show p ⟨x,xu⟩ = p ⟨y,yu⟩ from Prod.ext eq (Fin.ext he)))
  let B (i : Fin 7) := C i ∪ C (i+1) ∪ C (i+3)
  have miss (i : Fin 7) : ∃ e ∈ G, ∀ z ∈ B i, z ∉ e := by
    by_contra! meets
    refine bad ⟨B i, ?_, meets⟩
    exact (card_union_le _ _).trans ((Nat.add_le_add
      ((card_union_le _ _).trans (Nat.add_le_add (cap i) (cap (i+1)))) (cap (i+3))).trans
        (by omega))
  choose e he avoids using miss
  let E := univ.image e
  have sub : E ⊆ G := by
    intro a ha
    obtain ⟨i, _, rfl⟩ := mem_image.mp ha
    exact he i
  have small : E.card ≤ 7 := card_image_le.trans (by simp)
  obtain ⟨x,y,hits⟩ := pair_cover ⟨e 0, mem_image_of_mem e (mem_univ _)⟩ (seven E sub small)
  have lines : ∀ a d : Fin 7, ∃ i : Fin 7,
      (a = i ∨ a = i+1 ∨ a = i+3) ∧ (d = i ∨ d = i+1 ∨ d = i+3) := by decide
  obtain ⟨i, hx, hy⟩ := lines (c x) (c y)
  have out (z : V) (hz : c z = i ∨ c z = i+1 ∨ c z = i+3) : z ∉ e i := by
    intro hze
    have hu := inside _ (he i) hze
    apply avoids i z _ hze
    simp only [B, C, mem_union, mem_filter, hu, true_and, or_assoc]
    exact hz
  exact (hits (e i) (mem_image_of_mem e (mem_univ _))).elim (out x hx) (out y hy)

lemma seven_image {V : Type} [DecidableEq V] (f : V → V) (G : Finset (Finset V))
    (seven : ∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2)
    (E : Finset (Finset V)) (sub : E ⊆ G.image (fun e => e.image f)) (small : E.card ≤ 7) :
    (E : Set (Finset V)).HasFiniteTransversal 2 := by
  classical
  have pre (a : Finset V) (ha : a ∈ E) : ∃ e ∈ G, e.image f = a := mem_image.mp (sub ha)
  choose! g hg eq using pre
  have inc : E.image g ⊆ G := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    exact hg a ha
  obtain ⟨S, hS, hit⟩ := seven _ inc (card_image_le.trans small)
  refine ⟨S.image f, card_image_le.trans hS, ?_⟩
  intro a ha
  obtain ⟨x, hx, hxa⟩ := hit (g a) (mem_image_of_mem g ha)
  exact ⟨f x, mem_image_of_mem f hx, (eq a ha) ▸ mem_image_of_mem f hxa⟩

-- A cover of the quotient must use the merged vertex. Its full inverse
-- image costs just one extra point and includes the prescribed pair.
lemma extend_pair {V : Type} [DecidableEq V] {k b : ℕ} (U : Finset V) (G : Finset (Finset V))
    (bounds : ∀ e ∈ G, e ⊆ U ∧ e.card ≤ k)
    (seven : ∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2)
    (bad : ¬ (G : Set (Finset V)).HasFiniteTransversal b)
    (minimal : ∀ (W : Finset V) (H : Finset (Finset V)), W.card + H.card < U.card + G.card →
      (∀ e ∈ H, e ⊆ W ∧ e.card ≤ k) →
      (∀ E : Finset (Finset V), E ⊆ H → E.card ≤ 7 →
        (E : Set (Finset V)).HasFiniteTransversal 2) → (H : Set (Finset V)).HasFiniteTransversal b)
    (x : V) (hx : x ∈ U) (y : V) (hy : y ∈ U) (ne : x ≠ y) :
    ∃ S : Finset V, S.card ≤ b+1 ∧ x ∈ S ∧ y ∈ S ∧ ∀ e ∈ G, ∃ z ∈ S, z ∈ e := by
  let f (z : V) := if z = y then x else z
  let H := G.image (fun e => e.image f)
  have size : (U.erase y).card + H.card < U.card + G.card :=
    Nat.add_lt_add_of_lt_of_le (card_erase_lt_of_mem hy) card_image_le
  have inside (a : Finset V) (ha : a ∈ H) : a ⊆ U.erase y ∧ a.card ≤ k := by
    obtain ⟨e, he, rfl⟩ := mem_image.mp ha
    refine ⟨?_, card_image_le.trans (bounds e he).2⟩
    intro t ht
    obtain ⟨z, hz, rfl⟩ := mem_image.mp ht
    by_cases h : z = y
    · simpa only [f, if_pos h] using mem_erase.mpr ⟨ne,hx⟩
    · simpa only [f, if_neg h] using mem_erase.mpr ⟨h,(bounds e he).1 hz⟩
  obtain ⟨S, hS, hits⟩ := minimal _ _ size inside (seven_image f G seven)
  have liftHit (e : Finset V) (he : e ∈ G) : ∃ z ∈ e, f z ∈ S := by
    obtain ⟨w, hw, hwe⟩ := hits (e.image f) (mem_image_of_mem (fun a => a.image f) he)
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hwe
    exact ⟨z, hz, hw⟩
  have used : x ∈ S := by
    by_contra no
    apply bad
    refine ⟨S,hS,?_⟩
    intro e he
    obtain ⟨z,hz,hf⟩ := liftHit e he
    by_cases h : z = y
    · exact (no (by simpa only [f, if_pos h] using hf)).elim
    · exact ⟨z, by simpa only [f, if_neg h] using hf, hz⟩
  refine ⟨insert y S, (card_insert_le _ _).trans (Nat.succ_le_succ hS),
    mem_insert_of_mem used, mem_insert_self _ _, ?_⟩
  intro e he
  obtain ⟨z,hz,hf⟩ := liftHit e he
  refine ⟨z, mem_insert.mpr ?_, hz⟩
  by_cases h : z = y
  · exact Or.inl h
  · exact Or.inr (by simpa only [f, if_neg h] using hf)

theorem main : H1 → H2 → OMA.R_Erdos644_erdos_644_parts_i_R1.H2 := by
  classical
  intro pairs critical
  refine ⟨?_, seven_set_lower⟩
  intro m hm
  obtain ⟨K, obstruction⟩ := critical m hm
  refine ⟨K, ?_⟩
  intro k hk V F uniform seven
  let b := (3*m+4)*k/(4*m)
  suffices all : F.HasFiniteTransversal b by
    obtain ⟨t, ht, meets⟩ := all
    have pos : 0 < 4*m := by omega
    exact ⟨t, by simpa [Nat.mul_comm] using (Nat.le_div_iff_mul_le pos).mp ht, meets⟩
  by_contra fails
  obtain ⟨A, sub, hA⟩ := finiteWitness b F fails
  -- Both edge deletion and vertex identification decrease this single potential.
  let P (n : ℕ) := ∃ (U : Finset V) (G : Finset (Finset V)), U.card + G.card = n ∧
    (∀ e ∈ G, e ⊆ U ∧ e.card ≤ k) ∧
    (∀ E : Finset (Finset V), E ⊆ G → E.card ≤ 7 →
      (E : Set (Finset V)).HasFiniteTransversal 2) ∧
    ¬ (G : Set (Finset V)).HasFiniteTransversal b
  have init : ∃ n, P n := by
    refine ⟨_, A.biUnion id, A, rfl, ?_, ?_, hA⟩
    · exact fun e he => ⟨fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩, (uniform e (sub he)).le⟩
    · exact fun E hE small => seven E (fun _ he => sub (hE he)) small
  obtain ⟨U, G, eq, bounds, localHit, bad⟩ := Nat.find_spec init
  have minimal (W : Finset V) (H : Finset (Finset V)) (lt : W.card + H.card < U.card + G.card)
      (cap : ∀ e ∈ H, e ⊆ W ∧ e.card ≤ k)
      (sevenH : ∀ E : Finset (Finset V), E ⊆ H → E.card ≤ 7 →
        (E : Set (Finset V)).HasFiniteTransversal 2) :
      (H : Set (Finset V)).HasFiniteTransversal b := by
    by_contra no
    exact Nat.find_min init (lt.trans_eq eq) ⟨W,H,rfl,cap,sevenH,no⟩
  have ground : U = G.biUnion id := by
    by_contra ne
    have inc : G.biUnion id ⊆ U := biUnion_subset_iff_forall_subset.mpr fun e he => (bounds e he).1
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc, Ne.symm ne⟩)
    exact bad (minimal _ G (Nat.add_lt_add_right lt _) (fun e he =>
      ⟨fun x hx => mem_biUnion.mpr ⟨e,he,hx⟩, (bounds e he).2⟩) localHit)
  have nonempty (e : Finset V) (he : e ∈ G) : e.Nonempty := by
    obtain ⟨S, _, hit⟩ := localHit {e} (singleton_subset_iff.mpr he) (by simp)
    obtain ⟨x, _, hx⟩ := hit e (mem_singleton_self _)
    exact ⟨x,hx⟩
  -- Deleting one edge produces a tight blocker, private to that edge.
  have blocker (e : Finset V) (he : e ∈ G) : ∃ T : Finset V, T ⊆ U ∧ T.card = b ∧
      Disjoint e T ∧ ∀ f ∈ G, f ≠ e → ∃ z ∈ T, z ∈ f := by
    obtain ⟨S, hS, hit⟩ := minimal U (G.erase e) (Nat.add_lt_add_left (card_erase_lt_of_mem he) _)
      (fun f hf => bounds f (mem_erase.mp hf).2)
      (fun E hE => localHit E (hE.trans (erase_subset _ _)))
    let T := S ∩ U
    have cap : T.card ≤ b := (card_le_card inter_subset_left).trans hS
    have cross (f : Finset V) (hf : f ∈ G) (ne : f ≠ e) : ∃ z ∈ T, z ∈ f := by
      obtain ⟨z,hz,hzf⟩ := hit f (mem_erase.mpr ⟨ne,hf⟩)
      exact ⟨z, mem_inter.mpr ⟨hz,(bounds _ hf).1 hzf⟩, hzf⟩
    refine ⟨T, inter_subset_right, le_antisymm cap ?_, disjoint_left.mpr ?_, cross⟩
    · by_contra! lt
      obtain ⟨x,hx⟩ := nonempty e he
      refine bad ⟨insert x T, (card_insert_le _ _).trans lt, ?_⟩
      intro f hf
      by_cases h : f = e
      · exact ⟨x,mem_insert_self _ _,h.symm ▸ hx⟩
      obtain ⟨z,hz,hzf⟩ := cross f hf h
      exact ⟨z,mem_insert_of_mem hz,hzf⟩
    · intro z hz hT
      refine bad ⟨T,cap,?_⟩
      intro f hf
      by_cases h : f = e
      · exact ⟨z,hT,h.symm ▸ hz⟩
      exact cross f hf h
  choose! T hT size dis cross using blocker
  have count := pairs V k b G T (fun e he => ⟨(bounds e he).2, (size e he).le, dis e he⟩) cross
  have large := fano_bound U G (fun e he => (bounds e he).1) localHit bad
  obtain ⟨E, hE, small, no⟩ := obstruction k hk V U G T ground large count
    (fun e he => ⟨nonempty e he, (bounds e he).2, hT e he, size e he, dis e he⟩) cross
    (extend_pair U G bounds localHit bad minimal) bad
  exact no (localHit E hE small)

end OMA.R_Erdos644_erdos_644_parts_i_R1_H2_R2
