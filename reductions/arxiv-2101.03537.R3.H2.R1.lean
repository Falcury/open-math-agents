import OMAReductions.R_arxiv_2101_03537_R3

-- Reduction arxiv-2101.03537.R3.H2.R1 of step arxiv-2101.03537.R3.H2
-- Credit: @Falcury

/-
A bounded-codegree embedding theorem for ordered forests.
In a sparse rectangle with no t-by-t zero submatrix, remove a leaf l.
Before recursing, discard the few candidates for its parent with too few
neighbours in the leaf block. If t such candidates existed, deleting their
neighbourhoods would leave a hole. Each other previously placed vertex
can now forbid only r of the parent's neighbours by the codegree bound.
Isolated vertices need only the ordinary maximum degree bound.

Consequently any obstruction must retain K(2,r) for arbitrarily large
fixed r even after deleting r*t vertices (with constants depending on r).
Split the remainder according to whether large balanced bicliques also
survive deletion. Both cases are open.
-/

namespace OMA.R_arxiv_2101_03537_R3_H2_R1
open Finset OMA.S_arxiv_2101_03537
open OMA.R_arxiv_2101_03537_R3 (adj_lr adj_rl adj_ll adj_rr exists_leaf blocks_in)

-- The leaf induction and conversion back to ordered blocks adapt hom_embed and
-- sparse_forest of the imported reduction. The induction now preserves nonedges.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5a7c212cf6d/reductions/arxiv-2101.03537.R3.lean

lemma cover_small {V W : Type*} [DecidableEq W] (P : Finset V) (r : ℕ) (R : V → W → Prop)
    (h : ∀ v ∈ P, ∃ N : Finset W, N.card ≤ r ∧ ∀ z, R v z → z ∈ N) :
    ∃ U : Finset W, U.card ≤ P.card * r ∧ ∀ v ∈ P, ∀ z, R v z → z ∈ U := by
  classical
  have hh : ∀ v, ∃ N : Finset W, N.card ≤ r ∧ (v ∈ P → ∀ z, R v z → z ∈ N) := by
    intro v
    by_cases hv : v ∈ P
    · obtain ⟨N,hN,hs⟩ := h v hv
      exact ⟨N,hN,fun _ => hs⟩
    · exact ⟨∅,by simp,fun hv' => (hv hv').elim⟩
  choose N hN hR using hh
  refine ⟨P.biUnion N, ?_, fun v hv z hz => mem_biUnion.mpr ⟨v,hv,hR v hv z hz⟩⟩
  calc
    _ ≤ ∑ v ∈ P, (N v).card := card_biUnion_le
    _ ≤ ∑ _v ∈ P, r := sum_le_sum fun v _ => hN v
    _ = _ := by simp

lemma away {W : Type*} [DecidableEq W] (B U : Finset W) (h : U.card < B.card) :
    ∃ y ∈ B, y ∉ U := by
  by_contra! hh
  exact h.not_ge (card_le_card hh)

lemma extend_at {V W : Type*} [DecidableEq V] (H : SimpleGraph V) (G : SimpleGraph W)
    (Q : Finset V) (B : V → Finset W) (l : V) (g : V → W) (y : W)
    (hg : ∀ v ∈ Q.erase l, g v ∈ B v)
    (he : ∀ u ∈ Q.erase l, ∀ v ∈ Q.erase l, G.Adj (g u) (g v) ↔ H.Adj u v)
    (hy : y ∈ B l) (hadj : ∀ v ∈ Q.erase l, G.Adj y (g v) ↔ H.Adj l v) :
    ∃ f : V → W, (∀ v ∈ Q, f v ∈ B v) ∧
      ∀ u ∈ Q, ∀ v ∈ Q, G.Adj (f u) (f v) ↔ H.Adj u v := by
  refine ⟨Function.update g l y, ?_, ?_⟩
  · intro v hv
    by_cases e : v = l
    · subst v; simpa using hy
    · simpa [e] using hg v (mem_erase.mpr ⟨e,hv⟩)
  · intro u hu v hv
    by_cases eu : u = l <;> by_cases ev : v = l
    · subst u; subst v; simp
    · subst u; simpa [ev] using hadj v (mem_erase.mpr ⟨ev,hv⟩)
    · subst v
      rw [G.adj_comm, H.adj_comm]
      simpa [eu] using hadj u (mem_erase.mpr ⟨eu,hu⟩)
    · simpa [eu,ev] using he u (mem_erase.mpr ⟨eu,hu⟩) v (mem_erase.mpr ⟨ev,hv⟩)

set_option maxHeartbeats 1500000 in
lemma codegree_embed {V W : Type*} [Fintype V] [DecidableEq V] [DecidableEq W]
    (H : SimpleGraph V) (G : SimpleGraph W) (hacy : H.IsAcyclic) (w0 : W) (t : ℕ) (ht : 0 < t)
    (D : V → ℕ) (B0 : V → Finset W)
    (hdeg : ∀ u v, ∀ x ∈ B0 u, ∃ N : Finset W, N.card ≤ D v ∧ ∀ y ∈ B0 v, G.Adj x y → y ∈ N)
    (hpair : ∀ u v, H.Adj u v → ∀ X ⊆ B0 u, ∀ Y ⊆ B0 v, t ≤ X.card → t ≤ Y.card →
      ∃ x ∈ X, ∃ y ∈ Y, G.Adj x y)
    (hdisj : ∀ u v, u ≠ v → ∀ x ∈ B0 u, x ∉ B0 v)
    (r : ℕ)
    (hcode : ∀ u v l, ∀ x ∈ B0 u, ∀ y ∈ B0 v, x ≠ y →
      ∃ N : Finset W, N.card ≤ r ∧ ∀ z ∈ B0 l, G.Adj x z → G.Adj y z → z ∈ N) :
    ∀ (k : ℕ) (Q : Finset V) (B : V → Finset W), Q.card = k → (∀ v, B v ⊆ B0 v) →
      (∀ v ∈ Q, k*t + Fintype.card V * D v + t*(Fintype.card V * r) ≤ (B v).card) →
      ∃ g : V → W, (∀ v ∈ Q, g v ∈ B v) ∧
        ∀ u ∈ Q, ∀ v ∈ Q, G.Adj (g u) (g v) ↔ H.Adj u v := by
  classical
  intro k
  induction k with
  | zero =>
    intro Q B hk _ _
    rw [card_eq_zero.mp hk]
    exact ⟨fun _ => w0, by simp, by simp⟩
  | succ k ih =>
    intro Q B hk hB hsize
    obtain ⟨l, hl, hleaf⟩ := exists_leaf H hacy Q (card_pos.mp (by omega))
    simp only [Nat.succ_mul] at hsize
    have hlc := hsize l hl
    have hk' : (Q.erase l).card = k := by rw [card_erase_of_mem hl, hk]; rfl
    by_cases hp : ∃ p ∈ Q, H.Adj l p
    · obtain ⟨p,hp,hlp⟩ := hp
      let d := Fintype.card V * r
      let N (x : W) := (B l).filter (G.Adj x)
      let A := (B p).filter fun x => d < (N x).card
      let Z := (B p).filter fun x => ¬ d < (N x).card
      have hZ : Z.card < t := by
        by_contra! hh
        obtain ⟨X,hX,hXt⟩ := exists_subset_card_eq hh
        let U := X.biUnion N
        have hU : U.card ≤ t*d := calc
          _ ≤ ∑ x ∈ X, (N x).card := card_biUnion_le
          _ ≤ ∑ _x ∈ X, d := sum_le_sum fun x hx => le_of_not_gt (mem_filter.mp (hX hx)).2
          _ = _ := by simp [hXt]
        have hrem : t ≤ (B l \ U).card := by
          have := le_card_sdiff U (B l)
          unfold d at hU
          omega
        obtain ⟨x,hx,y,hy,hxy⟩ := hpair p l hlp.symm X (hX.trans ((filter_subset _ _).trans (hB p)))
          (B l \ U) (sdiff_subset.trans (hB l)) hXt.ge hrem
        exact (mem_sdiff.mp hy).2 (mem_biUnion.mpr
          ⟨x,hx,mem_filter.mpr ⟨(mem_sdiff.mp hy).1,hxy⟩⟩)
      have hAZ : A.card + Z.card = (B p).card := card_filter_add_card_filter_not _
      obtain ⟨g,hg,he⟩ := ih (Q.erase l) (Function.update B p A) hk'
        (by
          intro v
          by_cases hv : v = p
          · subst v; simpa using (filter_subset _ _).trans (hB p)
          · simpa [hv] using hB v)
        (by
          intro v hv
          have hs := hsize v (mem_of_mem_erase hv)
          by_cases e : v = p
          · subst v; simp only [Function.update_self]; omega
          · simp only [Function.update_of_ne e]; omega)
      have hgp : g p ∈ A := by simpa using hg p (mem_erase.mpr ⟨hlp.ne',hp⟩)
      have hgb : ∀ v ∈ Q.erase l, g v ∈ B v := by
        intro v hv
        by_cases e : v = p
        · subst v; exact (mem_filter.mp hgp).1
        · simpa [e] using hg v hv
      let P := (Q.erase l).erase p
      obtain ⟨U,hU,hcov⟩ := cover_small P r (fun v z => z ∈ N (g p) ∧ G.Adj (g v) z) (by
        intro v hv
        obtain ⟨hne,hv'⟩ := mem_erase.mp hv
        obtain ⟨C,hC,hc⟩ := hcode p v l _ (hB p (mem_filter.mp hgp).1)
          _ (hB v (hgb v hv')) (by
            intro e
            exact hdisj p v hne.symm _ (hB p (mem_filter.mp hgp).1) (e.symm ▸ hB v (hgb v hv')))
        exact ⟨C,hC,fun z hz => hc z (hB l (mem_filter.mp hz.1).1) (mem_filter.mp hz.1).2 hz.2⟩)
      obtain ⟨y,hy,hyU⟩ := away (N (g p)) U
        (lt_of_le_of_lt (hU.trans (Nat.mul_le_mul_right r (card_le_univ P))) (mem_filter.mp hgp).2)
      refine extend_at H G Q B l g y hgb he (mem_filter.mp hy).1 ?_
      intro v hv
      by_cases e : v = p
      · subst v; exact iff_of_true (mem_filter.mp hy).2.symm hlp
      · exact iff_of_false (fun h => hyU (hcov v (mem_erase.mpr ⟨e,hv⟩) y ⟨hy,h.symm⟩))
          (fun h => e (hleaf v (mem_of_mem_erase hv) p hp h hlp))
    · obtain ⟨g,hg,he⟩ := ih (Q.erase l) B hk' hB (by
        intro v hv; have := hsize v (mem_of_mem_erase hv); omega)
      obtain ⟨U,hU,hcov⟩ := cover_small (Q.erase l) (D l)
        (fun v z => z ∈ B l ∧ G.Adj (g v) z) (by
          intro v hv
          obtain ⟨C,hC,hc⟩ := hdeg v l _ (hB v (hg v hv))
          exact ⟨C,hC,fun z hz => hc z (hB l hz.1) hz.2⟩)
      have hu := hU.trans (Nat.mul_le_mul_right (D l) (card_le_univ _))
      obtain ⟨y,hy,hyU⟩ := away (B l) U (by omega)
      exact extend_at H G Q B l g y hg he hy fun v hv =>
        iff_of_false (fun h => hyU (hcov v hv y ⟨hy,h.symm⟩))
          (fun h => hp ⟨v,mem_of_mem_erase hv,h⟩)

set_option maxHeartbeats 2500000 in
lemma force_fans (r : ℕ) {a b : ℕ} (H : Bigraph a b) (hacy : (underlyingGraph H).IsAcyclic) :
    ∃ K L : ℕ, 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ¬ (∀ X : Finset (Fin m ⊕ Fin n), X.card ≤ r*t →
          let W := S.disjSum T \ X
          ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ∃ N ⊆ W, r ≤ N.card ∧
            ∀ z ∈ N, (underlyingGraph G).Adj x z ∧ (underlyingGraph G).Adj y z) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false := by
  classical
  obtain ⟨d, hd⟩ : ∃ d, d = a + b + 1 + (a+b)*r + r := ⟨_, rfl⟩
  have hd0 : 0 < d := by omega
  refine ⟨4*(d*d), 4*(d*d), by nlinarith, by positivity, ?_⟩
  intro m n t G S T ht hS hT hav hrow hcol hfam
  by_contra! hno
  have hx : ∃ X : Finset (Fin m ⊕ Fin n), X.card ≤ r*t ∧
      ¬ (let W := S.disjSum T \ X
         ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ∃ N ⊆ W, r ≤ N.card ∧
           ∀ z ∈ N, (underlyingGraph G).Adj x z ∧ (underlyingGraph G).Adj y z) := by
    by_contra h
    exact hfam fun X hX => Classical.byContradiction fun hn => h ⟨X,hX,hn⟩
  obtain ⟨X,hXc,hX⟩ := hx
  let S' := S.filter fun i => Sum.inl i ∉ X
  let T' := T.filter fun j => Sum.inr j ∉ X
  have hS' : S' ⊆ S := filter_subset _ _
  have hT' : T' ⊆ T := filter_subset _ _
  have htd : r*t ≤ d*t := Nat.mul_le_mul_right _ (by omega)
  have hSS : S.card ≤ S'.card + d*t := by
    have h1 : S'.card + (S.filter fun i => ¬ Sum.inl i ∉ X).card = S.card :=
      card_filter_add_card_filter_not _
    have h2 : ((S.filter fun i => ¬ Sum.inl i ∉ X).map
        (Function.Embedding.inl : Fin m ↪ Fin m ⊕ Fin n)).card ≤ X.card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact not_not.mp (mem_filter.mp hi).2
    rw [card_map] at h2
    omega
  have hTT : T.card ≤ T'.card + d*t := by
    have h1 : T'.card + (T.filter fun i => ¬ Sum.inr i ∉ X).card = T.card :=
      card_filter_add_card_filter_not _
    have h2 : ((T.filter fun i => ¬ Sum.inr i ∉ X).map
        (Function.Embedding.inr : Fin n ↪ Fin m ⊕ Fin n)).card ≤ X.card := by
      refine card_le_card fun x hx => ?_
      obtain ⟨i, hi, rfl⟩ := mem_map.mp hx
      exact not_not.mp (mem_filter.mp hi).2
    rw [card_map] at h2
    omega
  -- widths of the blocks
  have hwidth : ∀ s s' e : ℕ, e ≤ d → 4*(d*d)*t ≤ s → s ≤ s' + d*t →
      e * (d*t + d*(s/(4*(d*d)))) ≤ s' := by
    intro s s' e he hs hs'
    have h1 : 4*(d*d)*(s/(4*(d*d))) ≤ s := Nat.mul_div_le _ _
    calc e * (d*t + d*(s/(4*(d*d)))) ≤ d * (d*t + d*(s/(4*(d*d)))) := Nat.mul_le_mul_right _ he
      _ ≤ s' := by
        have h2 : d*t ≤ d*d*t := Nat.mul_le_mul_right t (Nat.le_mul_of_pos_left d hd0)
        have h3 : 4*(d*d)*t = 4*(d*d*t) := by ring
        have h4 : 4*(d*d)*(s/(4*(d*d))) = 4*(d*d*(s/(4*(d*d)))) := by ring
        have h5 : d * (d*t + d*(s/(4*(d*d)))) = d*d*t + d*d*(s/(4*(d*d))) := by ring
        rw [h3] at hs
        rw [h4] at h1
        rw [h5]
        omega
  obtain ⟨R, hRS, hRc, hRo⟩ := blocks_in S' a _ (hwidth S.card S'.card a (by omega) hS hSS)
  obtain ⟨C, hCT, hCc, hCo⟩ := blocks_in T' b _ (hwidth T.card T'.card b (by omega) hT hTT)
  let B : Fin a ⊕ Fin b → Finset (Fin m ⊕ Fin n) :=
    Sum.elim (fun i => (R i).map Function.Embedding.inl) (fun j => (C j).map Function.Embedding.inr)
  let D : Fin a ⊕ Fin b → ℕ :=
    Sum.elim (fun _ => S.card/(4*(d*d))) (fun _ => T.card/(4*(d*d)))
  have hSpos : 0 < S.card := lt_of_lt_of_le (by positivity) hS
  obtain ⟨s0, _⟩ := card_pos.mp hSpos
  have hcardV : Fintype.card (Fin a ⊕ Fin b) = a + b := by simp
  obtain ⟨f, hf, hfG⟩ := codegree_embed (underlyingGraph H) (underlyingGraph G) hacy (Sum.inl s0) t ht D B
    (by
      rintro (i|j) (i'|j') x hx
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        refine ⟨∅, by simp, fun y hy h => ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact absurd h (adj_ll G x y)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        refine ⟨(T.filter fun j => G x j = true).map Function.Embedding.inr, ?_, ?_⟩
        · rw [card_map]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [mul_comm]; exact hrow x (hS' (hRS i hx')))
        · intro y hy h
          obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
          exact mem_map_of_mem _ (mem_filter.mpr ⟨hT' (hCT _ hy'), (adj_lr G x y).1 h⟩)
      · obtain ⟨x, hx', rfl⟩ := mem_map.mp hx
        refine ⟨(S.filter fun i => G i x = true).map Function.Embedding.inl, ?_, ?_⟩
        · rw [card_map]
          exact (Nat.le_div_iff_mul_le (by positivity)).mpr
            (by rw [mul_comm]; exact hcol x (hT' (hCT j hx')))
        · intro y hy h
          obtain ⟨y, hy', rfl⟩ := mem_map.mp hy
          exact mem_map_of_mem _ (mem_filter.mpr ⟨hS' (hRS _ hy'), (adj_rl G y x).1 h⟩)
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        refine ⟨∅, by simp, fun y hy h => ?_⟩
        obtain ⟨y, _, rfl⟩ := mem_map.mp hy
        exact absurd h (adj_rr G x y))
    (by
      have key : ∀ (X : Finset (Fin m ⊕ Fin n)) (Y : Finset (Fin m ⊕ Fin n)) (i : Fin a) (j : Fin b),
          X ⊆ (R i).map Function.Embedding.inl → Y ⊆ (C j).map Function.Embedding.inr →
          t ≤ X.card → t ≤ Y.card → ∃ x ∈ X, ∃ y ∈ Y, (underlyingGraph G).Adj x y := by
        intro X Y i j hX hY hXt hYt
        obtain ⟨X', _, rfl⟩ := subset_map_iff.mp hX
        obtain ⟨Y', _, rfl⟩ := subset_map_iff.mp hY
        rw [card_map] at hXt hYt
        obtain ⟨x, hx, y, hy, hxy⟩ := hno X' Y' hXt hYt
        exact ⟨_, mem_map_of_mem _ hx, _, mem_map_of_mem _ hy,
          (adj_lr G x y).2 (by simpa using hxy)⟩
      rintro (i|j) (i'|j') h X hX Y hY hXt hYt
      · exact absurd h (adj_ll H i i')
      · exact key X Y i j' hX hY hXt hYt
      · obtain ⟨x, hx, y, hy, hxy⟩ := key Y X i' j hY hX hYt hXt
        exact ⟨y, hy, x, hx, hxy.symm⟩
      · exact absurd h (adj_rr H j j'))
    (by
      rintro (i|j) (i'|j') huv x hx hx'
      · obtain ⟨x, h1, rfl⟩ := mem_map.mp hx
        obtain ⟨y, h2, e⟩ := mem_map.mp hx'
        obtain rfl : y = x := Sum.inl.inj e
        rcases lt_or_gt_of_ne (fun e : i = i' => huv (by rw [e])) with h | h
        · exact lt_irrefl _ (hRo _ _ h _ h1 _ h2)
        · exact lt_irrefl _ (hRo _ _ h _ h2 _ h1)
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        obtain ⟨y, _, e⟩ := mem_map.mp hx'
        exact Sum.inr_ne_inl e
      · obtain ⟨x, _, rfl⟩ := mem_map.mp hx
        obtain ⟨y, _, e⟩ := mem_map.mp hx'
        exact Sum.inl_ne_inr e
      · obtain ⟨x, h1, rfl⟩ := mem_map.mp hx
        obtain ⟨y, h2, e⟩ := mem_map.mp hx'
        obtain rfl : y = x := Sum.inr.inj e
        rcases lt_or_gt_of_ne (fun e : j = j' => huv (by rw [e])) with h | h
        · exact lt_irrefl _ (hCo _ _ h _ h1 _ h2)
        · exact lt_irrefl _ (hCo _ _ h _ h2 _ h1))
    r (by
      let W := S.disjSum T \ X
      have key : ∀ v, B v ⊆ W := by
        rintro (i|j) z hz
        · obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
          have h1 := mem_filter.mp (hRS i hx)
          exact mem_sdiff.mpr ⟨inl_mem_disjSum.mpr h1.1, h1.2⟩
        · obtain ⟨x, hx, rfl⟩ := mem_map.mp hz
          have h1 := mem_filter.mp (hCT j hx)
          exact mem_sdiff.mpr ⟨inr_mem_disjSum.mpr h1.1, h1.2⟩
      intro u v l x hx y hy hne
      let N := W.filter fun z => (underlyingGraph G).Adj x z ∧ (underlyingGraph G).Adj y z
      refine ⟨N, ?_, fun z hz hxz hyz => mem_filter.mpr ⟨key l hz,hxz,hyz⟩⟩
      by_contra! h
      exact hX ⟨x,key u hx,y,key v hy,hne,N,filter_subset _ _,h.le,fun _ hz => (mem_filter.mp hz).2⟩)
    (a+b) univ B (by simp) (fun _ => Subset.refl _)
    (by
      have hw : ∀ e : ℕ, (a+b)*t + (a+b)*e + t*((a+b)*r) ≤ d*t + d*e := by
        intro e
        have h1 := Nat.mul_le_mul_right t (show a+b+(a+b)*r ≤ d by omega)
        have h2 := Nat.mul_le_mul_right e (show a+b ≤ d by omega)
        nlinarith only [h1,h2]
      rintro (i|j) _
      · rw [hcardV]
        simpa [B, D, hRc] using hw (S.card/(4*(d*d)))
      · rw [hcardV]
        simpa [B, D, hCc] using hw (T.card/(4*(d*d))))
  have hl : ∀ i, ∃ x ∈ R i, f (.inl i) = .inl x := by
    intro i
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inl i) (mem_univ _))
    exact ⟨x, hx, h.symm⟩
  have hr : ∀ j, ∃ y ∈ C j, f (.inr j) = .inr y := by
    intro j
    obtain ⟨x, hx, h⟩ := mem_map.mp (hf (.inr j) (mem_univ _))
    exact ⟨x, hx, h.symm⟩
  choose p hp hp' using hl
  choose q hq hq' using hr
  refine hav ⟨p, q, fun i j h => hRo i j h _ (hp i) _ (hp j),
    fun i j h => hCo i j h _ (hq i) _ (hq j), fun i j => ?_⟩
  have h := hfG (.inl i) (mem_univ _) (.inr j) (mem_univ _)
  rw [hp', hq', adj_lr, adj_lr] at h
  exact Bool.eq_iff_iff.mpr h

lemma survive {A W : Type*} [DecidableEq W] (S : Finset A) (e : A ↪ W) (X : Finset W)
    (q t L : ℕ) (hX : X.card ≤ q*t) (hS : (L+2*q)*t ≤ S.card) :
    ∃ U ⊆ S, L*t ≤ U.card ∧ S.card ≤ 2*U.card ∧ ∀ x ∈ U, e x ∉ X := by
  let U := S.filter fun x => e x ∉ X
  have h1 : U.card + (S.filter fun x => ¬ e x ∉ X).card = S.card :=
    card_filter_add_card_filter_not _
  have h2 : ((S.filter fun x => ¬ e x ∉ X).map e).card ≤ X.card := by
    refine card_le_card fun z hz => ?_
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
    exact not_not.mp (mem_filter.mp hx).2
  rw [card_map] at h2
  rw [add_mul,mul_assoc] at hS
  exact ⟨U,filter_subset _ _,by omega,by omega,fun _ hx => (mem_filter.mp hx).2⟩

lemma degree_after {A : Type*} (S U : Finset A) (f : A → Bool) (k K : ℕ)
    (hk : k ≤ K) (h : U ⊆ S) (hc : S.card ≤ 2*U.card)
    (hd : 2*K * (S.filter fun i => f i = true).card ≤ S.card) :
    k * (U.filter fun i => f i = true).card ≤ U.card := by
  have h0 := Nat.mul_le_mul hk (card_le_card (filter_subset_filter (fun i => f i = true) h))
  rw [mul_assoc] at hd
  omega

/-- Large balanced bicliques remain after every deletion of at most q*t vertices. -/
def H1 : Prop := ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    (∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = false ∧ H i j' = false ∧ H i' j = false) →
    ((∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true)) →
    ∃ q K L : ℕ, 2 ≤ q ∧ 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        ¬ Contains G (bicomplement H) →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        (∀ X : Finset (Fin m ⊕ Fin n), X.card ≤ q*t →
          let W := S.disjSum T \ X
          ∃ A ⊆ W, ∃ B ⊆ W, q ≤ A.card ∧ q ≤ B.card ∧
            ∀ x ∈ A, ∀ y ∈ B, (underlyingGraph G).Adj x y) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false

/-- A balanced biclique is forbidden but pairs with a large common neighborhood
remain after every deletion of at most r*t vertices. -/
def H2 : Prop := ∀ (a b : ℕ) (H : Bigraph a b), (underlyingGraph H).IsAcyclic →
    (∃ i i' j j', i ≠ i' ∧ j ≠ j' ∧ H i j = false ∧ H i j' = false ∧ H i' j = false) →
    ((∃ i₁ i₂ i₃ j₁ j₂, i₁ ≠ i₂ ∧ i₂ ≠ i₃ ∧ i₁ ≠ i₃ ∧ j₁ ≠ j₂ ∧
          H i₁ j₁ = true ∧ H i₂ j₁ = true ∧ H i₂ j₂ = true ∧ H i₃ j₂ = true) ∨
       (∃ j₁ j₂ j₃ i₁ i₂, j₁ ≠ j₂ ∧ j₂ ≠ j₃ ∧ j₁ ≠ j₃ ∧ i₁ ≠ i₂ ∧
          H i₁ j₁ = true ∧ H i₁ j₂ = true ∧ H i₂ j₂ = true ∧ H i₂ j₃ = true)) →
    ∀ q : ℕ, 2 ≤ q → ∃ r K L : ℕ, 2 ≤ r ∧ 2 ≤ K ∧ 0 < L ∧
      ∀ (m n t : ℕ) (G : Bigraph m n) (S : Finset (Fin m)) (T : Finset (Fin n)),
        0 < t → L*t ≤ S.card → L*t ≤ T.card → ¬ Contains G H →
        ¬ Contains G (bicomplement H) →
        (∀ i ∈ S, K * (T.filter fun j => G i j = true).card ≤ T.card) →
        (∀ j ∈ T, K * (S.filter fun i => G i j = true).card ≤ S.card) →
        ¬ (let W := S.disjSum T
           ∃ A ⊆ W, ∃ B ⊆ W, q ≤ A.card ∧ q ≤ B.card ∧
            ∀ x ∈ A, ∀ y ∈ B, (underlyingGraph G).Adj x y) →
        (∀ X : Finset (Fin m ⊕ Fin n), X.card ≤ r*t →
          let W := S.disjSum T \ X
          ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ ∃ N ⊆ W, r ≤ N.card ∧
            ∀ z ∈ N, (underlyingGraph G).Adj x z ∧ (underlyingGraph G).Adj y z) →
        ∃ (U : Finset (Fin m)) (V : Finset (Fin n)),
          t ≤ U.card ∧ t ≤ V.card ∧ ∀ i ∈ U, ∀ j ∈ V, G i j = false

set_option maxHeartbeats 1200000 in
theorem main : H1 → H2 → OMA.R_arxiv_2101_03537_R3.H2 := by
  classical
  intro h₁ h₂ a b H hacy hzero hpath
  obtain ⟨q,K₁,L₁,hq,hK₁,hL₁,balanced⟩ := h₁ a b H hacy hzero hpath
  obtain ⟨r,K₂,L₂,_,_,_,fans⟩ := h₂ a b H hacy hzero hpath q hq
  obtain ⟨K₃,L₃,_,_,small⟩ := force_fans r H hacy
  let K := K₁ + K₂ + K₃
  let L := L₁ + L₂ + L₃
  refine ⟨2*K, L+2*q, by unfold K; omega, by unfold L; omega, ?_⟩
  intro m n t G S T ht hS hT hav hbc hr hc _
  by_cases hb : ∀ X : Finset (Fin m ⊕ Fin n), X.card ≤ q*t →
      let W := S.disjSum T \ X
      ∃ A ⊆ W, ∃ B ⊆ W, q ≤ A.card ∧ q ≤ B.card ∧
        ∀ x ∈ A, ∀ y ∈ B, (underlyingGraph G).Adj x y
  · have hk : K₁ ≤ 2*K := by unfold K; omega
    have hl := Nat.mul_le_mul_right t (show L₁ ≤ L+2*q by unfold L; omega)
    exact balanced m n t G S T ht (hl.trans hS) (hl.trans hT) hav hbc
      (fun i hi => (Nat.mul_le_mul_right _ hk).trans (hr i hi))
      (fun j hj => (Nat.mul_le_mul_right _ hk).trans (hc j hj)) hb
  obtain ⟨X,hX⟩ := not_forall.mp hb
  obtain ⟨hx,hn⟩ := Classical.not_imp.mp hX
  obtain ⟨U,hU,hUl,hUc,hUx⟩ := survive S Function.Embedding.inl X q t L hx hS
  obtain ⟨V,hV,hVl,hVc,hVx⟩ := survive T Function.Embedding.inr X q t L hx hT
  have hsub : U.disjSum V ⊆ S.disjSum T \ X := by
    rintro (x|y) h
    · have h' := inl_mem_disjSum.mp h
      exact mem_sdiff.mpr ⟨inl_mem_disjSum.mpr (hU h'),hUx x h'⟩
    · have h' := inr_mem_disjSum.mp h
      exact mem_sdiff.mpr ⟨inr_mem_disjSum.mpr (hV h'),hVx y h'⟩
  have hrow : ∀ k ≤ K, ∀ i ∈ U, k * (V.filter fun j => G i j = true).card ≤ V.card :=
    fun k hk i hi => degree_after T V (G i) k K hk hV hVc (hr i (hU hi))
  have hcol : ∀ k ≤ K, ∀ j ∈ V, k * (U.filter fun i => G i j = true).card ≤ U.card :=
    fun k hk j hj => degree_after S U (fun i => G i j) k K hk hU hUc (hc j (hV hj))
  have hk₂ : K₂ ≤ K := by unfold K; omega
  have hk₃ : K₃ ≤ K := by unfold K; omega
  have hl₂ := Nat.mul_le_mul_right t (show L₂ ≤ L by unfold L; omega)
  have hl₃ := Nat.mul_le_mul_right t (show L₃ ≤ L by unfold L; omega)
  by_contra hno
  apply hno
  refine fans m n t G U V ht (hl₂.trans hUl) (hl₂.trans hVl) hav hbc
    (hrow K₂ hk₂) (hcol K₂ hk₂) ?_ ?_
  · rintro ⟨A,hA,B,hB,hAc,hBc,he⟩
    exact hn ⟨A,hA.trans hsub,B,hB.trans hsub,hAc,hBc,he⟩
  · by_contra hfan
    exact hno (small m n t G U V ht (hl₃.trans hUl) (hl₃.trans hVl) hav
      (hrow K₃ hk₃) (hcol K₃ hk₃) hfan)

end OMA.R_arxiv_2101_03537_R3_H2_R1
