import OMAReductions.R_Erdos812_erdos_812_parts_ii_R1
-- Credit: @Falcury
import Mathlib
open Finset SimpleGraph
open scoped Classical
namespace OMA.R_Erdos812_erdos_812_parts_ii_R1_H2_R1

variable {V : Type} {n L : ℕ}

/-- A clique-free graph has no larger cliques either. -/
lemma small {G : SimpleGraph V} (h : G.CliqueFree n) {C : Finset V} (hc : G.IsClique C) :
    C.card < n := by
  by_contra! hle
  obtain ⟨S,hs,sz⟩ := exists_subset_card_eq hle
  exact h S ⟨SimpleGraph.IsClique.subset (show (S : Set V) ⊆ C from hs) hc,sz⟩

/-- Obstructions to adding simultaneous true twins.
It suffices to include small sets that extend to a large clique,
together with all cliques of size L. -/
lemma extend (G : SimpleGraph V) (red : G.CliqueFree n) (blue : Gᶜ.CliqueFree n)
    (U : Finset V) (L : ℕ)
    (short : ∀ B ⊆ U, 2 ≤ B.card → B.card < L →
      ∀ C : Finset V, B ⊆ C → G.IsClique C → C.card + B.card ≤ n)
    (stop : ∀ B ⊆ U, B.card = L → ¬ G.IsClique B) :
    ∃ H : SimpleGraph (V ⊕ ↥U), H.CliqueFree (n+1) ∧ Hᶜ.CliqueFree n := by
  let f : V ⊕ ↥U → V := Sum.elim id Subtype.val
  let H := SimpleGraph.fromRel (fun i j => f i = f j ∨ G.Adj (f i) (f j))
  have edge {i j : V ⊕ ↥U} (hne : i ≠ j) :
      H.Adj i j ↔ f i = f j ∨ G.Adj (f i) (f j) := by
    change i ≠ j ∧ ((_ ∨ _) ∨ (_ ∨ _)) ↔ _
    exact ⟨fun h => h.2.elim id (Or.imp Eq.symm G.adj_symm), fun h => ⟨hne, Or.inl h⟩⟩
  refine ⟨H,?_,?_⟩
  · intro T hT
    let A := T.toLeft
    let D : Finset V := T.toRight.image (fun i : ↥U => i.val)
    let C := A ∪ D
    let B := A ∩ D
    have hc : G.IsClique C := by
      have pre (x : V) (hx : x ∈ C) : ∃ i ∈ T, f i = x := by
        rcases mem_union.mp hx with ha|hd
        · exact ⟨.inl x,mem_toLeft.mp ha,rfl⟩
        obtain ⟨i,hi,rfl⟩ := mem_image.mp hd
        exact ⟨.inr i,mem_toRight.mp hi,rfl⟩
      intro x hx y hy hne
      obtain ⟨i,hi,rfl⟩ := pre x hx
      obtain ⟨j,hj,rfl⟩ := pre y hy
      have hij : i ≠ j := fun e => hne (congrArg f e)
      exact ((edge hij).mp (hT.1 hi hj hij)).resolve_left hne
    have bu : B ⊆ U := by
      intro x hx
      obtain ⟨i,_,rfl⟩ := mem_image.mp (mem_inter.mp hx).2
      exact i.property
    have bc : B ⊆ C := inter_subset_left.trans subset_union_left
    have sz : C.card + B.card = n+1 := by
      rw [show C.card + B.card = A.card + D.card from card_union_add_card_inter A D,
        show D.card = T.toRight.card from card_image_of_injective T.toRight (f := fun i : ↥U => i.val) Subtype.val_injective,
        card_toLeft_add_card_toRight, hT.2]
    have hlt : B.card < L := by
      by_contra! h
      obtain ⟨E,he,hE⟩ := exists_subset_card_eq h
      exact stop E (he.trans bu) hE (SimpleGraph.IsClique.subset (show (E : Set V) ⊆ C from he.trans bc) hc)
    have bs := small red hc
    exact (by have := short B bu (by omega) hlt C bc hc; omega)
  · intro T hT
    have aux (i) (hi : i ∈ T) (j) (hj : j ∈ T) (hne : i ≠ j) :
        f i ≠ f j ∧ ¬ G.Adj (f i) (f j) := by
      exact not_or.mp (fun h => ((compl_adj H i j).mp (hT.1 hi hj hne)).2 ((edge hne).mpr h))
    apply blue (T.image f)
    refine ⟨?_,(card_image_of_injOn (fun i hi j hj e =>
      Classical.byContradiction fun h => (aux i hi j hj h).1 e)).trans hT.2⟩
    intro x hx y hy hne
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
    exact (compl_adj G _ _).mpr (aux i hi j hj (fun e => hne (congrArg f e)))

section Rounding
variable [Fintype V] [DecidableEq V]
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10982efb1939ef658088c0a32488198fc3072cb9/reductions/mo-460921.R1.lean#L16-L128 (via LTS Wiki)
-- Adapted from @Deldor14. Delete vertices rather than requiring graph domination.
private noncomputable def cost (F : Finset (Finset V)) (x : V → ℝ) :=
  (∑ v, x v) + ∑ B∈F, ∏ v∈B, (1-x v)

private lemma interpolate (F : Finset (Finset V)) (x : V → ℝ) (a : V) :
    cost F x = (1-x a)*cost F (Function.update x a 0) + x a*cost F (Function.update x a 1) := by
  classical
  let z := Function.update x a 0
  let o := Function.update x a 1
  have side (B : Finset V) (v) : v∈B.erase a → z v=x v ∧ o v=x v := by
    intro h;simp [z,o,Function.update_of_ne (ne_of_mem_erase h)]
  have sumPart : ∑ v, x v = (1-x a)*(∑ v, z v) + x a*(∑ v, o v) := by
    rw [mul_sum,mul_sum,←sum_add_distrib]
    apply sum_congr rfl;intro v _
    by_cases h : v=a
    · subst v;simp [z,o]
    · simp [z,o,Function.update_of_ne h];ring
  have row (B : Finset V) : (∏ v∈B, (1-x v)) =
      (1-x a)*(∏ v∈B, (1-z v)) + x a*(∏ v∈B, (1-o v)) := by
    by_cases mem : a∈B
    · rw [←mul_prod_erase B (fun v => 1-x v) mem,←mul_prod_erase B (fun v => 1-z v) mem,
          ←mul_prod_erase B (fun v => 1-o v) mem]
      have ez : (∏ v∈B.erase a, (1-z v))=∏ v∈B.erase a,(1-x v) :=
        prod_congr rfl (fun v h => by rw [(side B v h).1])
      simp [ez,z,o]
    · have h (v) (hv : v∈B) : v≠a := fun eq => mem (eq ▸ hv)
      have ez : (∏ v∈B, (1-z v))=∏ v∈B,(1-x v) := prod_congr rfl (fun v hv => by simp [z,Function.update_of_ne (h v hv)])
      have eo : (∏ v∈B, (1-o v))=∏ v∈B,(1-x v) := prod_congr rfl (fun v hv => by simp [o,Function.update_of_ne (h v hv)])
      rw [ez,eo];ring
  change _ = (1-x a)*cost F z + x a*cost F o
  unfold cost
  rw [mul_add,mul_add,sumPart,show (∑ B∈F, ∏ v∈B, (1-x v)) =
    (1-x a)*(∑ B∈F, ∏ v∈B, (1-z v)) + x a*(∑ B∈F, ∏ v∈B, (1-o v)) by
      rw [mul_sum,mul_sum,←sum_add_distrib];exact sum_congr rfl (fun B _ => row B)]
  ring

private lemma round_coords (F : Finset (Finset V)) (s : Finset V) (x : V → ℝ)
    (bounds : ∀ v, 0≤x v ∧ x v≤1) :
    ∃ q : V → ℝ, (∀ v∈s, q v=0 ∨ q v=1) ∧ (∀ v∉s, q v=x v) ∧ cost F q ≤ cost F x := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => exact ⟨x,by simp,by simp,le_rfl⟩
  | @insert a s ha ih =>
    have step : ∃ t : ℝ, (t=0 ∨ t=1) ∧ cost F (Function.update x a t) ≤ cost F x := by
      let z := cost F (Function.update x a 0)
      let o := cost F (Function.update x a 1)
      have eq : cost F x=(1-x a)*z+x a*o := interpolate F x a
      rcases le_total z o with h|h
      · exact ⟨0,Or.inl rfl,by change z ≤ _;rw [eq];nlinarith [mul_nonneg (bounds a).1 (sub_nonneg.mpr h)]⟩
      · exact ⟨1,Or.inr rfl,by change o ≤ _;rw [eq];nlinarith [mul_nonneg (sub_nonneg.mpr (bounds a).2) (sub_nonneg.mpr h)]⟩
    obtain ⟨t,ht,le⟩ := step
    obtain ⟨q,hq,out,better⟩ := ih (Function.update x a t) (by
      intro v;by_cases eq : v=a
      · subst v;rw [Function.update_self];rcases ht with rfl|rfl <;> norm_num
      · rw [Function.update_of_ne eq];exact bounds v)
    refine ⟨q,?_,?_,better.trans le⟩
    · intro v hv;rcases mem_insert.mp hv with rfl|h
      · simpa only [out v ha,Function.update_self] using ht
      · exact hq v h
    · intro v hv;rw [out v (fun h => hv (mem_insert_of_mem h)),Function.update_of_ne (show v≠a from fun eq => hv (mem_insert.mpr (Or.inl eq)))]

private lemma deletion (F : Finset (Finset V)) (hn : ∀ B∈F, B.Nonempty)
    (p : V → ℝ) (bounds : ∀ v, 0≤p v ∧ p v≤1) :
    ∃ S : Finset V, (∀ B∈F, ∃ v∈B, v∈S) ∧ (S.card : ℝ) ≤ cost F p := by
  classical
  obtain ⟨q,all,_,better⟩ := round_coords F univ p bounds
  let T := univ.filter (fun v => q v=1)
  let missed := F.filter (Disjoint T)
  let fix (B : Finset V) := if h : B.Nonempty then {h.choose} else (∅ : Finset V)
  let S := T ∪ missed.biUnion fix
  have dom : ∀ B∈F, ∃ v∈B, v∈S := by
    intro B hB
    by_cases off : Disjoint T B
    · let h := hn B hB
      exact ⟨h.choose,h.choose_spec,mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨hB,off⟩,by simp [fix,h]⟩)⟩
    · obtain ⟨v,hv,vb⟩ := Finset.not_disjoint_iff.mp off
      exact ⟨v,vb,mem_union_left _ hv⟩
  have size : S.card ≤ T.card+missed.card := by
    have repair := card_biUnion_le (s:=missed) (t:=fix)
    have one : ∀ B∈missed, (fix B).card ≤ 1 := by intro B _;unfold fix;split <;> simp
    exact (card_union_le ..).trans (Nat.add_le_add_left (repair.trans (by simpa using sum_le_sum one)) _)
  have sizeT : (T.card : ℝ) = ∑ v, q v := by
    change ((univ.filter _).card : ℝ)=_
    rw [←sum_boole]
    apply sum_congr rfl;intro v hv;rcases all v hv with h|h <;> simp [h]
  have sizeM : (missed.card : ℝ) = ∑ B∈F, ∏ v∈B, (1-q v) := by
    change ((F.filter _).card : ℝ)=_
    rw [←sum_boole]
    apply sum_congr rfl;intro B hB
    by_cases dis : Disjoint T B
    · rw [if_pos dis]
      symm;apply prod_eq_one;intro v hv
      rcases all v (mem_univ _) with z|o
      · simp [z]
      · exact False.elim (Finset.disjoint_left.mp dis (mem_filter.mpr ⟨mem_univ _,o⟩) hv)
    · rw [if_neg dis];symm
      obtain ⟨v,vt,vb⟩ := Finset.not_disjoint_iff.mp dis
      exact prod_eq_zero vb (by simp [(mem_filter.mp vt).2])
  refine ⟨S,dom,le_trans ?_ better⟩
  change (S.card : ℝ) ≤ (∑ v,q v)+_
  rw [←sizeT,←sizeM];exact_mod_cast size


theorem thinning (F : Finset (Finset V)) (hn : ∀ B∈F, B.Nonempty)
    (p : V → ℝ) (bounds : ∀ v, 0≤p v ∧ p v≤1) :
    ∃ U : Finset V, (∀ B∈F, ¬ B ⊆ U) ∧
      (∑ v, p v) - (∑ B∈F, ∏ v∈B, p v) ≤ (U.card : ℝ) := by
  obtain ⟨S,hit,hs⟩ := deletion F hn (fun v => 1-p v) (by
    intro v; constructor <;> linarith [(bounds v).1,(bounds v).2])
  refine ⟨univ \ S,?_,?_⟩
  · intro B hb h
    obtain ⟨v,hv,hh⟩ := hit B hb
    exact (mem_sdiff.mp (h hv)).2 hh
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Nat.cast_sub (card_le_univ _)]
  simp only [cost, sub_sub_cancel, sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul,
    mul_one] at hs
  linarith

end Rounding

/-- A fractional lower bound for the number of copies. -/
theorem gain {v : ℕ} (G : SimpleGraph (Fin v)) (red : G.CliqueFree n) (blue : Gᶜ.CliqueFree n)
    (L : ℕ) (hl : 1 ≤ L) (p : (Fin v) → ℝ) (hp : ∀ v, 0 ≤ p v ∧ p v ≤ 1) :
    let F := (univ : Finset (Fin v)).powerset.filter (fun B =>
      2 ≤ B.card ∧ B.card < L ∧ ∃ C : Finset (Fin v), B ⊆ C ∧ G.IsClique C ∧ n < C.card + B.card)
    let K := ((univ : Finset (Fin v)).powersetCard L).filter (fun B : Finset (Fin v) => G.IsClique B)
    ∃ U : Finset (Fin v), (∃ H : SimpleGraph ((Fin v) ⊕ ↥U), H.CliqueFree (n+1) ∧ Hᶜ.CliqueFree n) ∧
      (∑ v, p v) - (∑ B∈F, ∏ v∈B, p v) - (∑ B∈K, ∏ v∈B, p v) ≤ (U.card : ℝ) := by
  intro F K
  have hn : ∀ B∈F ∪ K, B.Nonempty := by
    intro B hb
    rw [← card_pos]
    rcases mem_union.mp hb with a|a
    · exact lt_of_lt_of_le (by decide : 0 < 2) (mem_filter.mp a).2.1
    rw [(mem_powersetCard.mp (mem_filter.mp a).1).2]
    exact hl
  obtain ⟨U,hu,hc⟩ := thinning (F ∪ K) hn p hp
  have dis : Disjoint F K := by
    apply Finset.disjoint_left.mpr
    intro B hf hk
    exact (mem_filter.mp hf).2.2.1.ne (mem_powersetCard.mp (mem_filter.mp hk).1).2
  rw [sum_union dis, ← sub_sub] at hc
  refine ⟨U,extend G red blue U L ?_ ?_,hc⟩
  · intro B bu b2 bl C bc cc
    exact le_of_not_gt (fun e => hu B (mem_union_left _
      (mem_filter.mpr ⟨mem_powerset.mpr (subset_univ _),b2,bl,C,bc,cc,e⟩)) bu)
  · intro B bu e cc
    exact hu B (mem_union_right _
      (mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _,e⟩,cc⟩)) bu

lemma restrict [Fintype V] {M : ℕ} (H : SimpleGraph V) (hr : H.CliqueFree (n+1))
    (hb : Hᶜ.CliqueFree n) (hm : M ≤ Fintype.card V) :
    ∃ G : SimpleGraph (Fin M), ∀ T : Finset (Fin M), T.card = n+1 →
      (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ ¬ G.Adj u v) ∧ (∃ u ∈ T, ∃ v ∈ T, u ≠ v ∧ G.Adj u v) := by
  let i := (Fin.castLEEmb hm).trans (Fintype.equivFin V).symm.toEmbedding
  let G := H.comap i
  let e : G ↪g H := SimpleGraph.Embedding.comap i H
  have h1 : G.CliqueFree (n+1) := hr.comap e.isContained
  have h2 : Gᶜ.CliqueFree (n+1) := SimpleGraph.CliqueFree.mono (Nat.le_succ n)
    (hb.comap e.complEquiv.isContained)
  refine ⟨G,fun T ht => ⟨?_,?_⟩⟩
  · by_contra! h
    exact h1 T ⟨fun x hx y hy ne => h x hx y hy ne,ht⟩
  · by_contra! h
    exact h2 T ⟨fun x hx y hy ne => (compl_adj G x y).mpr ⟨ne,h x hx y hy ne⟩,ht⟩

/-- Only subsets of logarithmic size need an extension census.
Each subset is charged once regardless of how many cliques extend it. -/
def H1 : Prop := ∃ k N : ℕ, 1 ≤ k ∧ ∀ n : ℕ, N ≤ n →
    ∃ (v : ℕ) (G : SimpleGraph (Fin v)) (p : Fin v → ℝ),
      (∀ J : SimpleGraph (Fin (v+1)), ∃ S : Finset (Fin (v+1)), S.card = n ∧
        ((∀ u ∈ S, ∀ w ∈ S, u ≠ w → J.Adj u w) ∨ (∀ u ∈ S, ∀ w ∈ S, u ≠ w → ¬ J.Adj u w))) ∧
      2^((n-2)/2) ≤ v ∧ G.CliqueFree n ∧ Gᶜ.CliqueFree n ∧
      (∀ i, 0 ≤ p i ∧ p i ≤ 1) ∧ (∀ i, p i ≤ (n:ℝ)^2 / v) ∧
      (let L := 512 * (Nat.log 2 n + 1) + 1
       let F := (Finset.univ : Finset (Fin v)).powerset.filter (fun B =>
        2 ≤ B.card ∧ B.card < L ∧ ∃ C : Finset (Fin v), B ⊆ C ∧ G.IsClique C ∧ n < C.card + B.card)
       (n:ℝ)^2 ≤ k * ((∑ i, p i) - (∑ B∈F, ∏ i∈B, p i) - 1))

/-- Uniform upper bound on the number of logarithmic-sized cliques
in exponentially large, two-color Ramsey graphs. -/
def H2 : Prop := ∃ N : ℕ, ∀ n v : ℕ, N ≤ n → 2^((n-2)/2) ≤ v →
    ∀ G : SimpleGraph (Fin v), G.CliqueFree n → Gᶜ.CliqueFree n →
    let L := 512 * (Nat.log 2 n + 1) + 1
    let K := ((Finset.univ : Finset (Fin v)).powersetCard L).filter
      (fun B : Finset (Fin v) => G.IsClique B)
    (K.card : ℝ) * ((n:ℝ)^2 / v)^L ≤ 1

set_option maxHeartbeats 450000 in
theorem main : H1 → H2 → OMA.R_Erdos812_erdos_812_parts_ii_R1.H2 := by
  rintro ⟨k,N,hk,low⟩ ⟨D,high⟩
  refine ⟨k,max N D,hk,?_⟩
  intro n hn
  obtain ⟨v,G,p,force,hv,red,blue,hp,cap,hs⟩ := low n (le_trans (le_max_left _ _) hn)
  let L := 512 * (Nat.log 2 n + 1) + 1
  let K := ((univ : Finset (Fin v)).powersetCard L).filter
    (fun B : Finset (Fin v) => G.IsClique B)
  have pay : (∑ B ∈ K, ∏ i ∈ B, p i) ≤ 1 := by
    calc
      _ ≤ ∑ _B ∈ K, ((n:ℝ)^2 / v)^L := by
        apply sum_le_sum
        intro B hb
        have eq := (mem_powersetCard.mp (mem_filter.mp hb).1).2
        have hh := prod_le_prod (s:=B) (fun i _ => (hp i).1) (fun i _ => cap i)
        rwa [prod_const,eq] at hh
      _ = (K.card : ℝ) * ((n:ℝ)^2 / v)^L := by rw [sum_const,nsmul_eq_mul]
      _ ≤ _ := high n v (le_trans (le_max_right _ _) hn) hv G red blue
  obtain ⟨U,⟨H,hr,hb⟩,hu⟩ := gain G red blue L (by unfold L; omega) p hp
  have large : n^2 ≤ k * U.card := by
    have rr : (n:ℝ)^2 ≤ (k:ℝ) * U.card := by
      apply le_trans hs
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg k)
      exact le_trans (sub_le_sub_left pay _) hu
    exact_mod_cast rr
  refine ⟨v+1,force,?_⟩
  intro M hm
  apply restrict H hr hb
  rw [Fintype.card_sum,Fintype.card_fin,Fintype.card_coe]
  by_contra! h
  have := Nat.mul_le_mul_left k (show v + U.card + 1 ≤ M from h)
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_one] at this
  rw [Nat.mul_add, Nat.mul_one] at hm
  omega

end OMA.R_Erdos812_erdos_812_parts_ii_R1_H2_R1
