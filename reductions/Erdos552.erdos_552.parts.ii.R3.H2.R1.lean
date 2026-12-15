import OMAReductions.R_Erdos552_erdos_552_parts_ii_R3

/-
Erdős 552(ii), four-cycle versus star. Credit: @Falcury.

A C4-free obstruction on n+q+1 vertices gives q+1 partial parallel
classes on n points. Each class consists of q disjoint q-sets; two
blocks in distinct classes share at most one point. No regularity or
restriction on triangles is needed. When n=q² these are the parallel
classes of an affine plane. The two order statements below are conjectural.
-/

namespace OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1
open SimpleGraph Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/Erdos552.erdos_552.parts.ii.R2.H1.lean#L12-L70 (via LTS Wiki)
-- Adapted the reverse direction of @ivillar's star criterion.
private theorem star {n d : ℕ} (G : SimpleGraph (Fin (n+d))) [DecidableRel G.Adj]
    (small : ∃ v, G.degree v < d) :
    (completeBipartiteGraph (Fin 1) (Fin n)).IsContained Gᶜ := by
  classical
  have hdeg : ∀ v, Gᶜ.degree v + G.degree v + 1 = n + d := by
    intro v
    have h1 := G.degree_compl (v := v)
    have h2 : G.degree v < n + d := by
      have := G.degree_lt_card_verts v
      simpa using this
    rw [Fintype.card_fin] at h1
    omega
  · obtain ⟨v, hv⟩ := small
    have hge : n ≤ (Gᶜ.neighborFinset v).card := by
      rw [card_neighborFinset_eq_degree]
      have := hdeg v
      omega
    obtain ⟨t, ht, htc⟩ := Finset.exists_subset_card_eq hge
    let e : Fin n ≃ t := (t.equivFin.trans (finCongr htc)).symm
    have hmem : ∀ i, Gᶜ.Adj v (e i : Fin (n + d)) := fun i =>
      (mem_neighborFinset _ _ _).mp (ht (e i).2)
    let g : Fin 1 ⊕ Fin n → Fin (n + d) := Sum.elim (fun _ => v) (fun i => (e i : Fin (n + d)))
    have hg_adj : ∀ a b, (completeBipartiteGraph (Fin 1) (Fin n)).Adj a b → Gᶜ.Adj (g a) (g b) := by
      intro a b hab
      rcases a with a | a <;> rcases b with b | b
      · simp [completeBipartiteGraph_adj] at hab
      · exact hmem b
      · exact (hmem a).symm
      · simp [completeBipartiteGraph_adj] at hab
    have hg_inj : Function.Injective g := by
      intro a b hab
      rcases a with a | a <;> rcases b with b | b
      · simp [Fin.fin_one_eq_zero a, Fin.fin_one_eq_zero b]
      · exact absurd hab (hmem b).ne
      · exact absurd hab.symm (hmem a).ne
      · have : (e a : Fin (n + d)) = e b := hab
        exact congrArg Sum.inr (e.injective (Subtype.ext this))
    exact ⟨⟨⟨g, fun {a b} h => hg_adj a b h⟩, hg_inj⟩⟩


section
variable {V : Type} (G : SimpleGraph V)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/Erdos552.erdos_552.parts.ii.R2.H2.R1.H2.R1.H1.lean#L590-L627 (via LTS Wiki)
theorem cycle_four_of_two_common {a b x y : V}
    (hab : a ≠ b) (hxy : x ≠ y) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : (cycleGraph 4).IsContained G := by
  let f : Fin 4 → V := ![a, x, b, y]
  have hinj : Function.Injective f := by
    intro i j hij
    have hax' := G.ne_of_adj hax
    have hbx' := G.ne_of_adj hbx
    have hay' := G.ne_of_adj hay
    have hby' := G.ne_of_adj hby
    fin_cases i <;> fin_cases j <;> simp [f] at hij ⊢ <;>
      first
      | exact hax' hij | exact hax' hij.symm
      | exact hbx' hij | exact hbx' hij.symm
      | exact hay' hij | exact hay' hij.symm
      | exact hby' hij | exact hby' hij.symm
      | exact hab hij | exact hab hij.symm | exact hxy hij | exact hxy hij.symm
  have hmap : ∀ i j : Fin 4, (cycleGraph 4).Adj i j → G.Adj (f i) (f j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | exact absurd hij (by decide)
      | simpa [f] using hax
      | simpa [f] using hax.symm
      | simpa [f] using hbx
      | simpa [f] using hbx.symm
      | simpa [f] using hay
      | simpa [f] using hay.symm
      | simpa [f] using hby
      | simpa [f] using hby.symm
  exact ⟨⟨⟨f, fun {i j} hij => hmap i j hij⟩, hinj⟩⟩

/-- In a C₄-free graph a pair of distinct vertices has at most one common neighbor. -/
theorem common_neighbor_unique (hC4 : ¬ (cycleGraph 4).IsContained G)
    {a b x y : V} (hab : a ≠ b) (hax : G.Adj a x) (hbx : G.Adj b x)
    (hay : G.Adj a y) (hby : G.Adj b y) : x = y := by
  by_contra hxy
  exact hC4 (cycle_four_of_two_common G hab hxy hax hbx hay hby)

end

private theorem pick {V : Type} (S : Finset V) (q : ℕ) (h : q ≤ S.card) :
    ∃ f : Fin q → V, Function.Injective f ∧ ∀ i, f i ∈ S := by
  obtain ⟨U,sub,card⟩ := exists_subset_card_eq h
  let e : Fin q ≃ U := (U.equivFin.trans (finCongr card)).symm
  exact ⟨fun i => (e i).val, fun _ _ he => e.injective (Subtype.ext he),
    fun i => sub (e i).property⟩

/-- Use a root and three successive neighbor selections. The q+1
first neighbors are removed from the ground set. -/
private theorem extract_net (q n : ℕ) (G : SimpleGraph (Fin (n+(q+1)))) [DecidableRel G.Adj]
    (free : ¬ (cycleGraph 4).IsContained G) (deg : ∀ v, q+1 ≤ G.degree v) :
    (fun q n : ℕ =>
    ∃ B : Fin (q+1) → Fin q → Fin q → Fin n,
      (∀ i j j' x x', B i j x = B i j' x' → j = j' ∧ x = x') ∧
      ∀ i i', i ≠ i' → ∀ j j' x y u v,
        B i j x = B i' j' u → B i j y = B i' j' v → x = y) q n := by
  classical
  let V := Fin (n+(q+1))
  let r : V := ⟨0,by omega⟩
  have children (a b : V) :
      ∃ f : Fin q → V, Function.Injective f ∧ ∀ i, G.Adj a (f i) ∧ f i ≠ b := by
    have cap : q ≤ ((G.neighborFinset a).erase b).card := by
      apply le_trans _ Finset.pred_card_le_card_erase
      rw [card_neighborFinset_eq_degree]
      have := deg a
      omega
    obtain ⟨f,inj,hf⟩ := pick _ _ cap
    exact ⟨f,inj,fun i => ⟨(mem_neighborFinset _ _ _).mp (mem_erase.mp (hf i)).2,
      (mem_erase.mp (hf i)).1⟩⟩
  obtain ⟨a,injA,hA⟩ := pick (G.neighborFinset r) (q+1)
    (by rw [card_neighborFinset_eq_degree]; exact deg r)
  have ra (i) : G.Adj r (a i) := (mem_neighborFinset _ _ _).mp (hA i)
  choose b injB hb using fun i => children (a i) r
  choose c injC hc using fun i j => children (b i j) (a i)
  have uniq {i i' j j'} (he : b i j = b i' j') : i = i' ∧ j = j' := by
    have hh : i = i' := by
      by_contra ne
      have ad : G.Adj (a i') (b i j) := he.symm ▸ (hb i' j').1
      exact (hb i j).2 (common_neighbor_unique G free (injA.ne ne)
        (hb i j).1 ad (ra i).symm (ra i').symm)
    subst i'
    exact ⟨rfl,injB i he⟩
  let S := (univ.image a)ᶜ
  have size : S.card = n := by
    simp [S,card_compl,card_image_of_injective _ injA]
  have ok (i j x) : c i j x ∈ S := by
    apply mem_compl.mpr
    intro mem
    obtain ⟨l,_,hl⟩ := mem_image.mp mem
    have rr : G.Adj r (c i j x) := hl ▸ ra l
    exact (hc i j x).2 (common_neighbor_unique G free (hb i j).2
      (hc i j x).1 rr (hb i j).1.symm (ra i))
  let e : S ≃ Fin n := S.equivFin.trans (finCongr size)
  let B := fun i j x => e ⟨c i j x,ok i j x⟩
  have back {i j x i' j' y} (h : B i j x = B i' j' y) : c i j x = c i' j' y :=
    congrArg Subtype.val (e.injective h)
  refine ⟨B,?_,?_⟩
  · intro i j l x y h
    have he := back h
    have eq : j = l := by
      by_contra ne
      have ad : G.Adj (b i l) (c i j x) := he.symm ▸ (hc i l y).1
      exact (hc i j x).2 (common_neighbor_unique G free ((injB i).ne ne)
        (hc i j x).1 ad (hb i j).1.symm (hb i l).1.symm)
    subst l
    exact ⟨rfl,injC i j he⟩
  · intro i l ne j k x y u v hx hy
    apply injC i j
    have neq : b i j ≠ b l k := fun he => ne (uniq he).1
    apply common_neighbor_unique G free neq (hc i j x).1 _ (hc i j y).1
    · rw [back hy]
      exact (hc l k v).1
    · rw [back hx]
      exact (hc l k u).1

/-- The gap used in the proof is explicit. Each number m²+i splits
into i and a nontrivial factor congruent to 1 modulo i. -/
private theorem not_power {m i : ℕ} (hm : 0 < m) (hi : 2 ≤ i) (dv : i ∣ m) :
    ¬ IsPrimePow (m^2+i) := by
  obtain ⟨l,rfl⟩ := dv
  have lp : 0 < l := pos_of_mul_pos_right hm (by omega)
  let b := i*l*l+1
  have eq : (i*l)^2 + i = i*b := by unfold b; ring
  have hn : 1 < b := Nat.lt_add_of_pos_left (by positivity)
  obtain ⟨p,hp,pd⟩ := Nat.exists_prime_and_dvd (show i ≠ 1 by omega)
  obtain ⟨q,hq,qd⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  intro pow
  rw [eq,isPrimePow_iff_unique_prime_dvd] at pow
  have pq : p = q := pow.unique ⟨hp,dvd_mul_of_dvd_left pd _⟩
    ⟨hq,dvd_mul_of_dvd_right qd _⟩
  subst q
  have h : p ∣ 1 := (Nat.dvd_add_right
    (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left pd l) l)).mp qd
  exact hp.not_dvd_one h

private theorem desert (d M : ℕ) :
    ∃ q : ℕ, M < q ∧ ∀ t, t ≤ q+d → q ≤ t+d → ¬ IsPrimePow t := by
  let m := Nat.factorial (M + 2*d + 2)
  have hm : 0 < m := Nat.factorial_pos _
  have bound : M + 2*d + 2 ≤ m := Nat.self_le_factorial _
  refine ⟨m^2+2+d,by nlinarith,?_⟩
  intro t hi lo
  let i := t-m^2
  have i2 : 2 ≤ i := by unfold i; omega
  have im : i ≤ M + 2*d + 2 := by unfold i; omega
  have dv : i ∣ m := Nat.dvd_factorial (by omega) im
  have eq : t = m^2+i := by unfold i; omega
  rw [eq]
  exact not_power hm i2 dv

/-- Stability in order only: a packing with O(q) extra points forces
an exact affine net at some bounded distance from q. No extension of
the given blocks is required. -/
def H1 : Prop :=
  let pack := fun q n : ℕ =>
    ∃ B : Fin (q+1) → Fin q → Fin q → Fin n,
      (∀ i j j' x x', B i j x = B i j' x' → j = j' ∧ x = x') ∧
      ∀ i i', i ≠ i' → ∀ j j' x y u v,
        B i j x = B i' j' u → B i j y = B i' j' v → x = y
  ∀ c : ℕ, ∃ d M : ℕ, ∀ q : ℕ, M < q → pack q ((q+c)^2) →
    ∃ t : ℕ, 2 ≤ t ∧ t ≤ q+d ∧ q ≤ t+d ∧ pack t (t^2)

/-- Exact orders are within bounded distance of a prime power.
The prime-power conjecture for affine planes would give bound zero.
This hypothesis concerns full classes only. -/
def H2 : Prop :=
  let pack := fun q n : ℕ =>
    ∃ B : Fin (q+1) → Fin q → Fin q → Fin n,
      (∀ i j j' x x', B i j x = B i j' x' → j = j' ∧ x = x') ∧
      ∀ i i', i ≠ i' → ∀ j j' x y u v,
        B i j x = B i' j' u → B i j y = B i' j' v → x = y
  ∃ b : ℕ, ∀ t : ℕ, 2 ≤ t → pack t (t^2) →
    ∃ p : ℕ, IsPrimePow p ∧ p ≤ t+b ∧ t ≤ p+b

theorem main : H1 → H2 → OMA.R_Erdos552_erdos_552_parts_ii_R3.H2 := by
  classical
  intro stability spectrum k
  apply Set.infinite_iff_exists_gt.mpr
  intro L
  obtain ⟨d,M,near⟩ := stability (1+k)
  obtain ⟨b,exactOrder⟩ := spectrum
  obtain ⟨q,hq,gap⟩ := desert (d+b) (M+L)
  let n := (q+(1+k))^2
  have large : L < n := by
    have hs := Nat.pow_le_pow_right (show 0 < q+(1+k) by omega) (show 1 ≤ 2 by decide)
    rw [pow_one] at hs
    unfold n
    omega
  have bound : graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) ≤
      n+(q+1) := by
    apply Nat.sInf_le
    intro G
    by_cases h : (cycleGraph 4).IsContained G
    · exact Or.inl h
    right
    apply star G
    by_contra! hdeg
    have net := extract_net q n G h hdeg
    obtain ⟨t,two,low,high,plane⟩ := near q (by omega) net
    obtain ⟨p,hp,pt,tp⟩ := exactOrder t two plane
    exact gap p (by omega) (by omega) hp
  refine ⟨n,?_,large⟩
  change (graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin n)) +
    k - n)^2 ≤ (q+(1+k))^2
  exact Nat.pow_le_pow_left (by omega) 2

end OMA.R_Erdos552_erdos_552_parts_ii_R3_H2_R1
