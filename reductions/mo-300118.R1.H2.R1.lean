import OMAReductions.R_mo_300118_R1

-- Reduction mo-300118.R1.H2.R1 of step mo-300118.R1.H2
-- Credit: @Falcury

namespace OMA.R_mo_300118_R1_H2_R1

open OMA.S_mo_300118

/-- Escape in a graph of bounded multiplicative growth forces a simple path
across a range of scales. Use the last h edges of a shortest walk from x to
the region y+1 ≥ D^(2*h). -/
def H1 : Prop := ∀ (D : ℕ) (R : ℕ → ℕ → Prop), 2 ≤ D →
  (∀ i j, R i j → j+1 ≤ D*(i+1) ∧ i+1 ≤ D*(j+1)) →
  ∀ x : ℕ, (∀ M : ℕ, ∃ y ≥ M, Relation.ReflTransGen R x y) →
  ∃ H : ℕ, ∀ h ≥ H, ∃ w : ℕ → ℕ, Set.InjOn w (Set.Iic h) ∧
    (∀ t ≤ h, D^(h+t) ≤ w t + 1 ∧ w t + 1 ≤ D^(2*h+1)) ∧
    ∀ t < h, R (w t) (w (t+1))

/-- Finite sieve obstruction at arbitrarily large scales. Each cell has
F possible offsets, only one of which needs to survive trial division.
The direction and multiplier may change at each step. -/
def H2 : Prop := ∀ B : ℕ, 2 ≤ B →
  let F := (B+2).factorial
  let D := B+1
  let jump := fun i j : ℕ => ∃ a : ℕ, 2 ≤ a ∧ a ≤ B ∧ a*i ≤ j ∧ j ≤ a*i+a
  ∀ N : ℕ, ∃ h ≥ N, 1 ≤ h ∧ ¬ ∃ w : ℕ → ℕ, Set.InjOn w (Set.Iic h) ∧
    (∀ t ≤ h, D^(h+t) ≤ w t + 1 ∧ w t + 1 ≤ D^(2*h+1) ∧
      ∃ r : ℕ, 2 ≤ r ∧ r ≤ F+1 ∧ ∀ d : ℕ, 2 ≤ d → d ≤ D^h → ¬ d ∣ F*w t+r) ∧
    ∀ t < h, jump (w t) (w (t+1)) ∨ jump (w (t+1)) (w t)

lemma cell_bounds (p F : ℕ) (hp : 2 ≤ p) (hF : 0 < F) :
    F * ((p-2)/F) + 2 ≤ p ∧ p < F * ((p-2)/F+1) + 2 := by
  have := Nat.mul_div_le (p-2) F
  have := Nat.div_add_mod (p-2) F
  have := Nat.mod_lt (p-2) hF
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-- The gap argument of OMA.R_mo_300118_R1.translation_finite, made periodic
so the same cells work simultaneously for all starting primes. -/
lemma translation_cell (p q B : ℕ) (hp : 2 ≤ p) (hq : q.Prime)
    (hl : p ≤ q) (hu : q ≤ p+B) :
    (p-2)/(B+2).factorial = (q-2)/(B+2).factorial := by
  let F := (B+2).factorial
  have pos : 0 < F := Nat.factorial_pos _
  apply le_antisymm (Nat.div_le_div_right (Nat.sub_le_sub_right hl 2))
  by_contra! h
  let z := F * ((p-2)/F+1)
  have hz : 0 < z := Nat.mul_pos pos (Nat.succ_pos _)
  have h1 : p < z+2 := (cell_bounds p F hp pos).2
  have h2 : z+2 ≤ q :=
    le_trans (Nat.add_le_add_right (Nat.mul_le_mul_left F h) 2)
      (cell_bounds q F hq.two_le pos).1
  have hd : q-z ∣ F := Nat.dvd_factorial (by omega) (by omega)
  have dvd : q-z ∣ q := by
    have := dvd_add (hd.trans (dvd_mul_right F ((p-2)/F+1))) (dvd_refl (q-z))
    change q-z ∣ z+(q-z) at this
    rwa [Nat.add_sub_of_le (by omega : z ≤ q)] at this
  rcases (Nat.dvd_prime hq).mp dvd with h' | h' <;> omega

lemma jump_cell (p q a b B : ℕ) (hp : 2 ≤ p) (ha : 2 ≤ a) (haB : a ≤ B)
    (hb : b ≤ B) (eq : a*p+b = q) :
    let F := (B+2).factorial
    a*((p-2)/F) ≤ (q-2)/F ∧ (q-2)/F ≤ a*((p-2)/F)+a := by
  intro F
  have pos : 0 < F := Nat.factorial_pos _
  have hB : 2*B ≤ F := by
    have h : B+1 ≤ (B+1).factorial := Nat.self_le_factorial _
    change 2*B ≤ (B+2).factorial
    rw [Nat.factorial_succ]
    nlinarith
  obtain ⟨hl,hu⟩ := cell_bounds p F hp pos
  have hq : 2 ≤ q := by nlinarith
  obtain ⟨hl',hu'⟩ := cell_bounds q F hq pos
  constructor
  · by_contra! hh
    have hh' := Nat.mul_le_mul_left F hh
    rw [Nat.succ_eq_add_one] at hh'
    have he := Nat.mul_le_mul_left a hl
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm a F, Nat.mul_assoc] at he
    omega
  · by_contra! hh
    have hh' := Nat.mul_le_mul_left F hh
    have he := Nat.mul_le_mul_left a (show p ≤ F*((p-2)/F+1)+1 by omega)
    rw [Nat.mul_add, Nat.mul_one, ← Nat.mul_assoc, Nat.mul_comm a F, Nat.mul_assoc,
      Nat.mul_add a, Nat.mul_one] at he
    rw [Nat.mul_succ] at hh'
    omega

/-- Once a component is finite, one can take the maximum of the block
counts along a choice of one walk to each of its vertices. -/
lemma finite_blocks (S : Finset (ℕ × ℕ)) (hs : ∀ ab ∈ S, 0 < ab.1)
    (p : {p : ℕ // p.Prime}) (fin : {q | (affineGraph S).Reachable p q}.Finite) :
    let A := S.filter (fun ab => ab.1 = 1)
    let E := S.filter (fun ab => 1 < ab.1)
    ∃ k : ℕ, {q | (affineGraph S).Reachable p q} ⊆
      (fun U : Set {p : ℕ // p.Prime} => ⋃ v ∈ U,
        {w | (affineGraph A).Reachable v w} ∪ {w | (affineGraph E).Reachable v w})^[k] {p} := by
  intro A E
  let grow (U : Set {p : ℕ // p.Prime}) := ⋃ v ∈ U,
    {w | (affineGraph A).Reachable v w} ∪ {w | (affineGraph E).Reachable v w}
  have mono : Monotone (fun k : ℕ => grow^[k] {p}) := by
    apply monotone_nat_of_le_succ
    intro k q h
    rw [Function.iterate_succ_apply']
    exact Set.mem_iUnion₂.mpr ⟨q,h,Or.inl SimpleGraph.Reachable.rfl⟩
  have point : ∀ q ∈ {q | (affineGraph S).Reachable p q}, ∃ j : ℕ, q ∈ grow^[j] {p} := by
    intro q hq
    have path := ((affineGraph S).reachable_iff_reflTransGen p q).mp hq
    clear hq
    induction path with
    | refl => exact ⟨0,rfl⟩
    | @tail x y _ edge ih =>
      obtain ⟨j,hj⟩ := ih
      refine ⟨j+1,?_⟩
      rw [Function.iterate_succ_apply']
      refine Set.mem_iUnion₂.mpr ⟨x,hj,?_⟩
      rcases edge.2 with ⟨ab,h,eq⟩ | ⟨ab,h,eq⟩
      · rcases (Nat.succ_le_of_lt (hs ab h)).eq_or_lt with he | he
        · exact Or.inl (SimpleGraph.Adj.reachable (G := affineGraph A)
            ⟨edge.1,Or.inl ⟨ab,Finset.mem_filter.mpr ⟨h,he.symm⟩,eq⟩⟩)
        · exact Or.inr (SimpleGraph.Adj.reachable (G := affineGraph E)
            ⟨edge.1,Or.inl ⟨ab,Finset.mem_filter.mpr ⟨h,he⟩,eq⟩⟩)
      · rcases (Nat.succ_le_of_lt (hs ab h)).eq_or_lt with he | he
        · exact Or.inl (SimpleGraph.Adj.reachable (G := affineGraph A)
            ⟨edge.1,Or.inr ⟨ab,Finset.mem_filter.mpr ⟨h,he.symm⟩,eq⟩⟩)
        · exact Or.inr (SimpleGraph.Adj.reachable (G := affineGraph E)
            ⟨edge.1,Or.inr ⟨ab,Finset.mem_filter.mpr ⟨h,he⟩,eq⟩⟩)
  choose! J hJ using point
  obtain ⟨k,hk⟩ := (fin.image J).bddAbove
  exact ⟨k,fun q hq => mono (hk (Set.mem_image_of_mem J hq)) (hJ q hq)⟩

theorem main : H1 → H2 → OMA.R_mo_300118_R1.H2 := by
  intro extract sieve S hs
  let B := S.sup Prod.fst + S.sup Prod.snd + 2
  have large : 2 ≤ B := by unfold B; omega
  let F := (B+2).factorial
  have pos : 0 < F := Nat.factorial_pos _
  let D := B+1
  have hD : 2 ≤ D := by unfold D; omega
  let idx := fun p : {p : ℕ // p.Prime} => (p.val-2)/F
  let jump := fun i j : ℕ => ∃ a : ℕ, 2 ≤ a ∧ a ≤ B ∧ a*i ≤ j ∧ j ≤ a*i+a
  let R := fun i j : ℕ => i ∈ Set.range idx ∧ j ∈ Set.range idx ∧
    (i = j ∨ jump i j ∨ jump j i)
  have size (i j : ℕ) (e : jump i j) : j+1 ≤ D*(i+1) ∧ i+1 ≤ D*(j+1) := by
    obtain ⟨a,ha,hb,l,u⟩ := e
    unfold D
    constructor
    · nlinarith
    · have h : i ≤ j := le_trans (Nat.le_mul_of_pos_left i (by omega : 0 < a)) l
      nlinarith
  have bounds (i j : ℕ) (edge : R i j) : j+1 ≤ D*(i+1) ∧ i+1 ≤ D*(j+1) := by
    rcases edge.2.2 with rfl | f | b
    · exact ⟨Nat.le_mul_of_pos_left _ (by omega),Nat.le_mul_of_pos_left _ (by omega)⟩
    · exact size i j f
    · exact (size j i b).symm
  have project (p q : {p : ℕ // p.Prime}) (ab : ℕ × ℕ) (mem : ab ∈ S)
      (eq : ab.1*p.val+ab.2 = q.val) : idx p = idx q ∨ jump (idx p) (idx q) := by
    have ha := (hs ab mem).1
    have haB : ab.1 ≤ B := by
      have := Finset.le_sup (f := Prod.fst) mem
      unfold B
      omega
    have hbB : ab.2 ≤ B := by
      have := Finset.le_sup (f := Prod.snd) mem
      unfold B
      omega
    by_cases h : ab.1 = 1
    · rw [h,one_mul] at eq
      exact Or.inl (translation_cell _ _ B p.property.two_le q.property (by omega) (by omega))
    · exact Or.inr ⟨ab.1,by omega,haB,jump_cell _ _ _ _ B p.property.two_le
        (by omega) haB hbB eq⟩
  have mapped (p q) (e : (affineGraph S).Adj p q) : R (idx p) (idx q) := by
    refine ⟨⟨p,rfl⟩,⟨q,rfl⟩,?_⟩
    rcases e.2 with ⟨ab,m,eq⟩ | ⟨ab,m,eq⟩
    · exact (project p q ab m eq).imp_right Or.inl
    · exact (project q p ab m eq).imp Eq.symm Or.inr
  intro A E p
  apply finite_blocks S (fun ab m => (hs ab m).1) p
  by_contra inf
  have escape (M : ℕ) : ∃ y ≥ M, Relation.ReflTransGen R (idx p) y := by
    by_contra! bounded
    apply inf
    refine ((Set.finite_Iic (F*M+1)).preimage (f := fun q : {p : ℕ // p.Prime} => q.val)
      Subtype.val_injective.injOn).subset ?_
    intro q hq
    have path := ((affineGraph S).reachable_iff_reflTransGen p q).mp hq
    have lim : idx q < M := lt_of_not_ge fun ge =>
      bounded _ ge (Relation.ReflTransGen.lift idx mapped p q path)
    have h := Nat.mul_le_mul_left F (show (q.val-2)/F+1 ≤ M from lim)
    have := (cell_bounds q.val F q.property.two_le pos).2
    change q.val ≤ F*M+1
    omega
  obtain ⟨H,paths⟩ := extract D R hD bounds (idx p) escape
  obtain ⟨h,hH,one,ban⟩ := sieve B large H
  obtain ⟨w,inj,ann,edges⟩ := paths h hH
  apply ban
  refine ⟨w,inj,?_,?_⟩
  · intro t ht
    obtain ⟨lo,hi⟩ := ann t ht
    refine ⟨lo,hi,?_⟩
    have occupied : w t ∈ Set.range idx := by
      rcases lt_or_eq_of_le ht with lt | rfl
      · exact (edges t lt).1
      · have last := (edges (t-1) (by omega)).2.1
        rwa [Nat.sub_add_cancel one] at last
    obtain ⟨q,hq⟩ := occupied
    rw [← hq] at lo ⊢
    obtain ⟨l,u⟩ := cell_bounds q.val F q.property.two_le pos
    rw [Nat.mul_add, Nat.mul_one] at u
    change F*idx q+2 ≤ q.val at l
    change q.val < F*idx q+F+2 at u
    refine ⟨q.val-F*idx q,by omega,by omega,?_⟩
    intro d hd le
    rw [Nat.add_sub_of_le (by omega : F*idx q ≤ q.val)]
    have low : D^h ≤ idx q+1 :=
      le_trans (Nat.pow_le_pow_right (by omega : 0 < D) (by omega : h ≤ h+t)) lo
    have := Nat.le_mul_of_pos_left (idx q) pos
    change d ≤ D^h at le
    intro dvd
    rcases (Nat.dvd_prime q.property).mp dvd with r | r <;> omega
  · intro t ht
    rcases (edges t ht).2.2 with eq | e | e
    · have := inj (show t ∈ Set.Iic h from ht.le) (show t+1 ∈ Set.Iic h from ht) eq
      omega
    · exact Or.inl e
    · exact Or.inr e

end OMA.R_mo_300118_R1_H2_R1
