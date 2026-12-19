import OMAReductions.R_erdos_475_R1_H2_R1

-- Reduction erdos-475.R1.H2.R1.H2.R1 of step erdos-475.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_erdos_475_R1_H2_R1_H2_R1

open Finset OMA.S_erdos_475 OMA.R_erdos_475_R1_H2_R1.Graham

variable {p : ℕ}

private theorem insert_take (l : List (ZMod p)) (a : ZMod p) (c i : ℕ)
    (hc : c ≤ l.length) (hi : c < i) :
    ((l.insertIdx c a).take i).sum = a + (l.take (i-1)).sum := by
  induction l generalizing c i with
  | nil =>
    obtain rfl : c = 0 := by simpa using hc
    cases i with
    | zero => omega
    | succ i => simp
  | cons x l ih =>
    cases c with
    | zero =>
      cases i with
      | zero => omega
      | succ i => simp
    | succ c =>
      cases i with
      | zero => omega
      | succ i =>
        have ip : 0 < i := by omega
        have ii : i = (i-1)+1 := by omega
        rw [List.insertIdx_succ_cons,List.take_succ_cons,List.sum_cons,
          ih c i (by simpa using hc) (by omega),Nat.succ_sub_one]
        conv_rhs => rw [ii,List.take_succ_cons,List.sum_cons]
        abel

theorem at_cut {a b : ZMod p} {l : List (ZMod p)}
    (path : ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = j)
    (c : ℕ) (hc : c ≤ l.length)
    (bad : ¬ IsValidOrdering (b :: l.insertIdx c a)) :
    ∃ u v : ℕ, u ≤ c ∧ c ≤ v ∧ v ≤ l.length ∧ (l.take u).sum = a + (l.take v).sum := by
  by_contra fail
  apply bad
  apply prepend
  intro i j hi hj e
  rw [List.length_insertIdx_of_le_length hc] at hi hj
  by_cases ic : i ≤ c
  · rw [List.take_insertIdx_eq_take_of_le _ _ _ _ ic] at e
    by_cases jc : j ≤ c
    · rw [List.take_insertIdx_eq_take_of_le _ _ _ _ jc] at e
      exact path i j (by omega) (by omega) e
    · rw [insert_take l a c j hc (by omega)] at e
      exact (fail ⟨i,j-1,ic,by omega,by omega,e⟩).elim
  · rw [insert_take l a c i hc (by omega)] at e
    by_cases jc : j ≤ c
    · rw [List.take_insertIdx_eq_take_of_le _ _ _ _ jc] at e
      exact (fail ⟨j,i-1,jc,by omega,by omega,e.symm⟩).elim
    · rw [insert_take l a c j hc (by omega)] at e
      have := path (i-1) (j-1) (by omega) (by omega) (add_left_cancel e)
      omega

theorem obstruct {A : Finset (ZMod p)} {a b : ZMod p} {l : List (ZMod p)}
    (ha : a ∈ A) (hb : b ∈ A) (ne : b ≠ a)
    (nd : l.Nodup) (set : l.toFinset = (A.erase a).erase b)
    (bad : ¬ ∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)
    (c : ℕ) (hc : c ≤ l.length) :
    ¬ IsValidOrdering (b :: l.insertIdx c a) := by
  have P := (List.perm_insertIdx a l hc).cons b
  have am : a ∉ l := by simp [← List.mem_toFinset, set, mem_erase]
  have bm : b ∉ l := by simp [← List.mem_toFinset, set]
  have eq : (b :: a :: l).toFinset = A := by
    simp only [List.toFinset_cons,set]
    rw [insert_comm, insert_erase (mem_erase.mpr ⟨ne,hb⟩),insert_erase ha]
  exact fun good => bad ⟨_,P.nodup_iff.mpr (by simp [nd,am,bm,ne]),(by rw [← eq]; ext x; simp only [List.mem_toFinset]; exact P.mem_iff),good⟩

theorem many_pairs (A : Finset (ZMod p))
    (h : 6*((A ×ˢ A).filter fun z => z.1+z.2 ∈ A).card < A.offDiag.card) :
    A.offDiag.card < 2*(A.offDiag.filter fun z =>
      z.1+z.2 ∉ A ∧ z.1-z.2 ∉ A ∧ z.2-z.1 ∉ A).card := by
  let T := (A ×ˢ A).filter fun z => z.1+z.2 ∈ A
  let U := T.image fun z => (z.1+z.2,z.1)
  let V := T.image fun z => (z.1,z.1+z.2)
  let R := A.offDiag.filter fun z => z.1+z.2 ∉ A ∧ z.1-z.2 ∉ A ∧ z.2-z.1 ∉ A
  have sub : A.offDiag ⊆ R ∪ T ∪ U ∪ V := by
    rintro ⟨x,y⟩ hxy
    obtain ⟨hx,hy,_⟩ := mem_offDiag.mp hxy
    simp only [mem_union]
    by_cases hs : x+y ∈ A
    · exact .inl (.inl (.inr (mem_filter.mpr ⟨mem_product.mpr ⟨hx,hy⟩,hs⟩)))
    by_cases hd : x-y ∈ A
    · have ht : (y,x-y) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hy,hd⟩,by simpa using hx⟩
      exact .inl (.inr (mem_image.mpr ⟨_,ht,by simp⟩))
    by_cases he : y-x ∈ A
    · have ht : (x,y-x) ∈ T := mem_filter.mpr ⟨mem_product.mpr ⟨hx,he⟩,by simpa using hy⟩
      exact .inr (mem_image.mpr ⟨_,ht,by simp⟩)
    exact .inl (.inl (.inl (mem_filter.mpr ⟨hxy,hs,hd,he⟩)))
  have hu : U.card ≤ T.card := card_image_le
  have hv : V.card ≤ T.card := card_image_le
  have ht := card_le_card sub
  have h1 := card_union_le R T
  have h2 := card_union_le (R ∪ T) U
  have h3 := card_union_le (R ∪ T ∪ U) V
  change 6*T.card < _ at h
  change _ < 2*R.card
  omega

theorem interior {A : Finset (ZMod p)} {x y : ZMod p} {l : List (ZMod p)}
    (hx : x ∈ A) (hy : y ∈ A) (ne : y ≠ x) (h0 : 0 ∉ A)
    (opp : ∀ t ∈ A, -t ∉ A) (hd : x-y ∉ A)
    (nd : l.Nodup) (set : l.toFinset = (A.erase x).erase y)
    (path : ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
      (l.take i).sum = (l.take j).sum → i = j)
    (bad : ¬ ∃ L : List (ZMod p), L.Nodup ∧ L.toFinset = A ∧ IsValidOrdering L)
    (sum : l.sum = -x-y)
    {i j : ℕ} (hij : i < j) (hj : j ≤ l.length)
    (pi : (l.take i).sum = -x) (pj : (l.take j).sum = -y) :
    i+1 < j ∧ ∀ c : ℕ, i < c → c < j →
      ∃ u v : ℕ, 0 < u ∧ u ≤ c ∧ c ≤ v ∧ v < l.length ∧ u+1 < v ∧
        (l.take u).sum = x + (l.take v).sum := by
  have step (t : ℕ) (ht : t < l.length) :
      (l.take (t+1)).sum - (l.take t).sum ∈ A := by
    have mem : l[t] ∈ l.toFinset := List.mem_toFinset.mpr (List.getElem_mem ht)
    rw [set] at mem
    rw [List.take_succ_eq_append_getElem ht,List.sum_append,List.sum_singleton,add_sub_cancel_left]
    exact (mem_erase.mp (mem_erase.mp mem).2).2
  constructor
  · by_contra! h
    have hh := step i (by omega)
    rw [show i+1 = j by omega,pi,pj,show -y - -x = x-y by abel] at hh
    exact hd hh
  intro c ic cj
  have hc : c ≤ l.length := by omega
  obtain ⟨u,v,uc,cv,vl,e⟩ := at_cut path c hc (obstruct hx hy ne nd set bad c hc)
  have up : 0 < u := by
    by_contra! hu
    rw [show u = 0 by omega,List.take_zero,List.sum_nil] at e
    have ei : (l.take v).sum = (l.take i).sum := by rw [pi]; exact eq_neg_of_add_eq_zero_right e.symm
    have := path v i vl (by omega) ei
    omega
  have lt : v < l.length := by
    by_contra! hv
    rw [List.take_of_length_le hv,sum,show x+(-x-y) = -y by abel] at e
    have := path u j (by omega) hj (e.trans pj.symm)
    omega
  refine ⟨u,v,up,uc,cv,lt,?_,e⟩
  by_contra! h
  by_cases uv : u = v
  · rw [uv] at e
    have ex : x = 0 := add_right_cancel (e.symm.trans (zero_add _).symm)
    exact h0 (ex ▸ hx)
  have big := step u (by omega)
  rw [show u+1 = v by omega,e,show (l.take v).sum - (x + (l.take v).sum) = -x by abel] at big
  exact opp x hx big

/-- Many additive triples and every cut obstructed for every permitted pair. -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    14 ≤ A.card → A.card + 6 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2*k ≤ A.card → (∑ a ∈ A, a.val) = k*p →
    (∀ d : ZMod p, d ≠ 0 → k*p ≤ ∑ a ∈ A, (d*a).val) →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B,b) = 0 ∧ (∑ c ∈ C,c) = 0 ∧
        2 ≤ B.card ∧ B.card < C.card ∧ 2*C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        2 ≤ B.card ∧ B.card ≤ D.card ∧ 2*D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    (∀ a ∈ A, -a ∉ A) →
    A.offDiag.card ≤ 6*((A ×ˢ A).filter fun z => z.1+z.2 ∈ A).card →
    (∀ a ∈ A, ∃ b ∈ A, b ≠ a ∧ a+b ≠ 0 ∧ a+b ∉ A) →
    (∀ a ∈ A, ∀ b ∈ A, b ≠ a → a+b ≠ 0 → a+b ∉ A →
      let path := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase a).erase b ∧
        ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
          (l.take i).sum = (l.take j).sum → i = j
      (∃ l, path l) ∧ ∀ l, path l →
        ∀ c ≤ l.length, ∃ u v : ℕ, u ≤ c ∧ c ≤ v ∧ v ≤ l.length ∧
          (l.take u).sum = a + (l.take v).sum) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

/-- A majority of pairs avoid both differences and the sum. Every cut strictly
between their forced hits is covered by a strictly internal interval. -/
def H2 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (A : Finset (ZMod p)) (k : ℕ),
    14 ≤ A.card → A.card + 6 ≤ p → 0 ∉ A → (∑ a ∈ A, a) = 0 →
    4 ^ (A.card - 1) * p ^ 2 ≤ A.card ^ A.card →
    4 ≤ k → 2*k ≤ A.card → (∑ a ∈ A, a.val) = k*p →
    (∀ d : ZMod p, d ≠ 0 → k*p ≤ ∑ a ∈ A, (d*a).val) →
    (∃ B ⊆ A, ∃ C ⊆ A, (∑ b ∈ B,b) = 0 ∧ (∑ c ∈ C,c) = 0 ∧
        2 ≤ B.card ∧ B.card < C.card ∧ 2*C.card ≤ A.card) →
    (∃ B ⊆ A, ∃ D ⊆ A \ B, (∑ x ∈ B, x) = 0 ∧ (∑ x ∈ D, x) = 0 ∧
        2 ≤ B.card ∧ B.card ≤ D.card ∧ 2*D.card ≤ A.card - B.card ∧
        ∀ E ⊆ A, E.Nonempty → (∑ x ∈ E, x) = 0 → B.card ≤ E.card) →
    (∀ a ∈ A, -a ∉ A) →
    let G := A.offDiag.filter fun z =>
      z.1+z.2 ∉ A ∧ z.1-z.2 ∉ A ∧ z.2-z.1 ∉ A
    A.offDiag.card < 2*G.card →
    (∀ z ∈ G,
      let path := fun l : List (ZMod p) =>
        l.Nodup ∧ l.toFinset = (A.erase z.1).erase z.2 ∧
        ∀ i j : ℕ, i ≤ l.length → j ≤ l.length →
          (l.take i).sum = (l.take j).sum → i = j
      (∃ l, path l) ∧ ∀ l, path l →
        ∃ x y : ZMod p, ((x,y) = z ∨ (y,x) = z) ∧
        ∃ i j : ℕ, i+1 < j ∧ j ≤ l.length ∧
          (l.take i).sum = -x ∧ (l.take j).sum = -y ∧
          ∀ c : ℕ, i < c → c < j →
            ∃ u v : ℕ, 0 < u ∧ u ≤ c ∧ c ≤ v ∧ v < l.length ∧ u+1 < v ∧
              (l.take u).sum = x + (l.take v).sum) →
    ∃ l : List (ZMod p), l.Nodup ∧ l.toFinset = A ∧ IsValidOrdering l

theorem main : H1 → H2 → OMA.R_erdos_475_R1_H2_R1.H2 := by
  intro dense sparse p hp A k card bound zero total det hk kl lift mini sizes split opp pairs paths
  by_contra bad
  by_cases big : A.offDiag.card ≤ 6*((A ×ˢ A).filter fun z => z.1+z.2 ∈ A).card
  · apply bad
    apply dense p A k card bound zero total det hk kl lift mini sizes split opp big pairs
    intro a ha b hb ne nz out
    refine ⟨(paths a ha b hb ne nz out).1,?_⟩
    rintro l ⟨nd,set,path⟩ c hc
    exact at_cut path c hc (obstruct ha hb ne nd set bad c hc)
  apply bad
  apply sparse p A k card bound zero total det hk kl lift mini sizes split opp
    (many_pairs A (lt_of_not_ge big))
  rintro ⟨a,b⟩ h
  obtain ⟨hab,out,ab,ba⟩ := mem_filter.mp h
  obtain ⟨ha,hb,ne⟩ := mem_offDiag.mp hab
  have nz : a+b ≠ 0 := fun e => opp a ha ((eq_neg_of_add_eq_zero_right e) ▸ hb)
  obtain ⟨ex,hits⟩ := paths a ha b hb ne.symm nz out
  refine ⟨ex,?_⟩
  rintro l ⟨nd,set,path⟩
  obtain ⟨⟨i,hi,pi⟩,⟨j,hj,pj⟩⟩ := hits l ⟨nd,set,path⟩
  have sum : l.sum = -a-b := by
    rw [← sums nd,set,sum_erase_eq_sub (f := fun z => z) (mem_erase.mpr ⟨ne.symm,hb⟩),
      sum_erase_eq_sub (f := fun z => z) ha,total,zero_sub]
  rcases lt_trichotomy i j with ij|ij|ji
  · obtain ⟨gap,cover⟩ := interior ha hb ne.symm zero opp ab nd set path bad sum ij hj pi pj
    exact ⟨a,b,.inl rfl,i,j,gap,hj,pi,pj,cover⟩
  · subst j
    exact (ne (neg_injective (pi.symm.trans pj))).elim
  · rw [erase_right_comm] at set
    rw [show -a-b = -b-a by abel] at sum
    obtain ⟨gap,cover⟩ := interior hb ha ne zero opp ba nd set path bad sum ji hi pj pi
    exact ⟨b,a,.inr rfl,j,i,gap,hi,pj,pi,cover⟩

end OMA.R_erdos_475_R1_H2_R1_H2_R1
