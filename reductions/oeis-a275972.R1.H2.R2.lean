import OMAReductions.R_oeis_a275972_R1
import Mathlib

-- Credit: @Falcury
/-!
# Binary prefixes and jumps of the extension test

Deleting a part g from a set whose subset sums are g-separated doubles
the required separation, exactly. Peel off 1,2,4,... until the first
missing power g = 2^r. The residual sum at total w is w+1−g.

Now remove the maximum, a device also used in the other reductions
of A275972. Given the remaining set c, test the proposed maximum against
the differences of two subset sums of c. The forbidden integer interval
has width 2g−1. When w advances one step, a loss must hit exactly the
new endpoint. For at most two elements in c that equality is impossible
by parity, so residual sets of size at most three need no hypothesis.

The open comparisons only concern the jumps on longer residual sets.
H1 is for the missing part 1. H2 treats nonempty binary prefixes.
-/
namespace OMA.R_oeis_a275972_R1_H2_R2

open Finset
open scoped Classical

section
variable (G : ℕ → Finset ℕ → Prop)
  (hg : ∀ g s, G g s ↔ ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A ≠ B →
      A.sum id + g ≤ B.sum id ∨ B.sum id + g ≤ A.sum id)

include hg

lemma below {g : ℕ} {s : Finset ℕ} (p : 0 < g) (hs : G g s) (x : ℕ) (hx : x ∈ s) :
    g ≤ x := by
  have b := (hg _ _).mp hs ∅ (mem_powerset.mpr (empty_subset _)) {x}
    (mem_powerset.mpr (singleton_subset_iff.mpr hx)) (by simp)
  simp only [sum_empty, sum_singleton, id_eq] at b
  omega

lemma extend {g z : ℕ} {c : Finset ℕ} (fresh : z ∉ c) :
    G g (insert z c) ↔ G g c ∧
      ∀ A ∈ c.powerset, ∀ B ∈ c.powerset,
        z + A.sum id + g ≤ B.sum id ∨ B.sum id + g ≤ z + A.sum id := by
  have sub := powerset_mono.mpr (subset_insert z c)
  have no (A) (ha : A ∈ c.powerset) : z ∉ A :=
    fun h => fresh (mem_powerset.mp ha h)
  have ins (A) (ha : A ∈ c.powerset) : insert z A ∈ (insert z c).powerset :=
    mem_powerset.mpr (insert_subset_insert z (mem_powerset.mp ha))
  have eq (A) (ha : A ∈ c.powerset) : (insert z A).sum id = z + A.sum id :=
    sum_insert (no A ha)
  rw [hg,hg]
  constructor
  · intro h
    refine ⟨fun A ha B hb ne => h A (sub ha) B (sub hb) ne,?_⟩
    intro A ha B hb
    have ne : insert z A ≠ B := fun he => no B hb (he ▸ mem_insert_self _ _)
    simpa only [eq A ha] using h _ (ins A ha) _ (sub hb) ne
  · rintro ⟨sep,test⟩ A ha B hb ne
    rw [powerset_insert, mem_union, mem_image] at ha hb
    rcases ha with ha|⟨A,ha,rfl⟩ <;> rcases hb with hb|⟨B,hb,rfl⟩
    · exact sep A ha B hb ne
    · rw [eq B hb]
      exact (test B hb A ha).symm
    · rw [eq A ha]
      exact test A ha B hb
    · have h := sep A ha B hb (fun he => ne (by rw [he]))
      rw [eq A ha,eq B hb]
      omega

lemma peel {g : ℕ} {c : Finset ℕ} (fresh : g ∉ c) :
    G g (insert g c) ↔ G (g+g) c := by
  rw [extend G hg fresh,hg,hg]
  constructor
  · rintro ⟨sep,test⟩ A ha B hb ne
    have := sep A ha B hb ne
    have := test A ha B hb
    have := test B hb A ha
    omega
  · intro sep
    constructor
    · intro A ha B hb ne
      have := sep A ha B hb ne
      omega
    · intro A ha B hb
      by_cases he : A = B
      · rw [he]; omega
      have := sep A ha B hb he
      omega

variable {n : ℕ} (B : ℕ → ℕ → Finset (Finset ℕ))
  (hb : ∀ r w s, s ∈ B r w ↔ s ⊆ Icc 1 (n+1) ∧ s.sum id + 2^r = w+1 ∧
    G (2^r) s ∧ 4 < s.card + r)

include hb

lemma next_layer (r w : ℕ) (hw : w ≤ n+1) :
    ((B r w).filter fun s => 2^r ∈ s).card = (B (r+1) w).card := by
  let g := 2^r
  have pos : 0 < g := by unfold g; positivity
  have pw : 2^(r+1) = g+g := by unfold g; rw [pow_succ]; omega
  have fresh (s) (hs : s ∈ B (r+1) w) : g ∉ s := by
    intro h
    have hi := (hb _ _ _).mp hs
    have := below G hg (by positivity) hi.2.2.1 g h
    omega
  symm
  apply card_bij (fun s _ => insert g s)
  · intro s hs
    obtain ⟨sub,sum,sep,size⟩ := (hb _ _ _).mp hs
    rw [pw] at sum sep
    have no := fresh s hs
    refine mem_filter.mpr ⟨(hb _ _ _).mpr ⟨insert_subset (mem_Icc.mpr ?_) sub,?_,
      (peel G hg no).mpr sep,?_⟩,mem_insert_self _ _⟩
    · omega
    · rw [sum_insert no,id_eq]; change g + s.sum id + g = _; omega
    · rw [card_insert_of_notMem no]; omega
  · intro s hs t ht he
    have hh := congrArg (fun u : Finset ℕ => u.erase g) he
    simpa only [erase_insert (fresh s hs), erase_insert (fresh t ht)] using hh
  · intro s hs
    obtain ⟨hs,mem⟩ := mem_filter.mp hs
    have mem' : g ∈ s := mem
    refine ⟨s.erase g,?_,insert_erase mem'⟩
    obtain ⟨sub,sum,sep,size⟩ := (hb _ _ _).mp hs
    rw [hb,pw]
    have no : g ∉ s.erase g := notMem_erase _ _
    have ins := insert_erase mem'
    have hsum : g + (s.erase g).sum id = s.sum id := by
      simpa only [sum_insert no,id_eq] using congrArg (fun u : Finset ℕ => u.sum id) ins
    refine ⟨(erase_subset _ _).trans sub,?_,(peel G hg no).mp ?_,?_⟩
    · change s.sum id + g = w+1 at sum
      omega
    · rwa [ins]
    · rw [card_erase_of_mem mem']
      omega

variable (C : ℕ → ℕ → Finset (Finset ℕ))
  (hc : ∀ r w c, c ∈ C r w ↔
    let g := 2^r
    c ⊆ Icc 1 (n+1) ∧ G g c ∧ 4 ≤ c.card + r ∧
    (∀ a ∈ c, g < a) ∧ c.sum id + 2*g ≤ w ∧
    (∀ a ∈ c, a + c.sum id + g ≤ w) ∧
    (∀ A ∈ c.powerset, ∀ D ∈ c.powerset,
      w+1 + A.sum id ≤ c.sum id + D.sum id ∨ c.sum id + D.sum id + 2*g ≤ w+1 + A.sum id))

include hc

lemma chart (r w : ℕ) (hw : w ≤ n+1) :
    (C r w).card = ((B r w).filter fun s => 2^r ∉ s ∧ s.Nonempty).card := by
  let g := 2^r
  let z := fun c : Finset ℕ => w+1 - (c.sum id + g)
  have gp : 0 < g := by unfold g; positivity
  have above (c) (h : c ∈ C r w) (a : ℕ) (ha : a ∈ c) : a < z c := by
    have := ((hc _ _ _).mp h).2.2.2.2.2.1 a ha
    unfold z g
    omega
  have fresh (c) (h : c ∈ C r w) : z c ∉ c :=
    fun he => (lt_irrefl _) (above c h _ he)
  apply card_bij (fun c _ => insert (z c) c)
  · intro c h
    obtain ⟨sub,sep,size,small,bnd,_,test⟩ := (hc _ _ _).mp h
    change c.sum id + 2*g ≤ w at bnd
    have eq : z c + c.sum id + g = w+1 := by unfold z; omega
    have hi : g < z c := by omega
    have no := fresh c h
    rw [mem_filter,hb,sum_insert no,id_eq,card_insert_of_notMem no]
    refine ⟨⟨insert_subset (mem_Icc.mpr (by omega)) sub,eq,
      (extend G hg no).mpr ⟨sep,?_⟩,by omega⟩,?_,insert_nonempty _ _⟩
    · intro A ha D hd
      have := test A ha D hd
      unfold g at eq
      omega
    · rw [mem_insert]
      rintro (he|he)
      · exact hi.ne he
      · exact (lt_irrefl _ (small _ he))
  · intro c h d h' eq
    have e : z c = z d := by
      by_contra ne
      have x := mem_insert_self (z c) c
      have y := mem_insert_self (z d) d
      rw [eq,mem_insert] at x
      rw [← eq,mem_insert] at y
      exact (lt_asymm (above d h' _ (x.resolve_left ne))) (above c h _ (y.resolve_left (Ne.symm ne)))
    have hh := congrArg (fun u : Finset ℕ => u.erase (z c)) eq
    change (insert (z c) c).erase (z c) = (insert (z d) d).erase (z c) at hh
    rwa [erase_insert (fresh c h),e,erase_insert (fresh d h')] at hh
  · intro s hs
    obtain ⟨h,no,ne⟩ := mem_filter.mp hs
    obtain ⟨sub,sum,sep,size⟩ := (hb _ _ _).mp h
    let m := s.max' ne
    let c := s.erase m
    have mem : m ∈ s := max'_mem _ _
    have hi (a) (ha : a ∈ s) : g < a :=
      lt_of_le_of_ne (below G hg gp sep a ha) (by intro eq; exact no (show g ∈ s from eq.symm ▸ ha))
    have big := hi _ mem
    have nd : m ∉ c := notMem_erase _ _
    have eq : insert m c = s := insert_erase mem
    have mx (a) (ha : a ∈ c) : a < m :=
      lt_of_le_of_ne (le_max' _ _ (mem_of_mem_erase ha)) (mem_erase.mp ha).1
    rw [← eq,sum_insert nd,id_eq] at sum
    change m + c.sum id + 2^r = w+1 at sum
    rw [← eq,card_insert_of_notMem nd] at size
    rw [← eq,extend G hg nd] at sep
    refine ⟨c,(hc _ _ _).mpr ?_,?_⟩
    · refine ⟨(erase_subset _ _).trans sub,sep.1,by omega,
        fun a ha => hi a (mem_of_mem_erase ha),?_,?_,?_⟩
      · unfold g at big; omega
      · intro a ha
        have := mx a ha
        omega
      · intro A ha D hd
        have := sep.2 A ha D hd
        omega
    · rw [show z c = m by unfold z g; omega,eq]

omit hg hb hc in
lemma at_most_one {s : Finset ℕ} {u : ℕ} (size : s.card ≤ 1) (bound : ∀ a ∈ s, a ≤ u) :
    s.sum id ≤ u := by
  by_cases ne : s.Nonempty
  · obtain ⟨x,hx⟩ := card_eq_one.mp (show s.card = 1 from
      le_antisymm size (card_pos.mpr ne))
    simpa [hx] using bound x (by rw [hx]; simp)
  · rw [not_nonempty_iff_eq_empty.mp ne,sum_empty]
    omega

omit hg hb in
lemma jump {r : ℕ} {c : Finset ℕ} (ev : Even n) (loss : c ∈ C r n \ C r (n+1)) :
    3 ≤ c.card ∧ ∃ A ∈ c.powerset, ∃ D ∈ c.powerset,
      c.sum id + D.sum id = n+1 + A.sum id := by
  obtain ⟨h,no⟩ := mem_sdiff.mp loss
  obtain ⟨sub,sep,size,small,bnd,mx,test⟩ := (hc _ _ _).mp h
  have ex : ∃ A ∈ c.powerset, ∃ D ∈ c.powerset, c.sum id + D.sum id = n+1 + A.sum id := by
    by_contra! hne
    refine no ((hc _ _ _).mpr ⟨sub,sep,size,small,by omega,?_,?_⟩)
    · intro a ha
      have := mx a ha
      omega
    · intro A ha D hd
      have := test A ha D hd
      have := hne A ha D hd
      omega
  refine ⟨?_,ex⟩
  obtain ⟨A,ha,D,hd,eq⟩ := ex
  have asub := mem_powerset.mp ha
  have dsub := mem_powerset.mp hd
  have ub (s : Finset ℕ) (sub : s ⊆ c) (hs : s.card ≤ 1) :
      s.sum id ≤ n - c.sum id :=
    at_most_one hs (fun a ha => by have := mx a (sub ha); omega)
  by_contra! few
  have de : D = c := by
    by_contra ne
    have := card_lt_card (show D ⊂ c from ⟨dsub,fun e => ne (Subset.antisymm dsub e)⟩)
    have := ub D dsub (by omega)
    omega
  subst D
  by_cases emp : A = ∅
  · rw [emp,sum_empty] at eq
    obtain ⟨t,ht⟩ := ev
    omega
  have lt := card_lt_card (show c \ A ⊂ c from sdiff_ssubset asub
    (nonempty_iff_ne_empty.mpr emp))
  have := ub (c \ A) sdiff_subset (by omega)
  have : (c \ A).sum id + A.sum id = c.sum id := sum_sdiff asub
  omega

lemma layers (ev : Even n) (pos : 0 < n)
    (test : ∀ r : ℕ, ((C r n \ C r (n+1)).filter (fun c => 3 ≤ c.card ∧
      ∃ A ∈ c.powerset, ∃ D ∈ c.powerset, c.sum id + D.sum id = n+1 + A.sum id)).card ≤
    ((C r (n+1) \ C r n).filter (fun c => 3 ≤ c.card)).card) :
    (B 0 n).card ≤ (B 0 (n+1)).card := by
  have cmp (r : ℕ) : (C r n).card ≤ (C r (n+1)).card := by
    have sub : C r n \ C r (n+1) ⊆
        (C r n \ C r (n+1)).filter (fun c => 3 ≤ c.card ∧
          ∃ A ∈ c.powerset, ∃ D ∈ c.powerset, c.sum id + D.sum id = n+1 + A.sum id) :=
      fun c h => mem_filter.mpr ⟨h,jump G C hc ev h⟩
    have t := (card_le_card sub).trans ((test r).trans (card_filter_le _ _))
    have l := card_sdiff_add_card_inter (C r n) (C r (n+1))
    have u := card_sdiff_add_card_inter (C r (n+1)) (C r n)
    rw [inter_comm] at u
    omega
  have ne (r : ℕ) (s) (hs : s ∈ B r n) : s.Nonempty := by
    by_contra no
    have eq := ((hb _ _ _).mp hs).2.1
    rw [not_nonempty_iff_eq_empty.mp no,sum_empty,zero_add] at eq
    obtain ⟨t,ht⟩ := ev
    cases r with
    | zero => rw [pow_zero] at eq; omega
    | succ r => rw [pow_succ] at eq; omega
  have aux (k r : ℕ) (bound : n+1 ≤ k+r) :
      (B r n).card ≤ (B r (n+1)).card := by
    induction k generalizing r with
    | zero =>
      have empty : B r n = ∅ := by
        apply eq_empty_of_forall_notMem
        intro s hs
        have := ((hb _ _ _).mp hs).2.1
        have := Nat.lt_two_pow_self (n := r)
        omega
      simp [empty]
    | succ k ih =>
      have st := ih (r+1) (by omega)
      have rec' := (next_layer G hg B hb r n (by omega)).le.trans
        (st.trans (next_layer G hg B hb r (n+1) le_rfl).ge)
      have left := chart G hg B hb C hc r n (by omega)
      have right := chart G hg B hb C hc r (n+1) le_rfl
      have l : ((B r n).filter fun s => 2^r ∉ s).card ≤ (C r n).card := by
        rw [left]
        apply card_le_card
        intro s h
        obtain ⟨h,hh⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨h,hh,ne r s h⟩
      have u : (C r (n+1)).card ≤ ((B r (n+1)).filter fun s => 2^r ∉ s).card := by
        rw [right]
        apply card_le_card
        intro s h
        obtain ⟨h,hh,_⟩ := mem_filter.mp h
        exact mem_filter.mpr ⟨h,hh⟩
      have add := Nat.add_le_add rec' (l.trans ((cmp r).trans u))
      rw [card_filter_add_card_filter_not,card_filter_add_card_filter_not] at add
      exact add
  exact aux (n+1) 0 (by omega)

end

/-- No initial 1. Count the new forbidden endpoints and the compensating gains. -/
def H1 : Prop :=
  ∀ n : ℕ, Even n → 0 < n →
  let G := fun (g : ℕ) (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A ≠ B →
      A.sum id + g ≤ B.sum id ∨ B.sum id + g ≤ A.sum id
  let C := fun (r w : ℕ) => (Icc 1 (n+1)).powerset.filter fun c =>
    let g := 2^r
    G g c ∧ 4 ≤ c.card + r ∧
    (∀ a ∈ c, g < a) ∧ c.sum id + 2*g ≤ w ∧
    (∀ a ∈ c, a + c.sum id + g ≤ w) ∧
    (∀ A ∈ c.powerset, ∀ D ∈ c.powerset,
      w+1 + A.sum id ≤ c.sum id + D.sum id ∨ c.sum id + D.sum id + 2*g ≤ w+1 + A.sum id)
  let r := 0
  ((C r n \ C r (n+1)).filter (fun c => 3 ≤ c.card ∧
      ∃ A ∈ c.powerset, ∃ D ∈ c.powerset, c.sum id + D.sum id = n+1 + A.sum id)).card ≤
    ((C r (n+1) \ C r n).filter (fun c => 3 ≤ c.card)).card

/-- A nonempty initial binary prefix. Both counts are on the smaller cores. -/
def H2 : Prop :=
  ∀ n : ℕ, Even n → 0 < n →
  let G := fun (g : ℕ) (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A ≠ B →
      A.sum id + g ≤ B.sum id ∨ B.sum id + g ≤ A.sum id
  let C := fun (r w : ℕ) => (Icc 1 (n+1)).powerset.filter fun c =>
    let g := 2^r
    G g c ∧ 4 ≤ c.card + r ∧
    (∀ a ∈ c, g < a) ∧ c.sum id + 2*g ≤ w ∧
    (∀ a ∈ c, a + c.sum id + g ≤ w) ∧
    (∀ A ∈ c.powerset, ∀ D ∈ c.powerset,
      w+1 + A.sum id ≤ c.sum id + D.sum id ∨ c.sum id + D.sum id + 2*g ≤ w+1 + A.sum id)
  ∀ r : ℕ, 0 < r →
  ((C r n \ C r (n+1)).filter (fun c => 3 ≤ c.card ∧
      ∃ A ∈ c.powerset, ∃ D ∈ c.powerset, c.sum id + D.sum id = n+1 + A.sum id)).card ≤
    ((C r (n+1) \ C r n).filter (fun c => 3 ≤ c.card)).card

theorem main : H1 → H2 → OMA.R_oeis_a275972_R1.H2 := by
  intro first later n ev pos
  let G := fun (g : ℕ) (s : Finset ℕ) => ∀ A ∈ s.powerset, ∀ B ∈ s.powerset, A ≠ B →
      A.sum id + g ≤ B.sum id ∨ B.sum id + g ≤ A.sum id
  let C := fun (r w : ℕ) => (Icc 1 (n+1)).powerset.filter fun c =>
    let g := 2^r
    G g c ∧ 4 ≤ c.card + r ∧
    (∀ a ∈ c, g < a) ∧ c.sum id + 2*g ≤ w ∧
    (∀ a ∈ c, a + c.sum id + g ≤ w) ∧
    (∀ A ∈ c.powerset, ∀ D ∈ c.powerset,
      w+1 + A.sum id ≤ c.sum id + D.sum id ∨ c.sum id + D.sum id + 2*g ≤ w+1 + A.sum id)
  let B := fun (r w : ℕ) => (Icc 1 (n+1)).powerset.filter fun s =>
    s.sum id + 2^r = w+1 ∧ G (2^r) s ∧ 4 < s.card + r
  have hb (r w : ℕ) (s) : s ∈ B r w ↔ s ⊆ Icc 1 (n+1) ∧
      s.sum id + 2^r = w+1 ∧ G (2^r) s ∧ 4 < s.card + r := by
    simp only [B,mem_filter,mem_powerset]
  have hc (r w : ℕ) (c) : c ∈ C r w ↔
    let g := 2^r
    c ⊆ Icc 1 (n+1) ∧ G g c ∧ 4 ≤ c.card + r ∧
    (∀ a ∈ c, g < a) ∧ c.sum id + 2*g ≤ w ∧
    (∀ a ∈ c, a + c.sum id + g ≤ w) ∧
    (∀ A ∈ c.powerset, ∀ D ∈ c.powerset,
      w+1 + A.sum id ≤ c.sum id + D.sum id ∨ c.sum id + D.sum id + 2*g ≤ w+1 + A.sum id) := by
    simp only [C,mem_filter,mem_powerset]
  have comp := layers G (fun _ _ => Iff.rfl) B hb C hc ev pos
    (by
      intro r
      cases r with
      | zero => exact first n ev pos
      | succ r => exact later n ev pos _ (by omega))
  have start (w : ℕ) (hw : w ≤ n+1) :
      B 0 w = (((Icc 1 w).powerset.filter (fun s =>
        s.sum id = w ∧
        ∀ A ∈ s.powerset, ∀ D ∈ s.powerset, A.sum id = D.sum id → A = D)).filter
        fun s => 4 < s.card) := by
    ext s
    rw [hb,mem_filter,mem_filter,mem_powerset,pow_zero,add_zero,Nat.add_right_cancel_iff]
    constructor
    · rintro ⟨sub,sum,sep,size⟩
      refine ⟨⟨?_,sum,?_⟩,size⟩
      · intro a ha
        have h : a ≤ s.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) ha
        exact mem_Icc.mpr ⟨(mem_Icc.mp (sub ha)).1,h.trans_eq sum⟩
      · intro A ha D hd eq
        by_contra ne
        have := sep A ha D hd ne
        omega
    · rintro ⟨⟨sub,sum,sep⟩,size⟩
      refine ⟨sub.trans (Icc_subset_Icc le_rfl hw),sum,?_,size⟩
      intro A ha D hd ne
      have neq := mt (sep A ha D hd) ne
      omega
  rwa [start n (by omega),start (n+1) le_rfl] at comp


end OMA.R_oeis_a275972_R1_H2_R2
