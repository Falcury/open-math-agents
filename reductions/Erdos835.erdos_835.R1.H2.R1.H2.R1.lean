import OMAReductions.R_Erdos835_erdos_835_R1_H2_R1
import Mathlib

/-
# A local threshold for the prescribed Johnson colouring in Erdős 835

Mark three points. On stars with at most one marked point in the core,
require all seventeen colours. On the other stars retain comparisons
involving a marked extension. Replace the remaining comparisons by
one bound on unmarked blocks through each unmarked 12-set.

The threshold 33 comes from a 19-point link. For a fixed colour let g count
unmarked triples, a,b,c count triples with just the indicated marked point,
and d,e,f count triples with the indicated pair of marked points. Then

  a+b+c+3g = 120,   d+e+2a = d+f+2b = e+f+2c = 16.

So d+e+f = 3g−96 and d,e,f have the same parity. The condition g ≤ 33
is equivalent to each pair occurring at most once. The last stars follow
by the odd clique argument. The given cyclic boundary never changes.

ThreeHoles.criterion proves equivalence. ThreeHoles.necessary identifies
the colour on R ∪ T from the unmarked blocks. Its count is 32 and every
other colour has count 33.

ThreeHoles.two_marked proves the general counting step (H2) outright.
H1 remains a construction problem. There is no assumption of cyclic
symmetry outside the prescribed data.
-/

namespace OMA.R_Erdos835_erdos_835_R1_H2_R1_H2_R1
open Finset
namespace ThreeHoles

/-- Count a family of (n+1)-sets by one-point extensions of its n-faces. -/
lemma down {α : Type} [DecidableEq α] (W : Finset α) (n : ℕ)
    (p : Finset α → Prop) [DecidablePred p] :
    (∑ A ∈ W.powersetCard n, ∑ u ∈ W \ A, if p (insert u A) then 1 else 0) =
      (n+1) * ((W.powersetCard (n+1)).filter p).card := by
  let F := (W.powersetCard (n+1)).filter p
  have one (A) (hA : A ∈ W.powersetCard n) :
      (∑ u ∈ W \ A, if p (insert u A) then 1 else 0) =
        ∑ T ∈ F, if A ⊆ T then 1 else 0 := by
    obtain ⟨le,sz⟩ := mem_powersetCard.mp hA
    rw [sum_boole,sum_boole]
    apply card_bij (fun u _ => insert u A)
    · intro u hu
      obtain ⟨mem,hp⟩ := mem_filter.mp hu
      obtain ⟨uw,ua⟩ := mem_sdiff.mp mem
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr
        ⟨insert_subset uw le,by rw [card_insert_of_notMem ua,sz]⟩,hp⟩,subset_insert ..⟩
    · intro i hi j hj eq
      have mi : i ∈ insert j A := eq ▸ mem_insert_self _ _
      exact (mem_insert.mp mi).resolve_right (mem_sdiff.mp (mem_filter.mp hi).1).2
    intro T ht
    obtain ⟨mem,at'⟩ := mem_filter.mp ht
    obtain ⟨wt,hp⟩ := mem_filter.mp mem
    obtain ⟨tw,ts⟩ := mem_powersetCard.mp wt
    have d : (T \ A).card = 1 := by rw [card_sdiff_of_subset at',ts,sz]; omega
    obtain ⟨u,hu⟩ := card_eq_one.mp d
    have eq : insert u A = T := by rw [← singleton_union,← hu,sdiff_union_of_subset at']
    have memu : u ∈ T \ A := by simp [hu]
    obtain ⟨ut,ua⟩ := mem_sdiff.mp memu
    exact ⟨u,mem_filter.mpr ⟨mem_sdiff.mpr ⟨tw ut,ua⟩,eq.symm ▸ hp⟩,eq⟩
  rw [sum_congr rfl one,sum_comm]
  have two (T) (ht : T ∈ F) : (∑ A ∈ W.powersetCard n, if A ⊆ T then 1 else 0) = n+1 := by
    obtain ⟨tw,sz⟩ := mem_powersetCard.mp (mem_filter.mp ht).1
    have e : (W.powersetCard n).filter (· ⊆ T) = T.powersetCard n := by
      ext A
      simp only [mem_filter,mem_powersetCard]
      exact ⟨fun h => ⟨h.2,h.1.2⟩,fun h => ⟨⟨h.1.trans tw,h.2⟩,h.1⟩⟩
    rw [sum_boole,e,card_powersetCard,sz,Nat.choose_succ_self_right,Nat.cast_id]
  rw [sum_congr rfl two,sum_const,smul_eq_mul,mul_comm]

variable {α : Type} [DecidableEq α]

private def hits (W : Finset α) (n : ℕ) (p : Finset α → Prop) [DecidablePred p] :=
  ((W.powersetCard n).filter p).card

lemma faces (W : Finset α) (hw : W.card = 16) (p : Finset α → Prop) [DecidablePred p]
    (x y z : α)
    (h : ∀ A ∈ W.powersetCard 2, (if p (insert x A) then 1 else 0) +
      (if p (insert y A) then 1 else 0) + (if p (insert z A) then 1 else 0) +
      (∑ u ∈ W \ A, if p (insert u A) then 1 else 0) = (1:ℕ)) :
    hits W 2 (fun S => p (insert x S)) + hits W 2 (fun S => p (insert y S)) +
      hits W 2 (fun S => p (insert z S)) + 3 * hits W 3 p = 120 := by
  have g := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,down,sum_const,card_powersetCard,hw] at g
  simp only [sum_boole,Nat.cast_id,smul_eq_mul,mul_one] at g
  exact g

lemma arms (W : Finset α) (hw : W.card = 16) (p : Finset α → Prop) [DecidablePred p]
    (x y z : α)
    (h : ∀ A ∈ W.powersetCard 1, (if p (insert x (insert y A)) then 1 else 0) +
      (if p (insert x (insert z A)) then 1 else 0) +
      (∑ u ∈ W \ A, if p (insert x (insert u A)) then 1 else 0) = (1:ℕ)) :
    hits W 1 (fun S => p (insert x (insert y S))) + hits W 1 (fun S => p (insert x (insert z S))) +
      2 * hits W 2 (fun S => p (insert x S)) = 16 := by
  have g := sum_congr rfl h
  rw [sum_add_distrib,sum_add_distrib,down W 1 (fun S => p (insert x S)),
    sum_const,card_powersetCard,hw] at g
  simp only [sum_boole,Nat.cast_id,smul_eq_mul,mul_one] at g
  exact g

lemma arithmetic (a b c d e f g : ℕ) (hb : a+b+c+3*g=120)
    (hx : d+e+2*a=16) (hy : d+f+2*b=16) (hz : e+f+2*c=16) :
    32 ≤ g ∧ (g ≤ 33 ↔ d ≤ 1 ∧ e ≤ 1 ∧ f ≤ 1) ∧ d+e+f+96 = 3*g := by
  have sums : d+e+f+96 = 3*g := by omega
  by_cases sm : g ≤ 33
  · have eq : g = 32 ∨ g = 33 := by omega
    rcases eq with rfl|rfl
    · omega
    have d1 : 0 < d := by omega
    have e1 : 0 < e := by omega
    have f1 : 0 < f := by omega
    omega
  omega

lemma test (W T : Finset α) (hw : W.card = 16) (dt : Disjoint W T)
    (p : Finset α → Prop) [DecidablePred p]
    (sat : ∀ A : Finset α, A ⊆ W ∪ T → A.card = 2 → (A ∩ T).card ≤ 1 →
      (∑ u ∈ (W ∪ T) \ A, if p (insert u A) then 1 else 0) = (1:ℕ))
    (x y z : α) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (ht : T = {x,y,z}) :
    32 ≤ hits W 3 p ∧ (hits W 3 p ≤ 33 ↔
      hits W 1 (fun S => p (insert x (insert y S))) ≤ 1 ∧
      hits W 1 (fun S => p (insert x (insert z S))) ≤ 1 ∧
      hits W 1 (fun S => p (insert y (insert z S))) ≤ 1) ∧
      hits W 1 (fun S => p (insert x (insert y S))) +
      hits W 1 (fun S => p (insert x (insert z S))) +
      hits W 1 (fun S => p (insert y (insert z S))) + 96 = 3 * hits W 3 p := by
  have arm (i j k : α) (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) (e : T = {i,j,k}) :
      hits W 1 (fun S => p (insert i (insert j S))) +
      hits W 1 (fun S => p (insert i (insert k S))) +
      2 * hits W 2 (fun S => p (insert i S)) = 16 := by
    apply arms W hw
    intro A hA
    obtain ⟨le,sz⟩ := mem_powersetCard.mp hA
    have hi : i ∉ W := fun h => disjoint_left.mp dt h (by simp [e])
    have hj : j ∉ W := fun h => disjoint_left.mp dt h (by simp [e])
    have hk : k ∉ W := fun h => disjoint_left.mp dt h (by simp [e])
    have ia : i ∉ A := fun h => hi (le h)
    have side : (insert i A ∩ T) ⊆ ({i} : Finset α) := by
      intro u hu
      obtain ⟨a,t⟩ := mem_inter.mp hu
      exact mem_singleton.mpr ((mem_insert.mp a).resolve_right (fun g => disjoint_left.mp dt (le g) t))
    have s := sat (insert i A) (insert_subset (by simp [e]) (le.trans subset_union_left))
      (by rw [card_insert_of_notMem ia,sz]) (by simpa using card_le_card side)
    have g : (W ∪ T) \ insert i A = insert j (insert k (W \ A)) := by
      have ja : j ∉ A := fun h => hj (le h)
      have ka : k ∉ A := fun h => hk (le h)
      rw [e]
      ext v
      simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
      grind only
    rw [g,sum_insert (by simp [jk,hj]),sum_insert (by simp [hk])] at s
    have r (u : α) : insert u (insert i A) = insert i (insert u A) := insert_comm ..
    simp_rw [r] at s
    rwa [add_assoc]
  have h1 := arm x y z xy xz yz ht
  have h2 := arm y x z xy.symm yz xz (by rw [ht,insert_comm x y])
  have h3 := arm z x y xz.symm yz.symm xy (by ext; simp [ht]; tauto)
  simp_rw [insert_comm y x] at h2
  simp_rw [insert_comm z x,insert_comm z y] at h3
  apply arithmetic _ _ _ _ _ _ _ _ h1 h2 h3
  apply faces W hw p x y z
  intro A hA
  obtain ⟨le,sz⟩ := mem_powersetCard.mp hA
  have di := Disjoint.mono_left le dt
  have s := sat A (le.trans subset_union_left) sz (by simp [disjoint_iff_inter_eq_empty.mp di])
  have a : x ∉ W := fun h => disjoint_left.mp dt h (by simp [ht])
  have b : y ∉ W := fun h => disjoint_left.mp dt h (by simp [ht])
  have c : z ∉ W := fun h => disjoint_left.mp dt h (by simp [ht])
  have g : (W ∪ T) \ A = insert x (insert y (insert z (W \ A))) := by
    have xa : x ∉ A := fun h => a (le h)
    have ya : y ∉ A := fun h => b (le h)
    have za : z ∉ A := fun h => c (le h)
    rw [ht]
    ext v
    simp only [mem_sdiff,mem_insert,mem_union,mem_singleton]
    grind only
  rw [g,sum_insert (by simp [xy,xz,a]),sum_insert (by simp [yz,b]),sum_insert (by simp [c])] at s
  simpa only [add_assoc] using s

lemma star_sum (U S : Finset α) (hu : U.card = 31) (ss : S ⊆ U) (sz : S.card = 14)
    (c : Finset α → Fin 17)
    (hin : ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S))
    (i : Fin 17) :
    (∑ a ∈ U \ S, if c (insert a S) = i then 1 else 0) = (1:ℕ) := by
  let f (a : α) := c (insert a S)
  have he : Set.InjOn f (↑(U \ S) : Set α) :=
    fun a ha b hb eq => Classical.byContradiction fun ab => hin a ha b hb ab eq
  have full : (U \ S).image f = univ := by
    apply eq_univ_of_card
    rw [card_image_of_injOn he,card_sdiff_of_subset ss,hu,sz,Fintype.card_fin]
  have hi : i ∈ (U \ S).image f := full.symm ▸ mem_univ i
  obtain ⟨a,ma,e⟩ := mem_image.mp hi
  rw [sum_eq_single_of_mem a ma]
  · exact if_pos e
  intro b mb ne
  exact if_neg fun eb => ne (he mb ma (eb.trans e.symm))


lemma two_marked {U T : Finset α} (hu : U.card = 31) (ht : T.card = 3) (tu : T ⊆ U)
    (c : Finset α → Fin 17)
    (base : ∀ S ∈ U.powersetCard 14, (S ∩ T).card ≤ 1 →
      ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S))
    (cap : ∀ R ∈ (U \ T).powersetCard 12, ∀ i : Fin 17,
      ((((U \ T) \ R).powersetCard 3).filter (fun A => c (A ∪ R) = i)).card ≤ 33)
    (S : Finset α) (hS : S ∈ U.powersetCard 14) (sz : (S ∩ T).card = 2)
    (u : α) (hu' : u ∈ U \ S) (v : α) (hv' : v ∈ U \ S)
    (ut : u ∉ T) (vt : v ∉ T) (eq : c (insert u S) = c (insert v S)) : u = v := by
  let R := S \ T
  let W := (U \ T) \ R
  let i := c (insert v S)
  let p := fun A => c (A ∪ R) = i
  obtain ⟨su,sn⟩ := mem_powersetCard.mp hS
  have rs : R ⊆ U \ T := sdiff_subset_sdiff su (Subset.refl T)
  have rn : R.card = 12 := by
    have := card_sdiff_add_card_inter S T
    unfold R; omega
  have wn : W.card = 16 := by
    unfold W; rw [card_sdiff_of_subset rs,card_sdiff_of_subset tu,hu,ht,rn]
  have dt : Disjoint W T := Disjoint.mono_left sdiff_subset disjoint_sdiff.symm
  have sat (A : Finset α) (le : A ⊆ W ∪ T) (an : A.card = 2) (at' : (A ∩ T).card ≤ 1) :
      (∑ a ∈ (W ∪ T) \ A, if p (insert a A) then 1 else 0) = (1:ℕ) := by
    have side : W ∪ T = U \ R := by
      unfold W R
      ext w
      have h := @tu w
      simp only [mem_sdiff,mem_union]; grind only
    rw [side] at le ⊢
    have ss : A ∪ R ⊆ U := union_subset (le.trans sdiff_subset) (rs.trans sdiff_subset)
    have dis : Disjoint A R := Disjoint.mono_left le disjoint_sdiff.symm
    have card : (A ∪ R).card = 14 := by rw [card_union_of_disjoint dis,an,rn]
    have bound : ((A ∪ R) ∩ T).card ≤ 1 := by
      have g : (A ∪ R) ∩ T = A ∩ T := by
        unfold R; ext w; simp only [mem_inter,mem_union,mem_sdiff]; tauto
      rwa [g]
    have ih := star_sum U _ hu ss card c (base _ (mem_powersetCard.mpr ⟨ss,card⟩) bound) i
    have ee : (U \ R) \ A = U \ (A ∪ R) := by
      ext w; simp only [mem_sdiff,mem_union]; tauto
    simpa only [ee,p,insert_union] using ih
  obtain ⟨x,y,xy,xyS⟩ := card_eq_two.mp sz
  have one : (T \ S).card = 1 := by
    have g := card_sdiff_add_card_inter T S
    rw [inter_comm] at g; omega
  obtain ⟨z,hz⟩ := card_eq_one.mp one
  have zn : z ∉ S := (mem_sdiff.mp (show z ∈ T \ S by simp [hz])).2
  have xz : x ≠ z := by
    intro e; exact zn (mem_inter.mp (show z ∈ S ∩ T by simp [xyS,e])).1
  have yz : y ≠ z := by
    intro e; exact zn (mem_inter.mp (show z ∈ S ∩ T by simp [xyS,e])).1
  have xyz : T = {x,y,z} := by
    ext w
    have a := (show w ∈ S ∩ T ↔ w ∈ ({x,y} : Finset α) by rw [xyS])
    have b := (show w ∈ T \ S ↔ w ∈ ({z} : Finset α) by rw [hz])
    simp only [mem_insert,mem_sdiff,mem_inter,mem_singleton] at a b ⊢
    tauto
  have h := ((test W T wn dt p sat x y z xy xz yz xyz).2.1.mp
    (cap R (mem_powersetCard.mpr ⟨rs,rn⟩) i)).1
  have hit (a) (ha : a ∈ U \ S) (nt : a ∉ T) (ca : c (insert a S) = i) :
      ({a} : Finset α) ∈ (W.powersetCard 1).filter (fun B => p (insert x (insert y B))) := by
    obtain ⟨au,ns⟩ := mem_sdiff.mp ha
    have aw : a ∈ W := by simp [W,R,au,ns,nt]
    have e : insert x (insert y {a}) ∪ R = insert a S := by
      ext w
      have g := (show w ∈ S ∩ T ↔ w ∈ ({x,y} : Finset α) by rw [xyS])
      unfold R; simp only [mem_union,mem_sdiff,mem_insert,mem_singleton,mem_inter] at g ⊢; tauto
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨singleton_subset_iff.mpr aw,card_singleton _⟩,
      by unfold p; rwa [e]⟩
  exact singleton_injective (card_le_one.mp h _ (hit u hu' ut eq) _ (hit v hv' vt rfl))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/21d321ab98407adea6580f4e2d6c0613be961d72/reductions/Erdos835.erdos_835.variants.johnson.R1.H1.R1.lean#L126-L177 (via LTS Wiki)
-- Credit to @Alewawa for the odd clique lemma.
/-- Each color is a matching on an odd number of vertices, so misses at least
one vertex. Every vertex misses precisely one color, forcing a bijection. -/
lemma odd_clique_missing_colors : ∀ (k : ℕ), Even k → ∀ (Q : Finset (Fin (2 * k))), Q.card = k + 1 →
    ∀ e : Fin (2 * k) → Fin (2 * k) → Fin (k + 1),
      (∀ a ∈ Q, ∀ b ∈ Q, e a b = e b a) →
      (∀ a ∈ Q, ∀ b ∈ Q, ∀ d ∈ Q, b ≠ a → d ≠ a → b ≠ d → e a b ≠ e a d) →
      ∀ a ∈ Q, ∀ b ∈ Q, a ≠ b → ∀ i j : Fin (k + 1),
        (∀ t ∈ Q, t ≠ a → i ≠ e a t) → (∀ t ∈ Q, t ≠ b → j ≠ e b t) → i ≠ j := by
  classical
  intro k he Q hQ e hsym hproper
  let used (a : Q) := (Q.erase a.val).image (e a.val)
  have hsingle (a : Q) : ((used a)ᶜ).card = 1 := by
    have hc : (used a).card = (Q.erase a.val).card := by
      apply Finset.card_image_of_injOn
      intro b hb d hd h
      obtain ⟨hba, hbQ⟩ := Finset.mem_erase.mp hb
      obtain ⟨hda, hdQ⟩ := Finset.mem_erase.mp hd
      exact Classical.byContradiction fun hbd =>
        hproper a a.property b hbQ d hdQ hba hda hbd h
    rw [Finset.card_compl, Fintype.card_fin, hc, Finset.card_erase_of_mem a.property, hQ]
    omega
  have unique (a : Q) := Finset.card_eq_one_iff_existsUnique.mp (hsingle a)
  let m (a : Q) := (unique a).exists.choose
  have hm (a : Q) : m a ∈ (used a)ᶜ := (unique a).exists.choose_spec
  have missing_eq (a : Q) (i : Fin (k + 1))
      (hi : ∀ t ∈ Q, t ≠ a.val → i ≠ e a.val t) : m a = i := by
    apply (unique a).unique (hm a)
    apply Finset.mem_compl.mpr
    intro h
    obtain ⟨t, ht, hti⟩ := Finset.mem_image.mp h
    exact hi t (Finset.mem_erase.mp ht).2 (Finset.mem_erase.mp ht).1 hti.symm
  have onto : Function.Surjective m := by
    intro i
    by_contra! hn
    let G : SimpleGraph Q :=
      { Adj := fun a b => a.val ≠ b.val ∧ e a.val b.val = i
        symm := ⟨fun a b h => ⟨h.1.symm, (hsym b b.property a a.property).trans h.2⟩⟩
        loopless := ⟨fun _ h => h.1 rfl⟩ }
    have degree_one (a : Q) : G.degree a = 1 := by
      apply SimpleGraph.degree_eq_one_iff_existsUnique_adj.mpr
      have hex : ∃ t ∈ Q, t ≠ a.val ∧ i = e a.val t := by
        by_contra! hh
        exact hn a (missing_eq a i hh)
      obtain ⟨t, ht, hta, hi⟩ := hex
      refine ⟨⟨t, ht⟩, ⟨hta.symm, hi.symm⟩, ?_⟩
      intro d hd
      apply Subtype.ext
      by_contra hdt
      exact hproper a a.property d d.property t ht hd.1.symm hta hdt (hd.2.trans hi)
    have hs := G.sum_degrees_eq_twice_card_edges
    simp only [degree_one, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hQ,
      smul_eq_mul, mul_one] at hs
    obtain ⟨l, hl⟩ := he
    omega
  have hinj := ((Fintype.bijective_iff_surjective_and_card m).mpr
    ⟨onto, by simp [hQ]⟩).1
  intro a ha b hb hab i j hi hj hij
  have h := (missing_eq ⟨a, ha⟩ i hi).trans (hij.trans (missing_eq ⟨b, hb⟩ j hj).symm)
  exact hab (congrArg Subtype.val (hinj h))



lemma three_marked {U T : Finset (Fin 32)} (hu : U.card = 31) (ht : T.card = 3)
    (c : Finset (Fin 32) → Fin 17)
    (base : ∀ S ∈ U.powersetCard 14, (S ∩ T).card ≤ 2 →
      ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S))
    (S : Finset (Fin 32)) (hS : S ∈ U.powersetCard 14) (sz : 2 < (S ∩ T).card) :
    ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S) := by
  obtain ⟨le,sn⟩ := mem_powersetCard.mp hS
  have ts : T ⊆ S := by
    have e : S ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
    exact e ▸ (inter_subset_left : S ∩ T ⊆ S)
  obtain ⟨z,hz⟩ := card_pos.mp (by omega : 0 < T.card)
  have zs := ts hz
  let Q := U \ S
  let R := S.erase z
  let f (a b) := c (insert b (insert a R))
  have ok (a) (ha : a ∈ Q) : ∀ b ∈ U \ insert a R, ∀ d ∈ U \ insert a R, b ≠ d →
      f a b ≠ f a d := by
    obtain ⟨au,ns⟩ := mem_sdiff.mp ha
    have ar : a ∉ R := fun h => ns (mem_erase.mp h).2
    have at' : a ∉ T := fun h => ns (ts h)
    have sub : insert a R ∩ T ⊆ T.erase z := by
      intro i hi
      obtain ⟨ir,it⟩ := mem_inter.mp hi
      have g := (mem_insert.mp ir).resolve_left (by rintro rfl; contradiction)
      exact mem_erase.mpr ⟨(mem_erase.mp g).1,it⟩
    apply base (insert a R)
    · exact mem_powersetCard.mpr ⟨insert_subset au ((erase_subset _ _).trans le),
        by rw [card_insert_of_notMem ar,show R = S.erase z from rfl,card_erase_of_mem zs,sn]⟩
    exact (card_le_card sub).trans (by rw [card_erase_of_mem hz,ht])
  have other {a b} (hb : b ∈ Q) (ba : b ≠ a) : b ∈ U \ insert a R := by
    obtain ⟨bu,ns⟩ := mem_sdiff.mp hb
    exact mem_sdiff.mpr ⟨bu,fun h => ns (mem_erase.mp ((mem_insert.mp h).resolve_left ba)).2⟩
  have miss (a) (ha : a ∈ Q) : ∀ t ∈ Q, t ≠ a → c (insert a S) ≠ f a t := by
    intro t mt ta
    have za : z ≠ a := by rintro rfl; exact (mem_sdiff.mp ha).2 zs
    have zr : z ∉ R := notMem_erase _ _
    have mem : z ∈ U \ insert a R := mem_sdiff.mpr ⟨le zs,by simp [za,zr]⟩
    have ne : z ≠ t := by rintro rfl; exact (mem_sdiff.mp mt).2 zs
    have eq : f a z = c (insert a S) := by
      unfold f R; rw [insert_comm,insert_erase zs]
    rw [← eq]
    exact ok a ha z mem t (other mt ta) ne
  intro a ha b hb ab
  refine odd_clique_missing_colors 16 (by decide) Q (by
    unfold Q; rw [card_sdiff_of_subset le,hu,sn]) f ?_ ?_ a ha b hb ab _ _ (miss a ha) (miss b hb)
  · intro i _ j _; unfold f; rw [insert_comm]
  intro i hi j hj k hk ji ki jk
  exact ok i hi j (other hj ji) k (other hk ki) jk

lemma insert_repr {α : Type*} [DecidableEq α] {s v : Finset α}
    (h : s ⊆ v) (hc : s.card + 1 = v.card) : ∃ a ∉ s, v = insert a s := by
  have hd : (v \ s).card = 1 := by rw [Finset.card_sdiff_of_subset h]; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hd
  have ham : a ∈ v \ s := by simp [ha]
  obtain ⟨hav, has⟩ := Finset.mem_sdiff.mp ham
  refine ⟨a, has, (Finset.eq_of_subset_of_card_le (Finset.insert_subset hav h) ?_).symm⟩
  rw [Finset.card_insert_of_notMem has, hc]


lemma finish {U T : Finset (Fin 32)} (hu : U.card = 31) (ht : T.card = 3)
    (c : Finset (Fin 32) → Fin 17)
    (start : ∀ S ∈ U.powersetCard 14, ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b →
      ((S ∩ T).card ≤ 1 ∨ a ∈ T ∨ b ∈ T) → c (insert a S) ≠ c (insert b S))
    (two : ∀ S ∈ U.powersetCard 14, (S ∩ T).card = 2 →
      ∀ u ∈ U \ S, ∀ v ∈ U \ S, u ∉ T → v ∉ T → c (insert u S) = c (insert v S) → u = v) :
    ∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15, A ≠ B → (A ∩ B).card = 14 → c A ≠ c B := by
  have mid (S) (hs : S ∈ U.powersetCard 14) (sz : (S ∩ T).card ≤ 2) :
      ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S) := by
    intro a ha b hb ab
    by_cases h : (S ∩ T).card ≤ 1 ∨ a ∈ T ∨ b ∈ T
    · exact start S hs a ha b hb ab h
    push Not at h
    exact fun e => ab (two S hs (by omega) a ha b hb h.2.1 h.2.2 e)
  intro A hA B hB ne sz
  obtain ⟨le,sa⟩ := mem_powersetCard.mp hA
  obtain ⟨lb,sb⟩ := mem_powersetCard.mp hB
  let S := A ∩ B
  have hs : S ∈ U.powersetCard 14 := mem_powersetCard.mpr ⟨inter_subset_left.trans le,sz⟩
  obtain ⟨a,ma,ea⟩ := insert_repr (inter_subset_left : S ⊆ A) (by rw [sa]; exact congrArg (· + 1) sz)
  obtain ⟨b,mb,eb⟩ := insert_repr (inter_subset_right : S ⊆ B) (by rw [sb]; exact congrArg (· + 1) sz)
  have ab : a ≠ b := by rintro rfl; exact ne (ea.trans eb.symm)
  have ha : a ∈ U \ S := mem_sdiff.mpr ⟨le (ea.symm ▸ mem_insert_self _ _),ma⟩
  have hb : b ∈ U \ S := mem_sdiff.mpr ⟨lb (eb.symm ▸ mem_insert_self _ _),mb⟩
  intro eq
  have conflict : c (insert a S) = c (insert b S) :=
    (congrArg c ea).symm.trans (eq.trans (congrArg c eb))
  rcases le_or_gt (S ∩ T).card 2 with sm|bg
  · exact mid S hs sm a ha b hb ab conflict
  exact three_marked hu ht c mid S hs bg a ha b hb ab conflict


/-- The ceiling on the unmarked part is necessary in every proper colouring.
This is the reverse direction of the local test. -/
lemma necessary {U T : Finset α} (hu : U.card = 31) (ht : T.card = 3) (tu : T ⊆ U)
    (c : Finset α → Fin 17)
    (full : ∀ S ∈ U.powersetCard 14,
      ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S))
    (R : Finset α) (hr : R ∈ (U \ T).powersetCard 12) (i : Fin 17) :
    let n := ((((U \ T) \ R).powersetCard 3).filter (fun A => c (A ∪ R) = i)).card
    n + (if c (T ∪ R) = i then 1 else 0) = 33 := by
  let W := (U \ T) \ R
  let p := fun A => c (A ∪ R) = i
  obtain ⟨rs,rn⟩ := mem_powersetCard.mp hr
  have wn : W.card = 16 := by
    unfold W; rw [card_sdiff_of_subset rs,card_sdiff_of_subset tu,hu,ht,rn]
  have dt : Disjoint W T := Disjoint.mono_left sdiff_subset disjoint_sdiff.symm
  have sat (A : Finset α) (le : A ⊆ W ∪ T) (an : A.card = 2) :
      (∑ a ∈ (W ∪ T) \ A, if p (insert a A) then 1 else 0) = (1:ℕ) := by
    have side : W ∪ T = U \ R := by
      unfold W
      ext w
      have h := @tu w
      have k : w ∈ R → w ∉ T := fun l => (mem_sdiff.mp (rs l)).2
      simp only [mem_sdiff,mem_union]; tauto
    rw [side] at le ⊢
    have ss : A ∪ R ⊆ U := union_subset (le.trans sdiff_subset) (rs.trans sdiff_subset)
    have dis : Disjoint A R := Disjoint.mono_left le disjoint_sdiff.symm
    have card : (A ∪ R).card = 14 := by rw [card_union_of_disjoint dis,an,rn]
    have ih := star_sum U _ hu ss card c (full _ (mem_powersetCard.mpr ⟨ss,card⟩)) i
    have ee : (U \ R) \ A = U \ (A ∪ R) := by
      ext w; simp only [mem_sdiff,mem_union]; tauto
    simpa only [ee,p,insert_union] using ih
  have pair (x y z : α) (ne : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (eq : T = {x,y,z}) :
      hits W 1 (fun S => p (insert x (insert y S))) + (if c (T ∪ R) = i then 1 else 0) = 1 := by
    have h := sat {x,y} (insert_subset (mem_union_right _ (by simp [eq]))
      (singleton_subset_iff.mpr (mem_union_right _ (by simp [eq])))) (by simp [ne])
    have nw : z ∉ W := fun hw => disjoint_left.mp dt hw (by simp [eq])
    have ax : x ∉ W := fun hw => disjoint_left.mp dt hw (by simp [eq])
    have ay : y ∉ W := fun hw => disjoint_left.mp dt hw (by simp [eq])
    have side : (W ∪ T) \ ({x,y} : Finset α) = insert z W := by
      rw [eq]; ext w; simp only [mem_sdiff,mem_insert,mem_singleton,mem_union]; grind only
    rw [side,sum_insert nw,add_comm] at h
    have re (a : α) : insert a ({x,y} : Finset α) = insert x (insert y {a}) := by
      ext w; simp only [mem_insert,mem_singleton]; tauto
    have ec : insert z ({x,y} : Finset α) = T := by
      rw [eq]; ext w; simp only [mem_insert,mem_singleton]; tauto
    rw [ec] at h
    have count : (∑ A ∈ W.powersetCard 1, if p (insert x (insert y A)) then 1 else 0) +
        (if p T then 1 else 0) = (1:ℕ) := by
      rw [powersetCard_one,sum_map]
      simpa only [re,Function.Embedding.coeFn_mk] using h
    simpa only [hits,sum_boole,Nat.cast_id,p] using count
  obtain ⟨x,y,z,xy,xz,yz,e⟩ := card_eq_three.mp ht
  have t := test W T wn dt p (fun A l n _ => sat A l n) x y z xy xz yz e
  have a := pair x y z xy xz yz e
  have b := pair x z y xz xy yz.symm (by ext; simp [e]; tauto)
  have d := pair y z x yz xy.symm xz.symm (by ext; simp [e]; tauto)
  have eq := t.2.2
  change hits W 3 p + _ = 33
  omega

theorem criterion {U T : Finset (Fin 32)} (hu : U.card = 31) (ht : T.card = 3)
    (tu : T ⊆ U) (c : Finset (Fin 32) → Fin 17) :
    (∀ A ∈ U.powersetCard 15, ∀ B ∈ U.powersetCard 15,
      A ≠ B → (A ∩ B).card = 14 → c A ≠ c B) ↔
    (∀ S ∈ U.powersetCard 14, ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b →
      ((S ∩ T).card ≤ 1 ∨ a ∈ T ∨ b ∈ T) → c (insert a S) ≠ c (insert b S)) ∧
    (∀ R ∈ (U \ T).powersetCard 12, ∀ i : Fin 17,
      ((((U \ T) \ R).powersetCard 3).filter (fun A => c (A ∪ R) = i)).card ≤ 33) := by
  constructor
  · intro proper
    have full (S) (hs : S ∈ U.powersetCard 14) :
        ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S) := by
      obtain ⟨le,sz⟩ := mem_powersetCard.mp hs
      have ok (a) (ha : a ∈ U \ S) : insert a S ∈ U.powersetCard 15 := by
        obtain ⟨au,ns⟩ := mem_sdiff.mp ha
        exact mem_powersetCard.mpr ⟨insert_subset au le,by rw [card_insert_of_notMem ns,sz]⟩
      intro a ha b hb ne
      apply proper _ (ok a ha) _ (ok b hb)
      · intro e
        have h : a ∈ insert b S := e ▸ mem_insert_self _ _
        exact ne ((mem_insert.mp h).resolve_right (mem_sdiff.mp ha).2)
      have eq : insert a S ∩ insert b S = S := by
        ext u; simp only [mem_insert,mem_inter]; grind only
      rw [eq,sz]
    exact ⟨fun S hs a ha b hb ne _ => full S hs a ha b hb ne,
      fun R hr i => by have h := necessary hu ht tu c full R hr i; dsimp only at h; omega⟩
  rintro ⟨start,cap⟩
  exact finish hu ht c start (two_marked hu ht tu c
    (fun S hs sz a ha b hb ne => start S hs a ha b hb ne (Or.inl sz)) cap)

end ThreeHoles

def H1 : Prop :=
  let M : List (List Nat) := [[33,49,65,81,97,113,129,145],
    [19,56,77,114,133,152,183,202],
    [26,40,61,75,96,149,218,271],
    [20,39,80,115,127,168,184,203],
    [23,42,58,79,98,163,219,254],
    [21,47,59,100,116,128,181,220],
    [22,46,62,83,109,146,167,237],
    [27,50,66,82,91,132,148,164],
    [32,48,64,78,94,110,135,199],
    [25,41,55,101,117,166,182,201],
    [29,45,57,76,92,169,185,235],
    [24,37,84,99,112,151,165,200],
    [30,43,63,74,93,130,186,253],
    [28,38,67,95,111,134,150,217],
    [31,44,60,73,118,131,147,236]]
  let X := (Finset.univ : Finset (Fin 32)).filter (fun x => 17 ≤ x.val)
  let L := (insert 0 X) :: (M.zipIdx.flatMap (fun (r,j) =>
    r.map fun t => insert (Fin.ofNat 32 (t/17))
      (insert (Fin.ofNat 32 (t%17)) (X.erase (Fin.ofNat 32 (17+j))))))
  let D := L ++ L.map (fun B => Finset.univ \ B)
  let shift := fun (d : Fin 17) (x : Fin 32) =>
    if x.val < 17 then Fin.ofNat 32 ((x.val+d.val)%17) else x
  let U := (Finset.univ : Finset (Fin 32)).erase 31
  let block := fun A : Finset (Fin 32) => if (31 : Fin 32) ∈ A then A.erase 31 else U \ A
  ∃ c : Finset (Fin 32) → Fin 17,
    (∀ d : Fin 17, ∀ A ∈ D, c (block (A.image (shift d))) = d) ∧
    let T : Finset (Fin 32) := {0,1,2}
    (∀ S ∈ U.powersetCard 14, ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b →
      ((S ∩ T).card ≤ 1 ∨ a ∈ T ∨ b ∈ T) → c (insert a S) ≠ c (insert b S)) ∧
    (∀ R ∈ (U \ T).powersetCard 12, ∀ i : Fin 17,
      ((((U \ T) \ R).powersetCard 3).filter (fun A => c (A ∪ R) = i)).card ≤ 33)

def H2 : Prop :=
  ∀ (U T : Finset (Fin 32)), U.card = 31 → T.card = 3 → T ⊆ U →
    ∀ c : Finset (Fin 32) → Fin 17,
    (∀ S ∈ U.powersetCard 14, (S ∩ T).card ≤ 1 →
      ∀ a ∈ U \ S, ∀ b ∈ U \ S, a ≠ b → c (insert a S) ≠ c (insert b S)) →
    (∀ R ∈ (U \ T).powersetCard 12, ∀ i : Fin 17,
      ((((U \ T) \ R).powersetCard 3).filter (fun A => c (A ∪ R) = i)).card ≤ 33) →
    ∀ S ∈ U.powersetCard 14, (S ∩ T).card = 2 →
    ∀ u ∈ U \ S, ∀ v ∈ U \ S, u ∉ T → v ∉ T → c (insert u S) = c (insert v S) → u = v

theorem main : H1 → H2 → OMA.R_Erdos835_erdos_835_R1_H2_R1.H2 := by
  rintro ⟨c,colors,start,cap⟩ localTest
  let U := (Finset.univ : Finset (Fin 32)).erase 31
  let T : Finset (Fin 32) := {0,1,2}
  have hu : U.card = 31 := by simp [U]
  have ht : T.card = 3 := by decide
  have tu : T ⊆ U := by decide
  refine ⟨c,colors,ThreeHoles.finish hu ht c start ?_⟩
  exact localTest U T hu ht tu c
    (fun s hs sz a ha b hb ne => start s hs a ha b hb ne (Or.inl sz)) cap

end OMA.R_Erdos835_erdos_835_R1_H2_R1_H2_R1
