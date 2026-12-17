import OMAReductions.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1
import Mathlib

-- Reduction opg-multicolour-erdos-hajnal-conjecture.R1.H2.R1.H1.R1 of step opg-multicolour-erdos-hajnal-conjecture.R1.H2.R1.H1
-- Credit: @Falcury

namespace OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1_H1_R1

/- The two-colour question is the classical graph Erdős–Hajnal problem.
We regularize *both* graphs using four layers and a centre. See McDiarmid
and Steger (1996), doi:10.1006/jcta.1996.0043 for related regular
self-complementary Ramsey constructions of order 4n+1.
Two successive lexicographic products protect induced embeddings:
the innermost transversal or fibre handles the copy bit, and the outer
one corrects complementation. Two direct copies allow us to miss the
centre entirely. The lifted pattern has order 4*k^4+1.

The remaining extraction problem asks only to find a large induced
subgraph with bounded VC dimension under this symmetry. For the other
input see Nguyen, Scott and Seymour, arXiv:2312.15572. -/

open Finset
open scoped Classical

/- Four layers and a centre. Rotation cycles the layers and reverses the colours.
Within each layer we recover the original relation or its complement. -/
set_option maxHeartbeats 1700000 in
theorem regularExtension {V : Type} [Fintype V] (C : V → V → Bool)
    (sym : ∀ x y, C x y = C y x) :
    let U := Option (Bool × Bool × V)
    ∃ D : U → U → Bool, (∀ x y, D x y = D y x) ∧ (∀ x, D x x = false) ∧
      (∀ x, 2 * (∑ y, if D x y then 1 else 0 : ℕ) + 1 = Fintype.card U) ∧
      (∃ ρ : Equiv.Perm U, (∀ x y, x ≠ y → D (ρ x) (ρ y) = !(D x y)) ∧
         ∀ x, ρ (ρ (ρ (ρ x))) = x) ∧
      (∀ a b : Bool, ∀ u v : V, u ≠ v →
        D (some (a,b,u)) (some (a,b,v)) = (a ^^ C u v)) := by
  classical
  intro U
  let D : U → U → Bool
    | none, none => false
    | none, some (a,_,_) => !a
    | some (a,_,_), none => !a
    | some (a,b,u), some (c,d,v) =>
      if a = c then
        if u = v then (a && (b ^^ d))
        else (a ^^ b ^^ d ^^ C u v)
      else b == d
  let rot : U → U
    | none => none
    | some (a,b,v) => some (!a, a ^^ b,v)
  have cycle (x) : rot (rot (rot (rot x))) = x := by
    rcases x with _|⟨a,b,v⟩
    · rfl
    · cases a <;> cases b <;> rfl
  let ρ : Equiv.Perm U :=
    ⟨rot,fun x => rot (rot (rot x)),cycle,cycle⟩
  refine ⟨D,?_,?_,?_,⟨ρ,?_,cycle⟩,?_⟩
  · rintro (_|⟨a,b,u⟩) (_|⟨c,d,v⟩) <;> try rfl
    by_cases h : u = v
    · subst v; cases a <;> cases b <;> cases c <;> cases d <;> simp [D]
    · cases a <;> cases b <;> cases c <;> cases d <;>
        simp [D,h,Ne.symm h,sym u v,Bool.xor_comm]
  · rintro (_|⟨a,b,v⟩)
    · rfl
    · cases a <;> cases b <;> simp [D]
  · have size : Fintype.card U = 4 * Fintype.card V + 1 := by
      simp [U,Fintype.card_option,Fintype.card_prod]; ring
    let val (b : Bool) : ℕ := if b then 1 else 0
    intro x
    have group : (∑ y : U, val (D x y)) = val (D x none) +
        ∑ v : V, ∑ c : Bool, ∑ d : Bool, val (D x (some (c,d,v))) := by
      rw [Fintype.sum_option]
      simp only [Fintype.sum_prod_type]
      congr 1
      rw [sum_comm (s := (univ : Finset V))]
      exact sum_congr rfl (fun c _ => sum_comm)
    change 2 * (∑ y : U, val (D x y)) + 1 = _
    rw [size,group]
    rcases x with _|⟨a,b,u⟩
    · simp [D,val]; omega
    · have h (v : V) :
          (∑ c : Bool, ∑ d : Bool, val (D (some (a,b,u)) (some (c,d,v)))) +
           (if u = v then val (!a) else 0) = 2 := by
        simp only [Fintype.sum_bool]
        by_cases e : u = v
        · subst v; cases a <;> cases b <;> simp [D,val]
        · cases a <;> cases b <;> cases m : C u v <;> simp [D,val,e,m]
      have z := sum_congr (s₁ := (univ : Finset V)) rfl (fun v _ => h v)
      rw [sum_add_distrib,sum_ite_eq,if_pos (mem_univ _),sum_const,card_univ,smul_eq_mul] at z
      change 2 * (val (!a) + _) + 1 = _
      omega
  · intro x y ne
    change D (rot x) (rot y) = !(D x y)
    rcases x with _|⟨a,b,u⟩ <;> rcases y with _|⟨c,d,v⟩
    · exact (ne rfl).elim
    · cases c <;> rfl
    · cases a <;> rfl
    · by_cases e : u = v
      · subst v
        cases a <;> cases b <;> cases c <;> cases d <;> simp_all only [rot,D] <;> simp_all
      · cases a <;> cases b <;> cases c <;> cases d <;> cases m : C u v <;>
          simp [rot,D,e,m]
  · intro a b u v ne
    cases a <;> cases b <;> cases m : C u v <;> simp [D,ne,m]

/-- Either a transversal of colour zero or an entire fibre of colour one. -/
theorem layers {V : Type} (P : V × V → Bool) :
    ∃ c : Bool, ∃ f : V → V × V, Function.Injective f ∧ (∀ x, P (f x) = c) ∧
      (∀ x y, x ≠ y →
        (c = false ∧ (f x).1 = x ∧ (f y).1 = y) ∨
        (c = true ∧ (f x).1 = (f y).1 ∧ (f x).2 = x ∧ (f y).2 = y)) := by
  classical
  by_cases h : ∀ x, ∃ y, P (x,y) = false
  · choose g hg using h
    exact ⟨false,fun x => (x,g x),fun _ _ e => (Prod.mk.inj e).1,hg,
      fun _ _ _ => Or.inl ⟨rfl,rfl,rfl⟩⟩
  push Not at h
  obtain ⟨i,hi⟩ := h
  exact ⟨true,fun x => (i,x),fun _ _ e => (Prod.mk.inj e).2,
    fun x => by simpa using hi x,fun _ _ _ => Or.inr ⟨rfl,rfl,rfl,rfl⟩⟩

/-- A pattern of order k^4 that absorbs both bits indexing a host layer.
The first bit decides whether to seek the complement. -/
theorem robust {V : Type} (H : V → V → Bool) (hs : ∀ x y, H x y = H y x) :
    let T := (V × V) × (V × V)
    ∃ B : T → T → Bool, (∀ x y, B x y = B y x) ∧
      ∀ p : T → Bool × Bool, ∃ a b : Bool, ∃ f : V → T, Function.Injective f ∧
        (∀ x, p (f x) = (a,b)) ∧ ∀ x y, x ≠ y → B (f x) (f y) = (a ^^ H x y) := by
  classical
  intro T
  let A (x y : V × V) := if x.1 = y.1 then H x.2 y.2 else H x.1 y.1
  let B (x y : T) := if x.1 = y.1 then !(A x.2 y.2) else A x.1 y.1
  have asy (x y : V × V) : A x y = A y x := by
    by_cases h : x.1 = y.1
    · simp [A,h,hs x.2 y.2]
    · simp [A,h,Ne.symm h,hs x.1 y.1]
  refine ⟨B,?_,?_⟩
  · intro x y
    by_cases h : x.1 = y.1
    · simp [B,h,asy x.2 y.2]
    · simp [B,h,Ne.symm h,asy x.1 y.1]
  intro p
  obtain ⟨a,g,ginj,ga,ge⟩ := layers (fun z => (p z).1)
  obtain ⟨b,h,hinj,hb,he⟩ := layers (fun z => (p (g z)).2)
  refine ⟨a,b,g ∘ h,ginj.comp hinj,fun x => Prod.ext (ga (h x)) (hb x),?_⟩
  intro x y ne
  have hA : A (h x) (h y) = H x y := by
    rcases he x y ne with ⟨_,u,v⟩ | ⟨_,e,u,v⟩
    · simp [A,u,v,ne]
    · simp [A,e,u,v]
  rcases ge (h x) (h y) (hinj.ne ne) with ⟨e,u,v⟩ | ⟨e,s,u,v⟩
  · simp [Function.comp_apply,B,u,v,hinj.ne ne,hA,e]
  · simp [Function.comp_apply,B,s,u,v,hA,e]

/-- At most one of the two direct copies meets the centre of the host. -/
theorem descend {V W : Type} (H : V → V → Bool) (G : W → W → Bool)
    {T : Type} (B : T → T → Bool)
    (forceB : ∀ p : T → Bool × Bool, ∃ a b : Bool, ∃ f : V → T, Function.Injective f ∧
      (∀ x, p (f x) = (a,b)) ∧ ∀ x y, x ≠ y → B (f x) (f y) = (a ^^ H x y))
    (D : Option (Bool × Bool × T) → Option (Bool × Bool × T) → Bool)
    (E : Option (Bool × Bool × W) → Option (Bool × Bool × W) → Bool)
    (pattern : ∀ a b : Bool, ∀ u v : T, u ≠ v →
        D (some (a,b,u)) (some (a,b,v)) = (a ^^ B u v))
    (host : ∀ a b : Bool, ∀ u v : W, u ≠ v →
        E (some (a,b,u)) (some (a,b,v)) = (a ^^ G u v))
    (φ : Option (Bool × Bool × T) → Option (Bool × Bool × W))
    (inj : Function.Injective φ) (edge : ∀ x y, x ≠ y → E (φ x) (φ y) = D x y) :
    ∃ f : V → W, Function.Injective f ∧ ∀ x y, x ≠ y → G (f x) (f y) = H x y := by
  classical
  have safe : ∃ b : Bool, ∀ t, φ (some (false,b,t)) ≠ none := by
    by_cases h : ∀ t, φ (some (false,false,t)) ≠ none
    · exact ⟨false,h⟩
    push Not at h
    obtain ⟨t,ht⟩ := h
    exact ⟨true,fun u hu => by simpa using inj (ht.trans hu.symm)⟩
  obtain ⟨c,hc⟩ := safe
  have liftT (t : T) : ∃ q : Bool × Bool, ∃ w : W,
      φ (some (false,c,t)) = some (q.1,q.2,w) := by
    cases e : φ (some (false,c,t)) with
    | none => exact (hc t e).elim
    | some x => exact ⟨(x.1,x.2.1),x.2.2,rfl⟩
  choose q w h using liftT
  obtain ⟨a,b,f,fi,code,adj⟩ := forceB q
  have place (x) : φ (some (false,c,f x)) = some (a,b,w (f x)) := by rw [h,code]
  have gg : Function.Injective (w ∘ f) := by
    intro x y eq
    have e : w (f x) = w (f y) := eq
    have z := inj ((place x).trans ((congrArg (fun u => some (a,b,u)) e).trans (place y).symm))
    exact fi (by simpa using z)
  refine ⟨w ∘ f,gg,fun x y ne => ?_⟩
  have d := fi.ne ne
  have z := edge (some (false,c,f x)) (some (false,c,f y)) (by simp [d])
  rw [place,place,host a b (w (f x)) (w (f y)) (gg.ne ne),pattern _ _ _ _ d,adj _ _ ne] at z
  cases a <;> simpa using z

theorem projectBack {V : Type} [Fintype V] (G : V → V → Bool)
    (E : Option (Bool × Bool × V) → Option (Bool × Bool × V) → Bool)
    (host : ∀ a b : Bool, ∀ u v : V, u ≠ v →
        E (some (a,b,u)) (some (a,b,v)) = (a ^^ G u v))
    (S : Finset (Option (Bool × Bool × V))) (c : Bool)
    (mono : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y = c) :
    ∃ R : Finset V, ∃ d : Bool, S.card ≤ 4 * R.card + 1 ∧
        ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G x y = d := by
  classical
  let part (a b : Bool) := univ.filter (fun v => some (a,b,v) ∈ S)
  obtain ⟨⟨a,b⟩,_,mx⟩ := exists_max_image (univ : Finset (Bool × Bool))
    (fun p => (part p.1 p.2).card) univ_nonempty
  have cap (i j : Bool) : (part i j).card ≤ (part a b).card := mx (i,j) (mem_univ _)
  refine ⟨part a b,a ^^ c,?_,?_⟩
  · let val (x : Option (Bool × Bool × V)) : ℕ := if x ∈ S then 1 else 0
    have sums (i j : Bool) : (∑ v, val (some (i,j,v))) = (part i j).card := by
      simp only [part,val,← sum_filter,sum_const,smul_eq_mul,mul_one]
    have total : (∑ x, val x) = S.card := by simp [val]
    rw [Fintype.sum_option] at total
    simp only [Fintype.sum_prod_type,Fintype.sum_bool,sums] at total
    have h : val none ≤ 1 := by unfold val; split <;> decide
    have := cap true true
    have := cap true false
    have := cap false true
    have := cap false false
    omega
  · intro x hx y hy ne
    have e := mono (some (a,b,x)) (mem_filter.mp hx).2 (some (a,b,y)) (mem_filter.mp hy).2
      (by simp [ne])
    rw [host a b x y ne] at e
    cases a <;> simpa using e

theorem liftSubset {V : Type} [Fintype V] (E : V → V → Bool) (R : Finset V)
    (T : Finset (↥R)) (c : Bool)
    (h : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → E x y = c) :
    ∃ S : Finset V, S.card = T.card ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → E x y = c := by
  classical
  refine ⟨T.image Subtype.val,card_image_of_injective _ Subtype.val_injective,?_⟩
  intro x hx y hy ne
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
  exact h i hi j hj (fun e => ne (congrArg Subtype.val e))

open OMA.S_opg_multicolour_erdos_hajnal_conjecture

theorem boolInj : Function.Injective (fun c : Fin 2 => decide (c = 1)) := by
  intro c d h
  fin_cases c <;> fin_cases d <;> simp_all

theorem toPalette {n : ℕ} (col : Sym2 (Fin n) → Fin 2) (S : Finset (Fin n)) (c : Bool)
    (mono : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → decide (col s(x,y) = 1) = c) :
    (colorsOn col S).card ≤ 1 := by
  apply card_le_one.mpr
  intro i hi j hj
  obtain ⟨⟨x,y⟩,xy,rfl⟩ := mem_image.mp hi
  obtain ⟨⟨u,v⟩,uv,rfl⟩ := mem_image.mp hj
  simp only [mem_filter,mem_product] at xy uv
  exact boolInj ((mono x xy.1.1 y xy.1.2 xy.2).trans (mono u uv.1.1 v uv.1.2 uv.2).symm)

theorem atLeastPair {n : ℕ} (col : Sym2 (Fin n) → Fin 2) :
    ∃ S : Finset (Fin n), min n 2 ≤ S.card ∧ (colorsOn col S).card ≤ 1 := by
  by_cases hn : n < 2
  · refine ⟨univ,by simp,toPalette col _ false ?_⟩
    intro x _ y _ ne
    exact (ne (Fin.ext (by omega))).elim
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have ne : i ≠ j := by simp [i,j]
  refine ⟨{i,j},by simp [ne],toPalette col _ (decide (col s(i,j) = 1)) ?_⟩
  intro x hx y hy d
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;> try exact (d rfl).elim
  · rfl
  · rw [Sym2.eq_swap]

/- Absorb the finite losses into a single integer exponent at every order,
including the empty host. -/
theorem removeLoss {n a b : ℕ} (ha : 0 < a) (hb : 0 < b)
    (col : Sym2 (Fin n) → Fin 2) (R : Finset (Fin n)) (mono : (colorsOn col R).card ≤ 1)
    (bound : n ≤ ((4 * R.card + 1)^b)^a) :
    ∃ S : Finset (Fin n), n ≤ S.card ^ (4*b*a) ∧ (colorsOn col S).card ≤ 1 := by
  obtain ⟨T,ts,tm⟩ := atLeastPair col
  have step (u : ℕ) (h : 2 ≤ u) (k : R.card ≤ u) : n ≤ u^(4*b*a) := by
    have e : 4 * R.card + 1 ≤ u^4 := by
      have z := Nat.mul_le_mul_right u (Nat.pow_le_pow_left h 3)
      rw [pow_succ]
      omega
    rw [pow_mul,pow_mul]
    exact bound.trans (Nat.pow_le_pow_left (Nat.pow_le_pow_left e _) _)
  by_cases h : 2 ≤ R.card
  · exact ⟨R,step _ h le_rfl,mono⟩
  refine ⟨T,?_,tm⟩
  by_cases hn : 2 ≤ n
  · exact step _ (by omega) (by omega)
  · exact le_trans (by omega : n ≤ T.card) (Nat.le_self_pow (by positivity) _)

/-- Structural question confined to regular self-complementary hosts and
patterns with a colour-reversing permutation of order dividing four.
Find a polynomial-size induced subgraph of bounded VC dimension. -/
def H1 : Prop :=
  ∀ (K : Type) [Fintype K] (D : K → K → Bool),
    (∀ x y, D x y = D y x) → (∀ x, D x x = false) →
    (∀ x, 2 * (∑ y, if D x y then 1 else 0 : ℕ) + 1 = Fintype.card K) →
    (∃ ρ : Equiv.Perm K, (∀ x y, x ≠ y → D (ρ x) (ρ y) = !(D x y)) ∧
       ∀ x, ρ (ρ (ρ (ρ x))) = x) →
    ∃ a d : ℕ, 0 < a ∧ 0 < d ∧ ∀ (U : Type) [Fintype U] (E : U → U → Bool),
    (∀ x y, E x y = E y x) → (∀ x, E x x = false) →
    (∀ x, 2 * (∑ y, if E x y then 1 else 0 : ℕ) + 1 = Fintype.card U) →
    (∃ ρ : Equiv.Perm U, (∀ x y, x ≠ y → E (ρ x) (ρ y) = !(E x y)) ∧
       ∀ x, ρ (ρ (ρ (ρ x))) = x) →
    (∃ f : K → U, Function.Injective f ∧ ∀ x y, x ≠ y → E (f x) (f y) = D x y) ∨
    (∃ R : Finset U, Fintype.card U ≤ R.card ^ a ∧
      ∀ f : Fin d → ↥R, Function.Injective f → ∃ p : Fin d → Bool,
        ¬ ∃ v : ↥R, ∀ i, E v (f i) = p i)

/-- Bounded VC dimension implies a polynomial homogeneous set.
This is the bounded VC theorem of Nguyen, Scott and Seymour. -/
def H2 : Prop :=
  ∀ d : ℕ, 0 < d → ∃ b : ℕ, 0 < b ∧
    ∀ (V : Type) [Fintype V] (C : V → V → Bool),
    (∀ x y, C x y = C y x) → (∀ x, C x x = false) →
    (∀ f : Fin d → V, Function.Injective f → ∃ p : Fin d → Bool,
      ¬ ∃ v : V, ∀ i, C v (f i) = p i) →
    ∃ T : Finset V, ∃ c : Bool, Fintype.card V ≤ T.card ^ b ∧
      ∀ x ∈ T, ∀ y ∈ T, x ≠ y → C x y = c

theorem main : H1 → H2 → OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1.H1 := by
  intro structural bounded k χ _
  let H (i j : Fin k) := decide (χ s(i,j) = 1)
  have hs (i j) : H i j = H j i := by unfold H; rw [Sym2.eq_swap]
  obtain ⟨B,bs,forceB⟩ := robust H hs
  obtain ⟨D,ds,dl,dr,dc,pattern⟩ := regularExtension B bs
  obtain ⟨a,d,ha,hd,extract⟩ := structural _ D ds dl dr dc
  obtain ⟨b,hb,hom⟩ := bounded d hd
  refine ⟨4*b*a,by positivity,?_⟩
  intro n col
  let G (i j : Fin n) := decide (col s(i,j) = 1)
  have gs (i j) : G i j = G j i := by unfold G; rw [Sym2.eq_swap]
  obtain ⟨E,es,el,er,ec,host⟩ := regularExtension G gs
  rcases extract _ E es el er ec with ⟨φ,inj,edge⟩ | ⟨R,size,vc⟩
  · left
    obtain ⟨f,fi,fe⟩ := descend H G B forceB D E pattern host φ inj edge
    exact ⟨f,fi,fun x y h => boolInj (fe x y h)⟩
  · right
    obtain ⟨T,c,t,mono⟩ := hom (↥R) (fun x y => E x y)
      (fun x y => es x y) (fun x => el x) vc
    obtain ⟨S,st,sm⟩ := liftSubset E R T c mono
    obtain ⟨U,u,bound,gm⟩ := projectBack G E host S c sm
    apply removeLoss ha hb col U (toPalette col U u gm)
    have cap : n ≤ R.card^a := by
      simp only [Fintype.card_option,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin] at size
      omega
    rw [Fintype.card_coe] at t
    rw [st] at bound
    exact cap.trans (Nat.pow_le_pow_left (t.trans (Nat.pow_le_pow_left bound b)) a)

end OMA.R_opg_multicolour_erdos_hajnal_conjecture_R1_H2_R1_H1_R1
