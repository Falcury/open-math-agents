import Mathlib


namespace Ququart
open Matrix

abbrev Ray := Fin 4 → ℂ

noncomputable def rows (a b c d : Ray) : Matrix (Fin 4) (Fin 4) ℂ :=
  ![a,b,c,d]

noncomputable def bracket (a b c d : Ray) : ℂ :=
  (rows a b c d).det

private lemma cramer₂ (a b c d x : Ray) :
    (rows a b c d)ᵀ.cramer x 2 = bracket a b x d := by
  rw [cramer_transpose_apply, bracket]
  congr 1
  ext i j
  fin_cases i <;> rfl

private lemma cramer₃ (a b c d x : Ray) :
    (rows a b c d)ᵀ.cramer x 3 = bracket a b c x := by
  rw [cramer_transpose_apply, bracket]
  congr 1
  ext i j
  fin_cases i <;> rfl

noncomputable def form (a b f : Ray) : Ray →ₗ[ℂ] ℂ :=
  (LinearMap.proj 2).comp (rows a b a f)ᵀ.cramer

lemma form_apply (a b f x : Ray) : form a b f x = bracket a b x f :=
  cramer₂ a b a f x

theorem plucker (a b c d e f : Ray) :
    bracket a b c d * bracket a b e f -
    bracket a b c e * bracket a b d f +
    bracket a b c f * bracket a b d e = 0 := by
  let M := rows a b c e
  let u := Mᵀ.cramer d
  have hx : u 0 • a + u 1 • b + u 2 • c + u 3 • e = M.det • d := by
    have h := mulVec_cramer Mᵀ d
    rw [det_transpose] at h
    rw [← h]
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mulVec, dotProduct, Fin.sum_univ_four]
    change u 0 * a i + u 1 * b i + u 2 * c i + u 3 * e i =
      a i * u 0 + b i * u 1 + c i * u 2 + e i * u 3
    ring
  have hz : bracket a b a f = 0 :=
    det_zero_of_row_eq (i := (0 : Fin 4)) (j := 2) (by decide) rfl
  have hw : bracket a b b f = 0 :=
    det_zero_of_row_eq (i := (1 : Fin 4)) (j := 2) (by decide) rfl
  have h := congrArg (form a b f) hx
  simp only [map_add, map_smul, smul_eq_mul, form_apply, hz, hw, mul_zero,
    zero_add, u, M, cramer₂, cramer₃] at h
  change bracket a b d e * bracket a b c f + bracket a b c d * bracket a b e f =
    bracket a b c e * bracket a b d f at h
  linear_combination h

end Ququart
#print axioms Ququart.plucker

namespace Ququart

/-- Componentwise equalities after recording the signs of two-term identities. -/
theorem signedProducts {ι : Type*} (p : ι → ℂ) (L : List (ι × ι × ℂ))
    (h : ∀ t ∈ L, p t.1 = t.2.2 * p t.2.1) :
    (L.map (fun t => p t.1)).prod =
      (L.map (fun t => t.2.2)).prod * (L.map (fun t => p t.2.1)).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons]
    rw [h a (by simp), ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]
    ring

/-- The factor on both sides is nonzero because its brackets are bases. -/
theorem cancelProducts {x y s u v : ℂ}
    (huv : u = s * v) (hv : v ≠ 0) (hbalance : y * u = x * v) :
    x = s * y := by
  apply mul_right_cancel₀ hv
  rw [← hbalance, huv]
  ring

theorem threeEqualImpossible {x y z : ℂ} (hx : x ≠ 0)
    (hs : x + y + z = 0) (hy : y = x) (hz : z = x) : False := by
  apply hx
  rw [hy, hz] at hs
  linear_combination hs / 3

end Ququart
#print axioms Ququart.signedProducts
#print axioms Ququart.cancelProducts
#print axioms Ququart.threeEqualImpossible


open scoped ComplexConjugate BigOperators
open Finset

namespace Ququart

/-- If all contributing terms are on one side and have a fixed
nonzero ratio, the equality of the two frame sums is impossible. -/
theorem escape {ι κ : Type*} [Fintype ι] [Fintype κ]
    (h k : ι → ℂ) (h' k' : κ → ℂ)
    (balance : ∑ j, h j * conj (k j) = ∑ j, h' j * conj (k' j))
    (i : ι) (hi : h i ≠ 0) (ki : k i ≠ 0) :
    (∃ j, h j ≠ 0 ∧ k j ≠ 0 ∧ h j * k i ≠ h i * k j) ∨
    (∃ j, h' j ≠ 0 ∧ k' j ≠ 0) := by
  by_contra! hnone
  have right : ∑ j, h' j * conj (k' j) = 0 := by
    refine sum_eq_zero fun j _ => ?_
    by_cases hz : h' j = 0
    · simp [hz]
    · simp [hnone.2 j hz]
  have zero := balance.trans right
  let w (j : ι) : ℝ := if h j = 0 then 0 else Complex.normSq (k j)
  have wp : 0 < ∑ j, w j := by
    refine sum_pos' (fun j _ => ?_) ⟨i, mem_univ i, ?_⟩
    · unfold w
      split
      · exact le_rfl
      · exact Complex.normSq_nonneg _
    · simp only [w, if_neg hi]
      exact Complex.normSq_pos.mpr ki
  have term (j : ι) :
      k i * (h j * conj (k j)) = h i * (w j : ℂ) := by
    by_cases hz : h j = 0
    · simp [w, hz]
    by_cases hk : k j = 0
    · simp [w, hz, hk]
    rw [show w j = Complex.normSq (k j) from if_neg hz, ← Complex.mul_conj]
    rw [← mul_assoc, mul_comm (k i), hnone.1 j hz hk, mul_assoc]
  have eq : k i * (∑ j, h j * conj (k j)) = h i * ((∑ j, w j : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum, mul_sum, mul_sum]
    exact sum_congr rfl fun j _ => term j
  rw [zero, mul_zero] at eq
  exact mul_ne_zero hi (Complex.ofReal_ne_zero.mpr wp.ne') eq.symm

end Ququart
#print axioms Ququart.escape


namespace Ququart

open Module Submodule

/-- Two independent common zeros and one contributing ray span the
kernel of the third form. Hence the ratio is fixed on that kernel. -/
theorem pencil {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    (hd : finrank ℂ V = 4) (h k l : Module.Dual ℂ V)
    (u : Fin 2 → V) (hu : LinearIndependent ℂ u)
    (hz : ∀ i, h (u i) = 0 ∧ k (u i) = 0 ∧ l (u i) = 0)
    (hl : l ≠ 0) (v : V) (hv : h v ≠ 0) (lv : l v = 0)
    (x : V) (lx : l x = 0) : h x * k v = h v * k x := by
  let w : Fin 3 → V := Fin.cons v u
  have hw : LinearIndependent ℂ w := by
    refine linearIndependent_finCons.mpr ⟨hu, ?_⟩
    have H : span ℂ (Set.range u) ≤ LinearMap.ker h := by
      refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      exact LinearMap.mem_ker.mpr (hz i).1
    exact fun hmem => hv (LinearMap.mem_ker.mp (H hmem))
  have he : span ℂ (Set.range w) = LinearMap.ker l := by
    apply Submodule.eq_of_le_of_finrank_eq
    · refine span_le.mpr ?_
      rintro _ ⟨i, rfl⟩
      apply LinearMap.mem_ker.mpr
      refine Fin.cases lv (fun j => ?_) i
      simpa only [w, Fin.cons_succ] using (hz j).2.2
    · have hdim := Module.Dual.finrank_ker_add_one_of_ne_zero hl
      rw [hd] at hdim
      rw [finrank_span_eq_card hw, Fintype.card_fin]
      omega
  let g : Module.Dual ℂ V := k v • h - h v • k
  have hg : span ℂ (Set.range w) ≤ LinearMap.ker g := by
    refine span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    apply LinearMap.mem_ker.mpr
    simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [w, mul_comm]
    · simp only [w, Fin.cons_succ, (hz j).1, (hz j).2.1, mul_zero, sub_self]
  rw [he] at hg
  have hzero := LinearMap.mem_ker.mp (hg (LinearMap.mem_ker.mpr lx))
  simp only [g, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, sub_eq_zero] at hzero
  exact (mul_comm _ _).trans hzero

end Ququart
#print axioms Ququart.pencil

namespace Ququart

/-- Equality of frame operators tested against pairs of linear forms. -/
def Balanced {V ι κ : Type*} [AddCommGroup V] [Module ℂ V]
    [Fintype ι] [Fintype κ] (a : ι → V) (b : κ → V) : Prop :=
  ∀ h k : Module.Dual ℂ V,
    ∑ i, h (a i) * conj (k (a i)) = ∑ j, h (b j) * conj (k (b j))

variable {V ι κ : Type*} [AddCommGroup V] [Module ℂ V] [Fintype ι] [Fintype κ]
    {a : ι → V} {b : κ → V}

theorem Balanced.symm (hab : Balanced a b) : Balanced b a :=
  fun h k => (hab h k).symm

/-- A single point outside two kernels cannot be the only one. -/
theorem Balanced.second (hab : Balanced a b) (h k : Module.Dual ℂ V)
    (i : ι) (hi : h (a i) ≠ 0) (ki : k (a i) ≠ 0) :
    (∃ j, h (a j) ≠ 0 ∧ k (a j) ≠ 0 ∧ j ≠ i) ∨
    (∃ j, h (b j) ≠ 0 ∧ k (b j) ≠ 0) := by
  rcases escape (h ∘ a) (k ∘ a) (h ∘ b) (k ∘ b) (hab h k) i hi ki with
    ⟨j,hj,kj,hne⟩ | he
  · exact Or.inl ⟨j,hj,kj,fun hj' => hne (by rw [hj'])⟩
  · exact Or.inr he

/-- If all contributing original rays are on one side and belong to the
third kernel, this forces an additional ray on one of the two sides. -/
theorem Balanced.pencilEscape [FiniteDimensional ℂ V] (hd : Module.finrank ℂ V = 4)
    (hab : Balanced a b) (h k l : Module.Dual ℂ V)
    (u : Fin 2 → V) (hu : LinearIndependent ℂ u)
    (hz : ∀ i, h (u i) = 0 ∧ k (u i) = 0 ∧ l (u i) = 0)
    (hl : l ≠ 0) (i : ι) (hi : h (a i) ≠ 0) (ki : k (a i) ≠ 0) (li : l (a i) = 0) :
    (∃ j, h (a j) ≠ 0 ∧ k (a j) ≠ 0 ∧ l (a j) ≠ 0) ∨
    (∃ j, h (b j) ≠ 0 ∧ k (b j) ≠ 0) := by
  rcases escape (h ∘ a) (k ∘ a) (h ∘ b) (k ∘ b) (hab h k) i hi ki with
    ⟨j,hj,kj,hne⟩ | he
  · exact Or.inl ⟨j,hj,kj,fun lj => hne (pencil hd h k l u hu hz hl (a i) hi li (a j) lj)⟩
  · exact Or.inr he

end Ququart
#print axioms Ququart.Balanced.second
#print axioms Ququart.Balanced.pencilEscape


namespace Ququart.Cert

/-- A signed product of two brackets indexed by four-subset masks. -/
structure Atom where
  x : Nat
  y : Nat
  neg : Bool
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq

def Atom.live (p : Nat) (a : Atom) : Bool := p.testBit a.x && p.testBit a.y

noncomputable def sign (neg : Bool) : ℂ := if neg then -1 else 1

noncomputable def Atom.eval (d : Nat → ℂ) (a : Atom) : ℂ :=
  sign a.neg * (d a.x * d a.y)

structure Row where
  i : Nat
  j : Nat
  a : Nat
  b : Nat
  c : Nat
  d : Nat

def Row.ok (r : Row) : Bool :=
  decide (r.i < r.j ∧ r.j < 9 ∧ r.a < r.b ∧ r.b < r.c ∧ r.c < r.d ∧ r.d < 9) &&
  !( [r.a,r.b,r.c,r.d].contains r.i || [r.a,r.b,r.c,r.d].contains r.j )

def Row.terms (r : Row) : List Atom :=
  let t := 2^r.i + 2^r.j
  let a := 2^r.a
  let b := 2^r.b
  let c := 2^r.c
  let d := 2^r.d
  [⟨t+a+b,t+c+d,false⟩, ⟨t+a+c,t+b+d,true⟩, ⟨t+a+d,t+b+c,false⟩]

def Row.active (p : Nat) (r : Row) : List Atom :=
  r.terms.filter (Atom.live p)

structure Model (p : Nat) (d : Nat → ℂ) : Prop where
  support : ∀ i, p.testBit i = true ↔ d i ≠ 0
  gp : ∀ r : Row, r.ok = true → (r.terms.map (Atom.eval d)).sum = 0

variable {p : Nat} {d : Nat → ℂ}

lemma Model.live (M : Model p d) (a : Atom) :
    a.live p = true ↔ a.eval d ≠ 0 := by
  simp only [Atom.live, Bool.and_eq_true, M.support, Atom.eval, sign]
  split <;> simp

lemma Model.total (M : Model p d) (r : Row) (hr : r.ok = true) :
    ((r.active p).map (Atom.eval d)).sum = 0 := by
  rw [← M.gp r hr]
  unfold Row.active
  generalize r.terms = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    by_cases h : a.live p = true
    · simp [h, ih]
    · have ha : a.eval d = 0 := by simpa [M.live] using h
      simp [h, ha, ih]

structure Step where
  row : Row
  rev : Bool

def Step.sides (p : Nat) (s : Step) : List Atom :=
  let l := s.row.active p
  if s.rev then l.reverse else l

def Step.valid (p : Nat) (s : Step) : Bool :=
  s.row.ok && (s.sides p).length == 2

def Step.left (p : Nat) (s : Step) : Atom := (s.sides p).getD 0 ⟨0,0,false⟩
def Step.right (p : Nat) (s : Step) : Atom := (s.sides p).getD 1 ⟨0,0,false⟩

lemma Model.step (M : Model p d) (s : Step) (h : s.valid p = true) :
    (s.left p).eval d = -(s.right p).eval d ∧ (s.right p).eval d ≠ 0 := by
  simp only [Step.valid, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hr,hlen⟩ := h
  have ht := M.total s.row hr
  have zero : ((s.sides p).map (Atom.eval d)).sum = 0 := by
    unfold Step.sides
    split <;> simp [ht]
  have live : ∀ a ∈ s.sides p, a.eval d ≠ 0 := by
    intro a ha
    apply (M.live a).mp
    have hh : a ∈ s.row.active p := by
      unfold Step.sides at ha
      split at ha <;> simpa using ha
    exact (List.mem_filter.mp hh).2
  unfold Step.left Step.right
  generalize s.sides p = l at *
  match l with
  | [a,b] =>
    refine ⟨?_, live b (by simp)⟩
    exact eq_neg_of_add_eq_zero_left (by simpa using zero)
  | [] | [_] | _ :: _ :: _ :: _ => simp at hlen

def flatten (L : List Atom) : List Nat := L.flatMap (fun a => [a.x,a.y])
def parity (L : List Atom) : Bool := L.foldr (fun a t => xor a.neg t) false
noncomputable def value (d : Nat → ℂ) (L : List Atom) := (L.map (Atom.eval d)).prod

lemma sign_xor (b c : Bool) : sign (xor b c) = sign b * sign c := by
  cases b <;> cases c <;> simp [sign]

lemma value_eq (L : List Atom) :
    value d L = sign (parity L) * ((flatten L).map d).prod := by
  induction L with
  | nil => simp [value, parity, sign, flatten]
  | cons a L ih =>
    change a.eval d * value d L = _
    rw [ih]
    simp only [Atom.eval, parity, List.foldr_cons, sign_xor, flatten,
      List.flatMap_cons, List.cons_append, List.nil_append, List.map_cons, List.prod_cons]
    ring

def Atom.flip (a : Atom) : Atom := ⟨a.x,a.y,!a.neg⟩

lemma Atom.eval_flip (a : Atom) : a.flip.eval d = -(a.eval d) := by
  cases a with | mk x y b => cases b <;> simp [Atom.flip, Atom.eval, sign]

def lhs (p : Nat) (L : List Step) := L.map (fun s => (s.left p).flip)
def rhs (p : Nat) (L : List Step) := L.map (fun s => s.right p)

lemma Model.products (M : Model p d) (L : List Step) (h : L.all (Step.valid p) = true) :
    value d (lhs p L) = value d (rhs p L) ∧ value d (rhs p L) ≠ 0 := by
  induction L with
  | nil => simp [value, lhs, rhs]
  | cons s L ih =>
    simp only [List.all_cons, Bool.and_eq_true] at h
    obtain ⟨hs,ht⟩ := h
    obtain ⟨he,hz⟩ := M.step s hs
    obtain ⟨h1,h2⟩ := ih ht
    change (s.left p).flip.eval d * value d (lhs p L) =
      (s.right p).eval d * value d (rhs p L) ∧ (s.right p).eval d * value d (rhs p L) ≠ 0
    rw [Atom.eval_flip, he, neg_neg, h1]
    exact ⟨rfl,mul_ne_zero hz h2⟩

def same (L R : List Atom) : Bool :=
  (parity L == parity R) &&
  (List.insertionSort (· ≤ ·) (flatten L) == List.insertionSort (· ≤ ·) (flatten R))

lemma same_sound (L R : List Atom) (h : same L R = true) : value d L = value d R := by
  simp only [same, Bool.and_eq_true] at h
  obtain ⟨hp,he⟩ := h
  have pm : (flatten L).Perm (flatten R) := by
    refine (List.perm_insertionSort (· ≤ ·) (flatten L)).symm.trans ?_
    rw [eq_of_beq he]
    exact List.perm_insertionSort _ _
  rw [value_eq, value_eq, eq_of_beq hp, (pm.map d).prod_eq]

def compareWith (p : Nat) (x y : Atom) (L : List Step) : Bool :=
  L.all (Step.valid p) && same (y :: lhs p L) (x :: rhs p L)

lemma Model.compare (M : Model p d) (x y : Atom) (L : List Step)
    (h : compareWith p x y L = true) : x.eval d = y.eval d := by
  simp only [compareWith, Bool.and_eq_true] at h
  obtain ⟨hs,ht⟩ := h
  obtain ⟨hp,hz⟩ := M.products L hs
  have hv : y.eval d * value d (lhs p L) = x.eval d * value d (rhs p L) :=
    same_sound _ _ ht
  rw [hp] at hv
  exact mul_right_cancel₀ hz hv.symm

inductive EndRule
  | double (l : List Step)
  | cancel (i : Nat) (l : List Step)
  | triple (l r : List Step)

def reject (p : Nat) (r : Row) (e : EndRule) : Bool :=
  r.ok && match r.active p, e with
  | [x,y], .double l => compareWith p x y l
  | [x,y,z], .cancel i l =>
    if i == 0 then compareWith p x.flip y l
    else if i == 1 then compareWith p x.flip z l
    else compareWith p y.flip z l
  | [x,y,z], .triple l t => compareWith p y x l && compareWith p z x t
  | _, _ => false
theorem Model.reject_false (M : Model p d) (r : Row) (e : EndRule)
    (h : reject p r e = true) : False := by
  simp only [reject, Bool.and_eq_true] at h
  obtain ⟨hr,h⟩ := h
  have ht := M.total r hr
  have hv : ∀ a ∈ r.active p, a.eval d ≠ 0 := by
    intro a ha
    exact (M.live a).mp (List.mem_filter.mp ha).2
  generalize r.active p = l at h ht hv
  match l, e with
  | [x,y], .double L =>
    have hxy := M.compare x y L h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ht
    apply hv y (by simp)
    rw [hxy] at ht
    linear_combination ht / 2
  | [x,y,z], .cancel i L =>
    change (if i == 0 then compareWith p x.flip y L
      else if i == 1 then compareWith p x.flip z L else compareWith p y.flip z L) = true at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ht
    split at h
    · have hxy := M.compare x.flip y L h
      rw [Atom.eval_flip] at hxy
      apply hv z (by simp)
      linear_combination ht + hxy
    · split at h
      · have hxz := M.compare x.flip z L h
        rw [Atom.eval_flip] at hxz
        apply hv y (by simp)
        linear_combination ht + hxz
      · have hyz := M.compare y.flip z L h
        rw [Atom.eval_flip] at hyz
        apply hv x (by simp)
        linear_combination ht + hyz
  | [x,y,z], .triple L T =>
    change (compareWith p y x L && compareWith p z x T) = true at h
    simp only [Bool.and_eq_true] at h
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at ht
    rw [M.compare y x L h.1, M.compare z x T h.2] at ht
    apply hv x (by simp)
    linear_combination ht / 3
  | [], _ | [_], _ | [_,_], .cancel .. | [_,_], .triple .. |
    [_,_,_], .double .. | _ :: _ :: _ :: _ :: _, _ => simp at h

end Ququart.Cert
#print axioms Ququart.Cert.Model.reject_false

namespace Ququart.Cert

/-- Sorted, increasing four-tuples give the signed coordinates. -/
def Coordinates (v : Nat → Ray) (d : Nat → ℂ) : Prop :=
  ∀ i j a b : Nat, i < j → j < a → a < b → b < 9 →
    d (2^i + 2^j + 2^a + 2^b) = bracket (v i) (v j) (v a) (v b)

private lemma swap0 (a b c d : Ray) :
    bracket b a c d = -bracket a b c d := by
  let σ := Equiv.swap (0 : Fin 4) 1
  have hh : rows b a c d = (rows a b c d).submatrix σ id := by
    ext x y
    fin_cases x <;> rfl
  unfold bracket
  rw [hh, Matrix.det_permute, show Equiv.Perm.sign σ = -1 from
    Equiv.Perm.sign_swap (by decide : (0 : Fin 4) ≠ 1)]
  simp

private lemma swap1 (a b c d : Ray) :
    bracket a c b d = -bracket a b c d := by
  let σ := Equiv.swap (1 : Fin 4) 2
  have hh : rows a c b d = (rows a b c d).submatrix σ id := by
    ext x y
    fin_cases x <;> rfl
  unfold bracket
  rw [hh, Matrix.det_permute, show Equiv.Perm.sign σ = -1 from
    Equiv.Perm.sign_swap (by decide : (1 : Fin 4) ≠ 2)]
  simp

private lemma swap2 (a b c d : Ray) :
    bracket a b d c = -bracket a b c d := by
  let σ := Equiv.swap (2 : Fin 4) 3
  have hh : rows a b d c = (rows a b c d).submatrix σ id := by
    ext x y
    fin_cases x <;> rfl
  unfold bracket
  rw [hh, Matrix.det_permute, show Equiv.Perm.sign σ = -1 from
    Equiv.Perm.sign_swap (by decide : (2 : Fin 4) ≠ 3)]
  simp

private def cross (i j k : Nat) : ℂ := if i < k ∧ k < j then -1 else 1


private lemma reorder {v : Nat → Ray} {d : Nat → ℂ} (hd : Coordinates v d)
    {i j a b : Nat} (hij : i < j) (hab : a < b) (hj : j < 9) (hb : b < 9)
    (hia : i ≠ a) (hib : i ≠ b) (hja : j ≠ a) (hjb : j ≠ b) :
    d (2^i + 2^j + 2^a + 2^b) =
      cross i j a * cross i j b * bracket (v i) (v j) (v a) (v b) := by
  by_cases ho : a < b ∧ b < i ∧ i < j
  · have he := hd a b i j ho.1 ho.2.1 ho.2.2 (by omega)
    rw [show (2^i + 2^j + 2^a + 2^b : Nat) = 2^a + 2^b + 2^i + 2^j by ac_rfl, he]
    rw [swap1 (v a) (v i) (v b) (v j)]
    rw [swap0 (v i) (v a) (v b) (v j)]
    rw [swap2 (v i) (v a) (v j) (v b)]
    rw [swap1 (v i) (v j) (v a) (v b)]
    have ha : cross i j a = 1 := by unfold cross; rw [if_neg (by omega)]
    have hx : cross i j b = 1 := by unfold cross; rw [if_neg (by omega)]
    rw [ha,hx]
    ring
  by_cases ho : a < i ∧ i < b ∧ b < j
  · have he := hd a i b j ho.1 ho.2.1 ho.2.2 (by omega)
    rw [show (2^i + 2^j + 2^a + 2^b : Nat) = 2^a + 2^i + 2^b + 2^j by ac_rfl, he]
    rw [swap0 (v i) (v a) (v b) (v j)]
    rw [swap2 (v i) (v a) (v j) (v b)]
    rw [swap1 (v i) (v j) (v a) (v b)]
    have ha : cross i j a = 1 := by unfold cross; rw [if_neg (by omega)]
    have hx : cross i j b = -1 := by unfold cross; rw [if_pos (by omega)]
    rw [ha,hx]
    ring
  by_cases ho : a < i ∧ i < j ∧ j < b
  · have he := hd a i j b ho.1 ho.2.1 ho.2.2 (by omega)
    rw [show (2^i + 2^j + 2^a + 2^b : Nat) = 2^a + 2^i + 2^j + 2^b by ac_rfl, he]
    rw [swap0 (v i) (v a) (v j) (v b)]
    rw [swap1 (v i) (v j) (v a) (v b)]
    have ha : cross i j a = 1 := by unfold cross; rw [if_neg (by omega)]
    have hx : cross i j b = 1 := by unfold cross; rw [if_neg (by omega)]
    rw [ha,hx]
    ring
  by_cases ho : i < a ∧ a < b ∧ b < j
  · have he := hd i a b j ho.1 ho.2.1 ho.2.2 (by omega)
    rw [show (2^i + 2^j + 2^a + 2^b : Nat) = 2^i + 2^a + 2^b + 2^j by ac_rfl, he]
    rw [swap2 (v i) (v a) (v j) (v b)]
    rw [swap1 (v i) (v j) (v a) (v b)]
    have ha : cross i j a = -1 := by unfold cross; rw [if_pos (by omega)]
    have hx : cross i j b = -1 := by unfold cross; rw [if_pos (by omega)]
    rw [ha,hx]
    ring
  by_cases ho : i < a ∧ a < j ∧ j < b
  · have he := hd i a j b ho.1 ho.2.1 ho.2.2 (by omega)
    rw [show (2^i + 2^j + 2^a + 2^b : Nat) = 2^i + 2^a + 2^j + 2^b by ac_rfl, he]
    rw [swap1 (v i) (v j) (v a) (v b)]
    have ha : cross i j a = -1 := by unfold cross; rw [if_pos (by omega)]
    have hx : cross i j b = 1 := by unfold cross; rw [if_neg (by omega)]
    rw [ha,hx]
    ring
  have ho : i < j ∧ j < a ∧ a < b := by omega
  · have he := hd i j a b ho.1 ho.2.1 ho.2.2 (by omega)
    rw [he]
    have ha : cross i j a = 1 := by unfold cross; rw [if_neg (by omega)]
    have hx : cross i j b = 1 := by unfold cross; rw [if_neg (by omega)]
    rw [ha,hx]
    ring
theorem Coordinates.model {v : Nat → Ray} {d : Nat → ℂ} {p : Nat}
    (hd : Coordinates v d) (hs : ∀ i, p.testBit i = true ↔ d i ≠ 0) : Model p d := by
  refine ⟨hs, ?_⟩
  rintro ⟨i,j,a,b,c,f⟩ h
  simp [Row.ok] at h
  have t := plucker (v i) (v j) (v a) (v b) (v c) (v f)
  have he (x y : Nat) (hx : x = a ∨ x = b ∨ x = c)
      (hy : y = b ∨ y = c ∨ y = f) (hxy : x < y) :=
    reorder (i := i) (j := j) (a := x) (b := y) hd (by omega) hxy
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  simp only [Row.terms, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    Atom.eval, sign, Bool.false_eq_true, if_false, if_true, add_zero]
  rw [he a b (by omega) (by omega) (by omega), he c f (by omega) (by omega) (by omega),
    he a c (by omega) (by omega) (by omega), he b f (by omega) (by omega) (by omega),
    he a f (by omega) (by omega) (by omega), he b c (by omega) (by omega) (by omega)]
  linear_combination (cross i j a * cross i j b * cross i j c * cross i j f) * t

end Ququart.Cert
#print axioms Ququart.Cert.Coordinates.model


namespace Ququart.Resolution

/-- A partial basis table, indexed by four-subset masks. -/
structure Cube where
  yes : Nat
  no : Nat

def Cube.fits (c : Cube) (p : Nat) : Prop :=
  (∀ i, c.yes.testBit i = true → p.testBit i = true) ∧
  (∀ i, c.no.testBit i = true → p.testBit i = false)

/-- Every assignment matching the second cube also matches the first. -/
def Cube.covers (c d : Cube) : Bool :=
  ((c.yes &&& d.yes) == c.yes) && ((c.no &&& d.no) == c.no)

theorem Cube.cover_sound {c d : Cube} {p : Nat}
    (h : c.covers d = true) (hp : d.fits p) : c.fits p := by
  simp only [covers, Bool.and_eq_true, beq_iff_eq] at h
  constructor
  · intro i hi
    apply hp.1
    have hh := congrArg (fun x : Nat => x.testBit i) h.1
    simpa [hi] using hh
  · intro i hi
    apply hp.2
    have hh := congrArg (fun x : Nat => x.testBit i) h.2
    simpa [hi] using hh

def clearBit (x i : Nat) := x ^^^ (x &&& 2^i)

lemma clear_other {i j : Nat} (x : Nat) (hne : i ≠ j) :
    (clearBit x i).testBit j = x.testBit j := by
  simp [clearBit, hne]

/-- At the zero child omit the negative occurrence of the pivot.
At the one child omit its positive occurrence. -/
def Cube.resolve (i : Nat) (zero one : Cube) : Cube :=
  ⟨zero.yes ||| clearBit one.yes i, clearBit zero.no i ||| one.no⟩

theorem Cube.resolve_sound (i : Nat) (a b : Cube) (p : Nat)
    (h : (resolve i a b).fits p) : a.fits p ∨ b.fits p := by
  cases hi : p.testBit i with
  | false =>
    left
    constructor
    · intro j hj
      apply h.1
      simp [resolve,hj]
    · intro j hj
      by_cases he : i = j
      · exact he ▸ hi
      apply h.2
      simp [resolve, clear_other _ he, hj]
  | true =>
    right
    constructor
    · intro j hj
      by_cases he : i = j
      · exact he ▸ hi
      apply h.1
      simp [resolve, clear_other _ he, hj]
    · intro j hj
      apply h.2
      simp [resolve,hj]

inductive Tree (α : Type) where
  | leaf : α → Tree α
  | cut : Nat → Tree α → Tree α → Tree α

variable {α : Type}

def Tree.result (f : α → Cube) : Tree α → Cube
  | .leaf a => f a
  | .cut i x y => Cube.resolve i (x.result f) (y.result f)

theorem Tree.sound (f : α → Cube) (p : Nat) (bad : ∀ a, ¬ (f a).fits p)
    (t : Tree α) : ¬ (t.result f).fits p := by
  induction t with
  | leaf a => exact bad a
  | cut i l r hl hr =>
    intro h
    exact (Cube.resolve_sound i _ _ p h).elim hl hr

theorem Tree.refute {f : α → Cube} {p : Nat} {initial : Cube}
    (t : Tree α) (bad : ∀ a, ¬ (f a).fits p)
    (hc : (t.result f).covers initial = true) (hp : initial.fits p) : False :=
  t.sound f p bad (Cube.cover_sound hc hp)

end Ququart.Resolution
#print axioms Ququart.Resolution.Tree.refute

namespace Ququart.Resolution

def impossible : Cube := ⟨1,1⟩

def spread (x ys : Nat) : Nat :=
  (List.range 9).foldl (fun u j =>
    if ys.testBit j then u ||| (1 <<< (x ||| (1 <<< j))) else u) 0

def exchange (x y i : Nat) : Cube :=
  if x.testBit i && !y.testBit i then
    ⟨(1 <<< x) ||| (1 <<< y), spread (clearBit x i) (y ^^^ (y &&& x))⟩
  else impossible

def allChoices (t a b c d : Nat) : Nat :=
  let u := 1 <<< t
  let v := 2 <<< t
  let w := 4 <<< t
  let z := 8 <<< t
  let m := ((1 <<< u) ||| (1 <<< a))
  let n := (m <<< v) ||| (m <<< b)
  let o := (n <<< w) ||| (n <<< c)
  (o <<< z) ||| (o <<< d)

def validColumn (t i : Nat) : Bool :=
  i == 8 || (t == 0 && decide (4 ≤ i ∧ i < 8)) || (t == 4 && decide (i < 4))

def matching (t a b c d : Nat) : Cube :=
  if [a,b,c,d].all (validColumn t) && decide [a,b,c,d].Nodup then
    ⟨allChoices t (1 <<< a) (1 <<< b) (1 <<< c) (1 <<< d),0⟩
  else impossible

def ninthMask : Nat := 3121796386479804160179017604590125557629634993690129287588491382924251464025219297403492287108651481287502055228171768640456640212132960453787648
def oldMask : Nat := 1774342044350424423459706185431556916232666498796281775013496886931783680

def distinct (i : Nat) : Cube :=
  if i < 8 then
    ⟨0, (List.range 512).foldl (fun u j =>
      if ninthMask.testBit j && j.testBit i then u ||| (1 <<< j) else u) 0⟩
  else impossible

inductive Rule where
  | e (x y i : Nat)
  | m (a b c d : Nat)
  | b (sig : Nat)
  | d (i : Nat)

def rule (t : Nat) (blocked : List Nat) : Rule → Cube
  | .e x y i => exchange x y i
  | .m a b c d => matching t a b c d
  | .d i => distinct i
  | .b sig => if blocked.contains sig then ⟨sig, ninthMask ^^^ sig⟩ else impossible

def initial (p force : Nat) : Cube := ⟨p ||| force, oldMask ^^^ p⟩

def checked (t p force : Nat) (blocked : List Nat) (proof : Tree Rule) : Bool :=
  (proof.result (rule t blocked)).covers (initial p force)

def extension (t p force : Nat) (blocked : List Nat) : Prop :=
  ∀ q : Nat, (initial p force).fits q → (∀ r, ¬ (rule t blocked r).fits q) → False

theorem checked_sound (t p force : Nat) (blocked : List Nat) (proof : Tree Rule)
    (h : checked t p force blocked proof = true) : extension t p force blocked :=
  fun _ hp bad => proof.refute bad h hp

end Ququart.Resolution
#print axioms Ququart.Resolution.checked_sound

namespace Ququart.Resolution

def positions : List Nat := [15, 240, 23, 27, 29, 30, 39, 43, 45, 46, 71, 75, 77, 78, 135, 139, 141, 142, 113, 114, 116, 120, 177, 178, 180, 184, 209, 210, 212, 216, 225, 226, 228, 232, 51, 53, 54, 57, 58, 60, 83, 85, 86, 89, 90, 92, 99, 101, 102, 105, 106, 108, 147, 149, 150, 153, 154, 156, 163, 165, 166, 169, 170, 172, 195, 197, 198, 201, 202, 204]

def imageMask (perm : List Nat) (m : Nat) : Nat :=
  ((List.range 8).zip perm).foldl (fun u j =>
    if m.testBit j.1 then u ||| j.2 else u) 0

def validPerm (p : List Nat) : Bool :=
  let a := List.insertionSort (· ≤ ·) (p.take 4)
  let b := List.insertionSort (· ≤ ·) (p.drop 4)
  (a == [1,2,4,8] && b == [16,32,64,128]) ||
  (b == [1,2,4,8] && a == [16,32,64,128])

def inverted (p : List Nat) (k yes : Nat) : Cube :=
  let f := imageMask p
  let m := positions.getD k 0
  let tested := positions.take (k+1)
  let used := tested.foldl (fun u j => u ||| (1 <<< j) ||| (1 <<< f j)) 0
  if validPerm p && decide (k < 70) && yes.testBit m && !yes.testBit (f m) &&
      (positions.take k).all (fun j => yes.testBit j == yes.testBit (f j)) then
    ⟨yes, used ^^^ (used &&& yes)⟩
  else impossible

def independent (i j : Nat) : Cube :=
  if decide (i < j ∧ j < 8) then
    ⟨0, positions.foldl (fun u m =>
      if m.testBit i && m.testBit j then u ||| (1 <<< m) else u) 0⟩
  else impossible

inductive RootRule where
  | e (x y i : Nat)
  | m (a b c d : Nat)
  | b (sig : Nat)
  | d (i j : Nat)
  | s (perm : List Nat) (k yes : Nat)

def rootRule (blocked : List Nat) : RootRule → Cube
  | .e x y i => exchange x y i
  | .m a b c d =>
    if [a,b,c,d].contains 8 then impossible else matching 0 a b c d
  | .d i j => independent i j
  | .b sig => if blocked.contains sig then ⟨sig, oldMask ^^^ sig⟩ else impossible
  | .s perm k yes => inverted perm k yes

def seed : Cube := ⟨(1 <<< 15) ||| (1 <<< 240), 0⟩

def exhaustive (blocked : List Nat) : Prop :=
  ∀ q : Nat, seed.fits q → (∀ r, ¬ (rootRule blocked r).fits q) → False

theorem root_sound (blocked : List Nat) (proof : Tree RootRule)
    (h : (proof.result (rootRule blocked)).covers seed = true) : exhaustive blocked :=
  fun _ hp bad => proof.refute bad h hp

end Ququart.Resolution

namespace Ququart.Resolution

def Refuted (f : RootRule → Cube) (c : Cube) : Prop :=
  ∀ p : Nat, (∀ a, ¬ (f a).fits p) → ¬ c.fits p

theorem fromTree {f : RootRule → Cube} {c : Cube} (t : Tree RootRule)
    (h : (t.result f).covers c = true) : Refuted f c :=
  fun _ hb hp => t.refute hb h hp

theorem fromCut {f : RootRule → Cube} {a b c : Cube} (i : Nat)
    (left : Refuted f a) (right : Refuted f b)
    (h : (Cube.resolve i a b).covers c = true) : Refuted f c := by
  intro p hbad hp
  exact (Cube.resolve_sound i a b p (Cube.cover_sound h hp)).elim
    (left p hbad) (right p hbad)

end Ququart.Resolution

namespace Ququart.Resolution

/-- Two original hyperplanes, with a possible third through their
intersection. The third is required only on the indicated side. -/
structure Need where
  h : Nat
  k : Nat
  l : Nat
  side : Nat

def support (p h : Nat) : Nat :=
  (List.range 8).foldl (fun u i =>
    if !(h.testBit i) && p.testBit (h ||| (1 <<< i)) then u ||| (1 <<< i) else u) 0

def Need.valid (p : Nat) (r : Need) : Bool :=
  let a := support p r.h
  let b := support p r.k
  let c := support p r.l
  let m := a &&& b
  let both := a ||| b
  decide (r.h < 256 ∧ r.k < 256 ∧ r.l < 256) && a != b && m != 0 &&
    (if r.l == 0 then (m &&& (m-1)) == 0 else
      c != 0 && (c &&& both) == c && (c &&& m) == 0 &&
      ((r.side == 4 && (m &&& 15) == m) || (r.side == 0 && (m &&& 240) == m)) &&
      decide (((List.range 8).filter (fun i => !(both.testBit i))).length ≥ 2))

def Need.force (r : Need) (t : Nat) : Nat :=
  (1 <<< (256+r.h)) ||| (1 <<< (256+r.k)) |||
    (if r.l != 0 && r.side == t then 1 <<< (256+r.l) else 0)

def swapped (p s t w i : Nat) (perm : List Nat) : Bool :=
  let q := p ||| s
  let side := if t == 4 then 15 else 240
  (t == 0 || t == 4) && decide (i < 8) && side.testBit i &&
    q.testBit (256 + clearBit side i) && validPerm perm && (w &&& oldMask) == w &&
    positions.all fun m =>
      let y := if m.testBit i then 256 + clearBit m i else m
      q.testBit y == w.testBit (imageMask perm m)

/-- Semantic obligations left to prove for a hypothetical pair of frames.
Here t is the first index of the unchanged side. -/
structure Obstruction where
  old : Nat → Prop
  extra : Nat → Nat → Nat → Prop
  minimal : ∃ p, old p ∧ seed.fits p ∧ (∀ r, ¬ (rootRule [] r).fits p)
  normalized : ∀ {p}, old p → p &&& oldMask = p
  model : ∀ {p}, old p → ∃ d, Cert.Model p d
  model9 : ∀ {p t s}, extra p t s → ∃ d, Cert.Model (p ||| s) d
  needed : ∀ {p}, old p → ∀ r : Need, r.valid p = true →
    (∃ s, extra p 4 s ∧ (initial p (r.force 4)).fits (p ||| s)) ∨
    (∃ s, extra p 0 s ∧ (initial p (r.force 0)).fits (p ||| s))
  normalized9 : ∀ {p t s}, extra p t s → (p ||| s) &&& ninthMask = s
  sound9 : ∀ {p t s}, extra p t s → ∀ a, ¬ (rule t [] a).fits (p ||| s)
  swap : ∀ {p t s}, extra p t s → ∀ w i perm,
    swapped p s t w i perm = true → old w

lemma recover {m x q : Nat} (h : (Cube.mk x (m ^^^ x)).fits q) :
    q &&& m = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  have a : x.testBit i = true → q.testBit i = true := h.1 i
  have b : (m ^^^ x).testBit i = true → q.testBit i = false := h.2 i
  simp only [Nat.testBit_and, Nat.testBit_xor] at *
  cases hx : x.testBit i <;> cases hm : m.testBit i <;>
    simp [hx,hm] at a b ⊢ <;> simp_all

variable (S : Obstruction)

def Blocked (p t : Nat) (L : List Nat) : Prop := ∀ s ∈ L, ¬ S.extra p t s

theorem blockNil {p t : Nat} : Blocked S p t [] := by
  simp [Blocked]

theorem blockCons {p t s : Nat} {L : List Nat}
    (h : ¬ S.extra p t s) (hs : Blocked S p t L) : Blocked S p t (s::L) := by
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · exact h
  · exact hs x hx

theorem prevent {p t force : Nat} {L : List Nat}
    (hc : extension t p force L) (hb : Blocked S p t L)
    {s : Nat} (hs : S.extra p t s) (hf : (initial p force).fits (p ||| s)) : False := by
  apply hc (p ||| s) hf
  intro r
  cases r with
  | e x y i => exact S.sound9 hs (.e x y i)
  | m a b c d => exact S.sound9 hs (.m a b c d)
  | d i => exact S.sound9 hs (.d i)
  | b x =>
    by_cases h : x ∈ L
    · simp only [rule, List.contains_iff_mem.mpr h, if_true]
      intro hit
      have he := (S.normalized9 hs).symm.trans (recover hit)
      exact hb s (he.symm ▸ h) hs
    · simpa [rule,h] using S.sound9 hs (.b x)

theorem byNeed {p : Nat} (r : Need) {L R : List Nat}
    (hr : r.valid p = true)
    (hl : extension 4 p (r.force 4) L) (hj : extension 0 p (r.force 0) R)
    (hb : Blocked S p 4 L) (hc : Blocked S p 0 R) : ¬ S.old p := by
  intro hp
  rcases S.needed hp r hr with ⟨s,hs,hf⟩ | ⟨s,hs,hf⟩
  · exact prevent S hl hb hs hf
  · exact prevent S hj hc hs hf

theorem finish {L : List Nat} (h : exhaustive L) (hb : ∀ x ∈ L, ¬ S.old x) : False := by
  obtain ⟨p,hp,seedp,hs⟩ := S.minimal
  apply h p seedp
  intro r
  cases r with
  | e x y i => exact hs (.e x y i)
  | m a b c d => exact hs (.m a b c d)
  | d i j => exact hs (.d i j)
  | s u i y => exact hs (.s u i y)
  | b x =>
    by_cases hx : x ∈ L
    · simp only [rootRule, List.contains_iff_mem.mpr hx, if_true]
      intro hit
      have he := (S.normalized hp).symm.trans (recover hit)
      exact hb p (he.symm ▸ hx) hp
    · simpa [rootRule,hx] using hs (.b x)

end Ququart.Resolution
#print axioms Ququart.Resolution.finish
#print axioms Ququart.Resolution.byNeed

namespace Ququart.Resolution

theorem oldCons (S : Obstruction) {p : Nat} {ps : List Nat} (h : ¬ S.old p)
    (tail : ∀ q ∈ ps, ¬ S.old q) : ∀ q ∈ p :: ps, ¬ S.old q := by
  intro q hq
  rcases List.mem_cons.mp hq with rfl | hx
  · exact h
  · exact tail q hx

theorem oldNil (S : Obstruction) : ∀ q ∈ ([] : List Nat), ¬ S.old q := by simp

end Ququart.Resolution

namespace Ququart.Resolution.Packed
open Lean Elab Command

/-
The input strings contain numerical witnesses only. Six bits per character,
low bits first. The reader builds ordinary constructor terms, and each
generated proof checks its certificate by kernel reduction.
-/
structure Cursor where
  bytes : ByteArray
  bit : Nat := 0

def digit (c : Nat) : Nat :=
  if 65 ≤ c && c ≤ 90 then c - 65
  else if 97 ≤ c && c ≤ 122 then c - 71
  else if 48 ≤ c && c ≤ 57 then c + 4
  else if c == 43 then 62 else 63

abbrev Read := StateM Cursor

def field (width : Nat) : Read Nat := do
  let c ← get
  let mut val := 0
  let start := c.bit / 6
  let stop := (c.bit + width + 5) / 6
  for i in [start:stop] do
    let x := digit c.bytes[i]!.toNat
    val := val ||| (x <<< (6 * (i-start)))
  set {c with bit := c.bit + width}
  return (val >>> (c.bit % 6)) % (1 <<< width)

def unpack {α : Type} (s : String) (p : Read α) : α :=
  (p.run ⟨s.toUTF8,0⟩).1

def bits (m n : Nat) : List Nat := (List.range n).filter m.testBit

def expand (mask v : Nat) : Nat := Id.run do
  let mut p := 0
  let mut j := 0
  for i in bits mask 512 do
    if v.testBit j then p := p ||| (1 <<< i)
    j := j+1
  return p

def readMasks : Read (Array Nat) := do
  let n ← field 9
  let mut a := #[]
  for _ in [:n] do a := a.push (expand oldMask (← field 70))
  return a

def readDictionary : Read (Array Rule) := do
  let n ← field 12
  let mut a := #[]
  for _ in [:n] do
    let r : Rule ← match ← field 2 with
    | 0 => pure (.e (← field 9) (← field 9) (← field 4))
    | 1 => pure (.m (← field 4) (← field 4) (← field 4) (← field 4))
    | _ => pure (.d (← field 4))
    a := a.push r
  return a

def numT (n : Nat) : Term := ⟨Syntax.mkNumLit (toString n)⟩
def nums (ns : List Nat) : CommandElabM Term := do
  let a := ns.toArray.map numT
  `([$a,*])

def label (s : String) (i : Nat) : Ident := mkIdent (.mkSimple (s ++ toString i))
def excluded (i : Nat) := label "excluded_" i
def barred (i s sig : Nat) := label s!"barred_{i}_{s}_" sig

def readPerm : Read (List Nat) := do
  let mut a := #[]
  for _ in [:8] do a := a.push (1 <<< (← field 3))
  return a.toList

def readRow : Read (List Nat) := do
  let i ← field 9
  let j ← field 9
  return bits i 9 ++ bits j 9

def readSteps : Read (List (List Nat × Bool)) := do
  let n ← field 6
  let mut a := #[]
  for _ in [:n] do
    let r ← readRow
    a := a.push (r,(← field 1) == 1)
  return a.toList

structure AlgebraCase where
  i : Nat
  extra : Bool
  side : Nat
  sig : Nat
  row : List Nat
  tag : Nat
  lhs : List (List Nat × Bool)
  rhs : List (List Nat × Bool)

def readCases : Read (Array AlgebraCase) := do
  let n ← field 8
  let mut a := #[]
  for _ in [:n] do
    let i ← field 9
    let extra := (← field 1) == 1
    let s ← if extra then field 1 else pure 0
    let sig ← if extra then field 56 else pure 0
    let row ← readRow
    let tag ← field 3
    let lhs ← readSteps
    let rhs ← if tag == 4 then readSteps else pure []
    a := a.push (AlgebraCase.mk i extra s sig row tag lhs rhs)
  return a

def rowTerm (ns : List Nat) : CommandElabM Term := do
  let a := ns.toArray.map numT
  `(⟨$a,*⟩)

def stepTerms (l : List (List Nat × Bool)) : CommandElabM Term := do
  let mut a : Array Term := #[]
  for (r,rev) in l do
    let flag ← if rev then `(true) else `(false)
    a := a.push (← `(⟨$(← rowTerm r), $flag⟩))
  `([$a,*])

def emitCase (ps : Array Nat) (c : AlgebraCase) : CommandElabM Unit := do
  let p := numT ps[c.i]!
  let r ← rowTerm c.row
  let l ← stepTerms c.lhs
  let w ← match c.tag with
    | 4 => `(.triple $l $(← stepTerms c.rhs))
    | 3 => `(.double $l)
    | i => `(.cancel $(numT i) $l)
  if c.extra then
    let t := numT (4-4*c.side)
    let sig := numT (expand ninthMask c.sig)
    let name := barred c.i c.side c.sig
    elabCommand (← `(theorem $name:ident (S : Obstruction) : ¬ S.extra $p $t $sig := by
      intro h
      obtain ⟨d,M⟩ := S.model9 h
      apply Cert.Model.reject_false M $r $w
      decide +kernel))
  else
    let name := excluded c.i
    elabCommand (← `(theorem $name:ident (S : Obstruction) : ¬ S.old $p := by
      intro h
      obtain ⟨d,M⟩ := S.model h
      apply Cert.Model.reject_false M $r $w
      decide +kernel))

elab "checkRows " ps:str cs:str : command => do
  let masks := unpack ps.getString readMasks
  for c in unpack cs.getString readCases do emitCase masks c

end Ququart.Resolution.Packed

namespace Ququart.Resolution.Packed
open Lean Elab Command

def readRootRule (ps : Array Nat) : Read RootRule := do
  match ← field 3 with
  | 0 => return .e (← field 8) (← field 8) (← field 3)
  | 1 => return .m (← field 3) (← field 3) (← field 3) (← field 3)
  | 2 => return .d (← field 3) (← field 3)
  | 3 => return .s (← readPerm) (← field 7) (expand oldMask (← field 70))
  | _ => return .b ps[← field 9]!

def readRoot (ps : Array Nat) : Nat → Read (Tree RootRule)
  | 0 => pure (.leaf (.b 0))
  | fuel+1 => do
    if (← field 1) == 1 then return .leaf (← readRootRule ps)
    let i ← field 8
    let l ← readRoot ps fuel
    let r ← readRoot ps fuel
    return .cut i l r

def rootTerm : RootRule → CommandElabM Term
  | .e x y i => `(.e $(numT x) $(numT y) $(numT i))
  | .m a b c d => `(.m $(numT a) $(numT b) $(numT c) $(numT d))
  | .d i j => `(.d $(numT i) $(numT j))
  | .s p k yes => do `(.s $(← nums p) $(numT k) $(numT yes))
  | .b x => `(.b $(numT x))

def ruleTerm : Rule → CommandElabM Term
  | .e x y i => `(.e $(numT x) $(numT y) $(numT i))
  | .m a b c d => `(.m $(numT a) $(numT b) $(numT c) $(numT d))
  | .d i => `(.d $(numT i))
  | .b x => `(.b $(numT x))

def treeTerm {α : Type} (f : α → CommandElabM Term) : Tree α → CommandElabM Term
  | .leaf x => do `(.leaf $(← f x))
  | .cut i l r => do `(.cut $(numT i) $(← treeTerm f l) $(← treeTerm f r))

def countLeaves {α : Type} : Tree α → Nat
  | .leaf _ => 1
  | .cut _ l r => countLeaves l + countLeaves r

def emitRoot (ps : List Nat) (cat : Ident) (t : Tree RootRule) (n : Nat) :
    CommandElabM (Ident × Nat × Cube) := do
  let mut idx := n
  let mut c := impossible
  let mut _proof ← `(True)
  match t with
  | .cut i l r =>
    if countLeaves t > 100 then
      let (a,j,x) ← emitRoot ps cat l n
      let (b,k,y) ← emitRoot ps cat r j
      idx := k
      c := Cube.resolve i x y
      _proof ← `(fromCut $(numT i) $a $b)
    else
      c := t.result (rootRule ps)
      _proof ← `(fromTree $(← treeTerm rootTerm t))
  | .leaf _ =>
    c := t.result (rootRule ps)
    _proof ← `(fromTree $(← treeTerm rootTerm t))
  let name := label "piece_" idx
  elabCommand (← `(theorem $name:ident :
      Refuted (rootRule $cat) ⟨$(numT c.yes),$(numT c.no)⟩ := by
    apply ($_proof)
    decide +kernel))
  return (name,idx+1,c)

elab "checkRoot " ps:str root:str : command => do
  let a := unpack ps.getString readMasks
  let tree := unpack root.getString (readRoot a 110)
  let cat := mkIdent `catalogue
  let name := mkIdent `rootProof
  elabCommand (← `(def $cat:ident : List Nat := $(← nums a.toList)))
  let (last,_,_) ← emitRoot a.toList cat tree 0
  elabCommand (← `(theorem $name:ident : exhaustive $cat := by
    intro q hq hbad
    exact $last q hbad (Cube.cover_sound (d := seed) (by decide +kernel) hq)))

end Ququart.Resolution.Packed

namespace Ququart.Resolution.Packed
open Lean Elab Command

structure Link where
  code : Nat
  target : Nat
  pos : Nat
  perm : List Nat

def readLinks : Read (List Link) := do
  let n ← field 8
  let mut a := #[]
  for _ in [:n] do
    let x ← field 56
    let j ← field 9
    if j == 511 then a := a.push (Link.mk x j 0 [])
    else
      let i ← field 3
      let p ← readPerm
      a := a.push (Link.mk x j i p)
  return a.toList

/-- At each split the pivot is recovered from the child cubes.
Its validity, like that of each leaf, is checked by checked_sound. -/
def readNine (book : Array Rule) (t : Nat) (bs : List Nat) :
    Nat → Read (Tree Rule × Cube)
  | 0 => pure (.leaf (.b 0),impossible)
  | fuel+1 => do
    if (← field 1) == 1 then
      let n ← field 12
      let a ← if n == 4095 then do
          let i ← field 8
          pure (Rule.b (bs.getD i 0))
        else pure (book.getD n (.b 0))
      return (.leaf a,rule t bs a)
    let (l,x) ← readNine book t bs fuel
    let (r,y) ← readNine book t bs fuel
    let i := (x.no &&& y.yes).log2
    return (.cut i l r,Cube.resolve i x y)

structure SideData where
  links : List Link
  blocked : List Nat
  tree : Tree Rule

def readSide (book : Array Rule) (t : Nat) : Read SideData := do
  let l ← readLinks
  let bs := l.map fun a => expand ninthMask a.code
  let (tree,_) ← readNine book t bs 64
  return ⟨l,bs,tree⟩

def readStep (book : Array Rule) : Read (Nat × Need × SideData × SideData) := do
  let i ← field 9
  let h ← field 8
  let k ← field 8
  let l ← field 8
  let s ← field 1
  let a ← readSide book 4
  let b ← readSide book 0
  return (i,⟨h,k,l,4-4*s⟩,a,b)

def emitSide (i p s : Nat) (r : Need) (d : SideData) : CommandElabM (Ident × Ident) := do
  let t := 4-4*s
  let q := numT t
  let x := numT p
  let f := numT (r.force t)
  let bs ← nums d.blocked
  let tree ← treeTerm ruleTerm d.tree
  let solve := label s!"solve_{i}_" s
  elabCommand (← `(theorem $solve:ident : extension $q $x $f $bs := by
    apply checked_sound _ _ _ _ $tree
    decide +kernel))
  let mut proof ← `(blockNil S)
  for a in d.links.reverse do
    let name := barred i s a.code
    if a.target != 511 then
      let sig := numT (expand ninthMask a.code)
      let prev := excluded a.target
      let perm ← nums a.perm
      elabCommand (← `(theorem $name:ident (S : Obstruction) : ¬ S.extra $x $q $sig := by
        intro he
        apply ($prev S)
        apply S.swap he _ $(numT a.pos) $perm
        decide +kernel))
    proof ← `(blockCons S ($name S) $proof)
  let block := label s!"blocked_{i}_" s
  elabCommand (← `(theorem $block:ident (S : Obstruction) : Blocked S $x $q $bs :=
    $proof))
  return (solve,block)

def emitStep (ps : Array Nat) (book : Array Rule) (data : String) : CommandElabM Unit := do
  let (i,r,a,b) := unpack data (readStep book)
  let p := ps[i]!
  let (u,h) ← emitSide i p 0 r a
  let (v,k) ← emitSide i p 1 r b
  let test ← `(⟨$(numT r.h),$(numT r.k),$(numT r.l),$(numT r.side)⟩)
  let name := excluded i
  elabCommand (← `(theorem $name:ident (S : Obstruction) : ¬ S.old $(numT p) :=
    byNeed S $test (by decide +kernel) $u $v ($h S) ($k S)))

def emitFinish (n : Nat) : CommandElabM Unit := do
  let root := mkIdent `rootProof
  let name := mkIdent `contradiction
  let mut proof ← `(oldNil S)
  for j in [:n] do
    let prev := excluded (n-1-j)
    proof ← `(oldCons S ($prev S) $proof)
  elabCommand (← `(theorem $name:ident (S : Obstruction) : False :=
    finish S $root $proof))

end Ququart.Resolution.Packed
namespace Ququart.Resolution
open Packed Lean Elab Command
section
set_option maxHeartbeats 150000000
set_option maxRecDepth 8192
def supportBook := unpack "lOr4OGKmmV/92zKujhilZ7/u1si7YoYb2//bPr4OGKe+9392zKujhinf/9v9si7Yo453/3bPr4OGKe+9//2zKujhivf/fv9si7Yo473//bPr4pZ1f+9392zKeaW9nf/dv/sinmV/73f3bPr4pZ1/+939+zKeaW9vf/N//sinmV/71+z/Pr4lZ7v+F37WzKeZ2+vf/9u/siXmt/73ftvOr4tR/t+V//1zKeb2/rf1/v9si3m9/53f/bPr4tZ/f+93/+zKeb2/nf//v9si3G9371+ZjOr4tR/9e9/30zKeb0fvX7/N/si3G9373+9nOr4tZ//+9X2qzKeb2/vf/9v9si3m9/73f/7Pr4tZ//+tf2qzKeb2/vf//v9si3m9/73+/7Pr4nf/9etPNrzK+53fvX/Tz6sif+9371++8Pr4nf/9e9vP/zK+53fvf/fv9sif+9373//bPr4nf/9+t/9+zK+53fvf7/v/sif+9371+3/Pr4nf/9et///zK+53/vf/Rz6sif+9/73f3bPr4nf//+93/2zK+53/vX7Tz6sif+9/71/0sOr4nf//+9/92zK+53/vf//v9si/+9371+0sOr4vf/9e9PNrzK+73fvX/ry9si/+9371++8Pr4vf/9e9vP/zK+73fvf/fv9si/+9373//bPr4vf/9+t/9+zK+73fvf7/v/si/+9371+z/Pr4vf/9et/+/zK+73fvX7f//si/+9371+//Pr4vX//+tPNrzK+71+vX7fM1si/e9/71/fTPr4vf//+9/92zK+73/vf//v9sj1m/76/u7vP7Yt5/u+/7+7zOeb+9r//9v+sj3m//6/f/rP74t53v+/3/2zOeb+/r//9v9sj3mf/6/f/7P74t5/v+/3/+zOeb+9r//t/+sj3m//6/f7vP74t53v+v/+7zOeb+/r/7v/+sj1m/779N7vP7Yt5/++v7+7zOWb+vv//u/+sj3mf/7/f/rP74t5//+/3/6zOeb+/v//lt7sj3mf/7/f/7P74t5//+/3/+zOeb+9v//t/+sj3m//7/f7vP74t53/ev/+7zOeb+9v/7v/+sj3m//79+7vP74t5//+v/+7zO249Nr/7Sx+sjNefz6/vVfP7Yj33s+vb1/zO249Nv/7+9+sjPef/7fce8M74j33/+/nH/zO26/vr//W99sjv+/36/+UsP7Yr/7e+3rP/zO26/un//+f+sjt+v75fv/3P7Yr/7e+/7/7zO26/un/9+//sjv+/35f/+8O74r//d+3vP/zO+6/fn/9/v9sjv+/35f//fP74r/7f+3vPvzO+6/+n/97z/sjt+v779N7vP7Yr/7+efz/7zO26/vv33s/+sjt+/779N/fP7Yr/7+efz+/zO26/uv338//sjt+/779N7/P7Yr/7++/7+5zO26/vv/7uf+sjt+/77/v7nP7Yr//++37/1zO26/uv/9uf/sjt+/77fv73P7Yr/7++/7+7zO26/vv/7u/+sjt+/77/v7vP7Yr//++37/3zO26/uv/9u//sjt+/77fv7/P74r//9e3vPvzO+6/fv377z7sjv+/379/+8O74r//9e3vP/zO+6/fv377z/sjv+/379/+8P74r//9+v//6zO+6/fv/9/v9sjv+/379+7vP74r//9ev//7zO+6/fv/7v/+sjv+/37/+/vP74r//9e3//3zO+6/fv/9//9sjv+v/7/f+8O74r/7/+/nP/zO+6/+v//9v+sjv+v/7/f7vP74r/7/+/3/7zO+6//v39ry9sjv+//79/qcP74r///+3vK3zO+6/+v397z7sjv+v/79/+8O74r/7/e3vP/zO+6/+v3/7z/sj9efz7fv7/P7Yv/7++/7+5zO27/vv//uf+sj9+377fvzvN7Yv/7++/7+7zO27/vv//u/+sj/+/37d/+8O74v//9e/vPvzO+7fcv3/7z3sj/+/37d/+8P74v//9e/vP/zO+7/fv/7/v+sj/+/379+7vP74v//9ev//7zO+7/fv/7v/+sj/+/37/+fvP74v//9+v//7zj37/9v/3/u+86v+V/79//fPv+nvP/+vb/9zr/5/vv/+9/+86f+/77t//vPv+n//+e7f/fzr/5/vv3+3//86f+//7/u/nPv+n///+vb/9zr/5//v/7+/+86/e+87/u9/Pv+vnP/+v78/zr/75zv/7u//86/e+87/u3/Pv+vnP/+v7//zr/7/uv/+99+86/+v77vf/vPv+v/7++//+5zr/7/vv//3f986/+v77t//vPv+v/7+e//+7zr/7/uv3///+86/+v779+tfNv+v//+e/f/3zr/7/uv3+3//86/+v779/9/Pv+v3//e//30zr/7//v//fv987/+v77vffvP/+v/7++73/7zv/7/uv3+//+87/+v779//vv749//1/fv5+7Oe//f77//79uj3//3++/7+v749//t/v/fv7Oe//f7/7/3/uj3f//++/7+t7493/vv//u/7Oe/9/7/7/37uj3//3/e/fev749//9v3/v37Oe//f/39/77uj3//3/e/7+v749//9f3/u/7Oe//f//9v7/uj3f////f/+u7493////3u/7Oe//9///9v/uj3f///e/7+v7493///3/u/7O+//f/79/59uj///3/e//ev74///9v3/u/7O+//f//9v7/e/tv7+d33+7t3f77uf399/e793+u739f/v3e/tv7+9/3/7t3f77vf3/9/e793+u73df7v/e/tv7+d33/7v3f77uf3/9/+793+u73ff7v/e/tv7+933/7v3f77uf//9/+793++739f/v/e/t/7+933+7v3f7/uf/99/+79/+v73ff7v/e/t//+9/3+3u3f7/vf//9/t79/+/73/f7f7e/t/7+933+3v3f7/uf/99/979/+v73ff7f/e/tv7+d33+/v3f77uf399//793+u739f7//e/tv7+d/3//v3f77uf//t//793+u73/f///e/tv/+d/3+/v3f77vf3/9//79/+u73df7//e/vv7+d/3+/v3/77uf//t//79/++739f7//e/v/7+d/v/9v3/7/uf//7f/79/+/739/+3/e/vv7+d/v+/v3/77uf//r//79/++739/6//e/tv7+d3/+/v3f77uf39///793+u739////e/tv7+9////v3f77vf39v//793++73d////e/tv/+d////v3f7/vf39v//793+/73d////e/v//+d3/+/v3f7/ff//u/t793+/33/v/f7e/t//99/7+3v3f7/ff//+/979/+/33/v7f/e/t//99/7+/v3f7/ff//+//79/+/33/v7//e/t//993/+3v3f7/ff/9//9793+/33d/7//e/t//9d3///v3/7/ff39v//793+u/3d/7//e/tv7/d3///v3f77+f3////793+u/3/////e/tv//d////v3f77u/39t/+793+u7/df/v/e/tv7+f/3/7v3f77u//9t/+793+u7/ff/v/e/tv7+//3/7v3f77v/39t/+793++7/df/v/e/tv/+f/3/7v3f7/u/3997+793+v7/df/v/e/t/7+/33v7v3f7/u//99/+793+/7/df/u/e/t//+f33/7v3f7/u//9t/9793+v7/ff/f/e/v/7+/33+3v3f77u/39t//793+u7/df///e/tv7+f/3+/v3f77u/3/9//793+u7//f7//e/tv7+//3//v3f77v/39t//793++7/dfv//e/tv/+f33//v3f77v/3/t//793++7/9fv//e/tv/+f/3//v3f7/v/39t//793+/7/dfv//e/t//+f33//v3/77u/39t//79/+u7/9X7//e/vv7+f/3+/v3/77u/f/t//79/+u7//f7//e/vv/+f33+/v3/77v/3ft//79/++7/9f7//e/v//+f33+/v3/7/u/3/7f/79/+v7///+3/e/v//+f/v/9v3/77u/3/r//79/+u7///6//e/vv/+f/v+/v3f77u/39v//793+u7/d////e/tv7+f////v3f77u//////793++7/d/7//e/tv/+f3/7/v3f77v/39///793++7/9+///e/tv/+f////v3f7/v/39v//793+/7/d/v//e/t//+f3///v3/7/v/39v//793+/3//vvf/e/t//9/u7+/v3f7/f/v7+//79/+/3/7u7//e/v//9f/v7vv3f7/f///v/t793+/3////f7e/v//9///+3u3f7/f//9/+9793+/3///vf/e/v/7///5+3v3/7////fu/9793+////f7f7e/t/////3/3u3/7/////t/t79/+v//9/+3/e/v/7///v/9v3/7///3/7f/793/u7/df79/e/9v7+f33+/v3f/7u/3993/793/u7/df///e/9v7+f/3e/v3f/7u/3/t//793/u7/9f3//e/9v7+f/3f/v3f/7u/3/9//793/u7//f79/e/9v7+//3+/v3f/7u///d//793/u7//f/9/e/9v7+//3//v3f/7v/3/d//793/+7/9f/9/e/9v/+f/3//v3//9/+/9n3/79/f/v/f/5//e//3/7/3f7/v3//9/+/933/79/f/v/f/9//e/937//2/+7t3f/9+/v9//e79/fv//b/7v3e//37//2//7t3f/9+/v9v/+793fv//b//v/e//37//2/+7v3//9+/v9//+793//////7f7e/9///////3u3///////v/t793fv//b/79/e/937//2/+/v3f/9+/v9/3/793fv//b////e//37//2/e/v3//9+/v9v//79/fv//b//9/e//37//2///v/v/3u/39v//7/7/t7/f/7//+/+f/+f3/+/v/v/3v//9v//B" readMasks
def clauseBook := unpack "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" readDictionary
elab "checkStep " s:str : command => emitStep supportBook clauseBook s.getString
checkRows "lOr4OGKmmV/92zKujhilZ7/u1si7YoYb2//bPr4OGKe+9392zKujhinf/9v9si7Yo453/3bPr4OGKe+9//2zKujhivf/fv9si7Yo473//bPr4pZ1f+9392zKeaW9nf/dv/sinmV/73f3bPr4pZ1/+939+zKeaW9vf/N//sinmV/71+z/Pr4lZ7v+F37WzKeZ2+vf/9u/siXmt/73ftvOr4tR/t+V//1zKeb2/rf1/v9si3m9/53f/bPr4tZ/f+93/+zKeb2/nf//v9si3G9371+ZjOr4tR/9e9/30zKeb0fvX7/N/si3G9373+9nOr4tZ//+9X2qzKeb2/vf/9v9si3m9/73f/7Pr4tZ//+tf2qzKeb2/vf//v9si3m9/73+/7Pr4nf/9etPNrzK+53fvX/Tz6sif+9371++8Pr4nf/9e9vP/zK+53fvf/fv9sif+9373//bPr4nf/9+t/9+zK+53fvf7/v/sif+9371+3/Pr4nf/9et///zK+53/vf/Rz6sif+9/73f3bPr4nf//+93/2zK+53/vX7Tz6sif+9/71/0sOr4nf//+9/92zK+53/vf//v9si/+9371+0sOr4vf/9e9PNrzK+73fvX/ry9si/+9371++8Pr4vf/9e9vP/zK+73fvf/fv9si/+9373//bPr4vf/9+t/9+zK+73fvf7/v/si/+9371+z/Pr4vf/9et/+/zK+73fvX7f//si/+9371+//Pr4vX//+tPNrzK+71+vX7fM1si/e9/71/fTPr4vf//+9/92zK+73/vf//v9sj1m/76/u7vP7Yt5/u+/7+7zOeb+9r//9v+sj3m//6/f/rP74t53v+/3/2zOeb+/r//9v9sj3mf/6/f/7P74t5/v+/3/+zOeb+9r//t/+sj3m//6/f7vP74t53v+v/+7zOeb+/r/7v/+sj1m/779N7vP7Yt5/++v7+7zOWb+vv//u/+sj3mf/7/f/rP74t5//+/3/6zOeb+/v//lt7sj3mf/7/f/7P74t5//+/3/+zOeb+9v//t/+sj3m//7/f7vP74t53/ev/+7zOeb+9v/7v/+sj3m//79+7vP74t5//+v/+7zO249Nr/7Sx+sjNefz6/vVfP7Yj33s+vb1/zO249Nv/7+9+sjPef/7fce8M74j33/+/nH/zO26/vr//W99sjv+/36/+UsP7Yr/7e+3rP/zO26/un//+f+sjt+v75fv/3P7Yr/7e+/7/7zO26/un/9+//sjv+/35f/+8O74r//d+3vP/zO+6/fn/9/v9sjv+/35f//fP74r/7f+3vPvzO+6/+n/97z/sjt+v779N7vP7Yr/7+efz/7zO26/vv33s/+sjt+/779N/fP7Yr/7+efz+/zO26/uv338//sjt+/779N7/P7Yr/7++/7+5zO26/vv/7uf+sjt+/77/v7nP7Yr//++37/1zO26/uv/9uf/sjt+/77fv73P7Yr/7++/7+7zO26/vv/7u/+sjt+/77/v7vP7Yr//++37/3zO26/uv/9u//sjt+/77fv7/P74r//9e3vPvzO+6/fv377z7sjv+/379/+8O74r//9e3vP/zO+6/fv377z/sjv+/379/+8P74r//9+v//6zO+6/fv/9/v9sjv+/379+7vP74r//9ev//7zO+6/fv/7v/+sjv+/37/+/vP74r//9e3//3zO+6/fv/9//9sjv+v/7/f+8O74r/7/+/nP/zO+6/+v//9v+sjv+v/7/f7vP74r/7/+/3/7zO+6//v39ry9sjv+//79/qcP74r///+3vK3zO+6/+v397z7sjv+v/79/+8O74r/7/e3vP/zO+6/+v3/7z/sj9efz7fv7/P7Yv/7++/7+5zO27/vv//uf+sj9+377fvzvN7Yv/7++/7+7zO27/vv//u/+sj/+/37d/+8O74v//9e/vPvzO+7fcv3/7z3sj/+/37d/+8P74v//9e/vP/zO+7/fv/7/v+sj/+/379+7vP74v//9ev//7zO+7/fv/7v/+sj/+/37/+fvP74v//9+v//7zj37/9v/3/u+86v+V/79//fPv+nvP/+vb/9zr/5/vv/+9/+86f+/77t//vPv+n//+e7f/fzr/5/vv3+3//86f+//7/u/nPv+n///+vb/9zr/5//v/7+/+86/e+87/u9/Pv+vnP/+v78/zr/75zv/7u//86/e+87/u3/Pv+vnP/+v7//zr/7/uv/+99+86/+v77vf/vPv+v/7++//+5zr/7/vv//3f986/+v77t//vPv+v/7+e//+7zr/7/uv3///+86/+v779+tfNv+v//+e/f/3zr/7/uv3+3//86/+v779/9/Pv+v3//e//30zr/7//v//fv987/+v77vffvP/+v/7++73/7zv/7/uv3+//+87/+v779//vv749//1/fv5+7Oe//f77//79uj3//3++/7+v749//t/v/fv7Oe//f7/7/3/uj3f//++/7+t7493/vv//u/7Oe/9/7/7/37uj3//3/e/fev749//9v3/v37Oe//f/39/77uj3//3/e/7+v749//9f3/u/7Oe//f//9v7/uj3f////f/+u7493////3u/7Oe//9///9v/uj3f///e/7+v7493///3/u/7O+//f/79/59uj///3/e//ev74///9v3/u/7O+//f//9v7/e/tv7+d33+7t3f77uf399/e793+u739f/v3e/tv7+9/3/7t3f77vf3/9/e793+u73df7v/e/tv7+d33/7v3f77uf3/9/+793+u73ff7v/e/tv7+933/7v3f77uf//9/+793++739f/v/e/t/7+933+7v3f7/uf/99/+79/+v73ff7v/e/t//+9/3+3u3f7/vf//9/t79/+/73/f7f7e/t/7+933+3v3f7/uf/99/979/+v73ff7f/e/tv7+d33+/v3f77uf399//793+u739f7//e/tv7+d/3//v3f77uf//t//793+u73/f///e/tv/+d/3+/v3f77vf3/9//79/+u73df7//e/vv7+d/3+/v3/77uf//t//79/++739f7//e/v/7+d/v/9v3/7/uf//7f/79/+/739/+3/e/vv7+d/v+/v3/77uf//r//79/++739/6//e/tv7+d3/+/v3f77uf39///793+u739////e/tv7+9////v3f77vf39v//793++73d////e/tv/+d////v3f7/vf39v//793+/73d////e/v//+d3/+/v3f7/ff//u/t793+/33/v/f7e/t//99/7+3v3f7/ff//+/979/+/33/v7f/e/t//99/7+/v3f7/ff//+//79/+/33/v7//e/t//993/+3v3f7/ff/9//9793+/33d/7//e/t//9d3///v3/7/ff39v//793+u/3d/7//e/tv7/d3///v3f77+f3////793+u/3/////e/tv//d////v3f77u/39t/+793+u7/df/v/e/tv7+f/3/7v3f77u//9t/+793+u7/ff/v/e/tv7+//3/7v3f77v/39t/+793++7/df/v/e/tv/+f/3/7v3f7/u/3997+793+v7/df/v/e/t/7+/33v7v3f7/u//99/+793+/7/df/u/e/t//+f33/7v3f7/u//9t/9793+v7/ff/f/e/v/7+/33+3v3f77u/39t//793+u7/df///e/tv7+f/3+/v3f77u/3/9//793+u7//f7//e/tv7+//3//v3f77v/39t//793++7/dfv//e/tv/+f33//v3f77v/3/t//793++7/9fv//e/tv/+f/3//v3f7/v/39t//793+/7/dfv//e/t//+f33//v3/77u/39t//79/+u7/9X7//e/vv7+f/3+/v3/77u/f/t//79/+u7//f7//e/vv/+f33+/v3/77v/3ft//79/++7/9f7//e/v//+f33+/v3/7/u/3/7f/79/+v7///+3/e/v//+f/v/9v3/77u/3/r//79/+u7///6//e/vv/+f/v+/v3f77u/39v//793+u7/d////e/tv7+f////v3f77u//////793++7/d/7//e/tv/+f3/7/v3f77v/39///793++7/9+///e/tv/+f////v3f7/v/39v//793+/7/d/v//e/t//+f3///v3/7/v/39v//793+/3//vvf/e/t//9/u7+/v3f7/f/v7+//79/+/3/7u7//e/v//9f/v7vv3f7/f///v/t793+/3////f7e/v//9///+3u3f7/f//9/+9793+/3///vf/e/v/7///5+3v3/7////fu/9793+////f7f7e/t/////3/3u3/7/////t/t79/+v//9/+3/e/v/7///v/9v3/7///3/7f/793/u7/df79/e/9v7+f33+/v3f/7u/3993/793/u7/df///e/9v7+f/3e/v3f/7u/3/t//793/u7/9f3//e/9v7+f/3f/v3f/7u/3/9//793/u7//f79/e/9v7+//3+/v3f/7u///d//793/u7//f/9/e/9v7+//3//v3f/7v/3/d//793/+7/9f/9/e/9v/+f/3//v3//9/+/9n3/79/f/v/f/5//e//3/7/3f7/v3//9/+/933/79/f/v/f/9//e/937//2/+7t3f/9+/v9//e79/fv//b/7v3e//37//2//7t3f/9+/v9v/+793fv//b//v/e//37//2/+7v3//9+/v9//+793//////7f7e/9///////3u3///////v/t793fv//b/79/e/937//2/+/v3f/9+/v9/3/793fv//b////e//37//2/e/v3//9+/v9v//79/fv//b//9/e//37//2///v/v/3u/39v//7/7/t7/f/7//+/+f/+f3/+/v/v/3v//9v//B" "OOAYoU7IB2ADmRGMlKoMSglygJJBGTCIikNmEYDMYGLgWygpYAshCKzCoJJwSHArqgSBDlKFSmQADlZIJwGYwMmArkBTBDmUFUKDgZKgyWCCpUbJB2IDmhColGILSgVwgpcAshBSTMUGBxRIykkCYoM7IB2ADmxEYlMYKYwkqgSJBGrRECltlEYDFQLHAbkAzsAaSCs0BwqJwUYQcghSlCJjTECltjBwGJwMZwYMAWNBmiCKVDkMoBGK2OYwMmArgBTpCKzEYpMYSSgp8GkIZ7oAqhCKTGMmFQVTgpwgRZAMDegkJNFGMDJwKUQVOA2oAqpCKjCoMJwYFSjEETlQIRymSCshEYlMYKKgawgxsAqaCMlBwMYoMZQsQLUIN7oA6ADmxColMYKYwkagUpAKbtQh0sjCoDMYGLgWygpgBTqBSlCos+CKm0UKgOagcIB2gCqxCoKJwUFRTSipQENSIM2fBFTaKFQHNQOkAbQB1YBUlEYqioJJxUIiGJEGL1EBltjBwFJwKZwUMAONBWiCqUDkMVTEU2OGAXkArkBTxA40EYJKoSNQycNiIZTZAcpCqiBwGKoMHAnMAWFDjZCkVFELRQZwGRkspMAuUBVxAYDFUmDgTGArihxMByqCilIoMmTEUzOGAPkAbkBzwA4yEYFKoKNQacODgZqgBzoCqCDkmJwSLgqgORQN7YA8QCsRGMDDgLTgVogq0ApR6EB1sjBwDJwGZwMMAuMBWhCqSDkGqzAwmOSgNogakBzYCsSFUJRQNkQquORQN7YA8QCsRGMDDgLTgVogq0ApB7MAmpCGMjKoKMQamALtAqS7EB1sjBwDJwGZwMMAuMBWhCqSDkGuTEUzOGAPkAbkBzwA4yEYFKoKNQa8ORQN7YA8QCsRGMDDgLTgVogq0ApB8EB1sjBwDJwGZwMMAuMBWhCqSDkGxzAwmOSgNogakBzYCsSFUJRQNkQqKPUIZ7gBzYB0CGMlGINLgmygJpAqy8MAspjEYDKoGZwMmArUBVSEUDJkq0DDiFWSgNogacAcRCsyBwpKoSYwkygRZAMTEUDJkq1DRi1YGAPYgcMB2YBUDGMJFQZjgaSh0kCpCMO0IIOQpRsnBgNdkAbQB1IDmxEYlKoSigaIhU9eYQswSCsBFUjDgLSgVOAOVBVCDmUGMKDgZigaIhUFfUAdoCDmBGMFGINUQZqgKhBTaBU1BwMYYYxQxkMAeIB2oCqBGMDDgLTgVYg0QBlZEUz8ZAYTHJwGUQNygZMBWpCqkIoGSIV1HGELskAbQB14A4iEYlDgTVQlwgJlBjyAYmIoGSIV3nIomdMAeIB2IDmhBwlJwKUQVag0gfGAzUBDmRFUFGINTglWAVpfiga2xA4hEYjMYGGAXmArQBVpBSD/JCqZHDgHSgNygZYAcZCsCFUlGIN+nIomdMAeIB2IDmhBwlJwKUQVag0Agiga2xA4hEYjMYGGAXmArQBVpBSDBaAYTHJwGUQNygZMBWpCqkIoGSIVHIMcCdkAbUB1gCqCDkmJwSLgqMAmlgkQq2xA4BFUjKoKNQaMAOVBVyAYmCSCpaHDgHUQNqgq0ApxA4UFUJDgZMIMUGkMAuQBVJDmyBwpKoSGAzEB1ADjhES1DCFFTLDgHTgNMAuIBWpBSzEYGMYMTglkATlBjSEUDFiByhJDgHTgNMAuIBWpCqCGMFGINZwYGB1gZA8YB0hEYDDgLSgVygxsAaaCsEGMJDgZigaQhUthiga2xA4hEYjMYGGAXmArQBVpBSDHaAMTFMYGVQVYg0MBWaBUlHKCqZHDgHSgNygZYAcZCsCFUlGINgoIomdMAeIB2IDmhBwlJwKUQVag0Iiiga2xA4hEYjDgLTgVkALtAqyAYWJiCJTLDgHSgNOAusAaRCsCFUlMYKLgmygJpAqSEUTKKCqZHDgHSgNOAuMBWRCs0CoKDgZtoIomdMAeIB24A4yEYFJwSLgqMAmNjIhy0zA4xBwjGIHSgNkArkBTxAYDGMmDgTYwkagUlBjSEUFMUMioK0ISMMVNAeYA8wA4hBwDFQHNQOmAbUB14A4yEYFDgNLgaMAOVBVyAYVDkKSINjgqihhVEVZIs0NiEDTVDgHGAPMAeYA8QB0RDkjJwGVQNOAuMBWxAYzCoGDgTVQlMAW1ApiESzIoqYYYFRVGCLtkGAzUBDmRFUFGINTglWAVJliga2xA4hEYjMYGGAXmArQBVpBSDVaAMTFMYGVQVYg0MBWaBUlVKCqZHDgHSgNygZYAcZCsCFUlGINYpIomdMAeIB2IDmhBwlJwKUQVag0oliga2xA4hEYjMYGGAXmArQBVpBSDXKCqZHDgHSgNygZYAcZCsCFUlGINepIomdMAeIB24A4yEYFJwSLgqMAmFmoQyWTCsRFUDMYGGAXWAtIBWhCqSGMlDgTKgmGB1EDHiESlYiCJbNJwGVQNwgZYAcZB0iEYFKoKZwUOAOpAaaEUTMcISIVkJFQHmMAeUB1ADmBFUmDgTSglUAVVCpiCi2kBwDJwGVQNwgZYAcZCsCDkGKoMjgaSTMQcEpAaJDmCDkGFQTKgqyghlBxCFSGrBwDDgHMQOmAbkBzwA4yColJwKYwUYg0wApBDGjCoJDgVLgqqgihBDbEUTGELUIZIxiKiKtmSA8Q0A4RDkDJwGYwMWAtIBWJDmSDkmFQTHArUAVJBmaCMGGErUIZJxiIiKxmMAe0yA4BDkjKoGLgWagsgBTxA40CoJY4QlQqShk5mMAe0yA4BDkjKoGLgWagsgBTxA40CoJY4QlQqShkBnUAtgSCsBFUjMYGHAXkArcAcqCKlBwMRQNkQquTRQN7YA8QCsRGMDDgLTgVogq0ApBPNAmpCGMjKoKMQamALtAqSPFB1sjBwDJwGZwMMAuMBWhCqSDkG+UEUzOGAPkAbkBzwA4yEYFKoKNQa8TRQN7YA8QCsRGMDDgLTgVogq0ApBQFB1sjBwDJwGZwMMAuMBWhCqSDkGBVEUzOGAPkAbcAcZCsiEYpFQVGAzKUKgWEZA8oCqBGMDDgTSglUAVVBlqESllBwjJwGUQNMAuIBWpCqiEYJFQVVQpagkJCqxQhiipmBwjKoGYwMogqMBmBDGzBwJJwSKgqmATFDHiESFGELElCoFUSgNogakBz4A4iEYlDgTVQpMAmJCqhES1jKCqZHDgHSgNOAuMBWRCs0CoKDgZVKMcCdkAbUB1gCqCDkmJwSLgqMAmdpoQyUyA4RFUDFQLYwUag0cAcSB0UMcISIVYKKkMlMAeUB1QB0CGMlGINHAnUANFDHiESlnKCqZHDgHSgNOAuMBWRCs0CoKDgZlqIomdMAeIB24A4yEYFJwSLgqMAmdqkQ4GyA4hCojJwKGAbGB1MCqiIqSYcIZVEUzOGAPkAbkBzwA4yEYFKoKNQaoVDgZqgBzoCqCDkmJwSLgqsVRQN7YA8QCsRGMDDgLTgVogq0ApBXFB1sjBwDJwGZwMMAuMBWhCqSDkGdVEUzOGAPkAbcAcZCsiEYpFQVGAzKWRQN7YA8QCsxBwlJwKSglWAVZAMbZFB1sjBwDJwGHAXmArIBWaBUlBws4lCoFRGAPqgagBzwA4kEYJFQVVQpKhUJKB2oCqBFUDMYGYwMMAu0ApxA4kEYJFQVVQpyghBDHZEUTMcISIVYQ0qXDgZqgBzoCqCDkmJwSLgqsXDgZqgBzoCqCDkmJwSLgqwXFAX6oA6IDmRFUFGINLgmkALdAMbfVAcpjCojMYGVQVYg0sAaSCs0BwsOWQc0SYwMUAtsAaCGO0EINMIOpQyQiloAi7jNA4JmBwFFQLHAbmAzYAcaB0kBwKJwUZQcygYhCJDKKWIjBwTHFQLSgZWANNBmyAYGKksooYkMUUMhUAtMBmRB0kEYqDgZZQcygYhCJTmBDjJGDkDKoGZwMmArcAsxA40CoKSIVpQaShUhBRjIqiNDGDTRFQHNQOmAbQB1wA4iEYFDgNNQaOAORBVyAY1CoqMYYjgaIhUREVZIs0ODGDTRFQHNQOmAbQB1wA4iEYFDgNNQaOAORBVyAY1CoqMYYjgaIhUREVZIs0PDGDTRFQHNQOmAbQB1wA4iEYFDgNNQaOAORBVyAY1CoqMYYjgaIhUREVZIs0QbAkbLDgHUQNMAuMBWaBUFMckKIOjgamAZRENRIcUSmj///v//77kIpZhBzgCqyBwGMYMTglMAWtAqqBSlQY0kYoERhRy6fz/3//9/GDFNLMYGHAXwgp0Ap5A40EYpKoSKgqEBlGDDlESMS2+/7V//fv/KgmpZA8YCsBFUjFQTYwkWAVdAcUB04EYxMYiUQJFBViCJOJ7+/7/9u8/fMUUoMAeUB1QB0CGMlGINHAHVANWCpEGGKKk0au9/vfX/+f/jgo1yA4BDkjDgTUQlMAWdAcMDmIDkYUIlChlCjDWzt//97+397fIMqWGAPogacAsxA44BwyFQlwwRKhUWBRFDiTSsEau9/vf3/+f/DhR1yA4BFUjDgNGAHPAWuAqEGOSJkyKIqYQcSilQzd//effv3/vIKsYGAPkAbkBzwAYlBwxDglNQKhhDNCqcCkMGErkYR0c3/v3/37t/LhwqlBwDGIHHAXkArYAs5A4YGMRFQpoQKJiqEGHsm7+/9+/ev/fRUYxMAeIB2IDmhBwKDgjHALbgUCDHaEU5EIZMIWJxi052//+d97/9HFVBLDgHVQNMA2cAc0AYpCoyYYMkQKpgomELZIMqO3+/3v7f3v/wYYKqA6oByxEYDKoGGAXkArYAspBSzBwJKoSGArWAVlBDbEUDJkKioKDhl252//+d/7/9HGDTRFQHNQOmAbQB1wA4iEYFDgNNQaOAORBVyAY1CoqMYYjgaIhUREVZIs0O39/7999e//wYYKqA6oByxEYDKoGGAXkArYAspBSzBwJKoSGArWAVlBDbEUDJkKioKDhl25u/fv/v3b/HFVCLDgHVQNMAWdAc0AYJDkyYYUigKlAJnELqIKsO39/79/9e//wYYKqA6oByxEYDKoGGAXkArYAspBSzBwJKoSGArWAVlBDbEUDJkKioKDhl65c8/7993ffnELUHGINKgqOAmpAqsBSJFUUJww9c9v523/d/fjhDqjEYlKoSGAzkALWBVUBUaDkYeu9/vfX/+f/RRVwyA4RFUDDgNHAHNAWqAqMGGDJkSKIqJxSGCjyzt//97+397PMcEWGAPUAdcAcyA44EYRDglxwoEBFnETqIqYDEaeu9/vf3/+f/JyCZ1A4RDkDFQLVQlmATpAa0AYpEYyMYoNQijhRNBSDJmiCIuioiMQYBjDGGLEFCLUE5BxRjKgWkATdAMbB04EYSFQpUQRzghGDjSCkWSMlFQcgxBBjFmChNKisg4Ieu7/37779+/hRTwyA4BDkjDgLGAHrgKaAsMGGDJk0kYKDhFXAxyzd//e/fv3+PKqEWGAPqgaYAs6A4oBwSGIlxwoEBVKBSOJWURUYeu7/37/79+/FSDJUCMzCoJDgZLgGnATyAJlCKaMMGKIaJxkagwBGHEMWYKE6oIqESjUOAeMB2QCMzEYmFQTKgmUAVdAM7A4oCoxFQjTgJlATqAKlCK6EY4YYMwwYogoVBRbEUpEIVkYSJxkagwxAhDMOIYcQwYhhxCThQnChOKiKUEVCpRESjEEHG"
#print axioms excluded_3
checkRoot "lOr4OGKmmV/92zKujhilZ7/u1si7YoYb2//bPr4OGKe+9392zKujhinf/9v9si7Yo453/3bPr4OGKe+9//2zKujhivf/fv9si7Yo473//bPr4pZ1f+9392zKeaW9nf/dv/sinmV/73f3bPr4pZ1/+939+zKeaW9vf/N//sinmV/71+z/Pr4lZ7v+F37WzKeZ2+vf/9u/siXmt/73ftvOr4tR/t+V//1zKeb2/rf1/v9si3m9/53f/bPr4tZ/f+93/+zKeb2/nf//v9si3G9371+ZjOr4tR/9e9/30zKeb0fvX7/N/si3G9373+9nOr4tZ//+9X2qzKeb2/vf/9v9si3m9/73f/7Pr4tZ//+tf2qzKeb2/vf//v9si3m9/73+/7Pr4nf/9etPNrzK+53fvX/Tz6sif+9371++8Pr4nf/9e9vP/zK+53fvf/fv9sif+9373//bPr4nf/9+t/9+zK+53fvf7/v/sif+9371+3/Pr4nf/9et///zK+53/vf/Rz6sif+9/73f3bPr4nf//+93/2zK+53/vX7Tz6sif+9/71/0sOr4nf//+9/92zK+53/vf//v9si/+9371+0sOr4vf/9e9PNrzK+73fvX/ry9si/+9371++8Pr4vf/9e9vP/zK+73fvf/fv9si/+9373//bPr4vf/9+t/9+zK+73fvf7/v/si/+9371+z/Pr4vf/9et/+/zK+73fvX7f//si/+9371+//Pr4vX//+tPNrzK+71+vX7fM1si/e9/71/fTPr4vf//+9/92zK+73/vf//v9sj1m/76/u7vP7Yt5/u+/7+7zOeb+9r//9v+sj3m//6/f/rP74t53v+/3/2zOeb+/r//9v9sj3mf/6/f/7P74t5/v+/3/+zOeb+9r//t/+sj3m//6/f7vP74t53v+v/+7zOeb+/r/7v/+sj1m/779N7vP7Yt5/++v7+7zOWb+vv//u/+sj3mf/7/f/rP74t5//+/3/6zOeb+/v//lt7sj3mf/7/f/7P74t5//+/3/+zOeb+9v//t/+sj3m//7/f7vP74t53/ev/+7zOeb+9v/7v/+sj3m//79+7vP74t5//+v/+7zO249Nr/7Sx+sjNefz6/vVfP7Yj33s+vb1/zO249Nv/7+9+sjPef/7fce8M74j33/+/nH/zO26/vr//W99sjv+/36/+UsP7Yr/7e+3rP/zO26/un//+f+sjt+v75fv/3P7Yr/7e+/7/7zO26/un/9+//sjv+/35f/+8O74r//d+3vP/zO+6/fn/9/v9sjv+/35f//fP74r/7f+3vPvzO+6/+n/97z/sjt+v779N7vP7Yr/7+efz/7zO26/vv33s/+sjt+/779N/fP7Yr/7+efz+/zO26/uv338//sjt+/779N7/P7Yr/7++/7+5zO26/vv/7uf+sjt+/77/v7nP7Yr//++37/1zO26/uv/9uf/sjt+/77fv73P7Yr/7++/7+7zO26/vv/7u/+sjt+/77/v7vP7Yr//++37/3zO26/uv/9u//sjt+/77fv7/P74r//9e3vPvzO+6/fv377z7sjv+/379/+8O74r//9e3vP/zO+6/fv377z/sjv+/379/+8P74r//9+v//6zO+6/fv/9/v9sjv+/379+7vP74r//9ev//7zO+6/fv/7v/+sjv+/37/+/vP74r//9e3//3zO+6/fv/9//9sjv+v/7/f+8O74r/7/+/nP/zO+6/+v//9v+sjv+v/7/f7vP74r/7/+/3/7zO+6//v39ry9sjv+//79/qcP74r///+3vK3zO+6/+v397z7sjv+v/79/+8O74r/7/e3vP/zO+6/+v3/7z/sj9efz7fv7/P7Yv/7++/7+5zO27/vv//uf+sj9+377fvzvN7Yv/7++/7+7zO27/vv//u/+sj/+/37d/+8O74v//9e/vPvzO+7fcv3/7z3sj/+/37d/+8P74v//9e/vP/zO+7/fv/7/v+sj/+/379+7vP74v//9ev//7zO+7/fv/7v/+sj/+/37/+fvP74v//9+v//7zj37/9v/3/u+86v+V/79//fPv+nvP/+vb/9zr/5/vv/+9/+86f+/77t//vPv+n//+e7f/fzr/5/vv3+3//86f+//7/u/nPv+n///+vb/9zr/5//v/7+/+86/e+87/u9/Pv+vnP/+v78/zr/75zv/7u//86/e+87/u3/Pv+vnP/+v7//zr/7/uv/+99+86/+v77vf/vPv+v/7++//+5zr/7/vv//3f986/+v77t//vPv+v/7+e//+7zr/7/uv3///+86/+v779+tfNv+v//+e/f/3zr/7/uv3+3//86/+v779/9/Pv+v3//e//30zr/7//v//fv987/+v77vffvP/+v/7++73/7zv/7/uv3+//+87/+v779//vv749//1/fv5+7Oe//f77//79uj3//3++/7+v749//t/v/fv7Oe//f7/7/3/uj3f//++/7+t7493/vv//u/7Oe/9/7/7/37uj3//3/e/fev749//9v3/v37Oe//f/39/77uj3//3/e/7+v749//9f3/u/7Oe//f//9v7/uj3f////f/+u7493////3u/7Oe//9///9v/uj3f///e/7+v7493///3/u/7O+//f/79/59uj///3/e//ev74///9v3/u/7O+//f//9v7/e/tv7+d33+7t3f77uf399/e793+u739f/v3e/tv7+9/3/7t3f77vf3/9/e793+u73df7v/e/tv7+d33/7v3f77uf3/9/+793+u73ff7v/e/tv7+933/7v3f77uf//9/+793++739f/v/e/t/7+933+7v3f7/uf/99/+79/+v73ff7v/e/t//+9/3+3u3f7/vf//9/t79/+/73/f7f7e/t/7+933+3v3f7/uf/99/979/+v73ff7f/e/tv7+d33+/v3f77uf399//793+u739f7//e/tv7+d/3//v3f77uf//t//793+u73/f///e/tv/+d/3+/v3f77vf3/9//79/+u73df7//e/vv7+d/3+/v3/77uf//t//79/++739f7//e/v/7+d/v/9v3/7/uf//7f/79/+/739/+3/e/vv7+d/v+/v3/77uf//r//79/++739/6//e/tv7+d3/+/v3f77uf39///793+u739////e/tv7+9////v3f77vf39v//793++73d////e/tv/+d////v3f7/vf39v//793+/73d////e/v//+d3/+/v3f7/ff//u/t793+/33/v/f7e/t//99/7+3v3f7/ff//+/979/+/33/v7f/e/t//99/7+/v3f7/ff//+//79/+/33/v7//e/t//993/+3v3f7/ff/9//9793+/33d/7//e/t//9d3///v3/7/ff39v//793+u/3d/7//e/tv7/d3///v3f77+f3////793+u/3/////e/tv//d////v3f77u/39t/+793+u7/df/v/e/tv7+f/3/7v3f77u//9t/+793+u7/ff/v/e/tv7+//3/7v3f77v/39t/+793++7/df/v/e/tv/+f/3/7v3f7/u/3997+793+v7/df/v/e/t/7+/33v7v3f7/u//99/+793+/7/df/u/e/t//+f33/7v3f7/u//9t/9793+v7/ff/f/e/v/7+/33+3v3f77u/39t//793+u7/df///e/tv7+f/3+/v3f77u/3/9//793+u7//f7//e/tv7+//3//v3f77v/39t//793++7/dfv//e/tv/+f33//v3f77v/3/t//793++7/9fv//e/tv/+f/3//v3f7/v/39t//793+/7/dfv//e/t//+f33//v3/77u/39t//79/+u7/9X7//e/vv7+f/3+/v3/77u/f/t//79/+u7//f7//e/vv/+f33+/v3/77v/3ft//79/++7/9f7//e/v//+f33+/v3/7/u/3/7f/79/+v7///+3/e/v//+f/v/9v3/77u/3/r//79/+u7///6//e/vv/+f/v+/v3f77u/39v//793+u7/d////e/tv7+f////v3f77u//////793++7/d/7//e/tv/+f3/7/v3f77v/39///793++7/9+///e/tv/+f////v3f7/v/39v//793+/7/d/v//e/t//+f3///v3/7/v/39v//793+/3//vvf/e/t//9/u7+/v3f7/f/v7+//79/+/3/7u7//e/v//9f/v7vv3f7/f///v/t793+/3////f7e/v//9///+3u3f7/f//9/+9793+/3///vf/e/v/7///5+3v3/7////fu/9793+////f7f7e/t/////3/3u3/7/////t/t79/+v//9/+3/e/v/7///v/9v3/7///3/7f/793/u7/df79/e/9v7+f33+/v3f/7u/3993/793/u7/df///e/9v7+f/3e/v3f/7u/3/t//793/u7/9f3//e/9v7+f/3f/v3f/7u/3/9//793/u7//f79/e/9v7+//3+/v3f/7u///d//793/u7//f/9/e/9v7+//3//v3f/7v/3/d//793/+7/9f/9/e/9v/+f/3//v3//9/+/9n3/79/f/v/f/5//e//3/7/3f7/v3//9/+/933/79/f/v/f/9//e/937//2/+7t3f/9+/v9//e79/fv//b/7v3e//37//2//7t3f/9+/v9v/+793fv//b//v/e//37//2/+7v3//9+/v9//+793//////7f7e/9///////3u3///////v/t793fv//b/79/e/937//2/+/v3f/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"
#print axioms rootProof
checkStep "RAW4oBACCIAgIAuAoCgCEaHAgfAmJ4PC/E0j4HRRiSG9OuZsbIFgnDuYggCSXANMsJJQyug3AKEUkIeQNk6bPAAQBCtDsRAAAkVwfEbcAgaLxPmgEsYpRihrEvCEqw3AzUuFE94pQJjeH3M2QsbIBQKAHA8cQqA3Ig9C21pA2YhIBvCcHQ2AhKM/w3CXVkVxkIkGp30tmnErCKFcJIDgBAiA4CgQAA8DQWB/RsxBU0R6AtrcAjEFUMJawoneEzDGkUBxJDjKsXqvQJjeH3M2NkAIFgDAeO4iBEUQAG96IThEEbFKRceIIh4BDFqvNb4BA"
checkStep "SAcYRFAO85OgsBuXY6hCJORACVY+hvFkALfxUkSBXCEAQFA/FgyMbSS8dB5QysBAcvQUBnIAA1JkIxiPAmHIbisCqyoHh/I240Xo3xNj1F7GSAkCwBApCcjYsQQgMBrCKFcJIDgAAiA4Cg/C4HgZCDHSB4AgnD2O4iBwcBWgZATJi6HJFMDwehhCRCeF4OgMImeogGCD43hOH+FRQhhClIqiorBMXwAG5a8VDH0kA7hRJibBJFaPYGACKY5oimlIGKcKIs2shHA"
checkStep "VAa4wCAKZ4AgWAWMY7gSDSJASF4GhbCUMJcxwiCAZAEBQFAhAgtJbVmPFFogwDAAUaQHBpEAAFDsgwtFtDsRAAA1WifMBJYxSjEDXJeFIUhvBmpcLI6xThbGbI2NkCwiBpCg9CK9Q3GkPCnZmGkZ5dy4iHCXJiE8KwdAhD854UQQgMBrCKFcJoAQGADAEBQIAYWgDN2sYolCZ9N6ekpwmitCzGeAA"
checkStep "WAa4wCAKZoFgnDWM4ihUIAIVgbCWQQuCPEudMsIIQmgVBXCKAIAgIAuAIEg/CQvA9VMW7Xw8pNFFEmN8AAAlG0RQKBAQxALIcbBwiEAo2S8jJIBLWakY4KxrAhK8NwMlbBRPeKczYDxuhEApAsYQqAYvgSPCGR3GkPCnZmGkZ5dy4iHCXJiE8KwdAhD854UQQgMBrCKFcJoAQGADAEBQIAYWgDN2sYolCZ9N6ekpwmitCzGeAA"
checkStep "ZAa4kCA6d4AgiWaBIpgnDuT4ih5ACGYbg+SgFAckIPxVCZDEqw3iGDlCEAwFA/FIzgNKYBwdgbH5JqhMbAAFtkUwdCdNMHQwAHCsNQfJAYfBAAqtE/YCSwilGJGuS8KQoCfDMT5WQ0jnC3M2QsbIFgFDSFA7FEMiuNIfEOzMNIzy7kxFPEuSEJ4Vg7ACH4zxpggAZCWFUK4SQGARAcBAgFA6rYvArRsEg1Cko4YSPC7l6LEsISwrA3B8NAmF4Qj8RZX6ekpwMlbBrL2QsbwBAPHcxAWAYvAtCkZQ/i+CDFiE8KwdAGGAzCcoRDssLdPyUYTRWC2oITRWihCzGeAA"
checkStep "agGWAPAiEIIgAAGA4OgKAAQzBKCosgRFELQfgPCZFcnQXDHdk059QvjbGrL2QkAIFgFD2O4ihUIkMQnAJT8rbLgWBiFQfAA9mUW7CyyFFCk56QywoyQbgspQnEXVkVxkI6NlvYKi5AmB8LIs2DAAEJQQARAcHwRLbK0RxlKZVAQ+G/V6bUFJ0h7EO6kdZdxGidDOA45gLGwvD5b8LihB6XoVQJi+GVRCd4OBMXQnADYsdhWBCsUiovRzx5AZXCrB"
checkStep "dAa4wCAKZ4AgWAWMY7gSDSJASF4GhbCUMJcxwiCAZAEBQFAhAgtJbVmPFFogwDAAUaQHBpEAAFDsgwtFtDsRAAA1WifMBJYxSjEDXJeFIUhvBmpcLI6xThbGbI2NkCwiBpCg9CK9Q3GkPCnZmGkZ5dy4iHCXJiE8KwdAhD854UQQgMBrCKFcJoAQGADAEBQIAYWgDN2sYolCZ9N6ekpwmitCzGeAA"
checkStep "fAa4wCAKZoFgnDWM4ihUIAIVgbCWQQuCPEudMsIIQmgVBXCKAIAgIAuAIEg/CQvA9VMW7Xw8pNFFEmN8AAAlG0RQKBAQxALIcbBwiEAo2S8jJIBLWakY4KxrAhK8NwMlbBRPeKczYDxuhEApAsYQqAYvgSPCGR3GkPCnZmGkZ5dy4iHCXJiE8KwdAhD854UQQgMBrCKFcJoAQGADAEBQIAYWgDN2sYolCZ9N6ekpwmitCzGeAA"
checkStep "gAa4wCAKZ4AgWAWMY7gSDSJASF4GhbCUMJcxwiCAZAEBQFAhAgtJbVmPFFogwDAAUaQHBpEAAFDsgwtFALSAgaLxPmgEsYpRihrEvCEqw3AzUuFE94pwNjNE7GSAkCwiBpCg9CK9IYEdbQ+IcmZaQml3JjLeIclISwrA3BEOwnjTBBByEsKoUwlgCAZAMAQEAhAgZBO0YzihWKk13o7RmCbK2KMb4BA"
checkStep "kgGNgOASAIIgAAOAICgLAqAIEAoUh4AevIAi+KkMg6H2HZGQBhFAajIJgtB0HQHAdBWHkiISwrA3BA1FUEQYCHCsNgRH6DcBRXAzAsQwzRUuQ0RadQjvaJ9jSHspogwgkvIVQcyQbEOCIMg5AmB8eQwAHCY0h+AXQ0FwcAzAwNkOJvHWHMbAAJAEEQAAHAMAQEAXAUBQwDfAMGw3DLTEIgeBKVgOHHyeM0ZwdAOCoeAfNeM0ZwhAQfAdOA/EeX19ITxwhODJFaPslQXAzA4rhkW6kASXIhW0A+JYwS0ghCrQ2ToRCnekDJawpgHD"
checkStep "ngGOg+ApZ1f/95/ZjPAtwenmV/93v/nNOR0Ar/6Xc+w5drrZYIas+CCIAgBAiA4CgKACBA8HwPA/LMTwfDNHsiwiCLSMHwMAGG4ng5BKwIbiMD6XYjiUPKKByUoNiYBaCIjhAIKsghMaUguESJ4/PA//DI+yfpgFdTOrlNoIxWgaIJASB4AgWAQvANBUqQcALAE+QnCvXEARfFFWcywwD7T8bCMMANX0PRHIgGAKOIih2F0dB//FYASXi7OJdmCUDwHAVBMg5wSShtE7K2L0VYnQtB1P0FwMg1BRCeF4OgsBgkBqLYJgYBMXQfg+E6CYOgZAWIoIj9JUugUPKKNFpHhPA+mUDZQyXkKIOZY4BDD0JQXAzAaQoVglAMXQfg+E6CYOgZA4BRVgtANImN8AAABBEAwAARAcBQFAhAUaQHBpEALKsIhFA6Ug1IOZg6T9Fiv8XKYR3EPS8Nw+EmFcL4zQCgUAOAANBUqQAE2noPg9CK9YpjTPyh4Nw0guKRCeF4OgsBgDCSHYTBQwJbXMcyCt9DhYSK0eYLhZAZJGk8FpCiTGGeADD0JQyEdBMDgGAaXo7yYCYWg0M+a4AjGYRH6ekpwmisE7EqNoVgYBg5CW9I4E1AUkx+E9LcG6TQfhkCtH2SYOgZAsRRmisExTmNA"
checkStep "qgGmMsApZ1fv95/9zPAtwenmV/92v/3PPR0ArvgAGkIAgBAiA4CgKACB4khhHA/B8DQZBjK8vwMB/N0cwSAxCoPgOAyKYXjqMGyoRhaKKOpXDzBsnQwA9LsRRqHf1AlJYfjiR8/Hg//BEsobyZtsBjP2CUDpIRCgUAOAoFAEHQSABQ0Xx2A6DoDguArDSREJ4Vg7AcEQYAzBMD49ggBOEwwAdC0FwMgoAiFQfAdA0FwcAcDpTy7h1BXQmN8Agg2o/6Pw38/ygR0Y9bj+7/Ofz3PDGRj1f9LOf48+13MYosS/1v4+vz7X9zghyK9FEwgEBAMAQEAXAUBQIAnMM8A4PgfAKLYUh/FmJ4vhmDWCIWA0EQSArIsoQAEFWoYkDB0oQOE6XMm4GQ8huJRCeF4OgsBek4bA4IA64IRm0a2c5+hPOoRCcgB9L+/Dwxp3VdPyUYThOJ2u4jCFT+/HwNgkCtH++kVY+waiAHOEYFhFFMHQjC9agbKhNSDNm4YS8hEApAcAQLAoXgmAKVIOgkAyY49iAI6rowiDB2GAGGgmOe6Y6oGa6noDEKEAtFYHi//Cc3JpzUgaA+AoKgOHGwQCs//DcDIpwWidF7F6KsTo2glAqfIRDdBsmROE4mSYj0QjJOmEfISwrA3BkNAcEQYAdckITaNzB0IBoDkjmGbEdIxSXhdC1GsEg7T+qJHiWP6s4+m4VeD0Z4Yy8h1EBOEMwhAbDADD0JQTHTH1FQhAe8ZtmGFmv4BmFZ+HZPxNgxEdF2JUbQrALBELAs6RbN4BhPQE+xHF7QW0k0ZKQNAfA05wAG6X4MkGfLa6LkUo9wWCdBMHg1M61A3UCbkGaMxxk4DzGeAA"
checkStep "wQDWQeBvX7Tz65/ZLPIkdX+e9PNrn/ndLRNfmw73+0se+f2tEl+LCvf/Rz65/bDigo9S/+9PNrn/n9PhZ/UgEAiE4Ag7AAcWQoChD0hQLC3E8tQcDIZg6CKCYlgiFKKInBIvj5Vak1YYhQ8lGN2nIT1/kBJfRcywwDtRMxgASY6g8TvIWJIlgiCNEUkx+EU8w0B5neRsSQKBFFoZxhlGClCuEUAIDgAAGAICgLAqAIEg/Cg6CQDARMAAwApbKBU6HFSZbSviFCpDKX09ITh8N+2otgQMGcMs4exoneETBqB4DgqA+mInBmFINjvGOwIT1/kuH6kIfjiCg8OmXpRWjhFCxXa0oIj9Jsp6wyUkBJfRqg4khhHajANAUcQEDPI0uQUB5MgZBO0INjbIe9QAJxeclxgDQHB5U8rReHPyIMA//B4/fA5YoTg//Ckjh+A//Hw/fCyxEfpRTDhQKlL6ekpQnEfb0WQRGGdYEj8b7MmiMFoGgPAqCgZBSz4rhDMuhoIjOCKKwcBLtE5LHzhluH6kACIRaBdAMdQ1BJC1RAUQyao8EHl2F8GQECtZ2ZsOI+yfpGNKyYfCFPMdYdgOCKKQzCLtEJzbghFHWmN8AAAJAEJwBAxXUkx+EAQqAhKEOQHC3IAFPMdQ+J3WM7xGERFUnYswKhSDDQ0RQRBFDoZxtgPDBByEsKoUwlgCAZAEAwAARAcBQFAhA8XAcQQIGochPQ6g4t2WhpA1A8Bw3EiKInhpDSH4AmBKPM+TMI5LSFEnMgGAKO4BhyF+AJqAdAM5brwwhpA1A8BAmF4QjbI6IQHADt+T0Vp7RmCbKgpDm9YDyfiSDDQkSgOAKgoshoCECShghDPM2KMb4BA"
checkStep "1gGNgOASAIIgAAOAICgLAqAIEAoUh3L6rowChBUPwMgCCCGYbgFACfQfAdA0FYdQUiIBvCcHgnFOCIMg5AmB8eQwAHCsNgoFGGoTguAmBEFQsA6DoDglOWz4riqA6CYOgABM2A2qQ/BjU86JPRUg5TbKKIcY5CysBAkAQQABAcAwAABP8BwYAfPsMRgAPCoXgSFozxhsHDdGcHgoF6EoLw4AQnD81wzljElB6MkUo9wWCdBMDgwNDFGHA"
checkStep "2gGNgOASAIIgAAOAICgLAqAIEAoUh3L6rowChBUPwMgCCCGYbgFACfQfAdA0FYdQUiIBvCcHgnFOCIMg5AmB8eQwAHCsNgRH6DcBRXAzBMDAQHEHjQBF1rcv6ewFk3DBPC58VZKQNAfAUFQgAPCE5g1I1SOsMbAAJAEEQAAHAMAQwDfAMGw3DLTEIwjAQnD81wzljElB6MkUo9wWCdBwChxNjDeMA"
checkStep "7gGHIeApZ1fv97/ZjXAtweLIgAAGAICgLAqAIEAwfA/AUWQSCjK8vwMB/N0cwSAxCoPgOAyKYXjqMGyoRhaKKOpXDzBsnQwAZG0vwGFpe8VDUHwdBfSg//AEf5vUwiuJn1yGM+YLQNkiEJASB4AgWAIJgPJyYoviCL2GQfAdA0FYdQUiIBuDIbAPLcEQYAzBMD49gtBEtwwAdC0FwMgoAaFYJA9B0BQNFdBMHA6gQSJ73Gf8eYKQNAfAUFgwN1Q2CcPY2wDAAEEQAARA0SQdADCA+BosgkEmJYJAcEwHnyAzHWT4QgVEWUQji4DjJSAkCwBAtAgmASC4TiAIOEADD0BqvRXhdCWCo+hENkDJ+wxkIBvCcHQ2AwzChBUPQHHzB0IBGGoDUfjuC7E0KwSADhoRj9Jyho1jOLuv5NwjhjJzHWTE4QwAHCsNA0JQyENd80RJGNa0FQhA7ToRh5LegZRm9ERHeM0VYnQtBtCsEQsAgHEODtoxHAdOMgpvQSh2DbJMHg1M61gNG5W6LcMJ+wshHA"
checkStep "8gGHIeApZ1fv97/9rXAtweLIgAAGAICgLAqAIEAwfA/AUWQSCjK8vwMB/N0cwSAxCoPgOAyKYXjqMGyoRhaKKOpXDzBsnQwAZG0vwGFpe8VDUHwdBfSYfjiR+/DQwiuJn1yGM+YLQNkiEJASB4AgWAIJgPJyYoviCL2GQfAdA0FYdQUiIBuDIbAPLcEQYAzBMD49gtBEtwwAdC0FwMgoAaFYJA9B0BQNFdBMHA6gQSJdusfrgw7hpA1A8BQVA81YTxtjfB3DmN8AAABBEAwAARAcBQLB1BMIA4HgyCSSYmglAwRAfcKDMfYNhDBWRYRBNKiPMmIBQKAHAgmASC4TiAIOEADD0BqvRXhdCWCo+hENkDJ+wxkIBvCcHA8swRAhB0xxcANSghB6A13orwOBLB4+kvayho1jOLuvZvj3AdGOmMfYNRgDBDcIw2AQ0CDD0JQTHdBUIgHfWrpRh5LegZRm/R2TcDYMRXhdC1G0KwSAxCAeQ4M0iGfA05wAm+CJFaPslwcAWzoXD2Ykbpvwxk4DzGeAA"
checkStep "ARDHAPBvf/Rz65/bnhgo9S/+938/pZtdGCi2r573/0se+f2OBvmTBvf/P/PaWb7E8aOhIBgDAAw/BTM0iwNBSC4TCve00QgpGCXJkNw3CCD4AyLC3J00QfJBmaIEEITwqgSBFAEAwAARAcBQFAhA8XgSFiDIJgmG2GYfiAToBgIGDLmCoKwhF3BkNAAhBAAgBSbTClkYYjx3mpA1A8BQVAfT81wBJdOeRU5LETwuFhnHCSEZwXB5F0KQsAx1MXD6OQSz3I/RmCUDwHAVB05AmFINjiQ3SmPtp42RRrGhrJCc86oKSoD3J01QTDBDcIw2A9lEYCgGAiYo7SDhpAqC4bSeidC1GCSEZwXBxDkXQrALBELQcNz1gGAKOIihuDuyAmF4Qj0Mg+A//Bw/fByxs0spZ5iHhdSej0QYKQNAfAUFg1COSIYD2UAwgJSL8/PA//HoxwTzomTGqOWSJSYEibJNEyTcdc2wDAAkAQwOfFEPQeBtCsEQsAx1QqATMAyR4z10giWNCfdE6wdC9lOmAQOCDh85iGAfCmGU0qR48hAHvOCd4OhgB6LxahFNHTuOC"
checkStep "FBOoxCAKZ4AgWAeOY7gLGAIVgbEWQA9dUsoFy/hBBhLyEsKoUwlgMAiAoCAZG0vQdAIXihd1S2F8GQhgwFRBid8AAATLU6AAUMQtHjLM+xCC3WAsIBAqtE/YCSihrEfHCrcQx0DhKMT5WQ0jnC3M2QsbIBQKAtAsYwxDpCcTA4ogoO6vJ9g6A+QEfY+xDt/bdDeMkJYVQpgjDXCKAkBQAADAEBwFAVAECA4HgZCgNLMCSiCB40DRYjoB9IaJkeI0gBBlBWXshY3QKALGgNL+7I3xWhWCpHUHghB+J4wgRQSUobAUXzkwdL7CeDMNo8RsjHA"
checkStep "KBW4oBACCIAgBAiA4MgLAqAoAhQA2IA+BYmgmD4MzUjiEnUSAkCwBAtAsYw2BHPgtJbVOMEFogwDACO/7v/7+8+udcIi1/8v/+v7z7f/xhIW/z/+7/uP/v9HHUo7P/7v/7+8//hcIi1XBCtDsRAAAkVwfEbcAgaLxPmgkY4Kx3hwKHUM9QoCzUuFE94pQJjeH3M2QsbIBQKAHA0CwzBpCcjwNBWN4zxECZQM9QhEhKA3ec5TEMF7u1cEq8zSJjcUuRyIgEFGw9koOhAGjFKNMARKBFFUMgcFeII5k4VZXuFsKoUwxhLBFAyAIAgBAiA4MgLAqAIEg/CA4HgmDyK4PiNO6IIlA9CMTpzgMIKk4RBVLkYQlwbNnCKZ074mxGidDJASB4AgWAeOYxgtDuYIFijHwqBqWYCiIETIaTEW5giMImeoQCc7REs2EHhK/YkjyNSGBJkE6ybAOKQ1i2ETI4nwQhxClG6SojgUCKKAPasLhlBOIIZg6CKCoqheLwxCDW4/PA//Dw/fB+/PwQhTB3CIzgjEctYrwTC+JofhEFWOFOp8xug3AKEICBHJIXxWhOD0vo8RZgHA"
checkStep "SBOoxCAKZ4AgnD2O4ihpFKdAApCcjQxAjLsgAWA48jjENG+PMIIcRmgVBlCOOUAIDgIAqAQmB9LUHAylYYXtkdBvBUIIcRUgYHPAAw0ClOAAFDU7x4CjfsgwtFALSAgFSxRi00jYew/h0DhGUHwgAfIkLpvQzknC9OWXsbIBQKAtAsYwxDpCcTA4ogoO6vJ9g6A+QEfY+xDt/bdDeMkJYVQpgjDXCKAkBQAADAEBwFAVAECA4HgZCgNLMCSiCB40DRYjoB9IaJkeI0gBBlBWXshY3QKAtA8cwiBpQgNL+7I3xWhWCpHUHwdBGG4ngDDGBJRBdDMLASpYY3egdBvBmG8wo8RsjHA"
checkStep "VBW4oBACCIAgBAiA4MgLAqAoAhQA2IA+BYmgmD4MzUjiEnUSAkCwBAtAsYw2BHPgtJbVOMEFogwDAAUgQ7AbEAAAyK4PiNOAQtlJIBLSM8dIURZoNQ6o4qirESpcLI6xThSG9OuZshY3QCgUAOAoFgUBuR4mAKw5zxEiQFuq4KB67IgxYh/DGE4DBMpx3CZ+cs7JR+qGSKMBnJk7x+JWjEO5JxKhSDKKoYArR6LcLYVQpgjDXCKAkBQAADAEBwZAXAUBQIAA8DQzB/RsxB2sYSGTwckRAOLWE2YFQihyQbgcVpzQJjeH3MWXshY3QCAHA0CwzBXMkCBGrwPE9SscRFM+JMUYsQbiyQbg0RxVFIzgwIqERQBpLUfJawQh0DhGMIAOToSjES2P5NATNWBENo0QXCYbyWlDDlP2KcX7BA"
checkStep "WBW4oBACCIAgBAiA4MgLAqAoAhQA2IA+BYmgmD4MzUjiEnUSAkCwBAtAsYw2BHPgtJbVOMEFogwDAEW/3f/9+8+elELi1f9f/937z7ffSsIW/1/93fvP/v9JxUo7X/3f/9+8/frELi1/8v/+v7z77VyhIW/z/+7/uPv/9JHiY9P/7v/7+8/2ncQhu/8v/+v7z//tyhIWfFI0OwGBAAQWB/RsxBAqtE/YCSwilGJGuS8dQoCfDMT5WQ0jnClM6dczYDxuhEApAcAQLAPHkKwNC3E42DjumQkZxIHlbkMScDwPEHF4wgjMGw9J4hgPHTIKNMARKBSGIgxYBTM4oAHZYqxxk3JPE85YCxqgSBHHuEUAIDgAAGAICgzAuAoCgQA+LAA/AMTQzBZF8HxGHpEAJYcgztHPkEBTxubNHhK/sUyIHlbYZg9SlBMqgjEckhiJhTCpkYwMlODlM6dczYdxGidDJASB4AgWAeOYxgtDuYIFijHwtHRwaTcEq8jROK3IZEkQSoLvB4oA/EGKMWgqFtJmQUaoLhOCSJooAoXgmAWNIOgeGOMpSmHN2lwhBHZwaBBFkuQgF+/Dw//A8/Xg//D034TQbCWG4ggkBqLoIgwEqao3CHGkoAzC8DR/JHY4/PB//Lw/fD+/fwDjBGDFYsijE8TQ/CDWscKcS5DqWIXhjMuE9kYrwug3AKEICBHJofR5jyAkrYrQnhHA"
checkStep "gBOM1gAGOMu8+93/eChox6f+3rC3/3V/JUgGdvEAOAo0lNAeBorhmGOdppFAwZBpC0hwNCtIcTwbCxNsvALAkO4FRPATAsDQGETPUIxTLpuERjmTqeAJDUXQxCBMIWA+/Dw7kHCmfkvIhyXkKIOZ8ioVSmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAgFASHYhAeQUFIKwLinA9AMBwOAZQM9QhEPtk6SEN4ggkBqLYJgYBQ6HLjE1yFMXCh3A6Ng//BkvY0TPiEcfAalsgrsSfivIVQcywwD8goKQUgXEruid8AAAlusBwLAdN00wpLNtAAvJE3w+CwCAJLkGRtBLBiPcWJsyBF7AkBxTLqe8ZI6QmgVBlCOOUAIDgAAiAoCA+DYmAYBAHF06ybGpDkGh+FGsEOJey3hzKhV6BYCgMIme4plHFoahMRaUcKILxtgUAgVDWAIdg0I28p2APIkYyhBJKGYEP5sSYleAmAYHgMIme4pFRtU9w6noD3CWdF74BA"
checkStep "ihGNgOASAIIgDAGAICgzAuAoCgQAgmAWNIOgpCYTEhBOGkyYBgTGGeIJgcEkWgHESMZMgvHicEuoBh2BOGki4JgJA2BgkBqLoIgQMWCAJZUCqPR2iVGOQYqApFo3gMhGDYZiIHDLmcodgjBpI+iY4BnNkPQYA/OERyxAoEjgI9JyWsywBCTFSRorhmGcsgAPedpGgxAWmIQwwiJHOQYqAUyRsrUEdqmdpcDpF4wwkjGEaH4YQKiOfruAQCABBEAwBADAcGwFAVAE8wHAVBMGQgAPCAiDItCSL0OolxegnA9AMBASCxiJlY85rExvhsFrMcgAjSkWQ2ROM8nolR7g9Ad+WdB"
checkStep "jhGNgOASAIIgAAOAYAgIAOD4CgKACBAaCIOA1FQ/GhB87wxAma0nIFRPjFAOZY4hkAyRQaBeQIxkxA+eIyR4iGEaH4YAVLkYwjG518IQkjwFpIeC0DwEA7AgDCqLoIgQMkWgeDyEaMglJicMsYyh2BOGwPB9IU1wULBCE5YYRfivIVQcywwDyHoagwA+dYjgjBArR0gjpG9JmgscxRJnbSRc1o+gxA8zwUnUE0YicKBS6TkyQXDNNgHEuy0gYKQNAjBsMRgAROGWs6CAJAEEQAAHAMAwZAXAUBQwDfAUFwYALTEIwjA4Nj0CtMGlodgjBu9wJoJE7BUuh0CcY4PRLDtDQak1IlI2DA"
checkStep "kBcoRGA2rZCgvAuXIDiCJiKI1FQdCeUYegCMymQ3BaYQVhYEhHeKMawBAdIcjgmFtSmdUK4SQGABAEBgHFQRAlFEJxCFWLEjI8wQgYA2Ag2P+PR1i8FtGmHosArFoqgGL5LCPQVBjYaNEjwBAo4gqWzOmCUDwHAaWY74sjWJPAAw9CRFciAAUnAmHoAjsJQDDsvSVL11UMYMRzkoHPFSbstIBQKAHAcWQqAAA8paYTyiEKhSSH8hIJQMAvAsAwbC7LksI+QyuzKHUKB0DwEA7AkBx0DPtg6HewJDGPmY0FjRGY8qIzy4ihAxAsSwbCaWcL4zQmgVBlCOOcJoAQGABAEBwZAVAg/A+B4fhZCAezoqDyBYBjkFTC+lo0h0BrA+OcW5gSJgeAmAYHgMIme4pFHBUNg1C7HKDYRhFJkD4WwnhEApAcAAANAYJkVKSCtCIxg0KIHgFMSWMJ4XizFSHU+4sSYlDKlAeC0DwEA7AkBx0DPtwRAVDcFxQCWLU+Y3yQAoBgiDWCZfVZgpA1A8BgcAKe8ZgmF2E+Z4WQsjHA"
checkStep "whGNgOASAIIgAAOAICgzAuAoCgQAgVDiDYqg3FkMQ/ByR4SGxD0BIKQKiFAqUoghkAIdBaWQHAdC9+REO1AqlcPIgyChID+KIegcE0vy9FhS8jKGRUgSAPB6BYCgdA+CASGoIg8C4YBaWQHARmE6zEOTkoGwYghFTOapkGZlhDEmKIxCNlkDxwGdHbNki4gRtj1GWSoSBA6NI6CHBUPwVmCCkDwoPHjuHohirMTOCeseIkzXl6DTBqB4DgxAWmIQgHBicQziaJDLAQCABBEAwBADAEBwZAXAUBQwDfAUFwYAfPEIwjAaCIOANj2D8bwEAQ6CfTQHAnJs7plxwhyAnHCSEZwXBxDIjgPLDFGHA"
checkStep "9RDcgOASA4AghA2AAASFoDhbC+W4Ai9FsawnjdGmA0YITwqgSBHHuEUAIDgAAGAICgzAqAIEAoJgVDiDYBgOFmK4dB0AQxBRMgcAaoYwjBHWIoYS4iyK7MCpMFoGgqAw/GlVSZ0SI0g7C2Y4cBYiGTXkJznwYE9KyRc9YuhADiIknoEwTgeAmAYHgvAgjFOKYDG0AQxBJhYZgPFuykTwdBYBjXKCiUGZaxvENUM4Y2xUgaA+AwyAfKcuIng6AuLALYU8QCCdwEEhADCT0KJ8w0ifJKd4cRjh6GZLWZYqA0AQEDtFQOANUM4YYRZldGTBqB4DAfKEGx5iGDqD4uAyB4liiHSQQgB7UalkyYahSHOX0YI2xDAAkAwQA3NEYwMCA4sgWEeTYfBEHwpj9APB6BYHgwBkrwDBJnOF8ZITwqgjDXCKAkBQAARAcGwFAVAAxBsQA6OoYjOIerV+YKQNAVBc6YPQJgnA9AMBwOAwxCV4s5DaAotgOIerJJEE/hQD+JU+YTWToAOfGmCUDAkZQnMXaEkSpPhNuB0SI9QoB1BMIAWwoD2kgpF/ScugfCGs4p0kgyH1NyWsywBCotgOI3CmCUDQVAyV4CnldSPoOAkDwLlsEfyW/MJYPQsjHA"
checkStep "+hY4YCAKBYCgWCmWo0h6AAwHCjLsggHFKLY+hAGyLIoR4BHA0hoxQmgVBlCOOcJIDgAAODoCAPKAXdMwRzO7eEqKfRZhTf5FeP4AA1DkRw3RP7aMEvI2xDAA0Sw0ClOUHwgAAwHCFDU7x4CjfsgwtFIJhFFYwxYi0GbLSAkCwBAtAcWQLCQcAnOg3PaWsHYhQkBBMiPUC4JQPAhD4oATNOFsWRAj4DZCWFUK44wlgCAZAEAwAARAcGQFAhAwPAzE4fkKak7YfwKgyApAcAQLAoJg4AQ1AfXMkARdS9tbpryQgYAeBYBA8XxQKe/wEJNL2DEQZhQQiIDiHEPpEwTATAgqB+uYIBVNM1wkpVA7WGCEDwGAvAgjC29kl48QQCxDgGAKOYwRZgpA1A8BAkfBM1U4xyAr+aCFwZ/QFicHzL0NQQD+hIA1ngsExOeAA"
checkStep "GCaYxEAmPI4hPAqCIYgDBCE4RAY0gtFSbwakaJHWKAkBQAADAEBwFAVAECwfBsAQCGOKo1VIhvDmA4bAnJU5gDCU0JQy8AlFMqABRy0ES4ewrEHA0Cg1I1SOs8AAABP8BwYAfPsMxjAAMaw2CJS0FgoFCYMWYcQQgMBrCKFcJIDgAAGA4MgLA+LAZPOzM1Y4wQkHA"
checkStep "JCaYxEAmPI4hPAqCIYgDBCE4RAY0gtFSbwakaJHWKAkBQAADAEBwFAVAECwfBcQgiOBSmHosgRFQ2jgIZaCJcPwBAtAYNStkDLPAAQwDfAMGw3DLT8IAAjGstQiEdBIahAGjFGHEEITwqgSBXCyAIAgBAOD4Cg/CQ2jzMTNGOME5BA"
checkStep "MiGHIOBt53/v9+/djXAtwe3mf//27/3veB0C7db+9/b//f34FQLs3t53/v9//9rXAtweLIgAAGAICgzAuAoCgQAg/A+BosgkEGV4fhZC+bo5glAiFQfAdAkVwuGVZMkRjC1UUcSvGmXYOggB6GIzg+FawQdA3FcqwoKzfYCgdA+Gw/fA+/Hg//C8/fg3DbBqhUkIBQKAHA0CAsaQSAnKcIw2AiWYYgOByRYGQUAtCsEg+A6AoykaK6CYeh5AWIIxgxjbBuHUC4JQPATAsDwXAwZDHBEGwcAzAgfIKOIihWXSs4+xHhEcvH+FMfYNRgDBDcIw2AiWYYA0HQ/moEHF6EoLgZARB0KwSA6DoDg1MqpoLg5FEGxJGNYQHjPARBalsO4ewDAAEEQAADAEBwZAXAUBQLB1BMIA8DQZBJJMTwSA4IgPOlBmPsmwhArIsogGFxHGTkAIFgDAgmASCYjhDB2GAiWYYgcEa6QhAZ4sWTjCPwsIz/obAjJ6KsTo2gWBWCQ5RrZslI+QfhSAPB6BYCgdAgzGOCIMgOOSkZOgZAgnOEtTfNmIFdolSiluC7EqNANAUcwgjyATBqB4DAbUUUaSwQh5DrJCc4QgtBgoFa64pjCBAvZU1RKIfUWBcUoTQSh2D6CQjCzXGiMmorwOhaDaFYJAQDA9GE+xHF7DWB4DgOHGw0XIpQ7htEs0xaG1U0rh3AOTsCovQ8hHA"
checkStep "OiGHIOACCIAgBAiA4MgLAqAIEA4PgfAKLIJhZC+bYJgYB0HQHAZFsrRNF9aYeh5AyMwdBnK8Bz8HTAyXsFoBRRiEApAcAQLAY1gkAOVQ0CDD0JQOCzAaQoVglAMXQfg7B6CYOgZAWIAdHeQUFYLQDiSAPBMBwOAfBIahhBMXA9B0vRpqoEHF6EoLgZARB0KwSACDYug+A3D0FwcAzA4kjwIS9gOGfAiC8LYdwDAAEEQAADAEBwZAXAUBQIAtEUHwgA4PgfA+XYmAkfhcA7HKDUhI3h9BCawjlJBrASB4AgWAgmAWNIOgkA2YYHDYYgmOKEQGOr10owDMLy8P6GQZguC7EqNIWAw0OhwUtTVTmI9JIgSOikCtH2SYGAPIcqyhh2ExTKB8EoHgJAgmOKEA8mRVHpg8RZFwRhOBJFaPoLgZA6lAdQkypMwUgaA+AoKAQ+Fb42PEEpCRuj5FtJ6KsTo2gWBgwAmLQDA9GE+xHF7DWB4DgOHGw0XIpQ7htE6CYOgZAQDAFH0BRKnyATBqB4DAbUUUi9BeOJ6kmSdVmEMU4BA"
checkStep "QiGMp6Bt53/v++/dvvIswe3mf//67/3P/iwC7db+9/rf/f34EYKl3t53/v+9/9zzoMw63mf//6//39OjyArfb+9/r//f/8MKDs+r//Tx+3/5/hhMR3LIgAAmPYAgIAOD4CgKACBIYgDBg/A+B4fhZC+bo5gVEWUYOgZAcsQ1CfHMgylJjVkrwGFPmcfCfBEVw7CnI8rQZBJJMqQBKNK4ThyEUEx/fA+/HA//F4//A+/Tw//CyJcS5XQPlEApAcAQLAQTArGEHwCAJYMVw7C6DoDglOqMZNjTPaKJHiuASeYOg3AORYhg/VQ3BdQYlifUIogcK//N4NSIlEDt+qCsFIFRJgnA9AsDwXAOWA0HQ/GpOEKLKxRhxJtH2SoLgZAFEcgwUB6DoDgTP6CI5BrUKIEvIFxDgASz7v673PoDEFap0XQABAMfwAARAcGwFAVAECQwAHCA/B8Dw/CzE83QzBrIsowcAzAANBsAQCGOK4NjTHSH4hkBPWI4fFrRA0DBd4+/DQ2jgI3L2gk8ouR2i4JBL+OUC4JQPATA8ow3AyVYjCRF0oY4wtgsEJASB4AgWAgVDiDIdgHSmK4dBoTABnMtTIMV7YikaAfCCokjIpQ7htE6CYOgZAWIQDAPI0ugrFvKSMoKg0KtJKB8EoHgJA2BAOWoEjQhAaDpfjUHClJ4kpd+ooGgTEsWovwkgjCjTSK0eYLhuAmBoXC0AQbBDOkE6zwUgaA+AAuopIlzjSC9Z4exGkkHDFqbktYlhDEmK4dBoPggTm2RNA5KsdxKIf4EVY4wtgkCtH2SYOgZA0bQmQbUcfCnIEtw1OvBeVcL4TQWiHA"
checkStep "SiGNgeAr//X9v31/Tohox6LBggACA4AgBAiA4MgLAqAIEAQTArGEHgkBCKIJg0F6EodgjB3D8VQ8A5FkjQbFSLoDgITGFaEmQfGoofl7LCl4HlaAGD47hlJaHoyhNCCE4RATNougkAOVIjhcK+/DQgk+EpIiCUC4JQPATAsDwXAIog0FSdQYAezItwkjOBaH4YQfizDRG8VQ8A5FIjg0CRB0OwxAA9G4MhGKuyUQQlDnPk3gDCqLI6SfC+ho/UKCOC4KTOBkqipG3Dmgscx5mWDrHuaUfYKQNAfAMGwyEBCE5giH+swygfE5EGW8AAAJAEEwBAnBUBQwDfAMGw3DPCABF8NB8mRVHpg8GaFwRhOBtDKRceIIRkBfFEPgMC+sMUYcA"
checkStep "TiGNgOASAIIgAAOAYAgIAuAoCgQAwqBxBIZggCSCIdhOBaH4Yw9AfFEPQOCSLoDg2B2IQjJjuougMGRJ6TkiIKQJgnAmAYHgvAQyABFkuQqDItgUQrDOK0JQ7AHD6TceIygvCiHIvAZEkWIKg2BOGAAjy4gg6Ciu0ngfI6PligjAuykTgyECtg0jSVxUj7BTQWu4cTrBNUclpBRwj1DXNC58Vp+wUgaA+AYMglJCEIyBFP8ZhlB/IyJMsAAJAEEwBAnBUBQwDfAMGw3DPCABF8NB8mRVHpg8GaFwRhOBtDKRceIIRkBfFEPgMC+sMUYcA"
checkStep "ViGHIuAt53//v+vfnxMoUe3mf///6/+vGzgS5tgACAYAgIAOD4CgKACBA+D4HgyCSSYUh/FmJ4vhmDiHIvApF0BQWB7aUlx0BVHMQR/K3XYfgNC6GowjWQ6ERoB3FcqwoKfwM/hJA2B4bgHK+/Dw//AaN8R4eQNkEApAcAQLAwqBJBkxggCSXoTg2BOGcPwXBxDkjg0C6AYgi+VCloOg2B2HQnIyloQQRi7BRJaQUC4JQPATAsDwXAIog0FSdApFkCadwRhOBaH4YQfizDRG8VQ8A5FIMgMCSL0gQ7AbEcMAaAo4gIG6Nw+AVk0JijNfEiSUkYKQNAfA4ziqDuvAc1iVVRJijUfxzI9Q6TkeI0g6AuLgqGRICP0QoGyDAAEEQAADAcGQFAtEUHwgA4PgfA+XYmAkfhcA7HKDUhI3h9BCawjlJBrASB4AAIOgkA2YYHD4vihU29IEWLjzDBJiMIeApFgGAKOYwRZgpA1AUFQalWG2IQgHDUcfRNAdD+EEPpEwTgeAmAACK4vihU+AAvZ0vxboJBHF6EodAI/irmUNovw+hdPVIydY7SLjzDBJiMIeAkRQaBoBgiD6gIlTZgpA1A8BQVAA5Xshb/QQkSQVIydMvolRBiPIQDAFH0bw+ABN4MhBHlBWBMFoGgPAUdwAF3XwDl4M7HmEMU4BA"
checkStep "YCaYx0AGOOuf/5/nXtgoxeXmv/76b/ftWD0CfdZ++v7v9/1bNIT8umPI4hPAqCYMggBOE47hlJCEAAsSwoBbLk2QiEL+IOgfIGbIUhwBmf4zh1IKl51Hy25LA03RBHFLEww3CxN02Qlo//A8fIE3dhWJ/UOsEEITwqgSBHHuEUAIDgAAGAICgzAuAoCgQA+LArIsogFASwwRBtuCJ8dwEA7A8FwjCfDwnCnJUmw0BTdUK0zJQBHa/4/k2QK6I2n//B8/Xg5BJJ22ltzvFz+oqgMNiGFeIkwrkfKJASBoFA/McCKlxhl/aPAAQwDfAUFwYAfPsMBAGNYbh0GSkA6l4UoSYTIKWcvI5hoCqTMWIIQmgVBlCuEUAIDgAAGA4MgLA+LAyeMiLqTrqhDDReAA"
checkStep "gCHo1QAr/7u//9/nTmFox6LBgDAGCYDg7GCMYGBAOLIVgOEuR4bhDIYBgzPOS0Y4/gBBMGpWS4iMBrCKFccIDgAAGAICgzAuAoCgQAQDAFH0BxbNYZARlkK0zIfCzJ0dI9QoBDC0xIcxUgaA+AoKAYZgRKyMIshTYydYfAkDwCGvUo2lXV6FA1rEUIkQ9lCB5Y+UMt4XiSHOXYzioSoJgVDKVIOggCyYIdhkJG44fjNNqvobnCBKr8/HgWINGaJkeI0gBBuLQdBXtyTULJ2xDAAMEwdDBGMjAArE8mAAALkijEppHxvl5B/HSPEaQdADC8hQHjxENTeKk2Y0QCAtAcWQqAtIcTACbwYj9APGaJkeQdADC8hgxI9FGTkJoUwlgCAZAEAQEAnBcBQFA+D4HAIzgeICb4EGyBYBjaX3A+lo0hNLRDaJkeI0g6AGEA5AsgxLF+J4gjDUTC2tMt4XizFMMw8AZT6LU+QLAoBgOIerp0BwmFSUoHiwGRD6R0dolQ6hQDeQU+YKQNAVBgwGk7w+AjNcJSEiHD7BaJkeQdADCcXAyBYBjXK8TwBHHomEsbZaxvElOcughB+J4wgRQSUAdD81Q6HvBmGs+5hxkgyHxOeAA"
checkStep "hCciheAKOK2/9+v/CKgoV6b9oWC+2ZVosmqD4AhpCeXo9oBB2aCA+QQZBfHUsQADemEjI8gDAaB4sgUB6Q4GhWEuJQ9H1Do1RDhiB2A4FgVCeT4bh4GOgYfBRLEUA+kIjB0sQmp8EEr6/PANEWaclQoiGDrVqToYRLkMBrCKFcc4SQBgMACAICgzAuAoCgQA8dgZBCq0agnJ2p0aIfhDAaBA1D87w1BXRMkAdakihfC9JiCkEQRAPLWHMEIGgNAeBAFH0xwDCYBjXK0sgFA6UElgdK9eyx0BZaxvEnL0QJKwUgaA+AoKAyB4lijUKeIBBkLRVDFk6TsL4NgCBiQQ/hwFNEmWo0hzFQuEVNQzCWAI8x6ACqEvoxwmElVUQqPxug3AKEwmJNjkJi6C1SyTY9jyKsAQ4DdKoZRUi1BMLIHTjhYHPAAw6RtE8tTdAHI0e0gAA+OATGw+KVtUXTxgPDNTie8UItx2iEApAcAQLAnFkKQLC3EoZxegHDFAyAIAgBA4PgfA+XYmA5A2PUGIFgWAQDARMU16xwUgaA+AoKAsk5+Tzo9D7BeAA"
checkStep "liGNgOASAIIgAAOAYAgIAOD4CgKACBwRAhBUPwcAzA4kjkUCY5x04DKVQnGOMEFogQSAFBc2wzCOK8eInggBOEYbAoPAAAwApAK9ISMc0Z1T5ibInJewkFx5D1n01kVDWAoTgRHhEIZgxJePeBBFdsA7ew4EdCM6IkQSngHrHuaMFoGgPAqCIQgHBicwakaJHWSK0eYLhuAmBA4YE9CUqQvhCCMLwRJnbiw4bjeDFECec1IkzXl6D+AoKgABeEIyBrRqlcYBAJAEEQAAHAMAQwDfAMGw3DLTEIwjAQnD81wzljElB6MkUo9wWCdBwChxNjDeMA"
checkStep "miGNgOASAIIgDAGAICgzAuAoCgQAIMg6BmBgVDKC4ZhIYrDaF6bnVhFEEMwhAbDwqB/Q0fi+A6A42jIYG5oLQ8iIMtC9tzqQGdoPAoJg4AO3kigGcGdlyo3zVj6D+AoKgABeEIyBrRqlcYRXAzAKIEfEAJAEEQAADAEBwZAVAE8wHAjB89wyEBC8IA8DR/JpVQfA9S8K0ZC7e818TwQkODtCDb6bHeuozBHJKD0Z4Q2jh4j"
checkStep "niGNgOASAIIgAAOAYAgIAuAoCgQAcEQYA1DMHwMAKVQnGSBxhhoAFE6ZkEQRAPLIahhBRByJIYgDB2GATncsQJGQfAFdk6Qos7BjTaPslQXAzAKIU3YlhDEmKQfAdAs0xaGfV8BQVAdBMHwjAqLYMCZGsRRqH4rRswCC5JWHEFoWSKCAkAQQABAMAQEAXAECQwDfAUFwYAfPsMRgAPCgpTOWIJEg2Q634jyNgjCjTOkV7rLwjhsFrMAdOwXDPXOSUGozQSh2DbJ0FwMASa1m4xA"
checkStep "oiGNgOASAIIgAAOAYAgIAODoCgQAcEQYA1DMHwMAKVQnGSBxhhoAFE6ZkEQRAnN8sgjCvHyJIYgDB2GQfAWNYBgOBGdESgCUSQZs5FkeP6CYGA4YE9CUqQvhCC0gz8xUG9eCeEy5riPAqCIQgHBicwakaJHWAQCABBEAwBADAE8wHAjB89wyEBC8IA05AfN8c5IRZgODJFaPslQXAsQYcz4gHD"
checkStep "qiGHIOBt53/v9+/djXAtwe3mf//27/3veB0C7db+9/b//f34FQLs3t53/v9//9rXAtweLIgAAGAICgzAuAoCgQAg/A+BosgkEGV4fhZC+bo5glAiFQfAdAkVwuGVZMkRjC1UUcSvGmXYOggB6GIzg+FawQdA3FcqwoKzf4RivBuhw/fA+/Hg//C8/fg3DbBqhUkIBQKAHA0CgkAWQp+jjACDoeg5AmBgpTOWIYjGMojxHgoA/CePsOQwAHCsNgoFGGA9B0vJKxRhOB6CYGQUAtCsEg+A6AYNjaK6CYeBrcozkwIrD0xwDioA+AoKAZGcXIPRNk7BPAAQQABAMAQEAnBUBQLB1BMIA8DQZBJJMTwSA4IgPOlBmPsmwhArIsogGFxHGTkAIFgDAwRAhB0xRiMzBMDAGGIIi+a9N6KsTAaAo4gBHlBmCUDwHA2ooo0kghCrJCc4QgtBgoFa64pjCBAvZU1RKIfUWBcUoTQSh2D6CQjCzXGiMmorwOhaDaFYJAQDAPIkrxpMnhsPYFgPA6cYATfhkCtH2SoLg5As0xaG1U0rBzL8GQ3AHpMuZaQfhxExHeAA"
checkStep "siGHIOACCIAgBAiA4CgKACBA+D4HgyCSSYmg/GWCIWA9B0BQWB7aUTRvGmXYOgMDcXwpCjq8Bz8Huhkv49wWgGEFJSAkCwBAtAIahhBwcB0HQ/G3uUqKKxRhOBtH2SoLgZARB0KwSACDYug+A3D0FwcAzAQDAFHomi5FW5QnJhRWHojhHERBKSUDwHAVBIcjUP4UxkmtArDqh8AAABBEAwAARAcGQFAhA0SQdADCg/A+B4fhZCQ+FyBsfoMQFicH2HIoBPWmEsCIFgDAaBAa6oQAwbGVdkCyHlVAHF6EkUo9guAmBoXC0BRKnyATBqB4DgqAA5Xshb/QQkKE5OmX0morwOhaDaFACDYuANA8gQuGnycGy+gVA+AozhBM9FSK0eYLhuAmDYGA0AQxBdQkypMwUgaA+AwGFFlYfgnTiOppUXlJBDFeAA"
checkStep "vCawRGA22p0gKEmFqjg9BqPCwvFFb8JSgNlN9WBPTc2cJVaTrNvINaIdjDAOLIVgOEuRQziaJhLyAIAA+D4Hg/FmJwahEOhXSB4AA8QAab6tJaAo4Q4iaA+AULZOzEGxN9JRGD9VUYhfCLpuI9K4tiyJogiwEmbquJjNGsNN6up8m4Zh8BuO47CjNGsNNKNgXAQDAFH0QJcxUgaA+AgGGC3JFmBWuPWGJhTtk9mPAAQpBVI0Rw+AdDAFD8CAWUgPRGOxLIvV+M8UY0Q6mEApAcAQLANoEnQqCKVIOgFACfoTBHJoICEDSmM6A8C5lx2usdmFq+INL6LMmYpxVC3BEqQ4A6Akl4UQBgMAGAgGAiYYlTnhpAqCwsAvgEhozwvhHA"
checkStep "wCNHwMACFpci7AyGYCgdA+C4BlqTQ4ApP8fwEDKLIJBTlMuj2FyZQBrwD3SGNkuxBAtAkqQLCKgQGh1BvIEVwJC5MIogBOvRoglEY/TCPUAQAADAw3AlFkkwoCVl83gCIErInwWARFciQODeJ43ztEW34g1UkLSJAcAQLAQgCHBEGQ9A4wjRRNGKlcOxcE6AIwjCIKbo1jaAeD4EBrFMSRisbJMGRht3I8zQiFlcejoIkmU3SiXMfYNRgDBDsNAGtILj8PQEKLcMKSmhXEtcmKJqgTEyZIwmahsWwTowDMGRCrLSk4hgPkT5Nytk6MG+YU0LiSJnTMHRdEoBARUw1JZtclZdQMlHEiK4EhcGWCpaEvE875WCBFMw5NCsDRGJypcRK8QqsrMuFuOYKQNAfAUFghBC3oACxKyJsFQUBnIkzgXCy643DxhkA7fS4BWLYkinQ8cSxnWD3SYMiEWXkIBiXOvIoDgqDQUonTFsyTElYLwDAAEKy8BlTcHQ2ATAsDwXAPoEMwhAQ4ApPECxKBYRBtFwgjPDpN2WMaIBQKAHAkKQcC3IoACZEeaklQUBCKoTAdAySEZhMCSL80gOAZJGLUAIDgAAwPAlFcNyMBrIsogCIEr4pRWCRF4lgEG0B4pR8BiV4lTWC6A80Y4QCgUAOAAjWklxhHLegIUW4YUEFPeaklolzUJRFciQgNGpQGBUdYcwCihPqzIX4wBiVgqDlBWQUnx+nhDlSOnYOC0AQxB46ksWuyQCknGZJip8gQUBnIsEisOkRQHEpcKDQHAT+c7rMwYBiVYwRZA6AYynbflBGOMFoGgPAUAhYFSgklgMCKekl4phoCORInBMYS7GhgscirCy6gRHKTsoJ+QfBiVIBiXOZJissL4NgCBk1RCDyIItwTD6AMUYsAdCIWhXOZJoDwfihDkAxpkxC0B4PxwhHA"
checkStep "2CWwRFA6KI/hKEaFowhlA6GAYegCM0dQsEfisyhGGerIbg2IciRjnwDvReKMaIdjDAaBIVgbEuJQGBjT8KQEBhKgwE2FmvYQSFEDP0GxEDSDFuohQZkCAZAEAA9f8Dw1IzE4lQgkiEpAcAAU/wDBl4ohhCBlRCkEJ4VwbF3BgsMW8Y4TZkSJnTMHBJL+1EI5CyDAAk/QFCFOsPwIEdDALPMhCWUAGc4TkhT8CyblPDPFSbstY0Q6mEApAcAQLANokKQqCoUh4AgmLmXZj0Lk9CdFqNYJgENTDiE8KQ5E3BkNQ4AmLYOBjNmVEd4UQBgMACAYAA0/x/CVloJgvEmF4Ri1QQMHfW2KsoYGxbjuKJASBoFA0EwDB1R6q8K4tiyJuDIbAUZQRAY0iDPmKZU0fiSJnTUHhZBy3I7EIpzTqPLBG2KMrorygkKIGeAjWc4xiH5fMKCSmgASElK6Qzl5GCMIigKc7B6KUbQLHl7+TUK5ci6IMLwxHrh8CS2JRIgmLaoxcDRE8tx4x9AvN6KUbQrALBELgvNotxMikNTD8Bg+FayoACOCIgkEEjJ2KMN4TQXlHA"
checkStep "4SDwBIASA4AgKE2HobAoBl4EuRIVhWEg4AAA4TV2ohNJLmzkQJUS6ggLDVWAMIpCiTGajIJg0HmYIEi+Ke9oGBo5i5V2ItOYvQXhaDWCIRT4hlGXJiE8K4tiyJuDIbgQFCHAJDEmwuQxCyXMIpCiTGQnA7X0PJHTXhdCaFYJApTkAxLnXEGhoGBzF6TkjpAQGABAMAA0EQcAPEUiTdEqMIZg6Cs7Q9DTpsEQNi+ELAcyQbEQWH9Vo5i5V6nYj06g9CdF2JUbQrALBkoBk7SlmwD7OKt0fRNCBX0LkdX9JuIFJ4VwbFlTcHQ2AIZgwEWCIWAklxiHiVIdgDY5LUjwwnyIlSOnYOCxKkOwBs8FKcoGxFkBJVQcyQbEILjFPy/gOBiQpoiRRvImBpVglAiFolDpT4w2Fp3IqRY4TZkSJnTMHB0Jw+F9TUaRhD0AQxBdX4nhdKau07JHTNAVBAFkMHS7G/CzT00ZXwbAFC0dhfG2po5SvncMdF2JUbQrALBELgYFSnIBiXO4BRVgfEvIU4QNCMEKxWfiLIPAE49U57v3+13KRz3gp3Tlv/+7XfLiLvFykAwBAVIsPQ3AQDKnFkKQcCpK0iwNBQpCxBAAwnqsRDbSWMnJhSok0BBXGqsAYQSFEJBECRNCQzFzrsR6FyehuC1GsEQimpBLNuSEJ4VwbF3BEOgkBKCIEi3EsKzUIxCUjAjNMnYawpgPBDVk+A6EY/i+JKtowhlHnC6KsTQrALBQCE7jMliWHM2YPwjhiBhQU4QNCLPYuQklTBFAyAIAgBAgmAKVIOgHCqjA0cx8K9TsR6FyehuC7EqNoVglAS0AaAIihdX2kYr1vhdBvBS2MNISwrg3KKn4OgsBgKDSGoIglAiFwoFZZMVixGyUNN4Tg5IqjQsCvckOYrgCHqRwLIZnoZhFCO3NNYWRXlBJfRqg4khhHajAjWklxhHLek/RpIgOBSmICliKirYUk9PydRyHFOIBhMTiVpCnMayPahF+a4/PA//DYWxbj9D1JmB1VYnQtBLBELQLHl7YshfGwci6MjQuBMN4TQpkzJmjoOCY/i+JKtowBzCsGyLIZnEhQzFN0wRA9Np6wWhODzKeb0VprwOhaDaFYJgYBErwLH6axynXIJb2KowhaEMLwxHvgkdivNs9IZz0AfAofhCIkgYrw+hPBdVeAA"
checkStep "5iF4CNAiEohl7AmjoOieX2o53lHWg0NyaYBChBkRA3JG3EFogwtjCAZAEAwAA4RivBaOAFBMqQgCeuI4jTRfEyK86I0h7E6agqCOSIYjZJuqMF5Hx7hEApAcAQLACDIjAuTMuJKQBhbHPAAQkAlT0wydAzRUHRvLL28wCEqQ4Apbk1wVFZVIMAQ6u8HlW6KsTYowyD3J00QIEvJUjg5CmTgxGqe8ZYWR2lTBFAyAIAgBAwjEfDgAFqGwpI4qwGjOK/J6qkVoKSoD3JsIBkORNI2eI3nTcW3ldJGS+jSL9XUjYWRCgUAOAQgChBIrzQh/EQWH7XUa5PRXhdCMXQCE9BowhsTdVmVMU4BA"
checkStep "6COoxCAedohl5Iqj4OhuG+d5hFIdjUcyaYBiZVMux+khFRBKAkBQAADAoXgmEOSIgFGE4HgZChXOAEvY8xDgAKz3t9/vL4bHNYi9WDLzRUHRvLL2sRzvLPsApbkiTWDLQgSFiDQ3GmLYvwQh9AXJiE8KwdAIfgwA+dARLkjQJG7T2D0Vo2wQhXHhO01QTDvJgkBiWYihkPjJ2JUbQrALBYug5EwfHty8XaaQLh0DGE4DRfhhCFAyAIAgBAwPAzE0cAaCIACsiTiQ/NleovR8l/SdTeF8WR5E3BkNwjEfDsPxvJCUoaAXF8Swgg9D/JcnQXDNNsiwiEmF4IhAWiYRdAYQgEGaSBkMB//B4/T6ufLlF6KsTo2glACGqxWfjmQBcKc8Z4WQCgUAOAoFAk1BIwp9jeD4EkAQ7BS3l/o0S/l/EdF2JQCEKc4qgXCGEsf4PxQhHA"
checkStep "7iF4CNAiEohl7AmjoOieX2o53lHWg0NyaYBChBkRA3JG3EFogwtjCAZAEAwAA4RimDQRAjKEognLC+4U0HhsCvOCd4OhuGWRgkJqKYegsJOSIglZJGE8G59Q/gEApAcAQLACDIjAuTMuJKQBhbHPAAQkAlT0wydAzRUHRvLL28wCEOQ6Gp4k1gwAAp7yfUaprwOhhCLP00QIEvJUjg5C6EYOBLBM2QVKqe8ZYawsiTBFAyAIAgBAwjEfDgAFqG4XEXF8Swgg9D/JedUFxdCLSg9L6no0ysiuC7EsEw8AQ6E1gY7hcfGcad3xkYI5PKt0fRNiZFJASB4AABKEGgsODF+TAZdsfRpl/EdF2JwcBJQ0HgCHyO1VZWxQhHA"
checkStep "8yCsgNAKAIAgXHuTorBo/jrRqK53lHWa3xRifEjPSAkCwBAtAoXgSF2nAklRpIDDHW0wqY4xwSJqj43l2djPUOxdAZDAgsMW8oUkrSGGCJDoTgIUirY/juL1KmBtTo2gYBkORyQw4GRsUfKcRtq4L/lUkx+EBvmioGhhP7MaYtMsZYxwjh9HLlcOxcE9usRzvLt7YOxtj3DPAC489ZfG0f/vd1gJWfFAEAwrD5PcnQXDFOMCB0/xfA/LsiwDLt7oygXCKLImR8h/EJASB4AgWAgmAKVI4ieh2nAZZMDy4OJakMcawywmhqjIASXlIBvCeroci7AyGAAZZs4RpIXlM8xwQmFoWlCn+Z44j1Q+PyvJd0spStBLB0yhlB6P4wJ+/DwxpUR29IZ40g4D3COF0waZYzwihHD7PWK5ci6I6dZxmHWa3RlBvEk1RMDiFYug5EAxhoCzxkJIHlk5SbmuK/la0oIj9JUhZWxng4D/JeAA"
checkStep "CzBwBoApZ0evr5P/PmNhY+u+RrPs2/8rfEiGdvKE2HobAI9h/DmYYZDlFkkAtL8JybFZDkX4Wyoh0NOAoFg4EuRIVhWEuJQSAZM41jtB0oIPRUirEyGQYAuVVrY5hgB2GIEC7PchQfgXERJKAkBQAADAg+P+D4HgyCSSYUhrR+XYmgqS+bo5g4ByLA6FoJgkA+kIjhVEWUYRiHPsvhDBgrCcrieI20gBQ//BY9xRkxFBXa28spOkdHuU4CROhgFdTiE8K4ti7AyGABK4+hNSbByKMfYNhgBOEA7XE55CSzmnNGvY4CnS0BYLQgkEApAcAQLAQvANBUqQcAJB8JRGDPEUiTdEHCsNAcVQWHRUU/QiGPe4WFbawXBoBgiDiYodBZk0dx//Au7kKbKQNAfAUFwAo8ErPOiMuI4SzmnN1hssxuDuU4Ch+A2Lo0TOhoERCeF8WR5E3BkNgnFCUIMg6B2f4CBO8I/DHJaM8iY3X8CBDcIw2AY0i8PcVQCDrYYhjRRvIa5Y8ilNmB5rg8CEYRaINnyTcLpUy5EzRUHB2vIyzFkmNPbsshTJ6DoDgLF2fAQDFRliX8XZKQNAVB8N5FRQiID+KIeg8CAyRUuozUVgfERByJsFIKxDgASzo9eXzf+PDGapmXFC7D0NAk+wwFA4TkhTwLIvVAgVYLZKz8H57TxgsCLPmPsmwhArEsowgjPDNTie8UItx2iRDLQyakuJBQKAHA0CQDKnFkKwNBIOgkACh4ChtBEUgTRRW2LIegHPfCiE8KQ5E3BkNQoCeWoeAadAjNMuRvP5qeys+o/xjhiBLPECxKB7PchgMCGdwYjnGPJySUAIDgAAGAA9f8HwPAlFkkwoCXj8vwMBVl83QzBxDkXA0LQTAJB8JRGDrIsowiEPeYfDHCAXF4WF9QspBDg+/Dw6jjIjLCu0s5ZTdIDX0XJaQwiuJRCeF8WR5E3B8Ix3AeWIQBZks/IGy3HBDcIwKCLKARhE55UQzmnN1hMexwFOloDwTj4DJASB4AgWAgeBiDIJgHCOEYbAZdERRiGPeA8VgMSPZSlNFoGw6jjIfCCuY8ihL2dovCuUgnQylo3i2N9F2F8G4hR0gIBvCeroci7AyGAeWIQhjAqHY/hLEwoFZZs4RpIfc4rxjhODlSOnoOCzCsyRXLIog7QGCFD58QkBxDIliSOfCUIQECfceMsVY+waiAHCG4QgtBwoFZZc4xiHligEGswx+HRhOF0ypZTdIDXMDyUJ5FAdOMASwHGb8Y4TQdm1HHRs/Z4QpkzJmjoOCIhhoQi8gLEGbIjwTjZFnCa28spOkxLGuACKYeitL6f4SB2sYlj1MCw0XYrQklzDBJiM4rg4BkAxpk4DuU4CByI4VmjExTafsV4BA"
checkStep "DzCwBIAKAIAgKE2HobA4PgrR+XYmgqS+bA6FAAgKUtU+0EppXxChJM/W2LMPIJw8hAHWAYFhwH2Lo0DYKkUJahJ3V4hdH9POi4ShLE5ECW0NJSwrg3KKn4OgsBek4bAoIgkECUQJH3PM8yGptAZFmPsmIwhgBOEAOqYgjAM0oIhzFkyCBJiM4rg8CmHAJecKBzCcQSLMFRkpJ8w/kLI9POi4CxWgEApAcAQLAQvAlK8QQJO1RQgC1D03RnGxDchIKQSALAE+Ak1RfFpOsdZdw5hgERGkXAMFSqEtwk7K8wuj+HHRcpwFicCRCeF8WR5E3BkNAUEwzCBKEGQ9A7PchAHes4RpIfcYWgIWKC1Qoxwuv4FzHWTE4QwAHCsNAGt4wjFPoTgIUKqIuiRR2/wsgcMNGmBJeg8CgEPGABeh5Sz/kUJtECNoOgBBJcWf0/4IiLEG+0CpUy5EzRUHBkMQQBZdMwx8EbXo/hLFWzAaoIq06g/KTBqB4DgAM1SugceIIRkBfFEPQeBS84USvHXKchA5IKeFF49wDAAUAQAAVIsPQ3AQ/H/LUVC0LAAAVoap8pJSTviFCTY+tsXYeQSg5DBOsiweBwUIpS0CTurHG7O6fcExlCXI2KEsobSkgXBvVUOxjEfDgnFCUYzl9HxQmPE4QwAHCsoA48j7QmnEDpsw5hgERG8Vw8AIxjBQoIiDbjJ+M82Y9xREXIeakAIFgDAaBA6FoUh4AeIABFkuwdokNnHiM4rg4Be8AaAIihlP6gIlTnhpA1Aey8JISwrg3KKn4OgsBgnFCU4Ig6B2f4CBMaRWGLeUKyHH+a8YozQpkzJqjwsArc01CCK4OkhQxQOPEZQ8ASpokznAFCEhwHnHDbFmPsmIwhgBOEYbAMaRWG0JQEK7f4nxsiTBzgEPQeBtcELjxG+aAjOqzs/4TQ0gpBlSOnYOi6IQyABFk1R6CzTsdR/DXKwmFrZMIovwWhILnHCS4rg4BQCEnS4FksT8MU0Qr1su5TwTmTBrPOi4ShLEMLQXLyIY5DNlOF824pxWhHA"
checkStep "EjFZAPAiEociSJuDYOCIUhwBS3IrhZZWgYWFUEwEDhB4WlmU1KWesmIwhQI2f4CBZE0JwXBxDiC0YoAQGABAMAA+D4RivB+XYmg/GgiASSIQBlcc/wwLbk2CkVY+waiAHCG4QA4oiBOCwQjiEOXQKLEkIygvCiHIvg5BQiHnSsry7O2HobgMNUEJQy/kLIrP6f4CxWgEApAcAQLAeWIQh6B2f4CR8CBDcIw2AQyAZd0JwAHOloDgJPuUAaoIq06g/KTBqBoKgvJvIugceIIRkBfFEPQeBS84USvHXKchA5IKeFF49wDAAEJQ5ElScHwcEVIsPQ3AQoCpbkiTWDLQMrinFqHgWHwYDjb07TuqnMrP6f8YoYwyDhQsSw+DXIIjgRHM24pxTisEFAyAIAgBAwjEfD8vAeWIQhNX2fEDZ+QgDBDcIwiCQiHDgwsAtwsu5Wznh3GrP6fcExFinGJASB4AgWAgnFCU4Ig6B2f4CBzCsyRXLIog7QGCFD58QkBxDIliSOfCUIQECfceMsVY+waiAHCG4QgtBgkBCKIrj0FmnY7i+HuUgNLW5YNjAM9F2KEZ58QQiID+KIeAkAxpEmFoFmsTsu5WzTmTB9POi4ShLEMLQXLyIY5DNlOF824pxWhHA"
checkStep "FDcoJWAMoP7xffe/Trgox6LYnhR+KIeg8C6ooVglAiFIumrK+9BuSoFn7AyGAPS8NgtTuKZegWOQ3BohB2XpqlHbqrZYnJhYNhjI2fIYgVE//BI8wtkmJRPeKk2YbxohFIZNS3kAIFgDAaB4sgUBaR4mAUEwEDhB4WlmU1KWesmIwhtBM2wJIKeNso1whlCAZAMAA/B83w8AYBliQaSdLJx5hgCQJAcAQLAoUBUPQ8Oz78GYYx8h1ECGYbgFACfwLBrFs7QDDh7wlCNUa9NsIPR4hIBvVUOR2AQRAhBUESTKz7sfsWx8h1EBOEMwhAbDwoF5fKAVKxcE1RIxjTJ9ecpwFC4bjeDaoUQYKQNAVBKA9AIADf/3P/8/+3RD0Y9FszXBxDkXQrALBELQcN/+AYeA0wAVtUXzaixENTie8UItx2iEApAcAQLANocWQqAxJ0hwNCpK0iwNBqHIjgmFChYlg3ECI5VmPLY/hgBmZ4YhqFSqoWmgfyVopEZDkVB+/DQClPEDVk+oj0TmxCJbGHUAIDgAAGAA/A8vQzBzDgeBSCYRBFjgDBkKRurxE7O+lcpozQ3kIBvVgnFCU4Ig9H8SQHHbgcVpzQHp1EBOEMwhALK4lgPThaGTkAIFgDAQvAxBcVBOCIen5deD0ZY+waCLAE+gWOsSpj0DBBQey8K4tCUPQ8OvBGHMfYNhtBQWGLeIjgchjFGHUK5cCYXlFnacSNAjN81gOKe0Iv24gnMJbWf0/4IiLFQDAFH0QZcwUgaA81wYlkN6o4qCpUEhozwtgHA"
checkStep "GzCWIOAKAISgAAKn4OA4PgHJ+G4ak/FmJ4vBoIgkECUQJH3PM8yGptAZFmPsmIwhgBOEAnSMAiBOmHoAj1NfMugs+4Ii9HuQgdPNW6p8LIBQKAHA0CgnFCUIMg6B2f4CBMaR+Hbnuds7bOS8CBDcIw2AY0iDPy/Y7krSgOHGAJ8jrUwWGxwEg8jxqoPS6oIriDStGWf0/4IiLEG+c7oUy5EzRIxjTJ9ecpw+DXIgGAiYohiBHkUSnLXVGWEvYKQNAfAUFgkWmg9LonyDAAUAQkABAUOxdADj0RxVFQ/H/A8Ix/CzEUVSzB4IgPOdGmPsmwhArIsogEEqOoRBVL2KcK4zQCgUAOAACU4IgmU2f4CBklxiHli8xpzQpkzJqjQ1C9GcYwRGuK034GwWh5DrJCc4QAMax2JXlgEGS8YqkrU3AWf0/wwH7fOFUK5ci5IqjASYIxjEIOlQ1C5qE+xVKPakXzUDQQBfbIjUymUZTBqBMW4Gwpg1H9POi4Sh9HuQQ1C9G81yhBHZ4qwfi+GbFeAA"
checkStep "HzCWIOAKAISgAAKn4OAo/j/Aek4bgrR+XYmg/GgiASSIQBlcc/wwLbk2CkVY+waiAHOEQlBlFkkQCD5FchYLgxLGuwpEdAw+D7eO91T5XQgkEApAcAQLAeWIQhwAqHY/hLEwoF5fsd62xuv5IxLEMw2AY0i8P2O5qEVGcVQCDrYYhjRRvIa5Y8ilNmB5rg8CgrUIslph3S+IpjisKOI1aY9R/jjIuQY4ztjSJnTMHhrCioIhhLFuQ8jwyGOloPgOAuUY/BkMA0QRUp4F/VmCUDQVAfTeREkIygvCiHIvAyRU8KKw7hePPAE493vv3P/53iZkJW/3f/+f/8nfLmRmY9VAQkABAUOxdADj0RxVFQ/H/A8Ix/CzEUVSzB4IgPOdGmPsmwhArIsogEEqOoRBVL2KcK4zQCgUAOAoFAIQhjAKCpOk9HuQY4CklxiHli8xpzQpkzJqjwRGSpokzTioBbFmPsmIwhgBOEYbAsdyVJWxw/JSUcrpORLHzgkXAclSwnbN1ZWf0/wwH7fOFUK5ci5IqjAqM4qgsOioIhhVM+K4Sh8CuQgMCqWY0h+A6NoaovWuWgqASpoen1Ie9J0kHn+/Dw//A+M8kIeyWhmNPbqDZ8ihLAIViDSGS5ojInmc+ZY9R/jjI2fY3jQVPMOPEkIyg4BwuKv7eYs+o/hLF2f4CBXLgUKa3cLYXwbgoBbFeAA"
checkStep "IDzwA4AMoP7xffe/Xrgox6zg+sH/95/HxAiGdPD6z+83n/fGLIas+mPIYgDBgQIWJY/hLEwKCLKg9PwgDfi8RzKHDncN09O4FkLRerIbgsKAwCpRNxRi0kQ5DxQlyCBJiM4rg4ByLYegWOymIWmuDilohBHvIymsS//BgoR//D4WCZlENy2o//CEeoZS0jnCpN2WMaYBSWj0NJASB4AgWAaQ5sg4E6QIVhWEgFACfI4CZEsXQ8gWIrDiE8K4tiyJuDQGBdCwXhuRFEiXc7oAQGABAMAA6/4PgrR+Xoqk/GWRANBsAQ4D7FU6hiRkgQ1hcCFg6mEJ4VgyJuDIbAMPx2F9P6pceIIhvCyLYeAIxjTJuSxMMTsYtgtSqYpISrhAJXQWf0/4IiLEbBSAkCwBAtAAxBsAQ4DPEUiTlT1R4Ui+A6AYvgSPuUkTIFRkgXBvVUOxdAZDgRLy/4qEkMgOBiQpoiRR+m8iYGUQiID+KIvAIxjrUgwWcpRAybJri+INMaDkOKyq4gUrh1H9POi4ChhP3OKlcOxcE1RAJDk1RnAzTsdR/DXKANUEVadwflpA1AUFw3kXEnHCSEZwXBxDkXgEPOl07xlCXIQOiiXRBeP8AAAzHEMwhAQIErEchAWUAGc4TkhTuG6eHvg8W5zwTh0GbLGNkuJBQKAHA0gCKVYBgwHckAEUQ6C3h8GKZz5hgERGEPQ9j4JXJiE8KQ5E3BEqgrKyqIjgRHYshqH3CeacrJLRBgMACAYAA0/RVJrIsoA0LweBZVAmCJVicXuS9wY3x6j+HHRcpwFitCRCeF8WR5E3B8Ix3AQiHXp44lBkucadztm3GrP6fcExFinGJASB4AAoXgSFeIoOisKggCSX4Ok3QJbOPEkIyAwUIpSk7yVqHG7OWf0/4IiLFuQsVISwrg3KKn4OgsBwoFZZc4xiHXlQnARos/BZuycOr4UwMIfFkXQLHxyA6cYAkrUC+QgFfkUx6Wz4g6MrP6fcEx+nhDlSOnYOi6IQyABFk1R6CzTsdxbI9PcpA01yaGJCT2MMqM0WhILnHCSIvAIxjEIOl4KFY4kMSvNSlNFoGgPA6cwXDED7txqoPS6oIrCCiMi5Uwtm1H9POi4ShLEguWy3xyHjteb80YYUZoNQbFeAA"
checkStep "JjFHgOAiEoci7AgQFSf4/gJGkkwoC2O5qkpS0uQODesoxztEqKIy2tk3IjGS34AgWAaR4mAEGgbZOI9iY5RVkQHuToph+SCM1QoAQGABAMAAekIJhRF+X4vhmDgAFeuozxWgXHVRCd4OhuGKbJwUUjEApAcAQLAACDANAUcQED3PYqjiQaSVrYnxUgaA+AoKgOHMWR+GHkeRc7Y+waiAHvOqiE6wdCdN00QwAHCsNQfJltEYCNAExgcKRNaIMFQVAGp8xIPxDAAEJQRLlTcHwdCdN00QwAHCsNQfJCVIcg/DmYwjEaL8ZY0AEahxG3C+McvYDiTEMGpvwYCek4bgkEGVAhWYWwtgPD3L2g4EBrF6LMmAGtY7krSQEKLcMKy+HmFkl4UQLnpSORInhahsWwIlxEoETXp+CLaKlcOxcEoBgrMwRCjbEsxhBSg80ILRMlHEORYJkqRkTpvwYipA1AAhWAKiYNiPTGMJqDJQmVcK4CV0ldBvBYWgvGfGYshfGfGuFcvYDSyDnIkzg1CGpMmggCqXtopvA"
checkStep "KDawRGAivo0g7FKyojgoC2n4EBguJKX4DkPRuGKwmlQqGRIILnkNwQFG+p8CR2ejcLhHLa8cL5i0ThRDpbcAQLAnFkKQLC3EoZxhlhFFAMAA/B8DwfDNHYWQBoTLJAcAQLAaCANAExQDlhFTBqBoKQBI3BgGAiYohywipA1AUFAzFMZwLO1wkLT3pdGFgOs8AAAlGcvQHBRFciQKBQxAYRBCspaEhgMUZMxThRDpbSAkCwBANoEnAKVIOg3LCg43EjRS28k5VwbFhKEOA0fQdBBkk3hOADKOc4/gJGEtQApxEMGxkNPyW0obkYPHTiv0oRRG7ToZxtgPDFAyAIAAaAo4glQlBqB4DArFECShgyA7HeAA"
checkStep "NzCwBYAr/7ry1//1/BJkVzrAgAAqQYfguBg+PuG5fhZCqK5vBIQBufYjEAgKUFBap8pJSTMukXLvOA1Josw5hID+KIvg5BuhtF47TWh5DrJCcIYgDBQlBXFUWQSC7XE5ReBgeV2K5X1FkyBJM6fcExFCz42C0s5ZjxLGuwpEdA0owlCwCAnfc0RByEHlFOPEZwXB5FMPAnKm0kTYLQgkEApAcAQLAIQhwAqHY/hLEwoFHek/hKDuKYB1LCzgMVqFSpkzJmjQlBJBsgS9HlDiXY8ilNkMQSALoU/hmEo4gIGufUrIBXjh4F+KIeQUg5DrJEMwhAbDgRLO8I/jPRUZwVBnXkwwKGW4YU0LiWOGvYZjZQmK5rg8CgtOGARvALAkKRLs8EsMwHJVsalQgFVsyTcLZ9R/jjIuQY4TLkSJnTMHRdE4qgIK2vIyDQvKbl8r6CS5gEG9POi4ShLE/Ia28sx4FDXsshTJ6DoDglOqMZNjvRuUY/h3AgkBCKoXivTgNLaoIqkDkyGabIiJoJg4A//BgvEzOiXM65vyUgaAqC4byLizDBJiM4rg4ByLglBellT4HRUgAJPAAQBABAUhw+AdDA/B8Dw1IzE0cACU4Ig7H+4QTihIdGmPsmQwAHCsiwiCwVB9QEky+FgeV+IZrkfV3aKHkwo/xRE7PESaFQzmnN1hMexwFgiLCwYeCNJWBENosw5hgERG8VQ8AzD4UiOAtPiPkAIFgDAaBQgCHBchAyyoUk9P+ENEpUy5E1RoJhVOqC0yYrggBOEAjWklxhHli8JyHN4qgVM6hsC4ZTdIjXssxMIyLIwi0QaOB8RSnDBfoUxjhbN1ZWf0/4Ii9PDRmEUK5ci5IqjAqM4qgsOioIIl9LA9q8RyWJ/qu1UOIhR/jjIuU4ChQSoXgMC6a90IeyWhmNPbqDZ8ihLw8EbX0/wlCaSYljqAtM2KceIIBkAxpEWG4jkKWPMiP0/4IiLFuQQTCrcUFolxWhHA"
checkStep "OTDwBIASA4AgKEgGUOLIOhOEuR4mAEGgbVAA8pKb0wmEKLNmw8h4KRPjhKJVSCoIg7IObYihEP1K6fUMY5xaiAH2GIEiLEQQBpLEghGF1S6TEkIygvCiHQGhoAtQKAkBQAADAIQhwAqHY/hLEwoFHek/BSGYBlvJvICSEZQ8gWIlSOnYOi6IkMQ9HZdWH4rg4BRBEMwhAbDgRLO8I/jPaQyAu6oTgIUKqYUkvJvImBFkIyg4BgOHGARvALAkKRLs8EsMwHJVsalwXDEDLxxqoPSSloFWei1H9POi4ChhPtQKlcOxcE1RAJDEUQWHpLMPx2F6f4Sh+A+OBaoIq06g/KTBqBoKgvJvI6TceIIRkBfFEPQeBwpEo7AbOpGHxEsAQCDJeiSQlB9Y0Ns3DmCJ3V4heMSYIxTUi7OpymCUDwHAVBMAiYCWAIhhEPRJoygeM6G27hmESloFWeCJMk4JKx6j+HHRcpwFCsMwrscC/IiC8AAAJAcAQFC7D0NA0gyZBpCcjwNBCDoeA3qo1BTnmQ8YoYwyDBDsNQIErEchASGIog0H+PIdhAM0oIySfhgERG8VQ8A5FYBgEMCfQ5AOSQGh2HxTuSkURoC+hIA1nAM6QaobNZJeVUAIDgBAwoFZZUKynIf0AXdUUx3EBYWBMDKIRkBfFEPQeBxywYDfN0cCGdUn5SRnhPBvKmGUK5ci5IqjAzTsdR/DXKoJhVOqC0yYrw5hgE+KIeg8CQCEnSgGAilQGJ+h8k5VRqspA1A8BQnDDg4SErbey8JQECmONh4xw6jjIuU4CBNJsyRVgWGbFeAA"
checkStep "TDOYpBACC4KgAAGAICgzAuAoCgkCCBoLg5AwPALEAyDpXiQamwINilA3D+OEK4sSYFTPUIxjCgrOOA5Gn5LRYONUWorwOBLBELw8AoMzmk3NFJCJsuYDhnD2OQvAjH4yhNKS9Q0klKjPiCY6hCJgkBuwo5iHYRJ6KsTo2gWBWCIWAXOMSqGi7McQwvCe3EI5QCVDsv7eQIhE6/v3c/7n/vaEZiuv//ez9v/+/qRkJ6+7/+7/u/t/9HXgYvv/7/37+3+HgUBr8++v/fv7/7b4xFI277/+/9u/v/BIVwKvv/7/3/+3+HiMCz89+v/f/7/7bASNk6z7/+/9v/v/hIjwMflUQXAzBAAYhAAQtl4HTQyzkYI4wVivDhCCrcQRoCzUAALkG10AJhSPifMfIONUWYnQtBtCELw8AV2UsQPC5wsDTDDF/EkhTMGXILV4kSSPFWXshY3gnDWMY7gUBgeJUUSyHzXeVUnorwOhaDWCAa+4GnccjFaRkh65j7MSvIIj0GkrwDBJns35VxjhMBrCKFcc4SQBgMAZIcFQAADAEBwZAXAUBQIA/FA/AsQwOOU1RvETYglAEsRCISUYX2xkeELgSQenZIy3BZQM9QhELL8oAIYl5LDRONUWorwOBtCsEQsAzDUZDEsRCISUYX2xkeELgGW98xdGpXEkxPG97oahEDWQqHn5KK+oCDc2QOAncUmw/fA+/HQzj9GdGGisuYDxuBPHsYw2BQvAjHsaAY+iFZ+x5yGR4kn5VRLl0IdF2JUbQrALBMEykNwxPdOdecaQGqhVPfcnR6FBZYPjRTimIPTnhSEnVCrcQRGETPUIB0Lx8FLyAj0kZjnFnCyu8VK6zzH3ZkeRDyXFdF2JUbQrALBELA8/wxP/78NkuMWcQAIVYmGcKYsQGqhVPfcnR6FBZYZgDCqJoIgfFKowjFxZUwSxHJ/QXGHL0DzuE664GC2d9/XghClIIaC7u8/fg//Gw/fC+/Xg//H8/Hh9QZXWB08g1C8YR4QfOl87YSzD6yo5j8QCphqFGrI3izEKT4IT2l2E9F4sheC+dg9Mess3ouSJCKQRDDmrMEZcQzD2zoQhoJ4xiBLhTins3gUPKKFOZoA"
checkStep "WjGNgOB/97v/v3t6fNgMd6+3v///e3q/jD0C97/d/fTf/f+XDYR81/39/N9//5/YBt8SLIgrACAYAgIAOD4CgKACBA+B40ggcWCIWA9CkEAvZEOiuG6AM+oIx3hQBmeoQiHFgzGqGAdAslyFLD5MdxEJBHmiESIgSviXHVRCd4OhuG4IhgNSAxhBJKyX0jYBkfM63R/K3Xc+IGxPi1FbI2N45gFD2OAGPgqBOqIMg+OkCSfILBk3glOyz4BZDoAJ9MSCorhmGWAghBQHAvu8jzEOTkknZYRDiWKpRqNoVAXOMOqBh7MSvIIDQDDB8GWkx6BTWk8IqcYYjQnNVOrEW5giMImeoQCoIgzGqGYxhzWCL55iNbghBwjG7S4zkOQ/T+KF955juUW+VDprwOhaDaFYJgYB0BwWKljMkzSHVmUTRxJ9aQeEpXc+QmBHYkrwuE+/Lw//ByXUD5fSIhXHVRCd4OhuGaaASGYYgmLaoRaBdA0Lx3JRIF4x4IvuMQR/K3XMfxDMcnR6FnPcgR8H7Sk2i//A8/PgwFpM+n0gorwOhaDWCIWAXOEey4oaISvIIDoSjAe/UewkFJPiKHOfIvB/K4YhzRoDg0WHSKI8PhcFmg9PBHYMz5fSBh8FkZAdAsLRariEFraQwhB/wKIEjgg+/7N/3+5/pGRmo7v/7/33+3ejaOCr8++v/ff7/7tMWkpe67//+9t/v3yYRm6pFEwVABAMAQEAnBcBQFAhAkhydGpXA/AcaQQOfZ8jR/OLBELgkA0iRXj+ChCkBx0DFSsswjCwZDbls8jpLhT6V86oKSoD3J01QTDHd0Ki5CGYZfn7jQ1CVhkYwYJ94U2QZJd28/HgwJxTiPMEpvw6iNE7G8cwiBbHgeBGPA+dIFjuUlISC86oKi7E6aophFAwAPGHWSqlyOhaDaFYIErF8EqkUfhzKhVkBx0DFSAnNs4wZLhl0lyyPYYgjCaQS1CjVkvxBJXLWB0mY0ZrgSEvOqiE6wdCdN00ASGYYgBe4kjjCW4Yli+VtJOfUSanQtBtCsEQsAwJHBsEsxmGVa8iRjNB8UOkeY0lx0kTBMXw4EF5kWwjJpe4//A9FKRgjFOHpBjxS8/Pg//CMUI+wpghIPYyikHRlDnPk3glBOIQHgRENPYtgGGQLGH50BwclxCjI6LsCokE"
checkStep "ejGwBIB39/3/P/9f/0UeDld3/f//83/vUD7NW0d////zf/3iNmvIa39///P/9/X2wejFJIgrACAYAgIAOD4CgKACBAQ1AAAUh6+wyibQN/+s9HqyWzrFHhB+gM0Q7AbEcMQeIJ5MhUogLIBU6V86I0h7E6aophjOcsSaBlOFK49g2B2I4YALDcfQwGGHtO4Hj6AuLYBEVMEKgKPqCFvYtlJLqnQTAWAIAhEM6UwRBizESIKx3hQBWWwOFPn69M7YdxGidDeOYxgtDgqBeuApF8lypTL52Cs4IMg2B2I4YgSTwyAbsEkKKRLhQDGEA6lRTArG0wRQsKLKC4sh8BEUIkwHhoNTbCmIzhOHcsonyDkXHVRCd4OhuGaawxKbokWAHLMnwWlDDRBKIodgNCOGAWGQTAZM8vxmGuwESIKBXYsUQND1XwxGTd8vJkwJlPCcsRBqoE4qFrqiSEHp+inR2l9RolQ6hQDqDYQg7CUoQ4JBe6pYyiJKqnw4BLAkghcJab9RIcBzCMWRlHoLj0ECQ4rjCIm5Yxk4Mu8gkBqL4XhHNqa4/PA//DYYRUiZH/UmcQNBJDUXwvChJoLj0E8QR0JXe4RjqGc5wXHas8eYyBpOVhcyBXIt6UrT//F4//AvHGWcBhnTzO69wmJRnIARvnoENVAQQAXBEBwZAXAUBQIAwPAgnfqQ6coXnSPYajNGZYCo0roKSoD3J0KCckQwG9QE2IaQLh0DhGUHwgA3FAVe82aFwarpNBTUPRwBpDJGzeoHGrL2QsbwzBLGsdA8cBIMlwR+SJ2pMkmd6XkofmowkBNMEawdhaOTDWcEGoAxHEbEcMQeIYZgkAWQZjFRHdpRQKTW2bkvplQoB1BMIwdBbMsViCFU1QjpVAPM05IDzrjqIhOcnQXDQBPR/AHJEsRTOPviG0SI9QoB1BcXguOKU8wwkF1TcSiZBc5omTfj9QFI+gM0Q7AbEAPckZwRCBb88y6QTbMZh4AchZPwnAeypHS0gbBtESPEaQdADCcXA66oQhwTC8gfCesoqhpGm+13YExDjpNBTMZxEF1ToXgmA8fZPUNHmFoyDXOo/k2hkMQQBXdCn8JovRNH8fRUqaO7huFA"
checkStep "fjGOgOACC4KgAAGA4MgLAqAIEA8DAJYUwxBOFoYZh7DyIoZhjBRJWIsUyIHlbE3ijVSLIUQ8CtDsRwxAWAoTBVdYNCxYOpcPIYx3BfDYuiGTFJiwsuYDhFD2OAJYUwxBOFo8cBSLoNUDi6HjS0OwxACQ07JKxRolSG5ocjkRcsyGKDxkWgFAxLWHodgNCOGASIJ0FHEMmyroMP8/QHrtA40kDe3DGTpImKNRJKNMApLhOCKKQTAjHsawCAdKYpgSNkCTCvmK3DoskRXWVJKH5Sshsyy9goEcQQNBJDEmg0ESJRNMBi+pEhhnTGdZVlockSR1vGQRY69QaChdoGmAR/UiwwSBlaIFmEeNVuHwzOBeWHwnFWDJ9YUCq+5dYEmfK/CYY/f/9z/37fgSosS/9/93P/f//5KR0M73/3f/9/9+2lELi1f/f/93/37fgSosS/9/93f/f/vBKhWq53/3f/9/9/nrERzs/+v/+r/77fgShsS/7/+7v+v//5KD0M7v/7v/7/++2lcIi1/+v/+v/77fgShsS/7/+7/+v/vBKFWq5v/7v/7/+/nrMQzsXQAXBEAwAARAcGwFAVAECQpBdEkSA8DA8QCNyU70tztCBUWIcEq8zSJjcUuRcLtiAHrshSJNfsEPUoAnGoISJp1JFI+gM0Q7AbEoXgmA8mRVHzUw/F/Y0vTZj+GbF6M8dw3AWGQbI7lweGBHkOUuTlNeSU+oMw8AjK4IBHZoYS4kQKJGMT5Ww6iNE7G8cwiBbHAJYUwxBOPk0uCvZkWYrwoEtDsRwtHSTIABucIXhOkieJQUfjUL3CoQhOk3auncEq8zSJjcUuRyI4YlNUGiJtgSa+YRvANBsAArFUtwhBHZ6bsVokEzCcEz8wODrTKQM0Q7AbEcMgeBaCY8gVDiDYBgOFsWwDHZGEYhLMqZgRT+l9JI+weICKIdBFKUFqNBtt0hiqFyVYgirFs8x/fA+/HA//F4//A+/Tw//CosRbiBG7hoqhpWaMNhI+AXYsUw/D0vQaLT5+E0XomDXOMOq8RqFWG4ggaCSGougwEMLQXHjVcghuMST4pCucoS4ngTB1c4Hi+Tc5wXnhC0DTHK+JofhCIGswyH//N4//B8/Hh//J4/vC//XgyGDF+EUzhHNyrpx0YhTB0lRaCVMw1PRvEIyensL7huFQhCBe2KcPhZB66YsiDMOSQXGPVwKJPaKDcKomDXYsUw/D0vQ9OT5+E0XomD/QcUgLH+6MUgCIKb8JouC51M6avxpAWL4hjMDCsQXGpJI6lAR27kd5WAXYUzAjmU1ozQ8h9Q8DxxCMaynFRv8hbdyWhbBEUgCFqC1mgBKuvMwoECVNM1SjpJExHoLj0EE9SgIxryucLgLMWKQ2PJ8Ul7YSfB+h4Yh+ToAiyGie13YrwtACKYYg0FYgi7Ly+9wo8RfBKUI8kAPtJwXH/wUP0aIhsgGOvtq5034TQJk7J"
checkStep "hTFoBYB39//3e/9fH6gMx7e3//f793/vYF0SP9d///Pwf/fHLl3KY39///e/9fH6gMx7e3///793/fZFimfpoNmsYiCAKWYbBEKw8AV2kNRPC5wohhifuLQ+A/OyT4OhmGNEeKsuY3gFD2OIVA0TwvDtIAA+UVEYYzHytfhSy3cA6/QLhQDqD4ugPE2Mln4BUVkQHaa4NBwCAlpcp5ny/h7hh2GEEuIIQpgjDXCKAkBIDhrACAYAgIAOD4CgKACB4vAYegKbymI4AsxSYJ5b8hyCo8EVRCd4OhuGaa4oDfd8jxuTqD4ugcZNE6zkTYdxGidDeOYxgtDgqBeuIzhOHcsQ1CjVkvxBJHZUHwBCDCIXiJD0HQeITpqlkyoySPlXHVRCd4OhuGaaArG0lRIKJxg/Nh2CXM74nS2iVGOQYqg3FglByMQHAaCIjh/NhEYpgaGqvcShjN6+FSA6d63pVVRJijUfxzI7y+I0golQ6hQDqDYQg7CMewCAkLRzo+MhLaqwsAjVgAESNpDgyGWMJOD1FGZFlY2xPlJHUTQdB/KEmg/Luc4rDMNRLGrU0Yx1CVNMZg4MGy4/PA//D4nSUghFTOYaiWM8TgHLgOA2ewDFXe8/XghFXQOOtNZrSDGHG8DbyBrU0vayBDUcfJfBNWctg2WqaYyAxZMkx//B+/TwPlKLTOYyQ4iZHsZS0JNjMkhlCRJ6z0UBARbMZxEFAQxCBMstAEKwSMjn85QwBmM4dBObIMgvFOgw0lnE9KCdorh3EMXw+iTB3CeKsuYDxuBPHsYQqAOHx1ipBPEcgw7CzPoshFEutMW4TQQgMBrCKFcc4SQBgMAZIcFQAARAcBQIA/FA/AEcAcQSnjMMvOqiE6QXD89DCjQiC9QiG0jI9QoB3FsAqmzjCHIMVw3BNvYugcZaGp7EK8IO0eohDnCuFsuYDxuBPHsYA8cRnDoLjwAOWIEF/EkZwGDblMYJawQhsFrMcgw7CyMgWSfCClkvxGDblyw86oKSoD3J01A0lx4EhokEDOSIYjeIK9FNI9QoB3F4yhvODFq5U3IbxKDHIMVw7CIzgKRfCaJkeQdA3FoXgmA8fZPUNHmFwlDyKJHSRjPB1cIX2eobB"
checkStep "kjmMgOACC4KgAAGAICgzAuAoCgQAg/H6JIShSNmDYGAF4UyyxiJHOQYqg3FSsQ0E+DIUg7KKUM5QNBXY04AnKm0kTYLgJLSW5kENBSZcBpiS7kVLSi45hlIUgTJLHLgwA0HQRHpOEK7ew4k2DbJ0FwcAzA0LhiAeW4IQOhJHOQYqA9B4HwJlUE6CYOgZAsMg/ASSIUgHOyMwZjtANIoXgkA+k4TBRLMMoBROBiW4qjQkbB4ZhjA5EgpXCmlT4HT3BjUkZoBhBBuLAqe561JloNTbCmoeC/BEKwpBB5kDigKuhkTg8BO2wljtANIalQHDPIiCULBABBcFQAADAcBQFAhAEtxkFTUARKksyJJzBALxUySvECRZ0mgIyeNN4GUdjsFrMcgQiFYZgRk6O4KHTGEkiJT3AijcFqlQoB1B8VyTnhDVUansaRSEPPglYKZJEF0HQRnhDjT6C8YIbxKDHIA7g05AKRazignODp+iOZRDSPEawgA3FYyQNnyAJFaPslQXAQ9FdyUJihMqdJ8H/BkZ4GAZ58w53wjhhDtESPEaQdADC4PgfAkDY/QZAaAIL3jBeoI6khMFN2PA"
checkStep "ljGHIOACC4KgAAGAICgzAuAoCgQAgjFQfAFdci0CKDPdk7ewfoxJ6CYGAAAApjOu0SJ7xwm4IpRSW0ApET9lmY/Zi2MtJYiJKOppSkxfSRKfoVkW4pgHyK0TIKx9gWCpHCNoOg7CQFDF4QuE7U02yzJJZc9q3TTs/MRbCmoeC/B4+gkASSIjBtY4yReiGEhCeUY1guMmORPhCCTOqbktYlhDEmK4dB0JwoE9BA+B4+gRFOb5IneI3DoJgxDyYISh5C20ElglCqZ8RwZLH5iw0SI9QoBDCcXAUxwcBVvkj7kS0mpNBTUPxOIdO4+gRFOb5IXfGGPIjhIFmLknADzEs6jw0EhBMXICTShtE6CYOgZAg/ASS47gHOyMwZjtANIoXgPJ+UIMCXYyJsOgGAM9iUPeGp456geEdHMSxDHZG4sxWgGEpHCNYQAjkEBi/AKU0TheBai4rVPFiW4qzWAm0Y61WgcCqnQZBJJ8dwAKeW4IQOBsV5wwkjGEUqwpCfSoxh/HbBwWlVKFEWHQHDVX8ggzGbBaQQQF3QU5hLM5EWHwSBNfcjrWCxis4gNKeMxZp1BNImcQ0CDDiCw0LOTkTYdAXOsRpnSUAAEEwVABAEBwZAXAECQLB1BMIAcsAVMUySDPU1wzJl+mE0E7PTwETWUPRIKJxYsTNnyA1NyWsywBCTFAgjnyvI5pln0J6hxkgWLPpi2MtxkF1TsDSnDmMUzpMQSh2DbJ0FwcAzAAVMMSSEIVvUBT+F+DorjCF0J6hxkA6FoJivW0J6hxkAqZongtXuedKgoFu6wjl6KVToageZ2HOhgHE2o0mIeS0mpNBTMZR9EaAYLHxYUMb4weIeoI6khMFN2PA"
checkStep "J0CMhLAKA4KgVFCA4QhBEgfACFYCgvAQlBFBYzj6F+Sx6IBZIHgyESWM74WxvlTDHMWbogh7DAAADi+/kXZtyuixF1J2LsjocQPm8HlWMCRNChkMYIKx7k8DZBGFYRgTAmIQCDpTUvYpiRIqRQ+E7IiSI9igMcVgyEhXyToeRUi1AbCSEoNg8AuGAaCALD0fAbMkjwrFplkfycL1Iowg3CagUGpbRPjFA1OWboShkAwRDIWh0BG8YtkiJ9ZU4QNCDGSZESZrRWgGBWE4EggDQsCpDM4RWIld88puV+j+LGhoGBPcc5wGjfESvIIDXFsxoPDvFy8cPoEwTgeAmAYHgvAgaCKCYWE4ohTIErwapXJqRYwQKisAjCaEIXgTAErQCk+BqRQhBvFEbRDkyIdLOYU7YthlEKYAHNAxKQwJrl0i0rIZhaIUnpHU+jSL9XU4QNCDGMiC9Ekp5cQKiQCZBaEYRgcBOBQgCxKkApfgCHGhoGB/PkPxLpCCuzIIDZHoqQUmQCUJgqCRZCJwFFvFEbhjAqHwTofENEOHElAAFAcFwqCBAkFwiA5CcowACwfAhCMRwEA26Idi/QlQIfidEiJ9nolxagNBJC0GQeAXDAxEEcAiVIdi0ByC55zIi8H9XYZlLHyRMoolRJgnA9AMBwOAfBAVGsMQ/BFB8rwsIQ3LqhJ6laQPJKCl/o0S/FFOMCRNCJLIjg5EIqifCSMZwi4IvKGU80YvxBjaHrNskQBDIBisQe+I9CXFERh2S0HiWS0AQHjXFDFGXUOIhhuc6eVCJ/R/FFOMCRNC4lEXFERxXuBF8lwMGTfYOBtFgEFRH6R0do6iLH/J2bQYEnY8lzpKXW0PMUThoMUDrcnR6FBZ4qgQS+HOigvEmxQYAZE4sjJa/JGTs3gGAaLoWkzOwJHtNcZxUnoDjIGiMOolB"
checkStep "L0CGJLAKA4ghrACAYJhKFg/AuPIhg/BeEQMBnKkfwMEnAIhBRQUa7jwOCVE0MItjJA+CYZB4QkSb4UjyfO/5hn7VMR48yHhGCrV2RcRopgKCeGoZAYGjZICZ8GJ/QWgRBOBYiQ8i1AbCSEoNg8AuGAGPIJgTFAqKAAwApjL3U6HN6Jky2kEDpDCOkq5iw7gmCqI4ZgmBOm5u1bkAK9KSOsZY5gbDSI4fgXLQEIjw0I4BS6gmCqI4Zg1LAhMgRHCzJgooLKccOY9Q9hYEbNyCMKoRgTARBKB8EoHgJA2B4LAomhUHi4ASloJizIRNS1cRopgKCeGoZgFQGDAuM4oBhMsDhfGTjaN0aJLwogGBWEIzhzIRNSOsZY5gbDSI4fAI7gYGOEhLDSY4xBFOUVIkQqoRByFYeikGhHuI8OopgKCeGA2j4EiqN2cIXjQGGDQMmTLNgyCMKoRgcBOBAHBkDw0EvFsF5cwPioAFEAQBAHMcFQAAXEURwzALJUpA+D4HgABeEAxEI/gJOCHZjBVPKDsCIUQJgeAmAAu2IRkQG3AyPkFYUgFBOBYigKOQNo8HlW+TsCYTQiAtBkHAETQTAjHsxw6FwCIHz0axZKfvY6CTkgxAqK402Kg8H/JuBEQpXRyhNDLHcbQCBtVAbOEyAmLoOTPoRIpWC1kFYUQjALCkLwJABHIByfi2ElAeC0DwEAQNDLgcMzYA4ygjGCZsCILwoALCcCQmDnRgIe5P6v8noMQyhNDLHcbQCBwlBHNsHRIDjB8IYFQWgRBNCsIQuAnAAJQczxrIohj7HK7ka5qR9h2E5PKt0fxIE1IAtjEdhvEmxohDxWmqU0g0EWcoFjyTzK4shwATVYgoiUhaisse4qR9h/E"
checkStep "METxAIAWV4QhBEg4EyF4EAIUgJCUnQ1Ip/IEklTKIathlD+C4fASnQrD7QaIUMIEiaEWecP4pwoh1AbCSEoNg8AuG4sgABeEAaLBAwnqsRDbSWEKJdwHigL9MGqsA4gxaDVKkEQ6DnK8fQIErEM9haEqeQmm3I3D6zs0IpSJgeA2BQNBpK8PogglE0TQkChQ8mgIIeidOYBi/BSVUQoAQGgMEuCIAgBAg/ACFoOhDimAIQAFBAu24xhERZeyPYRgMHOj8KJ5wmhTDqUogh7DSIgrNecIRUmn8DWE4EgJCcyR6EzQEGxJGqRI00Hh8ELVWDsJIRg2AyD4aAwyA1E0fAbM8aRaJztkQQNCGMo6zDkuF9MWAoShCGSCAyhJKmUb2aYjhzI9ZSOsZY5gbDSI41Co7gqN2cYwTeitGZBaE4EwDkSAPB6BYCgdA+CALDUTQRAJE8PAcCR1GbOelkFYUQjALCcCgcAKTIBhkFzO+RcwYthlEqUogBongUHiiJ1G4oB7qEywOEy0EjI8QrlsAjCaEYRgMHOj0nJ5wmhlDuNIhg/BgTIq2YzBCUoagBDeiYdTIhbFvSyCMKoRgcBOBgCDu4oqgfQ2i8R4BSBBAsqwhCQcCdIcCACFYigKOwXAQ6E2hoGk6TxQKGECJ/RpF1Is8YWx6hrGjG2EkIQbAXDcWgIFyI42wgihCFAyAkhQAAwfAhCUnwEABCAXbkISIjbA5HyCMKwiAnAMRgtOSn4PUJk/ErB2EkIQbA5BcNAgcYEIQVBpVML5TQviNDLHcbw/AtVgjGCZ8kJLwoAnAGUUC4JQPATAgIFyhJKmUbGDAXGc0wuKhMWBkFYUgFBOBMUYzwyB3GkQw/AweEnQs5YPQWgRBNCcCYQB"
checkStep "VETyAIAWV4QhBEg4EyF4EAIUg7KmIoiDzk4LgRCAAWINqJOSDkeE/Y+t8hYHxQlTD1OWboShCGuPI9h/DSVoFhqK0oQOEKRdRKPRUinCjGWDsJIRg8AuG4sA4FpEi+RxCRxIt2QMA8CARQci6cwCEtIudkbokwSjkKlA6BYCg7IGJQRArE8CofgCGSfA9EkqwQioEDBSD4FgVC9DKAkBIDhrACAYAA4HgQBurQlBFB8rQ9CVV8+wIAec46jFB/CKSoShCGuPAOZJvlJeyPoehhERJGCkGIGgNAGB49hZIQ5AeiInz9gJC5GKJI/gFBOB8LYNwmgEBaDIPgrBgYCClIllACAdM8gQ7CvWEyQDgKLbNyCMKoRgFBOBI4Ahbc5wrlHI/IKB8EoHgJA2B4LAoygaCKCYWkXAgVNkMTOnyIJLyNUS41gTCCIINFUxzioWDZBGFYRgTAUYwWENQ2ZsU5gRtj1GWSoShCGgjA6Joeg8Wm4BcCxaJu4RJqoGNESkMJJLwogGBWdYIRUihApBiBYDgRAeBAXGUOwNHLCcCg3C2icOYpSuhXDOJIgAMYwTEV8sIiVTpMaNkFYUgFByF4EAyBIejtHG7IBxHjfB9DAwqCHKMgAEnQHCnAgQBurYiAlLMTyXAqHYlgMT3CKENaYTQiAtBcNwZBgTHCl4FpEi+RxCRrNQlCEBx8Gp0cR5TwCEtIoRh5NSpp5U4k9A5GKJs0IpSJgnA9AMBwXA3RoegMC2AUCpQUBgMAZIcFA8DQoA3VMBwXA4kFBE0Hx2DzSihsrINQMAbA8CwMEwRGLWeS8QokwrB5HsIwJgSIrB2EkIQbAQMBhSEQA4Bh2FCZoBwKgtGZBGF0IwiAnAEcglVucIHxgiRElAeC0DwEAfBg6BOZJvlJeOJA2j4EiwMWEdDILwogGBOBUIKNQMAbAMCwLAuMYRgTAlQEQgnICfZRQJkZF"
checkStep "dkJGxJAKB4ghJA2BYJhKFg7ISfAWW4+g4ESV4mg+IqqoWgrJQ9AXHo1hdINEKGkGIGgRA0sYyx9g1AbCSEoNg8AuGAuOISC7Qg3CC0EeI1wUCxFsAxsKTx8WqhQxghApBiBYDgRAeBYlg3E8WQEkzBiNoWAlHk1wsMrUaM0PoAQGgMEuCIAgBAg7D4IAbPgCDmAF1I1QICxGsjw7ILzc36i0uiYA2AYEgXAefQhBirICSti6FiLoWAtKMRwtItamc8LYNwmgEBaDIPgrBwRARSAVCUYwKLTgwTInn0QsEVUjGCpGmSEiQtAsHpQx4joMDBiBYDgRAeBQlAFG8WQEEczJOTtizBiLI2gaBUlQrClH4MRjh+BWl4aCxMUOQcFu8EE6cAzMM9hoJLV6HQTE9G4MxSl+BUooGSPFAUCwBDDBsBwIATAsDwSCVKA3REOQ6D/HsSwbCwyCfDcfQSCxJkqwEHZfULw1EaW0+YWxagNBJCcNwZBpCACQYzjtQWTZCEdoGH0MJVRqhpEhIEXQsB1CsAhHLWmpZFjmstQzTNzcNZvR0h6KFAyAkhwVABAMAA8HwPALL8NQSCgyBKqIuioIWTJQDTNWBsWpeRqhpEhIEXQsB1CsjgmFmiJjH5K8QwDRREdNZWxtg2HrB2EkIQbA5BcNAkdwgBRQsKRlE+SYmhrN2uIbDqYotgqY6CZXirYkqpMwri9GRHoBgmI6NgsWC2IBk1R6CJbDpJ8zYdSMkYKDaEFxYGrp4MBChJQjMSwzpUKVTihsCIVWVMnpMBimR9FGTkaYKRICxFEbQtAQVCtKcZQ5BuKImhVMKBJXEqZodheLi456lrYsz53wng6KhToBg2CO74PDNLU8QmpbBtPoxhSNtPIHgPFKTIBhSapWoZhYQabY5jMTyixjFXWC1QgFU1wzJ5iqm8MTnHvt+NUXhRKeWxjFXWQbLaT56VfhVNPz05xbrbA1Vaf8qJWzaHrSUJx1EuKocgiKjI4LhrNFNoBgeDqF5sjZkothLLvKafMigGHCQYzzgCSToFzLDaWIjHRpsSj4MFN+N8ygRK8YRzKiSZeIbqeZ8JooxIiBF"
checkStep "f0CmINAKAoEgrACAYCgdAg/A+BYZhvBCEQlBFB8rgNPqX49hvUCWZEgaBiIQ0kTL/CONYJhCGuPwRAVDUPwMCREYPTijbF2AYEgXAefAbYoejOPWt1YYiQJhXDGJI/AFGsFpWh4CqFweGRT0qR8IzIuV8LYNwmgEBaDIPgrBgKDWGoIgfFGB4FAmZQOAowgJQe3Yfn0IW/dr45Ztg+BJLeN4kgACSTBKMYQjGICEQbDpnaNIigWTnWSNMlIEh4CqFQTE9G4MxSl+BGDIQgrQ02QrmfBiIwZCRTWqca5gRtj1GWSoShCGgjAikAVCUYwKLTgMjIqRqhQEqFYSy7hhApBiBYDgRAeBAXGMzQ5AbYczh3C2icOQcB1CIaySl+B5GeNYkAVCUYQEkaFiLoWANR0bA5As9QCiEH/C6HQbDta+FIwgZEiIQaCVM8UhcAJOuVQhCRT6HwJmWJNGAQBAlAcFQAA5GMBwOAnEEQA8HwPAfDkfQfEBC8IgKDKCQLNZfYEgcIzKuBcaQSCQGFZfcFhpL3A2VMEINQMAbAMCAooioIy2sCoeRqhpEhIEbQtA7IgvQ3Nue0+4GwagNBJC0Gw1AQlBLDUTQRAFhMCAUYQEEnn0Ah2GaZJ90KABGkGZWRqhpEhIEXQsB4okELUZaWRDkrG1HEIgoR+0o9nqH7BuBcwo2xaDVKUwAcEQ1AZUcdAUJwiDrsYCkANE9knQG048kxArAWnkIZ1RqhpEhIEXQtATSEtCPV0TwvD1iUvTaLX72DMiooxQg0AxAsBwIAvAoSgCDyO4tgIIQKJzj2b8+LwQkFxFEbQtAQtINcgwOqxs34uxcDBGMjQEBhNIARql1JrHuaUfwYABC8IAk3xbKfh+Ec346xcDBGERgrCWxgGHqSYkx4g6KjIQjDjUklK1S7jbA"
checkStep "gkJGxJAKB4ghJA2BYJhKFg7ICHIggRCssw9BdIcjQqC3EULAqH46AtOsDphQxg0AxAsBwLAciR3JNKal0YoWh2AyD4aA46gIJsDB1D9SzERxlE/zyRZNal0a4BUxghApBiBYDgRAeBYlg3E8WQEkzBiNoWAlHk1wsMrUaM0PoAQGgMEuCIAgBAgfAWW4bg7DcEQ1A1DMjQEB2zk44WhNAGB4Fg3HwGGq3ozjVbNGmIUS41gRCyPQhBbRqVIugaBsnR0EtaEPyMibF/CWDsJIRg2AyD4aA4IgIJQlAFGsyyEIzIiakaIEhaBmk8eYIQagYA2AYEgXAwlBzMUOwGG3c4tgtInDEXQtAimsUpfQuhXDGJQlAFGEBpWh4CiNoWAtN0q5XgZEiIwKGaio3A5ASc0PgaGCQQ0kGDRNoQhGL/CudQTE9GIHQij+BUoQ0k+B1QAQJAHMMEwGAjAMBwOALJUpAcHR4A/HsSwbCBEMSAWW4Gh3H0WgcI7NiOMaYNwmAXDcWQqAgAE28YLk1UmARHqxBNTSVkaYKRICxFEbQtALQ4EjlZaWxoJbL0MzGPVEd9YdS0h6KFAyAkhwVAwfA/A8NQSCzQgNMckxilnEPEKJ8awJBBEMSQ+B9RAKqIKi1Uy2sCoeRqhpEhIEXQsB1CsjAEYRNJRzuBwJGXW0a7GwIi7GXPafsGYTQiAtBAXGMzQ5AbY0zB8WwWEZb8UCUjUennE7gGzFYIySqhpEhIEXQsB1CA5d8myWMt2eSc346xcDBGERgGH2ykap9RuhSCvGcSwIBQ2BvFEBBEDSbDl5keSNpoDv/GzFYIySqhpEhIEXQsB1CgNPabwVBrYqrQbBfhiOwIDPOKaQgF1kEN7GAnY0sSrtbAjIubc9QgBRE4qgVMUlwIDPO2bMigGH2yIOFnJqr0Xo9B"
checkStep "j0CVEOAKAYNgrACAoNg8AgYCGPYAhFGCIYkAsMQ/BbMsjxrFQhBnnEoRDkKLpGmSEiQcB1CoVhgDmTZMgHBU9I8SllHI1OWbYJhKFSC4UBAAgBSHXupEQpfUviQJJGWIkOI4QMlBNrHua4RgtGiiYjhuQ9ZSNMlIEh4CiNoWAO7oVjKQWt9AJ4gHB2awVBxMsxAvm84QmozB/I6zQjDvWQPIPO8z5ewDkbJkDgiHSQYLTTlNGSHgXTecI0UtifE9ZKB8EoHgJA2B4LAoyglBqJo/giA+VAoqAAApjOucTJb0om4HZPijksoByOncDlEeN4kgACGJY8loR/Tap8pZVxlk9KOUYhBEbioWyB8KJZRJhXDOJYkAYQjABUow2FZb+noKmuQvSSNMlIEh4CiNoWAtKUewrJOTsUpfAtN0YpgwDkDG1OWbYJhKFKYAqSoih8OgbOabZeUijdO5GeNYkAVCUYwiDTT8WwWE3fOHI2gaB0YxdrBbRZWVcJZviBEWYAuMYmheOUYQ2BvFMjRPGbR8U6jg4CqFQ0EvlalM+I3QJhXDGJAqEowgsDeLQTEk1SCIdhaIETZQjHBGzwZDBKEGQEkaF0qgqY2BpLkXWNVGM4HktI3DSNMlIEh4CiNoWANR0bgyESQ0KZ8hHBcVQMDnXkwgGH6JIShSNUewjDyB0P4cA5A8WqpyPCaVo8AtNKI8LAlJMFzbJFzaI8joPBNOUzQPBRKUqhWFKPwZilK9DYIjGFNVCCxZDBKUPgCFas8LogAtKUewrJOTsUpfAlJENxbpWJ0YZ8x7BAUAwaAXBEAQbArHMGQgAQVCVMszxfGvGowgfQ2iMERcBxGULgrCWxMigCNOz9b4PxqiLJ7VcowACLMgLD8WQsFbRGLIugYDqFQMDM/zTpPBjLKHoHDtaEPiGHjD2D8nI3QJBnEEQwIBQhBRRo8gcVy2sCwPIbRGikaYKRICxFEbQtAuKIhhVMUeYERLDuWo6BFaaZ8b4GA"
checkStep "z0CMhLAKA4KgVFCA4QhBEg/A+BIUg7K+CgjAUUw2jbF7KiBYDgRAefYGCUZQSCq+IKyWgdEvDaKoehuIGIA40kDCfEu50lQRBSY53ipnfEuVkb41gACnUWDsJIRg2AyD4aAImgACGJAUPSxF9E0pRkEPDAaXIkhGAVW2akFYUQjArOMkIFRSghApBiBYDgRAeBYBgOF4lgsDiZQXEDEgGAac4/hqC2aY6wWguFlRqVkOopgKCeGYjhOCKKAdMUdRblPGbNaEYRgTACOUDpEwTgeAmAYHgvAgjA6JISiFKSJooAJsU+yFRZEJ7ATrMkobRGF7OEQgifmtYgQKiKL3KGCkGIGgNAGB4FAkdQqEDEUUg1NdLuVcRopgKCeGAuMYVjFBOBQVB5ccarMyvgcDlEeNIggRCwgBPREyA1E04w5LrbWS1tIFRWgRBWE4EAaAojh2G2eQNBILkPP6ScroDzsFdRMQYnRDiaI/CAQBAXBsqQAAZBsIQuAHKMgA8HQoA3VMRwEAnEMSA5DY6itHvN2VEDwIAW+o4hMTkSQxExr4XzbjJB3CeasGYTQiAtBAxE0EQwBzpEQwIBwLBhhk0YSwFh3BNFURwzANDsxAdEUUw/Frk8zROE0AJnyhj9DjIuBUC4JQPATAsDg8BOCIlgiC3TsBwIAwLBlDEXRSDiBJmibSTCeacR4dQTBVE0MAsqBMbSGL9c855eSHmrLzWMpwABypIjlbO65QXiiC3TOckbokwrBeJNi4pB"
checkStep "5EnhAIAGCYDgRAgVCeTY0g0cipJPgrBw4BxJsAgyBSH4ZgTAhFSqUCoHg7ICIYkAyOYamZVGIszI9hKCeGYoi0XQACPRoDVtioHxJOBEWoAQGgMEuCIAgBAgfAefYGCETgFAC7I/gwUWI4EA5TsjQMpaIbBCFUC4JgvAWW4bAUZQSCq+IKyWgdEvDaKoehuIGIA68AlacawXmPCmRIigoh3KyC0IYiQJhXDCIcSZNwmgEBaDIPgrBgxDWAYrhGBOBgvJii41yWgqntQKB8EoHgJA+CAVG8SQ2BxMUOQcFpScSQXEBEMQA28IlieYyEZGxtiTK1KOHcRopgnBcZwiAnAqh4kgACwgBPRkrRIDWNlyo1QWgRBWE4EQNkAc8///+/3HwbOQju3QAbAMCAsSwbCjGkmTMN5BcNAMeQcA3IoOlyBOdgnBYzjtQ0xzHvxBpNSVYShFIC55pkXMg4UykNwIHx1j5GCMIiwegcDlESqUC4JQPATAsDwXA3REOQABjEAKTJ7gYGmmZjoQeCDZgAQLGXgUtymj9AxJyCMKoRgcByaYeikGgqU3bOc82YgR0h0HXEeH0UQFBPD0MwQFpvAVrkrRIjoDZBGF0IwiA5CcCQWDXrAlakqQLC3EEDSbD1YMpgqUwMtoDfauBl3RmMbucvB+/DwxlOi1k8FK6wdjrHzNeaUAIDQGCXBA/A8+wMEiJoJA5H0HR4IjEAvEEGSSjJBXEeH0UQ9CDEKaEKwEALL8NA8SQ5AxVEGSqIVzmEcR4dQTBVE8MQzA1L0FxABgrFWsAlacawXG+4FO5JlADiIIa4tgsANCeIMRokwrBnEMSQ+BsIwvGd2MwyNy7JNPKasGYTQiAtBkHAETQTAjHs1QaFnO0IwJABEMSA8SQYIJNmEcR4dQTBVE8MQzA8fxyKrkkjwdK5QIwgTTlIaeMi4GQJgnA9AMBwOAfBAvEkdQ5AxVEFxhInE0FxABoKhRGeSZzx6ksANCaecR4dQTBVE8MQzAwlBzMsIAUJQ+EAAId0XpdOdEvem9MFVSsbQJZu3c346xcDBGMjQEB5ItsbPw/ncOdYuuMbRXETKMQwTJvYAR78R0OS9DHYc346xcDBGERgDCqJougwE65g0EWJJ20eg7JDMYMiTTCJ6mzYiIL5GKJ8awJBjEAVrEy4GQWgRBNCsIQuAnA4l0IinG"
checkStep "60CmINAKAoEgrACAYCgdAg/AWW4bgABeEAqMIJBRRAAYQ0/n8KbT2V8QYvQwlJClDyNUSQ+BnXkww7D3Y2C0hZtyOiLCvDaKoignBaGoehuIGIwMGzQ4axUkHCOJI/gFBOBQpGZEcaweBvkeRIwgZEiIQRA/KYDVjhTDSSYUBnNEowMkPCkDwYH+18xopyrk1AbCSEoNg8AuGAqM4lgsDiZIViuIGIwMDk7xLLzTsk7cQwlyBOJIggzLSYwiJvbsvzIRzNMjg1IKl9R4WRKjLCvDaKoignBaGAXGMzwMG9YsIwJAmToqgZJkmQsppING+FUS41gTCCIYkA4EicNCZgfFO2YrjYWGM4JiVThEaN8PJLwogGBWE4EA5AUmwYHQlAxW0PRmEu4gDCSTotD1HCEMFpxwLiWDdYuuMbxAhUG/IAQBAlAcFQuBTAcSQABwfALLkfQfELCcCQgAPCgXCSaMJ4iw7AVE8MQzA1LQXEDE8SydKZpIwgfN3TaeMi4GwagNBJC0GgXCyOIhhuIGIA2jMGYUQjgmHDRURwzANDA7RcCRIjbAZBGF0IwiAnAIfi/LquYNnXSuTZMgADGIgnKypUio5RRjRE"
checkStep "F1C0AIAKA4KgAAgfA2VIGgRAQMBWAIAhwOyPYhgECOBsFIUQJgnAWWYAhFGoSg6RqqYgQRi7DuNIhgTD+yAlDMzyTEmacP4dS+hTAbBWDsJIRg8AuGAaCY8g4A6VY5gECGQYhBQxFLUsehTN2FJuU3i6WJBGCkGIGgNAGBYBgOFQ3BVbs5wgn8EbN6itFoEwTgeAmAYHgvAgaCqEYShBCUxAZrk5QOJBfCJkVIAhDFGQISBaAIVjJDyAJak7CtG6WUGJ5wmhlDuNIhAVJcC4BiDFGQYhBoIg8BqGYhCweEnQs5AU+SPS1/EaIPx1lZLFg+YMJJLwogGBWdYIRIhhApBiBYDgRAwgBPRUtxmDW30t4WRWgGBWE4EwvABu7+3f/32/7al3FZ6u7f//fb/vIeENWfFAcFQAAwfA/AsrwrNQMBNBI/gJOCT50BgiKEKRiC7kWBUnoex1lZL6iYHhYSu/YeEolkNN3ACl0SI0g6AGEsfYVxlkQBlAeC0DwEALLAKHYDjZWqWJRkwMWEdDI/QWgRBNCsIQuAnAMRgHLCj4yi6AGEMJoEyagNBJC0GQeAXDAxEMeQcA9Ks3SbOLHkQwACLMAHNoYjQGPZ2akFYUQjALCkLwJABHMnCXU8TQmB9LMYRjCqDo4zkgXGDK2DUC4JQPATAsDwXAwSBVCExxkCDEoKhKGktSmDnRkTC5C4qgdHyTpRESU82oHRqG1BMIwCo9DpBiBEgwhCLMgLDOa4Hp1XxQyCMK4wRyhNDLHcbQCB/DAVJUxwiDTTsBwIA5CcCAAAg0RHXapE/4TzwmJI3guQ1Eb2ULh0DhGUHwgAPUEdSfL/jiOskJFVHmrLzW0FxkCDEc/x8IwVBdHclTtLh/83RrsbAtESPEaQdADCcXAVG0AQdBhJ0WwDC7c8nRSG5dY6jrN8/Hg//BEdgHLyKtCo5xYi9DrKuksXxhCLMALUAXGcdweEnQEmxioPBZBGF0IQuAnAs6wQCEVx3FFbclz9PDWUHYSwgiXGDBSDEDwGAvAA7RcCxmj9AZBGF0IwiA5CcCgGMDKKhA"
checkStep "GFTjAIAWV4QhBEg4E+QI/ncBOBAuPIJhQBaRI7jJC+HA5DcdgWH2hknoYQagYAGB0gYNwmgEBaDIPgrBOLQSAnKsSgpPeBwFFLQEy7FRYhkKujA9EEpwKBjZCLsZY5gEC+HAyH46AtOsDJPRxg3cx5eBc7oAQGgMEuCIAgBAgfACF4uCqEoekeCqqYEgBCFJuP42gECON4LDIfgqBs9gTNep5ilJCpd+YsrYIQagYA2AYEg3HQ5Azs8EhpG3Denkf4EwWg1AbCSEIPgrBgmA2YY9ComgkAiUYIlzUhFSOsZY5gbDSI41CxjcqRjgHI1tKB8EoHgJA2B4LAUTwSBVCUzQPBRKk6wGAjAMpwAB4lgJDyAJaErmaNcOoMyHh7BJHWO42gEC+HAKCIfgqBWoAsHxJEbOAU+qHZcorLzWKA9xIPxkksAjCaEY1hhEhEGCkGIGgRAeBADG8ER1GbOYdT3ibFZBaEYRgcBOBgvEKTIBxsjJH9DAwqCHKMgAEnQHCfIcPSuAnAg7DCF4uiUFuJYiAlL8PwABIfgrD06wOk7JFDSDEDwGAvA4xSJkpKjG2EkIQbA5BcWQqA0WCsUwcJnRKRkcYzwyBpKMQ4lRSF7AcHBsUwcJnRKRkcYzwyB3G8PQqCmUYgg+FayYwCqZp8liPvNOc8qYQRBgMAZIcFA8HwPAhCcXxEAfBAs9AAwgo/PZPyssW5dy4i6E7I2dkfILwoA5CMRQFHNeMLJGSeldFDBSDEDwGAvAAKHYDjZWqWJRkwMWEdDI/QWgRBNCsIQuAnAMRgVMesoehsPOx4yiuIGIwKK7/0/D1kun824GQzjSIrB2EkIQbA5BcNAETwGDwSBLgcMTrFfvKRkcYzwyB3GkQw/AtVAHN4BhQGPZ2akFYUQjALCkLwJABHMnCXU8TQ/CDWEaSjCcaSxnJBHOeZMoYPQJgnA9AMBwOAfBALFUJwQKRcMpwAB4ygjG2VJkRMksAjCOckcYzwyB3GkQw/AwCFwlBXHsHxJEhZsI6TQWgRBNCkLwJArOMkARV8dxDCJmMYRGIypMwYSwgiXGDBSDEDwGAvAA7RcCxmj9AZBGF0IwiA5CcCgGMDKKhA"
checkStep "I1C0AIAKA4KgAAgfA2Vo9lYAGBAxEYBgwOyPYhgTAkPxOCxkaQsFIUQJgnA2BYZhBEQ5AeiInTRiJC5GKJI/gFBOB8LYNwmgEBaDIPgrBgYCGPIOgeFWYIgAo4ieCGEA8gQIDNAqss1ILwogGBWdYIRKikADBSDYDgRAWAAUsRsEhM0AoyyWjsAjCaE4EA/PkPxAhUEbBKB8EoHgdA+CQVCVMcCgjAiVYDwvg3DOUYAhFGgiAyH4IgqB6JYhCXG4LmhEhE2d4kgACGJIjirDArlsICQ5rLUzmCxddZ2SrhbFTSyCMKoRgVHGSElYIQagYA2AYEAXGsIwJgfBOJIggRCwgBPRs+CXFuLk5p1QWgRBWE4EwvAAUAwVABAA/B8DwuCv20+CETQTAyPYijTHYkAooChSkowOpVA1JqXcdZ2iuIGI4+j5R4hTdgmH/GWVcJJUQJgnA9AMBwyCfDgNMckxilnEPEKJ8awIB5H0HxiAnAIMiLLqDYQwkgSIrB2EkIQbAXDAxEMeQvC7tEQAo7g/fK2IWiqNeIJkhGArA2akFYUQjALCcCQwByM4yhdMjIGUUC4JQPATAsDwXAQVCVMkLwJAQ1A2CZYmVH+Sx7Hohh/WaAsfYnzrBnEcdw4L6OMi43w3nFHDBSDEDwIAhdA0AAAg0RHXup0SJb0omPNJLuBdhqtTHmrLzW0Fx9HzjEGTJx9DxP25kbokwrhnGrKuksXxCDQ9AuMwqMThcFxQCGjMo4wxuDnEMSQGFXHA7RcCRYGLiuBkFYUQjAnAKENEINQMAbA8CgLD2wYRgTAlQcSwIBwJErviOkFYUQjALCkLwJACj4yC1BMIQbhJBRHKhA"
checkStep "J1C0AIAKA4KgAAgfA2Vo9lYAGBAxEYBgwOyPYhgTAkPxOCxkaQsFIUQJgnA2BYZhBEQ5AeiInTRiJC5GKJI/gFBOB8LYNwmgEBaDIPgrBgYCGPIOgeFWYIgAo4ieCAPI0uQIDNAqss1ILwogGBWdYIRKikADBSDYDgRAeBYBAQxGxSEyQDgKLbNyCMKoRgFBOBI4APcc5wGjwCbBKB8EoHgJA2B4LAVJUxwJAOCIWhNA/CeP4QhBEWYAKCIfgjAqGongFKcZgvYGSESY3hTCCIYkgMKuOAOhYtkFRUiq1wtisAjCaEY1hhERJGCkGIGgNAGBwlBLCcC4XgTCCIADG8Ex6LWNlyo1QWgRBWE4EwvgAybzvq/z2/LRFTxsXBAXBEAA8HwPA7K8aT7LxAMCAETQTAWAIAhwO6UI/g+Im4IMlTHWI4fFrRwJAjEAFVIUiEF2JtCoOR9irLzW0FxkCDEsjQMJ3fMPCWLYlkNG2xY9y/fAae8b4GwqiLJBLCFUC4JQPATAsDwyCfDgNMckxilnEPEKJ8awJBjEkfQfELCcCArYk9xJGLfcZB/aUMZSwbjbAlQeasGYTQiAtBkHw1AQMBjH0rweLBEA6O4/niNiloajHSCZoBwKgtGZBGF0IwiAnAEcgMDucYHzIiBFlAeC0DwEA7A8FAUlQuAnAAWoYYmVHGS4LlgVgWS83SDgBG7cGXs741gRCuOwahRENPWcMEINQMAjAE2BQDAAASHdc5mSLlsRja+0ks4G0Fq2OdYuuMbRXETKE4SJRPl8iZgR8jdO5GKJ8a4pxqiLJ7VswAUPgLDsKzUIXRMkgxIDKOcs7wJBjEkRx1BweEnQEmxiobAZBGF0IwJgCRDBSDEDwGAjA8CgLD2wYRgTAlQcSwIBwJErviOkFYUQjALCkLwJAcixyHXWQbB/aUMZSwbjoDlQeaA"
checkStep "N1CVEOAKAYNgrACAoNg8Aw4BxBQNBJBkxQlAOEYggqChE6VscwtBJE8PwrFtVQgC1jEGgrZeGwIDDG8EpbhTARB6ZkEQwAHCsAg4RO1oRwDkPGlAeCYCgdA+CA1EsUQlA1Mk6wkCDE4shAFI4zHhsC9EEMwhAboQREZ2MiRstWDhEOHkcY5gbDSI4fAoIgzGCUYxhzWwLBZHcISHHdRc/R0uZHXEaKoigmBgRGeiYPiNHSWZMA/MkYRJnPCKiN7YOXXsTAvImPsmIwhDB2GAqM4lgUJuJR8InaM5Rjg3DNVuI8OopgKCeGoZAYPiTIq2YzBGD8z4VyPlsAjCaEYRgTAgvEST4pipJmxoqgEEgDCaHZ2iBCdL2e298nyLi0O/IegEFAAFAsGwVABA0GQeArHMGAETwWDpV0IwJAsUgpLqKMwoXxyBJEI2iEI6DoLiJFMXRxHVY4lwwhJBDRaTUC4JQPATAA1EsUQlA1MkqRTBTKMQAOC47l7PlBmPsmQwAbDEgwGKMyweG9Y0N0ZEjxozWzj7JRWGLkcYzwyB3GkQw/A4lAUlwIDbOGHkFoRgcBmnIpBRV87ZSwriLCvDURwzANDgLDOaIkxKgsAjCsIQuAnAIByfi2E"
checkStep "OlJhhLAKBYCg1D2BYMgABg7ICHY0grBgaC+PwYGAAWhtk591DooHFDyKs8IARcisANCcCwPIxWs8wEqwCdYamsAJ5wmhlDSI4fgUFmUYgA48iEGOA5mFnaE/ayxPl0HXEeHoZghKSfhFHmm4Nx5g4EOBIrR8iCAZAyQ4KgAAGAAWW4bAoekeCaRpgjsPmhoZA3XUOSOrXJTRuPkcYzgbDSI4fgTD+yAAAMI6/TelMLvT2VsXI4S5g8DZBGF4EgfQitYGn9UbB6wsWZHxFh3BaGoehuIGIgZM6xYGyHh8DOBYiQ8i1AbCSEoNg8AuGAS1YMjUHi4opgmBgLDOaQID7Q4nx0oWDtWyCMKoRgFBOBIzx7hkDbGWO42gEC+HAqM4lgsDSl4QkBCgqEGZYzBqKYniHKhEmdkKKLwogGByF4Eg5JvHuI8OopgKCeGoZAoKhRGOaoajNHy1IkBkWyLLBA5nxrkfK1ZGMYgAFB8rgfG4ezUkbFvSQlm/JzO+pQ+AVDgfGrbSZ8xIkAHbEzC+ZsaqbRMiQC8zA3bmicr4VCq08PZ2xPlsAjCaEYRgTA4LhjAyBIBxPl0O/IAQJAZBMBw6B7AsIQuAjBEIAcHRWDXrMaQeAYpgWUOjUiI5wmB3GkQw/ApKwkCzJM6w2KVPwJI1sU85txAjXFtJGHUAIDQGCXBEAAsswEBVcgXC+9IpxkgLCvDURwzANDUvAdRErQhGZpU9Ajx8rxAr7J7HKD8nYFwagNBJC0GQeAwSBpak5wZEeqoFVJiyAJH2MscQCBmm4InYL6DYSB5UkqioKK+oCzkgXGHOaTA"
checkStep "QVFmwMAWDoEg2AyDYCgdAgzCujIcgABgaC+PwYGAAWhtk5B0fkiBbLyKs8IrRAiVFXS0TQcCRKsSwNmwCdYamsAJ5wmhlDSI4fgUFmUYgALO8mg4R/U2WYAh4EyF4EA/Kc2wEDvJMK5cgISo1BBJnd8AqYgQITOKAkBIDhrACAYAAomglCqEomhUHmUYgAVMQuHZOkWSwnPCZFCQ4QhBE6JISBgLDO5wOEDANk8cQrlGBWEIXgTAyc0P47Z4zBXdLSOsZY5gbDSI4fAUlQFDLOMNRuAnAIWhcASQwXCjv+pM5ofwlk9KOUYAhFGgfFOb4ijZRcZwRDnXs1xTE7XuH4EwDk+UdqmdpukBXgTIq2YzBFBEoQ1ADG8EJkwrksAjCaEIXgTAs9A+B5zDHBUmgvEzOmccroDzsFDE6W8ABArBUCwqCtBkHwEA7AcowAC4sg7IiToDhcBOBIQgHBwSBnRKRkcYzgbDSI4fAMKxgFbrUXSEp3GDKaTsHIDQGCXBYpgKBiUYShBCg9IjBGF0I4wxYB3GkQw/AYUiTiwlBHNcyRYGLieykFYUgcBOBgYKPIGU0moP1sL1lERCsHxJEbO2DkFYUQjA5CcCgLK+JoYj7fayYwixAGIgoKKf924wxriBF"
checkStep "R1CVEOAKAYNgrACAIPAoJgxDiDYABqEwABVF6W0rY5gbDSI41Co7gqN2cYwTdrtGZBaE4EwDkSAPB6BYCgdA+CAqJYpgKBqZI1hJFGIQFDk7RmDplE85jQWhAEWYongIFoHEeJIHw5g7BtWaEYRgcBOBIzR/gkDbGWO42gEC+HAVJUxwiDTTkLwJAiVIHgEE8lw4rfKTO6HcJZviDFGQYhB4EiqN2cgiAyHIQhqBGM4Ji1NhEuV8KJLwogGByF4EAVFs9A+B5zDHBUmgvEzOmccroDzsFDE6W8ABAFAsGwVABA0GQeArHMGQgAQlAjZMpwABqYQmD7gcGRaJ5k4lwfi9DBIMgQkixCJH2MscQCBqSYaicBOB0mwhCDIswg4RCNpRhqHaEY2icBmUgoKypo4zkgDHvM2DA"
checkStep "UVFYBYE3df7v////Rvx6Dld399/+9//n+GdPi2d33/7///fGc18IT39f7v/+//pvx6Dld3/t/+///nBXpPW0d/3/73//fMcl+YR39f/v/+//xwVzjMd3/9/+///XFnZPmyf33+7f//fcFs+TB/df/u/9//BUw6PF8399/+3//HXBr/Uwf/1+7f//fAF09LC/9X/u/9//5Sw6PF83f9/+3//HQBd/iwf/3+7f//fcFs+TB/9f/u/9//BUw6PF83/9/+3//HXBr/Ug1AaDIPg8HKcYEC4sglHmQBjHEHQcCLAkgh2SKHIdgnBOBQkCzFkqIFRYhkKlA6BYCgvAujIcAI7gpZC55QkgMgWMuApa1rk4EjCaEIXgTAya4aFZEmd0PI9xFhmCqI4ZgmBGqAkayFIVrsW6VScisAjCaE4EgsGkRIeRYhCAZAyQ4KgAAGAAiDQlBvEkEQGDZHEzgRHhEOHoignB2YAOaQHDtVEyow1WjsAjCaE4EwPiSAPB6BYCgdA+CAqMI7gYGSl4QEUlwIDvmEcyaJknZyQZkZHZBaEIXgTAmnkT4iw7gmCqI4ZgmBwIDXGc0wgBhMIKFrb6WMNKlRWgRBWEIXgTAoSg8JKM4Ig3CitoMhiHSQI9CHE0fQdB/KEmg0EeqoFDfJEVhGAaLQVBzSmiQ0Ibj+/DQrB2eYWShLiGZvjyY+/Hw/fBaNQDAtFoqgZJTRoCjYb2G5//A//JoBEVFs9wsEYVz5mAQTjmiwkBZgsCioR2G9/vgWDM1xbHiGZb0/fDaARAIjYUhZKCRjs3RZs//H0aoxAhxcayxHzhINhnKaxQUFzYoqgZJxIIak9OKjRHj//I4/fC//Vo1AXcEziKM27oMGdM+/vg//M8/vhYEUVwskYE0WQHDqwI2mtR//doBEJsoCjYb278//hLSMiRFmYEENyeHlx+/DRrBmxEvoxw5glK/Ii4+7b/9+7/fuyoBz+7vv93/v//o3R0Y9v/+2/+/+/TfHRj1/+7b//+7/dgStga+7vv9/7v//5KjGM7v/+2///+/zgHZq0/+7P/9/7/P9doM6+7v/8//v//Y4RmK9v/+3fv/e/HoUZo0/+7f/9+7/fuyoBz+7v/93/v//M4xiq5v/+3/+/+/jhHLqm/+7f//+79dXyFBW/7v/9/7v3/BKVGK9v/+3/v/+fHoULom/+7f//+7/fuyoBz+7v/9//v//q4hWM7tGQbA5Bk/QhDjQAnFs8wEKw4BxBsAQCGdKocgTHUExzAwWItV0hLUTLiMUDrcnRQGpNYuwUl9ALNSqUC4JQPA7AcHBIAhUTuApalaTWLtHIORWgRBNCkLwJAZNoUjMCaR0m4pRBgMAZIcFQAADAAxE0EA8SAAAGIdc5mSAlRPhU6VsQ4HTMltGZBGF0IwiA5CEcwYHj8k0YSQ/o0BXEeH0UQFBPDseBGZQ1FbOq5s1ILQjALCcCQwh/ElAeC0DwEA7A8FA8SQIJpSAVJMyweEnQUbSwJrlI9ivJOiNO43QWgRBNCkLwJAJNAZtsOi8BPNebETJKydmmHXEeH0UQFBPD0MAMywlBHNsHxJEhM4IG2JNcYIyKgbAZBGF0IwiA5CcCgGAaLojhqLaXwdGBZ8lQUFzY4ggaCqLoIgwE8Uh3CFNGOQGBzFMnwoDxWwOL/ckly2I//N4//BjDiOwOLDs4tAVF02w2DzSoMx/fA8/fg//EQ0IZpsNiiH//Dw/fB+/XQ0BqKothtHmlQZC//R4/fC8/nh//N4/vD//fgfOiGJLltRU84/vC+/vw/fIiOs3gnK8WooxwBWKongSNaRRhnILjJIfgwA+dQntpKpWIjg5CitwvmaajJwvGd2MwK1yUl9GjI+TA"
checkStep "V1CMhLAKA4KgVFCA4QhBEgfACFYCgvAAAADi+/kXZtyuixF1J2LsjocQPm8HlWMCRNChkM1oIx7k8DZBGFYRgTAmIQCDpTUvYpiaEkPxOCvjKS4Oj0LCyQlBVVKS4+AXF8SgyEKe0QI8iqKFJWDsJIRg2AyD4aAoJAc0gAFiVYBgOFIdgaTCOZwj1SaRmnoOTPIFOUjwghUGZBaEYRgTACOAxKkOwgHZhU2xzn6W5P6vowhRIqRwDHXOsx4Hh7MCywyArXqbJJAXFERxGjfE8WQsF0ApMy9gzBZeKB8EoHgJA2B4LA4ohTIEoQsCrlelowhaEGMYEFUTQPBnvUERmmzBpM6WkiILwogGBWEIXgTAEoQsCJQ6HowhRIqRw/D5T8Sqgg7MCyQNBFBIjgYLFEoMhiH4tgJDlRKIM7ofAZHoqQ3ioM8pgtH3KePQlAqK0tIKD5DcEgLK/IiSQGBxWKIQZCFPQyiZH5JaI0PAAFAcFwqCBAkFwiA5CcowACQoATEUxxEA26Idi/QlQMCRNCyHE3ZWxagNBJC0GQeAXDAxEEcAiVIdi0ByC55zIi8H9XYZlLHyRMoolRJgnA9AMBwOAIBisQe+I9CXFERh2S0HiWS0AQHjXFDFGXUOIhhuc6eVCJ/R/FFOMCRNCeJxVBRU8lbQBfJMjx0HmTQbBIRR0heEdHqu4yxfi9GkP4pRcH3ZkeRQGeJIkUzD+SYGDZEoBgzOjDgdJ5UKRsf43weDks4XTcnmH"
checkStep "XlJhhLAKBYCg1D2BYMgABg7IGNINn8AuGAqJ4/AjZk6wTMuvockyfKSSWjeChFaAtAJ5wmhlDSI4fgUF48iEGOAZCFoFjLQ2c8KJORWgGByF4EQBh0HaGYoCYxhWMWJ4CkNHvSiT0F7Ew6gCAZAyQ4KgBAglF+GAqHpngWUK4I7jZIaGw9Fljkz6VyUk7DJH2MIhg/BON4LD8SgDRKthTNK/58nHeuXxEhzLfEaIsWZHxFhmCqI4ZgmBqXAmxYGiQGvRyPMn7Ew6g1AbCSEoNg8AuGAqJoSgUNGzI1hIOaKoZA4ygjGEywOE+ZMNq1QrlsAjCaEYRgTAyckTI5wmhlDuNIhg/BgKDeJI7gUJOEBqSYkhLDSY4xhNHowhqC2pESY2RqosAjCaEIXgTAmnkT4iw7gmCqI4ZgmBgqN2cIXjQGEj50SDosAjCaEIXgTAQaCzYUVwskpIpdegEFAAlAkFw6B7AsIQuAjBEIAcHRWDXrMaQeAYpgWUOjUiI5wmB3GkQw/AEGQIEzJM6w2KVPwIEngUz6txAjXFtJGHUAIDQGCXBEAAmIoiD8SwvHJNmEcR4dgKCeGoZAUDK/Rpl/ErA2EkIQeAwSBpak5wZEeqoFVJiyAJH2MscQCBGlIBiRIwLBlDk0YSwFh3BeG8noNB"
checkStep "Y1C0AIAKA4KgAAg/A2V41m2XCEAxEI/geGqkp5DrRQCBnAIWh0JSH8iQhD1Iki6jwqiLJBLCFUCoHgJA+CYZhvBGQYhBoSg6R6JgrNecIRUmn8DWEIzhzIvSuPkcYzgEC+H40gvMocgjkmZZwgnISEl5J/gTAmIQCDpTUvYdgaEUYwOCvjEaC5DEGxJm8ErDuH8RYNwmgEBaDIPgrBgmAGPoXhlDSIYABo7gqN2cYwTdrtGZBaE4EwDkSAPB6BYCgvAQNBLFUJQNDqYgcPycYHk0SC+4U0HhsCBIcowAC9EEpAc0QPIPOY9F14QhDnvUERmmzBdLaNc3p1SWgRBNCsIwJAZOyJkcYzgbDSIQVCnAeg4QhBEWYAOhoajNHoIg8BCUoagBDeiYdTIhbFvSyCMKoRgTAPQAQBAXBEAA8HwPA7K8aTgAPCgYCMxBIWh0JSHoG0Kg8HlWU4QNCpoGisq4SSogSA9AMBwyCQ5AbYMzSiIhZsI6GQ+hsAjCsIwJATEYFj0Jy+8noEyagNBJC0GQeAQMBjHEHQvC7t0mzyBJEAHNoYjQGPZ2akFYUQjALCkLwJABHwYAPCM6QCEDWYEicKTCGYMooNRJgnA9AMBwOAfBALFExBqSoiBZrk5wOInRkWSOJ5CMCBC2QiC+S82oJWPiFQ1H8IwYGeJ8nY/QAiLJ7VcowACLMEpAuM4ohfkWfFDJLwoALCcGBIYDJEloQ5pYI9IWAd1o+gHBlIMCRNCQCILX4Yzej7JLguaUfwjgSEJH2MscwtBJE8PAUlw0E5CcCAwXCAASHdc5mSLlsRfaij0A5GU9lbO5PKt0fRhDjQsGyMMzvMb7txEkmYrHuaUfoNxqiLJ7VcowCDweEnQs5YPQWgRBNCkLwJAK24+nBLMGwoDJQwIERVkTZSwAjXFtJGUA"
checkStep "e1CmINAKAoEgrACAYCgdAgfAWWYAhFGgKBqHpngCOqq49hRAc9xjofBFJuPkcYzgbDSI4fgTD+yAyHoaA2ewpG7icxScJHuokQGl1BfMyrsrYIQagYA2AYEg3HmhAlD8EhGT3Denkf4EwWg1AbCSEoNg8AuGAqJoSgUHcZwiAnAk5IngTCCIAs+iactGu70aJLwogGBWE4EgMH5ESOsZY5gbDSI4fAUlwiDTTMCQuAnAQDAFGsFxOH/Z8a4kSBhbHXS2r4QhBEgiAyH4IgqBikwlB+i5KSOhdHOJIggMKuOAcCxmDLiIlIQ5r6LrEDx1Aq1wHjEJTSyCMKoRgTAWdsOYIQagYAGB4FAMYwTEVbs5g1NdLuVkFoRgcBOBgGAeLYLSZkCC3OAQBAlAcFQuBTAsDwJBBEg/AWWI/g+IWE4EgFGQ+ADJi7MEINgNAeBQYEXWUHwggJBlQ2EkIQbAQlA1Mk6QEHqSoiByWZHkTRQuAuOgEFvN6RkqpOQagYANPyKEgwhCLM0TwGAjA4xhcIIXgwIaL4Ym6ATCihEdYWRyhNDLHcbw/AQVCLO0Ez4LbAkLAuKo7grcqEdDolQ6B1BMIg6CCTIvD5QMrp5xbDa8YWyKAyho1jsZjJiOsq4SyeFHKswAkPQGFXHA7RcCRYGLiuBkFYUQjADJi7MEINQMAbAMCwLAeiI8FLCkLQDmSIDKmVA"
checkStep "f1CMhLAKA4KgVFCA4QhBEgfACF4uivAgKBqHpngCOqq49hRAc9xjofBFJuPkcYzgbDSI4fgTD+yAyHoaA2ewpG7icxScJHuokQGl1BfMyrsrYIQagYA2AYEg3HmhAlD8EhGT3Denkf4EwWg1AbCSEoNg8AuGAgaCWKIJgTFqEomhIFMCQVBu+4RkyRWPRwhUNhF+I0rI5wmhlDuNIhgXLAHBUcxCFQ7CbO0AI8yWjsANCs6wQiuFJBGCkGIGgNAGBYBgOFQ3BVbs5wgn8EbN6itFoEwTgeAmAYHgvAgaCqEI1BXGsIwJAZOyJ4kgACArvoGXrh7OtWyCMKoRgFBOBIzROhkDbGWO42gEC+HAKCIfgjAqGISCXG4LmrI5E2d4kgACyo46A4EiNHWERJqWDfMyCMKoRgTAWdsOYIQagYAGB4FAMYwTEVbs5g1NdLuVkFoRgcBOBgGAeLYLSZkCC3OAQBArKkFwiA5CcowACwfAhCMRQFHTAcSwIBIfghExdGCkGwGAjA8CArYk9xJGXW0oA/aUMZSw9kbAlQmVsGYTQiAtBAxEEcwcKBEMSAsUwcJnRKRkcYzwyB3GkQw/A8TQmB9LsjxgFhm0oANQOcMJYFwgi9AlAeC0DwEA7AALF0TQEHZOcGh2CuwVi4WQyhNDLHcbw/AiooBDIfgdHaEZIRcnhApBiBYDgXAlQGUA"
checkStep "g1CMhLAKA4KgVFCA4QhBEgfACF4uivAgKBqHpngCOqq49hRAc9xjofBFJuPkcYzgbDSI40gvMg8BqGgtHcqxFLxlMdx9KPbuI9xIvyuihApBiBYDgRAefAlDMzyTEmacP4dS+hTAbBWDsJIRg2AyD4aAoJAomglCSC4UhKBqZISBjAUVgrPeEpck1TEcIVTYhPC9KSOsZY5gbDSI41CQxFLUsehTN2FJuU3i6WJBGCkGIGgNAGBYBgOFQ3BVbs5wgn8EbN6itFoEwTgeAmAYHgvAgaCWKoSgaG6JIShUH2AYEAcVQEFOa4xh9LfEsIwJAZOCL0s5ZjhLc9R5ocC3DSOsZY5gEC+HAKC4IgqBikQ2BmW5KSOhMKGvY4i8Ug9IOhYzhFREHqAU4hsAjCaE4EgVH5EGCkGIGgNAGB4FAUZwVBZHUUBHN84w+luFnAeR0s5ZjhLW2wgBPRYyQmnyIWEIXgTA4LhyESQM7YyR/AAUAwqCZBsIQuAHKMgA8HQoA3VMRQFHTA8FAuOw0FbPihsrINQMAbAMCwLAsixjFnJcixlFNKY8iiJTCuFUCZWxagNBJC0GAiJI4AYpg5SOjUiI5wmhlDuN4fARU0vwgFjXssZSwginA9AMBwOAwSB9EExRmDnRotgLclIuFkcYzwyB3G8PgIKK24+nGMGsY8ilNMjhYAvAKhMJYQB"
checkStep "h1CMhLAKA4KgVFCA4QhBEgfACF4uivAgKBqHpngCOqq49hRAc9xjofBFJuPkcYzgbDSI4fgTD+yAyHoaAbP4UjXa2F5iFTEyosO4jxuihApBiBYDgRAefAlDMzyTEmacP4dS+hTAbBWDsJIRg2AyD4aAoJAomglCSC4UhKBqZISBjAUVgrPeEpck1TEcIVTYhPC9KSOsZY5gbDSI41CQxFLUsehTN2FJuU3i6WJBGCkGIGgNAGBYBgOFQ3BVbs5wgn8EbN6itFoEwTgeAmAYHgvAgaCqEomheCSdYEA4ygjGecw6LqxxkhTKtGu70aJLwogGBWE4EgMH5ESOsZY5gEC+HAKC4IgqBikAuM46A7RcCxmDLiIlITGKA1AKRykksAjCaE4EgVH5EGCkGIGgRAeBADG8ER1GbOYdT3ibFZBaEYRgcBOBgvEKTIBxsjJH9DAQBArKkFwiA5CcowAC4PgfACFYigKOmAAyH47ihExdGCkGIGgNAGB4FAes4MhTMusoRBe74XjiJTCuncLoEysiNBJC0GAiJI4g5UglCmL5MSJikDbGWO42gEC+HgLK+JofhBLCNpRBONp4zkgDHvMGUsH4JQPATAsDAsUQPBRck5wZEaL4CXJibBJH2MscwtB/DIiiGMg8B2doRkhExdGCkGIGgNAeBUCZQB"
checkStep "j1C0AIAKA4KgAAgfA2Vo9lYAGBAxEYBgwOyPYhgTAkPxOCxkaQsFIUQJgnA2BYZhBEQ5AeiInTRiJC5GKJI/gFBOB8LYNwmgEBaDIPgrBgYCGPIOgeFWYIgAo4ieCGEA8gQIDNAqss1ILwogGBWdYIRKikADBSDYDgRAWAoTBQxGxSEyQDgKLbNyCMKoRgFBOBI4A/PkPxDHXOsehvRyhEjIFxWgSAPB6BYCgdA+CQVCVMcCgjAiVYDwvg3DOUYABoIgjA6JoeAXG4LmrI5E2d4kgACyo46AwJErlsIiUiAlvqvsSMEXDoWD3KSkMJJLwogGBOBY1x6ghApBiBYDgRAcZwiAnA+F4kgACGJADG8Ex6LcV4uQmnWDZBGFYRgTA/CAQBAXBEAA8HwPA7K8aT7LxAMCAETQTAyPIMlTH4EgRCcVQ2HaJdDIUi6AGEYHD/Xcny9n9DjIWVcJJUQJgnA9AMBwyCfDswA2wwRGLWeS8QokwrBnEEQwIB5H0HhFBOBYLidEiJJHCCj4EjiJqDMJoEyNgZFrB2EkIQbAXDAxEMeQvC7tEQAo7g/fK2IWiqNeIJkhGArA2akFYUQjALCcCQwByM4yhdMjIGUUC4JQPATAsDAUlQFD5CcCAUNgtQGmZ1hvU8+BaY4vlGA7H258awJBXHM+iuDjI+N89ZxxQg0AxAMCQYHANAAAId0xlbKtUye8pJOSyiGI3gqv0SI9QoB1BMIwNHttMPa/Q8jdO5GKJ8a4pxqiLJ7VcowACLMA5DUPgLDsKzUIXRMkgxIDKOcs7wJBjEkRx1BweEnQEmxiobAZBGF0IwQi4ODBSDEDwGAjA8CgLD2wYRgTAlQcSQABjE4JiGFyhQuAtFcFj0D1BmEEdYWB"
checkStep "klJYBIAKBYCgdAg7ICIALLEnAnAswAKC4+g0HqHIVhrDrDSDEDwIAAALkG1EHpBSkmEK9I+x8b5DxOihKnGk+woCVVuH8UY0wagEByDIVAYWjCgSSSagAE7Myasq4Si4EyF4EAUEQ6D9EUPQqCXHWHkGIGgXAWJ0PoAQGgMEuCIAgBAgfAWWYAhFGgiAuPoeAaJqknDXmp55HlEyosOIvyuihApBiBYDgRAmhAlDkzpIRuhSCCIQNDFGcawXG7I8O6ewJl1AbCSEoNg8AuGAqSYWjcBOBAKC4IgIJWdkTYIQagYAeBIAhwOkPhGA+zsz42RBhVFXS2r4QhBEWYAKC4IgIJaJqkXOhhApBiBYDgRAeBAW14EVZkcDlEeN4kgACGJADGAVGsUw/D1MkDwmDrbiak5JlR3iUEZBaEYRgcBOBgqCG7QlAFGoBwOjbHdL+F0PAAlAMBwOAwdEhDEQwIBWW4bg4EWYQ+AhQmVE3RqAAn806RBQZzskUagPDbLyasq4SyeFHKswQcCyHIEysi4OFAyAkhwVAwPALL8NwCDQ+AOA6wl6cKJE3JvyQg0AxAsBwIAzQgNMckxilnEPEKJ8aQAhZFrB2EkIQbA5BcNAUlwsG5CcCAISiFKGmZ1hvUgWS83SDgBG7cGXs741gRCuOwahRENPWcMEINQMAjAE2BIwlXiKJ6pkXMaAMwYnTuhSCvGeasq4SyeFHKswAkPQ9AHAVyDryMFixIDKOcs7wIh4ODBSDEDwGAjAAbYEby8Gp0eSkbokwrBBEmVA"
checkStep "m1CUBoAz33Q5+v+7LsBtUz/37v/e/6/PkBU2prCAuCIAA4PgfAyrIBoYAGBQMBWAoTh8DCHxaEXTowgdEeHVk4jQwiQB2BQlAFGcawXGRQ+IIugaB0qwEB3i6p8LYNwmgEBaDIPgrBgYCaCY8g4AAHBUNQ9IFXcURPB1D87QnGpYcdw3FRSseRbFGEIiAYQjwMC0MyK1wUiQEiLI2gaBmkIaFrSUJRbLTtgrF+/DQIlEDBHs1Ihzcn5MJBGCkGIGgNAGB4FgFAUJQhBDGEBhKJCctz4jg4CiNoWAtKEcoFiVJumAyk5F1Hh7GXPmbYhgKQbBKB8EoHgJA2B4LAUEQ+AHBUNQkEoSgVWqNZCkZEJOSNEiQtgcCDBiBYDgRAeBQlAFGMYQEEqkIw1Oj5OiLI2gaBUlQrClH4MRjh+BWloSirJcVwnC1ioQRNk+BqDYQg7C02QrmfBCMYGhICUZQdBabZqVRi5OMzQ5AbYIaySl+B0AQTE9G0WQHDomhcAOTYWiabixApJ87xOl//BUkIxRjhTK9D2CQhCNW+F0TZg7uv/72/+9zYd5Dmu7++vb//3HoOQj1/PyG/b/f7TjRfWENFAcFQAAwfA/AkXRMAjAgYCsAQYH9RMxxCBgiKiiYNlsNrAqXkaYKRICxGULwOi2HhCKB8EwEAfDAKHooi4KiiYNlANM1YFwal6FpGmSEiQsB7IAXbkIirFebdD4hQ+hYNrdsKRlEXTMRwtIYzFcpRQqiGtECNoOgBBqJJaGPWmE8k493YuZFrB2EkIQbA5BcNAETQTAjHEHAo4ijK6JoegONuO47iBBgBNCzIQzkgUDTJCRI2gaBmkMoIJwQg0AxAsAAAAwApjL3UCoESpXRokEDLESHEcImSUkWCpHUHwgAbMsjxgGDpkjwEIhZEoh4MjJmEkaYKRICxFEbQtAoVhgDmTZB4ngXNxaAXFULCx/M/zmG/duBEKJdQLh0DhGsjZERJgnA9AMBwOAfBAFBkPwRAVDEJBqEYllsD2dIPlGRCzIQjZEvNSNMlQcBxGULwkERrsKRlE4qgGRu0U0olQoB1BMIwdBAXgsFywMhpEsSNJRzoBgeD8lgpQ8/XgMLjL2d46wKgPBLOqHc346xcDBGERQirULDBSDEDwGAjA8CAUJQhBZH8WwgBRQsKRlEgeDCjotAdrktxdO+ZYTT0hnExUii0SI9QoB1BMIwdBDaMkC02QLLpnMbTNpnE3NueM3QgBzIERQ9Ltm4LhZGm+4ajtLy2A1FkmQYC7S8/Hg//Bs3oaS0B8YRgGP5WB08YWRqhpEhIEXQsB1CAXGUewpNLABXFULy4TPvuB0SI9QoB1BMIgGAaLozj/M045JR0hJBvai1s2xqEVScNBWG4qgtMwHH1uE+roxdj5GtPaJEaQdADCAvoMbTNJRzYDjGgNPeSc346xcDBG4LhyBmZV0APWsMTzKRpsSL6wIiZF"
checkStep "oFW4wBAGCYDgUDe1YEg4CiNoSCsAxsKJRsEBONYHh3R3DWDkIQeApC2ZUAIDhrACAYAA8HwEB3i6psJIRg2AyDAjHsAgGHetsFQSEPPsEBXoKf2nYnRJgnAmAYHAUTQjDqKoxi7Wa/RZi8F9D2CURZ1ikIeeYJCqK4mGVM6T8LYuzODAkawrGxFEbwqEVSAZNMLzCEJRsEBEKw4JnGkDyEB7Io7gYJMZwXAoegrD06wOk1JFDSDEDwIArEIzU7j+CPFGNsGYTQiAtBkHwZBpCIOgxGujIcgeT2+4MmvAQ9AXHo1hdIrTKGkGIGgNAeBA60QYLfrotxgiXFfISf0s5ZjlNGqImIrU0sinVhaGYUX5lRBgMAZIcFQAADAA/B8DwEB3isjw4FLbYWgdKeoIOEo4Cxp8iizEjIKD8b5+QFl2JWi40gcQw1BmuQglRETC2VkGIGgRA0qRGPCskaZ/Q7jiGrB2EkIQbA5BANOksyLK4IARScBSYKyIxPHPAlyTTS6OsfoMwTmvP9EGCEDQACbeGUURpdyqFJRsEh0E2+4JnoUWpBVDUPgzOiTR1DmZIjivL3AGY8bYQRagYA2AAuKocgiK6h4b1KgmNPbqDZZTRjXG"
checkStep "p1CVEeAz3nX9/P397NR3HMpAg1AuCIAg2AyDAiJoJgxDiDQNBNOkEwpCVC8/QkCvWEbQtAiVIdQYhtASi45hlIQlBXFkEwpCZHkwwGDXo0Jj6DiLoWgtGyMZhgKQbB6z8spOkxLGuYZDoVBBHUFTXIpDkWyjALA6zMYw1k+EpGCRIugYDqFAaVo8geQeNJ4g5UemJinrXKBJXkHBsMQ/BEzRKI7j0Hy6FtV8/Hg5M9MWAIJgTFMSxrltA2YEW4VTsm1Oum0noEwTgeAmAYHgvAgKBqFAaio3AOCIWhNPu4ocwkjxHRZGDcFqOkxLGuQVC9EUqxlBlH0DayhVJumIZVgkKKtTWtIJinHWiAZHULgqEaV4ygzLWx41UjBVScNx+l5ONbe2Y8ihLW2AQrCqiZHkuQSL5lFsOy0woGxUG0YMgAB688TZwQsm1Oum4HESToihqByBoLEsMYQTggXJ3DCk0nI1wUiQEqFQrCXGUeQPIcEQbjJHjPiy4aCUNQOATTMzofQQoAJ9JAQBArBcFQAAtBkHw6BjBEIA04QlAXhE9RdIxGssB05RuobAvai1s2xqEJr8iiKGK1MOY/QFl2JrWkExzDwVBZHEXA05x2MXv+N8qJWzaHVSsfx3KmZYFzKgBGNbe2UHy4FDXssBcZQ5BZbmEoSirJitMhI1wUCxGAdekL6GwrmYNrdsKRlEXTIBywhJE"
checkStep "qFHiBoA77uX9f//+qPhFdzu/7e1/9/7rOFW0NrWCqDYQA4Dh8fgRFqqYvguZAAo2S8jJI5ZCWs0IxQwhJCJVCF8EoHglFujoPiFGCaQ6ELPUj4ewbknCjGWDsJIRg2AyD4agzCSFw4BJBcqwNChQY6j6UaLpGhgGURSmm3IlRSq4Lg7IgmPmJKgIP+Mrphw2isGrKukYAhFGiTg3CGm5HktIWecPIVhaBWgg0J2HtOIEiRIqRQFJTNMxykJzLGZVGpAQGgMEuCIAgBAgfA2LobGETQfE9MUJzOGWjIoxbkgFlA6BYZhBEUJQhBnG8lhIUig8RoehdEeHBxKU2J8S+j+LqRUkYNwmgEBaDIPgrBgYCaCY8g4A2YYHjBEWYwbBRAtyjcJ9JKjIugYDqFABKsAQZHylEepPT+j+LKcYEiaEgzNi6UGpCRuj5F2HobggGSM4JJ1F4a2IreGSC4UhMG04wSB1MUqxrFtVAVN8/Hg7BVWeg8RoPDjR49TfmFCyR41i2KIXi2Wqag//B8RoPz9gKLPQKB8EoHgJA2B4LAUxAKMoLU4qUDhIEbQtAqKoxi7WqJmvIKzqi9KOUYAhFG8WQEQr8IXSfiyIiLoWAIWheQu5osDtNePM7I/Rpl+LGhoGBo8koOlRqQk7Yeh9BCaQdBhJYdjMNnPzXQ8GimElJnAHbEzKfBtKoqgGPUzKfxbkoMUVQjHqZlv4NyDEB+7s1/33w6VYsnOQ7/+d/f33/bsSe3JEtEUHwgAwHC5/g7DSVoFhbC2LoWAdvk+UNipK1VWDsJw1AnFkKgxDSC4UhOECh4NBXbUjAs5xWIdhGTkqI1QICLQMraqSSF7AEOAIPkZiCIyjPn8065zw2isGrKuksXRcCdIAbh8DyyD3scTUXoxEpKSNEiQsB1CGKUAIDQGCXBEAwAAwfA/AsXAiJoPiJO2xIoxKgSA9AsswACLMAlDUURcFBaYqxKg1K1LSNMlQsB1Csjw7IoHjuXCGqx2Kg8HlWMCRNC8lQrC7Ui78nYvxagNBJC0GQeAXDAxEsxwOGwEQDaUbyEIFO2PkaYKRICxFULgWFKPoHkgDtMGRUC4JQPATAsDwXAQVCVM08ReIzEBFGMoRXI3f2PkaYKRICxFEbQtAQsC3ckIzNIf+kTkTbyzJKp1nUB08C6YQlB9Y09aFA0Hy/fAGXUOoHj0JrAaTsk5+T+jSL9XU4wIE1IkiyZO8lQbhPDNP2Psq4SyeFHKMgwCDKMI7gIgmAalnRI8lwMm9GNPEXQsB1CgAFiVosD6N4r1QhuB3Cyf0fRhDjQUjA6N4rl8L7HqQk7w+AdDE0giA+VwXi9GzK4Lh/U7NQDAnNkPwRA9EUPQTEdMAWxY7habixYdjQT//DIuzejhIPZWBMrYSA"
checkStep "r1CVEeC/d/7vXv/x/QwXrM837v/e9+Hv/Aftywf//+717f8PE81KD/b/7vXv/x7Pw7GN8v7v/e9+Hf7Aftyw/+/+717f8+D8uRD/f/7vXv/x/QwXrM8/7v/e9+Hv/Aftyw///+717f8PE81KDKAYNgrACAoNg8AgYCGPAUcRPBdakix1BRSsQReDwgGnnEmZkVqhpEhIEXQtATSegkEYIQagYA2AYEgXAWAAAAYg0xlbKBU6H1rIUSihFCpDCOETZQz6hrGGD4RgtGSrIKixM2Y41iuQy2wclwLVWSNMlIEh4CiNoWAqFJaSYhgD2agiH2yEWIHhFCqAtFoEwTgeAmAYHgvAgiAyH4IgIJWoAZHknSYGBac+IfRqhpEqFkTYIQagYA2AYEgXAgCDeLANRw1Jrj0FSLPLDiaETZQz6h6DGDIQAtNkeqBkICaNdaJ1wUiQEiLI2gaBgmI6NoWkzOIHgqCOToMh2G2eIBhZJEYQlDhJsGycIhsc1SDHnb0OS0FecQACKH8/HA//D4/vAUOw//B+/bA//J4/fB+/fw/fEOHk44XQ/g1DXNqP4RAtN0q5XgZEiIwyAhJoVhyDkDIxR/AyBIaSijfEMSxnCas0PYLA5AENBJL+1kwJxRYBCu7++vb/793sUZo0/u77/u9v/fzWFMW/7uv/72/f/NLVGK9v7++vb///nrOQj1XBArBcFQAAtBkHw6BjBEIAETw4BxBs1QaF0TQ9A/OkiREhSEJBsBwLALAARRMmxOG5I0FS2GmrMOYFQqhpEhIEXQtAK1QxDbZ8QquSOCBGERglClI2DUC4JQPATAsDwXAAkdwuD5pIKiAN8ybFQikVHpGmSEiQcBxGULwkERrACWJojsIqc4kFrFGR08YxR9g7GXPEYQEBBqk4CjR8zwOLImhdHXHOfc4Ydygi9ADBSDEDwGAjA8CAUJQhBZH8WwgBRQEFxYGIlk2GaZJ9k5RqcwXCTdWBs34uxcDBGMjQEB1v0aCm+4FDpJszacwsiHM5RU5w5D5NEmRIMOIougwE4Lh0EeqIqC//B4/fA+/Lw//BKRMJgcKTViskaYKRICxFEbQtAwmHBd8FSWEVOoyglB8lwUnVA3A4qg1CMGzLK1YmqcDouydjrHzNEYQEBooC1E0fg0E2ZNOYPANOMGhTQ+WpGUkl9AtPewkHRlD5NoygaC8zYPwNAuK4lgyBUeYExkA8lwIFTdWB0+4GA"
checkStep "tlDhBIAWPYMgABgQIWJ4NhRDSzJPgrBgxDiTYBgEM6UwGGzskOgiIybgNUeLYLy5gUFiNoWAZEMnwChbJhFWakUpEwTgeAmAYHgvACHgNUyO4tghKSfJCy5gUFqFYBCEzTbDBd8FiqFtG6Hc346hIC/UKAkBIDhrACAYAAAWAIBjwO6UI1k3HWIwaEREgoI2Y0nZKRICxFULgYFSH0nZLQwiQBlAeC0DwEA7Assw3AQlAFGcawXGRRIjg9CmAqbmVefEEYQEBtm6zkaYKRICxFgMC2LobmgO+CJLyUk7GXPEYwMCREIHgoJIZRCnEH/UelsGYTg2AyD4aAY8gFASwYrh0KgoIGzYjhXL6CJbDzVCvUZJ1wUiQEiLI2gaBkRgiH2yEWIHhFCqARPoHIbBKB8EoHgJA2B4LAowg3C02Q6pGQiIo10plUDTJCRIugYDqFQbDtaiyIwgZEiIwZCrUGfIvBLDEmgWFKP41E5ASc0PgcAimk44HBfKoxy4jcCMGR8GimElpPDXcoVxDkoM0DyrJkDQVB+ZMF5nyWgwCIHgqC8zYKyPlfEPQAw6BjBEIAsSwbCjGcNAEgwmHbhMBiOUjDamkqI1QICxFEbQtALQIlkYea1MUQgBREINhOESVViYPQBgMAZIcFQAADAAImALAEgQCGhd0pQqJ9RMxREBgiKiiIbzKg6FpGmSEiQcB1CIWh0BG8kaplRogSA9A8Fw3AgoIAAMIK7Rel3J7KeIsXI4yEhyBrYewkHRlD5NcbzUjVArVqXkaYKRICxFEbQtA7I8OC0qRQHyioyhCN6xoHk2nuAyahRENP+Tc346xcDBGMjAm+o7lXMasNr4BTeEVOk3gvEm4ED5GwagNBJC0GQeAXDAxEMewWDpVARRMmxOG5I0FS2GmrMOYFQqhpEhIEXQsB1CwkkEIDFaZUC4JQPA7A8FAUJQhBZH8WQUEImnJgW5Ze0wh7GzNMjAm+o7lIIexME5BTeEVOk3QYGuMIqiYL2iMhAm68r5txkgVApGmSEiQcBxGULgwOGipVzQBBGMjgVKWmxlBmChlcWcxSBBIOc0mI4S5gpPSn0yQlD5N4qgXCutR5hRETC4LhfGm6ED5GA"
checkStep "u1CmIdA/9+7v3v+/DZAld6qAgSAuCIAgJA2BA+BYZhvBkPwRAVDUPwMCREYPTijbF2AYEgXAefYGCshh6N68Y1WjhJClEeNI/AVCUYwpBfZsF5jg4CqFweGRT0qR8IzIuV8LYNwmgEBaDIPgrBQRA5DcEQ1ARSgKBWZp2kJQmRk4I1QIC1CyJMEIGgNAGB4FAcZwMDlDshBUYwbBbRsdR2GPlougxIyp50k7ChHm7kaYKRICxFULgoJLV6HkbokgTCCIYkAoSgCDGMICCNAEFRgLuLoqg0TtGm7szI1wUiQEiLI2gaBcVwnC1ioQRNk+BqDYQg7C02QrmfBCMYGhICUZQNBhJoJieDkDIxR/AKUUD52BNA0ERvBtF0xAqZIHgqCOTYWiabixoDlKTQaCVJ+/DQRiEHNGCX1PYLALFUzQACim0CJqBas4ahpWhHud0QAAFAUCwVABAkbwEA7AcSQABwfA/AssQ+B9Rg8B+dYIRcnhApBsBwIAgiKiiYNlsNrAqXkaYKRICxFEbQtA7IglBSSYXGMPyeuiG3Nmb0+I9QoB1BMIgLLjImEsGYTQiAtBA5DkRx1BoSgVWCzIQjZEvNSNMlQcBxGULwkERrA1ik2SlobAtESPMiooxQg0AxAsBwIAvAAFGMYQEEo3g2C0tS2moDxUiiUHo5RqhpEhIEXQsB1CglBuKYLj/NwZOz8Kac3YuR7jWChGUHwgAothaSimFd4ux1DBGERgKDqJo/AtFI9jkZFN+MQaCVJQuCXWmEMiYPAjM84ooxgCaLQOApfkMj0E7NuF8ZgGHWKQOg+CjJYlimVTCqrA"
checkStep "v1CUBoA/9+7v3v2/DZAld6+37v/e/6/PkBU2prCAuCIAA4Pg8KSAKGgRAQMBWAIsjOFyPYhArRowgtIfEEXQtgtABLCFUC4JgdAUJQhBnG8lREkPCiLoWAtKMRwtoeK/CWDsJIRg2AyD4aAETw4BgiL6JoTjUMuOISiBBgBNCzIQzIrUDTJCRIugaBmk8AJJwQg0AxAsBwIAvAsAgKBKM4tgIIE4i5KlR2Z8RQcB1CoUDndom3tjeF5IsQQFotAlAeCYCgdA+CAFBkPwRAVDEJBqEYllaTmAZGRijUDhIULInwQgYA2AYEgXAUJQhBZH8WwgBRQIwFzVKSszYuj4CiNoWAXF8pQtIKUUDpfg6AGE4uAtN0q5XgADmRIiAVGUTQYCaio3A5ASc0PgCF1QudwMDlDshhoJLV6HQDANR0bQbBdMgaGyB4MhZJqtJGjOUqMBpJUlwvH7U8/Hg//BUkIxRjhwV9D2CQhCNW+F0Tpg7uv/72/+9zYd5Dmu7++vb//3ftVBj1/+/d/b3f9Tdy7Sso7/39vd/9PRL1Cq5/jsx/2/3+0Y0nFRTBAXBEAA8HwPA5VEDwIAImALAE2RfETcsQAooioIWTJbzKg6FpGmSEiQsB1Csjo9RogSAPB8NAocgiKirIKi1UC0wUjVArVqXkaYKRICxFEbQtA7IALDkkwuMwmLXaEky8I75Kac346xcj2HtESPEaQdADC4LhrN84wIjiGTEkfQfEes4yykgRErB2EkIQbA5BcNAETQTAjHAKu4oieCqHoTjrD+uYQAYQjwMC0MJI1wUiQEiNoWgJJDKSCMEINQMAbA8CwCAAAADkOucTJgSIleFhSSMsQIdQwhYKRRaJkeQdADCsxwOGDaMkSOCTgEmRgGizMmYSQqhpEhIEXQsB1CAXFULCx/M/zmG/duBEKJdQLh0DhGMIwGD7YYpgSNaRJiQfh6KlAeC0DwEA7A8FAUEQ+AHBUNQkEoSgVWyOY3h8UaEJMjANmR82I1wUCxFEbQtATSEtCcVQjI1icph0WqEdDooRLh0DhGUHwgA3FAcByWIDzEmS4IBrUTS0MaAo3AfJEVhpQ8/ngMLjL2d47SzjPBLOqHc346xcDBGERQirULDBSDEDwGAjA8CAUJQhBZH8WwgBRQglBIrldiCMEZJmSUk0DhGUHwgA3FMoxQKQbDtskeysN1keSc346xcDBGMjQEB1v0aivEmZIqipPu2Y7isNougwE2lo6n0W8/Hg//Bs3oaS0BesIQjnTiOp4DOK9ZIGyKgmHpGmSEiQcBxGULAsMwVBbZAz2MlkoX+wJIlaMFNq8d346xcj2HtESPEaQdADCcXAE2xmHxg02QrGTxMbzOSTJVTS0M0AwGGFV0AUvBMGzUHPU8iSNG+/Lw//BaeUNJ6wTiPB3NueM3QgBzIERgKDqJo/AXGEVh0EkD5lxTmBF0AQbBSToKBnJGRcLgRGOa4xB/MIOTRjPDvMGUQaCVJQuCXWEI6JzIi9AMywRDPOIKlVaEnpoxnhXGDKocgNM04ouS7DaLojByB43jHKS/IZGpJ2bcLo9xYCacYpA5A6LMmgHLWpoZ1kg6K"
checkStep "w1CVEOAKAYNgrACAoNg8AgYCiDAVG8SQSAnKkxQ2BGcJHAaVYsjiHSQ4mnReNVumESIdw7gmCqI4ZgNGWvAOqwWHjSsJy+IREoVhgDeEkwRlEXTsfJQyCgTF9p6UpukISGcpnhDTcfx8LVJJWjVJit0tIsQMiSAPB6BYCgdA+CAqM4lgsDiZIVCnNYUC3q8y6cQwlzLqLJikBXKHQ5BDTMPJngVJumwlngQhEuI8OopgmBwvCd5cxhWFGMoeTUGVSsfRfOQTOPvCPse4qR9BjBEIoBUfqOVqLJikBXgWFKPYnGZ28+0+QxPN/0VjEO5Le1ErZtjVJumA+mRhBt8m70tY9wVj6DGDIQAInovQTRubc9YuhICcQQdBix4yTgk5OsUQNj5OUYwPIxWInyHhaF4nh4PWN5yTDhuFhEC4/7vX/f/9dHToFzeFAsGwVABA0GQeArHMGQgAQMBjHs1QaFIhhvJiiIHBjwaZkO4dQTBVE8MQzAYUiNi2HZKlIClIWAcqQdJRk0zA2pRGBh5kB0LpWGmRYhQomXNxasKRlEmloXh9WqeMOYFQJgnA9AMBwOAfBAZHEzw3ERRQdKXc0WSSjXFnXUOQEKKPYYSLDrSUJx1EqZo2mcZCNRaiDH7BGicR4dQTBVE8MQzAwMGQVCtK05xfGNpMLSJH7DLR8qJWzaHVS0nbFQfqOVzuUXSEJDugqEaV4ygyD2phMCCzJDoXStMmR824VTsGrSUJx1EIGk2G+C9q4ux1DBGMjQEBqJo/ApJIfyLj9AjD4LhZG6xwbBFeURSMG/coxhlVi3ApJEGQaBlJsay/fAKRMhI1yegQNDHINh/ckP5lxeg4O"
checkStep "xVFiBIAWDoNg8AgzCCE4RAY8gOE0PyVSLEV/UMSzu0zwhJK1IjgWE8ZxEtwC5IERwChmKLNKB8EoHgJA2B4LgwBgfFOb4/gJGWJ4NhRJI1kLQkhzso+MbLiToSirJ2vcOoPVnqZXqLJikBXQ5B70yX8qJWjsGQbDfh+nc346hICUEwbifK+PYiB9EEpQIErEo6D3PDLk2YBibCNEKAkBIDhrACAYAAImgmAiDofkrkySCOqwWHjSsJy+IREoVhgDeEkwRlEXTsfJQyCgTF9p6UpukISGcpnhDTgWFCO4Zmda8IQ4GvWInybkbJxIe1ErZtjVJumwFFxWcjJsQ3iSAPB6BYCgdAgfFObYUiLOGAaIJtKcZwWHDGUvJKjKJumY/y5g+UdqmdpukISGcBlHsTLfxrmYNWl4aC0bQol8FrHuaYMAHEUXgYMu8EIZuDvEkdQ5Au8EEKkALFUzYuDFG8DSsFyp8RoWB/My80tAArB0GQeAwZBpCEIwjAY8g4EuRQbJXToUjMCuJMhQEBLEGHkUpEwTA7AcHR4A4shVCGlgAESN5CEhnkhbPw2i4EWloSirJyaY/yYh+UdqUXSEJgyDsTDAgVYPgam8HpYQajsCLPWgEgIlU+ztkzIebstIOxrmYNrdsKx1EZNQGhADxd2bUAIDQGCXBEAwAAQMBjHEHQ/IZJpVhyDCOYOlHBkRQYOZA9SqlhADiIwSByn41khJucMUYPQJCrSUJhOGeQotCXLeykYwYABC8IQaFmloXh9WqeMOYFQJgnA9AsDwXAwZDjScxx+TDAhLDKPYrj6N2Aqkj5GPNi1s2xqEVScNx+F95AHlkGTJHnEJAB5TcRxZnnMvMOcse4qR9BjBEIwjA04QaCpk0ixyKRE2DMW4VRfqOVzuUXSEJQVCtKcZQ5B52sTDyIIMnMgeJRBR1HaZkzbL5Mi3Gvai1s2xqEVScNB0Tz3M1nsGToFXPEYg/ckPxFFndey8yYdy6hrG1HMGQgAPCgYQab4L0ri7GXPEYQEBKHICFSTomh/L7Bi7MEhvE6xg/c6fKGzEihDrTINh/ckP5lxeg4O"
checkStep "y1CVEOAKAYNgrACAoNg8AgYCaCY8AwRF9E0pRKGXH8dRkELUk3A02RbM52qs0h56ysFdRMQwkk5OJBGCkGIGgNAGB4FgFAkPxFFVfQtIRTCLEcwWDU8wWmwC5IsQQFotA6iYShBCA35IHg0BeIJwjDDhFOHkYI4w6h6DGD4RgtG4lkiH+sYLjJahFyRIigFCqABbaUp5cQWk8IybIUiUWMXJ8SllSAPB6BYCgdA+CAKCIfgqBWoAZHknSjI03yuNnPyXsgY1RHmrLGIESYIQagYA2AYEgXAg8Jq+gmI6N4sDcQQOAbPkgwcoPG/C6H02p+gxAeEY2EtN0q5XgADiIo3GFKENpfQCnOMXXmtoLiJFGIAaio3g7ca5RxDfW6HYGhICCboIFhJQOAbf8u5WR+iEHIHgtPe3cr4jw5g1DXNqPYMgABeEAiBpthgO+CR1Cngs5y9m8FVWubc9YuhZEiIAhRcmg9MGjZnnKNJOCvkFJPizHybwBB1FEmgWFKPYYC5ASc0PA5As9x7mbFBSm7waBfKYzk3NsGRpsPC3KOHwYExb4/pRMUExvtzBtG+IQhCRgEZqfA5AM2BJLKA9x4cAjxMXx7mUGhXAQBArBcFQbArHMGQgAQTAjHEHwWD0TQ9A/OkiREhSEJBsBwIAvAsAAqEIfisDuoo6Dw0F3bkn7GQvicEXPmbIwgIC7B6wcdxABK1wLJFP8ZxWGPkqrkjQgBREsQALFMX5lRJixBlAeC0DAkPAkdwuDNiwsJ9tsbbSwCiVHdYuuMbRXETKMQwkEB3A+SJojsIqc4kFrFGR08YxR9g7GXPEYQEBBqk4ixIWjwljBF7BOcMEINQMAbAMCwLAQlA5TkdwFFRfg3UknTPRdAvBcS66xcDBGERgfGOBJyjMJ3A2D0h56ysFdRMpwABwmHzjE0xXIZRU5gKDWGwXCTdWBU0gXCypY4miIFNmqc346xcDBGERAUUxLGqJo/ApJszacwLDWKInifiWj8yIyyDmsI5RU5QeDOIomg6CcZQUFSTc44lBlHaeMJgXCKHQ5hmHTCYpgcKTVisA"
checkStep "z1CoBIC77+X9P/9+DPwXrgtv/f1/837PABvbE2+v/V/zfv/AE81KY7//X9P/9+DRwXrg939t/e/62f1Arvywf/3+79rb/VDs+KD/ff7v3vu9XNw6rM8//t/e/62f1ArvygCAuCIAg7GCMYGB4HAETg8DWI4PnAVqAZXh2XkqyIAnGIfibMbB0FxAhPCBLCFUC4JgdA+C4bA5DcEQ1A2zk44WhNAGB49BVCkPxpB5gU9ZLguImUYggdEMywEBVcOpUkYNwmgEBaDIPgrBgYCaCY8g4AWIoCEwRF9Ekix1BfXsQReDQbHtxkbrySHmrLzW0FxABTSm7kEYIQagYA2AYEgXAWAoTB5TU9ZLguImUYgAspRlmzBZRyjoyhzHybIUiUW8SQEFYYiAPGHZgiuSe3YEDNAc6QvF//B4/vAlRiRcOIsAVX8ggqQhFCOYrh0KOdwSB/PghJKgI+j3NGxQvl//BUG5jxHhtAMMhLHbBCLwlDfdCLgCIi/4dDe0IXieL//HoMSMiPGbBKB8EoHgJA2B4LAoIg8BqGYhCtKs6wQiQCJOGCkGIGgNAGB4FAoSg8JyO4iiBDq+o4mebcmwKl+Bqc48h8Gyt54GhJwekCF5LScwXCzMANA0ExnCtF0xQ7CzmE9RvJ//J4/vB3OyX0aofANA0ERvBtFULyZHzINbS0HYnieT+/Xw//D+YsFIsAFKqhc7oDz1lZL6iYShBCwGGnJ8ihLRCger4kyDm8IOfIvBHEUXQYCaVo8ghJkDIxR/AkDw2HvbuVEIZuDXF8SQEFyBYzk3NYNy2nbFxIOHwXCzMEVB5AMzpfQKjWD0Ag5KFJOpwSBqKY7jRMMZ4kSrhPCkmwTFIHguSaYcOoIR3ibFMGR8G2+YEDTG2Z0a4jAFKEBSkp+BM2x0B0zrFytjtAEGTgLs9x7mbFfEOHwclyI7MQYf39q//v3e6ZWfEt9d3r+//+7/GxUq533dv6///t/bFLylff39q////+vRMla+7uv/37f38h3HiqPv7++f//dzHgXIj+9u77//+3NfAehFz37uv///f38h4D0YvVAwVABAc3QgBzIA/B8DAETgJO+zJQlKQ2VQqKjAcaAUUhQJSUYn0Kg6E1LuuMbxkCDEsjIySwiQBlAeC0DwEAfB8NAAAwgo8D/fGg2lcbSer6EPEXdUvoDz1FTKETyyM3tcyyImYI5V2VMEINQMAbAMDBOTYs1tgHMZRk3gcFeIIiYMknErB2EkIQbA5BcNAETQTAjHEHwCBVgAKu4oieCSx46gvLybAa7oNmcbrA6wcdZ2iJFGIYSyhjkADBSDEDwGAjA8CwCAdK4iiBDq+MoQXETKMQAE2ymGVaGTsjJLSeEVOc+QeDhSkyiXCioALF8/QrCjMUewRDDT0uwcK9W4/PA//Dw/fB+/PwUlmHVTYpQNtILlAeC0DwEA7A8FAkPQgKJugsD2doRE6bZ32bjFErO6wcdRXETKMQwkEGjYNiAXCJyclXGjDOcMEINQMAbAMCwLAQlA5TkdwFFDGU9RxN92AfEN26zwDmsI5RU5w5D5NkbzxNWG4gg+DqLIMh2OajhvESToihZG0Wg//E8/vA//N4//BPJGHsCA/YGpUXp9RHmrLzW0FxkCDEAhRcmwLGjtcCj0ESV5Skvk0fovw4gbBPYyikHRlD5N4ggaCqLIMBXGEVh0EHOeZQ5hmHvN4lgyBUewwknGNPYpgTTTVisA"
checkStep "01CVEOAKAYNgrACAoNg8AgYCaCY8g4AQ+EXUwZHtaUFSFIl/egEcQgAbNoegMCWA4DIFPslJsQOCBGERQvtCQdYmtYgAQDHnbQ1A5AsAwoDpD8QSgHHGCLkyobRihgDXNqPYMgHB2aQ9AZEsAgXSKe4zitMmoFWIHhICWIoCEcyRPDHmspRlmmKZRyjIvhQJSZxclwLVWKB8EoHgJA2B4LAoSg8JuogmIqF5sDOIwKLx88BUxjwCCMYGhIC6t5q1HjLUtdqPYMgABeEY2Ex8EB0HQtNMF79gADmRIigib6thoJ+ZcrIhTBoOMXXmtoLiJFGIAaio3g7ca5By74Nl5RdLubc9YuhZEiIIshiUEmA5As9x7mbF5LScQ+AVDScwrJDTIHQ/gzBIHgtPe3crIQycn1DXNqPYMgABeEAiBpthgO+CR1Cngs5y9m8FVWubc9YuhADmRIiAEGxZC2zYMmdeq0k4I8SWk8IOfIvBHEUXQRAhJoVhyDeNZYC5ASc0PA5As95VSgk5OsWwIFPc8pg8BqG8xA/MsYyaElyo8wcn8FvSaqwYELrEvh8BOCoaA7ZCvk4gYFyBIaiOWcsJxxvg+MkPwRAVDYPT4lEHsnREowLkDwYHks4nyHjmKszK8yrEAUAwaAXBEAQbA5BsewYABCANBMeQcAbNgKBynI7gLKQGBfAx0F3bkn7GQvicEXPmbIwgIC7B6wcdRXETKMQAyIYe0Yh7GzNEYQEBLEwSBzVeZUiYcQJgnA9A8FAUJQ+EZHcRR0H4NF550TUHwbAnkueM3QgBRE4nhTQi8ITyNg9AdYuuMbRXETKMQAMPSQHfhkFRlDeJ42GlHaeMJABKs5xQMTdmQU0Y4wdjrHzNEYQEB4FDXGMzA5e04xSOWKIAxhjJElDm+IdyQkHM5RU5QeDeJ42GlHaeMJgvE6xgnK2z4yhdWsUoExeghD3AYtAlHaeMJgpOmrU0YFA"
checkStep "1VFmwcC/df7v/Z7/tVw6PF83997+nt/nPBr/Uwf33/7f2+fbFs+TB/9X7v/Z7/5TQ3vI83f97+nt/3KBr/Uwf/1/7f2+f+E09LC/9f7v/Z7/tVw6PF83/97+nt/nPBr/Uwf/3/7f2+fbFs+TBWDoEg2AyDYCgdAgUBujA8nRyNkdw5FJMcAyrJDTMhqfQ6DVE8MQzADVk+Cs1RgO4JmdI+8pGkhXhHKGkHqHUIk8HlWs8wIKToUvJsQWjVFXS2r4QhFGiTgYGSYYjoaE9JSfoignBaGYoC+BJBiXOWgYf06gQIqRY5hJUYDFVfCLsApFhgMSb4nHBgSR8KpAQGgMEuCIAgBAgqEqYAVG8SQ2BxMkKhAFOWhXO6DlTocQCDFOUjIQyFhmCqI4ZgmBErwLnfEKcYEiaESR5MnnPSvwBB8WQcITNSZEuKQCfJMzQUFzY0Ez4LUJwRATTkSybB3YUmgcK+1IJj8OMLhOG//Bw//A+/LQMizBnWSZQDA9G0WQHD7c8nBVCcEw0Epk8WwNGlJInifNSyIvDzS8/fg//GEj4cwplUGsUQlAi5QSGDvsRKnQWhAEWcYaiUSMGR8GJsMESSG8WwNGlJw1CNMUERFG7d8/ng//HEj4cQUjQCcsxFHxscDSOR8WwNGlJw1CNMUERFG7d+/XQMizBRNCJwbB3YQZChxcayxHzh8nxJPJZk3hrFub9/HhYEnDCLQYMvEPHYnj/MpMWVcJZviDFGQYhBUZwLBZHEzQqEMtiEIe5oPUOhyBJMU4QNCUVwwkcCBS6WcRopgKCeGoZAEoQsCZhU2BPfke5g1tiXJ5P6vowhRIqRA/PkPBdlEUcET3iUEDre+4Oj0LCyQNB1F4ohBDpI4tgpGpI6TwSBVCYdjJWKgeRqbB5DcEg1NC6pMWMibFc0wghUEkRQsFpFWHwbB0ApPRZkzBY52ImuFpIAwaAlAsqQbA5BMBwOAHKMgAcWwdEhDEnAnXkwwvHN7UjIuT6DVE0MwQF264HkEIe5YBiQe1VMCRNCLPwxGVLUzy5LzvgIFtISvs3YgRcnZFFAyAkhwVABAMAA8SAMtSdKSg4ljrZSaILknPSvYoHLFaTMwocQCj8H9XU4wIE1IESCNR0bgsWWH5rjkGkP4pxbjYKRRcnR6FBZM0jWFNP2PcR4dQTBVE8MQzAQPGZhU2xzHpXoBgOGkRQYO3yGRMOgKB6B5n2ICWBJQkaQrA2Dk/o0S/FFOMCRNCquwXCXGMjhMCSLYk0fi9GcEQ4Jjj+TQNMBiM/6GwsC3ZkeRQGOIo/giA+VwXCyIQDA7S+NMOYvBHNaeMrgvEuMYGDhBkRQaBGjojBjmKR8bo9xeDaAoJiOG4ohPLjIGiMOgGHWKongSNUFq9RJCWBJQk9OrA2DA"
checkStep "3FTTAIAWV4QhBEg4EGqImI4+gRFCFIVhqKmI4LA26Idi/Qe5Yf06gQIqRY5x9g1AbCSEoNgrBOLIVAJBkxQIErE4ajaEYDFVfc5IswCkWESb4nXUikKmA4Lg7IIdifQSg4ljFI2HtOIEiaEWeYCF2QR1HXOCLsApFhgMSb4nHBgSR8KpAQGgMEuCIAA8HwPAhCUvQVFTAgAFiVo7lfaK7woplKvSyf0fRNiiErBSEoNg8AuGANBgYFSHYwjsQK745Tdr8H9XU4wIE1Iowg3CGMo5GagEIpPRZkMPlA6BYCgdA+CABKErQWIldwzHpXOYdr4VS+j+LKcYEiaE8/Q+EsqZqTmnUEuzI9igMUTQdBOaYwQKCeLYqRKi+EsWwnCPhQrCbPUF69Q4qbFsUQlA9EgaYZay80t4eA5DcEAWBViK8yti8Ec0wghUEM6QsluF8WANQKjcP4cAW1M1JzTKCAsqwhCDIAxJ0hAEKwdFTEUxhyFmJBbdkOxME1geSk/o0iaEWeMrY0wagNBJC0GQeAXDcWAotkTHgtQucotiOcPZaRkhaYlgMSbsHIpSJgnA9AMBwdEhDYrj0JSg4lTJEjQUjwyDcsR1C1sc+y8LISRLi0L7NGYE3ZWRBgMAZIcFQAADAA/B8DQoA1Lk9RVFTAguc6e5PkZI+ppxGjmKh8kI/RpFjQUjA8lgrFOgeD4hg8Dm4Q+g4OzKyQNsydG+SYGj/Q7NMxZIyagNBJC0GQeAQMBNBAxKkOR6AZhU2xzHpXoBgHEctQC0VAJGs1wpDWKUiYPQ+jSL9XU4wIEAAgBSHXCo0PKky2keFhS6RkYYhQ6ggDdHqu4yhTH6wdDID1wKpXEkh+DyRQDAnO+NMOQGDc2RrGhA9virFhaSMEcwpjfDlAeC0DwEA7A8FA0jRXOdvkFSZHPfkehGAai4sDZEcLrEy4AWLYkiMDu5QlAla0DyPtBF8OUNIHseysHgKB6B5n2ICWBJQkaQrA2Dk/o0S/FFOMCRNC8lwlBzYM9hMCmTItgRS0WASUEdoHR3hqLuc8nYvBNR0bAZtEsx6IfdIRB5Dea82oHR3hqLucwRAhnMO6PB1wEIy8rbAzKcnR6FBZ4LhZGiqYGDZEMnwoDaA4sz4A2lYvDjRGY8q43weDaAo3g2CO7g2GW+Yqj5Xcs5tR0hhIjDoxheCK1gVNPamVMOgVQCENEZPA"
checkStep "+1B4AIAyCYRgcBg0H+PIrhrVeGoZgDFcfQSChCcXhyFMZw/AZV4ZBtOmdUMwIgGEPFGNIPgrBOLQPBRKsSIsgEC+HASCo+jGR06wOEGBO74BUxg3cx5eBc7oAQGgMEuCYAA8Hw9BTEkQAZUcdQFh0OP36psJIRg8AuGAqEIzhJFGIQsIEiRqDZrkTSwnQCZFCQYAheCiUQDApaMmJsQZkkDbGWO42gECcxxcCNZ04h3BVEeR8ABAZBsIQuAQ6D/HMxQWDPD0MwhCLMA3HMqQoA3VkqwNBVcodhyF+HYggsKkPgWH3TKGYDgXAmhQWppKhTGNsGYTQiAtBcWAsUwcJnRKRkcYzwyB3G8PQqCmUYgg9NomliPqwEq5wxLjXIFAyAkhwVABAA/B8DwEBVcwQRwLB/eEGSSjJBXEeH0UQzA1LywssQoA3Vg8B+uw0FbPebsrINQMAbAMDB8SwvHhhk0YSwFh3BNFURQzA1LguIGIwKKElbFwwmLN6508YY0GoMMrB2EkIQbAwSBVCMpwABiFREHYwiLLStJvl9OKDlhJNQMgkNBIsw4wRyhNDLHcbw/AQsILOYDAkdAVE0MAAg0RHXapMq5TzwmJI3guQ12ZnzwoyQbg0RxGQxf80RbMJZkJJcySmUUdYuuMb5FyqiLJ7VcowACLMArOMkATKEVRGFXH8CTxIZgUhJawLkXGDBSDEDwGAwLBlDEXRMF3kk0YSwFh3BNFURwzANDAfeANJscRsJZS83ZFwwoyQbg0RxVFZVIjBNA0uYcAPa4zkMJ3Aa7Yn04A+1IMpnOaj58l+WhTun0h56ysFEc4rRGmXI"
checkStep "/FT4sAAKA4KgVFCAILgFByF4QhBEwfAhCcXxEBgeCO/IijMHOjcr4+QyhNDLHkQAZUcdQFh0OP36psJIRg2AyD4aAomgKB6JIShMHmUYgANAkqxYmwClRSOsZY5gbDSI4fAR30kRjHvDURQdHETwXCJImdk25HxDkA6fzv//7//7zFRj92qCZBsIQuAHKMgAAhCcXRFHKXAAwCpRNxRagEpJhSPiPE7IGqcfYzwyB3G8PwpBpKcTwXG7I0dQsENM0MwAByHQrD7QunUMwGAvAMDhsSTVCn8UY0wagNBJC0GwZBpCALFMXyZkSEJH2MscwtBJE8PQqCmUYggbTi9A1FMxQCCFDMoSxHVYsBoayhjXG7BehUAIDQGCXBEAwAAwfA/AEKwdFTEUxBoSgaGOqYukzIMQQ0pmH7HuPkcYzwyB3GkQw/AnG8lBeWIfgvLMdRPr3G7KSDEDwGAjA8Cw7DzQAvE87RYIJNmEcR4dQTBVE8MQzA1LUVhuIGIYWgDMCq4GiXPKMpnFZlMlT1Di/8/HgSSdkywsGYTQiAtBYpgKBmUYgwhD3GkQw/AwqDDJwkCRVkRx1BvwUMSGIVYiG8C5lxQg0AxAsBA8SQ5AxVETxNJJNmEcR4dQTBVE0MAkFynHQ4DdjEdTMKBFFUTRP9tMdL6Q+q3YNkUYSdHiJoJANA0uYcA7S8OUmEFTWBsHgtcWguH4eSHmrLzWQwhvGZYehA"
checkStep "AGT4sAAKA4KgVFCAILgFByF4QhBEwfAhCcXxEBgeCO/IijMHOjcr4+QyhNDLHkQAZUcdQFh0OP36psJIRg2AyD4aAomgKB6JIShMHmUYgANAkqxYmwClRSOsZY5gbDSI4fAzJE7R0NNZ04h3BqIocBiJ4LhyESQM7ItzPibHPQCo/N/+/v//vw5gJzerKkFwiA5CcowACAEKwdFVcocBAALkG1EHpBSkmEK9I+QsjYoy9hNDLHcbw/AnGkqwNBfZsjQ3BxS0wQzADEIfAtOsD5eSxAbA8CwMEyKNVJcyThRDrB2EkIQbAnFkKAsUwcJnRKRkcYzwyB3GkQw/ApKYShBCuNJ2DUXwEDJIUMwgKFfUhxGgqJHOeZsH4FSBgMAZIcFQAADAA/B8DQoA3VMRQFHgKBqZ4oi5SOjwABRnaesf4+QyhNDLHcbQCB/DcawXGIfgvLMdx2j3G7KSDEDwGAjA8Cw7DzQAvE87RYIJNmEcR4dQTBVE8MQzA1LUVhuIGIYWgDMCq4GiXPsiyvGxfUWitRqe8/HgbAIrkmTrAaeUSKDzagNBJC0GglCqEYShBCHOcbQCB/DArOMkATKEVRGFXH8CTxIZgUhJawLkXGDBSDEDwGAwLBlDEXRMF3kk0YSwFh3BNFURwzANDAfe4LhoKu2ofiMJcQQbHtxGHQDAtLE9JcC7ScFbcwNAaAodx4AWBJQkMJuitCYPQHmrLzWQwhvGZYehA"
checkStep "BGLSBYA7/v/7u/9+3Zw6joJ5gbDSIASVYShBCgTD2RImE0MgkAq/YxhwS06wOES/YE4sjHQFDMCAAQtllFTQyz8ZrB6D0Wc5HiTMnrL2JgGEXNeKMaYNwmgEBaDIPgrBgFHmkI4mjeeGEFYIQagYAeBYlg3EALAc+RZKrioICVLkrqfQGnEKpPuI8OopghKSfdOoAQGgMEuCIAgBAg/AONAJBU/hiiOKqnlvB6jYijZJTj2VkGIGgNAGB4Fg3HgqEGZIUAPREOTiocM5Hmz1F7EwWg1AbCSEoNg8AuGAqGYxhFKO6pignBgNHCZggKsvRyLZr+YE8aPixACEwPjCQFryCMKoRgTARBGCkGIGgNAGB4FAUZwLBZHEzQXEDE4hi3NoKBiDoqQ3icMpiGFIXgTAmnsF4cwFh3BqI4ZgmBgqEGZ4ygjGGM4JiqN2cIXjQG6iYSBonmeB5Y2jc1o+gxACE4RgwZGXBnf0d0YyzBvxaIpwk6O6ZRTAxBsAAxf0Vymq//AEj4jB/MuVkjJLwogGByF4EAQMBHE8lQaC5AEVRVBzSg2OqPIQQxqkiLFz4k25HxDkoANIAQyB3GkQAkqwNBTKMQAcawXG7IQDD0MAkEwGL7OEcjdIUzz0F1nUm8txuiiBDBSDEDwGAvAmqse4qxThRDrB2EkIQbA5BcNwZBpCEIwjAWcIsEtOI9z4gHQFDsBwLAQKGw4MbOeMEnILQjA5Ck1w8EJNgxGbqOcMwYaQ6jLCvDMUR6rpKFAyAkhwVAwfA/AcawXGPCAFFd0zRRVE0HxEHzSWBsrINQMAbAMCwLAvPgXCKHIVkqZTCuI8OQ9CVV0FxABcmUREDsKaMVJyyagNBJC0GQeAQRRH9cUUFBPDAHNEyABVYfjkXyWFqJ41eEjB8IYFQWgRBNCsIQuAnAs6ABH+akh5FyQg0AxAsBwIAvAoygXCyOoLiBCTV8MQzAwIDDG8ERIDmUYWgTIOiFNooRWgRBNCsIQuAnAAH303C0/TaSHEC1chqtT9BjB8IQ0nBGdYuuMbBBH+akh5FC"
checkStep "C2CUBIAKA4KgAAg/AyrICqEgiBYEAqEYBgyUapxaEDEYkhJCq4Eh5QSkm7DuNIhgTDgqEGZIUAzs8ER4MJiyxkfYOXXsTAbBWDsJIRg2AyD4aA1EsUQlA1MMQgNWqGESwGAjA+I42gEC+HAqGYxBVGsxS2BmWZIRIhMKqI4ZAYzhQGIoC7bk8S2qPGBv2jYMgAB8zoAUxqsAjCaE4EQUghApBiBYDgRAeBQlBvEkdQMDdRMQAbmsGx7muFfEOHoignBaGQVCjMc0wgBPRIOgoUEnJHTGnuFyF4EAQMBHE8lQaC5AEVxsEotj6DCEUsKp4SxMOpd+R8AJKQDiAu/fn2d+3mPju0PYSBAXBEAA8HwPA5VkAUMAjAEIwjAQlA1MUPyRFZfUVRzADEAhzEyIaQWgRBNCsIwEBZOcGBmFEnp5x+hOD3HSOsZQCBnG8lBeJocg4KSFpa2kgLCvDURQzA1LUVRXEDEYglmicDR0EdsywUGIyyagNBJC0GQeAXDA1EsUQlATKMQAOCw4MTSExx3L+xJXADWkDTUMp2MGoMQym3X9EGCkGwIABI0SDAAgBSHXupEQpf0onQK9KSHE3K41ekUNZBGF0I4iw7gmCRWOckcYzwyB3GkQw/AQkEg6UaLJmibSSaYMwriMKXEeH0UQFBPD0MwuDNiAHNEyABVYfjkXyWFqJ41eEjB8IYFQWgRBNCsIQuAnAs6ABH+akh5FyQg0AxAsBwIAvAoygXCyOIuiuIGIMVRFBPD0MAUlwIDXGc0wgBPRUtxmD5aEyQXETKACq41D7b0Tz3M350yD6FIMh4M//BooxLjOSBv2jse4qR9BjBEIQ4soBZBGF0IwiA5CcCAknTPRQ/PpJdQIUzFq2O1HMGwjARfGY0h56ysFEc4rRGmXI"
checkStep "D2B4AIAyCYRgcBg0Hya4ZgmBw9BJJEKwEB/D4ZhQINIiXsJIRgrBOLASCo+j6B2dEv4NXcuXAtQKAkBIDhrACAYAA8Hw9BTEkQw/AIJg6PWc46Q8inbjA6psJIRg8AuGAWKoSgaGycYShBCwGLVDsQJkwQgYA2AYEgXAUVQ1NjYImANAkqxYmwCnU+F8RI5wmhlDuNIhAXcMnQTGNe4dQFhXEPQAQWALCkLAk+w/BTMk1w1KNDg7DSSYUhQBurIVhqK0uQ5C/DMQQWFyH43BtOunUMwIAvJIWVklxEjGWDkIQbA5BcWQqAwSBtoMXyZkSEJH2MscwtB/DkqwNBmUYggSFCVobkYP23IrC5D87gWH3TKGYDgXAU8RyPGU1R6VxUlXIFAyAkhwVABAA/B8Dw9BjKMRQFHwGLhlkRx3F1LMkom2Qg0AxAMCA8SwvHhhk0YSwFh3BNFURQzA1LUVBGIoXgvBs7SYDjtWBEZZYUZoMMrB2EkIQbA5BALFUJwkCDEAjzExhBLusI1m8W27oMUGmkN9ESDEDQACt0OckcYzwyB3G8PAEWyqDDJYShxGehpYEdUEVRGFXH8oRFmoBvMehMEINQMAbAAvEUOQcFxUcTSSjJBXEeH0UQFBPD0MAANJAAQ6ojL3UapMq5TzwmJIpRSWkn5SzFqlLtdsYxOJZSWBMMqM0GIdUcVRWFiJY8gMG0AQ7CyBIBhhajDYuiMJrA85pMA5AkgwQNe0wnJZSuB02xOpxB8ohPTykcDotjdSMXRkHZSuB4zTZAaA4bj2FmNJ6DPVkFynnxEkDQCCD1GHQUF9TkJJcCVFMLRJwVAcCSkHZSiOwcFRekJJ6gTS+8cLgnKyC5zDPaocmMJ3Aa7Y2kdS7HIHgEE+YRYS9tuBcPheYe0QWIlzkJ5GQbHOBJyjMJ3AYuiIPykcDwJJfeuF0h56ysFEc4rRGmXI"
checkStep "E2B4AIAyCYRgcBg0Hya4alnBaGw9BJJEKw4JmM4fAPLo1hdIzOKGYEQDinCuG4sAIJg6PqHoREtOsDhRgzOeAVM4NXcuXAtQKAkBIDhrACAYAA8Hw9BTEkQAZUcdQFh0OP36psJIRg8AuGAWKoSgaGyc4MiJFGIQSA1fYcmLQCHJiztieC2AYEgXAUVQ1NjYImANAkqxYmwCnU+F8RI5wmhlDuNIhAXcMnQTGNe4dQFhXEPQAQWALCkLAk+w/BTMk1w1KPD0MAuPIJhRFCF4uiUFqqQ7ClL8PwAByH43BtOsD5eSxAjA8mgYVRWGTMaYNQiAtBkHwZBpCALF0iycJnRKRkcYzwyB3G8PQqC3EYShbT6GJ2j9NKMpuDNnU9giPhaeVUS6FSBgMAZIcFQAAwfA/AcfwoCTE8PAsxSYJZU8dR9CDJqpNEINQMAjAAvE87RYIJNmEcR4dQTBVE0MQ9CVVoLiBCCq4GiXPMwSTRWRVSqMQklMMrB2EkIQbA5BcNAWKoSgJFGIAMOTkEhjAmJJphGATDS1cR4dQTBND0IiZBZYKa0TYIQagYACQol2hjNDLHcbQCB/DAhls6wQCmUYshXYKGRUFZUcdQGIVYiG8y4FyQg0AxAsBA8SQ5AxVETxNJJNmEcR4dQTBVE8MQzAA8JRQFdjEdjGAaLY2kke+JqvV0BAAkOK+xEk8MJWKCNBde3om2fVQ7t9q6CVbHzmsTSSP/E13y0tbA5rej1QShJ1d0ziYCaCY8ANA0ugcASQYo24AmrITyKAfeKDQOAJI8xK1CPasLhPTykcDotjdSMXxdJRekJ5GgPPlBIqirNykEqhGAaXYLnscWTa2EPVkFynnxEkDQCCD1GHQVBzSUCcFATdkJZFAngE5RmkoDMXRkHZSiO4kkPP3CYWgDM8ohPTykcDotDngE5RmkbAMXRkHZSuB4kkPP7B4piWM+8kahcASQ4j19EoIiPT6bRxkbAjauQ12xOJm6ITyKAmr4ukIPykcDwnnyAdYuuMbBBH+akh5FC"
checkStep "F2B4AIAyCYRgcBg0Hya4ZgmBw9BJJEKwEB/D4ZhQINIiXsJIRgrBOLASCo+j6B2dEv4NXcuXAtQKAkBIDhrACAYAA8Hw9BTEkQw/AIJg6PWc46Q8inbjA6psJIRg8AuGAWKoSgaGycYShBCwGLVDsQJkwQgYA2AYEgXAUVQ1NjYImANAkqxYmwCnU+F8RI5wmhlDuNIhAXcMnQTGNe4dQFhXEPQAQWALCkLAk+w/BTMk1w1KNDg7DSSYUhQBurIVhqK0uQ5C/DMQg8B+dQrD7QunUMwIAvJIWVklxEjGWDkIQbA5BcWQqAwSBtoMXyZkSEJH2MscwtBJE8PQqC3EYShBCGb42kuRi9YfD/Oo1xegiB2A4FAFfk8jBVdkeVMV5FSBgMAZIcFQAAwfA/AcfwoCTE8PAsxSYJZU8dR9CDJqpNEINQMAjAAvE87RYIJNmEcR4dQTBVE0MQ9CVVoLiBCCq4GiXPMwSTRWRVSqMQklMMrB2EkIQbA5BglCqEYShBCgxZCHJiDXWk3yEPmFkhpoRymeCpBiBIAhWaHOSOscwtBJE8PAEWyqDDJYShxGehpYERVkRx1BZgUhJawLjXIDBSDEDwGAwLBlDEXRMF3kk0YSwFh3BNFURwzANDAiJoXgmAGPIjBNA0ugcASQYo24AmrITyKAfeKDQOAlJkgwHrUL8oxuE+MJTyNg2O2JxcF3lE5RmkbA+8UGgvEiq4aj+JykQDAtLE9JcC7Sk2SWIfecFjrQ7HGYcDgGAaXYLnscWTa2EPVkFynnxEkDQCCD1GHQVBzSUCcFATdkJZFAngE5RmkoDMXRkHZSiO4kkPP3CYWgDM0DzjGyCpcmMJ3Aa7wJIRekJ5GAzVE5RmkbAOJ5zzeAST4piWM+8wKIBikJxVsVA7BIHgyESQ4jFrhMHyoN9twukdSTCuBcPBAAId0xlbKtUyGF/4TzwmJIpRSWknpIykBPaUWyuEZSuBMq5CVbH7kYqjMJrAYui7Si8ITyNAfeKD0h56ysFEc4rRGmXI"
checkStep "G2CMhbA9nxs/3//+a2Fox6rAgrAWVIAgDFGQA+D4HgQBurgKB6JogjZIGBYgwhk7DuNIhg/BON4LD4Zh8BOCoaA2eQ8Ina8SzuI18seyFLxlMdRoJHucvSdOXQlB1GUlh0RxEB7IYtw/fAS78xIvyuihApBiBYDgRAefYGCQ5g6F5HGIcC4QyWg1AbCSEoNg8AuGA1EsUQlA9EEpwIATKMQgrCeJIiC5AcmKsw5g7BJH2M42gEC+HAqGYhCYzB9CUEQ+Asv5jRwrwZ6o4qi9IFgyCMKoRgVHGS0tYIQagYAGB4FAcZwRDDG8ExmDMpQvALA0pQXJyq4qQei7BdLiwkFoRgFByF4EA6OoYjob2ypxD6oIriYCSQM7ItzPiHI3OAQBAXBsqQWALCkLwhCwfA/AEKwdFTEUxBeW46ATXs9IGyui0AxAsBw7DzQAFVIRhZT2J5E4Kg6E1LuuMbRXEDEsjQMJwaBBWQLJ9cmEEK5IhKPsiCR5WBMs5SjeONPGGtBSHFXV4xiLL3AywsGYTQiAtBYpgKBmUYgwhD3G8PgIKuooYjGM81IDzLkBF"
checkStep "H2CMhbA9nxs/3+/+WJgpU6rAgrAWVIAgDFGQA+D4HgQBurgKB6JogjZIGBYgwhk7DuNIhg/BON4LD4Zh8BOCoaAq7onFxjcqxLN7iUzz6JXsEXy0Fhmc4y9K15URUHUTEsjAzCsW4/PApdy88xIvyuihApBiBYDgRAefYGCQ5g6F5HGIcC4QyWg1AbCSEoNg8AuGA1EsUQlA9EEpwIATKMQgrCeJIiC5AcmKsw5g7BJH2M42gEC+HAqGYhCYzBGK67n9IOhUA6ZhCT6ZJ51HjsAjCaEY1hhEdLGCkGIGgRAeBAXGc0wgBPRs5ATKsAQ4DdK0Vi6OuKkn4eQ3iIMZBaEYRgcBOBguDK2I6mGPoujYC+SIBxsj0O/Iegc7Ig+387//+//+cR0YvVAwVArKEAQWALCkLwhCDIA/B8DQoA3VMRQFHgKBqZ4oi5SOjwABRnaesf4+QyhNDLHcbQCB/DcawXG4ZhrDMdRPrYI7KSDEDwGAjA8Cw7DzQAFVIRhZT2J5E4Kg6E1LuuMbRXETKMQwOCxkAzCcgBtksz7GQokgKG+lh5NWDJFmU3RPLmF4AjjEOnJgFZlMlT1Di/8/HgSSxQ4xiLLvNywsGYTQiAtBYpgKBmUYgwhD3G8PgIKuooYjGM81IDzLkBF"
checkStep "IGT4sQA9nxs/3+/+qxhoxerAgrAWVIAgsAWEIXgDFGQA+D4HgQBurYigKOA9Ec+REHZOcG5Wx9hkDbGWO42gEC+H40gvMgnFyH4IgqByo46gvLqXI7jqKGSw0FoLiZBWLIwinQ2e4tj//A8xItTmn8K7K+g+cbEQPl1AbCSEoNg8AuGA1EsUQlA9EEpQmDjAMpwABuKIiSYh7BJH2M42gEC+HwcCxeEdTTGNeochuDImgvEKTIBxsj0O/Iud8AJg+387//+//CnDmM7tqQWALCkLwhCDIAQoA3VMRgyFAAsQaUTckGIRaSo0j4DxOihK3H2Mscw/AnGkqwNBfZ0wwABIfgrD06wOk7JFDSDEDwGAvA4xSJkpKPFGNsGYTQiAtBcWAsUwcJnRKRkcYzwyB3GkQw/ApKwkClKEqQEFDVcbS3I7b0gxgFkgQxAdlsB4JxegOSDKehUAIDQGCXBEAwAAwfA/AEKwdFTEUxBoSgaGOqYukzIMQQ0pmH7HuPkcYzwyB3GkQw/AnG8lBeW46ATXs9IGyui0AxAsBwIAvA8+wMEQRFSUY2kdSOBuCoOR9irLzW0FxkCDEsjQMJmF4ADrFEYBtOkDY/Q6gjECq4GiKPe9wKK/aE/RZJ2Gp6x/fAuBgsSaOtCo5RJJes4EjLLsiy+P9/QNp7JvNuB08IDzagNBJC0GglCqEYShBCHOcbw/Aio4iiiNawwXjMMvQGUA"
checkStep "JOGkBIAyXpwk6OgsGuWp9CYiAMSgEG26Yoi6FSf5PkTJWgYWVtCXIs8AAYhUckGIRaSo0j4HzvlPE7IGqcaQ6DJJk9pBx6hnCjGWDsJIRg8AuGAYCj0ZOnp2joQQkC3EUjphQBihG2I4YgcOnDuScHJ3QJhXDOJIggRCSqQCDbdMUR6L/gkAxpELQMrqWhlHuZBzJkXq1QBiPIOGkxpAQGgMEuCIAgBAgJCuFZkAwEGxt8ryTRIhhsPuStka9R/DXKchQrltALL+wMlZojkL22o9iQBQhGDgScs+4IiLEEpQYAnGkDSsF7IETqBh9C2T9LYNwmgEBaDIPgrBgxDib5pI0kQUIn4gAFOWxUInSkKRI0zB9Y6fcExlCXI0a5BSuhXDOJIgAtJ9I6BSrhPMTZG6I5itNavAiJIKkTcsmxJqAJJOyNUS41gTCCIYkAFa8DypkUGuUY/hLEMnQsloM2I4YAcUSDHyn4iizORB6Wc1o+A9HMhRUR0zrJTUgfB0LwpCuKIiyPCqEowgLKsW4HRtilKMSRmhoAMCSiiWD/IAQ+KFmU3Bk1w1KJX0ehQBGPhJDYN26hrGrTeKMaw1AnFkKQgAARKcTQNmHDFIGaYjgjBy5MWI3QJBnEMSQSFiVpRRcn1JFAyAkhwVABAMAA8HwEB3icSwIBBCAkwQ2HXpuBs+o/hLFuQo1SLjPMTZkcR7FhC4yiyGFiebsGYTQiAtBcNAMeQaCxt8UE0kwMDrtsOzqGIQhjVsKjrZuS9JocQPm1H9Pcpw+DhkEHjYMexENozQuhSCvGcSQABjEAJMollRoUB0VjbA3d6St+o/xREXKs/wFCtWQ3BX5ctolxIiYIfYmyM0x2GtXAxE0kQUIn4gEIGApdw9k1HHRcpw+DXI8nC85zHLz8oqhYTdG2kVg4DyQjSI5GKJ8awJBBEMSAEoQCEnSMg0bSVxMAS7AWAwSB+JYXl3dupJFmEeqPMJ4wRql7JrP6fcExlC7PchgeBiDYCDo5i+JyLxVBquYNnxArAGR0RqAxHkhGaH4YAI0CvEEzQasDHsWQaMRX6Ip6yIi1DXNqPYMgABcVg/LuT1ZYEBPckZgrFtMuBw/F3p6MMioQE"
checkStep "KGOhBYA/7u3/379/D5go5za9h1DuUY/hxACEAWe4mlRDyD4aAMeQ4AHr4JixVSBmxJrxUmhOSuo9CwCAJYE+QnClDEFiIFSVsOwGBHDkz5cwdkcDlEeN4kgACSqARKkqwcC5lo/g0HOLtOoySBiPIOGkxpAQGgMEuCIAgBAAQrFAAqQdfolyNomf9KibNV8PUAipJfQGaYvgmP2Tp6mTDbBCWss4DzUmhOSuYbj2LCFg/UGRZP1vgJCyPQkChBcaQOIxWsjQMpGE2LYP1vg1AbCSEoNg8AuGAGPoKhtGGXxFFGpozkVPvH+RM+4DzUmhOSuYbj2LETQTCXGMzwfKcRR8moAjP+F4kgACGJwcCN3iyodgNCOGwBB1E0fA2EpPEVPS4UZpnxCA/KYCmRQMYIKQBhfB0LQcAnK4qgsDiowIjfEdLoSgCDuoYwArF+RUrYpCXF8SQ2BRUEzw5FYkhqBKPIejyL2eYWiFTWN5yjMRwSB/P+/Dw4juF1K+Rky4XALFUJQNDGZk5ZuDnlEvhBDvHWHwzC5DUNgBDXQWHgLKWMFlIjTDCAs+w6BXKs/wYABCALPMaw1AINhAESNp1i4Y7B+wMlRyFbb0eRcC3IAEpwNB1YeMUgYohNCOGInzYhcDlEkURtMm04sEUjpAxQjSIjDKEVAIDQGCXBEAwAAAs0TfEtWaZss4DzUGJX0eRoAoJBhkMiS3MOyInT0gHCTEyNUSQ+B9R4ZRhonGrB2EkIQbA5BcNA8UxWDjr0aRcMgrCix4FT0gcDlEaZUGozwHmpMDdkcx2GtXgYCaS4PlOPwJJ1Y6MUgYoRJkSCvGcSQABjEg5E6nIv00gCEfQ0OwxA6FQMDG0pqYnhxC8wRmBuW0y4GAHZU9g/LtM6MsCgHOiKR5hCRtM4IjqHYpg/LPGaZUiYFA"
checkStep "LGuBBYA/7u3/379/D5go5za9hLF2fAWe4mlnCiT6nl8AuGAjHEOwxKeiYclUgZcyaMlZojkLavIOBwCAJYE+QnCzMUOgIWiCRkCpKWHYjgcO2iR8GNZaQEe4KxdkcDlEeN4kgACSqQkCpK4wA9Hk+wZp1BRBKI4YQGnCAZAyQ4KgAAGAAAtWAAoC19hWK3ga+1rIu1Ux/QBImm8BZoh9Ca+YPlqbONsFIYxyiPMTZG6I5itNavIUA+TZEl9U/CmII/ARKEGwpB5gEbxOCxkaQYvg9U/CWDsJIRg2AyD4aAINhqEatANJMzwfKKM4tgtIeKRdBjRs6ZLwcnxH5GKJIgAGlYOhpZ2CtFYai2BOGo5DFGSRsz4DzUmhOSuYbj2LETQTCXGMzwfKcRR8moAjP+F4kgACGJwcCN3iyodgNCOGAWGYXm0U+3QlgdGhEaJkeI0g6AGE4uA1EowglRpM2ZQcAWKoSgaGMyYuT3CKMkiYnBNOsUQlA/PUzQPBYkhyDu4o8itHayYWiFTyEBxMUuQ3m//AM+obRDi5ORZy4QhBLjSZszAArPcpw+DwyDPF8zy1AQaCBIkaShOtWEHbPwHmpMDdkcR7FxJcjAobDEpwNB1YeMUgYohNCOGInzYhrE3RyNUSwJBjEkUBTakrQ5FHZiOUI6pRBgMAZIcFQAADAA/BAL90HRrlWGLL+wMlRyFtXEKA0kgQSGRpbGHZsYROnoBPEmIkbokwrB5H0HhnFFieasGYTQiAtBkHw1AQVCtWEHDaSIkk1ZEjxLmoBdGyNUSAcVwmF9Q83RrsoBtESPEaYExHmpMDdkcx2GtXgYCaS4PlOPWsAnkUjpzQBihGlQKJ8aQABwcC9TkXiriqSp5i7NJbmGUg4DyQDtDcMAeGpHCjMOcMWI9QoBDC4nj9OqoxIDD6YpwhjHDlBWBA"
checkStep "MGuEBIAWf4Sh9HglHuZB8ZT7FAALkG1EHpBSkmEK9I+x8b5DxOihKnGk+QSCZfaQ8UY0wagEByD4agzCw4BhDcsinIGXJFYGnsGTZG6o9ibEALAE+QnCiYJKEEpwNB1YaIUgYohNCOGInz5grE3RyNUS41gTCCIIpCYOhSOyLphk6OtGKQ8BZohjBZcKAkBIDhrACAYAAIYhPbWBabj2L4PlRU2T9LYig8DEpQYAnGkDSsF7IETqBh9C2T9LYNwmgEBaDIPgrBw4BVJ0aBaSYmBVCs4w0EXU8WwWEWGYtgbOnD+RM+I3wrBnEEQwIBMKxcCTzsFaLw0EtDcMQzH5hQhBxfCCliIjzHmpMSuYbj2LETQTCXGMzwfKcRR8moAjP+F4kgACMnQztoM2I4YAnlUehLKGMEFIKj6O0LgrCyOIiCjM+R0tgKBKM4iCNAqhszYpCXFkdQEFGZ8jobBNAUuwHIqEowwOjxHMCSiiWD1QCY/3v/27fn/BzMB2brPcpw+DwyDQwCf2sCUGIvTUCV7lnGPF2EkIw1AnFkKAEgQqJF60aRcs9AfYmyM0RyFtXEnwNCguNQkC3EUj5xQBihG2I4YgcOjFuScHJ3QJBJVA5KcYwRGnE/EkvqhUhonGFAyAkhwVABAMAA8DQwCf2sCU7FQTCCJZEluZckxiF5ciG8QYiQuhSCvGkfQfEeWUI6pxagNBJC0GQeAXDAVJ0aRcMQTChksOzqGix4FT0gOD5GKJ8agaRGX1yYExHmpMDdkcx2GtXgYCaS4PlVNaBK2EcSSNmODFIGaUCpkwrBnEEQwIBQkChBMKxcCjo0cTzFlccvR/E5l0QSdH6FYBAXF8SQEF+vo6ivcWz5OlceO0hcF//BYSwKgREdkihUg4DyQDtDcMAkUSUJxooyANA0WQ7CH7WBQ5BucYlkpbKHeDolB+JYlkfOmudDYExhDfSU/ZWR+q3YNkUYSdH9sYCjkXzKoXgTFcVwLBxMoBgqLMyYExYBWK4/BlHaZc4g/LWJ5OF5S4uUZgODlIqrQDAtFgOe+v0Z4HT3BVX0uA1MU9ozQdlVA8wRmByV4axNgWG8/gyDjIaZw/FrkcniAXcXqMQnhSE1VwIDZFXnE3JGC"
checkStep "NGuBBoA/7u3/3793rYgoV6/v7e/fv3/PkDimPr1HuUY/BY5hbWeKIOpfWyD4aAMeQ4AHr4JixVSBmxJrxUmhOSuo9i4EALAkgR4DdKUOQUIiUIVx6AbEcMQOnzB3RyNUS41gTCCIIpCRKkqgDD0fQ6DnlWHEFoggjBZcKAkBIDhrACAYAAA0aBAgKU3HapcDq5Xvi4WTF/DFgYayHkhG2Lo5j9Uqu50wWggFLL+wMlZojkL22o9iQB4PlRU2T9LYig8DEpQYAnGkDSsF7IETqBh9C2T9LYNwmgEBaDIPgrBQaCVJ0aBaSYmBVCs4w0EXU8WwWEWGYtgbOnD+RM+I3wrBBEwoEzJMNzWotATT0OwxANfowQKidGfYmyI5itNavQMBNJcZwMD/pwFFxbiCM+4XgTCCIYkAzJ0cLKj2B2I4YA1EowglRpM2ZQvAxB4qgsDiowIjfEdLoSgCD7MWqwVBvEkdQEFxMceBGZoagyDi3o8itHmlYxkVTu8ITEsUw/DlL0tx/fA+/Hw4juF1K+Rky4XALFUJQNDGZk5ZuDFGsMKlxODAs+wlC7PALP8UwPLXDApJEgQqJF60aRcs9AfYmyM0RyFtXEnwNCguNQkC3EUj5xQBihG2I4YgcOjFuScHJ3QJBnEMSQSFMpRuClXckJ6QhonGFAyAkhwVABAMAA8HAs0TfEtWaZss4DzUGJX0eRoAQTCCJZEluZckxiF5ciG8QYiQuhSCvGkfQfEeWUI6pxagNBJC0GQeAXDAVJ0aRcMoJhQSWnRMGvYiG0ZI3QJBqFZcVLjREfYmyM0RyFbb0eBiJoJh/U68YxCcSSNmODFIGaUCpkwrBnEEQwIBwcC9TkXiriqSp5i7NJbmGUg4DyQDtDcMglBqLwIDaB5nzKgxCYNnfOrAGRc4geBSC4UBxM4ukBdqK2ZYsA0WgOe+v0Z4HzIFdHEi0VOyV4axNgWGsUgWQ+5sCIyC/XsmzdKuLVGozQdFuKImhzLYkhgKFiKhMWgzGyHwIj4O7N4DkriOM4IzNgnG"
checkStep "RGLDBYA3/P0/v7/1LM5zGM5DjkL22AiTIhiEda65ZAcfQSC3EMRg2FKXYkAkbRuHTHkfyiraFLPWJojgiCKG0UZ0wmgEB04QPBhQo6TDiFIeeYJCSC4TiVC86RRhGCXJujYkgkKqlB5Wk7x0B5ns4qWxyjVCSJooAPTal0QoAQGgMEuCIAgBAg/ACFY8EqEoekeCiUogjzPefw6INDsojmEMMpxwEBBEmG9b5+gnHONAAAMI6/T2j8KbT2V8QYvQwlJClDyNUSwIB5HcexfIbRqVsWZHxFh3BeGoZg6F0kwMG/hYYSjhJCGJI/AnS0BoGSQo1AbCSEoNg8AuGAqJoxheC+K5FIANJQqEvs05xLqmKBXKHUS41gRCOvg2Z0eSSjbJriSlojgiCNVuI8OopgnBErw0hGE6IooQTlKKtTWtIJinHWiAqMQTCNukKxhIFFaIYkgzLodGjdczzIPtnk04WyqoUJSJoog2VNEuI8OopgKCeGoZAETQTCZsczRPH6SUUoVSuhXDOJIggRCQsCTH8OjGA1QOpUaoLhOCSJooA9CEUR5Ctz0tB9HUEwvChJsSSvFbFdYzUO6K6rodWA//BIRyCiTovmkWIKAoOzghhJdAahszYaUCnGChrGY++ev/959fhxpA27577/av3/+FG1CY9nvv/r9fe//XULg13HGJXstBEnwNCJUkoTTPPDgQBGPZigbRUuwMJmMYkAI3isVC6Y/0bjVClGGgojgiCKG8Z4pwohNBJCcNQqA6JIShQIEBxTsxCLQsERLCkEQGDrE41jiCpWuScHxJBjEkURtMI3icPmOI/kFX7NWesSQKBFF4ZSql1JFAyAkhwVABAMAA8HwPAhCQlA1j0TQBHnfUmSVFvPYdkFd0jhHHCLOcYigRC6j8243y9BJR88wpBgoIAAMI6/T2j8KbT2V8QYvQwlJClDyNUSQ+BJM0HxNmWGrV2RcR4dQTBNDUvQVF6xwjDhFHOMRwJBjE0HBiVY7l3ZDHKN0lQHBpEUUAUeRuHjF/M8+osYXRxAtojnJdkebsGYTQiAtBkHw1AQkCfl80xLQAtz0th2TSaMNYVUqEdEkiyHrxCXEeH0UQFBoHjOPOJNcokwrBnEEQAUEzcSqTa/kziTDSWVaYASXCdEUUQKqyAVUansaRSEPPsEBEzgLDmZgcVWcd4I4S5AnEMSw5F0OT3GaPJph7kRHWFlKRHBFFg4NipInmbSuf9bosYXRxAtoTqokNXEeH0UQFBPD0MAmZgZO8W4FyTpzi+KKGoFdy5ksJ3QJBnEEQwIBIWhxOmOY7l3ZMYYERRjSDdJ0RQKBFFg5EasIemOQyLh6MDGehc4os4ZRfFFD0iO6FIOANA0bQbBdMUdR7CMywbBzx4lj0Cg//AMnZCTPjFAOVEO5FSZgpB0fASLJ/EeLYwgIIHOYkhHHFN4rDa4cXqmzvBsSSuC6hpqh//BU0Azx+/LQZgpBjIehMnZCTPjFAOVIjBrkStEOhZSc24zQ0B+VIMB5KebEdgzGyHwKpULhToYSfhPD"
checkStep "T2CcgOAKA4KgAAGCYDgRAg3HmhAUlwCABIE+QnCxtYNinH0BwjotAfECWss4DzUmhOSuYbjQBGPR9GhvMdgOCmIoijlWRYOk8LYNwmgEBaDIPgrBgxDSToKhnKCQI1knHgKDeJIuCdA8IykH+x8NZLQtiLCvDaKoignBgmEWnZVDQZHzAPkEF6mTphuEKKcaJ3QJhXDCIQHAPisly1NfjkDh+DKoIt4tC6YY1zWAF6KWFh5DzUmhOSuYbj2LgaCacoSg/HgXCip4mEMdQ7ptAriSlojgiCJcuI8OopgnBc9R1BxzcfxsGdWAxEkEz8mDJ5GKJ8awJBBEIliELyk9xQNwKLNIqo0OZ1ikIeeYJCUZwLBZHEXhrPm8ElpWxFh3BeGoZAETQTCXGoDg5NzdaMkbokgTCCIATH8OjGAtQ2ZUaoLhUCKKwCAhPQCLbP0wQ2PlxqsE1ohANAUuwMpTLE+iUK7Miw0CBAFAcFQAADBsBwIAlG0RQKBwfA/A8+A8/QxFiTJFVZgfL3Hqo0ORSELRcaA8SQ5AxVEGSqIVzmEcR4dQTBVE0MQ9CVVw1HrkqrEZpvwagNBJC0Gw1AQaCVJ8URrFBnAvEUOQcFD9MyT8LlrmEcR4dQTBVE0MA0kw6MraoFkXMRDKDkbokwIiaOfYmyM0RyFtXgGH+fIFlPWgXCKHIuiYKuJ5kA5Kk0YSwvhLCvDaKoigmBgmEShaFqTUSpFNYFyeiTC1cqo0ORSELRAvEEzQ5AxVknU7KnEoBgeDaLQ3KJNmGETRUEhhIXhkGTC+NcR4dQTBVE0MAuMYmBvFsF5wBdAci6wxLkcDlEcSQABWAoTBqusSK1SfB2loYi4VrA+MA"
checkStep "U2CVEOAKAYNgrACAoNAY8g0EqS4pC1E04w/DyRY1jcP6S5Jl0SbBCQIJinHWiYxhpJgKDeJQTCNukKxeSxxiaYkgzLSYQHAPiM5hfMfT2CUr4iw7gmCqIANJMjRPGrzAK7YG4hkoQ3cKN0lQRhXJ5GeNIgA6YIoiqLuhIto+k3KWbJQgtGQsCldiwUaoLhiCvS+wMlZojkL22o9ComgGH+fonA4lgbS+KBNJQqEvs05xLqmKBXKHUS41gzLSYATH0eaLwqoUJ6IooQTlLCvDaK4ZAImgLDmxoHDdAMrx8GyzkE6QSDicDlEeN4kAcUSDHSsITmRaeR9x4r0Vj6DGD4RgrQErw0hGE6IooQTlKKtTWtIJinHWiAqM4lgsDMzw8E5qiy48iEGATvsWU2NhNaI8jJmy6hrG+mIKCMdQ7ptAriSlIlgiCaX1Q4iw7gmCqI4ZgmBgYCaSYGjeMQvJ574GZrk8MraqPYMgkQ68AU2xMwDJRhu5UaoLhOCSJoogbgtSyNUS41gTCCIYkAojhjSa4AHBErw0BldYBQEmGElG6SIlg6TCtU4a9wVj6DGDIQgHBgYFuhY6g/NenxghgQLVKNMApLhOCKKgDCCqwZM/JtNqYVUjEOnWAQBArBcFQAAtBkHw6BjBEIA8UxWDjrgGH+fgcEy9oLlnUSL5UkoPUOolxwhsCBIansaRSETTgoIeS1m4dQTBVE8MQzAASh5FT0gbOdJUUoMQuhSCvGcSwIBKbYLlrblBuB8hZKzQHJX0eB8/QkCRfAmZQfIJNmGUOwJB0Oj2TSaMNYVUqEdEUU43wFh3BNF8MQzAoJhXMRDyNUSwJBBEMSgcI6s4c1vhbAVUansaRSELRAxMEFhZGmnIpx0AnEQ7MaPJpx0gVRpS0RQRhfDXEeH0UQFBPD0MA0kQnHIFmXMRDu50lQRhyA5GKJ8awJBBEMSgrFuv4njcIwCi6MDGehc44GA"
checkStep "VGLDBIA+wI5itNg4ESoIRnmeeGA3HkkwNBTEodhyFGJA5Wk7x0B5ns4qWxyjVC6IoogiBNVGNsJIRANO0TQIEq+0gYBinHWigkA+kYlAveUUohwVi7IGJIpiaZQuF5eMdQ+JLuqVs8YlgUCKKwzkWJNEKAkBIDhrACAYAAIUgxTgKBqHpngIFK448jyUsOSzAaSwwkGDTEEQgcI6s4cVijpR/WuPURpdikIee40AAAwgo/PZPyrsNZXxDh9CBXmIUOI3QJBjEkfw5F/hsFpWxaldEXEeHoeBzY0jxMEec8RYigRCyPwpE9B0BweB7p+FEEaNwmgEBaD4aAomgGH+fongvSeBCoJBSl4llOPeR1UJ4S5gSCvGceRCDY6g2TbBWFlKRHBFFaqcRopgnBErw0hGE6IooQTlKKtTWt45hlIgKDyOwMDzTkrKKjzLSYAjdMdwNPtn2CsKKViUCKKodVDhLCvDaKoignBQMBNJkxyNH9coLRRhWJ5GeNIgAErw0BvzoBQNkTKlG6SojgUCKKQvABVUuQ3GEmwhtEHJcaIEuSg+z877/v//eaZ9Rm6Pz/v//+/Tql1HZyHGJXstBEnwNCJUkoTTPPDgQBGPZigbRUuwMJmMYkAI3isVC6Y/0bjVClGGgojgiCKG8Z4pwohNBJCcNQqA6JIShQIEBxTsxCLQsERLCkEQGDrE41jiCpWuScHxJBjEkURtMI3icPmOI/kFX7NWesSQKBFF4ZSql1JFAyAkhwVABAMAA8HwPAhCMeC/PUPSxFZfUVh4UaGANJ4ahFLRDeIUS41gACyPoPClNGRsC43y9BJR88wSEnGkDCIMEAADi+/k9Ivy2kdFPE2LEcZiQ5gcDlEMSQfEJNmEsWZHxFh3BNFURwzANDUvQVFoJBXLsYJawDhSCvGcSQABjEkfQfEIWhtXenNco0QXCdEkSQRBOb4Zh8BCUIMg3HmhgVS+64uk5YsNy/fA+/HwNgULrToYSfhPDrB2EkIQbAXDA/PEpwXJPd8CEQ7Mdbo9kkGTDWFlKRHBpo8xaswFh3BNFURQzAQTCLW8iJaQuhSCvGcSQAByhYWjzVCUWzZFQFl2JrWkExzDLRAxM4ygZGIXlFXHOCuUOwJBjEceBtz0th2TSa4OZ0hVRpS0RQRB5J1uiGA6NotAdrk0YaQMFRREGicFSaMJ43wFh3BNFURwzANDgLDmZwbBbROcQHAnoOc8CJ3QJBnEEQwIBIWhxOmOY7l3ZMYYERRjSDdJ0RQKBFFQDAtLwIDzx8z5wRZgVAItEvFMYQEkDH81x9F0w5uUNnbAkrw1ibAvQWAIJgMGsSK1SfBquYmEFBkPI1ynBKCogCa4cXadynBeWIfAyn4rj0Wct4FyNgULrToYSfhPD"
checkStep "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"
checkStep "X2CoBoE/d/7v3v/9zVwXrM839/3/837PXBftC2fv/+797f/AF81KD/9+/9P/9+DUwXrg93/v/e/+3PXBftywf//f/zfv/cF81KY/b/7v3v/9DUw7GN8v9/3/837PQBvbE2/u/+797f/uE81KD/7+/9P/9+7SwXrg9v/v/e/+3PQBvb0w/+/f/zfv/AF8uRY/f/7v3v/9zVwXrM8/9/3/837PXBftC2/v/+797f/AF81KD//+/9P/9+DUwXrg9//v/e/+3PXBftyw///f/zfv/cF81KYKA4KgAAubIwgZEg/A+BgjAqGIQFKTaQpClmhKUA7ZSccrIvyuiYA2AYEg3HmhQMBWAI8h8DCTJcEjbQ1H5T2CsjQ2HVVoDQRiaIdTCF4RivBUZg6F+SJYFGmoVxvgJCyPoPiJO0B4kSPlTDSSYUBq3oVxvgJCyPwIJRm2CQHAsJpD1hkPC/CWDsJIRg2AyD4aA4IgqBikYhiEXw0K1p8FzVETyGfs746gzHybQpCxBo4iONSxQDAtLYuS4lKLUeAP9oYyIriVLImkY1hrIGSwemuFRZSCoIgnFyHAC8YXUOhgDlL8tRTkEH81QXnEHUewqDXRyJkvYIQagYA2AYEgXAgxWOhRvANBsAQYEnJspRlG6N4BhxShFI8UCnCQsMwBBVe84SPHvio3gxS9DI8UCnCQgpXCmp9kRYbBSHsKqyjwIOTQ1Cfr0nTNIwVLLj+IksIKUPHbaUp5cgGMGLFW4BTWk8Iqc48h8G0LQTAjHUqQcALAE+QnC8pguVMOS+kcC/Y6OojhqLeQgcA6KZZUUjYEfMYtgRKe44TBpfsMSyMylYuYZkoGfMoxhlC+fomB5A+YE1gxIC3IeDzwMxyhSaYIc3OjwDxIo8gjGGMoejnIkDIlx4Dyn4iibMkD4jRYBKUYkkIT3O4yhxO+6EWgcAS/YZkkZ0VqbRUjPGsMQNB9HUXQBFhJo6C3QI2DVh0q49QwhyF+2oJieDIHgtPS/crIfRiDmF4rhuOuhQ6HLjkMjUKaHuz4WRiDiFJNhKGeqQOgEH3KYshkWi9wMMTscokJDexVGp1Q+CaVo8g6NkDIxR/AKUICkIT9DIHg0PWGJZGbfm7crIxBNJ8lwlBzMEVR5AaA4bjmIaLwnCMOqfwPmuD6Yo6iHEaXQVBlXMzB5A8rRILXtYLilOqM50DBI+/Dg//G8/nhMOxICLUZhOT+UwMnWD9DIWk0EqY4piAEcWS8mWD8MRuFlXgbM6A4rjCIi/orkLPy0wuE9W+/HwOj8FJO6HwYHTHudcrgGHWKoSg/HqZQ3IxeaNwzE5WUeB6AoKkCIi/Y7j3Ny0wuE9W+/fQZk8FfM2CgoJ6YpJTLkWDRNozlIdtG4sk4NtG4ZicLKvgbM6AIwjxRKgoUm6Vy0Q8HpfsMidJ6t8/vhdGfMyX0PgmMm5gOItQudEWo1AXF8SQ2BRUEzgGA6Yo6i2FcDBVhCLEcochvNaio3g2CUVQ5FzcQOA7UEyyVLecYpjKTqpQAi//C4/PC//d4cQMiwCNgYsigKuhwMnwDhFIWk0EqSoihnKCQwZJxbCPwzE5WUeB6A4rjBKeoorkLPGxwuE9W+/PwOjEHxICLgxOmOoxytjbFhHoxhlC+fomBdjE7J8APTkbR5FYYirPqCZgiHK2+4djRMsLRvl//JUGJGxHjwCENRHrWIRNozlIdhH4sk4NhH4ZicLKvghJu+IwjxRGooUm6VGxwDFpfsMidJ6t8//hdGnDiREWgGLinhOItQudEWI8ANAgIQiMRjOHGCLkYI4Q5Cfb0ERvBtF4TBGH1P4HT3BdMUdxDCtLINhqEeqIAB5Akbx0BUVQNLrhMHitIKmZHovb//J4QyHjtAhXYpgKBqZQOA5WMdAVF0byaIzh4xh5Y2B672/fF+I8xYLwpFyto8CzVCvUZhRGOa4JCxYKjszgCDeLYLCzVKjszgcAmOgqCWDZOkQWuaRHKLd+IQxM7A9d7/PEHS+YsFAbS6QFe50CzC01xYFHY0oTNUP6YpgaGRN4yhvOhFwMHpfQKlTQtGuVUA62BrF8wRmBBW0ZynCST4pytCKUoKU/AEPzDFpfQKlTQtGuVkwpFCxikmQVCVM8URACOLJeDTHuV8LgnJyto8CuxoDgvOSX5HmfbGp5yDdlMDzEL2lo3y//C2ZEjIxxvAG7Y6A65VD52xWgbF04wSBVC8/QNDicpbkYPMdIqxWAemI3iyLYYirPqCJdlfY+tZkm3Ns9xMMTsYXieL//XoMyHhPGbBIaiOWonXPlWIbBiawYDRuk0ytJd305SkOucYsjvOhFY6gCIorkBdRNKWdrYLAjRssS4GnlEvhWFq38LgoJqCFWgOAmOQ4O3QtM6cQUjfB8MRuFlXo8g6N9D4iibMhFI8kAPbBQHAfdkuyPM/2MST6HLjoUm6VmhZiF7S0b5/fE7MiRk44XAtKUeQ9Guc0C52BFKEBSkp+Bc5wYHfdCLw0B0zrFytjtAcYQ6qwC0BQBECZJHZMCexJHq0PZcuV0PQi9d3/37//75qR0Y933d/f///tHoGaxsff39/9///euaENW/9d3//7/+7Bqhyo733d//v//vnrGRj1ff39///v3eXasoa+9d3////+7Bqhyo733d/////tHoGaxsff39/////euaENW/7uv/37//95qD0Y9v7++f///1HoWYxs/u77/9//ffu6ANW/7uv//7/+9BqFyo7v7++/v//3nrOQj1/u77///vXfX6hoa+7uv////+9BqFyo7v7++////1HoWYxs/u77////ffu6ANWfFAcFQAA3NEYwMCwPAQgKMoUhShCAAMIK7xal3JbTqT8QYHxEhdHXHewkHRlD5NcyyMsYI5V2VMEINQMAbAMCwMEwGGbxEl0JMaCYBgwHMuxmGVaGT0Nx3gZFPYyikHRlDnPk3gYC6FwCABI0pQ+BhpoYEXFIfSqldEqqENobSoALL8Ix3AqMYZgwEUvwXKiTRTCaVcPZigJOrA+tcawoCKHwTEmaEZ5dyEB9RMxhnJvNihsGYTQiAtBkHw1AQgKJugpVqTptkvYuiYIBjNeh8yY3x1BVOc+QeDnsk3ieBaCQxFHV0phGAaXwclxBrAo8Ae6RxkJB3AWQMJxqDXRMkg9MZYKakEQRAPLkPAG3whhQNJGKX4bjeDvN4rhxKvNIylCFvNunMEINQMAbAMCwLAwGGjtcCjeBaCYBgwIOTYTjKNMGpvwYCWG4ggKPecpnjXRM24WwnBqLKRpxSPNYWgvGq08ZQYEnJQak1I9FuF8gJLSeEVOc+QeDiJoXgmAGPoUh4AWAI8hOFcVwLBZHERRMDaAojh2FMXZcwKAacYpg/HqZQrCjMUewRDDT84geLKmQOAqK8/HA//D4/vAUVw//B+/TA//L4/vB+/fw/fEmEQHgBFHO4/SqlSS0AQbB+JYJkegmasCIaAjUkZIUDNOsUgfCha6IxyKXOC1kahKDWG4ggaC6PougCKCTQTCfJcZwMDRVoBgvNaLQMmHDRDIWk0EqY4pC5TUYwFFvFcjxWE2loYC5Aoqw//E8/Xh//LQVB//Z4/fD8/3h//P4/PE//j4GAdAeh8yg9M3TWnQDAtLoahVOu3ZqR0gVA81wYl3GELSaCqW82IGCRuUo4tx9EaS4LhLDmZIqiyB0Aw3GtFQVBxb0dQsEVkCnEdIaArFMSRmBBWYmT7jqJELSaCVMEggxIWW5ZFTHqr0XgLKux0+gOAvQeZQjDLF42kuR8Toj0NAemo8CjmunEdA/Ek26Gw6kOSM2wtJucsH4GAjR8syZJ2zUiYdCPT4yRqlQN0DTaLD6eMsOhrCeJI7gIKiZQDAdM0uAVLUVwKH37cC6JR1kVAMLwXDjVcghZOPNiOQsIpJEggnVOLR1iJBxQ4ZiyLsSK1S1ECEZEzTiYI04wSBGbIylbTMdoEytAKPYYyTD6AMo4wBjNcbSnL+vUSaPAjR8siCFlImEwzEKUcP5tBttc9zguxBlkoBA0dTkJOM0+IxQwhyF+2o3g2CwMHFesTJ6wTj3GRDYWgvGGr4AD2u80I6wNAWLYkiMDCsgcNtPqmMJg0EqSoihAEMGxyKPrY6wIi+C8MhLHpWC1QGIBiM1IaQMEWKoSAjNE5ytJmOkh5WAPToQx9k3GcTTCPTNWB0RixGic52EqiVC5WweAemQhi7JvNo8gBDq38Ch0V+hRIL7QhnZvtWnED5GwbjCR"
checkStep "YmDhBIAWPYMgABwKBvJMaQaO5BADxkD0MPBd8FSWEVOoUhFASwoThYQabQRkbJLNEqQ4AqWkxpfwdjrHzNEYQEBWAI8hOFckgiIMGpPTTllGXJEqQ4AGb8K5nSBgMAuCIAgBAAIsjhY2LYPluZWUa2mgO+CJLiKHCFwsgpI/Tubc9YuhADmRIiAQTALAE+gxN20oSTTluJek4bAAAGEl9Ivyal3JbT2VUn4hwehgL7ImIUOY6j+IO5IdiJOefYGixSqBxemDJ/CewkFJPiKHybwCAJYE+QnCvPMDhxNsGh1CvRulEsobiHJ+GwvCvPMDhZBTR+nIJhRF0ozju+MkDQwMks4nyHjmKvSWDsJIRg2AyD4aAYImgO+CJLiKHUqQcALAkgRMItNkJz9GWL8G5WC9HUXwvCBksdTeHvpYWwUk/J81QXHFv02wRCnz8ZhLK5ECLwIFPc0ZynCb30WkyDvH6HQkLeJp4hPLmoFWIgkYQabwUjKLNgubc9YuhADmRIiAoXgmAWAIMizE20oSDjR6z0UhlBOIoyjHX654VEjNel8ThZBY6lNNq00UZVUlHhRcmgdWhXelkFJPiKHOfIvB9C0EQcALAkgRnCWLYkiMDUVoY1tEGjYZF5AKA1nhRGOagYFyBoqgBDeiESI8SlFyn4iiYLuxQOgPGhFoQhIQiMN+g/LG7cahcAWGda5jBLDcQQdB/KEmgZB+aYsCVFGZ9PhxGicROgEOvSoVhRGkDI8SiDKM4tgtIkDIQypFKUICkITjPIHglRnWScwsAfN0ozjOo227mwL/U6zwaBjU8pA2Zd550yrkmKM2QkLd3EpDHNM2x0hHIVWelwYELrEvBvFENRHroMNg6zwxGXcEziqFVWyXwIDHNQsC5AMnQVBPR4nxhkMOhXqsQ+EXU8DSsF3YQOAVF4nxUkfKbBCLQhCRgEZa8B/XM250C5AQyifKfMaqwOrwLvSAw6BjBEIAsSwbCjGkmTeAYzjhY+BKHoLgm5R1i2ETIubM3QgBREIWkAE0h6xQ0DdIcjgxIlIGHUAIDQGCXBEAAghY2LIojvQyioyBNJUOgpGRDenoPiJOsWYSwKg7GXPEYAETg8DWxIdiJOqqIckaQDHCF4bAAAGEl9Ivyal3JbT2VUn4hwehgL7ImIUOY6j0Jm4oG0siHM5RU5QeDaS42GTNiG8ORfETcYtwkgVArB2EkIQbA5BcNAs5xQMBd8FSWEVOoJhvEutxPhbARD4qgXCUtYSwKA66YsiXS+s0mgYM2zZqxEioB3NueM3QgBzIERAcZwMDRV4LmVZmChxSWcRaCBIeZwYkBFHOCuUOY6jVMSnQsIpJEgg/L7BeMQjDLFYPTJixBE5SSLNYMW6PBxFFjxrIdoUZa4wjhsI5RU5QeDiJoXgmAcVwLBqWMJYFA/EuBENgmE+S42G/EuBENgrCeJQ1iJBrAYWgvGGrwvm3GTCowjYM+uR5hmHTCiGA"
checkStep "aGLDBIB3/v3337t/35go5ze//effv3///v/fv/v3b///3/v3/379//ffYkcx2GQcCJUkoTTPPD0MAuPIJhQBuJYigRC8sgWH2h0QoYgNAGB4FAdAqV0gYTQiAXDongIFChYlAVfCLsAxzDq/QrD7QaIUMwGAvAsSwbC6AAZPy5UdsWx5gwCFAyAkhwVABAMAA+DIUgxTeEAqEongCOefYGiRAc9xsmDJ/CuPURpdikIee40gcQg8BqGAbPUdw6JxlMdRdOvDWSlwJvyuihApBiBYDgRAefYGCMYYYSHgfBfEWDsJQbA5BcNAUTQjDVC8/QPBRK80xGAjAAjM84QyqzB0BQnlzBm8sF4iw7APD46jOLnDaQURpdyqFJR88wSEwRAVDEJhKDq/I7ATrcFJnQGFVE8MwuDnEEQA0xwRJoOmYYCtU4aCTSAFB8sAqO4vTDhFETSs6wVkcCrHuaUfwjAqOYXUUmEODBSDEDwGAjA8CAqMI7g4Kc9xknoM1KuI8OQFBPD0MAiJoJhMW65Q1hWJNGyN8awJBBEMSA0xQ5CfgcUiyEqPJ0ShLWAADGGm0BoWRYBYwwwkOARY6Hse4qR9BjBEIwjAiDYBAfjkDpYVtC6PogiwEMYQ1noAMyQ5BDT84AkDQVBves9wsEZi4/PA//Dw/fB+/PwvgGDRYy4QHggQRBoRpggJcqVAgPMSuYbDIOhbES0pZAIUgxTmI4WEmMgRCg8BuiwOEmuo+0bjdFFDGCkGIGgNAGB4FAdAeas3Y9wVjnCjGWDsJIRg2AOLIVgABeEQjD9EsSgOejDSbIJinHWiIVBJIUdQxANKwGAvAMzQ1CJVE8Tno9GvQOc8YoAQGgMEuCYAA4PgfACFIQgHBoekeCy+oqiRAaGQTCuWEN4hgTCGJoPClNeacD4+gkIWi40AAAgBR/fyekZZty7ktJPE2RMRIjyFh3BqI4ZgmB2doqi7WGxsCIvyuihApBiBYDgRAefAlDEXRqIVzmEcR4dgKCaGoqC1U0rRJhVARWWDsJIRg2AyD4aA4/heC+K5pjNAqPIQAUOwJBKPYeikGTDoDgqD6s8bwkHlrmGcR4dgnBaGANJ8iJaQuhSCOJIggRCkDRnFnr+NcDoiS7kVLSi45hlIAxMYalhEHOyo4ZgdHaE5kA4DkGOiuAVHU2wKukNLImkY1hhEFNWPc1o+gxACEQ1jHD3AGCkGIGgNAGB4FAImBfgYtokGJbipYMgABUdwkHlrmG8Y4iw7gmCqI4ZgmBgmEmZARX4MmXMJbW1seo+gxACEozDNKciSKtoBPGyNUS41gTCGJAqu4DkGOiuwCAYwwwkOA1VisADGGm0B4pxej1DXNqPYMgABU94xwNA"
checkStep "cGLSBIA+wI3gkL224kgACg4ESqoWGAAwCpRNxRSo0j4HzvlPE7IGqcfodyqFJR88wpBpKkDyOCxk0wQzAeWQrD7QaIUMwGAjA8CgOA1KaQ8UY0wagEByD4agzCSFA1E8fQPBRKECxKBq+I6jeohFWg0OZ1inHQRAPLMxw1BadYHSDhiBpBiBYDgXAWJ4NBdAgtJpiah0YofQGnCAZAyQ4KgAAGAACFY8k8D6jg6R6JogjzPefw6IjA0MgyGTj+F8b5+gkIee40gcQg8ByoI7jrIMdx2jlU7KGCkGIGgNAGB49hZI0B4XwHh1AbCSEoNg8AuGA1E04QlA/P0TQkCbAMCAeJImBjM84QyqzB0BQnlzBm8sF4iw7APD46jOLpMaQURpdikIeeYJC4IgMKikYhiKCeGQvAxB4oiONUHTMM4uY+lqHhrKcNhJJgiAeWIfAkcT1BlNgbKT3KRFjIqxCiVHCulTYIQagYA2AYEgXAQlBvEkdgrPm8ElpWxFh3BqI4ZgmBEHwCAaAojBMYYYSHgdGNIo6jwXpIahwBBaAocBMYYYSHgdGNGoejwXBhahQDAdMgBDDT6AszoBBhvIlyOjIMtQAwHG5Gkcx2GnEEQAEnwNCJVA9RAAwCpRNxRSo0j4HzvlPE7IGqcfodyqFpKsjQzAeWQrD7QWnUMwGAjA8CgOAPN2b8UY0wagNBJC0GwZBpCgGH6JYlAd8UDccQaj2JrW88QqC4ZhrD06wOk1JFDSDEDwGAvAoDgGFkr4Fyjh9GFAyAkhwVADAA/BEKQ+B9RA/PcUh4UkDRnFnrs353wkgfL3Hqo0ORSELRcaAkPwVEmuY7xbjdFDBSDEDwIAuxoDgdEeHFZ5pxagNBJC0GQeAXDANOUJw/DwLBxUcTyXJKPIpxkA6Ao6gZNjDE/S5qJBXEeH0UQFBNDYkhHHFNoDgZNFNGRURpdyqFJR88wSEQGFXHsQRFBPDoBg2FmJR1jHDrAIfi3CEWkkbqOosBcTpmTymBG3AWQs6QwNyV4axNgXIDBSDEDwGAjA8CAUZwLBxMoXgPJ0AQvBtFoblkGTDipIMEVHE/S5qJBlIoBgPQmJRqQJNmGETRYIqOYyjyV+HFdoExFh3BNFURwzANDoXgFA0AQbBVXo6QdlHD8WwgBRQOcwIDPOKaQHA3XQDn7SFNuBQuCXLuB8ChGA+AZmEVHea8Yg3CGMICyhDGZ4xRRD6A4+Ca4cXqoxNAyV4axNgXI"
checkStep "e2CVEOC7/f/u+d/+nZJsY2v//9763/7//3//+d/7+9//7/f/u/9/+//7/377792/zsgWMfv/fvvv37///3/v3/37t///7/37/79+//vCAWD4KgAAaDIPAY8g0EqS4pC1E04w/DyRY1jcP6S5Jl0SbBCQ45hFHmmAqM4lgYG0kA3qkKxLrzBBXKHYkgzLSYQHAPislS8LTewPmtG9D2CUr4iw7gmCqI4ZgmBQTCzMMjRPG6AYezhEbp6HkbokgACGJgOGCqo6ibIW94J17h1W2aYcFHE0fQBFpFJHSQopRkbRwpwC2TSZDbpCLMN6DzUmhOSuYbj2LgaCacoSg/H6JISB4lgYG0kA3qkKxLrzBBXKH48iEGMywjDJrOHQHAdWOHYyzWgLCvDaK4ZAImgLDmxoHDdAMrRnFnoMvB5ZuCdI5cQDicDlEeN4kAcUSDHSso5iRaOJFS4r0Vj6DGD4KkoPMywjDJrOHQHAdWOHEFoiS7kVLSi45hlIgKDeJImBNJMzANukKRuHvsMPRuKL5s46cQwlyBOvIhBw0LrFldTYjGC/Yipse4qhvJiigyLMCbLQ6gGXeUS1BTe2C0Q4iw7gmCqI4ZgmBgYCaS4ygZM6xwBB9HEmQPHqOEFoVCvFsFxTpPC0Bw8mPCLVyNUS41gTCCIYkAojhqLKX4DkjSqvQgCHBEGAqjJGmQLFumwkEQRAnNgBDDT6A0YoWBxKUohFACfAqO4vTDhFETSSg4WWYBCTAqO4vTrkFETSSg4WW/AemIWojXWj9xAUdwfnGCLImkkAxtswCUmQ9JhWKcxCAJY4HqwX1KaQQQUhv6HEhZ9wVj6DGDIQgHB0LQcAo9khombR1jTLFrmw0zQSAnK8JRGDyn4tAlHgRHKbUsaBRdmBD+BJ2ibM2iAyBoqgyESYJBhoR8/Hg//B4/vA//H4jQtiGEhFwwkOALVSRwBB9HUEwvCFUEmAlHg5EKbUZZBRdmBDuxEFgRGKPoHkXTGm4xBIHgqCe9Y7hZJyEx/fC+/Xg//G8//gfBNGiwkxhOABhiCQgCHBUNgBDq+8jgHHu+8jIlBPTEURUPnlc8iqHtSWShyDQsCzJUdQZDe9cap1wCi6MDGEbxNGbRIHQGnwC8aywEPOIHQGnwCcDx0hlKUdQ8M3X41zplWD/IAQBArBcFQAAtBsewYABCApJUlwTFbNMuCac4/ByRI3juUeSJtkTRi+Q5gWGDHyKEgodyqFLRgoI6TuH4dQTBPD0MA0BQZDnoiG4Rkrb7ByNUSwJBjEoshHRuutH4GwHmpMDdkcx2GtXA/PEpQ0HwMD6DJpx0gyBOJQ5BzTk0YaAdAUdQnlfDm8oc10gLCvD8MQzAoJhXMRDyNUSwJBBEMSgcI6s4c1vhbAVUansaxzDqOIIoqHQMDTemGcR4dgnBaGANJciKaQuhSCOJYkwNgHD"
checkStep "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"
checkStep "iGniAIAm0pSnqegWEuSoFn5ZGJAFBc2w/Bul5g0LilHVRCdorBwpBdaUwRLHxUEIA0iRTUXgs54VScisANCkLwJAzTk0gpT/T6Hk+4iw7gmCqI4ZghKAtYME0FInQs54VSci5cdxOBEWoAQGgMEuCIAgBAgqBy34gkmCETQRAnNkPACQ5xRIh6ZXGsIwJAZOeR4kgACEezjjUGWE4EwSlXHVRCd4OhuGQlBvE0yB6D5WWOhgLlDcSQABjEcehRGecwlnUG1KkLwJAzTyJcR4dgmBETwMG9YgRGIAlHHu0J/1hk6ZXGGF0IQuAnA0rqfgTCCIAGZI8mHH2j4Ei1SMGwlnTLpMyCMKoRgFBOBsUZg8+ev7/8//QWhWK9/b/9v/7//rrv0HL6v/3/+v//PxezeMFT6UpTVPQLCXJ0iDkPwiDhl8hSXKBGvn86oKSoDNNECBoFjhgae5Ck9IOhYzxeg4EZBGF0IQuAnA4Riig+20m4pRBgMAZIcFQAADAALOEWS+GHk8hSTBPDgYCyHAMujLdOhI/lQGW1ENoe2lhsAjCaEYRgfR3TKJ8awJBjEA7RcCRIjbAZBGF0IwiAnAk5YExrjqIhOcnQXDNNAVG8SQLHThcIiZGSa8wwJBwID7RcCRtJrl4yTJpfDZBGF0IQuAJNeYcR4dQTBVE8MQzAQPGgxdcpzJE5vEywqmoB1zuMkFYUQjALCkLwJADGBAAkO64yNlWKZjye8pJOSakkFNQiCVfR0F9c8i5hRemVNrHuaUf4PRuhSCvGcSQABjEA7RcCRIjbAZBGF0IwiA5CcCg/Lqu4Ln1cuTxYABCUoxWHnSwBBzSkTRhH/a0ZT0Ibjo/DaxQ4I+/DQwiuJfHCFYZBDsunsOhxDMwasQJC6yIWk0EeqoFj//B8/XAGYViYdy+hbA/JGRA"
checkStep "j2CMhLAKA4KgVFCA4QhBEg/HqZongSNuTorBImgmEiNxpGPRtLSUUzboX19sDJvSyNUS41AYzB/BUTQjDLFw+moGBv2jYMgABCndaJLwogGBWE4EgVHIUglYurogjMl/CuPomgGHowozLyUuFYKqqoNIm0tp8KqKdq6pTJIQhqBETQTCFBc2Q+AbYkvBCQ5xRIh6ZXGsIwJAZOeR4kgACEezjjUGWE4EgMH+FB/Bc2xKusorHuaQoA3VcaQOIPXc2YLA2iSfooM9MKCYBFjUc7aLgtSvIedUFJ0h7E6aopBImgmEiNRmINKcD08GON0tIkwrkcDlEeN4kgACGJQ4NPOQlBvEcexlnaFZeSZYRgcBOBwfAjWklrggxAeEQoALxcaAHJ0kJsQ/gcC0fwCAFcoRR4icM0kRjHuKsOIsQOBAUAwVArKEAQWALCkLwhC4/haGWdoLKoJhQS+iaVjYTORJlW0gcDlEeNIggRCg/AWKUfZ9QLjmHDRm0tpUlOdKBBKk5wvIiJoJh8B+QdPxJBBEgRLqFJEo/O6v13Y9wVjWGvOqiE6wdCNNANJMY0qGxmUfgXCiZQfIaJpnzDjxFlD0jx0H+JYwS0g/E5GKJ8awJBBEgRL2yxaBhR8ECJKEd5hRPiuDqu4BBnYcZpvxIi1D1HMGwjACF4uCpTKE90gMDawYwyKghC"
checkStep "kGniAIAm0pSnqegWEuSoFHUEwZD/H4WmDSvIWeUFJ0huGaaA0ixQQXgcCxmjXJxJyCMKoRgcBOBwjCFBVYsgQ/gCAZAyQ4KgAAGAAqGIfjDSETQRAnNkPACQ5xRIh6ZXGsIwJAZOeR4kgACEezjjUGWE4EgMHUZwCqXELVedUFJ0huGETAGZg5PCQ5IpHHu0J/1hk6ZXGGF0IQuAnA0rqfgTCCIYkAjMEezjDUZwLBnXc5pWRmnUGWEIXgTAUYULHl7wCAhRCLsUpfw4jBy779u/z//DZFap0/v93/+v//PR7IM6+/+f/7/+//K7Z9hyMpTlOV9AtIclQLOzzEQAkPwiDhl8hSXKBGvn86oKSoD3J00QIEgWMGCq5lLQ2j4EiNH7BiTkFYUQjA5CcCQWDUE0JGfKdZJ7ShonGFAyAkhwVABAMAAs4QYJ5bcQyHKImgzGyHocAwUJj74SnTIyfJkhVNRDqndZILwogGBWE4X09kSCvGcSQABI8mwMWE13ILwoALCcCQmjREvOqiE6wdCdN00AA0yx8Hl7ELzGGX6cCR+LhMsqJaQ9sLDZBGF0IwiA5CcCwgRAAApjOucTplS2osHfaijkGJZRDkoQ1XEdRPHvYeYknZVz6hrG1HMGQgAeJImB9holkeOPMGXUOQPGTf4ngBLRD+TkbokwrBnEEQwIBwID9g84weEnQUbyaJGD4yzQkfDZBGF0IwiA5CcCAGtwaBhR8ECJKEd5hRPiuDqu4BBnYcZpvxIi1D1HMGQgAPCo/jTDyB5LDXF8SQCDrYw/F3pklaPULjVA8wRmBUoR1jfDtMuBwpCZMoFDnjEgS4I23g/Luc4OFK0IdiTJ+5ILl//Asf4PxNASnMiolRwiuJfHCFYZhHJkOpQ0TDWG4gAXWklS1D+vMiYP0kAuK4lgEGWxg/LuTJL1eoWGrA4hjMD0lZoQbCGPY1AXOGK0mguMiFJNhnKaxg/LK0Yrj0JOlYZlLHuThZJypowjfN6sJaktR+/Hw/fB2PcD4pRbCawUIaoA"
checkStep "UAa4wyAGOOu/3l/7zoEhVeb444+/X+vvjSEW5tjjjf////+VKRYl+KZ4AgWAeOYxgtDuYo0gUI6IIlAAIVgbEuJoYgFEutQ7AbEcgRuCXJMPzDBJnUlSxEb8EvS2AbQ0JRUBlUUnAUQh//A8/PgPEHMqds2wSCVKUww/BKv8/XgGCDLCCkJYVQpgLBFAyAIAgIAuAIEg/CQvA9VMW7Xw8pNFFEmN8AAAlG0RQKBAQxALIcbR7AbEAAQtl4HTQCWs0IxwViXBCV4bgZK3Cie8U4mxGidDpAsYQqAYvgSP0tB5jwZmpBZWenMu4hwViIBvCcHQ4AfOOFEEITwqgSBXCKAkBwAARAECAmF4QjNLGapQWfjuHZKspYrwshHA"
checkStep "cAa4wCBGOOu/39/7rqEhVeb444+/3/vPrSEW5tjjjf//9/+VKRYl+OOO+9///7XpEhV6rkhDAaB45gFD2O4ihSDShojgUCAgUBuR4mgiBWQ42CtDsRwBG5Kclw8MPEkcSVKFTsxT8KZDsBRnERFUSRdCqLogiwE4/PA//DIhyHC/HMxgnJKv4/vA//HohwwigAZCWFUK4SQBgMACAICgLACB4vA0LQfFj1+FMfaTRBhZDPAAQpBdEkSAAUMwCC3W0OwGBAAUbJ+xEkgFLNSMcl4VgQF+GYmytgoHPFuZshY3QKALGkKA2Lo0DdbQ+IcmZaQml3JjLeIclISwrA3BEOwnjTBBByEsKoUwlgCAZAMAQEAhAgZBO0YzihWKk13o7RmCbK2KMb4BA"
checkStep "ogGOguApZ1f/95/9nPAtwenmV/93v/3fOR0ArvgACAYAgIAuAoCgQAA/B8Dw/CzE83QzBrIsowiEzBMDghB+JYegCMymIzg+F2oI1jiSgMFajIWgmAyYIAiCLsvRxIGyoRhuESJ4/PA//DIYR3kzaZDKSsFoGSCgUAOAoFAEHwCAhPEARfFQzF9TSR0VYnQtB1P0FwMg1BRCeF4OgsBQyA1FsEg5C6D0nQXAzBMDwCBocxmiPAFE+FMI5LiTGGewwAdC0FwMgGEaFYJAzF0HoPhuAmDYGAeQUFYLQDiZDPAAQQABAMAQEAXAUBQIAlG0RQKBg/A+XYFhFJmBAHEUUb/wXkKIOZosgRF0vIeSfhEApAcAAaCYBgOFCgwJD9BsXQwIR+kDhWBSM1XYRTXlIBvCcHAcQQ6AbKACOZ7ihTWotfIETSh2DbJMDILxgkvIVQcywwDYYgOB6CYGANA0uQ3lxEwsApZcgRDsbAdPyUYTRWidC1G0KAMXQwJqBofhcN+bJUpiJyU0ZovQSh2DbJMHwMA2oITRWi4JzGeAA"
checkStep "5gFpAIAiE4OgpA+AAACVY+hvFGNYbh0GkMw/BdCcA5FhWBiFACDYugVCGw4jiUCgtMms5qXeiVPxXa0oIj9JTRSK0eYLhZANGCCkJYVQpgLBFAyAIAgBAiA4CgKA+LgmDMMQnAzAqhoVgYBmHoAD9B0BwcgtAfESA4AgWAkMQ0CdCkMxMgtAaFYJAzF0HoPh5AmBgtKznqhc7Y2wDABaz+/f7ZrelDHRj9uN7//9nt61OcEN2bRCcHwUAfAAAhDM/wnDfLE3woBx0stQzMIahkJkoAdjIMa2lSMNasPJ6QdiuC1G0KwSAxCUsAEGwKBfUkSAslxkNX9W0s6J+SjGFZsP5TQSh2DbJsvYsQQgMBrCKFcJoAQGABAMAQEAXAUBQIA/FgfAek4bgZCaOYfifTgjKGGoTgkJOAZGAMLQaGNwiO09IThNFwYKvi0XL6wAkuEZJKL0VYngWBWCIWg5BKwAEoTfAxcsJyAGpEwsAHa6qkpwmCbX8Rh1CCssfYRzKikCtH2SoLg5AmBIrgqMwsApZkPK6Q3jMF2UoTC4ThcLK7Y2j9TA//B4/fAXaGTtCZPhSKRHKNMApLRWiEApAcAAMMQnAJTMDAmFINjvGOwoBW0huHZKspAQ+AAASHVI44ynrsHDbOMe/5BZHniYlGGg0lILRakSMxX+L1oRRG7TMLCKrZdn+aRHGg0lQHBFFwkBZg8ZSHooDNd0dRyn9DdF2JUbQrALBELA0HQnDdEkSAzCcoprSmCbKsdxHFwWGT2c1bRzqn4LNaUkx+kPBJFaPslwcAzAIzg+FKKBT3UTyAEdEohhCBlB2PEf5vkiM2nwkBlUiOMNYowshHA"
checkStep "6gGOguApZ1f/95/9nTAtwenmV/93v/3faBvLykgACAYAgIAuAoCgQAA/B8Dw/CzE83QzBrIsowiEzBMDghB+JYegCMymIzg+F2oI1jiSgMFiFoJgPJyYIAiCLsvRxIGyoRhuESJ4/PA//DIYR3kzaZD2CcPoGSCgUAOAoFAEHwCAhP0pQAE9VUYB0cR/koEdF2JUbQ9DdBMDYdQkgXBuDIbAJDEtwwAdC0FwMgGEaFYJAzF0HoPhuAmDYGAQ3NbViCUuo7RmCbK8tpggPAqCgvGbKud8LY2wDAAEEQAADAEBwFAVAECQpBdEkSA4PgfA+Xo5gVEmDYGA9CoYUnhuJuDAzCkmxBGbVkP6GQ3jMF2UklIBQKAHAgmAWAI8hAI0HweBles0xpH5Q4Ng1CWRVG4YSXlIBvCcHgoFGGoTgZAoBgiD6OIWSZgaAwsApZcgRDsbAdPyUYTRWCtCsEA6DI4kzUqBwsAHY+NQDD/t2PICBvdEAqrSnhkCbJMHwMA0AQxBqpoXj9EkUy+tsEZXGLUDwHA2oITRWihCzGeAA"
checkStep "9QDWQOASAISgDAuDAACVoDhWEmf4bBFB8fQYAHQeRIYgtBWJQyA/H0JwBkXEaFIWAYAjPKwWG1xc1LPxRnVPKyYfyUkkCtH2SYGQjhgAZCWFUK4SQBgMACAYAgIAuAoCgQA+LwzCHBEGwcAzAePIYgDBEtwwAdC0FwMgoAWCIWA9B0BQNFdBMHA6gQSJ73Gf8eYKQNAfAUFAbVmPVD52xFkZDPAE487Pf40/63dxMoy7zv/6PgP//2VDmYvlAQkAHAcHQ8FFZsPBASFIUhwB6Q4mgPHUPgWHPGKG4QgtBWJQ1BLIcb5UwtggAZCWFcJoAQGABAMAQEAXAUBQIA/FAHBEGQ9AJWUbwcAzAsEAaAIihBHPGmCUDwHAKKBTGIrX0hyM7CeDMNYow8h1EBOEMwhAbDghB6EIZiuAmBANAExQKnHDTBqB4DAMLQaGNwiO09IThNFkgAmMwFvHDZPWhsn4zQWiuC7E0KwSAxCA9Bk6wzFoBgiDiYochPQ6OoYjYJE+xHF7QwBB8/HgVI7J0Ipvxim7OJdmCUDwHAVB05wAGYWgDNSz4IhIWofBHEw//A2F8GQhgyA9FOO9uq7RmibBJFaPslQXAzBMDAaAIihUOPGmCUDwHAKKBTG0u5zwug3ATDGKMb4BA"
checkStep "BhFHguBtZ/v/3//5bN4XmJ0m9///2/rv1gfZG073+0se/f+UD+sZCvf7v/PaW7TN4zmB9+9PNr3/nf1gPbmw73/7/jm1+VD+sZQiE4OAA8fwEDfLE3gyCSSYUhiF0uQODqK8G5WyoBHA0CQLC3EIMgDIvIcnQTD9lEYqhQQgMBrCKFcJoAgAAGAICgLAqAIEg/CwfA/A8Ix3AlFkkwoC/LMTwfDNHAPX05YLwrjqIhOcnQXDNNEMwhAbD0XSZLBmsiAO0AdgkJ5jw9ikHOq5gzWguHZKspQnEayoAyWARFciQODYrnLYfEWhsnQjElUYtAVFMzh//AMF5jwtEqK4bE+/Hw/kbJbBejkAIFgDAaBAQYAoBgiDiY4+B+ZIxiSOfEakszYKQNAfAUFQnD81QIGPX2Csp42x8h1EBOedUFJ0h7E6aophgBOEYbg+SKbJwE0AQxBRMclh1C6Y4Bh2FypowjiI+MpRicGgYPM2gOBG44/vAfEY0h+AfE4b0/fCyxESpcR3jMF+2otwwiGCTBqB4DgqAsWwIFZGEYxRCBbYTBiKInhcJGMB2+wYD6EIZi//DsFg5ESLsFgZO//LoxQ8jJDrQ2TIlidJHWiEGhohQeiZDPAAQkAFtcHwdCdN00whAbD0XCgQFCH4/gJG+cwjEaL8ZY0AW4YfxpgiFORwYk+CjJCCkJYVQpgLBCA4CgKA+LA/B8DwjEfDsigZBOw8ZwmC0BwbHBgOFkl4WQCgUA0AAHJMuhiJkTpvwYiQKlL8tRbB+ZcL4zgPAMLwXDHY+MYTBEahxGSM+Z4Ww9iNIiK4EhcG0BwMHCBR0ixEHTUIY4wfiZD"
checkStep "CBawRGAivo0g7FKyojgoC2n4EBg6EMPQBGZTobilXKXo7ATG0wQ2AdSUShqCvRul8UY0gDAaB4sgUBaR4mANLOsMsoUwlgCAGA4CAdTs8S2AYWg0MOq9Pp7RmCdSoqgRMSqZPx/kpIOAoFA0AQEDNUGWMFoGgqA0swSLRy8GYYxhlZDPACwwxh5/N/P7gQFMWflGcvQHBRFciQKBAQxA1JgFFmHoAjsJ0wYMxThEApAcAQLAnFkKQHC3I0iwNBoUhEN0tZawViIBvCcHQ2AhKEOw8DfO8tQcDg+DqLogiwEEQSsHy74RG+/DQikFE2XcKIhyHC/HMxgxIms5R2iGdjE75YS8l/SNaUkx+EaWcL4zQQgMBrCKFcJoAQGABAQDAFHsEqMQNAfAYtgQQKEUGY/wshHA"
checkStep "LhMJBoDOGM+v+31vmIAlxe7Yw4/6/X/KqAUG7tjhi/b/f7r2AQZs3OGO+v339vqEFox67Y44/e/3/6pAUG7tjhj/7/d/rJCQZs3OGO+v//9DUFhox67Y44/+/3/KqAUG7db8fkkf/O+JCQL81tx/RS+/74jKAtwX3G/nI1/vTvNA0Cfdb8fm0f/O/JCQL81tx/ZS//D8VlhMR33G/nJ9/vzPqA0CftdBKEAAGXY8jnC+ZJ6h8ZamYpmFD2O44B0zwiROnJilaPSWooQDhrEnVOoIDipHKkIUBEGwKBvJUjBpEKmEu4nSBihGaHYjgjBOgAcASSKfKcPigCOKo9DHGkogpGGwZdoRl//FYtSdCFLEwgzRctgBcWHaUp//A8/Pg3JPEM/wnD2eYWixoKj6//A//JgBVKfpQlzo//LA+/bwxlwGFqM7RQH7n+/fwKhSDDQ6SojgUCKKoYAFTCX8TJIQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhA8XAAgqOAAVoSC0SZIUvi0ZHmGnsiINajxjBnU+OcWJsiMImeoQiHFAdCMKxcCzDkNRSKpFEzxmItiE6RKBWL4IBHGkogiJK4J6n1o//VY0TPC/VsXiqFctQ/Exu4/PC//TIkStKJG0jjCPKLpEkjg//XA+/zw/ngIlg0PRsL5l+/3wKiCEfQGaodgNCOGIrAUgaqRRiDJRYKZ074mx6iNE7GSAkCwBAtA8cwiBHPgkQycB3Pq10Y8kywiwKHUkBx0DIMg0CufoGD5KKI8TpAxQDbEcMAKQN1oIxJlDJPAI49u/9/9/d/4SMl7y3797/3/77jLxieNf/7f/f/f3PuET5u89f/+/9/++4SsoXT7CUIAgxFG/4pgfWieoZiFD2OwqBfOobD0JwcCBMkXaaQBiPIOGMh4KhpHKkIUBEGwKBJoswRXPN1ccTSQkSoYyripBFI+godgNCOGAkowAunE1JEwYsQphBISJoogiBkrwDBxru1cLoUwxhLBFAyAIAgBAiA4MgLAqAIEg/CAA0LgZKQaBFdw0loB9KSnNOZFh2B2IINCkCjocRDG20xpLhiCdG+OcWJsyBFZQ8oAMKRSKxcE6RKBOSQiCKmI6X0gRP9IsXqMwKiCEfQsRwxAZFgHdKVSlG1qMTxeJlNYqxKgoB/RGg0lQHBqWIxgecaMpSY0gTBlM6dczYdxGidDJASB4AgWAeOYxgtDuYIFijHgeBWNIJkMXALBlXKawQoCEfQGa4YwEizKhVOoIDipHKkApFc/QNGdJYzC5K2K0Zg+FlPKDUgYoh2B2I4YATHoXCVLaTMhgfCDFGLojgUCKKwyAJDoF0YhyAsWQmBBWsZRUJyVIAkDW27ApLM/x5IVk0Jy/fA+/LwWhbNPM6MQ/CroMoSLIFTcRUVOoXivTiQasigKU8x//A+/PQ2lyHjFiGUG4BA"
checkStep "NhmUAPACCIAgBAiA4CgKACBAwMBfHcZShE0JwoEzJMPQSKpFEzJnwKCbEcMA/KMpRZB5AcxRSncCXQOkUyo3xNjEApAcAw2BXMkCxxDgwAWAIBj5ESLsFQ7AHDkGBWGIJgOZ3DSPEaQdADCgqGIFkDDSXFFonhkA3DSCNvw+ATQcYE/EUdIKQRiwFnVCrcQRGETPUIBGlYOh0CYZgCK+JookSQuL0aIKwWgCEfQ0OwGBHDY1k0PiaxkmDJzOug8AQhz//6/uPce1HR0Orfv3v/f+8+2mET5u89e/+/5z7foSsoXz3797/nP/vRKhWuZfv3v/f+8/fsEa5m99+/+/5z77bSMl7y37/7/nPv/jKxieNfv/v/f+8/OpEa5m99+/+/5z/fySolb23//6/uPce1JR0OrFEQAADAEBwZAXAUBQIAVIsPQ3AA4HgmD+OIxgMIImjQPdGWR4YgsCkDQonODnCKZ074mxGidDJASB4AgWAeOYxgtDuYIFijHQvATQEhgEEqOsV4xQYlDKygY6hCJgwA6EYUi5ESLo5i7N6nI2F0wwfLCSiQDyBIoiKP8/Hg//JU+4hxSmve7CeDMNoAxHkhGaHYjgjBMdQ1BFQMWyMH2swZjbBPJUHwgA3FgcJqaYTCKC4shnF4/fA//Fw//B+/TA//L4/vB+/fw/fEOF8wYXwbgVAtJeAA"
checkStep "PBcJZkAOOK+993v+atEhVe3mfvI13/Xu1S0QPtzKqQIDidBmeoQg9B6GAACV4hgnC+ZJ6h8ZamYpmFD2O44BIZg/DmY4qjOBSm4bh4GOgYfBJf0cRDNuLIBhiBq94/PAtGCXUnorwOhaDiFAdmEGRUxpI/HuLkvIIQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhA8XAAeUIxAKu4qjkJeq5uQrhyCaFYJgYBmHA0HQHAZFUlRnJfKEGxRHtiE6h/N204/fATR6RsSME3dhiE5LKZ074mx6iNE7GSAkCwBAPHsdwFDHPghBS+Q1hwFRB2JUbwSA6AoRByMMIIcRUgiEPAAQFC7CUIw+AdDAgHCeKIfmmJWM44BVHsgwtlJEPGCCkJYVwxhLBFAyAYAgzAqA4vAdA0oAQiB/R6MUyo3xNjNE7G0CwiBHPeMME5BA"
checkStep "XBW4oBACCIAgBAiA4MgLAqAoAhQA2IA+BYmgmD4MzUjiEnUSAkCwBAtAsYw2BHPgtJbVOMEFogwDAEW/3f/9+8+OmELi1f9f/937z7fjSsIW/1/93fvP/vNKxUo7X/3f/9+8/PsELi1/8v/+v7z77YyhIW/z/+7/uPv/NKHiY9P/7v/7+8/2ocQhu/8v/+v7z//wyhIWfFI0OwGBAAIrg/I24AA1WifMBJYxSjEDXJ+OIUhvBmpcLI6xThSG9OuZshY3QCgUAOAoFgUBuR4mA9Sox0Yh3J+cMhYVwxhLBFAyAIAgBAiA4MgLAqAIEg/CA4HgZCaO4PiNOSJwmFKmUGIkiZKdGKZ074mxGidDJASB4AgWAeOYxgtDuYIFijHQCJhu8GgeJ8TYowYBqW0mYCRphuE6IIlgiCgeBaCY1g4Ae0YXCj30EUNPnKxyArFEUQSAnK8JRGDpLEYh//A8/PA//F4//A9N+E0mglBOIIZg6CKC4XhCKCToqheLMeTYPrnkpDzC8DR/JHY4/PB//Lw/fD+/fwDjBGDFYsiNLmkhhB+JY+j+FGsY5U4kyHtJoahcFaC6UpLRc24WwTitC7CeDoQgIEsZh+FlPKDQuitCdGeAA"
checkStep "lBawR2Al57/u/3v6nrw7qh8+3//23vvvkh5bG07f//ff/++TGmvZQ2rZCggH2B4LgPAqCoChMIGDY6hCJ+eYZi9BSd5RAgtFeIgmLpKzX0K54wlgMACAYAgIAOD4CgKACB4vA8oAo4ijKGG4qjOBSm4AkdNqyw+F9TMDgcAOT8/HgfE/WKLsqMVZsg8FJASB4AgWA87wcBNL0RzmKNj0diaDmDYGglAm/wBBrFUWiwNaw4/fA//FIGRgk8FtSmR9AAABPUhwYAfPsMx+APCgRDeIQ0CJTeVoVgYBDMOOcJQAADAcGwfBGyopErFc8BHUMB4MRZgVATCGiA"
checkStep "thGVAfCt53v/++/djvIswe3mf/+77/3f+iwC7db+97v//f34MKDs+t53v/+//9nzoMw63mf//77/3dGR9ZgWb+9/vv/f/bE1nBat53//+//dnRUfGo1mf//7//3/GR9Zg2499Usf5f+UYIT09CCIAgBAiA4MgLAqAIEA4PgfA+XYmg/GaOYegCMymYJhCGkEwKCezYGQPlvDmAYHgvAeU4bgpCeXQfAdAkVwuGVZMkRjCne0USOE6SI5h5AORIlgcFWpA//B4/fA+/Lw//B4/PB//Lw/fD+/fwvgJHnUSAkCwBAtAANBsaQcATF8uAsMQ/BEzRKIbi0vx6F5I8aRbF5ncJjZAKKYpjKTO9IHi4IajK5B4/PChUSMMFoGgqASr0TJFRPjFAHMqds2QlCnKYug+ApI0FwMALEo7giNilwKFXLejkYQVApV6pUC4JQPA7A8FgjFGnoLgZAFEcgwUBmLoPQKCdBMHwMAsVZlSBh4FPAAQQABAcBQFA3LEVwJCwPAzEMPQBGWSoPgsC21YIjGFjJGOkAIFgDAwyAxRUIghMaUoLRZghD1OWbYJBM/x4Enj8UiZAqG5DwQhqJ1NyW4AhpCeXQfA0AQxhhD1AYFkPcDH+EYOgZA0AQ1oXF+AMU4BA"
checkStep "uBOYpBACCYAgIAODoCgkCCBoLg5AwfA/A83QzBcsYqwJleKJAcAQLAaCY1g4AmKAlZu/0MKlRKC7A8FAbVWpUQIexDABazv/f79fvzJOQj1vN///t3/9un4ANWfJF0FwcAAQWBVZgUOwmEAUbJ+xEkgFLNSM8d4JQPATAsDQ4AtF+M0MJ6xTh0GbLGNkAIFgDAaBIVgbEuJA9SMfZsQdjsFmKMhYVwxhLBFAyAIAgBAiA4MgLAqAIEg/CwfA/A8vwMB/N0cQWBVZADDMPQBGZTkZwGFpe0DxbUxRtIT2CHIUww3BDoMBwXAyBoMhEECto8G//B4/fA/GyS0qKSUUhhDJASB4AgWAgVDWIYqANAUsRsEuW8qIxgqASr0moEwTgeAmAAJD0fQRA4HnLbEhzbgxBtUSjsywBCJWg2C6gIlztgpA1A8BQVAsV5wwQh2EHMqdYJB0LxtHzXMvxdMJPcigqR+AMUoaSdjsFOQYqg3FoBgIGTImCoKA5KsRx9JORIahrOgnTiOpdzvhdBvBqm8q4TQbiHA"
checkStep "3RGHIOAyEIAgBAOD4CgKAosAJBkxgAUOE49UIhvD+C4RBcEQkEXRyJMEIGggBOEI+k3ThEcAQLASCIjhtB6F59UUCfBg6BuO4Ky6ghAxAEMw2A9i8eKKRsjAevv5/7ew41b8mNYSmABAMAQEAnBcBQFAtEUHwgAg/A+BosgkE+XYmAQVHnOsxwOGqeUGYFw3hSAPB6BYCgvB4IgrI8+pMw3nhA2A4FgDB6FJ+k3TWUgEEmM5xo/RPJiPMmIBQKAHA0CAkEwpCbMsjx5C9iYTnXLSUUNp8RJgnA9AMBwOAfBAgjAqH46grI64wwA/EU/wDOPIspzpKHGkowmM+AgUK2lIXiNX+/DwSmdBvBWBU+Y/VryXlzHWTE4YIQMAbAEMwhA9iEfCaAo4geD6YAd60Bray0ifJGcUGYKQNAfAgiHSQQ0ChbcgaRzYipF/SU6w5CC3YEkEFVTKfE74BA"
checkStep "6hY4YyAMIO6zXP+/3Hgoxe3m/7/f/++/wgPLyUb+v//97//ED+sITKBYCgWC2BYahSHqDYQAAIcgPEKGo2jxFG/YBhbLwjCfDUWQSCjKsowiEzP85QxCBMotAGcAzIE0gqC+/DQMiwDNTie8UItx2iRDJASB4AgOENGyEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEA8HwPAPK8Nw/CzE83QzBSm4ij5EqKYegCMymIrgdNqyY7hJYGB5JI7D0NQEB7UsZSUQlV8/Pg//CEj49QCgUAOAoFAFBkPQ9A/OERAaAEh4DQrkGC2A4FA0AQxBdM0QxgjwFJ4+A0YI2xDAA0Sw0ClOUHwgAA8hQxA1eMuw4HIJhFFYwxYi0GbLSAkCQLAnF0iAsaQcAzPc6QQDwEN1Jcv5TQOirHzNEYQEh9AlAeC0DwOAhDg2GqJJaW0h7GXPEYQEBGj0XYMRpgjDXCKAkBQAARAcGQFAeQYTnDDSUw+A0Nw3FPUceDSpgASeCYCwTiADbS2F8GYFwns1PTCKfE74BA"
checkStep "7RDwBYAr/7Sx+/d57G0TjMJBgDAuXIqgTEAQHCtIcTAAAfqyGNsJZxcmEKhSSH8hIJQMAbA8CwCArE8twBEpDeRs0oEQPATA8FgiAmYoeAtOUmohQxAbA8Cw3CHQaMkJYVQpgjDFAyAIAgBAiA4MgLAqAIEAoJgVDiDYqg3FoaghEpMGCYDgXAWAoTB0AQxBRMYJkqRWpoxiBKSZ5Hl9Waz52HEYABFE/5/PAL4KrszIGRIlEDTBqBoKAyB4lSKjpFKd4ch0BvIKB8EoHgJA2B4LAUEwRAXR4Yh7ZikkTY8xQgYA2A4FA4pkSQQDARM0WAcaSdhaFJZmb0BRDFDOGWMFoGgPAUmQxDJIEYwmvWJKd4cRjh6GZLWZYqg3FQDARM0WA5A0QxgjhFlV2ZMFoGgPAQOAlJcwxYPksYnS+iWDTL+lo0hzFNGid8AIg3/d3PvPsOVIp7D0kAwBA3LEVwJCAwZBpCcTQdCY1g4AOd4dxngnA9AsDQ4Ao+hHcygxjJGdxYkBGvKysMuYIQMAbA8CwbCxNsvAcOSbGEDiTTqLUNJJzcDRE+MU3IbxKDTFOFkJYVQpgjDXCKAkBQAADAEBwZAXAUBQIAY1g4AmK4dBNAoakGLvKSMItiTHEUYgxngnA9AMBwOAfBwRAVDcFxQCWLU+Y3yQAbA8CA8USJIBc44jQQOopNjkMmbIiwnhdL1NyWsywBCTF8uAaAo4gqR02QKnxBvKmCUDwHAVBgcAWw4liDOwkhcKnCGYMJYaxvElOcuALDsWwIF5K8ESjFACK4hiNTw/fAGzFYYJzmkPZrf2F8GoayriPBlPySE74BA"
checkStep "8RDmQNASAoEgDAmAYHAA0hwNBKC4/gJGqHQrD3FaIUMwGAvA8twBkGDZCWFUK44QBgMACAYAgIAODoCgQAQRAHBcFhjFunJSSOhxHDBiB4FAIogUHCMIiAaAIih2CDLmC4DgAM1SOPEkIygvCiHIvA4YB0AQxBdHkESdA3FgFM0BTQEUXIJzcjwDdQmW8LRDFDOmdMFoGgPAoMhiHSQIwgNftSOX0CpuR2iVGmK4dB0AQxBRM0dg6AcXQOANUM4wDlZHlV2ZMFoGgPAwnClJcwxBKUHYnS+iWDp3OX0CJ2xDgCcMM4fXv7yXXsmHRzxwg/d9vL/dxaeEtz/f9hV/1PlJnQo7fvvxn/9f/XyEK7s+9+Gf+//9/JToszaJAUCwBA1NMBwOAHIMVAAcWQqAhD0hwNCtIcTw8DoIg8B+PYih6B+d4emIJKWIgBtOolEwXBDCcXwMC//B4/fAfCSkkZ5B0CixFFDGCEDwLAvJsv4UQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAgiAyH4IgqBqH43hrD+u4emIJuiYIhvCiHYGhICQDAFHExQvBtF0dQsE1BcXgKS+54//A//JY3yUgaAqCQuCX4ssj0D1BmEsHYIQMAbA8CAkMQQBpOEYQEB6NotABb8G6JxfFVB8NRAGQuiyeTL+l0XYPw5hgERG8VQ8A5FgGAKOIiheDaLo7gYJqD4uAkDwCGvUoDGg6CCT8/XgrHzN2tcKoaydnOITL+l4cRWipA1A4ThzFkrw1iPBZJUHwgAYBjDOOQNJYaxvEnLIXhrFfCySE74BA"
checkStep "CSDiBIASA4AgWCqDAASFoDhbC+QwqBJB8mwnDvAUWZnhJA+CQ9Aad0QoYgNAeB4bhDINGyEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEAY1g4A2Y4chpC43hhEpIGCYBgOFwQKe/oZReiFCBJiM4rg4ByREFoEwTgeAmAYHgvAQRA1DcdwVk1BDBiBYDgXAgkBOK4viUH+A4AhpCIHgXKSQgJDRISZ0QYahSHOXsO48QQiIDiHIvA4YBgFMepQGJBRM+T+w+EdQmW8LRpDnL0QJexUgaA+AALYkgQHMBRougwESy0KJ8Q6tzFtQqbktYlhpCeXANAExAyBYBjXKaoEvYBXZldGTBqB4DAO44AF7UyX0aI9WLkYHPAGwxwg/d9uLfdxaeENHDD+31/u83Fr5R0O//1HW9f/dpcBi1XCAHA0SQdADCAAnFkKQHC3I0iwNBfIAxBkEwKBvJc6wLAnLUWBe/oZxegFCRGEwI+QJgnA9AMBwOAfBEOAyHoegfH06AAgBR/fyrsW5dyDh7ZnHCS4rg4ByLo+hAGyg5gjDUug5ABHs8/Hg//B8JIRSmlHQLIGXUMYIQMAbA8CwbCxNsvgjCM14UwaFBMiPkJYVQpgjDXCKAkBQAADAEBwZAXAUBQIAwqBxBsxw5CTF8uAqGovjhEEPQVD/cUIgMcWr5f0ngyA7WSCMEwLALAg/KGSx7HmIpZxegAKLECSEZQ8g4JlAeC0DwEA7A8FAOCoagvLGSQ6C/EU/QGMVNMZyBCFCIDn1a+H9JoMwulhAxAsBwLAwRB/V8BgcASQsfQpDnLs7JLx5hgERG8VQ8A5FAHLgGAKOA5AsgxLFBR2tMt4XiBHlBmCUDAWwoD2kgpF/SQVDPnU6bSQUNFCoRh5NujNJoMQdjsFrMcgwUBvLgGAKOIiheDaLA5AsgxLF6gJjEougwEaW8/XgdLnCqmc3pDy0ifJGcUGYKQNAYBjDOOQNJYaxvEnLIXhrFfCySE74BA"
checkStep "DSDYBIASA4AgmQW/AASFoDhbCysYKoEJW8xqBfO2ZYCQjhMBrCKFcc4SQBgMAGAICgzAuAoCgQA0EwqBTFSZYCgvAQRA1DcdwVk1BDBiBYDgXAgjC2gJIisXsMwnCn9yJoOg7CUXQSm+EhHqbktYlhDEmKgJDexJX2OjUGpIid8AYgz/f9hV/3fhKXgY9fvvRl77/PXKt0XB79+m9/v/fg7cENWfJAcAQTIrfAApC8AycUZWMFUiEY1gFA6UIdAFRMIgoFSmQiiqJ1JEwI+wSjSA9AsDQ4AYDGHZ0mJ6wDhsFrMMV4UQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAANBgjAKu4oirI8To8xulkADBsBwCAAAgBSHXupEQZbSviQJ9IWIkOo7QLh0DqDYQgOGeQ41irFVTCpkYYKQNAfAUFQaFnOIBh0BaOp6h6ATC+NUC4JQPATAsDwXAoIg8BOCoegfHuO4KCoNkiOMdRoQ1RBdHcpRYjbAtESPU+Y3yui6H1NWZ4AhpCeX4emIJQDAFHExQvBtFM4AYdEJK8MSPEXa+/HQPiuDtESPEawggyATBqB4DgqAgRKyM4SD7SwkpbAxRqvoQgIEeGpHC5Kct4GA8/XgjL3UCboS0NgWCpHCNoOA/EKfsbZIQMAbA8CA2gJIisXQtLPviOErMy4ul6GZLcgwUBvLYygXcie54j1Q+PSoBRIMIQ6C/EURyPHA9G0xgOdyIhmF//BoaydnOIVBLdMFoGwTiPB7WOFE74BA"
checkStep "FiGNguBj33X99vx/rLhMxXPeff13/m//uEyEf97/9vrf+f/4D09KDv/3/u+7/9rQ0bGo9+//76n/3vCRpfmw7//vr/+f/KM8uZQSAIIgAAOAYAgIAOD4CgKACBA0EwqBxBAOCo4ijKCDoeg+O60IFDpg0vRfIXzseRbFzAsEQeDeQ4UlETOM4DgxA+eYZiABic4+h//A8/PgoA9MSCMfYNRgDHCsNwCAiWYYgOByRYGQUAtCsEglOWz4riqACEcY5eQJgnA9AMBwOAfB4IgwAqHYOgZAcsogw7BBDcIw2AIahhBKxgqO6DkioTguAmBEForQtBtCsEQsA6DoDglOqMZNjaKKOpXjvK+AoKguAyjYOgxACE48hHB4HiDD+Z4MG6PYkC//F4//A+/Tw//CiC8e4wSBh+EPAAQCABBEAwBADAEBwZAXAUBQwDfAMGw3DLTEIwjAIahuLAezofjPKTCOK0J4QWtvuAjD2JUbwSAQfAdOQ1CZG8RxUHFfuBMEpMQSh2DbJ0FwMAC3MUYcA"
checkStep "HiGNgeAj33X99v5/nLhMxXLBggACA4AgBAiA4MgLAqAIEAQTArGEHwUBvLAOCo4ijKCDoeg+O60IFDpg0vRfIrX0WxMA+J4BhTVSM5wgEF+AYMgvHWmIQgIHuf8/HgoA9MSCMfYNRgDBDcIw2ALAoPgOAW6YNjvKqCoLgFCkZw6l8ERBSRUC4JQPATAsDwXAKC4IgwAqHYOgZAwwgVKFEyJsOQwAHCsNAOWoEDoPgiOSdIU29gxJtH2SoLgZAFEqbsywBCTFoPgOAW6YNjvK+AoLAnYalEvIFxDAAkAQQABAcAQEAXAUBQIABP8BQVAjB89QgAPCgjFSCB0GS/GfUuBcUYcSSh2D6CYGgeJEuZow4gsFrMcgw7CoTg+A8TwZoPBDHSK0eQXAzAQ0Chbct4TQbixB"
checkStep "IiGNguAj33X99vx/rLhMxXPeff13/m//uEyEftEACCIAgDAGAICgzAuAoCgQAANBsaQcAgjAKu4oiwAqHovjONSxQKI9b0Hy1MrX0WxMALB4BhTVSM5wgEF+AYMgvHWmIQgIHuf4/PA//DIKQPjkAzHWTE4whAbDsAgoFGGoTgcEmBEFQrALBYpj1M+qoKgABHWuHUC4JQPATAsDwXAOCIMg6BmDYGAHLKI8eQwAHCsNgkBiWYYA0HQ/moEHF6EoLgZARB0KwSA6DoDglOWz4riPA6CwJmWJxL6T8AAAJAEEQAAHAMAQEAnBcBQFABP8BwYAfPsMRgAPCgoF6uA4Nj+N+oMJ4oQngDZ1+6CMOYnQtBLBA9B05AVLkZwHFTdU85GwQkyAJFaPslQXAzAIczQhxB"
checkStep "KiGOguBt53//9+/dXvIswe3mf//37/3faBvLyUb+9/ff/f34EQLs3t53//99/9nTAtwe3mf//3//39BTvpCWb+9/f//f/pF8uITCCIAgBAiA4MgLAqAIEA4PgfA+XYmg/GaOYFhFFWkYOgZAMMwPBzDUgR2EZG0vwGFpeUUC7DELQ3AnKMqyHMFoM/xQGNKMBwOAdJkSw3AKi4/PA//Dg//C8/fA//J4/fBbBuHUDJBQKAHA0CAWNYBgEMEtwwAdCkjwMgGEaFYJAzF0H4eguAmDYGgFCQ3hHEVB2C0goEwTATAsDwXASGIahhBMXA9B0vRpqoEHF6EoLgZANI0KwSAmLoPQfCdBMHwMAO5IMiUPojxHgoA/CiX8AAABBEAwAAVAUaQHBpEA/B8Dw/CzE83wKCLSMDAaC40xvhnA9AMBwjCfDgQLsWY/QZgKEZJuFkAIFgDAgmASHgGAKOodRZgaAqC40xvhSAPB6BYCgdAg5C8mR+LdDuF0JwMA9SA9G81iQLmMufIISFicHzLyS0VYngWBWCIWAYugxJCO5MlaAAhWMrkDC9F2Ps7JXTFicH6GIohtLg6L9W+Z8bYgxngkCtH2SYOgZAoBgiD6NotA+ho70tgsEjFqB4DA9LsRRRJ0Nw8HHfUOL6w+hBGDFeAA"
checkStep "LSDSBoAj33Tx+v/5zhhMR3v+/PF7f/nPIB7twiEAOAAA6QoFhMLmCC9MUJToEps8jSRBmL4AyLi8ElA6BYCAJocApxgDEeXY+BIMg5CWJoTgiFGw4jiTESJQYC/HUz6NSrkkCtH2SYGQjhgAZCWFUK44wlgCAZAEAwAARAcGwFAVAECwfBQTArGEHwUBvLIMg5CWAoTh+ARJ0FwcAzAsQw/KoBgiDiYo7giNiloDiUOsSx1C/oQHBRF0diDCSGouA+/DwcmeGLAkEwpCZMIogcK//D4NyJlQKJGmCUDQVApV6pUC4JQPA7A8FAOWopGMXApOEKTpqoEHFGn0eYLhuAmBUQouR2CHIMVg5C6DkiQXAzBMDAbVWpUQIexDgAccc4/Ov/zXRFRj1XCAHAAAnFkKQHC3I0iwNBZWMFEWNIOg5H+c40h3FQnAFL8R5TQSh2D2XMh4JQPATAsDwXAhDgjCSQZfhgIjFqbktwBCTF8uw8DQYAzFsSwbCdCUsQADpO8pzAGfUwJCpEoug/DmYom1/fAGY8JIRSSh2DbJsvYCRQgMBrCKFcc4SQBgMACAYAgIAOD4CgKA+LAaCY1gpCAAAGIdc5mS/oRPhUCl0jIxQ6gOGTBqBItiwNOd4jyNgAK5ISK0eYLhuAmDYGgFC0AQxGxS4axriEDqCItSbiSAPB6BYCgdAwxCBR0UT2LJPciAEGwcBSdIUmFYoBgiDDHqB4DgOHGwwah+CTCGnkUo9wWCdBMDQvEoBgiD6gIljlQlBmCUDwHghC1NyW4AhpCeXACDYug+ASdgGAKOoYjoCDHqB4DgOHGwQuCbXsCyHORFGOcLIpQ7htEmDYGAaAIiBnekDRyDnIUN6VxEipAqCQuCbUcfCnIEtwkhXFfCuB0m4BA"
checkStep "NSDyAYAj33X9dP49WkhMR/KBgDAAgOEaRYcB0zwhJVyEKxPKbDo6gFEvIyTUCoHgJAUEw/BhBcA5FhgB2GQyA/HswxBkXEaFIWgiFgBMy14MEdD8EyHCphej0KJpQ7htEmB0YIIQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhA8XA0EwqBxBEKRKL/oAOqIMg6B67oTjUM0vRfIXz0WxMALB4BhTVSM5wgEF+AYfguBg//AskpMzug3AKE4+RRioA9MSCMfYNRgDbDsAQCGiWYYgOByRYGQUAtCsEg+A6AgHEVB+R8i4eQJgnA9A8FgiACDoegZArDEMw2ASGA9B0vJKxRhOB6CYGw6AtCsEg+A6AoLQ8i+EPACwxxh/7c/veIVENWfJAcAAAcWQqAdIcjQLC3EMuw4HY1g4Amf4zhTHCaARLkMRynXF7EqNIWgiFfCeC0DwEA7A8FQ4AIMg9FmDAJKYlW0hEL1JqNYJwYh5DBOEMwhAbDsSAEtwRBtfIRhkPCi8qoORXhdC1G0KwSAxCUsAMORqDf6MgRuGnh4lHdDEYxHC3jkGy/fA+EMwIRSSh2DbJsvYsQQgMBrCKFcc4SQBgMACAICgzAqAAWNIUiUWEGwMAoBgiDaXYwRZgpA1AUFQal2E2GYBAdCMDAaAo4g2FGcUGYKQNAVBkWpNhWBiFAm2REu+CBUyRkUYLhZA8gQiJHGkoYgR8kSAPB6BYCgdAgzGCDYOgZAgjCQDAtF8zwJINp0BK6gqAAAkO6mS2oRNZPG20AJPTHnoatZqQk7YeRbiWKJW6KsTo2gWBWCYIEaAo4g7HjFqB4DAZG0vwhBJKsPQ3AYyAZ9iOUmZXwbgVADFmPsmIwhgBOEYbAEtQJGr3AezoqjPK6GQDAdHELZFgPA6cYAztgOBJFaPslQXAzA0LBaLoDiUO3CmCUDQVAQ5Jh6UkStyxBVIydMvoNRXhaDaFIWAYciUHq4JEmqd2HobANA0dQskVAIwisTSD13YgxngkCtH2SoLgZAQvBtF0BRKH+hkl4WwUgaA+AQmB9LcYQiC2HobgfIwkBtb+MsL4NwKgBGDFeAA"
checkStep "RiGVAfAj33Tx+v/5/hhMR3LIgAAGAICgzAuAoCgQAgfA+bo5g5BKwQSAnKsigzRmBsF47gJA+C4RhpCeXQfAdAc6ROEJPMHAHb8pQZiYE5E2CcSJBQKAHA0CA0EwqBxBMVw7CmLoPQKCdBMHwMALE8vCaAo4gIG6OoYjYJ6gIlDrUctwPKEVwQGdn0UiDCqLg//AMnpnxCAZMiRcSJkSihpA1AUFQaleKlAeC0DwOAfB4YhxJ6CYGQBBHIMVg5C6DkiQXAzBMDAbVWpUQIexDABazv/f/7/zHuETpmvN///9v/P/4SMlaeBBEAwAARAcGwFAVAECw9CRFciA8HwPA/LMTwfDNHMPQBGZToPgOAyKYXjqMGyoRhaKKOJ/GZLMHwBCrF8dwAKHfMHyvQMBwXA5KcmwBL//B4/fAlBuBsfY4QCgUAOAw4EdBMDAaAo4gOIS5YJUZgpA1A8BYogDEmK4dB9BQDAFHGOUDgVQ+wNc4Tg5AmBQDAVjeV4DwQhHA"
checkStep "WyBwBoBKOOU9v+70fKw7GM1mf/+/6/+NRBmSpfb+97/r/7/GFYKl+t53//v+vfLYQ/io1mf///6/+PiBmSpfb+9//7/77GGYKl+qQYfguBAg/DmY4hAlFkkw3BDoEwg2FKX4Lg8Ccix4CjfulEeY0gDAaB4sgUB6Q4GhWEuJAiDIJgTFyYYlg3E+WIuh1LoTg9F1K8VQ8A5FEwQOCtVYQlmTg//AsgoAxHkhGOGUr4WySjSAPB6BYCgvAc1RnAxNsvoWhvCyLIgBnYMuw4HphulEeIIQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhA8XA+D4HgyCSSYUh/FmJ4vhmDiHIvApF0BQWB7aUlx0BVHMWiNCK8oFkORcqwoKfwM/xEA7A8NgnQ8Qx//A+/LQrBeoIOk//D8/nAWNpE1//CaN8R4eQNkEApAcAQLAoJgVDSCIjBBFkuQnAtDcM4egvCiHIHBpF0BQ7AKLJOjORBSiS0goEwTA7A8FAk6w8EbXWHceIIRkBfFEPQeBCDIjg0CNI0OwxAeBR+AKLpglqGhHiSwxGFoiSQZJ5SU14ew/EFCEhgCP6ExxmoE1KKS8AYAFHHq+X/d67QhyK9Tz7v6f37vvDFap0/9POVu2fneYQzXoMVIsPQ3AAw/BTM8QA+OYAlLTwkBAwKslMPg+j89pYwKiCEDN0OQWB7akyxmkPDNTie8UItx2iEApAcAQLAnFkKQHC3I0iwNBQcAJBcqQGDrE8mw3CxNseBEUwAHBYGYEkIygvCiHIvgAGyRotCgBVqx8/HgFEXBrMuR4VxnglGlAeC0DwOAhDggCG4IAzAjgERG8VQeBaORYAZE8m4zgjBTIeVEEITwqgSBHHuEUAIDgAAGAICgzAuAoCgQA+LA/B8DQZBJJMqw/CzE83QzBiHIvg0C6AIrgdNqyY6gqDGLZjAoJgTFyYQbFpDM4BWRpFk4M//D43wKggFfHKB8EoHgJA+GcLolRCgUAOAoFAEHQiBPJVFg0CqOodwegWGPB6BYCgdA+CACKIdhUHuDZeitLgwAofj8XKVBNAUcQEDuOJBkBHufg1C//F4zwon/KTBqBoKQLjjCdCKQ8BZohNCOGoXivTcJSEiJEPJOPEkIygvCiHIvAjTkWgGAil8qQVgWG2I4YA0AQxBdHELhzEGcUGYFwUgaA8DxlIRImQ8J4BA"
checkStep "aiGNguAj33X9vvp/rLhoxXPeff1/+m/PvEiGftEACCIAgDAGAICgzAuAoCgQAANBsaQcATF8uA4IgiLOqIMg6B67oTjUMkCS/G9hseRbFxDk3gOAC8YckXXGoo1jOLqBYMgABeE4/PA//DIKQPjkAzHWTE4whAbDsAgOAW6YNjmS+qIPiHBClIlFCKEP4HRfmUElAeC0DwEA7A8FgjAqHA9GclpgwUgaAGDYZiABicMsQwAHCsNAkMQQBpLk6gOA61VQ4ew5hgERG8VQ8A5FgSMAuo5YUfigHrHC58Vp+gPAeEIyRtk6GrMcgwUB6AYpDfV8BQxDWG8jInQUgUEPAAQCABBEAwBADAEBwZAXAUBQwDfAUFwYAfP8IAkWhpDSHUGolRJgnA9AMBAqH4+BSX8VY4w4g5DrJEMAkuw3E0HQvEnCdmQZC7eEq6WzwhyAnHCSEZwXBxDIjgPLDFGHA"
checkStep "biGNg+Aj33X9vvx/nLhoxXPeff1/+m+/uEiGf9499V/7b+/GaIas+SAIIgAAOAYAgIAOD4CgKACBA0EwqBxBAOCo4ijKCDoeg+O60IFDpg0vRfIXzseRbFxDk3gOAC8YckXXGoo1jOLqBYMgABeEwUj//A4/fA//FIKQPjkAzHWTE4w2ALAQQBpLgOA6E6Wp3PmIpGwhl7BBUWIEZwXBxDkjgITGFK0naACEcYJKQJgnA9AMBwOAfB4Ig6BQvBXZKIMFoGgxAWmIQgIHDLEMwhAbDAJDEUQ6CpOoDgedFEuHceIIRkB5FAgeDOGxZCNUclpggKHOfIvBHEUXQ0l+E8DR/pUEYNCTNuHMBZ5izNtGCese4qRInvK1HmCUDwHAVBEIwjAROYNStkDLPAAQCABBEAwBADAEBwZAXAE8wHAVBMGw3DPCApVY6g0BlBaZUC4JQPATAApL8NBnJEqSNlVADHKDceIIRkBfFEPgMC+sMUYcA"
checkStep "ciGNguAj33X9vvp/rLhoxXPeff1/+m/PvEiGftEACCIAgDAGAICgzAuAoCgQAANBsaQcATF8uA4IgiLOqIMg6B67oTjUMkCS/G9hseRbFxDoDgAPGH51lBKuvo1jOLqBYMgABeE4/PA//DIKQPjkAzHWTE4whAbDoDglOWz4riPAeEQQBjRkjQ8goA1SSRUC4JQPA7A8FAKC4Ig6BAEsxVm1B/VmCUDwYALTEIQkjhFBJiMIvAdAE4xrLdWUDwYABCGWkTY+waCBDcIw2AQyABFkuQqD6AYyz6g7BnHCSEZwXBxDkXAKxA4imjR9JCeseIkzXl6D+A4RgIH1SqbsywBCTFoDglO8VxHAFPYZwPicCRBSR8AAAJAEEQAAHAMAQEAnBcBQFABP8BQVAjB89wjAwqBpVYqgPLWIoCkyGvKaZUC4JQPATAABFkuw3E0HQvEnCdmwuHhqGYMcoMw5hgERG8VQ8AyI4zyQhxB"
checkStep "diGNg+Aj33X9vvx/nLhoxXPeff1/+m+/uEiGf9499V/7b+/JaIas+SAIIgAAOAYAgIAOD4CgKACBA0EwqBxBAOCo4ijKCDoeg+O60IFDpg0vRfIXzseRbFxDoDgAPGH51lBKuvo1jOLqBYMgABeEwUj//A4/fA//FIKQPjkAzHWTE4QwAbDsAABFkuA6AoToble/YikaAHWuHEQZhQkBfFEPQOCGFK0n+VCl4HVeioAlAeC0DwOAfBgiAOCoeAABbclZdwflpA1AMGwyEBCE5YYRQiIDyLQHABe86SnF1AMGQgghF5EmPsmQwAHCsNAkMQQBpLk6gOAm8sO4ew5hgERGkXAwxIOIougoL9J4zk7ouMKPa4hoEBPWPEy5rS9BfAUFQgAPCE5g1I1SOs8AAAJAEEQAAHAMAQEAnBcBQwDfAUFwYAfP8IAkWhpDSHUGolRJgnA9AMBAkuw3EcmQoK1UWBMcoMw5hgERG8VQ8AyI4zyQhxB"
checkStep "eCOYlBAyEIAgSXGAICgzA2A4CgKAuTorhmGOdpplmQwCAHFyJ8owUBvL8dAJL2pky4CiDAaBwCg4FrDIY9f39/v/fABZENW/1/fV5++9zLSL9FyW//Vl77/PXKt0XIb9/39/v/fgBZENWflusBwLA3J01QTDnu00STIrfAAgBHAgaLxPWakYobyViHFZLWZ4AhvDGQZmkJDfGie8UItx2iRDJASBIVAsaw0JhD4Ij2MRHeIktYlhpCgFAKT5Szpg/DtECNoOgBB+QQ0CSUUNpOhAGxHWFUK44wlgCAZAEAwAARAcGwFAVAECA/B8Dw/Cw3PKGJIisXIzQdgdL3A6m8oouR2CHIMVw7CfHYWg3OO+A/EuWklY3yTiTBpAcAQLAY1gpTCiI7FU7yzroDxKjMubpuR2CHIMVw7CoBgiDiYYwBYZAHJMux6IOMIRhnR6h4ToaXeVJsB//D4/vARH6R0dolQ6hQDqDYQgOGYBgfOMLQbhnEnC2tMmYKQNAfAUFAsMwIFZGckQtLvqoUB7SwkpbAxRqvoQgIEeGpHC5Kct4GA7uE2wJsbAg//A8/fgjL3UCboS0NgTBtESPEaQdADCQ6C/E8zx/oPB7W2PE74BA"
checkStep "fCOwRDCMIO6xff++zHgox63m/73/7/7vwgPLiWb+vf///v/CD+sIaj334x/vv/rKhoxXPefjH//+/vUGiGr/5fv+8v/7/4K90BTn/96z/+//jr0THM9+/rH/7/7/xgPLimzD+KYah4BqQo0h9B6GAACYoYgaPeIYchxPWQ42CsowiEfHMgylJzDkNhyF6OIWCGcwkBNMwdBzI4Zi//AEjI8QzkoHPFSbstY0QCgUAOA4sgOEtQyEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEA8HwPA/LMTwfDNHMPQ2E+ko+jRVS7ZFhFFWkobkclSKJqk6YUHwgARE8ow3AZaEZz3IBc8/Pg//CEjInQCgUAOAoFAUNQ9A/O8dR9DZwMkwMCREgGAKOIihuDilYljhTqD4uANBEHgUM4//A//JYOzEmkAKC4ZRDhpA1A8BglBq/kTQdADCcXg6Cq/YXZDhaJDBiBYDgXAQDAFHExQ3BxS0QxgDrcMcSdABGcXwMC4hiNTOvxCAnfmdEjoJUAHrfUWhFACf0QgfG2pQdBFUIAl//F8/3g3DIAluSy08//gYENEyxMFoGgPAtQid8AAATLUhQpD7D0NAAUMQtHPEMuwCC3WgFF+OYAlLTYwBTG+M8UItx2iEApAcAQLApC0hwNBIogBOAvwk3xwN7RfSc0J1x1j5GiIIb4jhzDRGkXQADKVIcwpgpBZCWFUK44wlgCAZAMAQEAnBECgZB2sYljuWqDYQAgfASpw5NiBJyg4BfCCMsJ5T26ndBvBmEsCYrQsjHA"
checkStep "iCOwRTBMIO6xff++LIgox63m/73/7/77wQPNiWb+vf/v/v/ND+sIat5/+9///+OM0Tjo1m/73///7fzgPLimzD+KYah4BqQo0h9B6GAACYoYgaPeIYchxPWQ42CsowiEfHMgylJzDkNhyF6OIWCGcwkBNMwdBem44l//AEjI8QzkoHPFSbstY0QCgUAOA4sgOEtQyEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEA8HwPA/LMTwfDNHMPQ2E+ko+jRVS7ZFhFFWkobkclSKJqk6YUHwgAPK8NQmGR28NSAH+/Hw/fB8/fg//EEjInQCgUAOAQGBP7UDoFSUgYHPAEQxRx2v2/9XMRz3At3/db/qPserGNfFyMtQFClOsPQ3AAQxA1e8Qw4CjfsgwtFYRhvDGQ5yEGcwkhPDPFSbstIBQKAHA0CwZBpC0hwNCtIcTAkMQQB/HMxwAHBY4uAlKEHwnEZMI1h7QIW1/fAeMs04KhwBnCWrceIIRkB5FEwgSFCHcKYaQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAoXgZB2sIpkelW5orl+oqCoOgBBA+BYmgqBaO47ihESpYxkcJqaw5N5xoZBIZgjC//D48QQiIDiH8JYJzmkPZrf2F8GYSwKgtCxOeAA"
checkStep "jSGiBoEt5/2/3vv/KM0TjM1m/b/f/++fzQPNyUb+v9/97/vED90ITt5/2/3v//7M0TjM1m/737/XgnOAftwSb+vffv/vvCD90Iat5/+99+/+3M0Tjo1m/733//7rwQPNiWb+vff//v/ND90Iat5/+9/+/+SM0Tjo1m/73/7/7vzQPNiWb+vf///vvED90Iat5/+9///+7M0Tjo1m/7/C+evnOAftQWb+v//977vCD90ITt5/+/3vv/3M0TjM1m/7/f/+/LxQPNyUb+v//97//OD90ITyEIAgBAiA4MgLAqAolg6AGEA8HwPA/LMTwfDNHgjAuiAAgKUtU+0MnJSTwieFTY+t0NZew3hkAKC4RhnFKLISSOh3XffGCEDwGAvAsowiEIHgFMep4GijUSQAOW47gBUuMhFLi6I7lfluf5PKhJMq4/fDXQ2qcwpCRuj5F2HIohOdsAQnCOKo1VIhvDeUwOFG4YegMNhHug0aYaxvElOcuAcsw3BDocZyYFHGMBziF3vkfhCKemosgkEGVA+/TwIuVfNhC4Y9jyKyeFS49QFicHzLsPQ3ABNgNTOvxCAhP4ogNY5E+O4RBBVIZi5BayEj49Q+imQBcs+RZFWAI8BHFsBLnw3BPK8Ix3AmFIoCJTUVw8AFYkNx2DNZw/fA+/Hg//C8/fgQCvHogCtfePMPQZBJJMqgnJKv44FZaw//C+/bg//H8/HB+/nw/fF8/fh//MESgqC2eoJD7U4/vD//fw/fI+/HRIhcCJASB4AgWAQ9A/OcdwVEDJQnGpY4nQfioAJBUEwzi1BDBiBYDgXAQxBdM8gAWw4lCNLYBgOFRJYnSvncMdQmW8Lx5CNUiCMFoGgPAqCgcAep4IliHSQA5SU1QBp+E7CeDoQgIE0fIcRDhpFKd4cBkLRVD0sgFACfsOggKxLaMsJRZFFk6TsL4NgCBsZSzIZiouQtk8EW/osCLAE+QnCaWElYdAzCyx0YI2xDAEO/71HW9f/9n0sPY68v3+v7Dr3fSz+Atz/f9hV/3fBKN7DmO//t/7+w6Fo0sPQ79vXfY1/93tSW/Bl3/e7/uPse3KZ9Hie//1HW9f/lrk1fQ59/3+v7DrXuSW/hIZCEAwAARAcGwFAVA0SQdADCA/B8Dw/CzEIHgEE7HcuA/EkJSjidLlPKDkCwBAtAwRAVDcFxQC+JU+Y3yQAbA8CAaAo4gIG6Y4BBkDwCGvUcDxRKO4YsnDUWUKjEVAZfgmFSXoikMN0EwPD7U4/PA//Fw/fC+/bQfjHG3d6gMt4XiBHlBmCUDwHAVBIHgEE7HU6w5CGG4ngwNOMYEkEFYfA6GoXgZB+aIoiFTOvBpUkLh8Y0sg//B8/fA//L4//BLZ2ksL4Nw0gPZrfeYMJo8RsjHA"
checkStep "yyCmIdArf06Dr9P/qHhoR3rAgBJCA4khhHg+PKL4ak/F+bAaCIJgMGWR49iENsvxxABNAbzwAo1HHR+YEcpZTdIjXMchVTBSCP0NJSwrg3KKnIbARUkwwlCXI+RY8ihLUoxpkAJuUY/hLEY3TTmfEbBSAkCwBAtAA9C0EQpCxBkEQGDILjFPAAYQU2j8KbT2VMuoOxehgLtca28sxwF7OMDS9D7fKjUh4dyDhSJnTMHRdEvXEAR3ABNAZdERR9DJa84hbVsNzmG0OAaAo4gIGaXQGJdX8/Hg7OpymCUDwHAVB05wAIKf5ClOZKEEu4jx6jjIjLCu0s5ZTdI7OcpwFCGGIRTOhfERCeF8WR5E3BkNAyyYxj8P2OJoBJMo9jRRbBa5Y8ihLmBBqYJ8T4h1H9POiY4j9PlRKlcOxcEioIhhLFuQ8jw4FDXoQjTJBScpw+DXIwqn2GvHiX8Aog379pZ//79GVZ9Vwev/nm9vv3TUl9WB79+fa2//evRVWfFs37/7/+9/fXM1QOrfff4eX93pXh0nNQTBADSEAQzGnMM8w4FDXA9f8HQZBjKcNy/CVl83ASCYFhFJ2d4YQklIBvVUOx3ACUoQjVEOlEfwlC7PchgDDsPQ3AzCwmIe/8b47zKCtDcMQWhZFbF+TkAIFgDAaBA6FY3hLFuQgRLO8Yq0fizJqj49yWhIBvCeroci7AyGAjWklxhHLek/RpIbncVyMITl0NQQDmF4nhdKeoIOEACUIjg5EGAp5i7N8/ng9DPGuCWZcjQVwSH7P+EEN4GQpkzJmjoOCIQhCNSg4UiPSqYxwA7q8u7hR8h1H9POi4Sh9HuQAhBkRQJImX4BBfNeasVo9RBiPIaHYjgjBQDAFHExwDCtL0QxgDyHoaAwrHi9YfjFLazQQh//A4/fA//FI4VvhKE5OmXobggGW5ENo9xUgaA+AoKADD0vwhBjgkog9B6GYWgvGe9QKF17kqSILBLRECVDUP4//ARWKR8yYrwfiHA"
checkStep "ziFmwsAMoP7zXf+vfMEoR3zg+sPf95/PyQgGdvIBGkoci7AOZY4BIUhwBSfYihhLW2APS8NQZBjKY7krSmKBtF0uAIoBzJUVQWB1ZsrRgUVZkL02DdQkyRjHbSEMw/fA+/HwtkmJRPeKk2YbxohFIZNS3kAIFgDAaBIOhbEaRQYAuVljZ5hgB2GIEC7PchQfgXE9eKAkBQAADAg+Pek4bgrRmJ4vBIQBlcc/wwLbk2CkVY+waiAHCG4QARUkwwlCXI+RY8ihLcKRHANKY7xHjtABSSAkCwBAtAIQhwAqHY/hLEwolqAzRiX8iQwAbDgDPy/AqYZAUei1H9POiY/hLEG+8ioUy5EzRIiiEGuU4CxPCLb4Ui+A6A4Sh9H4BRVgfEvI698AIg3//7v+7/+XMnQc5FJwgEzHUOxdAnMM8QwAHCAhKEOQ6DTMECxKB7PchwwF4RiFF0WADO+Mk2YbxohEApAcAAOMIXECKIjQ8h2HRWqQMvQ3ABNIjgRHM24pxTisEFAyAIAgBAQ/HPSUWw1IrIsogIKSY4ShLExTMexwFOloDgaKmX80I+QCgUAOAoFAMaRWGbncVS3ABNgEGswx+HRhOF0ypZTdIDXssxMITlYWgfGwoj6M7P+EEN4GQpkzJmjoOCk1REFJMcpwFCyIY0h+Ay5w8CjNeaMrIeSzmnNGvY4ilNgEIOl4jkKWMMwuKv7eYEfY9R/jjIuUY/hLEQ7CNUM4YMxUgaA+AoKADD0vwhBjgkog9B6GYWgvGe9QGBLfkZC5Ssr0aE1rMH7/PAnC6L80YrwfiHA"
checkStep "3yCWIOAKAISgAAKn4OAo/j/A+B4bgrRmJo5AUEwiCIiAxKkOwVlTLGhoGhgInU6KsTYewgkKIOZosgRFWCIWAErQ6Evc0Yj+F/Iejk/o0iaEHSSAkCQLAwBBJDEmwSAxCgRLy/Y7krSQsCpDcATNo8F5PKtY4jRR3OKlcOxcEQsCpTkOwBM3c0YjrKqGKEDREkSR9OZhGWMFJfR+jSL9XU4QNiLIDS+iUBxJDtRgRLyyYxj8PKFZ7krSoTgIUKqYU0LiZQaFIWAIdC3PU2x8K1gYFlXRNEejUnJ/Rpl+LG+YU0tjSJnTMHBSmQsCvcePYEigI6rBuhYQqCpeeZAX4lhRlh2ApjisKtG6KsTwSAxCIWh0JSg4lDeQUF4HxLCFOUjAJL+1EI5CyDACePV++7vf9/YNYiv+92/7/9/++ITNEz+3f/u3/377hM1QM7f/97e//vvPyUDxsXBARCEAQ5E3BMMSHFXVA9f8Ix3AzEUVCKCYRhFJy3IiwtgBJVQUWwSAIQhYFWkosztg8H9XU4wIE1IoahKMMnQWB7aMz5pR0huKJASB4AgWAgKDSGougiAy3oxllAwoFHes4xVJF1g7HK7UiI/R/FFOUjwwnTBlSOnYOi6IkAxLH6N4rlDDDF2KowhRIqRQ1CVYoAieE3A2K0VZQyXkKIOZY4h2IwoFZZc4xiH5fUKy2JXlA6EIZiIUKqIuiRR2/I3FJKk8hCHGbIgk9NmFp5CREcE4/PAnCiOUnYGUXhdC1G0KwSAtcUuDkOh7HmXpGkZEdkqzk/o0S/Fji+TUK5ci5IqjAgAFiVYbmmUe6oEj5kendLI/Rpl+LKcYEiaECi0VprwOhaDaFYJgYBEoQsCpTkAxLHOMEPZrgCHGhoGBVL8oR7Q51UhREC+2g2GzIS2EdwHAVBIgktbRHEYwMCREQ/CxesiiVMkPwRAhB8/PgtCItg//C8/fg4D3CuBUiIZTXlHA"
checkStep "9iF4CNAiEohl7AmjoOieX2o53lHWg0NyaYBChBkRA3JG3EFogwtjCAZAEAwAA4RimDQRAjKEognLC+4U0HhsCvOCd4OhuGWRwRifE9DSAkCwBAtAIMgMC4Ox4moAFEud8AIg2Y/+mf/97nMhWYvFJQ5ENscHwcE1R07yiNb087yDLQ4ApbkiTWDCDAkuL/RpluC7EGKs8QTDhQ8mQNCmLoTg5EsEwYDVpo6xnhpBzKOFUAIDgAAGAA/A8Ix3AzE0cAUEQ+AlFkkwoCBKUNgnL2s5XkgPOFBLBMCxVBvEMLwKGfo82hpc//BY/wfiuKvvyK86oKSoD3JsIBkORNI2eI3nTcW3ldJGS+jSL9XUjYWRCgUAOAQgChBIrzQh/EQWH7XUa5PRXhdCMXQCE9BowhsTdVmVMU4BA"
checkStep "ADOwRDBG++N//9/nr20TrgNeVvH//++flEiGd/4V9e8/7f/KaIT09jX17x/v//bJhoR378g1H+K4Sh4BqQY/h9B6GAWe4mFmHIbiYZ0dQsEfiohh3KyG4uAemIyWMiwD3SeKMaIdjDAaBoBlzCSFIOhOEuRIVhWEuJQGBzFMOxNMvH1HwrAlTMjQEBhKEOAIFjzPKTxUIxVYsx/fA+nMU5/QLh0DhGUHwdBfI4ZSeiGCtQKAkBQAADAQVJ/NMPAfSyGkTYLQCAHA0CA0LQTAlKEHQ9DPeEcxhUPEUiTdEoBgiDiYo7gYJaoYwh6ACM4ugZEUXgNRwpn//B4/vA//HYOzEmFA+k0QYKQNAfAahEJ4VwbF3BkNAGt4wjhPtQKlcOxcEKo4ZioSqjRdADCEZ7WSMi3DPAAw6DXKUhw+D7D0NAs8wNLYRBYwhPRGOxLIvV+M8UItx2iRDpbSAkCwBANocWAKVIOAEUQ6C3hS2ceIyg4Be88JISwrAlTcHQ2AhKIjgRHM24pxTisEFAyAIAgBAQ/HVloXgmEmF4bgkSwmIOF1VJrwiiZExQ2KkAIFgDAaBA9C8QQdktCvCer4OgsBQWGHes4RpI7fggCG4AehJvzTiUHXPmbIigshPGOPEZQLHxyGOUK5ci6IMLwmFrc01CCKIdh7QJbOPEZwXBxDg6ByIQdB5d8m6TQ8krHzNMjQEBSpICxjhnMbFeAA"
checkStep "BzCwBIAKAIAg7FiKA+D4ak/FqK5vBABKUoxCArI0pgTJGWKYUIhdHuU4CBAgKUzDSC8pJR6i0eFpzCIlVYRx1j5G++ozlId2VYBQOhgFdTiE8K4tiyJyG4RCIQhCNWUIxjBQOlZGBYLjgaWG8x4j0woNQ6o4qy/k1H9POi4CBNW6p8LIBQKAHA0CA0LQpCxBcVRWFklRpIqFqxiGpUPwCAhP0pg1CxICPIiwwiHClSMHRdECUoQjFA6UQCEnSMsUwoQC7OcpwFCoBgIGaoYwxwipA1AUFg6ByIYBgwH2Lo0TOBBGER4wSkgXBvVUOxdAZDgRLO8I/jtTuKBK0ozhBQC/YGBYLjgaWG8x4j0woNQ6oIriDStGWf0/4IiLEG+c7oUy5EzRAFak4xuKnyYljhTu3pjy/EfAUFQnDDgMjAslRQNLD+Y8RaY0GIdUcVpA06j+HHRcpwFCoBgIGaoYwhlQqGRQFi98eochrK+2MsYKQNAfAUFgkWas8LonyDgAe/31HW7n/EYGRj1XBABAcvQUBnIA9f8Hw1I/LgeBaC49iAIyqwahHG9NeF8WR5ECUoQjFFSYIxjTJMjwBBJJMHKUzuFXKchgrClP+TkAIFgDAaBA9C0EwVFZVILDB2sSJawDBvXEAh1CPM6b8K4tiyJuDIbAMaRWGHes4RgNQnDDgEAkxIlIGHUnZ9xRE7fGOUK5ci5IqjACUoQjEGS8IBiTJ2V5UGHEsWwHJblUxyxHzhECyBNj6QhA4qiHpyahTQu3w/fAGLEJtLVnj3fj5CMc4ovxul1H9POi4ShLEcVwSIfA+TU+4BA"
checkStep "MzBwBIDrvK/+19P/yBJkV6v+q87X3/8/VAi2p77pytfd+zvxLl+aIvnK3+19P/KwY2nB9eq87Xn/8rAj5bmw7pyvfd/zvcQCZl+vvK3+15P/KwU6rh8+qc7X3/8LHkQWp/7ryHXd/z3dAITn1vvK/+1sNv3Bgod6++q87Xn/8LFkQWp/7ryvfd/zvcQCZl+qQYfguBg0H+PYihhLW2QZBJJYqEtL8JSeBJVYSjjNUiaJV4hbJjGS34AgWAaQJOhbCggCmnY7CkRA9qcuThNZBjXcUoTwHkhGOG47UtizDBJiM4rg4ByLQXOJQcKpWhLE8KzzQk0Lz4SqwDRBKAkBQAADAg+PKLIJhrRqK5vh8CwVB7XE5BK0geV2K5XlSVXQKHkwo/xREXIMjbLQzmnNGvY4CFacKJQiLFuQgTFTayJsFIBQKAHA0CAGtILjDPW8I/jSR+E5jG4qgzLSYYFDLc8fyoI7fo7ieI4Sh2B0LQTAlKEHQSAfSkxQqD3hsNzmG//B4/fAMLwXDBV86RqD3hUqz2M8/Xg//D4/vB//PY2BjNoOGvfMJVlUDAdJ1/fECosQ4ojMVSd4OE5DUNQUIBp4/PB//LY2B/MQUL//TIbUyioQK1ZbmNN8/Xh//LM748Qkh6Etca28spOkxLGuYZjZQmK5rg8CwWHCsYrkKWhHul0/4IihP2/woKfwoE1SqwD1KKlcOxcE1RgrCioY/iIPQhG0ryWJ/qUq6CS5gEG9POi4ShLE/Ia28sx4FDXABFMPx2FIjA6V5cnCbyCGv4oQngPIDN0Owxg+EnHCSEZwXBxDkXgCNOlEIxlCXIQOiiXRByJ8AIg33Hu3V/d6LJZ9nQUhw+AdDApP8fAA+EZ4E8CSSFAYF2SmyMvveA99JrQIk1HHRcpwyDDfczyuGDO+M0MJ6xTh0GbLGNsAJrR6mEApAcAQLAnFkKQcCdIcTAEUQAGzTgMCoXlzd2GKJjCbyCGD5oQngPIDNsRQvkBGnHCSEZwXBxDAJQcKx+IDgY60EiHDhQWfcExlCXIs8gMCtPinUAIDgAAGAA/B8DQZBXj83AcVQPE7XA6V5jktSqY5XlSV3aKHkwo/xRE7PESaFQzmnN1hMexwFCUoQjVEOlEfw+DXIoJRLjoBJASB4AgWAwoFZZc4xiH5fUKynIf0grCWxoHyKgnN1hMexwFLbMDyUJ+KIvgALGUJNkDbaOBCUoQjtO8RyWJdOAaCYshdK//B4DyQjfDPGSkUnZ9R/jjIG+Y/zEiJBlSOnYOi6Iw+FRe8BR7A+h4SkIETIeZ0s5ZjxLGuAzTsdR/DXKoJhVOqC0yYrw5hgEEoQhGJQcKJ+gLFuQQTCrcUFolxWhHA"
checkStep "QDOYpBACC4KgAAGAICgzAuAoCgkCCBoLg5AwPALEAa+42jQaeFaCj0Iee8R47QogzKhVUIxyCPKA9EUwh/T6scBZew9hKKtT88wSEnGgsHnZK+cSJKx6iNEeOY7A0LwqB+vYkkgZMZR1C5ZOpM+4BSYlDKmeoQComgLMauozSIhKKtTWtIJinHWiQhCjk6pYii6Jc5QUBOIoIAFfCCFhhCUSq9RIKxhlEu7/vv/+79HkUDp+8u///27v3/NSEtz67+//bv/+vTXjwofv7//v9+7/HeNCj+9u///37v3/NSEtz67+//fv/+vhXzgqPv7///9+7/HgNCj+9+v/fv/7dAr5IM27/7+/99u/dVLR0OrlUQXAzBAAsQAAo2S8jJI5ZSMEc4Kx3hQBhVOoIDilFeUIUhOEuR4zh6JUmQxA1eOFsO5pw6iNE7G8cwiBbHkKAuwoYhmPkdzHPzaGHk2oiS7EPPQhCbGlcaCRHCTUUP5xwqgSBHHuEUAIDQGCXBEAwAARAcGwFAVAECwfBwPALEACHp5jbPmwwzD6hIj1UlIRDH+OEK4syBFZQssA4IhAWiYxRGvtsGbFQih1WRbm2EMxkF1TEcAeC9XJqwwh1JrL2QsbwzBLGsdAsaAchhZNOX5elZaMRSempBtU+0URpdyqFJR88Q7NUogba+bRFmBGTQ25EMxkFTUUPRemHDnVCrcQRGETPUIBchRzHzacuSwEwnJZ2YSzej1Jfli+k8YoQFl2JrWkExzDLRAVM01RhCjkEBSDHBxs9ieJu94VIIzgGM6h4bFUEQBl//HMVJsxas7FbQSeIqgTEyZoQlaScQwaBllwzi//IEPZFwDjJERbm2EMxkFTUUPhHNaY4mm/WI5hcG6yoagcAizY1ELDkMwvCFUYsiKPYdz/fAaTMwgVKsux//A+/TA//F4//A+/Xw/fDeYwkGXdOmMVZ3SJiHD"
checkStep "RjGHIeA599bu/q/9nYw7iMJIgrACAYAgIAOD4CgKACBA+B4+gyCGV45hlIgeBSC4UhPJMNRKJOHJAlwUezIckqOmpoVEzAUPxQGJLcDUQNnekDhQDGE4MhFQ+r8/HgcCfE+OEK4sSYlDKKk4RBjSM6QfgPC6CYOgZAWIw1JZSFMTrj8E5EWXshY3gnD2OAGP4UB/PEpwcAzA2CIJinHWio9Gzx0oUQQJLEaQwEDCql8R4sSYlDKmeoQCchx/DNXg+A2EFSIARkCzBMDgjF9UegURZ1ikIWiwZL9Bg+TGdcmJCTUi7B6CYOgZA8wRmB6y8AJKgBBuLQhCjk6poeCWc4yRDiaJ5JE4/Pu+74v3fcWoMe3///+Pg/+/yZhy4dFEwVABAMAQEAnBcBQFAhA0SQdADCA/AcfwCI/V88A6F4UBTT4NjqOyYxpH5QeYMV57QogzKHUkBx0DLL8oAMKxoDW+ZTqkS6k6METkeSEQJuVSh2DbJMDAU5hrFebtCIxwarpNBTMZxEF1TEcgjAyB4MBFoYqh5XRDIHypgVAlQKDsuYDxuBPHsYw2BQvAnK8JRHHZsAfl80RKKfsGOURpdyqFJR88Q7NoPA/EcKzZIVNM1YFwulkCtHMHgvbqSCDDWpcMJcyDjpKnVCrcQRGETPUIB8VyTHorjCFyv8wIaz0GTWcSa4QFl2JrWkExzDLRATTc2SfAPX8pDKUI8jPKa4II2KgpNBTMZxEF1TsDSnDe0oqBxZ4YBaDJFkPK8/HgHG5V+DNORnAjSM6gxKq84jS4E4/fAHnKWmrR4HfUeSsbpMQSh2DbJ0FwcAzAANcEEz1L5X4kjHLTVWBEtZaTwETWMRR9Ee0oqBdZs4gJNO54qDJKkDhcAxTOFcMhHXG7UXhhBG4QlHrU0s6hBZlkDZqS4EucYjSbi4JMpxJHfnwhhBLDFOmwxCHF06iGMGsEOZoADDMwhKPWpoZ1DDyKJHyejwJc5wGl2EDFeMA"
checkStep "SDOYpBACC4KgAAGAICgzAuAoCgkCCBoLg5AwPALEAyDpXiQamwINilA3D+OEK4sSYFTPUIxjCgrOOA5Gn5LRYONUWorwOBLBELw8AoMzmk3NFJCJsuYDhnDWMY7AjHYYgfC2oQrA1EkEQLq7BFEiCY6hCJMMgKG1QiCoVglAiFwlDjkqh4ODHE8rg3NBSOkQ1A77uHESwg+/7N3/+5/pGRmo77/v3c/7v/naEZiu/u//++/3+2MSsoXz7/+/9t/t3omjwKvv/7/33+/ebjFZqn+/u/ff7/7NzWW/IMJF0FwcAAAWIAAUbJ+xEk8MJGCOcl47QogwKHUkBxjChK85AAsQaUTDkEK9I+x8h40QZhdC1G0Kw8AV2UsQOMNMU8TQG4MhcPq9cK4bx5jSSPFWXshY3gnDWMY7gUBwFG3E0Lx8lJEdF2JYJAo5jbcyxNWoFRGqnPuzI9igMSbwoJbL0MbcwjhMBrCKFcc4SQBgMAZIcFQAADAEBwZAXAUBQIA/FA/AsQwOOU1RvETYglAEsRCISUYX2xkeELgSQenZIy3BZQM9QhELL8oAIYl5LDRONUWorwOBtCsEQsAzDUZDEsRCISUYX2xkeELgGW98xdGpXEkxPG97oahEDWQqHn5KK+oCDkHx5DnNkDw/fA+/HQzj9GdGGisuYDxuBPHsYw2BQvAjHwFG+xZCnLbMRSemHDtUSjUbQrALBMECc8TOuxCZoGW98xdGpXEkh9MGNJai8MdGKRcWJsyBFZQM9QhEQyAXY0Lx3JzX8AziM5Rc+gnFCHCi/8VK6zzn6KnCyu0VYnQtBtCsEQsAw/DPcc5wIJBzc8T3O/78N05K6yYxB+VogiqFCAp4jKMm94TK5R+/LQWi4DnCGLkhaY1zH3ZkeRQGwJHPmk6xmGVa8iRAPlDpHGLDUTQRAFUU5xjL6yw//B+/TwQhTB8swRA5hUayUKBsEsh//F0moER8hhIPYyikHRlD5N4gg1CaYgzGmrIAEBIGH8YIcyKgmH"
checkStep "ZDOYpBACCIAgBAiA4MgLAqAIpgQA6CYOAsQwOOQyL5e0ZRfRxD/IMfYNRgDBDsNAYBgSMmvcP4RRdjsFrMcgwUBfHiwsuYDhFD2OQeIlmwWlDDRBKIIYgDB2GAKxY+CHECkcPouR2iVGOQYqANBSZEhRg99//9+u/dVLR0M73/3/v3+/ezsl1PDSSBdBMHAAYhAIPk0Z06QrHhKEOQZi1JFDmPsmwhAAQtl4H5ZWakYI4wViQBPKyWsywBCTF8dwkhTBPFWXshY3gnDWMY7gUBQpJiAp1hOLmo8YoYw8h1EOEAdZcjQvEzXGLU3IbhpCgAE6lNhoDR0mgJmsYii6J2WwKJpNcq7xw4gVBHHuEUAIDQGCXBEAwAARAcGwFAVAECwfBwPALEsjDkOTrHhSZlhpCK8ojj0a+5kdZ4w8h1EBOEMwhAbDACHZ+ywhQBPKqbktwUBfH08iZBWbp+n6J3TOFsuYDxuBPHsYw2BQpJte0Zx9NBTMRhjYaSV04xw8h1EBOEMwhAbDAHLUix8FzbcHTeEnPQXHaY8w4PTwETWEia4QdjsFrMcgwUBvLAVM01RhCjkEBS1LVw0LD1EchxSBnK8JBspx3q4DPYyikHRlDnPk3waMt2YtgCP+/DQ8kmHnCmQEtZaTwETWMRR9EwJHPmk6R+OBp8tSlIH7QvAjHsAQ4DhRcmQuEtt4Cj//B0mI+wwhTBPYyikHRlDnPk3gZBmMoICxY2DFNooB"
checkStep "ajGlGsE39//3e//dv1wejpc3//f79/3fYD7Nmyd///tv/f3+Ms3YK39//3++/9b0wejpc3//f7//39WD7Nmyd///t//f/hNs3YK39//ve//dr1wejpc3///69/3/XD7Nmyd///rv/f38Ms3YK39//v++/9P0wejpc3///6//3tWD7Nmyd///r//f/fNs3YK39///e//dv1wejpc3///79/3fYD7Nmyd///vv/f3+Ms3YK39///++/9b0wejpc3///7//39WD7Nmyd///v//f/hNs3YKCCYdhrACAYAgIAOD4CgKACB45gFDQNBXY8/guMiUY+jzRmBsFwBCvLkYB6DYTUIhAERK0FwcAzAUaCO5cYonyWgGEVUWtIJinHWiQXGHLIMA9BU0Ros7BjT0FwMAuc0TJKgDEmK4dBntMKRfAWAEh5jguAmDYGALD8wRmBY8wZjoAbBaQoOgBBuLQhCjk6pYyiJKqnw4BLOwYFbU8Yy9JDZc6RTJSG4XhCKCTwYHmM4/PA//Dg//C8/fA//J4/fBMZg//G8//A//Z4/fD4/PC//Tw/fF+/vA//d4//D+/Dx//IaQEhZyRtEC2//7HO/e31sk+FL6+/vf487dX1Shla+///+hzn3ddLpfxi+//7HO/e39tk+FLSQArLcFQAADAEBwZAXAUBQIAPHsYAcFS0H1AFawdBorjCFyv8wIaz0GTWcSa4QFl2JrWkExzDLRg/MazIYi6JQfAFdGOMOpLwjhsFrMcgwUBvLATTc2SnAjS0HwzFf6AZGckQwGnh0DRYjoBtESPEaQdADCcXA01RhCsdR4HfUM9z2L6ExCAdK+/DAhJ+/Hg//C8/fgHGtWeSFtZaTwETUUPxOo9AJFaPslQXAmjJIIBTmo8YYCB"
checkStep "bDOYpBACCYAgIAOD4CgKASKIEguAmDALEsjDk8SuHdW0XU8wPCzHWTE4QwAbDAWAoEj5L3DeUU3IbxKDHIMVw3hIMrL2QYxgtDkHSpJsV5wQUgCCCG4QgtBwqBdZMvp3TdjsFOQYqANBSZEhJg99/39/u/Bi2R0Y9lUQXAzBAAsQAkHS6M5e06R4AxN2bMfYNhDBAgaLxPyzs0IxQwhrEhCeUktYlhDEmK47gJDnCeKsuYDxuBLGkKAKNREItO0ZxElHDFDmPsmwhAQvEuPpNj5LTDeIU3IbxKDTFABI0LbCRHioNBTMZxEF1TstgLMCYMWwNhHDrCKFcc4SQBgMAZIcFQAADAEBwZAXAUBQIA/FgfAwRAte0Zx9NBTMRRwhODzHWTIYgDBAhjMfZ4QogHF1NyWYqgvDMGTREN4IGTzjhDnC2QsbwzBLGsdAUaSrHdWcfTwETU4ImmUFNeMMfYNRgDBDcIw2AwxC9SUiRoQzXcHDUfRYjpBtESPEaQdA3FYWgDMiqNN4hRdjsFrMcgwUBvLALD8wRmBXaEkCoXgxDOV4TiCF+UIMiGO6lBXYsUQPk//AMh44SYjjlJLnsU04UQLh0DhGUHwgA3FAddUoQvM5XoTUzjHGRbm2EMxkF1ToXgmA8fZPUNHmFYyAxYGOsH6UA"
checkStep "cDOYpBACC4KgAAGAICgzAuAoCgkCCBoLg5AwPALEAkHSINTYssUJGzXuHEK4RRdjsFrMMVw3BNvQNDnGEkzo0cCnUiXsuYDhnDWMY7AHL4/RPlCCOQYqg3FUowIpeKmsQTAjHQ1ALAkgxljtApMiCQRAhJoZ0FkIMUayNuIMsRxjJeWsOoBRBhA23/f3/7+HIcGKj1XSBdBMHAAgFCAA1WifknZpRihgDXJCF8oIbxKDHI8dQzLzPMZQzSAwCp4INQi00j4Hz8gTD/HSPEaQdA3F8hwfF1JUAjLLGXY8zejjJPFWXshY3gFDSFA6lw9JtZMfZawDh6GZLWZYqAo5jQayxNhoDR0mgJmsYii6J2WwFGBMGL4mwjhMBrCKFcc4SQBgMAZIcFQAADAEBwZAXAUBQIA/FA/AsQwOOgwRmvMcIUwji6GZLMVAckQwGSUoHiwGRD6R0SI9QoB1BcXA+3ZLIdiaesbJaTwETWUPRwBixMcYP06iNE7G8cwiBbHAHL0Lx8FzbcHD0kzzrpBtESPEaQdA3FgZB2Ae5p5xulHG1NyWsywBCTF8uAsMwDHZGAVM01RhCdm8pQYEVvUBz/ObBlNDuwYpgeC6hINlNNcq4/PAnCmQccJsR0mpNBTMRR9EVi4CjgCqvob3jhPBtESPEaQdADCcXA01RhC/7kfhORNPeYEtZaTwETWMRR9EmF4GCizoqxuliGlBomh/LyltHYPE"
checkStep "dDW4oBACC4KgAAGAICgzAuAoCgCECBYjAgqBKNxvSPLdaQguQC9KCd4OhuGO6QFDhCsE79ggDSHO+YdxGidDeOYxgtDgnLKHxxieKPQedUFJ0h7E6aopBBs0Ec8B9CsAgDDjPaQwxCTwePM5Yh99/397v3d3Ipfxi23/f3//e3taHRj1/u//+++v+fX2AN6+7+/777/7/BaD0o7v7/vv//r/euUYpm/u//++/v+fX2AN6+7+/77//7vnLFWq5v7/vv//v/HoNQju/+v/ff/7bAr9ANW//9+39/n3ddLN7VG+37f3//e39t0sXZQBCtDsRAAAIPEbpcxyQOTX8skJSCFY8kgDPJCo0r41RVkQH6aAAqtssYCynttfJGWb18qDx0mgJmsYii6JCOYbhncCFcL4pw6iNE7G8cwiBpCA5hUayWKljMkzEFiDIUh8B+QdPZPwrjqIhOcnQTDvJABIUowmRJn0LbCRHioNBTMZxEF1TstA42jfVKVJfntYnC+W8gJLSeEnPk3w4CWAoMFFRWnkQx/BiDwFGLFUsgPehTSboFxeAhDWnsKoUwxhLBFAyAkhwVABAMAQEAnBcBQFAhA8XA8DAYLlLWCOkhpXxrjqIhOcnQXDgjECYJiFHZ82yasVAJGWbFtZaTwETUUPRwBwJHT1oJgFAcUwmGVaiP8dw3gbBPYyikHJDz6iNE7G8cwiBbHA5hUayWKljMkzkFTUIOgfIObIKFMW5gUlj2E7N2D86oKSoD3J01QTDQFDddUoQ4J54kQCcyRYENY04xHRh/U0zWMT1QDHjvshkaCSGYBg//IMhgLMOKMhI+QYjCVPYyikHRlDnPk3waMt2YZg1CyMQ6CVNMX0UDT/cyjVDOVIjB//B4/fATIY+jzR8/Ph//KMV5UwDjRERbm2EMxkFTUUPBEwSTQT1UJimAGPYBgNNq0QQh4DlI4HSWibBPYyikHRlDnPk3geBmFYsijEoLj0E+f4/iLHWJxjGTN4ggkBqL4XhwEs9w/fB+/PA//J4/fB+/bw//DIogrOhTin03YdSNnMM"
checkStep "gTJYBYCGMOu7/d/D4pU6rF4w44vf/8vLnSgG79d//9/zf/3+NIT8139/3/P/9/b4gMxXf3//f793/doDyEv7d///t3f//jOIT8u39///A/9/dsUergd3///793/doDyEv7d///v3f//jOIT8uWX45gFDAgUBSkYxHUTwFGTMUsQpJ3EJ7mPe6s0UJtRFl2JSi45hlIaRAWcoLlAjAA+UVEYYzHytfhSy3cA6/w9wQbDCql8A61RVkQHuTorhmGeTArG0lR4AdI0mR9kfKZLWZ4AhpCeXY+BQfHLAUwRZKFLEww3CxNckwlGA2e8/HgjLhN6QEtZaTwETUUP5ny/hWCpHCNoOgBBuL4DBQpUddMPTNJ5XwxGJTUsQADfLE34/fAVWyX0h4Uaq06JNVCCkJYVQpgjDXCKAkBIDhrACAYAgIAOD4CgKACB4vAomgLM+fYWjOLOXJYCYBlnL6csF41RVkQHaaAzhICXTlWK3gWZ4Ah3FSsESoiS7kVLSi45hlIUNAWNoIg8Bm3ElouR2CHIMVgJDpMOp4OhuGaaAWNoLj2bm307puR2iVGOQYqg3FMZQzSrg0wwNN/tI0ggJuLoeiFTizgxDSG4XhpJMWRlH+6oAiZOKb4/vA//HYyBXO81hVKas4ah//E8/vgJHs9A8/3gjTbT290YxMnJHsRxjJXIdfy//D+/jAlNyXM5oWSfmUGnUMY//vd/v7fgtZoMW/9//+99v3dVLhyK9v//733/e31s0sHZ6//vd/v7fAyZENW////+99n3ddLN7Rm+//733/e39t0sHZy6CPHsYAgUBSkAXYEwQzHzaGLURpdinHgeJSyx9JtZMfZawDh6GZLWZYqwEigAZCWFUK44wlAXBEAwAARAcGwFAVAECwfBwFGza0ZRwETUAnjIElRbCiI710gbQ1NyWsywBCvLkYByMQQKmM9JIOyVoWChGUHwXJPdGOURpdyqFJR88wSEQ1Ant8cBWN4shjCmv4OGobj6LTDy3EZsOwul6GZLMVgGGuptbZCxrjqIhOcnQXDNNAHL8Iz8F3xAHJEsR9FhNiG0SI9QoB1BcXgZBiqZD4whHG1NyWsywBCTF8uAsMwDHZGckQwG1X0JDoihOBGlYOh0CKUY6n0U+3YTD+/Dw//BOuE24YZyyJLDHmQ0SI9QoB1BMIwdBQFDddUoQ4JBeU9SFMbvUTS+FIdhfCO54xi5EsAQni//BQYi//C4/PB//LYExEiHGRbm2EMxkFTUUPhLH+6wsAizoT0uliGsSRzKSX8w4TQGm9A"
checkStep "iDOYphA/73v/+26/bNgM1b+f3ff/nf7/jBUW9pgAuCIAgBAiA4MgLAqAIpgQA6CYOA4/hmPKNZWjOLOXJYiJKUgTJLHLmc4AhpCeXIxiMZ0QSdHNBMLwkBFR0gT0H1Al8QOD6NoaoVKsMw9BnINi0nC//BYLQan8FpMqo0OZ1ikIeeYJC4YheJu9o9mHZmvYej7Y0QSyDnIU3xBBrF0wQREj08nRbGBTUPhqL+yZsD9C8owqUFBV5x//AmcM+IPRQo6GZLWZ4AhpC8D4kSKCB6v//337+31t0sfBq//+/t3/9O3W6+MIJF0FwcAAgmPKNxIJZ3MrRnFTUALxUySvEuPRIKj2EEZawNoHC1NyWsywBCvLkYRDJ1dAjbYyAhCuw8ZI6TGyiFJPEVQOD1JEtUKPmHcM5TQajKKtTWtIJinHWioFBoXibPsRx9Jt3Mfx8GNkciQdHw4GaYwphuMVT+zsZsDRwETWMRR9EbLMtUIKJxIUw6kpBPEqbktYlhDEmK4dh5HQnLTvANvU9aCRHipNBTMRx2Cn0cszGERFUngQBONQDDTaE3oayTBpCmGkv6Nm6OgmXGnphn1Y6COwoDR0mpNmooeCCBqa5egiFiKInh6EcagGGHTeK4swngSBHHuEUAIDQGCXBEAwAARAcGwFAVAECwfBw/DNfMrRnFnrEMxEFwSMls0LhQUGtJIisXTDuBV3IbxKDHIwwAbhUshJD/Gi+k8QUBPAHOURpdyqFJR88wSEwxCzXMvxdMJPciAVMUySDPaYMJ4PTwETWEia4QdjsFrMcgwUBvLAQFDVvUBz2LvqU0jQBONwZjpKnCmQEtZaTwETWMRR9En0cszGERFoBgJDaYQTq9D3AGOkv6NWDJFmU3RPLQFDjkEBS1LVws9yaMdBZDioC+DIUg7KONIIncQ66oQBWL4shyS+/DQdlTBHTmQEtZaTwETWMRR9EwwAbUk6xFNdy8tC/B0EwsALL8IxpB5gkZwlDPU4sh//BklYqSRjJE3L2gk8QUBnIkzgGAmMohBxZ2PcDY4A"
checkStep "jDOYpBACC4KgAAGAICgzAuAoCgkCCBoLAo5jST6sQBOlscsYyhDEmK4dhEL0EIlxFkKKtTWtIJinHWiAavZeDHECCFlouR2iVGOQYqA/AOpkiQg+7//99u/dfLN7Xg6/v/f79fv7tluPDSSBdBMHAAo5jSTMSS2Nza0ZxEFwSMls0Lh7TEiyoNBRmGcD6hQdjsFrMcgw7CQWOmMQogLMfGi+c5oYRyDRFkzQdCRLlyj5BxH+Ek2oiS7kVLSi45hlIaRA6l42DbUcfy8FzbciAc2hGGcaoLT1k/MFK6QEMxkFTUstw0ShokEjQB7NmG8QouR2iVGOQYqg3FgmXqeNhoDx0mgJmooeitFIEoql7BKW4EhcGqTQoA3VcaQOImMohBnNE3oai3EfGeK4swngSBHHuEUAIDQGCXBEAwAARAcGwFAVAECwfBw/DNfMrRnFnrEMxEFwSMls0LhQUGtJIisXTDuBV3IbxKDHIwwAbhUshJD/Gi+k8QUBPAHOURpdyqFJR88wSEwxCzXMvxdMJPciAVMUySDPaYMJ4PTwETWEia4QdjsFrMcgwUBvLAVMMSSEIVvUBz2L+DIUg7KONIIncQ66oQBnN8sQ+AQPEfrmqcvYDSyDRFciQODFqUTi1CKL5/PA1VeYcKYCR0mpNBTMZxEF1TADDsRRqHX00Jz3KViE7D/B0EwsALL8IxpB5gkZwlD7U8QhzGm04/fAZJmqU0YCx9iNIJPEVwJC5MoBgJDaYQcm9D3AGOA"
checkStep "BETjAIAWV4QhBEg4E+QI/n7RyF4EgKFKYAuPIVhWEqqYig/BGIAXHo1hdI5JKGkGIGgRA3DWDsJIRg8AuG4sAIJg3EWv4FAMmhpLqKEjoXxmhlDSVYShBCnDKB8EoHgJAujQPBRKsSofgEC+HIVhJFGIAXHo1hdI5JKGkGIGgXAeTcOoAQGgMEuCIAgBAg/A+BIUg7KmA4RAVGUEwvC1L8+wIADEw1GJiy8kfwiAnA+FoSh7DSI4fA4IAO14lmLWmIk2J8yuihApBiBYDgRAocgZWeiwUj7BvTyPIXgTAmIM5YNwmgEBaDIPgrBgmA2YY9C1E0fAvWM3CJE4UjdRiL1tou1Qg0A9MWAogBYIlWLOTpRwPikDbGWO42gECetQ8Ina0I4BSeiSAPB6BYCgdA+CA1EUEQMKjA8CQCB/DgqN2ccrILQjALCkLwJA8lQZCJImdM5ofwBjaHWSogBoSgeCiUI1hNAGBYShBCkDQrFnp+FcOI5wmhlDSIAqGYhCYPiTI2cQcoCQ5JyCMKoRgVHGSESYIQagYAGB4FAMYwTEVbs5g1NdLuVkFoRgFByF4EAlJkgIPR/gBmvvp67Lv/VJULgv+f//3a3/3f4SlhT3/7b+/+/7frLjGOrtqwhCDIAxJ0hwHC3jkLwJAw9BhCcXRqC3EMRQFHKXgvAGIAXHYHCTXUfKGyuiiBpBiBYDgXA8YpEyUl1DXNGNsGYTQiAtBkHw1AnFkKQgAPCAtlgxMMdRVhPB9K2MscQqCDEeZkUpEwTATAcHB6JISBjZsBAes4yijbfCKh0h56yCkNDLHcbQCB/DkqwNBMpwABJIUMQTGDWYDgXAK+MV5Vxgi9AFAyAkhwVABAMAA8HwPAhCMBQgAPCgKDKC4XBbok9BctRiIhMuBkfILwoALCkLwJATE4xiLLG2cDoEyphDGrNskw9BAAADi+/k9Izyal3JjLqTsjY3R+hsAjCkLwEBVc04xskVA5V2VMEINQMAbA8CAUOwGGzskISYGLiuBkfILwoALCcCwEBWx4xi6F6iYgwUlSIrB2EkIQbA5BcNAETQTAbMsjx6FQlB1E0fA5I8aRbF5ks2zcLkQAc0gHECZ8kZrRWgRBNCsIQuAnAs6wQCBHMnCGDoLiJFeEYwy/fAGU8yYPwQg0A9MWAcwo2xaDLJkEwpCvAALgMkyZKfvY6CTkUV4TQAleFJH2MscwtBJE8PQbFwRDeQIkxTmtGZBGF0IwiA5CcCQwBzpwYAPC8TwgFhm0ogiPTVWBMoYPQJgnA9AMBwOAfBomg+DKC4XhXASI4fAYPiTI2csHILwogGBWEIXgTA0gZQRJELJUpQBDQlA1M0TQkCLgMkyxMpOExxGAjAMGwkCDEEIAuM4ohdVCZsCILwoALCkLwJAZOcGhNMKqoBoTMusgpOeo8/PgPB3AKhkcYzwyB3GkQw/AwRAVDEJxCFwlBXHsHxJEhZsI6TQWgRBNCsIQuAnAs6wQC0FxkCRUEVx1BfX8gQiJDWkBSNMBiYhltV//FYPwgiXGDBSDEDwGAvAA7RcCxmj9AZBGF0IwiA5CcCgGMDKKhA"
checkStep "IUFYBIB3df7v/l//luhoR3f399/+X+/3cV0Q59d/3+7f5/fzNRD8139f/v/l//N3ENwXbNg2AyDI/hCHGhAOLY5hJUMeQcAxJ0hQCGaLpcgnBOBQkCzFkqIFRLkkKmA4Lg7ICHQNBtIIBkgMgWMuApa1rk4EjCaEIXgTAya4aFZEmd0P4Dh0HaGAkayFIVrsW6VScisAjCaEIXgTAyaQGh4F9DKAkBIDhrACAYAAY8g4AUZQNB9HIHh8Tuk5ZAHNMYIFhFBOBI4QLkFAWSoghkAkdQMDGdES4cgKCeGYjB4oBdM0WRIjCXbNyCMKoRgTA/IKB8EoHgJA2B4LAoyglBqJo/giA+VIZhXVeGoZAc0QuGhMaNkFYUgFByF4EAynowg3Cito4hEEagYnIpJ8URLGziEjioKMLxeH//B4/fAFuotAzSUh5/vATRYWCBgmGNFhAQqwMFh9O//Ho1QjhlK/IOYU7YthlEKYAyOImhDRUVQ1swDhEuI8OopgKCeGoZAc0wgB5aEyAxhkpJ8QKjQCZBGFYRgTA4Ig3CitcOYpyPCHu/+2fvL+/vacRg+9+7b/9v4/Po1FIz37vv9v/i//kWXgcPv/+2/vL+/vacRg+9+7b//v4/vp1FI3z7v/83/i//gWXgMfv/+z//L+/badBy98+7f/9u4//qxFB637v/93/i//gWXgMfv/+3/+L+/TadBy98+7f//u4//qxFB637v/9//i//mWXgcP/v9Xtz99tdR8sGK7/2f1O33/20ahM6XrB0GQeA5PU4wIEwZBpCs8wEKw4BxBsAQCGdKocgTHUExzAwWItV0hLUTLiMUDrcnRQGpNYuwUl9ALNSqUC4JQPA7AcHR4AqJo/gfFaRQYLBZAtYcBS1q9AxJGF0IQWDXrIjwejxBfIUwQ6DgAESN5CkqVqNZt0eg4EZBGF0IQuAnAk1gSNaWIVRNtnGFAyAkhwVABAMAAETAqMYZApg8MAc0g2FCZYUzKgtGZBGF0IwiAnAEc4PRPjaHrNskwpCAAAGIdc5mSAlRPhU6VsQ4HTMltGZBGF0IwiA5CM2RxD38MyTFIJNqm0PKdwFh3BNFURwzAgOGaX41iQGVT2akFYUQjALCcCQwh/ElAeC0DwEA7A8FAUZwyA1E0fQRA/KkswrKPD0MAsHxJEhMuBkFYUQjALCkLwJAaAotgqLaX4KkuLIIjnKiqYnlELmFJGFZEMnQsF+/Xw/fDiOQbDFP4/vA//TI6AzS4/PA//Hw//D+/rA+/Hw/fC8/Hh//LEdYExwh/EHMqds2wSCVKUwAkdQMDhkMjTqEHiAVJMyweEnQUbSwJrlI9ivJOiNO43QWgRBNCsIQuAnAMPRSDw/DaLQWLrj0OSvMXAxiDnt8zwUH//Z4/fDPNiOETJKSGqhVPfkexNvqJXEeH0UQFBPD0MAMywlBHNsHxJEhM4IG2JNcYIyKgbAZBGF0IwiAnAoBgOGquodB3ZEkxXCzY4pCvFKaMcgeCK1MmgwAyIMmYqyIi/E"
checkStep "TETxAIAWV4QhBEg4EyF4EAIUg7KmIQ1Ip/IEkCiWbY5gvA+HAXHo1hdINEKGkGIGgRATOeKMaYNwmgEBaDIPgrBOLAAA8pKb0wmkFhSSH8hI4SPjhKLAOYs2wSCJBECxbCvAQEEPxOHsARChbHLNSqUCoHgJA2BQRArE8CofglE0TQkChQ8mgIIeidOYBi/BSVUQoAQGgMEuCIAgBAgfACF4ui6EOIK9nJAUEwvCefgRAc9xjofBFJSOsZ40gKFg8UmkI4mFBLVGCkGIGgNAGB49BPOc9xigfB3DWDsJIRg2AyD4aAoJALDUTQ/BsexrFztQCBO1YXk4SdLqbNEINQPjFAKYIJgXAQOMRxoqg0KWvYWSMieFbGWO42gECguDq2YzhBP5J2akFoRgFByF4EggD3OKB8EoHgJA2B4LAUTQRAxoMCwLAJE8PAq2YzxtisANCsIQuAnAwXClJkgY2xkj+BHMqdYJhKFKYAqEomheCSdIijRAgLDOa4xB7qEywOEqacSJ8QrlsAjCaEYRgMHOjE1I5wmhlDSI4fAoagFKA7RcCxmDl2IOUBoGCTSyCMKoRgVHGSESYIQagYAGB4FAMYwTEVbs5g1NdLuVkFoRgcBOBgcAeLYLy5gCC9DEoeN/3av8P/lQlB27/9/fr9//8vLzEeptqwhCDIAxJ0hwJAQoA3VMRQFHKXYmkvAw1BmuY7RMkdFpBiBYEgVC0oYWxtgRDrB2EkIQbA5BcNwZBpCAnOgpLqK8JoXxyB3G8PYQRJgnA9AMBwdEongQIWJQEEnRIA0sibBLQSOsZwtB/DGUUAIDQGCXBEAwAAwfA/AEKwdF1JcQU6PTA8FAsMQRA/KYDl3HmhIYFrj0KFjAAu2oalERCZcDI/QWgRBNCsIQuAnAMRQFHZOcGBes4EjLLe7oI0/fAKhMr4WQyhND/WONcwo2xaDLJUwQSCwuD5pEcT0KmuwhLbPihkXZXxQg0AxAsBwIAvA8+A4ajqVSEJkxNg8DZBGF0IwiA5CcCwEBVcwjFnJcixlFNKQ9pbBhaqmUCZWxagNBJC0GQeAXDAIHGVFkWxpDzS+E0rYzwyB3G8PQbF4ohQGPZyCMKwJgBFlAeC0DwEA7A8FAqJo/gZR+HA2j4EiQGfCyCMKoRgTADKOYU7wSCVKUwAUJQND9EEpQqDRckDTUMp2sBwIA4ygjG2VJkRMksAjCsIQuAnAk5wZEshRRFNAdixlFrgE9SgIGy40jvR//DYWRJkbBJH2MscwtBJE8PAsHxJEbO2DkFYUQjAnAGUA"
checkStep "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"
checkStep "h0CVEOAKAYNgrACAoNg8AgYCGPYAhFGCIYkAsMQ/B2x41CgCDOPJQjGIVWSNMlIEh4CqFYSyDkhApBWAU7YthlEqUIJgTFGB4FAZH8WQEk7BiLI2gaB4sjWNqAZ12DkgDGD4RgtGcVQMDbMwjDZiOHEe5HBNO8aBPO8z5eQllHIo4htMqARLpKLhS2YIdAecI0UtiwL/IKB8EoHgJA2B4LAoyglBqJo/giA+VYEgXAgKGUVAKM4tg0Tu/IZhXVGx0aoWatgfBfaWVcJZviDFGQYhhYUQUL5AuVks41gTCCIINFYQDFKsdR2mWDqipL0tiUDTJCRIugYDqFQrClH4MxSl+B02QjlCCPQOYU7YthlEqUogBoKhKGy7AHBY1hrICWx7noGffWcMEINgNAGB4FgAEC7QhBvFsFx9nzBiNoWANWKI8LYVxlk9KWYAOCong6BikAKMYCEeC58kGiloia0QI1wUiQEqFYSy7hhApBiBYEgXAkdwbBRQuHIugYDqFwVBxMo8gHHkDofw5AKTIai3StS+RQrClH4MxSl+BUmQ0EvlalQjl3D9DE4v/7/Gcb/vuV6Xkp/vv/hW/rf7Gp7DmUAwaAXBEAQbA5BsewYABCAxE0Ew4BpVMgQABjEYZg+D2xIHBVPGHsCQSAnK8CAEFxOGZbWBkaYKRICxFEbQtAuKYFDacoUjqHjDqrsCgZJ6VYvlqHjDuBUC4JQPATAsDwXAQlBLDUTQ/BFBcFyIAwOH/ZUESpO58MPiZa41AVF0yaFQnxfD3A+0sq4SyeFHKMgwCDIqFkDQrldQdGHHsHIZxrBnEEQQRIigoRh4C/GmVcwo2xaDLJUpQBDQVCVMszxfGJZk3xrBjEgqBs6wVEfp49zvhvPLOGCkGwGAjA8CQAChdAFGkdwbBbREFxYGVx0Fy9HOxg//AccKVUuKBaWBkaYKRICxFEbQtAuKYFzICyho1jsZ/GuBsq4SyeFHKMgwCDQ9ARSsQBryol0ngxF7OEQw1BQUEBaWBkaYKRICxFEbQtATSYkyIiBFDBSDEDwGAjA8CAcZwMDlDshxNH9cAVCUYwbBbREFxYGbXktxTJW+g//Bc3p1yOI3SHHkaYKRICxFEbQtAacoUzgCaUYejUafC2DkbokwrBnEEQgIIGyoRh4C/GmVA"
checkStep "mUFmwcAO+///+/vv7ZIkx7aNgSAaDIPgJA2BAOLIVg7ICHQNBFBkqwKBmCRCI8Cw/AMMR8r+BZNMggGFlRmdcR4dwHihKWSoShCGSf4/gnBaGAMXSEHPxw9FPikzyDP5SNhTgSXSalcRqZyCkkDbGWO42gEC+HIVhbCwiDTTsSghJ+zI5W/gsGXS2r4QhBEWYIOhOEo1hdINEKGYDgRAeBYlg3EUtQuCNWMQx1C0CSBLZac6RJKLs+/DQDoWD0BQ1BlNQLIFsE0bwWDhzB9DKAkBIDhrACAYAAoyglBqJoIgfFGB4FgEC+H4ZgmBgqEqYgqC0BQ1B3XMrx9KTk0ApB0vgWKfaWVcJZviDFGQIGFfJMzQaKeL5UT/gZHUeQ9mJH0xypmbFpdOYU7YthlEqUogBoSgaGSdIiDVMQmD7gkTSwHniCJkVIAheCiUYDgRAgUJai4MSUjUNXEaKoigFQ8lwlBRVIHA6Aky4PSmDfviaQrCZOcGJqB5AQHAFKU2AyesfZw2HhzB/Ryc47VUjkDbGWOIhg/BgqEWcYaikM2AYEAImhDRQHAteOHsNJVk5JSaEe4iw7gmCqIoZAzMowg3C2i4+z5A6AYWzHhCC0BwsmPCpdWVcJZviDFGQYhB4IgqBWoQDANR0WgCDo6wplFErOEtKkAtKUegSbUdQZD4myJtRWRNaIsgYSiVHGSESYIQagYAGB4FAImhDRUew8EJNCPQxMNKaI0n4iw7gmCqIoZAfJcZwMDRVoBgmIaLwbBbRKjQHATHUdgYMnWKjUQgbM6A4UDrmSZM742BlHUvZyB3Y0BQHLnaYdT3ibFpdAwaAlAsqQbA5BMBwhCDIAnFkKwdEhDEnQHCqJo/giA+VQcFCb5Fg/B0oYvx4gPEDVk+wzAongQIWJQEEnRIA0sibBLQSOsZwtBJE8PQqCYIBtOIA0Lj9AFDGCkGwIA6Ao6ABgeZsHo9RBgMAZIcFAUZwyA1E0fQRA/KMLyLA/D8MgGAaXQmINKksQ/r9GjDYygVQsqyvsbAxR8MiMRSWo/l/RqodDYcwBjaHrNskQlCFMAVC0TQkCbAMCAkKRTEtFcG5WQqmLCNFURQzALgcMjvEiq4aDfjkDJcyeDOa4xxsCoDgCFKbAZPWuNiZWR4k/IZO89iVQCEZvzKgbBJH2MscwtBJE8PAI7ATr0WyQiXGZUURwzANioBg2CaXw2KVPC1MOgWFKPgqDKbA3UqPdwaPQomFETSs6wQCqhJQk5X3AeZMEINQMAbAMCAkdQcF3ko8g5JSaUNhqFoDwLjtJpiMPRSjqJXEeH0UwzAq+I8lOWO1AraO3EA6lxtg2H"
checkStep "oUFmwcAO+///+/vvDaIkx7aNgSAaDIPgJA2BAOLIVg7ICHQNBFBkqwKBmCRCIvA8PAMMxfGJ36Hk14SyeFDIoRRZkZHfIGqYJhKFKYI9h/DAjZ8EDAgVYLZKz8A6PSxgtFZFWek1IAxqiLJ6JIOhIFeTYLy5gmJLQSOsZY5gbDSI4fgUFuJALOMNxKBGm4Pjkb9DyacJZviDFGQYhh4E6QAXHo1hdINEKGkGIGgNAGB4FgVCeTQ1C5K4nA0B4cw2kURHGsSRjFDUctAtgUwSmGneUiyCr//A0Aq1AdAUdQZD0CSBLB9Gs1Q4cQ/gCAZAyQ4KgAAGAAqJoIgfFGB4FgEC+HAqSoiBqKQHAVH0m0sG3rMRSDkGQ/Cap8pZVxlk9KOUYAhZR8lwMDpp4tkTN9DmdQ5B1bmcQhBvFsFRDkyIMkRjCJL8qa2R3iDG1OWbYJhKFKYAqEomhUHi4QFDk5wOI5kE8xpoQCZFCQYAhFG6JIShNAGBQMDaVIzhzIRNoDgyRyZF1oPBfJcZw1G6AockcWRNy8QTEuO5MSUjFQ0qQmDnRiaQOA0BQhClNgsH7XGs9R4cwfkMH+eF1I5wmhlDuNIhg/BgqEqYYxhpJSyYDgRAkDQZCJIkiqhA+JAdA065cw2kURHG0YxAlfB0BwsmPC9DWVcJZviDFGQYhB4IgqBWoQDANR0dQsEqOYXk4ShECvQrClHo0GVHU2AupcSbkVUjGCLImkY1hhEhEGCkGIGgNAGB4FAXFkdQMDlDUUhyDGmM5gOApd6TwXCXGMzw1GeLYLy9A6Ak5pgANA0ERvBdHELhpDqOEeZyBlHUvZyBvFsF5eAfKUmwbp8EUogfCQHg7BbTSFdYQjFDU+FQHAnaYdT3ibF9DE4f//3a//P/7yMhX6/7b+/+/7fvLjGOrtGQJArK0GQeATAsDwhCDIAnFkKwdExJ0hA6JIEiVCEBxZECANr4WwCkkDbGcbQCB/DkqAuiQrD6XMoYcQxghApBsBwLAqWIXBNKeZsHgGMKgUChOAqOQAoXG7BGUUAIDQGCXBEAwAAwyA1E0fQRA/KMLSMKjA8CQCB/DoBg2FkJSjCJL0/avx4AOaYwgnIvM4iibMDKoahcF0o4lxeAawoAiBLMaqEyTCKbAraO3EA6JzngBFHMqds2wSCVKUwAUJQND9EEpQqDRcsBwIAuKocgiKirYBEUowoJlNwqmpOxQiO8HJzhWLOTVChvEuMY6jrN0BwjoSI7NoJi2CcdyZkbBLgkqxYGzl4ohHHzK4MB6AoQhRTKbAZPWuNiJGyng/IZO0axZKfvwjF5KcixlFrgE9SgIGy40jvR//BYWRJkbBJH2MscwtBJE8PAcEQ1ARSsQhsDMtSbJDJeZkRxuD5p0IiGAaLoYjYJstS1jQNjDoVhyDOagLKqOosBcTp+0BrnMfCWQMJxqDXRMkAVL8TQmB9LMYRGI1wEIi4RCNZhltV//DYPwgiXGDBSDEDwGAjA8CgrCyOIiiiKirw1HdscqR8M3XAaHtYZqyejXG3CqmUXhGAaioYjYJUdo9x4AOaYwgnIvM4iibMDKoahcF0o4lxeAyMoBjCI1VoDgTNwqmzNBgeZsHYQB"
checkStep "W1CVEeA3df/v3b7/HtgMR/qAg1AuCIAg2AyDAiJoJgxDiDYABqJIJgKBiUQVBErQ6E/0kOwIowC1I6W0rY5gbDSI4fgXLQEIjw0I4BS6gmCqI4Zg1LwRDhMIQhFA6UggPxIqz0DShD1IMYIlRWgRBOB8ApEwTgeAmAYHgvAgaCWKoSgaGSdIiDVMQuHZOsDSaJBfcK6jQWhAEOUYAheCiUASloJidQ5ES1cRopgKCeGoZAc0wjDhMITT3iLSZBGFYRgTAycEWI5wmhlDuNIhg/BgqEqYYxhpJyF4EAUYQsC5AkdwFFvFcxRVBbR8pwZClJs9QCCzS0tUNRMCxBBfJEVRTMjvUfwjg//Ak25FxDkCC9DWVcJZviDFGQYhBoygsDSlgHHUVobRqoRByF4Eg5J5EuI8OopgKCeGoZA4EiqN2cgiAyHIQhqBGM4Ji1NhEuV8KJLwogGBWE4EA+SoMhEEzOS78jAAFAsGwVABA0GQeArHMGQgAwSBpaMmRTBNDoiBZOsDSap/EBIswAuM4ohQGrAyCMKwiAnRKRkcYzwyB3GkQgqEmmIXgTAtJcowACLMIekTNyEp6hGB6vIXgRIMnwoDEVROlJBDMeV0mYPA"
checkStep "nFW4wBAGCYDgUDe1YEg4CiNoSCIrhZZWgIJilIwpB7I8O6ewagEBaDALAc+RRFOS0Y4DR6jhL9JKAkBIDhrACAYAAYigbR2RY8ilNwCAnfs5hxNTO+tcf45RQo1AbCSEoNg8Aw4BLAoxhXLbBkExzDLRw+ldp9J+IUC4JgJA2BA1E04gqCas4ul2fUmIfR/gtAVUWtIJinHWiQVBZaoiRfifBzdCgxNf/b79feERkJWfpG8qRcBxGsKRlEQWDzysAxsKJRsEBEKwdFjncaQOITEcLyOCvjochuDMZQDD8FwyG46A7QY6i6TxQ2VUMINQMAbAMCwLArE8mw7DzQwJGLfkZylF//BIUTdl2HrHua8UY0wagNBJC0GQeAnFIQgHB2+QCCZmUMQ1DsBwLA9H8fwKl6KDKGYUi4lRBgMAZIcFQAADAA/BMRwtI7IMexyGBC8IAXWMLxuCPUU9AxAMCwyAJJ0qp9xIi9DFNmEsGYTQiAtBkHA04QyKvoARScBSYKyIxPHPAlyTTS1H2P8k57TPhhAxAEgwmnBFVUansaRSELRY7jnciSZlm6DeEAVDo6BzMkRx3lbADM+NkGIGgNAwVBlDUUx3qVANbe2YZTRjXG"
checkStep "YgFHgeCMIOaSff++nhgox63m9PJp3/rvmwdZGUb2/kke/f+vB+lYRtZ/TS6//6zJcXmB1m9PJp//nPcgfJWUb2/iUv/BdgBs3LCtZ/bS/9/+vJcXmB1m9vJ9//7fnwdZG073f73hm1+OB9mRYiE4OAAQoChD8fwEDzP85w3CxNAw3AlFMqQxCBMMTxeJInBjOUVQWBHQsvQVG9KEgzfEbcc+ymE9l+/DwbkmJRPeK074mx6iNE7GSAkCwBAtAkChwAOg8iQwAbD0XSgp8EBByEsKoUwlgCAZAEAwAARAcBQFAhA8XAA/A8NQZBjKMTQzBQJH3P+IMfYNRgD3J01QwAHCsNQfJltEYyKCHdk0BmF4Qj0MOSYri8RUMRUB+G5/fA//Hg//C8/ngPChU6ekpwmCdSMTBoHC4/fBZPGxtCZPhGJ6AJTyHh/K3L2gk8QUBnIkzQPCGxIpm8b2T4/vB//P4NSvjbGrL2QsbIBQKAHA0CwzBLGsdwFDpQgnL6csFoKSoD3J01QwAHCsNQfJltEYi1CyMIwijEC2YThoCyZAdCM6QfAIXC4/PCxPmMsCZPhUK2lMFZXwbAFCEhg1IHS+IkUo9g5AmBsFIPRYtZDPAI497v+Doy9Ow0yblh3v/6Pw937yhhyK9f/+r/A/fvTHGKr0/97v97Qzaf0Q6+oBRCU0ydA3J01QwAHCsNQfJltAgwB+PY+hPHQnAjOUswHlFNJFaPYfxpggAZCWFUK4SgAAGAICgLAqAIEg/Cw3AjK4IBFT6LESxMlbBbI2N4AgWAeOYxgtDuYIFC0JwoD9BgZBO0INjDMOSAQKF+/DQ9loL7CeDoQgIE6hI5j//B8/XgNIJPOO9uq7RmCbK0Jx2FfUIqgTEWLA5SA//HI+xkhVI7JkSxukPB7CeDoQwwhFNJFaPYOgZAwRCbV4EhgC9FGK09IThNFZJCrNb4BA"
checkStep "eAa4wyAGOOu/35/n7Ehox6b444+/n/f+TEiGr/4V9ff3j/zORIa8uKZ4AgWAeOYxgtDuYo0gUI6IAAkKwNC3EUMwCC3WA9dkixCAFcc+RZKFLEww3CxNckwlG/d8ZUrM3BspwlKxCoNl//A8/PgpI/HCtNIIcRQgMBrCKFcJoAQGABAMAQEAXAUBQIA/FYYgfCyMofhxbC7Z9kMd6l6XqMF6ooVgLViF4qCEHQ9DgpUwgp//CsL4NgCBhLWA8JJfVDJTYkOrpSkgXByG8LIKwdtZDPAAQpBdEAAKGYBhbLAWkACfAUbZCSwiEDfLDXel4VgQF+GYmytgoHPFuZshY3QCgUAOAIVgbEweBBjwZmxCZWenEJ4Vg7ACH4zxpggAZCWFUK4SQBgMACAYAgIAqAIEAsZxQryHdPyUYTxWh7azGeAA"
checkStep "jgGNgeAnf/ns67/tHhBlV6LBggACA4AgBAiA4CgKACBAUqQcAvXEARfFSGQ9D7jMDogwCAtRkEw2A6DoDguArDSREJ4Vg7AyGAOIIZg6CKCIMhDB2GYJgYB0HQHALdUZyaG1UUcSvGfV8BQVAdBMHwYA7JEIwjAfTsQwzRg//A0PKdw8pNFHWKIcBZQyXkKIOZY4h2IcEQYAzBMD49ggBOEwwAdC0FwMgoAiFQfAdA0FwcAcDpTy7h1BXQmN8Awg3v9v3f7D+0VD04rf/+r/Az//TXNYiv+97v+Ds//Pe1gJ+63v/6Pw9//2VDm4rf/+r/A///rXNYiv+97/7tv/v/jxIMzeJAEEQAAHAMAQEAXAUBQIABP8BQVAjB89wyEBC8IA6FoUB6ccI7xQnB3BkNAgOHeh1ZIETShtE6CYhwjhBJfRcywwDtR4Ig6B814xQnBBDcIw2AwwAdCkMR3FlYseTXAzA4rhkW0JRZCw/fA+/k9YFyeCNSUSRHobAdGeM0VYnQtBtCsEQsAQfAre0WTnDYWgDNSz41D8/Pg//C4//A//J4407quHZK6MkUo9wWCdBMHwMAYshvGSaZfjGMGsomiiTsnQZC//L4YSnhhCjFeMMb4BA"
checkStep "mgmgBoBpZ1fv/79vCN0TnBlmV/93v/eH0Q59CUaW93/f+f/2DQLs3pZ1f//5//jQsIUznmV/9/v/3PCxrpCWaW93//+//UFLC18CCIAgBAiA4CgKACBA8HwPA/LMTwfDNHgeBaC49iAI6rowCAAqQ1S5TTak5MRa6VsQYvw8gFADS+i4khhHajIJgyCGVIjhVEWUYRiENe8YfjZAg/NK7Y2j9T2gIqw/fAKNMApLhOCSJooAoHiMJ//D4exGkkHiK4EhcG8/Xg//D4/PB//LIYR3kIBvCcHQ2APS8NgiAWRQ7HzA+FMPwwDGdoPwhEzBMDYLQCgUAOAoFAUqQcAvXEARfFSGQ9D7jMDogwCAtRYug+ApI0FwMg1BRCeF4OgsBAM6ggpGXqTixG+oMFJETSh2DbJ0FwcAzAsQAKXsp4DQBhfBDS+i4khhHajAmLY0h+AW9ANAUcQ7CfgI8jPKgfGKitGZASXiDJvRS6MFoGgPAqCozhBMkSQIr8EHWSK0eYLhuAmDYGAIkS5iOJVB2CsOY2wDAAEEQAADAEBwFAhAA+D4Hg/F+bo5A6FoJgCLwsH7nsB5GQphBIKK0ZISg7AgYO2EZADzC+N0ZYFRShtEmDYGgsCwsApZsVR+obAdPyUYThOJwsH7nYDSUhoBlGGgklIBQKAHAgeBaC49i+KKsAaDpojPK0A4GQ0g6HJFaPoLgZA2LANAExQHEpc6MMFoGgPAqCAVi0hjBIdE+NcvYDyQhIBvCcHAkMAM6g6iGXashvJ+o8JIETSh2DbJ0FwMALEgGAiYochOIS50ZYKQNAfA8NZowgkvIVQcywwDwoDreoBgHEKX4DkwP+oIqQ0AfAUFQnDDY0RAmF4Qj0M+o4MjgWRDWhsn43QSh2DbJ0FwcAoBgIG6gIljyldGmCUDQVAYWg0M2qIf0NguHZK0JBM7x+JbQEVAIolse3AKzMKbXwbgoBlGGg0lQHBFFIolIEdG+NMb4BA"
checkStep "sAawRmEMIO6zXP+/3Ggoxezg4oPf95/fOCiG7tiDh9nu91/tBQZl3KOE2f6+X/nDBlVeXmt/y/af9fbCUm5bZ2+L/v91/uJQZmvtZ///3+X/7WcWPF0m9//f3//vZxZ9UQb2///97//qFTB+stZ///3////WcWPF0m9///6f9PIxZ9Uw4V9L/zj//tRIa0vjX1v8fP+/7GhoR/u+V//995/vbxLtWw6X9/3f///mFv0aBrf1/f/3//rWsIczu+V//9////bxLtWw6X9//zn//gEv0aBivo0g7FKyojgoC2n4EhUCAgiBqTArIsowiEzDUgR2EHQsvguJWepchPQ6OgkTMZQDDkNQbEdSUSxGB+/Dw//Aul0MJ6xTh0GbLGNkAIFgDAaB4sgUB6Q4GhWEuJQGBNLcAx+CxgU8SbDfRcywGBTMgMGA+/Lw//Bys8OZpx4iHCXJiE8KQ2AxNulMsIIQmgVBlCuEUAIDgAAGAICgLAqAIEg/CwfA/A8vwMB/N0cQ3ELvkNAcQQRAhJsiwiCLSo9j/TSHodFbKcMA+/Tw//CWhsnQJl/JRamHMI5LSFEnMM8QbElFMqg5ESLsFQ7AbEcMQWB7agjaO4sFo7RmCbK0JBO+YNEzc+/bg//KsFYFyeCNSUShZO8r5//B+/jw//E+nkAIFgDAaBA9C0Ew7FBQ0XRhFwBBJDUXg6HS04xj9RmSpHhoY8BwxA4//C//ZYXwbARIGWMnZBwgkvIVQcywwDtRkEQGDyIItw6AtDsRwxA7FU6Bao4Kz6gpA1A8BQVAIEklT8Z5/fD+/Hx6gdBvBUIQEC+sQOl//O4//D//hYYRkgXByGAhYkpiJDKp8PREihFDS+iY4h2IQDARM0QZYxUgaA+AoKAcUzBntAdPyUYThOJMZQIIlUothZOrDulICBtN8ZZLwwiZDPAI49afaWP/f7dYEN273r9pZ99/tLC5rjwev2/+fz/3uYMC7s+9a///t//fkxIszalGcvQHBRFciQKBAKGoOBsow8AFYkNhGGjJeKkAIFgDASFAlKkohuNTDuSEJ4Vg7ACH4zBIjg5EWIYfy0AHDOFMI5LihHajYiBW902YMxxkSBXCKAkBQAADAEBwFAVAECwfB4Pg/F4gg1CGVItgsCqy0X4Px+hEApAcAQLAoXgSFevg9JSLYvgSPCBNNYrwDjIBvCcHQ2A4ggeE+Asf4LSFEnMM8QbEQnAzJUSj3AypIJjGN2nMN4YSBiPIDN0OwGBHDgGAKOIihGKuyQQBJTIfAMLwhGpZA//B4/fAxXa0ESpcR3jMF2UsVovwYhpA1A8BQVA8ZxAF9rEPzxHzhUOTIIH0MqDZKUIQjE4/vAxX+L1oRRG7T8b6//A9FW08nY/wshHA"
checkStep "vgGWAvAlZ7v8/3/5vnQ3PF0m9//e3/nPNRgWvpIBCCIAgBAiA4OgLAqAIEAg/A+B4RivB+XYmg/GaO4RgfTicAOIoIgwEWRYRhFJ0+x/JthU0hDB0BQNFFn0rRNKbK0JRHFZVkv5/PAXQi0MPYQyXkKIOZY4h2IKLYUB4IAlcc/wwLbkyJkVY+waiAHCG4QgtBWRYRBuh4xlwgmOowjxgKLZThLVmERVBNZ8/PgLItG6z0UJBQKAHA4gg6CKC4QgtBAiu4YUfigHrHC58Vp+gPAeEIyRtEnMM8QbEOCoeA8gwVmoATBqBYMgvHeEIyR4CBDcIw2AwxIqX5eVfiLIBPC58VxHAjB89wjAROQQBb3U8wnlcC1SCXMja2wDgAev+//ffT3nMl1XLQkABBEAwAARAcHwFAVAECwRLbK0JRHFXqsHTWFAzEgjAc/wGptCZFmPsmQwAHCsigvRnCu1kAIFgDAaBwBBhJITztmHGOZY4h2IgjACDoegiQIdhfC6AIwjxRedZmjUdqaYuopW2KaIkCbGupGgGN//BYrwDj5DrJCcIYgDBM6w3oTB3amRNb4BA"
checkStep "zgGNgOBjX1/99v573Hxerhs+V//2f/nvCBvbw073/ff/9f+fEs3QLvf//v93/5HSweDtIBggACA4AgBAiA4CgKACBAoXgmAKVIOg3LCgoviCLyq43kJRAHBUcxRFhBUPQfHdakiRiGPeYGA/E8gwpKJmUG0HAfPsMRkD3P+/DQUgJMJBmPsmIwhgBOEYbgFACfA6DoojUHWgdPo+R7htE6CYOgZA2LIYE+UICkgZadIVniZO9oGgxAeEwYE5U8/PgoA1SCJkTISwrA3BkNgnFOCIMg5AmB8eQwAHCsNgRH6DcBRXAzBMDAQHEHjQBF1rcv6ewFk3DBPC58VZKQNAfAUFwYAfPsMxjAROouggCGjIniKSWjoel3eoRjMD2oI1jiSqqppkMF6oIrC5W+/Lg//DkTIKQIhaJzomN8AAAJAEEQAAHAEBwFAVAECQwDfAMGw3DPCA6Doozwh6H6CYGg9CEuZow4gIBvCcHgjAqHwIlxBlBEMAM6QfAdOwPBjUc7yRCJgkrxZobNDHKDkUo9wWCdBMDgoFC3MUYcA"
checkStep "0gGwVhBpZ1fv/7/1TLUerF0G93+dyGduGAWUvZb0f/35b+9mCYK8utZ/nt69/ljHAl5z2m9//+//XftQ5tWw73/Zre+f5fCQZ+sCCIAgBAiA4CgKACB4ehoCA+D4Hg/FmJ4vhmDmHoAjsJOXaYqipQvANBkEwnEZMsiwiCLS8eRAE9VUYRiGPewMAHCwnClJUK8/PAhEyJEsobSkgXBuDIbgHJ+GAeW4IAK54+By14UmMFA//DYPxwmiQtECNoOg7C64IRmGJ//FIpQ7hvPZFmPsmIwhgBOEYbgVEWUYOgZAwsAHakmhvRg//DkO4IRLhQDCq4GSOhUGdPyUYThOJ8pQuFlJUKE265CWIhVI7J0IRJF+G9/ngUGjPSAkCwBAtAgSFevo+huAmBUQISwrA3BkNgiAeW4IgwAmDYGQOBBDcIw2AGdoPwFEdBMHwMAAdQcMCFUkULKxFk3DBPC58VZKQNAfAUFwYAfPsMRgAROYshfGOBZNiSZe9hsdokCsMg//FkO4IRLhQDCq4Gy7h5TbKKIcB5wyftZDPAAQQABAEBwFA3LEVA4PgfAmJ4cJ1UUcyeibADHSBoFAIXjTZyUAsDRTuHGJdqPMFoGgxACEENIpQ7htE6CALh0kzzLMLwhm+GZKsp4hxVj6DGD47hlJCEIyB+ao4k0lRDGO8Y4v2shHA"
checkStep "3AawRmCMIO6xff++vIgox6zg4oP/957fOCiGrviDhtvu/0/LCQZl+KOE2/6+T/nDBlV6Xmtf7rf/3/iCUmZfZ2+tv+9//RKQZm9jX17x/v/9vIhoR3PeVvH//+/fkEiGd/53/+8//v/NLZQm9nf/3/6/7/3MFMR3L+iSDuXoIjOCiKYfiTESJAAKGoOBsiwiCLSMPQBGZTcAx+C6mY5lyF+Ap7ASOxkBNMQ2AdSMHQJFOf5/PA//D4NSzkoHPFSbstY0QCgUAOAoFgzCSFoDhbEaR4mAzF0swBE7L0RTiNbqMHAWAI8BHJgiI4/vA//HIzy7klGjLeIclISwrAZDEqw3iGDHWCCkJYVQpgLBFAyAIAgBAiA4CgKACB4vA8HwPA/LMTwfDNH0NxyLZDoTgRHmHIbi+AfE0FwcAzAkVQVGYWgDNSzYzikScQQYC+Ph//E8/vgIN/WmHIJxWguHZK0JhBOmHoAzWgpIJASB4AgWAQvANB8eRAE9VUYhwAmLYBgOF6DElQXAzBMDweBBjgGAKOIihlQqGxBB1FYKF+/bw//DmzMhZBgPJrDmCUDQVA+dYBgwHrDOsEJ4Vg7AyGAzFEcyZK1AOskUYLhuAmDYGA0AQxBRMUuwHILhUNSnEG4orkzX2UZEjkayvxeCHEUEQBl//IElYKyUgaA+AoKAYWgfHO0INjNLSKpjmEb2UZplIZi8xbAHEkMQ/h//J8RY+0miDL3OmN8AAAlGcvQHBRFciQKBAQxA1JgFFmHoAjsJ0wYMxThEApAcAQLAnFkKQLCoUhEN0tZawViIBvCcHQ4AfOg5CGdA2yIzn+DLaW9EfpRjiM2n8Jo9wWC7LOFEEITwqgSBXCKAkBQAARAUBA/B8Dw/CzEYtw+hyApAcAA9C0Ew7FBQYtwDj+GvCcHgOBGdoPAHEsWwcoFN7WMDANAUcwSoyA1A8BArFEUQDDFCKDMUY/wshHA"
checkStep "/gGNguBjX1/N9v/5zHx6rFMeV/38/+nffErvWw6X9qc3Hes8Bs+ZCvX77BPVuyWGgM9a+etf2obfgWZAWUP971+fz/9r+hK09TISAIIgAAOAYAgIAuAoCgQAA6FoJgSFiD49iAI6rowisK+NZSEQ1AFXcURYA/O03RnGpYkoxjHWCQHAbpUOyQOp6UMTNAjB8Iw/fA+/HQfi5MJBedUFJ0h7E6aophFA6UARLMMg+J2I1gYvQXhdCaFYJgYBqfIRDAuyo+Cw/fBKzMKzxoQC9I6OojhHENICeseIkzXl6DTBqBYMgvHeEIyBjUEuJGR4iIBvCcHQ2AQRA5DUNQYA/OARLMMQyE5IcGUJGAUuwHIdHwyFln8ZSmNHj0BS6y//D005PSwj1Dhc+qUfYKQNAfAUFwYAfPsMxjARO05Q3FA4/PBZP2Yc0aY0+saUbg6ekpwmCdS0RxlK7xkVxkI5b0P5/fBdF2JUbwSAxComieNqRZThsK5LCJ86oKSoD3J01QTDSGIahhBE4xrL1AMGw3DPCCX0gQrALBELAuyQ3KrniC8eYKQNAjB89wjAROo/gxN6WJ0IdAIxmmRhE6T8eIcxMqZDPAAQCABBEAwBARAcBQwDfAMGw3DPCACgADDofiNS/J2L0VYngWBWCo+BdnGLUiISwrA3BgfH6cghBtC+TUi41RVE3JghBSmo7CGo4+iqaeo4Ya2l/E7H2JUbQrALBYuguTjFKRMja2A"
checkStep "ERGHIOBp59KS9odl7Bgo5zu+/7/CoYv3OAftQ27fvff3HWv7A81QLv/7mtLVum7BgodXKTgAAGAICgzAuAoCAAwPAlFMqwMBNHsEQsAQvAJBcqwnErIsIhzRezoqjZKaFJoB4ThwIS6I0D8/HgmQDbSW0jolQ6hQDqD4uQ4hvDnVCrcQRGEFSg/NKrESolQoB3F8XBvYkLSAnQCrLjRUyo3xNj1FbI2NkAIFgDAaB45gFD2O4ihUIOeA6FY1gkAOV4Ti+ZYYAkDQZCJIksQksGCnLiCkGp2gWBWCIWghQmsxnChRcuYdg6AGE4ugOOyYpsCkgAA//DYryBnUf7DifMBJSYEiGCTL+lo0hzFrDOrEW5giMImeoQC8sw1BXRWHMEIGgNAeBAGG4og2PauohGkDwCGvUkgwBHHoEER3AA8/fg3ANQ6uck4TRLh0DhGUHwdBHp80phQ6tzFRB6KsTo2gWBWCIWA8vRZlQCtECNoOgBBuLgcAepESYahSHOXggKKv44lDDSUw+AdDA4/vALZ2k0EKgjCSa3knYXwbAFCITkGFhECXkvIKw6gYHPAI49+m+v7z/bZSolb237b6/uP//XKRmepf/7t/7+w6Vlk1fI69/3+v7Dr3WSW/hIZCEAwAARAcGwFAVA0SQdADCA4HgyCmJYJAHBE6pMgXAIHgXKxHmWI0TZgSG9OuZkCwBAtA8cwiBbHcxQKEHPAJB0PTHHlVgmOe6wlNmI9YolSakdC1GsEI+wZlwKHUkBx0DFSgnFOCoagfHuO47irIGSwwA/EU/wDOZwcYQiCaFYfguBQ7G//B4/fA7CeDMNYrQ5jhAxAsBwLAYYgjCQOALY8SRQkTBTL+l4cR5juC7E0KwSAxCQOAvUiPMtQpDnL4wgRQSUw+AdDEUBg8Y8/Xg//DskZTSToAOKIpdTfhdBvBmGsVo8RsjHA"
checkStep "HBcJZkDOGK+v9/tvaDAlxe7Y44/ef3/6hAUG7tjhj/79f/rnCQZs3OGO+v/39vmIAlxe7Y44/+/3/KqAUG7tjjDf/7/O9HC8uITOOO+9///37NEhx63G/nI1/vTvNA0Cfdb8fm0e/O/HCQL81tx/ZS7/78fKAtwX3G/nJ93vzfiA0Cfdb8fm0//O/oCQL81t53bCv/tveIwXjF1mfvJ9//+v3Q0AdvzKqQIDidBmeoQg9B6GAACV4hgnC+ZJ6h8ZamYpmFD2O44BIMgVCeToTgRJmToYhAG+WIuBNXcvRNGSJIwiPEuH5/fBNECXsgoAxHkhGaHYjgjBOgA8pQuFnJ8hw9I5eM+xsHBdIogkJ8/Hg1K1JUsQAD+/Hw/fB8/fg//EsSo0wAkuE6IIlgiCKGgCKm04/gJG+WIuh+FKv44l6EKgZQ1/fDCXM7IIQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhA8XAAeUIxAQnAjSMnw8AZTkkSaBxcsJSrIhe0PRsLpEYtgwI8//gRP9I8XxeJ+/jw//E8/Xh//LsioAxHkhGaHYjgjByKgfFm0osgRF+J4kjCUu4oVkeE2hpwD4/PD/RKNMApLhOCSJoogkO//boIxhkSG9OuZsuYDxuhEApAcAwzBbHcxwxDItgaM0vIcRUgCEDNsRwxA8rwZD/E0CCTHKKEuoBRRiDJPAAQFC7CUIw+AdDA8QwTBNTsYgOBmTIgx0AHDmQUK44wlgCACAYAgIAOD4CgKACB4vAAkYAAK6IFU0gDTjTWRodg0I4MBpwiG0xpLhiCdG+OcWJsyBFZQ8oAxcE6pzwKCHDkVAfKcmwepVAdEOFUyo3xNj1FbI2NkAIFgDAaB45gFDuYArGQnAzJYJ40ghQDNcMYCxZlwKmeApFc/QNGdJYziJZ0vo8xKgODFIGaYjgjB0LxtHJ54ngWQMdwYJkO4IxKgnEDFmGMh4BA"
checkStep "JhFJBYEOGM+v+31vaIAlxe7Yw4/6/X/apAUG7tjhi/b/f7AzAQZs3OGO+v339vSIAlxe7Y44/e/3/KiiCG7tjhj/7/d/rGCQZs3OGO+v//9vWKAlxe744w3/+vjPhypLykjjjf//9/+SDIal3OOO+9///73NEhx63G/HJ53vjvhA0Cfdb8fkk//O+lCQL81tx/JS9/D0NDAtwX3G/nJt3vzPhA0Cfdb8fm0+/O/IKKD81tx/ZS/978bIAtwX3G/nJ9/vzfpA0CftdBKEAA+WIuhnC+ZJ6h8ZamYpmFD2O44B0zwiROnJilaPSWooQDhrEnVOoIDipHKkIUBIMgVCeTIBlFO66RzF3bUjRTNH3kE0uNP94EhUCUQx/BTM+/fwsjfKLIKQ8BZoh2B2I4YgDIAHgkkynC3jAOKo9jFYOMIqD//FIsxsniF3L2gk8QUBnIkzQdCFqMakzR4/PA//D4dyDBzP85g//D8/nA//L4/vBrEKNMApLhOCSJoogiBogi/DmYIXhyLOe5hgkTKmIelNIiKoOh//I8/PhZH/UCCkJYVQpgjDXCKAkBQAADAEBwZAXAUBQIA/FAAonhEUadpKj0IOG8R47wZlwKygY6hCJeUA0JwcCzDkNRSKpFEzxmItiE6RKBgjEC24wgeII0y/fGCi0P5vy9iNIJPEVwJC5M0jQJIlGpyD+/rw//FCpkYQtKzU4/fD//dw//H+/DxKiCEfQGaYjgjBHSKZ074mx6iNE7GSAkCwBAtA8cwiBHPgkQycB3Pq10Y8kywiwKHUkBx0DIMg0CufoGD5KKI8TpAxQDbEcM4QyDgDO/7v/7/fvzNFZiv+8v//t/vdg2YEN27z//6/+/B6aTRm4rfv7v/7/fvDSFZiv+9v/+v//9uIVkJ+63/+/3+/2BWkR0Yvf//r/7/HobRFZiv2uAFCAAxN8UQ0DNTsdASQprHN1kE0TPnIeVsgoAxHEHDAHFE1ZCRxi7FJPEVQdixCBByEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEg/CAA0LgEUadpKjZKSjgzEkCjocRDG20xpLhiCdG+OcWJsyBFZQ8oAJpEzRoHpEAHJEapzwfl7FbQciQPiyArIcMQWBAAMQKfTAlkp9KWmWA560fl7FbQEVwJC5M0vyjOFqiG8Hp0wAEdEUUgqFSMoHXnhTBlM6dczYdxGidDJASB4AgWAeOYxgtDuYIFijHgVDSCJzFoTg5EsEUeppBDhKQ8BZohjBTIOrEW5giMImeoQCIMgEUW4orn0Cau4ej7HqxoLhUCgMD2oI1jeII0CBV8/Xg//G0ZIIS/k7FbQSeIqgTEyZoE0riCEfQGaodgNCOGAOCY6g/Nq0AGGIzgbIOS5xlDDGBJ5joOw//A+/XwEiwGzeuXsBJ5hoCORInBBFcUQ7HqWMw4VxYhSDDQ6SojgUCKKAGGIzgeIS+oEmpaCto8GOW4ckgKq8oACFB+/Dg//D8/ngJEdGuXsBJ5hoCORInBBFcUQ7HqWMw4VxYhHA"
checkStep "QBOoxCBGOOu/35/nrp4zGMZ444+f3/fOniPbwkhjj7/f+/5bK+sBTGOOu//9/n3p4zGMpkhDAaB45gFD2O4ihpFSho0BAIVgbEuJoYgaPGXY8jFEutQwAbDEfC03RKGLAc+RxCBMckwlG/d8ZUrM5OsPwDB+/Dw//A8/Xg//D8f4eYotBBhLyEsKoUwxhLBFAyAYAgIAODoCgQAMMQ/CIen3AhLmPsmQwAHCEfy7JWA48T8iQCRBid8AQgz/e7/uP/vlJFWq5P/7t/7+8/fpMYyl30ClOAAFDU7x4CjfsgwtFbDAAwCp4IRa6RMP4/Q6hQDqDYQgPEyl0XoZyTheHrL2NkAQLALGc8QqA3EAOKIqj+bSPoOgPExHmf8Q7/W3gHDZCWFUK44wlgCAZAEAwAARAcGwFAVAECA4HgZCgNLMCSiCB40DRYjoB9IaJkeI0gBBlBWXshY3QKAHA0CwzBLGsdwFDpQc8AEvz8OvBgFLKCpImQLCNUG4h2/tHDzHWTE4wGAvAEMwhAbD0LS8JvngNL+7I3xWhWCpHUHwgA3FYYgfCOMYEkEFYfguB6FYWg6CKoA+h4/PA//DYXwbgTBTDiP8wo8RsjHA"
checkStep "RRGHIeAv/7mtLVum7BgodXKTgAAGAICgzAuAoCAAUWwSAxCAAgBSHXupEQJkSviEDHJ+UMt4XiSHOXIqkRQoJgHFvH+3osiXVhE6R0SI9QoB1BcXwfF4IljOOQFeYaxvEnL4YhvDEUxRn3D1qE0g0eO6EeIGRJjeH3MWXshY3gDAaB45gFD2O4ihUIOeA1fcdwVk1BDBiBYDgXAghBOKo9DkDwCGvUkgwBHHoEER3AAxwQtLvqEJTFO6F8/Hg3ANQ6uck4TRLh0DhGUHwdBHp80phQ6tzFRB6KsTo2glAiFAZGQOAvU8qKkw5ioAtECNoOg7CQOAvUckSCCYniHNmXIohOdhHiQESohw0ifJKd4cBfSEUpxw6gYHPAE49v3+v7DrXeSW/ho3/f7/uPse9JL9FykJQAADAEBwZAXAUBQLB1BMIAgfAKLYmglAcEQonyAeBgcAepEfYahQPlBKZ074mRKAHA0CwzBLGsdwFDpQc8AOCoagrDuiYIBHGYfgZBdV2KU+YIQMAbA8CAGGopjnOQCCHc0N4xw0ifJOXU+YnQtBtCsEQsAkDwLl4DTLU6w5COMYEkEFsPQ3A9CMLQQFIlCsYi8Y8/Hg//BskZTSToAOKIpdzegdBvBmGsVo8RsjHA"
checkStep "UhDwB4IMIGaSbfe/3Bgox6zg4oBd95/dHAyEdPDijm03j//LBIas+MIOaSff+/fFgox6744w3/+vT/hAvLykjjjf//+/9eDRYs+OOO+9///37NEhx63mfvJ8+3+6hAfNWUb+9m0v/7/eDRD09t53bS//v/7NENQ3v+////U5ePzAiWv55f/9/zn338Ls+LQn/93/Pfe/7vw6vAd+3f//85/t/C79Q05f/9/zn//CMs+LQn/9//Pfef7wwePEd+3///859vED79Q05f///zn/3PMs3DRn/9//Pf+/PxwePEd+/f//859tDDr/C05//9/zn3/PMs+LQn//3/Pf+fLxw6vAd+/f//85//EDr/C05////zn33lMs+LQn////Pfe/byw6vAd+////85/tJD79Q05////zn//oMs+LQv/93/PVu3zMgo1b++3/3/U5ePwAimf57f///Tl79MDIa9mv/33/PVu3DMgM5e++f///U5ePwAyk757//9/Tl79MDIa9mv///9PVu3DMgo5X++////U5ePzAiWvpKE2HobAAYlg3EeIIlgiCAwKCLS8dwlJHQsvQiBmMgNCAsQaUTckINJU6R8hYegyC+PYihRFKWIgh9SMpxxGXc0Ki//AkZZchvFibwzE+/HQAleFO6oVk//C8/fgmJRPeKUyo3xNj1FbI2NkAIFgDAaB45gFD2O4ihUIOeIVgbEuJQgF9L8hw9I1JUAzgKH24TiRVS75bh4GCqo8iwBAJZ+/TwCiCEfQGaodgNCOG4Ai//F8/3gGChLCCkJYVQpgjDXCKAkBQAADAEBwZAXAUBQIA/FAgfAmJo5gVEWkIxgNCOGQ6C/EMPQ2E9IsDThHdi4UhRV+g5kj5PSDqVkvBAjp+/fwfkSDDQ6SojgUCKKIpj//I8/PhPCFJKZ074mx6iNE7GSAkCwBAtA8cwiBbHcxQKEHPItADDcDTROWA8LYLQUAtDsRwxAY6gES8GwPhiERBKN0lQHBpEUUAeB5SE9CsawCAJYE+QnCWLIXiqG3DIog0F3D4nglT3DYskZOUWi3e8/XhRNxRaYIXiqG3DaQwyAHEkMQdB/KUQRYCVN0bhGPGL9LgCIm5A//X4/PD+/3w/fH4//D//hw//I+/LB+/Px/fK8/vi//Ww//L+/jh//Z8/Xj4FsWQuEVNuHQQBpLuHwkGHbcyRBKzfkGkCI4tH+/7x//PG1EHphhcJqacPYdAPTEURzUlXc8iCIUWC+/zx//QG1EHphhcJqacPYLA/Esc6eAjlMzhfNKLxbP4//G//7w/fQ+/Lyom4INMkLRVj7BNI2F8GQhAaBVkIcxDAGW//7f7+wZVjk1fBa9/v/97Dn12Sf2Mhz/+7/uPvvnHL9FyO/7v/7+8+vmUIr0/8v/+v7z/7aShla+z/+7/uP//dKD0M7P//7f7+wZNh8sGK78/v/97DnV6yANz+3/4+3rPcWxF7ND0e//Lb3+wZFXsnOC79/v/t7Dn1OSW/Fo3//+3vPcWvL5rnCUhw+AdDAYlgHCKKAsIx3BXmkY4WwGidDJASBoFgFDSF4mAdCMnQAjpBOGMhoUwxhLBFAyAIAgBAiA4MgLAqAIEg/CA/A0cQiB+U4Mh9SrAUUozw6iNE7GSA4AgWAeOYxgtDuYIFijHg0C6nI2FgTj+SaUnnpimaMpgOoXgVDWAIBjwH6EYOhPFOT4/PA//DglBSG4XhCKGnoInbIec5/vB//PgJNO5g2QOn56k//Isro+xoEJoswRXPyMg//JEK5IxnC3QckyjL//V4//CFCu/c/o0wAkuE6IIlgSa8GwsAbWMJj+F9NWBsVoAxHkhGaHYjgjBw0BJk4NgfI6lIJH/E+EMNoNRphuE6IIlgiCwLIXiY1AFQQQBBWGY034TQbC0LxtHJ5sZRSJTy4ng+FKgIEklTEmg//C8/fA//J4/fB9F+EcK4Wwug3AiQwPE9SkkjfCfCmGMh4BA"
checkStep "ZxBwBYDMIOaQXf+fDCgMR3r4oY/37/+LrAiW5tijj9/t9/vaDIas3KOO2/3+//SOgoxe74o433v/+blAiWpvjjiff//7vVCIal+OOO+9/7//6NAlx674443/f//b0AiG7tjjjf////veDQZs+OOO+/37//SOgoxe7444/ff//r2AiG7tjjj//97/vbDQZs3OOO+/3///SOgoxerCh9B6GAA+PYihHCGE4uAAUWwoCfHcZSxCBMkYgJDAwKslMPg+jUMYFRBihGaHYjgjByK4Ai/I24YTCTacxJ8gvFibwzE+/DQAleFO6EeoZS0jnClM6dczYdxGidDJASB4AgWAeOYxgtDuYIFijHSF4GhbCkgQ1BFDU7xCC3WEry2KbEIOgTF+kIjhvFibABFkMh//BsWpOhiFCYw/fB+/PQ4hlGXJEqQ4ACK4qjkJ+WIuB8Mx/fC+/XQrh1K1JUsQADm04iT4BfLE3gnJKvwak//G4//B//RApqEy6/fCUz6/vC+/vw/fGCPEuIIQmgVBlCOOcJoAQGABAMAQEAXAUBQIA/FAUWwoCNHwNMF5kkSaBxcyJsiwGBHDYUlPYSDSOAJdyJES4jQJjeH3MSAkCwBAbHcxQKEHPIMg0CMMwNMF52C0gQ7AbEcMAgNJuaJoQIh6L7CeDoQgeIFJSPEaQdADCgcJqaYTCJBsgyGLOKcBJkw9gdBvBUIA/EUdIKQRiwFPAC49/v+v7DnX0S27hIVIsPQ3AA4hAA+O4ykEDAwKslMPg+jUMYFRBihGaHIrgDI+jYjztgmJRPKZ074mxGidDJASBoFgFDuY44hUBuJQ1BLIcbZCxjhgAZCWFcc4SQBgMACAYAgIAOD4CgKACB4vAA/A0cQiBIMieIRDSPEawgAOTI0TnhVAlM6dczYDxuhEAOAoFgnDWMY7gLGSh44BIMg0C6nI2FoJnppm98YolQ6hQDqDYQg7C0LwsABVcDRlHwwAjTcDTROpUkLRJH3b4/PALZ+6tL4NQfjVAPMKQ8BZoh2B2I4YAM7hLRiQ8YYPQLh0DGEAbtcJaPwug3AiQgfIO54ogGMfCmQsC4BA"
checkStep "fBcoRGDMIO6xff++Dmgox6b4w4y73P/PYCiWpfZ+uLv/dX/QJ3sIal57u8+3//jpoF4z2m/7373/7/ewNbgWb+vfv//v/iaBas+t5/+9/9/+vHczGo1m/73///7/oWgGr/5fvL///+/zSBT09n//u8+/7/7p4zio9+/rH/3/7ffwNbg27/ve8//v/DC3sBa2rZCgdAuXIDipHKkIqgnWORI1FAQdC4Rh5H+cYegCMymQ1U3jA2XpqlHbqrZYnJhUFxGAvAc6STLrf+/DQMimJRPeKk2YbxohEApAcAQLAnFkKQHC3I0iwNB+dYugmFWJ4NhDI2XojmNV2A40lmWW/A4/fAvTeIY+R+iEKfRqg4kxLiWJZCWFUK44wlgCAZAEAwAARAcGwFAVAECA+D4HgHF+XYmg/GaOAHEUEwvCrIsowiEa/4/k8NachJXqWg//C0EKgj1PKr8/fg8FRamH8FpCiTGGeosgRFEzyoDVFkVwuGVZkaU2RjYkUT+Nn9Ewh//E8/vA//N4//BxISAkCwBAtAgDCSGougiA+Vofm8NacJEjMV6RIKGfAM5ymKbH1u0mQrG9Gw6HOWo/0/fEoax//EyXcY5LSFEnMM8A+d4aaeiXHVRsBwLAdN00wpLNtM5CaAo4gIG6NAZT5oQ+iYENhC4Y9jyKcUw/p8FEgSXJbqMix/fF+/vQMiWfVBeRs6K2xDgBcMM4bGv76vMUD5mtN+mvZsf+fwUkJW/24b+mx+9/BTRmY9dvQUBnIAAqTAzDUgR2EohB2Xpql6aqiMmoZS0jnCpN2WkAIFgDAaB4sgUB6Q4GhWEuJAAgPVDbSWkQJUS6geGLAqgY4hTFmYIuhXLVTS2dW5gyTgeAmAYHgMImeoQinWSdJiGKC4NhQMfG+i4khhHmYAgfHqfIDm3VY0F//BYgRikMLPgKdF3bu3rjqIDBiBYDgmWibUNJTwqgSBHHuEUAIDgAAGAICgzAuAoCgQAwfA/A8vwMB/N0cAAAoC1nm0IRa6VsQYvQPj5BLA+i4khyCOVYUhAU2xEO57wetzKhVeC0DwEA7AkBx0DFS80SqLR08oAFBsIR+mbBVQcywwDlFMqAAVD8dxCFDJ8uC//D4/vATCefV6Ku3cvXHVRGCEDQXDLSuFkAIFgDAArGgDC0jAdckxiWjTCeX2rIUS6gvIVQcyQSAnK0PzGD7YM5igCG4EOJeyZlDKPB6BYCgdAygY6hnWgqB+dYIhtpUDwBtSE7WedUFZIguGaaALZu/0M6WwnhVXxOeAA"
checkStep "mRGNgOASAITgAAOAYAgIAOD4CgKAANBsaQcATFYZg+DsxQOC5kcJTZlUELAUwAaWgcASH4HoBPKPmnosSKiFCRG8VQ8A5IQOAvUSZcuIKQJgnA9AMBwOAfBALDkMQ8AcsgmFIHgyEadIZhlWzOOXUQINyKDHIMVQiFkDwLlfElVSRcwo2xaDVKUwAAyBYBjXKG9FlYaxvElOcuQDl4FBPC58VZKQNAfAMGwyEBC8IQkDaWULZYRsDBe/7d/+3L4jPHRj1/9f33F0f/P+4AN2bJAkJQAAHAMAQEAnBcBQFABP8BQVAjB89wyEBC8IAaCIOANj2D8bwEA7A8FglB6PQxjxBlBskQlCFM4Ig6B4bS30xBlBsBwLAQ6CHF8fy3EpOcHCOQYqgcAWw4liyEw//A2D8b44UZvpF/SKDceIIRkBfFEPQeBaWY5jiH+sgSHwxCPhkEC8/Hg/PbyaCFw53w30wpHIKDsHYcQsjHA"
checkStep "pBOwRjAMIO6zff+uLIEoxezg4oP/95/+gQgG7tzD+KYah4BqQo0h9B6GAACYoYgaPeIYchxPWQ42CsowiEfHMgylJzDkNhyF6OIWCGcwkBNMwXAFMoEl//A8/PgwDNTie8UItx2iRDJASB4AgzC6Q0CJTwqgSBHHuEUAIDgAAGAICgKAsMwaBbWEVyBS6BYqlORO9wjCjTN/x4kaFvHCP8jI2xDACajvZ/+9X/XhUIz8tN+m973f//QyIsz624b+vf/97/IzgepfvjRlr9/tnF08FKz0CVIU6w+AdDAAFDU7xDBLIcbBWU47gBUuMhBHMZ4zwTh0GbLSAkCwBAtAcWQLCIOgFA6UQRE49jmF7BWIEZQAj4DLNKB8EQ4gTBZCWFUK44wlgCAZAEAwAARAcGwFAVAECA+D4Hg/FmJ4vhmDg0B8sS/C/WkjwsPffUONeyKgSAPB6BYCgdA+C4RhvB8rg/TPJmHYJhKFKYosgkEiHIvAUNw3FLUMkgMSe/g4QEYx/fA+/HAtg+/LwKgfDvv++MEIGgXAZJSAkCwBAtAANBEHQ6AJGUFA5kIuUXlzpLAkEQ/M49jmF7BWIEZQ8g4JlAeC0DwEA7A8FgkBKC4Xh+Z8DRAqnEZJskQlCFMgqBqH43hvLGSQcIvgkdypRRIApL4OEwgD//HY0zflpA1A8NRAmVA5VundeIIRkBfFEPQeB1PkBDdHaX8q4TQXlhAxAsBwLA+ho11TisExOeAA"
checkStep "qRDwBIASA4AAA0hwNBAA8pKb0wmkFhSSH8honxCgDGrNskQSAnK8mQcDvAUWpWxSjSA9AMBwXAKC4XhVC+W4FgzFNGskg6B06QZiGCFDsBwLAxNsvoWRmgVBlCOOUAIDgAAGAICgzAuAoCgQAgmAWNIOgpCsMQ/B2YIHhcSukpsSKiFAKYAYNo4laD6XimFSH4HYeiAKLEOPEkIygvCiHIHByB4lSKjzFRBKB8EoHgJA2B4LAYZgkBiHAYhn4laDKgjmFSWYp1sjWKpRqbktYlhDEmKIxCyB4lyPiyKpIOYU7YthlEqUogB87w3FDJiSMEIGgXAgUHWDaeZ8izDBJiM4rg4BgkMW4pgXUi6GZLWZYqg3FoBgIG6OAjpWNVWZnRMipA+AgPFKTEj4cRLkYHPAG49OGVue/2eOQ3TEt37Ye/KNb95ArPRmevj59r3v9lKs+MYSCAHAAAnFkKQLCwqBxBc6g3FAgPVZjG2ksIUS6gPE9MWAcwYthkAWJ4cB8+Rzi9ALEiMIewnglGlAeC0DwEA7AEOASGo/giAeTQYL5FUWBazwlNNL+MkGJbxKDTFeV8h4gRtDLJAQ6UrT1O17UBJktwXBHIUmgiJvK+EkIJzyCixFFDGCEDwGAvA8mQcD7L4oATNOFsWRAj4DZCWFUK44wlgCAZAEAwAARAcGwFAVAECAsaQcATF8uAQ9SrBdOUbQ/S0swPQJG2DEQZhw5hgERG8VQ8A5FoBgYJvKc64TQJgnA9AMBwOAfBALDkMQ/BFBEPQeBAL8cOUbQBc0sQyiPDtUSjU3IbxKDHIMVw7CxooBg2FvKYFkLcvK+Ecwo2xaDLJUpQBD4IgqBqH43hrD+u4KihEg0F8mxdIANAUcQEDtFIBkBHSC5/PAje+rMFoGgPAqC4biAMg4Qa34/fAxPiqtL4NgCBiQIJk2Msw6/vA/GyWsyIvy9szDBJiM4rg4ByLo+hMYOQYqANAEL5VBrgcv8VxnghAxAsBwLA4og6lWDaepfJZJOPEkwXBxDkXAWRahnCeC4EfouR2CHIMVw7CaAIWyrCWB5e5riPBxOeAA"
checkStep "rRDmQdBGOMu/+hzeThEMZ+a44w+dW+3fZ0NLimhjj7/f5//QLRYl+OOG++7/bvVoogV674Y4/v/v9mkQEW5tEAKB4AgJA2BAAOLIVgwB6Q4GhWEuJIQgHBicASGo/giA+VYlg3EKWIghvFibQCI5NAjTcOyBE7LguA//BolSakHC1NyWsywBCTF8uw8DJWEjC8/PgEJJFaPslQXAzBMDw+i//C8h4gRtj1GWSoShCG+PwvDzF0swKBvJcAx+Ctp8F0ARrMMHwUBzPA+OpBjCY+/Pw/fC+W8gJLSeEnPk3IfRtkgAZCWFUK44wlgCAZAEBwZAXAUBQIA/FgkB6PoIAHLMORXAzAmc4AhpCSsQfAdA0USXA5R4wQUgJHpIOYU7QlCFMgjFSyQYA6Dooz9gxJ6CYGQBh6GrMcgwUBvLYug+ApI0FwcAzAo3gNKeM5+EnPEtwIlYERBKI8Aggz//8hjC3ZLjD0Y9fv33n3+8GQTOQj9+9+ffe7zbgN5AN273//8hjP/ZhGZ91QkAQJAHAU3wEA7AcgwUBAnFkKQLC3EEIQkDmLYfxEi9ABByEsKoAgAAGAICgzAuAoCgQA+LAWGIZg+DKC4XhELiRB6DAA9G8ggwP+oYHilLGlxqq//AEHJpTwj1DXNC58Vp+wUgaAqCIQgIH7BSK0eYLh5AglL8LTYjsLxRWPc1o+gqACEIyxegDG1OWbYJhKFKYACDYugOBGloPgUH+0BA9G0dQxGC/4jidIiuY5iRZqc8/fgkOBPWPc1IkzXl6DTBqBoKgABicsHIpQ7htE6CYOgZAAQvBdQEdxyFOboagfHOGBCjojhHE8/Pg//CE24BTWk8IOfIvR2lsEBPWPc1IkzXl6DTBqBoKgxA+eYZiABicQ3pJE7BeAA"
checkStep "sRDmQdCGOMu/+hzebhEMZ+a44w+dW+3vki5Limhjj7/f5/fSLRYs+GOOu//l//PtEhx674o4/3/v+elQgW5tjjjv///+7RDBas+OOO++//7/BNEox67444///v/u3gQG7tjjj////+fdDCZs3SAoEgDAmAYHAA4sgUBCHoDhbEaR4mgABeEIyBIZg+DKC4XhVCeToYhAG+WIuBJgAjTcOyBE7L4aB6C8/HgWKpReIU3IbxKDHIMVw7CzPkYRMKwHF//DIRSSh2DbJ0FwcAzAsvw/fB+/PwHiDG1OWbYJhKFKY4/A/OMXQzCrE8mwBE7L0myXQDEtywcATFM/goFu64bh4Gkog//EkvYtSdCFLEwAtkciJGx4CfLE3gsU+/Xw//D4/vB//RIGRtkgAZCWFUK44wlgCAZAEBwZAXAUBQIA/FgkB6PoIAHLMORXAzAmc4AhpCSsQfAdA0FwcAsVJKQ8iJHpIOYU7QlC4YhkMEGg+AK6cPYciuAmBUQouxKDHIMVg5C6DkiQXAzBMDAbVWpUQIexDgCO//zHOKcnVSs8GT59eff+7zfAO5AN2737/95vP/B6kD0Yvf//zHO+8mVas0HT59/Pf44zf2uR27MIJAUCwBA1NMBwOAHIMVAwZBpC0iwNBBCE5g5C2XMhYPQQgMBrCKAIAgBAiA4MgLAqAIEg/CglBSGo/giA+VIxiYUg+AAQvBPII8jPK2hY5iRZsq6/PAxRS6E8Y9wVjQOfVqPMFoGgqACEIyxegkCtH2SYOAY5C/yE2I7Sck1DXNqPoKgABicsH4gRtj1GWSoShCGgwAmLoTgRJ6DI1hPdAQvBdHUshwP+oYHioLWuYUm//D8/ngkOBPWPc1IkzXl6DTBqBoKgABicsHIpQ7htE6CYOgZAAQvBdQEdxyFOboagfHOGR0CDD0dgTMuskdhCWyKldB//D44SYDhWyuwJGXWyuwTIkoI7SPiuD6Y4BBFskVK7C+/LwxlwGCtkdJLRwj1DXNC58Vp+wUgaAqCYMgvHWmIQgIH0daCxegHA"
checkStep "yBW4kBAyEIAg9XGAICgNAuAoCgpFCG4QgtB6FBcUQ6AxD+R8doEQPAfB8oAOqIdRgkyC5FePoFALDkMQ8gfERJIwwhx9zv/ePUUhsS/z/f/PPN790TZvFWO//9/90s3DUl1XY58/3/3//eg0cENWf7vsBwLATLU6QwAHCsNQvIxnAAYRBM4AAUbJ+xEkgFLNSM8d4JQPATAsDQ4AtF+ME94pQajtFjGSAkCwBAtAcWQqAdIcjQLC3EALAkOgiIQQBBY49TfhFCBJiMIgR8hlGlAeC0DwEA7A8FQ4AOKwUjTBrV8VQ8A5FEwAI/F1FIslEQc/S+F//BYcQClPEmYEfY+RFicHzLsPwDhTBZCWFUK44wlgCAZAEAwAARAcGwFAVAECAsAgjCSHIeQ8kvDlA6BYCgHFwhBRdEkw8AWLEPJ+QFi5FZJcAQLAwCApDggCyXy7n+CLECSEZQ8g4JlAeC0DwEA7A8FAOKY3TWizDBJ8VQ8A5FgGAKOo7gYJGcUGYKQNAfAUFAcsQUHgiIWjo+nXfa3YfJLD8/Pg//CEfY5y5mdBvBUIQECLW0mhlBOIouALfkZSRqyAw//BupE2I0i8LlBYtQ8k4DVIydMvQ3ABN4HSWinExOeAA"
checkStep "zRGHIOAyEIAgBAOD4CgKAosAJBkxgAUOE49UIhvD+C4RBcEQkEXRyJMEIGggBOEI+k3ThEcAQLASCIjhtB6F59UUCfBg6BuO4Ky6ghAxAEMw2A9i8eKKRsDDevv5/7ew4Na0nVY59vXfY1/9XeS6+ho3/ef3V/3/FKr5Fye/31HW9//1vsmXI79/XfY1/9Xfyaehs3/ff3V/3/LKr5FykJQAADAEBwZAXAUBQLB1BMIA4HgyCSS4fhZCg3Mq6YHjgGrA+OUCoHgJA+GgjAuiw7nyAffGCYDgXAOEoXk4TePZRBSQYykHj+H9kI+wYiEApAcAQLAIJg+Z2Y4chDBePxwA/EiPU+oEQPATAsDwXAA4Ig6BuO4KiOOMMwPB1P8gzDCb6cqyhBJKsJjPAobgUKylYzl//AskZXwbgVAlP2f1q8V58h1EBOGCEDwGAvAEMwhAbD0LS8JvngGAKOIiheDaLojhHE2HIoBQnOZk8zABFkuwRh//DQFJ//D4/PBxHu70BpKYpj+GrAmCUDwHAVBgiHSQQ0CjREuR8GJscwxBK2HobgqGmaRhA/M8/Xg//FEdI+wYipF/ScughB+JEfo8RsjHA"
checkStep "0BWol0AGOMuf+93/rDBlVeXmv77ua//PVyLNiWZ+uv7699/ZJ3sIT2fZDgXA2FIYgDBKEYbgeRiPBAWJ4bhDIeK4nloHynpZilasAgiI1KWaYCgdA+CIcAZG8hw9oaFiK4EhcGqTQ/B1FIBEabY5D/QQui//A8O5hgPHtGmdkQ5DhJG1KyEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEA8Hw/C/NsogFAcUIkw3BTAsDwXAPK8NA+UoMBDDMPIkgoCORInhDOG7xBBsOCTd825/fAEA6/vAtGi08bZegyChEmW8LRpDnLwunGLjPePkAIFgDAaBwCAnfMBwOAo3gqWesVQYKQNAfAoMhiH82ZYxsDlOcuAHL0249w4j4FRJid8AIBFHFr+e/37ARhyK9Tz7t673fvDEFap0vMf33d1+//ZxBFW/28f/XQ/37gURmY9X//t67qcvLUt0XYZ9/3qv//9OYVENW/z/f/XQ/37mVD0Y9P//9fX0s3XWkuHa59/3/F0/9OjVEN6e7vsBwLABDcIw2A9iEfCAsSw3CHQgFFAAqtE/YCSwilGJG+O8EoHgJA2BIcg2CfGie8UYbxohEApAcAQLAnFkKQHC3I0iwNBwqBxBsAw8DfOc6Q6ADeoICQ7HhbkjQbFLw+/DQxi7FbQSeInh6ELaWaUC4JQPATAsDQ4AwRBRdOFUs4eRyDRFciQOD1Jo/AtN4HC5KuF8QwnjXFjDMxI+QmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAg/A+B4fhZC+bo5gFFgmAWAwRBbw8mRVHnOsQw/KWjACbpDm1CVT2YMt4XiSHOXIdgBPgeI//D4eRyjyHlBCW8doEwTgeAmAYHgvAeU4bA8pQZCwwAzDUgR2E0DRUHhWUez//B+MsVpf59iNIJPEVwJC5McwxYPOIg1RYqj3O//FgAQfG6bEp53y8AlFW0Mt4XizFkrILxtgEApAcAQLAQTArGEHwCAoBgiDsvyVMpDKDESZKQNAfAUFQaFnOAFPslR8UVg0BzahqJbMmW8LRpDnLkOwgHwwAhbkjwrFtVE1B8/ng6LRX2F8GQhARI0DRyn//FcvYDSyjyHlAeC0DwEA7A8FA6Notg9VesxPksE3CmCUDwHAVBgPFKTo4BYYgwNIqj5pCto8GFR8CS2JnGFhQyH//N4/PCfG2q0v8exGkkHiK4EhcGO4YsHECyyJSGo/A/Q0fykh+G4MG//PI+xEkJDe003goFLaqmsL4NgCB0fQ0iFNjDmW8LRpDnLgDD6vxPksE3CuXsBRUBnIkzglBWLYkCOKkMJ+Q1kyHxOeAA"
checkStep "1BW4kBAyEIAg9XGAICgLAqAYahSHCG4QgtB6FhmAU1Jlx3BTA8FwjCs75034j3DOAoFAJDUXwCAnfIvgpG8DJFx7h+ERJC49v39/v/fAPZEN2b7vsBwLATLU6QwAHCsNQvIxnAAsoAGcAAqtE/YCSwilGJG+O8EoHgJA2BIcg2CfGie8UItx2iRDJASB4sAsawCAzPkOgiIGEABF8GKcy5hgECYEfYpRJgeAmAIcAIZggC+PIAjQVhTOPEkIyg4BCYA+hw1CPveS8QwnjTBtESPoOgPExHWFUK44wlgCAZAEAwAARAcGwFAVAECg/AwCAOKIdg4BxT+OUCoHgJAeU4bA5Kck5JRWCHA0CAWAIdgBBQQBhqCnceIIh4BxTKB0DwEA7A8FAOKY3TWizDBJ8VQ8A5FgGAKOo7gYJGcUGYKQNAfAUFAsMwlGSpYXCmM9kIOS9FFCEhwzI9Q4HijF6PxyHhNcC7JB8/HgjL3UCboS0TCqWkl4UQLh0DhGMIAa3wPErguFQ1C5KctwlonEZJ2F8GQhA+HpiGngWB8koMQsjHA"
checkStep "2BW4kBAyEIAg9XGAICgLAqAYahSHCG4QgtB6FhmAU1Jlx3BTA8FwjCs75034j3DaBwyAJDEP4HRUiAO/79////HQNHRj13+LbA8Cw0ClOEMwhAbD0LS8JAALKgBHAgaLxPmgEsYpRihvDPB6BYCgdACHotwnhoHPFSbstY0QCgUAOLArGsAw8DpDoICIogAMeDFO58QQiIDCYEfYpRJgeAmAIcAIZggC+PIAjQVhTOPEkIyg4B8DhrFyV8k4hgPHnCWFUK44wlgCAZAEAwAARAcGwFAVAECg/AwCAOKIdg4BxT+OUCoHgJAeU4bA5Kck5JRWCHA0CAWAIdAIog8lCVFO58QQiIDiHEPpEQPATAsDwXA4ogdPZJOPEkwXBxDkXAaAo4guDilYwRZgpA1A8BQVAodD/QsC6WAVLkrw1CXieSklYXwbAFCEhglBOIouA/QcsQ/JW+IzECbUMpMwtAe7Q1jbBPJoFkfOrAA+/DwxlbKhNKmYvzKAqe8Z4JBVLkrw1C+ZcK4JRWCWLIwCi68zJ+Q1k4JxOeAA"
checkStep "5hY4YiAMIO6zXP+/zHgoxe3m/7/f/+/vwgPLykSAmAolgdAmWo0h6AGEAACH4DhiBq9YchxPWQ42C8ow3AlFkkwoCLKsIx8DfOUsQADaLgBHQsAzIE0g//AEjI8QzkoHPFSbstY0QCgUAOAoDRjhMBrCKFcc4SQBgMACAYAgIAOD4CgKACBA/B8DwjCfD8vwMB/N0cgkJu4YOhqCmHoAjsJyKYXjqM2eYCmRQeCySA7D0NQEB7UsZSUQlV+/HQMi3DJASB4AgWAUEQ+A1D87QEBoBQEiPAtSaIYDgXAQDAFH0xQDFDOCXkg7DQjhYHPAE48v3/r7DrT8RX+gp3/e/vuPsOVIp7HU0Sw0ClOUHwgAAwHCFDU7x4CjfsgwtFIJhFFYwxYi0GbLSAkCQLAnF0iAsaQcAzPc6QQDIahcEauIiweguC1GELQxiPBlAeC0DQ4A4oggInC6KsTwSg4DZCWFUK44wlgCAZAEAwAARAcGwFAVAECghB+J4BhNdOV5wgRQSUwHAtCsPAxC0NQ1AfXMkwDFbmgfAmJo5gUKgASel5JgJA8/Hg//BklYMXghlMbS2F8GYFwns1PTCKfE74BA"
checkStep "/RGoBYBp59W997d9rK0TjMVmv77ua/6/iiLfgWb+v7/NbX57Ju8BTt5/+vgv37lDwXLk1m/7/f/+/fzgPLykMBCAYAgIAOD4CgKAA/B8Dw/CzE83QzBQTAezoqjTHE0AAQFqWKfaSjMnJSTviFC/WmHkEYIQMAbA8CwCALKsIRnCHFsBTrLLE8vyaELBg/NKrESolQoB1BMIwdBbMsjhzF4/PANhC4osSIhYEBL+OUC4JQPATAsDwXAPK8NAKCIfgyCqGYhihEhEGCEDwGAvAsowiEgiLOqoMlhBSmw6IxpcXAyBYBjXKO44AlgI0N4/fAtGmW8Lx5i3D/WKL0VYnQtBtCsEQsAzDUgBkZwnChR83xnRtyk7w5C7DA+/Lwlm/NNhC4osiXVhEeP0SI9QoB1BMIwdBIHgFMepwOF5+A+/PwWlDOVIydMvQQDd6CPESYaxvElOcugtHmgZEkngsPQ3A7UsZSUQlV+/TQMi3DJASB4AgWAgmAiDA/O03RKGDJsEoPRSghAWAoTBEtwwA5I0cBLY8SJKR6toAdFqNIWA0AQxBqa5KGpH6YEuIkyUgaAqCA/bUWJkQLhQDuLwmQrGDJknoEwTgeAmA4LAUEQ9AXHcFZdwQgYA2A4FAIZgjCa/A7r8Y79wUgaA+AoKAfKEGx5iGDqD4ugnO0sQGt8ENE6KsTo2gWBWCA7rU1yjNlOiXMFoGgPAIHgXKs0ybgyI9JmWo0hzFNGid8AAAZCEAwAARAcGwFAVAA+D4Hg/FmJ4vBoJAvZU1xpDE0QOALYkOwggVABc+N8doEwTgeAmA4RhvBQ+AHB8dRkEyIByM4SjwGOhdDolQ6hQDGEUG47zQgYAWkAfK835WQLh0DqDYQA5A2PUGIBQKAtAgmAiDANAUcg9VuiJ9QZgQKTBqBoKgTHwSm7PNj2D8b4JQPATAsDAyHoagrD+uYIBNA0bw+ABNoIiQDGEsCoriPAgMDu04vjWZ3AaJkeI0g6AGEsfYIQMAvAARLMMAaAo4guDilYfVZgpA1A8BQVAA/d0KT9UtLdPFJLKxsH4GQDkuLtESPEaQdADC00hCByBUGY/QXhdC1G0KwSAxCgGAKOo3g2C2XpqlHbU6w+ABN8DhEbaGRREhGMIYFwnhbBZJmCUDwHAQmB1X83RrM+ZYTzNgPBtESPEaQdADCgFMug5SowjeDsCoJUAn9DxOeAA"
checkStep "AiY4YSBMIO6zXP+/PIgoxe3m/7/f/++rwQPNyUb+v//977/ND90ITt5/+/3v//SM0TjM1m/7/f/+/vzQPNykSAmAolgdAmWo0h6AGEAACH4DhiBq9YchxPWQ42C8ow3AlFkkwoCLKsIx8DfOUsQADaLgBHQQDqKY7h//AEjI8QzkoHPFSbstY0QCgUAOAoDRjhMBrCKFcc4SQBgMACAYAgIAOD4CgKACBA/B8DwjCfD8vwMB/N0cgkJu4YOhqCmHoAjsJyKYXjqM2eYCmRQeCy+AdDsTxmJRBVWh//B8/XA//H4/PBxIePkAIFgDAUPQGBfH9srxQ8iYHPAEQxRxqv3/9XpQoMW/1/fr+uPsexGxiq51Sw0ClOUHwgAAwHCFDU7x4CjfsgwtFIJhFFYwxYi0GbLSAkCwBAtAcWQqAdIcjQLC3EArGEHQGDzP85wpDCaQ0CBFkMxAH5I0WBiV9/HgxErVqTIgR8hlGlAeC0DQ4AwRBRdiPM/oCx8C7D8Q4UQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAYYgfCeQYTnTVOMYEkEF8Bw+A0NQ1AfXMkwDFbmceD+BYmgmDSpIXC5xoZBY1gFA//DoEwTgeAmA8kYJzmkdBvBWB8Jb9zkgyHxOeAA"
checkStep "BSDwBoAr/7Sx+/d5bJUzHMd+3rPsuf7bQiZPUmEAOA4ehoCORAAdI0iwNBAA8pKb0wmkFzZSoEKJdwHikAxAsBwLALAsSw3CHQkO4FxSjSA9AMBwXAKCYih6B06QZiGCFDsBwLAfLcApxQmgVBlCOOUAIDgAAGAICgzAuAoCgQAgmAWNIOgpCeXgfHGSkiYIgNAeBYBgOFQDAFHExglQqGZliGLGoIllfU2bpNnbfABFE/Rzo//AsgrsyOjYEhUSMMFoGgqAIHgXKpMmWo0hzFSH8ioEwTgeAmAYHgvAQRA1DcdwVk1BDBiBYDgXAgjFOKYDmnSKBJgD0AQxBRM0WwSIVjkECKTQGJj/kiU+QcQ4/fARJu70BZaxvElOcuQDl4FTBqB4DAlJU8QCCQBJrhalEVbXwbAFCkEa2hSHOX0YouR2iVGOQYqg3FQDARMgcAWw4liGKxLWwVWZnxUgaA+AAvUUmwBHSsliIfx0ifJKd4cRjhYHPAGwwhx93P/2X6QFMW/3/e9h18bfjG5dDme/3d/9+w61qkuPQTCAHAcvQUBnIAAnFkKQHC3I0iwNB1JgVDiD40h3FfCeC0DwEA7A8FQ4Ao+hHcygxjJGdxYkBGvKysMuYIQMAbA8CwKBvJ8tQcDHQsvAcOi2M0fQdBhJIBEJZ8IjMT//BoERClPEmYEf4hQdjsFrMMV4UQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhAgVDiDYqg3F0AgqRas8qIxg0KOdQQhBGfCeC0DwEA7A8FAHBUNwVEDJYtQ5jdLDBsBwLAwxCHFsBzTJlgEwhDCWL44j5Q+FKEkDaG1pQg2MSy4RG0xA8/Pg7OdQmW8LRDFDO+MMFoGwNgdL1NyWsywBCTF8uAaAo4glQqGRbDdQkypMwripA1A8BQVAIHgFMep4gDMZInypgBGTCmW8LRpDnLwyArFMSRuCPh0YBggCeoYzE5xoZx/fBWysJ5T26ndBvBqm8q4TQ5jsExOeAA"
checkStep "PiJpAPAKBYCgpA2B4DAAY0gtFSbAJD8fAAYQ0/nsHZWenMu4hwRhOBJFaPYOgZA+OJ1zLi6EdF2JoVgYBKWAmL4GmvFGwIXjzQ6GQvJeC5Dh0QvRalMFJpQ7htEmBg5P+W0YY+hgG8rw3iGD+PwxGOxEjYchvFvICCkJYVQpgjDXCKAkBQAADAEBwZAXAUBQIA/FwPAPKMTgrO6EIZiZA/CsEQsAzDUgh+A6AomieNmXYOAO2oMR+i3DbBKSkCwBAtAIZghBYuA6DofjSVRJOK0JYGQNEtCsEg5C6D0nQXAzBMDgTO/CiX8AYAHHH+vz9/6zGhyK9bzv/f/9/rHuELylvN///93/v+4SsIXelAMBwUA7A8BQFC7D0NAAEOwoBx0stQzMpNcqzDBu6IZi4GRH0KwSAxCUsABW8syHC3j0bSbKnxkGSzJQYArE8mwoEfLE3w/fASk0cMf6cgsLDM+EEEITwqgSBHHuEUAIDgAAGAICgzAuAoCgQA+LA/A8ow3AzE0cg+A6AIrgdNqyYIjGFO9opkvRYng5AaFYegCM+U4MhyEO+YNE9LcYz//A+/LwKgbB/GGikAIFgDAaBADDsfR/EeBJCxQkbAdF2JoVgYBw4EbXQgFZnkGqvxAjPBJFaPYOgZA4Hi5PyMofhGMwkBizodzvhoD7CeDsCYoQbiHA"
checkStep "XC6wYSBGOOuf/9/nDuAlx6Xmv/7+b/XNPDiWvZZ++v7v9/1aNIa9ml57/+v2/Xb1AtwX3m///e7/X/xQ5tWgSAmAI4hdA+AoKgxA+eYZiABAAhDMaw2CpN8QQyJOQ4dh6ByIoZhVCeT4Ai9FiBpthlP+XKYAovjCOKWIghvFiboS0/fA+PEi7uQrkhFBByEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEg/CwjCfDMVw7CoIgyCOCw9DDvsRKnQWh5DrJEMwhAbDsiwiCKioBn6fCNAK4Q7HthU0RsP6AY6gxS//HgzE+/Hw/fBGfMPIJx2usdmFafqfLm9RHAnekDBJPcxxZi//EM+I8QIhfKJASBoFAFP8ZZ8xwi/aPAAQwDVBMGw3DLTEIAAMaQaDPEkcyBCvLQTGFQ0P1tlJEFLkzQdiPBBByEsKoUwxhLBFAEAwAAnBcBQFA/FoDgCICYOcolxftHA"
checkStep "ZC6wYyAGOOuf/9/nHuAlx674o4/1/+en1SEGrfb+/7/Lb35ACQZ+lKBYCggH2B4DgqAGD47hlJCEAAEOwoBbLk2wDBJn4Ah3FqHIjgmFWJ4NhDI2XIGk2GW+4fJovjCOKTpYhAG+WIuhKR//B4/QLhQDqD4ugPEgjN8tQcj//BUsonUOjWD5JGWEEITwqgSBHHuEUAIDgAAGAICgzAuAoCgQA+LAPK8NwUBvLglBKLIJhRFyM4ThwI6h4kmKRkWQHAZFsrRVGzc4YjufhEg//CMsJZxlGpp8vJkw4jWChGUHwdB4fqYf5LSSstzvFz+oJjCIcEwiiJH5EEVQODkPwiCzcmcEjI8QCgUAaBQxDfWGfMs4v2DAAE8wHAVBMGw3DLTEIAAMaw2CpN8QQyJHIYug9FTI2DEEITwqgjDXCKAkBQAADAcGwFAVA8XgOAKgIg5whWG/1eAA"
checkStep "kiGNgOBv/3fv92/9rQw7GM9+f/92f/3vCBvbw07//3bv9f/hEs3QLv//fv93/9HSweDtIBggACA4AgBAiA4MgLAqAIEAOCIMg6BmDYGAnckkSALPmGfQpC60whhoAFESCoIgnFEtwwgoA5EEMwhAbDgpTOWoEDoPgiOSdIU29gxJtH2SoLgZAFEqbsywBCTF8ug+A6AYpjKTWz40jmSyh4riPAqCoLg8ImDYMgABOf4RA1FEUwYE5UU+iMDOMQpCfN0NC//B4/fA+/Lw//ByJUQIKQtkUEPAAQCABBEAwAARAcBQIABP8BQVAjB89wyEBC8IAmO5YhkQAaDpfjPK3AOKMO5QWtvuAPGyWsyA05AfN8c5IRZgODJFaPslQXAzAIpVbiHD"
checkStep "pSDyAYAj33/99v/9zMhoxeLBgDAAgOEaRYcBJD8fwCHHQeRoVgYBKWACDYugVCGwIXjzQ6GIlALAE+QnCOSkn4KhQF0baKSrkkCtH2SYGAOAJJlrTvIWJoYALAE+gjEvIuSIURjhgAZCWFUK44wlgCAZAEAwAARAcGwFAVAECwfBSGIahhBwcB0HQ/G3uUqKKxRhOBtH2SoLgZARB0KwSAxCYug+A9J0FwcAzAQDAFHomi5FW5wyA9H8gIKA1f0ZSHDPIaQsOoIRNAfAUFgMDC3ofhDDSUYfguBcEwRKWAEvYdgOCSJooAUQygp+E7CeDoQgIE0dSTJ6FoJgVDKVIOAHEgYY+/DwcmJM9MWA4UxLCKoYSzLi4FFJqh8AIAHHH+vz9/6HHR0K9lAwBAAwZBpC0hwNCtIcTw4CjfARLcUQ7HSUI5jgIvKqT0VYnQtBtCsEQsAFLAhBMXwKBvJMOxAG5acGiXe0NQKBBW8syHC3js6xtLt1IOgQFCHo30/fA+EMwIRSSh2DbJsvYsQQgMBrCKFcc4SQBgMACAYAgIAOD4CgKA+LAiWYYAIMg5C4NjqO6342lfVKV5jiSM6GQDAdHELZFgPA6cYADzCuFcD4oQngkCtH2SoLgZA6lANAUcQ3BxS0BRKnyATBqB4DgqAAAAkOqQQLlXjpRG4lErETspxUVaKNMApLhOCSJoogyZCtsfI7RQkKE5OmX0morwOhaDaFYJgYBgxJq4JEmqd2HobANAsESPwVA+AozBSJIwisT9NGY8JIpQ7htEmDYGAaAo4A1U0rx8CdDMcaawYhaA+AoKA9LcYQiC6GY1gpT+hY+DMZg4Ma38bI6wug3ATDGYMU4BA"
checkStep "rSDyAYAj33/9dP49+JhoR/KBgDAAgOEaRYcBhBcAyBEKV+ioYggB2GQyA/HswxBkXEaFIWgiFgBMy14MkuBsAQ4DOSIiVeirECVwTIfIkG6NSrkkCtH2SYGALAE+gjEvIuSIURjhgAZCWFUK44wlgCAZAEAwAARAcGwFAVAECwfBwRAhBUPwcAzAIZg6PrD0KwSAxCMEywN0AQxB3PKSUDwHAVBIzgwN6X4wgEF2HobAMZQDDk1TNO6FY1gSF4/PATY6ZkEQRAnNeRskpMzug3AKE4+RRiaIzHWTE4QwAbDIZgoFGGA9B0vJKxRhOB6CYGQUAtCsEQsA6DoDgaK61oLg5FsyhFAO/EvgRV6Mpdxbk1B+AoKAZGYBgEMvIogiJNvIiXUDpPxDgAccc4/O3/rfcERr0XCAHAAAnFkKQHC3I0iwNBjLM+BCDYfh5AQ0CHFIRhkPMw8VRil6E7EqNYJwYh5DBOEMwhAbDsSAEtwRBtfIRhkPCi8qoORXhdC1G0KwSAxCUsAMOxAG5acGiXe0NQgFPr8hw9Irec7SbNphIOgQFCH8/HgPBDMSkkUo9wWC7LGLEEITwqgSBHHuEUAIDgAAiA4MgLAqA4vAIMg5AmBASGIJgFUOKgxG0AwMJ/McCSTKdgiOoKAAApjupkNaUT2jhNNQyz0xJqWbmKE5OmX0molSiluC7EqNoVglAiFYIEaAo4g7HjFqB4DA9LcYQiC6GY1gpTObATGIrX0hyM7CeDMNYgxQh5DrJCcIYgDB2GARLMMQJGr3A8mRVH9bc7yvKfU0NgGA6OIWyKAfA05wAGmFcL4GwRhOBJFaPslQXAzA0LBaAo4guDiloDiUOlBmCUDQVAQ5Jh6UkStyxBVIydMvoNRXhaDaFYJgYBw4EV8ECT1O7D0NgGAWCpH4KAEYR2Jph6bMw4TQSh2D6CYOgZAoBgiDUTRvGzL0NwwppBjFqB4DA9LcYQiC6GY1gpT+hATG0u5zwug3ATDGYMU4BA"
checkStep "tiFpAIAmC4DAA4bhRD2WItBJD8fwCHHQeRoVgYBKWACDYugBMODx5HslRcq3I5Ieuowk6OsAgjE5JuSIURrkkCtH2SYGAP1EO8FB9M4IxLirECV0YIIQmgVBlCOOcJoAQGABAMAQEAXAUBwfB0cA9MswxTNtfYcjZA/C+tUWQrAxCMPQBG6DoDg5AbB+IkAwBAtAIZgoFW4o9jZAbB0KwSAmLoPQfCzBMDgMDS9QPD+a8LoxwLiaIPAIwxxh/7c/vexREtS/28/3f//69yiRmo7bz//f97v3jKHRj9uN///93/veFTW/pATB8BAA8tQcDjGETz2CNzk2wpOQ0CHF0+hEFS+IIyri6EdF2JUbQrALBELQxCQYAzFsSwbCjTMgRuGnh4lHdDEYxzKfIcPyqH3u0WTaIKMJOgQFCH8/HgPBDMSkkUo9wWC7LGLEEITwqgSBHHuEUAIDgAAGAICgzAuAoCgQA+LA/AMTQzBwRFP1IOl6OA5Xshb/QQkKE5OmXYfggG2vMJ43SZhuC7E0KwSAxCMPQBGgkU6DImjBMg6OI0iZllB29krJ1XBz9BDRWRkUo9wWCdBMHwMAZFUlB+kobEYxi0UKiJXU8hKE5OmXYfguBCawQGB1U0L6wQk3YNkUYSdH9sAHL8dwAKXmMWxGFPmsYxLG5iEaRXQWL4Th//BsfgcA+/Lw+hyAVIydMvw+AdDE0ghMaUopENBMLwjCPS8NQREEYR/CnJ+/PQnhJB/GGikAIFgDAaBAOKYhjZAAAAkOqQwNlXjpRSWMwLJ2soMW78yX9GrhkCTq74zkAqWzI0y+hsHBRqQk7YeRbiuC7EqNoVglAiFAmLoPgBM0vQuG/tEq0+ghIlISK0eYLh5AmBQ/CbUUUiuBWNY6kfIwkBizodzvhoD7CeDMNYgxQhHA"
checkStep "uSDwBYAj33/99v/9zMhoxeLBgDAqQYfguBAgOEaR4hAJD8fwVHdC8twBkXEaFIWgiFQYAzFMKx3CDYYBgwH6UwRCRsyTclQoC6NxTIfIkG6NSrkpIJF2SYGAAA+UlNaYTyi5MJUClkOYCzHieGLAcqw/BfLeRs04KhQF8rw3iGD+PwxGOxEjYchvFvICCkJYVQpgjDXCKAkBQAADAEBwZAXAUBQIA/FgkBiWYYg9L6nAzFwtLlqiScUoTQ7htE6CYGQUguC7E0KwSAxCYug+A9J0FwcAzAYlDLD0fwDioA0ZSYk1B6Y4BRUAfAUFgMDC3ofhGMA2EZKlBT9JWA4UxLCKoYSzLi4F7CeDoQgIEMkR3JNK0UieBaCY1gSFiDwBBEzh6Yih5/PAzZmw0zYBgTFvIogiJNvIiXUkoGyDgAccc4/O3/rfcERr0XCAHAUhw+AdDAAnFkKQHC3I0iwNBPEgoFSmI5zridC1G0KwSAxCUsAxBM2QoChDEYxzKfIcPSvJtpcGTaINnAhBsSwbCjS8tQcDPX8/HgEJHy6C8YYawAjPBBByEsKoUwxhLBFAyAYAgIAOD4vAEtAMXApgc7SpKlYoBguDilsCwHAVBMgZPwRhOBJFaPslwcAzA0LhGAil8qQVg2EdFqNoVglAiFAjTsdR4HaAYJkegrAQgFZnkGqvxAjPBJFaPYOgZA0AwwppBqCwqBTn8Dx8HYyAxZ0u53Q0hdBvBmG0m4BA"
checkStep "xCOYxxAjX1v8fP+/tGFox7OeV/y/94/PbUgGv76X9/73n/ffE90KDaYZOi8Hqjo3lFb2o53lHWKcYECIdjUcya4alFIYvglAlReDe7oAQGABAMAA+BYmgmDggL2LYJQRiIBvCerocisB+GggIrKPpcIJBQKAHA0CA0LQTAlKEHQAEBX0L0eBleEMSrALBcVRWFwBBi5YfkpUKqJOIREg//A8/PgdBvBEhYYxcmFADS+iUBxJDDP0GRSAZMo4hEECMYGB0wwfL//FI8wug3AiQMs4HxbwBq3Bud8AYg2Y/6vf/9B4jRmo7f/97e/fvv3xUDxs/93v79//++HTNEzeNsMHR+D1R07yiNb087yDLFOMCBkuRWDLQs8AKVQGB7FGK8CJSwrA3BEOASGQGBLEehMUYQyXEpPMxA6EIIypguC7E0KwSAkRIwQkl4DFAyAIAgBAUZwVBvEk1RMDhkMjz/QvVcHwwDtR0KQsA4HgHJ+GYmgmDgbIWsIpHg2G8/HgjLfuyKso4ux1j5GmRIigvPCbMmYYUZoNQ6o4qCHBsoQCiPDbFSAkCwBAtAIMgMCmLYOBzIERwYDfNcbC6oIriHNyr56nKM+/Hw/fBmVUi4WwLkhC/JeAA"
checkStep "PDOYpBACC4KgAAOD4CgKASKIEguAALE4kjfVWWEvQdJRkcDC9M08JKRoALL69sqrV36iNEeOYOo6eiNa2Icyx3Jlc4IgCqOnJC0SFFFY8ATzI8UtkDLnK8rwZDTaIAR8i1B9pmdpukISgya2Cm5p0wAkuE6IooANBMeg9MWaVLJzDHEUTg/LikdYJIEbWkUykM+fk2ZdAdmEGhKGLViXQeIh06zwSLRyoISQoMP9eUY/f//evf+fqRkp7y9/9/79+7/pGRmuL3/3/v/7n/vaEZ6uc/f//+v/+/qRkp7y7/+/9d/1/pGDmuLv/7/339f/naMY6u8+v/f/3f9/qxgp7y7/+/9f/3/rGDmuL/73vv/7v/HcEZ6u8fv/d/3/9fwxgp7SJF0FwcAAAALEA3e8riWSMvxlN3UEOI7SakxF9p6UN7SdJRkcDC4wk8QKrJh0ejVClGGg0lQKB1GBQtlJI5ZWakYI4wVivDhC8oQ4AfOyucwMh5CzVdt6+ntuYDxuBLGsdQfMxGNbE+ORLJPwmGMuoPVnK1lERC4wk8QmSpsmES7NWJUaYASXCpEUUQxAGPY1gbEmf4zBDWUnQBsxCvKEOgaCSG4mgiFCYw1CVY8QYCx0A/HIAhUTEeK1y2C3I2bsKoUwxhLBFAyAkhwVABAMAQEAnBcBQFAhA8XAAsQAc7xvKm3ohpfcus5mi8MZXSj0nqT1sL1lERygL3gAHBUWT3PJkE6CLAEgYqSoALL2bUaYASXCdEkSQtRaCQVnuKfH8ogZBOSIgFHGEVrvRiB1qu1cwMh5CzVdt6+ntuYDxuBPHsYw2B9xMHUdPxGNb0BV47kHYaYONoPVnK1lERygLwRABzUWT3PbB9N0+JWNYBAuwYqx0gpKvKoLjAEUtoNxri9GlGGg0lQHBpEUUgeBaCY8gVD6Z4wkFjUtwcFTNM/CrFchxwAxFJ8E//B4/fA+/Lw//Bq58wYaQXFWG4ggaCSGoIgCK8TQMGTNMZCzC0lxxCjxI8E//J4/fB+/bw//D2D134VxuFmForjxK2sIpkJZ0fycFTNM/Cchx/FLO0ixwg//IsbZdSNnpBdVYtgHOyMozkwIkuQMGTNMZC0lxeG9E0iyxi//J0Vpk0eoXF7WoLjmPyDJkGqW4yhrFvKySkahLM6JoFF+JoQhBLTDincPhCFCPhjCaw4yyim6KtJ4xkUPaJxRhFN3aKhA"
checkStep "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"
checkStep "ckJGxJAKB4ghJA2BYJhKFg7ISfAWW4+g4ESV4mg+IqqoWgrJQ9AXHo1hdINEKGkGIGgRA0sYyx9g1AbCSEoNg8AuGAuOISC7Qg3CC0EeI1wUCxFsAxsKTx8WqhQxghApBiBYDgRAeBYlg3E8WQEkzBiNoWAlHk1wsMrUaM0PoAQGgMEuCIAgBAg7D4IAbPgCDmAF1I1QICxGsjw7ILzc36i0uiYA2AYEgXAefQhBirICSti6FiLoWAtKMRwtItamc8LYNwmgEBaDIPgrBwRARSAVCUYwKLTgwTInn0QsEVUjGCpGmSEiQtAsHpQx4joMDBiBYDgRAeBQlAFG8WQEEczJOTtizBiLI2gaBUlQrClH4MRjh+BWloSirJQvBRXIHQ/gzBrHqPQMDlDEXhLPBhOHwMDTfIaySl+BUzQLNsfJI0Hh7BUxQKJ02bpyvgJHcmQ0kGDUowKlGD9DQ4v7b1u5vX+Fxybso/uvV7m/+5TFLvzg+7+Wtb+/lfRs8GL6v7b1u5/f+Uxy7Mo/d393Lt74XEZvxU+3d3f/0ujPVk9OT4f3d//S7O+FR2bMl/d39/Pt74TFZvzEUCwBDDBsBwIATAsDwSCVKA3REOQ6D/HsSwbCwyCfDcfQSCxJkqwEHZfULw1EaW0+YWxagNBJCkHw1AnFkKQgAPCABIs5xWITgoD14gmJpKSNEiQcBxGULwCEesoZF4CkmafCiT8qJWjVJumIrxej6KFAyAkhwVABAMAA8HwPALL8NQSCBC8IAocgiKirIKiANM1YFwal6FpGmSEiQsB1CsjgmF4ajERct4GwDh8Dqk4aiJCzKafsGYTQiAtBkHw1AQlAFGkdwbBDGEBxqEVSANR0bAXnk1SwGdrkAy6IdhktRPNfzQLGXb4/PA//Dw/fB+/Pw6kYIxUG0se4qR9BjB8IQUEjZYmhtLy28qgzEC0sCwEoyApGmSEiQcBxGULAUlQrCXGUeAULyZHaHJ6iHKeOJOEtps9xZMXvkLClasih//E8/vA//N4//BpWC1sq5Z26hrG1HMGQgAde8nhYGKBJX0nAqZIinrX/GoZhMTyi9bgRK8YxllbA1Vaf8qJWzaHrSUJx1E4sjea+mRACpmeZglPyK9kZQxejrG1HMGQgAPC4qgyBKqMigvEu2U0gGHCQYzzgCSToFzLD+U4MxICaWIGk2Gy4hfGyKV0YPwrCGpgHLaWJWF/MeZcDYERZgBF"
checkStep "CAaYxkCjX1/N9vv3BFV6LkNeV/30/+v/lEyE974V9fT/7//YSIT0vrfx9u19/6TDY2rgt+V//23/vvOgLfE253f3bv/1/XKQZnunf/dv9/v39nUzHhd+9392///voSPdE253/3bv/1/ZKQZnuvX7fM1+Xf/D4yHhpOoDAaBoPm5gq75VnuPy75nEAA8ASiE9jc3hFA6UQRkGCLNkNQ4AxNyx8/KA2fsAaBByEsKoUQBgMACAYAgIAuAoCgQA+L4QlbUSUZRlGVyR5RlBYQTAlKEARhFwRFhB03RnGJa84xmNwev//A0qKSkcT6J5/fA//FYOTSgXHhOcnQTDLA0pAFesiyBL7dA//HIvyehzDRG8VQeB1P845/PBDLaIEJ4Vg7AyGAFBkPQYA4tjiIi15Oo8gyNB+/nQAlQMnHiM4rg8CbBWo2IZnxrjQHuTopB0JwRH82pRywidGnHiM4rg8C4ggwEuNZfDErzdQ5Blby//C+/jwKk9EakokCjOw/fDaVFJSuJ9k+/fQOmfBbB2R1ja2wDAA09xPJAAAPgkIxdHAQtl4HTQWa0N5VgHJCHov3nh9gt6+nlCQfMoUh9CK9IYk+em1hzMTDys8OJSwrA3BEOwnjTBX1yq9/KAWAt3bBByEsKoUwlgCAZAMAQEAhAcjSOK44jYdyD+wYFyeCNS6qsjqH1shHA"
checkStep "EQDGRrAvX7fMVf+f/FNh4y/et/xU7f99XygSNvEAOY4AglEqUAAA3EIJgPJeT4vnmGq10QQ2AxNIMg9F1KcnQTD/9E4rhw/rAY/xCoFEITwqgSBFAyAIAgBAiA4CgKACB4vgDVuRJRlFVaUJHlHVGgRpCJBUrrgg7AyGAVDEGwvDfo8LyGBHDg0FCwQxIvhYsBMZQGIlU+/Dwug3AKEICB+/HQjkdG1KCoEi58QkBfFkXQOifBvOCd4OhmGM2w4GfKB6tIDkYXyLdLRhARIc/QNG/kaIUg4DyQDHDoqheLmMokieS3SEhAPUEHStmGCNS2ZUQYHVPqZDPAOY9r+/t/vdAKYosS/3r//mONr9/SZ9FWe/+7e7+wZNPMC7s+97v7t3fgu80AN+63v/+3uPcW1DjwOrf/+7f79HoTPNQjv+97//t/vdATYEN2bJAcwwBAnH8VwSCVKAASFIghZdQOCnBph60g+RvOCd4Oh/eHTuqlV7PWAtSBXCEAwAARAcBQFAhA8XwhK3okoyiKNqkjyjKDwgmAKVIOgkA+kIAiCLqf4xjadaH4YAsLxmEbt+NsL4NgCBiQAw/fAqYW5q7TQJ/kUrxevfDtqiENWISwrA3BkNAqGIMgfH+QJHhzg+FZjgjBQVD9W0TC8/Pg4HTGWhsnwukfD7CeDoQA0YyeP7J+N0qKS0YhXHhOcnQTDQSGvpgqG6tYygMQWBRsL5lw/fB+/TwxklMf92F8GQhARIc/QNG4nE27x//B+/XwvhgI9TGolbaMRBiPIDN0OwGBHDgeL2kYr1YidBvBUIQECoxkVV2TAcbSVq//GUxsyV3ngSnCaVFJaswOqeUzGeAA"
checkStep "FQDWQOBnf/9vdFu3xnUzHhd+93/2TW96PSEm5773f3bnm127An1KYvf/dv97tDoh4ynBJBgIBOA4OAAAIcgbEuJIuBkMQRAvJEwQeB1a0TCWNauQOm0INasP5fyBjaHWSQYA7LqV4OhmG+7JwXDh/XBw+jFQLIQmgVBlCuEUAIDgAAGAICgLAqAIEg/COU5GlEVWUpRlcUeUZAGhBkRwcBdCMnwoD9BsrTqRQaEr/0ox+EYygMQ2kYrFrqoxn//A8PZUTckdBvBUIQECdX8MC6Jh//BsnYYTRocj1aGWcwo2xaDLJUpQBDA8QRVD9WEHS7Gqw4/vA3SmgcUaXwbAFCEhQmLtZUSB4//A5mOu85q7TQJ/kUrphQ8l/SNaUkx+Eqao3iJDKpon0tERIgoTqcZd1tkcj1aGW0YYHVPqZDPAI496/vp3/gOBcX+Is3v9f3qP8WFwN7Vwe/+/f7+wb1PMC7s+97//t3/gO/0AN+aJAEJwBA3BEfRRG7TAAIVgwBQIGPXsb0sORGEJaawrjQHaa4NhAffGuqlV7/VAs/Yv3KAkBQAADAEBwFAVAECwfBHqcjSiKLq0oSOKPqMADkMQRA160HUiFYygNJ2a9ZYXwbAdX0TaawBjaHrNskQlCFMgqBCD43hPUCx45ifRiMATGkBygpuK7CeDoQgIEA8/HgsHnZaVFJSPppBrQ2ToRCnekDZaQXlXHhOcnQTDIdhOBG4IAj3QwkBZgUSB8/PgyMbS6+EUStmPD7CeDoQADZ0oQNF7J+MMc48QkBfFkXAqao3iJDyApkieSAb1MX4/vAlZ2kM47n0xkdBvBUIQEC4hi4Qq1AsVzoj//Dk94MzAtcTjJWhsnAqcZdlIRTD6+EUStmPD7o6RNb4BA"
checkStep "GAugTiBlZ7/u1kVv+iEhZ+Wmt/7WX+3veSNPUWZ2+vbd5//gK18QZjX1/NdFu39CFoR/OeV/30X+3veUpvQ24V9fTf5//gSl+CZu1JAgBAiA4CgKACB4vgDVuRJRlFVaUJHlHVA8DwMBNH0NxyL9G9HEkuQnADccAyTN7aUlRAG3h8GCgkZ8/HguPZjSWsCZPhGJKpoIk0Uq14/fA//F4gxajINlF+NmX4XQCgUAOAoFAUNQYA/O8hSIGPXsZzvIIygmAiDQAEFW84BwgJ8/fgWVjaijsL4NgCBiQo7inR6J5/PB//Lo2xaj5MJBeDeH42RwxmGFE2R1ja2wDAEaz+/f79PorINQjuf9r+/t7Dv1iwIMz+3r//me/D6mTD04rf/2/dr+wbdOMC7s+97/7t7Dv1/wIsz63v/v3e/D6+TD04rf/+/f7+wbFQMC7s+97//t3/gOA1AN+a36EAwAARAcBQFAhA8XwhK3okoyiKNqkjyjKA+BYmgmD0EAqcZdlIRRD6+EUStmfDuDIbgHJ+GgiO8GKawD15BWSoShCGKLIJh+goaA/iE8xpI4MzKk9EDH+NkV41h7EaaYFhFJwDFxhUrBIQ4/fAyecmZgWupxErQ2TAVusuSkooBdfCKpWzvhEApAcAQLAoJgSFiDIAiCLYTE/i+NcxcBglEqUoghkA+koWHSXQAQvhcKC2ksL4NQXloB7FOP4rg8Cqf4xDU1QvF9kA5x8/PgyMbSG89T6Yyug3AQlLrrEJKaQ3ngSq18bISwrA3BkNAggWKCpdzvhdBvB0dRPpoBHMqds2wSCVKUwAqGIMgfH+Q5XEE0SiRdAFhApL8GKaw5BfFkXQOCnBB//FI7xZmWVRi0TKawKk9E/GedE6wdCNNg0F6EYgjAMO6oAp3QQQL56U4TJFw//BKzsJp7TQJ1a+NsL4NQ0gzDRG8VQeBoqheLCaJXnCfKponEQGTb1MXw/fC+/bQZmNJD++JdMZXwbAFCEhA+Z4hi4Qq1AEI0WNjO8/vg//Hk94MzAtcTjJWhsnAqcZdlIRRD6+EUStmfD7o6RNb4BA"
checkStep "HQDWQOBGOOAjo5/ZLggo5yf+9392pZttHCi2r553f3b/e7AaIu8ZQnf/dv97/bHqUzHhJBgIBOA4OAAAASFIcgbEuJ4zh4GUEwEDhBsvoWh7Eaa4Nh/eC8RyATM0Jw+iaF+KIvgAG2NaWHQdBhJIvjHZ8/HgEJ2XkjJhiJGNEiv8XqRj9J/Tu1dVLr2/rAY/xCo9eLIQmgVBlCuEUAIDgAAGAICgLAqAIEg/COU5GlEVWUpRlcUeUZAGhBkRwcBdCMnwoD9BsrTqROIougwEA4hiqG6tIOk2NUhx//AWhMB5o0ug3AKEIChMXazokCw/fByNdc5zV3ngS+JpWj6TGLKS0//Biv8XqRjiM2nQVDTGUSRPp/JiQAPUEdy6q/J5Gr1MsYdQjhdU9omN8Awgzv//3uP8W/DjwM7P/+/f79Po7PNQju/96/vp3/guL1b2Is3v9f3qP8WvEPdVwe/+/f7+wbVUMC7s+97//t3/gOR1AN+aJAEJwBA3BEfRRG7TAAIVgwBQIGPXsb0sORGEJaawrjQHaa4NhAffGuqlV7/VAs/Yv3KAkBQAADAEBwFAVAECwfBHqcjSiKLq0oSOKPqMADKCIfgqBCD43hPUCx45ifRiMATGkBygpuK7CeDoQgIEQREoiE//FI7xZmBa5m2PsCZPhGJc6ROkpBdVedE6wdCNNgkBCKIdhOBG4IAj3QwkBZg0wgSKYxE//HoMzmkBf/keYsL4NgCBMkRjC1Usn4zwwhzDRG8VQeBYygMQKpAxfsYSuEVN0bBrrsVzcB//B4/PBlZ2k09JokaNfG2F8GQhARIAO4Jh20gHK+JpWjjPWDBVkwWNjO8/Pg//Fk94MzAtcT7HWhsnAqcZdlIRTD6+EUStmPD7o6RNb4BA"
checkStep "IAukCODlZ7/u12X/jpAlZ+Wmt/7Wf3/qUSNPUWZ2+vb99f++J18QZlZ7/u13/9DoUzDlVmt/7Wf/vvoSNPUWZ2+vb99//jK18QZjX1/NdP+/jJhoR/OeV/30/+enUUpvQ24V9fT/7f++Rl+CZjX1/N9v/9DIV6LkNeV/30/+vvoUpvQ24V9fT/7//jSl+CZu1JAgBAiA4CgKACB4vgDVuRJRlFVaUJHlHVA8DwMBNH0NxyL9G9HEcUR6CdCMwxBIP10szuGVZEgxdIvhAvd8QRcIXwUr5/PArQ2ToRiSKwQGRU//HQ3ngS+JpWD//F4//A+/Tw//Ci0UW43YehfBJASB4AgWAQ1AhB87wHKhY8cxmN/igIDaCIOAHVkiRAEFW84BsLRVD9WMYSPp//GsL4NgCBiQAnes37//BtqiEJ3keS8/Hh//J4/vC//XYOTSg3g3BudEcspRBhdU9omN8AAh2s//3e/D6kSD0o7X/q/f7+wbVKMCzs/87//t7DvVAxIMz+zv//3e/D6AUD0o7fv+/b69PoDT9mNC79b/3t6DvVMxTXFs3v//3uP8WHFjwM7f/+/f79PobUNQju3tOBAMAQEAXAUBQIA/FcoyNKJqsoSjK5o8oCgfAmJo5guJWep3o/gQ1Aeu4XkgPOFBnZWhsnY4wvhsCvOCd4OhmGWRYRCSX4NU0gzD+KIvg5BymAkCTCtoBPU8TStGHfsGCIQ4/fAyecmZgWup9DrQ2TAVusuSkooBdfCKpWzvhEApAcAQLAoJg4ACgowCqG4X0vhXHuTophFA6Ug0FEA0bInigNJ7CeD0VJawehzD+KIvg6He8AI+jcJqao3C5xYd1//AKzsJp7TQJ1a+NsL4NAU5y6KRiiG09JokaN/GiE8KwdAZDgiAyHoagwA+d4DlQMeuYzmfREZAFRE0SiRdAJCBqIx/fCyecmZgWup9DrQ2T8b41RoD3J00ASGIog0F6EYgjAMuD5NE0wQQL56U4jSKYxE//LoMzmkBf/keYsL4NQ0gzDRG8VQeBIolcdK8pkCE/xiJ5SU1QvFkx06Kb1MXw/fB+/bQZmNJdfCKpWzvhdBvBUIQEC4nBO4JhW0gHK+JpWjjPWDBVkQgQb1M6w//B+/fQ2jzMD0yNtfYFyeCoyl1ViEFNo7TQJ1a+NsjqH1shHA"
checkStep "KgGskMDnf/f/PFu3zigFdW/et/8/oZt96AWEd/71+z/zn//tDYR09vX7f/PaWbnSkJwe/et/9/85/PMRmA7971/z/jm12pEZQ81vX/P/Pf+/DTkBxX/e9/93pZtNehGCv771/3f3n//BG3sZCvX/f/PaWbvT4zip8e9/9/85//RhPLmy73f3b3HOrAJYRm9CCokhAAOAYAgWAiA4CgKACB45gtDuYIFCAUYBEzRRBMZyxJtGjCEHRhAPjCXsAo2xaDVKkEApF0GKKQ9DtDcMgfCeXFF4eQoohSjhiE8KwdAZDMBwXAPoUdSkKwyAJDUEASLA+Jofh4I2Yaia4idTRBapkYpAxQDtDsRwxApRs+zkKwkBv4UR1AviEFhKN0lQHBpEUUQyC9v0IBMZifC+/DQUgRNxR2F8GQhAPjCXcwo2xaDLJUpQBDQYAdCkWQSGvpYSlfCyMofhBLKBp0o9EA+/vQhg7P3PKNMApLhOCKK0UJKQBiPIDN0OwGBHD4IgpD8TIKw9AdEkSQRBoqheLAJ0ghB8/Pg//DEFgMD+/XQUAKg8//A//TIKQlq4HTGWhsnQjElUkSxuEByYYAlN8/Xg//EEFgMDU24/vBRBoAiBL//RgyG//VIKw9gdBvBUIgWQFJCXMIb2wDgBev2f+////TFFZiv+9b/79fvfgTYEN273v/m/f/B+ORRm4rFEQJDBAcAwAAtAEBwFAVAECwzBbHcxQKE7CUIAAoJg4ACg40BoNkLXufoLhUCSH03o+RBihG2I4Yg9C8TwlrPBjFCFNUaMUJgeARCeF4OgsBmA4LgHUqOJSFIZguLA3PElyATvqkXK7SilCEfQGa4YwYhDG1OWbYJhKFKYACDoTg0CSy4Nl7HqxoLhJVSJA8TQLI//FoMw/nNZrQ2ToRi8SZXKQ8BZoh2B2I4YA4IgPFmOYMlXRakA0vQLI//DYswxlPXVq2NZSl9TPJKNMApLhOCSJooA8zwbHDCfSsCZPhGJKpgBLKb4nj4VqyJjI2N9/HgxClBOFkdZQ2shHA"
checkStep "PAa4wyAGOOu8/9/6TkkBZ++e9f7r957Pfwr5iw73/tv2nv/CCvmLCKZ4AgWAeOYxgLGKNIFiOCSJAAIVgbEuJoYgFEutQ7AHYkrwVCzz8QQyJVpUMxGPxrsIU2AxD0JReBtCUIxSAx3g//AkQZQSFEtRMxohwwigAZCWFUK4SQBgMACAYAgIAuAoCgQA+LA9CMLw7FHa0XRaGHYsZRSJDtMWThMVQEkw0DtCUIxSAx187DKp5jl3ADLKQM0Q7AHDgGG+/Hw/fB2F8GQEihFzn2UUQozX9tZDPACoN6PSSvfH/B0gJ6elG0RQKBAAFDsgwtFtDAAQtl4HJGuSUIMsyBlXBmeIUhZK3Cie8U4mxGidDpA8cwiBpCg9CK9YXHdboAmrFTDeIclISwrA3BkBRBtTBBByEsKoUwlgCAZAEAwAARAcBQFAhA8XAA/AMTQzB6FYmSnB3BkNQGETPUIRBNx3g0BUMpzwonBJVQcyQbElFMqwfF7lc0RrIXUlRFA//BIkS3jMFmp0ZYFRBihGaHIrQfhjJlM6dczYDxuhEApA8cwiB0Lw7ltCvCkBRBNIdg9bbFGkUBRbEoXnvabFOPEkQeBtCsEwcNaYwBG5K2KMN4YSnv6bzGeAA"
checkStep "QAW4oRApZ1bS/7v/XJoMUzLIgAAGAICgLAqAoAhQAaHYjAAwPAzE0cQWB/RsxhOCSJIdhfCmHIbieE2hpwjGTWV5Xm2IyLYPhNqQvAZM8eRfFzU8/HggFRCeFIbgvBHSKSUyo3xNjNE7GSAkCQLAPHsYwFDHPgtJdUnPVDpgQ9tZDPACwxQx3tev91CYzeFMFI0OwGBAAAyK4PiNOAQtl4HTQCWs0IxwViXBCV4bgZK3Cie8UokRvjbGbI2NkAIFgDAaB45gFDuYIFijHSF4GhbCweBlesrjuNUAz1ipBPEuSEJ4Vg7AyGIUhwBmf4zhvFibQRAvJOF4kh2ImYABFEgxdIvhAEoThK//B4JxKhSDDQ6SoogiB9FWrceIIhAGjFCCkJYVQpgLBFAyAYAgIAuAIEAA/AkVwfEbckSAU0R6AtrIRBFTiGM6pHx8gBJVQcywoC7l6LUyo3xNjdDJASB4AgnDuYApLEgRvOTe8RVmCQCJFq8GIaQphBIdJ2KceIIh4BDFqvNb4BA"
checkStep "bAW4ohApZ1bS/7vvXM4zOFMeV/3394/sHGiG7tgACAYAgIAuAoCgCECBodgNCAA+BYmgmDyK4PiNO0RQ6C/EMPQ2E9IsDThHNmsqyvMoGlNF6kojirK+kIjhENaF5/PABLOrlN4jQRiSG9OuZsuYDxuhEApAcAQLAPHsYw2BXMkCxxDGG4ngMD6XY8mweWPJTnMF6ooOgLV2j5qCEHAkihYO2EJoD+/Hwug3AKEEuYBwnk8VNkMhR6MyloQQRi7BRCeFIbwvgoA31mN8AQAHDF/3+92XLgN7Vwe/2Pb1ZrGgGGKr8WBCtDsRAAAIrAI8BQtlJIBLSM8tMc5ViXByGIUhvB+WYmiQqPJie8U4mxGidDJASB4AgWAeOYxgtDuYIFijHSF4GhbCweBcmZsQml3JRCeF4OgsBCVIcg5H+c4bh4GuqYSEpqEySwSNkwBIfKU75Uw/B1BMIwHCgkJ8/Hg1K1JEwYswKhSDdJUUQxg+CPJCCkJYVQpgLBFAyAIAgBAiA4CgKACB4vAA+BYmgmD+jYjD9CMTpzgsB+GgNL+7UGoMkOJuqYS0TiSG9OuZshY3QCgUAOAoFgnDWMY7gLGSh44B0Lw7F9VsXAcVxkI/EkQybgoBlG6SMUYrQkgXBuDIbAAGaZsmRckMQQBg6L62hQWS/gnF//D4mSYjkFXaSHckI9QoB3QKfMU4oVZo9Z1o2A19IThOJ6o4qiJRkSh0F+JMUIawTi7azGeAA"
checkStep "igGNgeBjX1rwdP4xSAFoxXPeV/y//mufeE7tGy4V9L//b++6Rs3aIrf1/v93/5jP4XKk9+9//2f/nvCxpbGkEACCIAgDAGAICgLAqAIEAgeBaCoUh4AevIAi+KKsIrifTmEBOIIZg6CU/QiGPeEzx+IYGAAEdx/fAKz0jI4x6hQOfVqPMFoGgPAqCYMgvHWm4RgIH+m4+h//B8/Xg5DrJmzsAYQyXkKIOZY4h2ISCIjhDB2Gg+AK6YBWfi6H6CYOgZA2LIYE+J4BhTVSMJai3SKDKVHLTkTx//BCkULJKQOhIBvCcHQ2AOIougiAOEYbAgoLOG1nI4x6hQOfVqP4DgHBicULxJDDP0GhjACDYOgZAvHEMwhAbDY0h+AXQ0FwcAzAwwA/EcDxDCnq84SYQJmENxbJHGkogxA6o47hlJuUZPmcKWjoel3e0o5/PBXQqlEF49wMqZDPAEY9r+/tv/Pf5Q6+Jk1v6//++/8lDp7nQkAQQABAcAwAARAcBQFAhAE8wHAVBMGw3DLT8IAQvANBUqQcAvXEARfFFWMSVHTlUhkBqf4biZADF+iUBxJDDP0GRSAZMcIw2A0HQRnhD1P0FwcAzAsXQwI+JgcK+/Dw//AGO8wYoQkgXBuDAhBc/gZASX4nwQhhDzHWTIYgDBwoD9B4ngcNODJThsK3aGOkUo9g5AmBAYrCpLs6b4wQhjW7zqR19IThNF6o4SlsKmEx3oTB3amRNb4BA"
checkStep "xQDoB4BGOOs8v9/5DoEhV6v+V///2vvvZhLvGy53/L/jm1+JYIas3vX7Tz69/5TPgo5e+e9PNr3/nvLRNfmw73+0se/f+uEl+LCvf/Tz69/5DUY2PFIBgDAKNojgUCAgzCSFoDhbEaR4mgiBsAQ4DdK4IBFRoZReiGCLNuS4OgsBCVIcg5H+c4bh4GgkBqLIMhiFCYooG5MQjMZEaMsQQIGZqEHkqUMXwoD+/DQikFEOg0Y4fSClBJfRqg4kh2ImYQGBHQeR0QIIQmgVBlCuEUAIDgAAGAICgLAqAIEg/CQvANBUqQcAvXEARfFFWIZA1PsPyUK6AkiogwCAnMM8QbEJBkxAao4Kz6gpA1A8BQVAmLoZh9CK9IYkOa2dZplIZi8h3AKgoshCPWR5/fADLaIsOIPRkgXBuDIbA4ggkBqLoIgwESHodlNFw3GhYclpgwUgaA+AoKgvJKqJqgcGQBJDmAbfcGjAKOpKlKpF+/Lwvg4HTGWhsnQjEpUSRsL4NgCBwPDb9cB7QyKk9EKpgGZyI0YYhgMVkWQHgcM/CGk8FpCiTGGeoNC0AQxBRM8gQ7CNUclBEVQODzCcoRaGi9YfjcK+1wYDCD43Bfj8/fg//EkjhRH6DcIhuT+G5/fB//NIHTIlyFPC7k0QYdwUgaAqCAzCcoRaGgOQykY4Fogk5Q5Jiuk4rQQOmtK3L2gk8wRNHc2C09IThNF6kQTGFQ2CIqgTEyZAFkscC9mOf9GJPxug3AKEA/Ms1zFsDJrQ2TokCZEkWYdAdAyx8iY2wDgBMccY5f7/z/DUBj1/9afaWv/Pf/Q6+Is3r9pZ9//8BEp7jwkAwBAlG0RQKBAwZBpC0hwNCtIcTQxAoUBdbAAMIK7ReltJ7K2LUs4eRyDRFkzQdCH1mGkZ5dy4iHCXJiE8KwdAZDEqQ4AzP85w3CxNAJDUXQYCFLEwQRNyZgGZyIklYhgQMyUJOIVpYugRH8/HgEJLIsv4Uw0gEKDS+iUBxwDtRMxALcsv4UQxCRFciQOD1Jwqn2GjJOmEEITwqgSBXCKAkBQAADAEBwFAVAECwfB0LQTAvXEAhOAbF6q8KwdAZDAHEkOwmCC8oAieEWotfYrwgkvIVQcywwDtRgGAKOIihHEaXohirMiKInB9B0dSNFFnkfzeCQsH7bYsBBFIfg//B8/Xg+CkPIeyimQKlL6ekpQnEtFiGMcYKQNAVBYWgDM/GspgOAKgoshoCECShghDPM2KMb4BA"
checkStep "yQDWQOGGOOsfn9/5DmQ3PhY4448/n/vdZCUWpvhjj7/f//+2J81TIOGKev9jpa/gMER/6Y447+/mv/GiCG7tjhj/7/b++bIKYs3OOK+993v6vBJkVe74o4/3f/qfdCf9EijjDH35+f2mB0vIaOOO8fn//5DHQ/io54449/v/vt4gQGrvjjjv////+ZDBas+OOO+9///7nNEhV67444////v/4gQGr/53/3b/+f2mJ09TBnf//v9//5rmQ3PF8+9/92n/ndDBrf0w73/3b/+f2mJ09TBvf//u/9/5rQU6nJ8+9/7+//nfIh5LW073/fff/f+KE18LCvf//99//5HS4zOE9+9//23/nvDhZvWw73//b//f+lEm9aBSAISgDAuDAAcWQqAhKEOQHC3I0iwNBzP85w3CxN8IQWFROMJCUEwzC/HMxQYA1DcAx+CmDAiWA//HYlaL1EL1J6KsTo2gWBWCIWgiFGCZ4mGN+/Tw//CKGMfYNRgDBDcIw2ArEAJDEtw/BTM0JQyEHQsvgSMWvpRjuA+/bw//DqT0VYnQtBtCsEQsAFLAAbZc1zEj//Ic0Z1T8lGNKy43kUHeug//AkQ5Dh/DmY8/PhEJJFaPslQXAzBMDw+Co7mOX4/fAJU+Q4/gJG//VI+SjGFZ8bi+DKow/fBSo8hw/BTM4s0//F8/nh//NEEITwqgSBXCKAkBQAADAEBwFAVAECwfBeW4IgwAmDYGw7BBDcIw2AiWYYgOB6CYGQUAtCsEQsA6DoDglOqMZNjaKKOpXjvKqR5DgqA6CYThOJmDYMgOKeEIrC0dTnLkZgDC//dw/fI+/HRUg3DxXa0oIjfTsMwBB9HUQh//PEF49Adm8p49AhbcWi//S8/fi3DI3i//U8/vC+/bx//LePEF4CyMqZDPAGwwxh97s/PfawIsSfHHH+vz//8vD5rnQe/+b/O//3fQkveCRCARCcAwdAxXUkBA4sgUBCVIcgOEuRoFhbCmf4zhvFib4jpQmGZqkJPLEGwcgsLCG4QgtBWJQnA7LOFoVglAiFoYBI1hnLw/fASo8hw/BTM+/HQikkCtH2SYfxpggAZCWFUK4SQBgMACAYAgIAuAoCgQA+LAeWIMgELqNYOglAwyFlnE2QRqsLrHqPYMgvHufMWY+waiAHCG4QgtBgoFGGoTguAo7ALXUeSmNdg6b00p+gxA+e4RgIHjD6KsTo2gWBWCIWAoPgUHeuA+Ap7giNE+xHF7QscR5p+GJdqPMFoGgPAqCYMgvHWm4RgIH6cwyArFkZwRCBbkASuGnhMGUVN7x+/LQZgkCtH2SoLgZAALXUeyxoTBBPC58Vp+gPAGD47hHBicQ4mhCjDmRNb4BA"
checkStep "+QDMhLBKOE2+6+X/2IAlV6r4QY/r7f97qAUWpvhjD73Z+f/2JQZl3GOOsfn9/57pEhV6LBgDAmPIYgDBAgzCSFoDhbEaR4mgVCQpCxBsAQ4D624IhIWQREIzkqDWQYolxautoQmYduDq5ktV2JoVg//A8/Pg8EZWens0YcxDhrERCeF4OgsBCVIcg5H+c4bh4GkMw/BdCcA5FhWBWCIWgiFgBM+og+DKowqHt1E2SCIUl6/vA+/PwUkEKfI8fAPr0WTYj0QvRyTkIJpQ7htEmB0YIIQmgVBlCuEUAIDgAAiA4CgKACB4vAWAI8h+KKsQfAdA0FYdQUiIBuDIbARLMMQnAdBMDIKglAiFQfAdAUTRXAzBgOIkUSnL73KI8eYKQNAfAUFAfN2Uc74XwFkZDPAC487//tTzafAR6eoFJAcAw8BJF0FwcABDcIAApCsvAKVYvggR0tB5jwZmpBZWenMu4hwViIBvCcHQ4AfOOFEEITwqgSBXCEAwAARAcBQFAhA8XA6FYBg9CaFYJA0AQEDtF0BRKnODTBqB4DAhb0vAaYodzYidBvBUIgGFjFGHMUISwrA3BkNAEtwwAlYgGAKOo7gYJ6gIlTZgpA1A8BAmFINjDMagdDo7RmCbKIBBmMIDkVQ+MpD0NgmOKEI5z4gsEdF2JUbQrALBELAaAo4gOIUTRvG7JgNL6VarSfjuHZK8tRbhpBjFmCUDwHAVBIzgwN6XYjiUPKKJTB5WUmQCCohhBTAnxYsx/fAifMZYFyeCNSyucMZXwbAFCGHklYowshHA"
checkStep "IhGskcKr/7v/PK27jPw6rgt+v///oYvvCR9Zw06//7/ji9+KE18ZQr////PK27HS4zipc+/3/69hzKUUgGv77d/9/zn33NE81QZv393/Pfe/HR0TjF9e3f//85/dERvJy07d/9/zn//UE+sYKv39v/PfefvPQ3Hh9e3/+/859f/QNfG07d/7/zn/3DE09RYv39v/Pf+/TQUznB9e3///859dDBfNU27d///zn3/RE90YRv39//Pf+fHR0biM9e3///85/PFhPLmy79+9/zn337D0vBav373/Pfe/PQQ/Go9evf//85/d/Q9Zw079+9/zn//EE1nBTv37v/PfefvOw6rg9ev/+/859v7ArvC279+7/zn/3uDs3CZv37v/Pf+/LPw6rg9ev///8599+A9bg279+//zn3/DE0vBav37//Pf+f3PUfGM9ev///85/PBR9Zw079/9/zn33NE81QZv3/3/Pfe/HR0TjF9e/f//85/dERvJy079/9/zn//UE+sYKv3/v/PfefvPQ3Hh9e//+/859f/QNfG079/7/zn/3DE09RYv3/v/Pf+/TQUznB9e////859dDBfNU279///zn3/RE90YRv3///Pf+fHR0biM9e////85/PFhPLmigAKZIAgDAGAoFgIAOD4CgKACB45gFD2O4ihUIA9CsaA4oCxcc5TRBQ0FtxEaZYx9iNIJP02zpsCCLAOVcEq8zSJjcUuRyI9McYi0C6AY6gqDSX5Hm6h6IodgoC2I4EhUCSW4Go0Iy8B4/PA//Dw/fB+/PQ8jJI7CeDIChMXDLWHcWJsyBFZQM9QhE4sBezItQBhRJaH4YAVLE+pgQEmjQlfMyR5GJjAhBkgyCHpF0cx9GsMwBBVLMWRuCHGckR/ExuciAw/fCKEc/5+RphBIdJ0RQRhfKFEWHUg4DyQDtDsRwxAOCY6AVLKIEhRHBpEUUgDD+hVQQUBnIkzAe0YXiQQWORRAGowRBOSw//C+/bg//H8/HB8/Ph//K4//C//Zg//N8/3B//f4/PEckA//j4/vE+/Px/fK4/fH//9w//P+/DC8/vi//W4//F//xg//Z8/XD//34/PH4/fI//Fx//R+/TC//L5/vJ+/fy/fUWHEhZXwbARIIA0JlhFPAO48v/+v//9O3UkJ+6z/+/3+/2BajR0YvP//r/7/HorNFZiv+9u/+v//9OIVkJ+63/+7/+/37iURm4rf/7/f7/bHYRGRj9+9/v+v/fguFVkJ+aBBUyQAAHAMAQLARAcGwFAVAECwzBLGsdwFDpQsLQhAgVDSCxoEHDmQYkjkR6ZA6Ew9DnmsEUQN5lOmMEqAxHkhGOGMh4sSYlDKygY6hCJAQbI3PUjRXCnI0uqMQ9jRJFIGa4YgbP+OBVLmnEVYswEijQlfWKZkjyNSGBCDIBlFOSLo5i7NufoGjuESJAyM4wgeII0C//F4/vBdGCi0P5exGkkHiK4EhcGsMwahjJlBKQ8BZoh2B2I4YA4IgzZuOZ6g/Nq0AGG4wgkPi6A//D4/fBTICbM75exGkkHiK4EhcGkMQQhwJjFKNMApLhOCSJooAYYgMDOM4HmeIS+oEmpaCto8GUE4/PA+/Pw/fCmQ0Z4exGkkHiK4EhcGEUwRBqWMhYgxYhHA"
checkStep "YhGskMCn/93/PfefvzwePEd+3f//859fQD79Q05f/9/zn/39Ms3DRn/93/Pf+/T0wePEd+3///859dWD79Q05f///zn3/dNs3DRn/9//Pf+fr1Q/Ooc+3///85//XD97gigAKZIAgDAGAoFgIAOD4CgKACB45gFD2O4ihUIAFoIMgCOItg2QNIqfMKR7AHDYZgFUyMgRYNISH04SdADCARdkfB5SsTxwRFHvHcuRhgwFVIydMvw8EhfiCcEq8zSJjcUuRyICDItALAiXsOQ7AbEcMAWGA2k4qlgChEqvsL4NgCB6hUkI9QoB1BMIwdBOMIdVUA7D0NQQDIXiqG2kYrlXQuERPDHmuHgjCmOoACFBEmA//B4/fA+/Lw//B4/PB//Lw/fD+/fQ4hWDxL2F8GQhA8TQ1hoAFJCX8AIh1/93f/+7BqkR0Y9X/3/f9/v37RFZiuf9/v/1/fAPFVkJ6+z//+X//B8WUDmo7fv3f/97vHQVGRj9+9f/93v/eAWZEN273/9/X/379aVRmo7f/3/f9/v3zVFZiu/9/v/1/fAvUVkJ6eBBUyQAAHAMAQLARAcGwFAVAECwzBLGsdwFDpQsLQhAA8mRNGdDeMMKpAxQDHDc7x3J4nQbv9BjFmQcEq8jROK3IZEIMgEUW4Itg7HqxAGr4wgFLazo5iSOu3giUGbJ9g6AYBw/fB8/fg//IUGIISJoHa/36G8YoAxHkhGaHYjgjBglByM4IhrTeGpHCHFADUsYRbGpp8vxmGIJw/fA8/ng//FcTJsRqvCm7DmQMWolQ6hQDqDYQg7CgjFGr4wg0VWsoNjSY2i5+l8LIZggCOCIHAZM+/Hg//G8//gxClBqQk7Yeh9B6GIoB/QcUgfCjF+EMh4BA"
checkStep "chGidAACCIAgIAuAoCgWCqDYQAgfAKLYUhZCWCIWA1U0rx8CJG4TCnjCP8dwjCm04iT4BG+5oT4h3IFJWXshY3QKAHA0Cw2BXMc8AsgS9HdcgnOi21QYnQtBtCsEQsAIImkV+40QI3x8CBNoxT4h3IzHWTE4whAqO4an1M8GwPhiERBaq8AIk1/9/X/7D8YURmo7X//7f9/v3rRFZiuf9/v/t7z778RW/ho1//+3uPv/zJZ9HiW//7f7+8/Onk9eBa9/v/t7z//0SENz+z/+7/uPvvZHL9FyO/7v/7+8+Xls0XI78v/+v7z/bVyybFsz/+7/uP//VKD0M7P/7/f7+8+uds8WB78v//t7z7fYySfhsz/+/3uP/vXJLvVwO/7/f7+8//pMQzs/8/v+v7z772xSfhsz//6/uPv/XJL9FyO//r/7+8/Gms8WB78/v+v7z//nygJX+z//+XPN79SyD0Y9P//7f9/v3DSNYiu/8/v/t7z774xSfhsz//+3uPv/jJL9FyO//7f7+8/Oms8WB78/v/t7z/fpyANz+z///fAN79uUDmo7fv7v/7ew7Vvk1fI69f//1/+APVVkJ6+3//+XPN79qTZ9FWe//7f9/v3bVFZiu/9/v/t7z7bBySfhs3//+3uPv/NKL9Fye//7f7+8/2os8WB79/v/t7z/fEzSfhMBBEAwAARAcGwFAVAECQLB1BMIAA+BYmgmDcEQonyAOEYFBwNEheKDUry+A9TGi0VYnglAmHQHA/RsxpMQ8hSG9OuZshY3QCgUAOAoFgnDWMY7gLGSh44B4IgwA64IRGMMQQE916b0VYngWBWCIWghQGuBnbEEzHnyA5OmXYfguBCaQDGNZUABoXgiAOb4ZB//zYJTZmdBvB2K0mYawng5DrJCcIYgDB2GASGYYgmOe6oEj1bKEAOW4qjOBSmYsiVKGoYxCyvQuF//B4/vGlByeEEpCRuj5F2HofyQkuC7EqNoVglAiFAOWYsiXMyF5+l8LANB4XhCKMnQaBbU8Yy/fJKfwZCTHcYYoA8/HjtJbVOMYgyQBMKxcCpFkbxZCHG+/vR8h+CLXO3sL4NgCBiQYxi2MYUi5ESLI3izEOMwCg//B4//E//5YsQZgKE5OmXYfguBCaADm0uxLIXioBjmMKgQvArGsAQCGhPg//C8/fA//J4/fBxH6LwvCFUYcC3Q4/vB//Pw/fE+/nA+/rw//F8/nh//NcLA3Q4/vD//fw/fI+/HB+/Tx//K8/3i//XcL4UAGn4GmbIOSx//O+/7h//f8/Hk4D9F+EsL4NANeWBMN4BA"
checkStep "dhGidAACCIAgIAuAoCgWCqDYQAgfAKLYmg/KWCIWA9aItnjOhHiRUkYdxGidDpAcAQLAbHcxQKEHPghBa6QhAVHCXEFYnQtBtCsEQsAQ+FsTh2U5JWucuRhgwFVIydMvQQDwpCfSkxAzTiREe4NC5DUNwvDtbyTwkGpBDPQDGjlaQ8GZXwbAFCoRRRiwFPAYY9f//1/+APHVkJ6+1//+X//79eURmo7P/7v/7+w7VpMQzs/8/v/1TzeP5UWfhlz//+X//79iUDmo7P////B0s3LTNYiu/9+//HQzePPV2blh3/+7/uP8e3LZ9Hie/3/f9vPwjVFZiu/9/v/1TzeP7UWfhl3//+X/379aVRmo7f//7f9/v3zVFZiuXQABAMAQEAnBcBQFAhA0SQdADCAgfAmJo5AuhI0TZgaV2HobggGSMwZChe6MsCokRvjbGbI2NkAIFgDAaB45gFD2O4ihUIOeASGYYgmOe6oQA4YhrO6EIZixKWpYgiFLazYWkmLaoh8L2wxRA5W8/Hg//IUGI7RQkKE5OmXYfg+JDR6KsTo2gWBWCIWA4YhxKexIXk7XyvA2p4hCtp0EgiA+VogCzJkWwGFPm8/fgyHcmw0BHGGKA//LYbyWlDDGoMUgzGeW4IgwAw/fD2msV5wgBKDFwoEzJkWQuFnJcY4/fCxH6Lsc5czug3AKEIChFLazgjAyBYugRJmTItgcLOT4wALA0p4/fAEm4/PB+/rw//FGLUGoCRuj5F2HobggGwLIXioBjmMKgQvArGwcBJI2DsVoNBFB8rQBFhJIHgEEKItHAzFs1aPAizQeM+/LwSmyMbSUQS7m9AtJ2KQ1A/O0uZPAzfcDrNBBVckarA5AkgQBp9AYugtW7BwiJJ20uZPAxZIPG//PYJTZmNJKIpdzeg2EbF+EsL4NANeWBMN4BA"
checkStep "eRGUFbBp59W99odJHCkB5X2Gfz3A2Pv3AQmAd/6/vVfPaXyyAZQ+ln/9qwdfYx+gY2Dt8+37333vvPfwNLimMBCAYAgIA6K4MgLAqAoVglAA8HwPA/LMTwfDNHMPQBGnM8IQkDAkEwpCrIsowiEOH5NjqO2YYHjTmmcB+/DQHnmQBcUWRyiAJ/I+OsXLZ3ZlwKHUeC0DwEA7AkBx0DFSk6SENPKAQ1AfXMkA4/fAvrqQMvQQDl9iREI59Vpr4ez9edUFZIQMAdNc6ykLOMIRR+ifEJASB4AgWAAY1ghQQ1A5AsAQCGLYMkwLFpDohhwdy+5djRiug5SI1HM8wHAVB00w8CNt+/LwPiOOL4Kr0nYvWyuzKhVOo8EoHgJA2BIDipHKkI1lIawBBFB8rQ/M5b04SIGZqM5CA9GIRhzNg//DMKrJUAHlVM6rPR+ieEBPWPEy5rS9hpA1A8Bw3DROoZkuTBSal8FpCiTGGegfHGS0nYIgNAeBorhmGOdpplJX8gwpKJmcYQiClBlykPA+eYZiIH0MS3JW/8/ngAJ5JyXEFYG1qrYHPAEoN+mvZsfffzQNkb237b8ghP/ZLDZ91QkJQAADAEBQXBnBcBQFAtCsEAg/A+B4fhZC+bo5g5BKw4khHBicgkAWRYjhJXxT6BYCgdAygY6hCJSdJimHFAoagvLGS4dlVmqqx/fAmE8+q0Vcv5evOqiMEIGgXA6aYyV8kEApAcAQLAAwBB6RYhG64IjFnM1acSw7yeFhSSH8FpCiTGSCofmNGmcFPZvWyuzKHUeC0DwEA7AkBx0DFSk6SEN4ggeEWo5DgvHicQzoSE7H+iUBxJDDPAQ1A/O8dR9DDJ8uyKTpMBQ9l//BE8Y9QInvK1HmCUDwjgBGlui7N371RVkhAxA8CQXDTuinMja1VsjHA"
checkStep "hRD4wcAn/9qw9/d1XkczGoJBgDAKdZDgXA6aophTXaaBoDhWEYBg0BvI6BYCQjhCAZAEAwAARAcGwFAVAECAWAIdgFC4BRVgoAvIeC0DwEA7AgGAKOIiheDaLYwh9BCaAHEkMQdBhJsLUcQsEQsA+hAPU0M6/PANhC4osSgk8Fje6R8FpCiTGGe4BRUgEcfAaMs6K2xDgBUcUs67tf9FDMDiuf9fXK2/uAPvcENW/3/d/e/7C8eVR0o7lAwBAlusBwLAdN00wpLNtAAOLIVgOEuRoFhbCeTIuh9FwqBxBsAQnCzP85wpDpDM4xCB/roICBN0cC8/Hg6EdF2JUbQsAFL+EsHYpxTgeA2BIcAUXQRN+HpiW0hSEfRqgYiBcUQQkTBdF2JYJQ8hMBrCKFcc4SQBgMACAYAgIAOD4CgKACBANBsaQcALA0pQ6ADesQw/KwwAoBgiDiYodhBH0dB4/fANhC4UhYexYiQKJGmCUDQaFnOsPQQD7XuB0VYnQtBtCELgHESM5wgEFDMin8EoHgJA2BAJDUXQsAo3g2CGcwPksE3CmCUDwHAfTUUjqiia5fkKa8Gw6H/MuB8JoExXkKIOZY4BYYgjCqwJjm8jgXq6N4rlyTiNJUHCtoLoJju4RVg//CsfI7RQkKE5OmXklorwOhaDaFYJAJmcYg9B6GIqlYqWYhZqFRiP0VpvQ8kVXxOeAA"
checkStep "nRDcguAr/7WcVfYdiBwXDtc+37/uU4efbyLNimEAOAYIgNAAQHC3E8tQcDHQsvgFA6UQRkaFLNMBoxQmgVBlCOOUAIDgAAGAICgzAuAoCgQAgmAWNIOgFA6UYJhKFg0FG4AAADkOu0Pa0TIltJhSSMkO4vyUgaA+AoKg0K+m40hAM2YYHj1L+s4Nk9BA//BIgTZmRf7CeDoQgPOqxEI5uxcjAKLEOPEkIygvCiHIHhADiIAdH0BxbtfETBqB4DAEYZjx5iaJtQKB8EoHgJA2B4LAYZgkB6PIeg8CQvB7DE0gcAKTQyC8DJxycjWDdQcu4HxUgaA+AoKAkDwCGvUUmQxDJIcwxBKJLgAD2HobgZESpYWE+/HQrhRNxRS8VIY2R6tzFtQOYU7YthlEqUogBI1hADiIgIGkAqhwflpA+AIATtkzDBJiM4rg4BIihuDwCGvUqVMt4XizF/ImC4DgqA4ThyEKeIBhAD5JOX0CJ2xDABe/39dB0s3LMm1XL49f33F8/ePZVkJ+aJAcAwQAbAc3QgBzIA4sgUBuRoFh3EQcAnO2D8EoHgdACHAOKoIlvCjDmf8QrbwnhjDXCKAkBQAADAEBwZAXAUBQIAQcALEQDAFHELZcQNAVBc6YPQJgnA9AMBwOAfBg+DSjAtF0B5WwUgaAqCAlnEqTRqxBP0+vtH4gRtDLJUpQBDQ6CHF8fC6Nw1JXZyS8XZKQNAfAUFw3EBYgcAWw4liyEA4/PALXO3sL4NgCBiQYxi2M//DI3x8ijTl9mW8Lpvw5hgERG8VQ8A0AQxBxSGHUDA5A8SBRXaBFfYMx0CnLIwCpf8GYcwYi4JxOeAA"
checkStep "xhJHgtBOOM+f+337pJ4zGM54w4/5/fvHngPbwkjjivf9+7vQBIal+OOK++1/v/CFgoV63m/7/u6/+NSyLdgWb+v/7q/7/cB90IaKBYCgdAAgwB+PYihBBuLwjClFM/QAD5FE0I8gDAaB4sgUB6Q4GhWEuJQ9Aad0QoYgNAeBIYgDB2GoXk4TePZlgvFOgACK4ogUHuDZ3jQVM1guB+/Lw//BaIsW58QQiID+KIeg8CCYAk/y9L5X4/PA//Dohw8jaqrLDaEeITwqgSBHHuEUAIDgAAGAICgzAuAoCgQAwfA/A8ow3AlFkkwoC/LMTwfDNHEPQeBcEwVkcCDBsBwLABDcIw2A9iEfy7JLK4Thze5EUHwgA3FgEEO44AF7D0Ng//E8/vgWDhHmW8Lx5icCJASB4AgWAQ9AXHcFZdwQgYACGYbgeRePFlI2xDgDaz/d/97vHAKGRj1/9vXfY1/93dS6+ho3/e9h1/3fVKp7Hie/39dB0s3jPl1XY59f33F8/ePhVEN6+3/f9hV/3f7Jr5Fye//d/97vHAT2nNYSJA7vsBwLATAsDQwAHCsNQvIxnACHYiBHFYqxpg1KCYEfoUwlABAMAQEAnBcBQFAhAg/A+B4RhvBKLIJhRF+XYmg/GaOYRh4ByLA+UIMieIu04sHw/fAupE2oCRujsEnCaJkeI0g6AGEgEEmM5xo/RPJiPMmIBQKAHA0CAEUQ6CHFk6wdIo3AXnclJLxflpA1A8BQVAfTEgRdA3FgEEA4//ALXO3sL4NgCBiQYxi2M//JI3x8ijTl9mW8LRpDnLs7JLx5hgERG8VQ8A5FgGAKOIiheDaLo7gYJqDYfg7CCaAkRSFJ8Dx//A+/LA/M+/Xwpg7OdQqCW6I+wKgpA1A8BQVAwnChRcpxZPwxCnbcTVQMRdQECLf8M6/vB3UCbUhI3x8C7D0NQQD+hcK4JRLh0DhGUHwgAqaYqhJTo4hEEjJKdsCI+QsjHA"
checkStep "UiFpAoBKOOU9v+70jIw7iMZ4w4+53fvnkCiWp/5f///r/73HMs3DRn/9//v+v/nwwePEd+////6/+NHDd/Ey5////r/7/dM09TImC4DAA4bh4GGNImmtFamJthTdgVDiDY+hPH6Z4wkKZOdIUiUW+RRRE/2UUQQD6EYfRtCfFEPQeBBMkjQbFGUB+/DwCiCEfQGa4YQtibJLNKB8EoHgJA2B4LgwBkMwEDLcsvoWhvCiHIvgAGgjg2tpbw/kFEFI+godgNCOG4ACOA5Th7R1KWJojgUCKKoYALfAyfJ0C1FEmg//BkQ5DhJG1KmfUhI3x8CdDE04fysjgAZCWFUK44wlgCAZAEAwAARAcGwFAVAECwfB4HgZCaOgeGSQpSmWXsGxxgPCBL+O4RBpL0JwxgiE+KIvg5BymQaBdAsR4jwWgEApAcAQLAQTArG0zwhJVykWx+ACKIdhOBaH4Yw9AfFEPQOCSLoDg2BUWSnIyloQQRi7BRJaQUC4JQPATAsDwXACKIdhFOaH4YQfCfFEPQeBSLoDgpD+so6gBK6X5+iOCaHYfgNC6GIlAvgoskcJqa0n4fiCBiQgfGK8oikWQ2p45ELDUEg//C8/fA//J4/fB1KKSM74XwDABUcco6f93pnDFKr0vN///1/veAqYENWfTB8BAA8tQcDjGETz2CNzk2wpOwqBxBM/wnD9McYSlMnOEKRKL/ooIifbKKIoBEUwAHBYGYEkIygvCiHIvgAGyRotCgBV//BYBxVwKjbEeV8JYpRJgnA9AsDQ4AQQBHF8fSAG7eEqagx5hgERGEwAEGQGBvJoGjjg2tpbwnhFEFI+gM0wxgxCBByEsKoUwxhLBFAyAIAgBAiA4MgLAqAIEg/CwPAzE0cAaCwbGnOY6gqD6I8bolx3hnA9AMBwOAfB8ow3AgiLG4IADcmQoKFqeSUaYAiiClBKLceIIRkBfFEPQeBzDkNBkWQMHbi49DIlACtYy4+hgIlgqQk7YeRLjvPrIKQ8BR7AbEcMQWB7aAfKcmw0BwiF/bUETlGRd4/fAhNKUVhI3x8iWGlGGg0lQHBpEUUAhWYtw+hyAP0uFkAIFgDAQTApVc6gpDqOojwvhWGPB6BYCAIogjC+P5biAMcmwuHhqGYojgiC0wQhgyA7HOPEkIyg4Bg0CAAAkOqQQLlXj3fSiViJJTspxUVaKNMApLhOCSJoogyZCtsfIISJoKE5OmX0yoAxHkhG2Iw0BVHMQx9FdEsPQ3AMB5nxvhPBDFeAA"
checkStep "LDOwRTBG+8vf/9P/D3w7OoMee83//+/crEiG7957z3/v//91N81DRnvPf//+//yxw6Phc++89/7//fdDf9QkzDWf4rgLFiHoCh9H2HobAY5hbWYegWOymIWGxS8JiGGW2IpCTaU3J8wtknCjGS34AgWAaQ5sgUBiToDhbESVoFhbCkRQzCBk8KzzQZmUYyGBHDU3BIFjFAK4ocAhtckQUI+h8/HgWDfISf0s5ZTdIjXMcxQlwDRBKAkBQAADAg+PuG5vh5B4qg1CGVJBkhLhH+RsFIBQKAHA0CAGtILjDPW8I/jSRa5IWmhP2/4TkPaGvodglN2IA6G5VmkSiKJpn0ay8Z9nTaC6A//DonxCgPJKoYSTti8VvxaIpwk6O6ZxyA1FMhRyLRFxsAjNEQyDFaO9/XA//H4/PB/CyxEeoUy5EzRwyAXFsWwrMJgMcJ8wPioAPAAw6DXKUhw+D7D0NAs8wNLYRBYwhPRGOxLIJV+M8UItx2iRDpbSAkCwBAtA0gyZBxJA9d0pRKGRUIsl9L8DZgxngPEpPa28sxQFxEBBFEgByIgeVO3ZbokMKsJLYMkjCdC+gM0wGB9SGYceIIRkBfFEPgMCtPinUAIDgBAo/j/AqK5vBNJ2K0yIBgWAQWGliM8x+Hf0mQUK5ci6I0kwKHVBaZsV4BA"
checkStep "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"
checkStep "BAaYxUBjX1/N9l/7Xghox6PeV/30X+//LUwE9753f3bf5//4J90RYnf/9v9l/7zn0THh9e9/30bf9vGwZtCm6gOAoFg+YmD6VnuPy75nEAA4BkEJ6H5uDLAsTthgsBCHIuROm/XBw+jFQLIQmgVBlCKAkBQAADAEBwFAVAECwfBHqcjSiKLq0oSOKPqMADaCoUhAIKsAJD0fg6HS04xD2sp7inRmr5/PA//D4iZP1FAHMWbYJhkA+koWXDhIBvCcHQ2AIZg+DKCogiad6Dq7inRmFJGlkF6fRjEz1420/fB8/fg/J5YOYs2wSCFMgwAwbHx6cHUeQ7E8VQeBx187TOi//E0IZnRtiXHhOcnQTjGCvM3R1ja2wDgAaj+7b6kk23LEK7sW3H/kAAA8ASiE3dAA1WifMBZpR3kXBekIcg+efG2D2q7fWKA9xgSF2Lo0j+em15n60gIBvCcHQ4AfOOFcVLr2/rAYB0evFEITwqgLBFAyAIAgBAiA4CgKACB4vgDVuRJRlFVaUJHlHVGgBANBoY0vhuJuDIbgHJQyCKm8bYUzBj1GWSoghyCSSoPomOSjpEjYmmrBw/fAifsCZPhjS/GyKEU9Oxxk6gzM3D2q7fWCgUAOAoPmXdQyCNS6qcwYthlEQYAgiRmvYPxvhQMdF2JEZwSgxCvOCd4OBg5LqNaPxvhgdDVXE2VYng8CWCYu2xkXm7o6RNb4BA"
checkStep "MAWolkBKOEW9y+X3jFEhV674449//+f/2QEG7tjjj3////9kDKYs3pZ1TQy7vbjFENUz3m9vJ9/++/2Q0Afdb2/m0//7/kDKD81KQo0gdB6IoQg2B2IIlAAwBEFD8UwPLRPkPTzEL1sdwxDCsofhPEuHpOhCYGUpYiLiqyZ3EAyYg//AkZ5dySjQRDlGDVCoHQkgXBuDIbgJA+C4BlqTiUJcgPHib4/fA//FIcRQgMBrCKFcJoAQGABAMAQEAXAUBQIA/FIdhfCK8oikWQaMZVlfZ2TAg5ByKIpjeEAIjB+/PQAlQKBLCFNUaMUJgeARCeF4OgsBmA4LgHUqOJSlvBmpoVk//E8/vgSG9OuZsuY3QCgUAOAY7gjHhLKSMIb2wDgBGvqv6Be8/LCFapm/9a/5/7z/vaUkJ+63r9n/////8RRm4rVgQpBdE0OwGBpEAAHQUMAAgaLxPmgEsYpxYoeAvCMBw3AzUuFE94pwNjdDpA8cAg4A2L40htJ6q9JIU0QpxQ9AiE8KwdAhD854UQQgMBrCuEUAIDgAAGAICgLAqAIEg/CAkVQSHAaCIAi0B2morWfjQRDlGDVCoHwrATA8NwMlbBlM6dczY3QCgUAOAoFgnD2O4ihUIOeAgmAiDIAiCL2L40h2KSHAOIouAVN0bB+/DwxptJuc9JYOzCAJB4ng+FWO1XwlrPB7CeDoQAtgGLUGIU0QpxQlA6BEJ4Vg7AyGYCgvAeQp6kIVAWDZQ4tmVI7J0IRJFpUsLBByUEQ+ADWU2wPHhgscy+S+/HQ5jhC3CeSsL4NgCBiQA/M82xgwnErQ2ToRiSKoIg8BGsoshfOiXpKnMiY3k1CCK8/XgxClBOFkdZQ2shHA"
checkStep "XgmEB4BlZ7TS62HoFg4yPFUmtvJ9f/6uGiPrGy4V9fT3DejhQ+sYKrfxtfHVum/AJkVfu+F3/de/6eGgfZG06X9/X3n/77A+saIrf1/f9//tnC4zqhIIgAAGAICgLAqAIEAAgfAmJo5ggFixJbAoIgRFK54+xHh5DrJCc4OhuGCG4QgtBKbJwkVEO6IpDQxFHVMMweJA8/HgsHHtKDtPrG1GouHZKspQnEdUcpyeMXVMJS/k//BUWorwOhaDaFYJgYBmHQNF9aUjSnEXVmi8Ro3xNj1FbI2NkAIFgDAaB45gFD2O4ihUIQvANB8eRAE9VUYxVFTiAgiLOqIMg+OSxIRjHP6coyHLBg//CUmZXwbAFCc/oIRNkkAFtOEOfYNRgjqIhOcnQXDBDcIw2AltEYyCAwwAofCw//BeD0Ap7S6hQDqDYQgmOe6oQw/fCqZurYvQXhdC1G0KwSAxCU/QiG/6Izg+FKqCDm+/Xwug3AKEICh//GUkoGSkgXBuDIbAJD0JQyE/62CIWA9BwkBrgsBSnETimiUI4Qi5AmB8L4uWYtZDPAQoMbfSS3+AtA8gJe32o/Mgz38H1A9Z1QGvq/b6ewbMEMDq0f9Lu97oy18Hwz6Mh1v4+vz7X3/C7pnCO/+r/A9vWbD1nVD596/vp7BvRiwe6Jk3v97Pd7D08Q9Z1QEEQAADAEBwFAVAECAAwPAzE0cQwCx4kNAAFBUWwoCokj7HWCAwApRP9I2Yc0qMU3jMF2UoTiOKuUZPmrKmEJfj/K2LpI0//A+j0rIrQRrDhzHWTE4oKSoD3J01QwAHCsNQZLBmsiwRHJdAKu4oihB2LBg//Ak94oVZo9Z1o2A19IThrK3CKL0VYnQtBtCMPAHJE2ovQZIXVuF074mx6iNE7GSAkCwBAtA8cwiBbHcxQKEoXgmAevIAi+KKs4qiJRAQxFHVEGQfHpYkoxjHdOU5jlAw/fBKzsL4NgCBufMWYoQSgiWHCnPsmIwRVkQHuTorhgBOEYbgyWCMZBAYYA0PB4//AvBag0dJ9QoB1BMIQTHPdUI4/PB1M3VsXorwOhaDaFo+hfdkZQ/i+CDFiE8KwdAZDAQRAhB8cRnDJWUyRtBLBIzg+F2YYrkDDSU4zlOKqD4Sl9Yw/fDKzsL4NgCBufMWYoQRrDhzHWTE4oKSoD3J01QwAHCsNQZLBmAJDMMQnAJT8rDAHJscRFMXaIshLe//PI7xRryQ7zqRtBq7RmCXVuF0VYnQtBtCsEQsAoPAAOSwyFVwcpRYDiQ8/vg+CvrOaVGafWNqNQdPyU4qytgkCtHMHwMA2oITRWihC31CrNb4BA"
checkStep "rAW4oRBpZ1fv95/bjPIk5XWmt/y/f3v/eCf9Uw4V9L//77+7Rs3aBnf/Pc37tbHmoMcze+9/y//3ufgCf9UggACAYAgIAuAoCgCECBodgNCA+D4Hg/FmJ4vhmDyKYXjHBicA9C0EwCAhP0pw7FBQ0XRhF7FU6hxNImppbufhTGyB4ng//A0UJnQDibm5M7mEJ4Vg7AyG4RivB6YCOIIMBtf0GSRHkDQ6AtrcAzYQxZspwlKTi+/HwFkINzDGk8FpCihHajw4NrnkpTVNZK0RRWlWDNISAkCwBAtAgeBaCoUh4AevIAi+KKsYvgSPyq43kJRgDCqLQMHbisPC/E0jQUML0UG0ULfA89Qkj//C0nYOzCgBJfRqgY4h2IMR0RVx/kqTNAjB8IIcROhIBvCcHQ2AwBBJDUXQRAhJQOA/EkOQ7KHw0jQUML08QRVDTtEdy7GjEN1wkJfAspA8/fgeFLEiv0oRRG/mEiRmq//E0n4CygkvIVQcywwDtRgHEuFGFYKQNAfAMGw3DPCE5gtbKe8eIcxMqZDPAIINr+7tP/fbRQMFW/3r9pZNNrBkhR0Yvfv+nm10sGYGGRj9+9bfaWTzagZYosybFI0OwGBAAZFA2kAQtlJIBLWakYobyViXBuDIcgPHnCamE94pw2iRDJASB4AgzCSFoDhbEeEIyBBFEwYsQJiVBlCuEUAIDgAAGAICgLAqAIEg/CwfA/A8vwMB/N0cQWB7a4RgIHGG4ng5BKwIbiMDGvJsn1Ty0pqmMFajoji9YyqgcA+1A8/Hgbm5M7mEJ4Vg7A3a2K8w4PRCgUAOAoFA0LQTAvXsXgJiS1pGgxA8T4PxYhtCRCeF4OgsBwBB1FAj3kpT0FPvkp4hRPi1D1H8BwjAROKR8FpCiTGGeoNCAeQYynbhGlBAxeo2lgaSVZEH+/Hw/fB8/fg4DhNWuUu4o1wo9Z1o2A19IThNFbFCeseIkzXl6DTBqB4DgxA+e4RgIHIogfCjF+TUiYG1shHA"
checkStep "tgmEBYAvf/Rz6974TNQ/qMIIgAAGAICgLAqAIEAwMB/NEsQMOZDoIgVE8fyxgDJzDM8g5ESLsFwGBHDOkkAIFgDAaBABQ0XhkBU/wUKHDSRsAQbEyIItw6AtDcMIFRkgXBuDIbAIjg5ESLYhAUuYTxHgCC/C0OwGBHDgJDNSKEki4QygkvIOZY4h2IgwAyIoTg5ESLo5iSOu3AoBgZBKOIihDNSz4GiHEaX41DDO0Az9D9T4/PANECpUu4RYnkWfVB2CsOoAxHkhGaHYjgjBwkhGJFCSRcIZ2wDgDaz+/f7/bHgDGRj1f9r+/t/vdAOYosS/3r9pZ9+/99Dp7jwev2nm1//3HQkuPC79a///t/ffjxIsz63v/oZ9+d8TDp7jwe/+/f7/bHIGHRj1XQABAMAQEAXAUBQIAg/A+B4fhZC+bo5ggFixZFosBwBBaDpoD5MMdQ6AHwMQ5hxfi5BDSqg4khhHajosgRFYOh0Ci5w7HIlgNKCtITRnh7FbQ+T89ZFh2B2I4YgsC21gZBO04GiOCnCyUYThOJgpDgmM6hYMl0aeFJqD//BIsxsn7FbQSe8no0wAkuEKKgCInI2K0XIBQKAHA0CA6FoJgSFevIAi+KKsAHEImjNRUUQgHFQ0jwCt9DbFWA8FpCiTGGeoNikAyYAZEItg2QMdBRgoOpaA3Auf0lYrwui6HFIGaodgNCOGYvgSPoBgiDeQIqwYhaA+AoKAo4hpD+3IhkQXg3AS+w//ACbM75exGkkH/JKNMApLhUCUARZjFNbFiE8KwdAZDAHEkMQRAyIItgFCQDARMUuwMJdQkypzwUgaA+A4byfCbEcMAaAo4AoEm9EAAGIFQJky2keFhSSMsQocR+muPBl6IcK4exYhRP9ImCUDwHAfTIqgcGmOIdgDYGo8w4PxgkvIVQcywwDtRAhBkRQnAzJkWQzFlccvBaAo4gIGeQodhOIS54+BRFkSQODFR8ZSJIw//CCpUuo7RmCdS0WIawYipA1A8BAsRxFNBFdozeOFpkpQXiOD3L2gk84PRBiPIDN0OwGBHDgGAKOIihHEaXIqgcGEUQyEYWgDNSz4GiXPEQy+GXZM4AdEkPw/fB+/PQfhQKlL6ekpQnEtFiGMWYKQNAfAUFgZBOw4GiOCKK8bwmCdSAHBU8w0BJkE6C8GwwANZ0DRyHjpkWzrIRdwtp//GE2Y2z9iNIJP+TUaYASXCdEkSQRB+soAiZOKbIqgTEc8xcIlzECyBNj6gCBak42kDW//JovwimoBPM2KMb4BA"
checkStep "uQDWQeBGOOs8v9/5HmQ3PhY444wdn/vNYiwyNrhjjL/f//+ZKRYl+nf/Pc37/ZHmIscze+9/y///nfgCd/UgEAiE4Ag7AAAnFkKQoChD0hwNCtIcTw8DfO8tQcDPCkVRkDTiAJDUXQRAhJsSwbCFLEwgtBiFAMvSjM7L+/HQviFCxXa0oIjfTCxITF+/DQikFEOgYfx/fBSoMI5LSFEDP0GBreabEuo1QQgMBrCKFcJoAQGABAMAQEAXAUBQIA/FAHEkMQdBFBEmwhAbDsEQsA6DoDglOqMZNjaKKOpXjvKqR5DgqA2UoTixA6o4RgsK+mIfD4//A9KWIEfpRjiM+NJEjMV//J4CygkvIVQcywwDtR4Ig6BwDCXZiCMFoGgxA+e4RgIHhLEMwhAQyElYglLKPJzmOQtGa6UfwHAjB8IQkDdXo4hPLvHaq0VYnQtBLBELglOWzomieN+qoGlxA6o4RgsKY1TbjwFtGugMja2wDADMccY5f7/z3DUBj13xxh//9/PfMxIsS/3v/+3++/99Dp7nQe/+7f7//3HQkufC597//tv/Pf/Q6+Jk3v//3+//8BEp7nQkAQkAHAcHQ8FFZAAOLIVgQFCHoDhbEaR4mg5H+c4bh4G+YKkpRmKZCSGougiACTYlg3EKWIghQMyUx2AxCw/fASksgw+iTBJUGk8FpCiTGGeoNiJGQYA7LkYRtBLBGLMfIwhgBOEYbgVC0Jw+iTBaFYJgYBKWQGBzJ4/fAJSWQYfxpggAZCWFUK4SQBgMACAYAgIAuAoCgQA+LAKCIEjDBQ5Cfg0BxbttCTBqB4DgxA+mQaBdAMdQ6ADUMGUVtTB/JGk8FpCiTGGeoNC4IgwASso2glAQ5CfgclZrwUgaAGD47h7HjFmPsmIwhgBOEYbADD0JAY5iyTOGdKI4RInvK1H8BwYA6AYgiqakpojypg/EaFYJgYBAUuwHILXUeyxIyIItgOIbFOFE8IkzXl6DTBqB4DgqAGD47hlJeEIyBgVfMnQaBbV+TMW4o1+saUdPyUYThOJ6o4Sl9YyqYSEZEMnQaB9Bw/fB+/PwfitC0BAFP0kx/fC+/XwfitCnCmRNb4BA"
checkStep "TBW4ohBp59bS/7v/TOoMwX3mfvBN7/+NWQ0QNfb+9G08/73YBRD18t5/bS/+v/TOoMwX3m/vJ9/++/2Q0Afdb+/m0//7/kDKD81CCIAgBAiA4MgLAqAoAhQAaHYjAA4HgZCaOIrg/I24QHBpEkuwPBzDkNRPC7wU4RjJrq8Lz8CdDkYAcqwHMzf4bg//B8/XgAKHhK/sUyIHlbkMSrIaCIjB//BIYx3BPK8NgdK//Hw/fC+/XQRiSG9OuZsuYDxuhEApAcAQLAbHc8gweK/YkD9MiXsOIKwDAIW/3f/9/v3zSFZiuf9f//1/veAKZENW/z/+7/uPvvlHL9FyO/7v/7+8+vlUIr0/8v/+v7z/7WShla+z/+7/uP///JD0M7fv7v/7+8+Ogk1fI69u/+v7z7fiSW/ho37+7/uP/vJKZvXgev7v/7+8/XwMQzs/9e/93Tzev6UWflh3793f//79WVRm4rf/3f/90s3zOl1XZ49f/93/9evWVkJ+63/93f//79cVRm4rf/3/f9/rHIVGRj9WBCtDsRAAAkVwfEkSAkgxBO3e8QSEMF7u1cEq8zSJlbAo2yjiYcb/qVN/I3x8C7D0NQQDJG8QwlIfHeSE94pQJjeH3M2QsbIBQKAHA0CQqA3IcTgbPM6aCRmFxNAHFE1Zsw8jKEzLsPwDhJErCKFcc4SQBgMACAYAgIAOD4CgKACB4vAA+BYmgmDyK4PiNOSJASw4AnbPeIJCmid3aOCV+ZpkROgjECtUGoWVFicH6GIxQnhSG9OuZshY3QCgUAOAoFgnDWMY7gLGSh44Bc7REs2EHhK/YkjyNSGBOC4cmrTSIJ0l3AgjFOMYxi2M+3oImKNi6AJDEUw//A+//wYhwGFqqQk7Yeh9B6GIoBrG8D5JxEiSDDQ6SojgUCKKAOWYsiDDKhZLmQLGLilBWLIoAYnCNB8/Xh//Msc5czug3AKEIChFLazQSAZM+/DA5D+/vg//N8/3hyHDFqQk7Yeh9B6GIoB6FYWgfIOK4IB/E0vACBZ5EFBEmg//C8/fA//J4/fBkPg//G8//A//R4/fC9F2F8GQhgyAfC2K0m4BA"
checkStep "bJFiBoAKOK2/92v+yFgoVeXmvvJ8a/6LvS5dGkWCqDYQAAY+hPH+QobggGUWwoCfHUsQsAO24bxbkYEOAoFgnDWMY7gLGSh44hUBuR4mAJIUdQxA1esgwtFxqstCc1RyEfLE3gKcyoZkD+/DwSjrECV0YoORXhdC1G0KQsAFL4DmvFvRiREuIIQmgVBlCOOcJoAQGABAMAQEAnBcBQFAhA8XAA+BYmgmD+O4yk/KAXd0JQyEHg8UTzOVZ0KS5GcDRSn3D1qsPQ3ABNkYw+F9T4hC+/Hwdn/IS68eo1QZhuC7EqNYJgYBmHQvGem4oT4hYEFJKZ074mx6iNE7GSAkCwBAbHcxQKEHPgkBu6IZimOUIQ1hwFbB2JUbQrALBELAgcRyvgdK0mywRFHvHsc5cjCBhLqQk7Yeh5JC/EF4IU5HjcUuRyIOMIdVUA7DE0geGa2xsg8FtGej8AAh1/9/X/7D8cURmo7X//7f9/v37RFZiu/8/v/1TzeP5UWfhlz//+X//79iUDmo7f/3/f9vPwjVFZiu/9/v/1TzeP7UWfhl3//+X/379aVRmo7f//7f9/v3zVFZiuXLB1BMIAAmf4zhuBA47gLTSMAArwWyUm591Do/IFDyKYlgFJC9cLoZS0jSG9OuZshY3QCgUAaBYxgLGOeIVgbCUdwCC3WmQ8YIIQmgVBHHuEUAIDgAAGAICgzAuAoCgQA+LAgfAmJo5AuhI0TZgaV2HobgED0BwfEbc6MMEpkRvjbGbI2NkAIFgDAaB45gFD2O4ihUIOeASGYYgrO6EIZimOe6YkjyNKEAGrYgiFLazYWkmLaoh8L2wxRA//B4/PBlByeEEpCRuj5F2HofyQkuC7EqNoVglAiFAGlYrEI/C2pQbKDHVcsvwylzNKEUGoCRuj5FC/0m4IU5nlSG5ocjkRgxKOMIdlXMyF5+l8L4IgcAmLA2pQTA//F4/fBLXO3sL4NgCBiQYxi2MsAQni//BQYi//D4/vB//Po8xQhKE5OmXYfguBCaAXioACzFs1aPQbiPB7CeDoQgIE0oYIyjhHA"
checkStep "ikJYBIAKBYCgdAg7ICIALLwCDAALkG1EHpBSPifM/W+QsjYoyphaHrNskQlC3Hk+wNBVVg6BuOQrD7QaIUMINQMAjAuH8UY0wagEBaDIPgUBUTQRA3E8CYnhlEqUAkcTBQJJlNTSVLVlGofw2isGrKukYhh4E8WwCEzqA1DcdgWH2h0QoYwbu4cvA2Z0noAQGgMEuCIAgBAgfAWWYAhFGUZQRAVVMCoIhKFAHucvyMNP/USQGFbPuIlXZXRagYA2AYEgZIUYwOCvjuH8RYNwmgEBaDIPgrBgKDqJoIgRAeBAMrxhLKJ4kQTsdGfaWVcJZviDFGQYWEYVjcOlRyNUS41gACUYQDkdGiLI2gaB0AwVodGUooGytjDG1OWbYJhKFKYAqYIvjWPyml4YVxlk9KWYAOCISiDgK59eYIQagYA2AYEgXAgbOORdOI3QJhXDCIQ2BvFuHoWAxMQOAlH6H0n4cATtkp5jw9gA+js5/20m2vF/mVZQJATAsDAcHR4ABEYZhvBuRYhBUPw1BadYHy6kiBpBiBYEwsCpCAcyTrHFAlNzSSpB+MstIrxqiLJ7VcowACLMg6BuOQrD7QWnUMINQMAjAmVUAIDQGCXBEAwAAwPALL8NwCDwhLz088TJBbPihkXZXRMAbAMCwMEYDDHZsY5JxDhSCvGEQYWxagNBJC0GQeAXDgKDqJoIgfFGBASJRrHZzc4iJSUS4kwnhWKfaWVcJZviDFWYYWEY6jYT2i9kI3QJhXDCIMr4gRtDLJUpQBDQVCVMkkReHza06R2MwRAikYLkVHui4LFxGAzMYKEtkonjTg6tQDg//AE/Ynz4idH5GKJ8awJBXHM+iuDjI+N89ZxxQg0AxAsBQYHwGGqao3iXMoBwIlxEhT25kbokwrBnEM+6zwqiLJ7VcowCDQ9ARSsQxBQtEVyTcBxG4sjtMAtkEb6Tw4idHlEeN46wIiBFDBSDEDwGAjAAbYEby8Gp0eSkbokwrBBEmVA"
checkStep "k0CVE+Az3HU9vl/9vM5zGot//e1//37//v//+fvL////KAYNgrACAoNg8AgYCaCY8g4AGQYhhACGJAqMYZgaC6PgNG2xY9icEetoticSmbhECeGgqQ2FJuU3igDGDIQgHB2aItirQ6uAqOosx/fASksgYSiVHGS0tYIQageGLAOYU7YthlEqUoghkAOVYEgXAgKBqZgqCc9x6J5sMdx4QeHURIGxHhAK9KSOsZY5gbDSI4fgXLarAtOkD4jR6gmCqI4ZgmB2YY9CqCZ12DkgDGDIQgHB2aItCvFMYQEk+EMMxjDc5RmIZaEN6/fApM6WQHAixEEqPxDkSAPB6BYCgdA+CAqMYZgaC6PoIgfFGB4FgEC+H4ZgmBoKhKGoqAdAUdw9FHuMOkSCnEaN8Lolynm9KOUYAhFGmFJGFE1SOgbFJLeN4kgACGJoIk0UQlJFG6W0Ap+gxACE4RgrQ6uQ5BDGUvpgA3YsFBRT8WSjF3t+/LwPiHI0BgCFLVKI0t4gRtj1GWSoShCGgKBqZI1hIOUxAZOsDSOJBfcKKkQWhAE6JISB4ygbO0BwJqzBKHJnVUjcDlEeNYkAtKk5wZkoG0BQ5I5siaEEK5wmhlDSI4fAoKhKGWcYaikM2AYEAImhDR0BQrnzBm8ocV4hLCvDaKoZAFG8WwWE3fOHQHAza+IsUZVxlk9KGQYhB4IgqBWoAaiodEUdwfnGCLImkY1hhEhEWPc1o+gxACEQrCKtR1hTLLImkY1hhEhEGCkGIGgRAeBAiZ4QElHMPRSjwDUMTjiGC9JuI8OopgKCeGAaio3g2RUmQCiGCUdwfnGC9DWPc1o+gxACEQ5BDGUvpgAlJENxbpWJ0BwpGixcapPxPCE+jv5t+32/bKt+EZ6v3/9Hcb/PxVeXol/e/3/8N8eFHPrFy+79f/z32/Xc8sWI7f7/X41/6XxR+ahl/t/frf/D+EXPdhy+3+/t+9v+XckvWY5/ym9P3/63pwa+gJFAsGwVABA0GQeArHMGQgAQMBjHEHwWDLMEQAkqxOG7gY6yKgeFJH2MscQCBSQIdgHSqesCYPQJgnA9AMBwOAfBAVGUTwVIJE8MAszRpO58Ym2NgPNrKuksXxhCDIswgMRSWo/lqH3A2Dcwo2xaDLJUpQBDQlA1MkqxYGpOExRTBNDAVJUxAZOsDyZE5kE8xpI7c8nBvGMSgrF+5IL1/fAuBkGIGQWhAErKuksXxhCDIswQPBRKsBwIAwlBzMczRPH6AgyGORZej//Ec3p1yOIPiUOSOL4/fB/fyekzxTJBD9i5/vB5GKJ8awJBBEMSgcIzKuBkcYzwyB3GkQw/AQVCVMs4w0E7c8nRSG5d8awGAjAMSAkdQMDpScIiOAqOgZNa94/fAHnSFlrS8LTeUuC+/LwSmyMpoc/ROPzj+/PwFh3BNF8MADUKb0+4GwqiLJ7VcowACLMIek3SO1I0kMRaUYhltVqeAikYhiXa2FBiZQdK8//gSCvGyskR5iw7gmCeGY3hGROJcDYIQagYA2AYEgXAUOQcFnE2b4ZQ7j9A"
checkStep "s1C0AYA7/fX1N/9+XNw6rgpAgrACAA+DYXh2XiBYEAETgFAC7oTh8DWIwaEKMYLyHBxFULYLQwiQBlAeCYHAVCUYwpBfZEB5jg4CqFQrCTEcLqnyvg1AbCSEoNg8AuGAiJoJgxDiDoXh9WazJwgICAFX0TQKGXHsQReDwgGnnEmZkVqhpEhIEXQtATSegkEYIQagYA2AYEgXAWAoTBoSgCDyO4tgBDig42ocaKzp+lWTu7pll0Tqc48hTH0DzjGhxE4i//A8R4cAzVKjszI1wUiQEiLoWwWgSAPB6BYCgdA+CAKCIfgjAWoAZHknSYGBac+IfRqhpEqFkTYIQagYA2AYEgXAgKBKM4tgBDig4unWWSP58BkSy8IR7QDkGGBSKjc3YuhZEiIo+lWTUXQYCs9x7mbF5LScgGI5UCPE1I1wUiQEiLoWAftENpfwvAI6fz//2/3G4bGZylff39q//v3+uxMB6+9d3r+//+7/GxUq533dv6///tvbMTguff39q////+vRMla+7uv/72/e93IdPRmu7++vb/73fj1lPY6u77/u9/X/NS3Tkp7uv/72//95qD0Y9v7+/f///znqNDqm/u7/////PfReENW/7/3/v9/tBw4R0Y9v////2/3GYjXDxn9Pym/b/fbgW8bWlh//3/v9/tB24Z9Dm+////2/3G4yGRj1XBAXBEAA8HwPA7K8aT7LxAMCAiJwCAhd0HxEHLEAKqIKi1Uy2sCoeRqhpEhIEbQtA7IafEKoEwTATAsDwXALL8NAocgiKirIKi1UC0wUjVArVqXkaYKRICxFEbQtA7I8OCUqxpB5g8lRrGTxs5CM9RYErUkvTQKr7cmzFQz88iB5H+/DwnrgOPYyikHx5D5N0a7JxdjrHzNEYwMCREgzEGbdL4BTWE5NIXhHCiIGD5JxagNBJC0GQeAXDAxE0Ew4BxB0rweLt5EYQEBgiLOq46gvLybAG048kwMTCSNMlIEhYDqFYSygikADBSDEDwGAjA8CwCAdKAFGcbUZO1vc3TLLpnoyhTTTCKRkaYKRICxFEbQtAcVwLBtKMyQ5BxMc0wKG/e84wGDrXEcwcKybYpgaG0bh//B8/XA//H4/PBTC2D0+YQRJgnA9AMBwOAfBAFBkPwRAVDsQBqEYxhwSyOIPlaTmA58x9kUDhIEXQsB1CMJR0KAXgsFywMhpEOSwKA1p0WyUIhRkISuL0Wwuk//N85KozujrDPYyikHRlDnsYtwIimHLOqHc346xcDBGERQgKJuYMitMQMD7OuOc+4wRqlBFDBSDEDwGAjA8CAUJQhBZH8WwgBRQc3TLLpnU5w5DIGkcaKzRNSzj4LhjYaquCI6wOo7GzNEYwMCREU/SrJWG4gg+DqLIMhBNOPhvEST4pioKsLh//F8/3A//P4/PCRHKRMJANQypMVJySqhpEhIEXQsB1CAhds5RMItaMFDshRRFhRsSBtF4gg6CCTonjXR6t46ntiy74Nl5R2z5Fj//L8/nBGZ4ohHHeR5jjdmmHalmnqCJKqqie6z9/3BAApjye8pJOyEkkFNQyzcDq+yyleO7S82xKKVpMoydJPMFASLI78Upx9G1Y+//wnrgOPYyikHRlDnPk3QrN9D5Lh9fCaZqKLDqmsCI6wdjrHzNEYwMCREgwIOTYslTYkmQqK56UVl+D9FGHcL4BTWEVOc+QeDqMYZgDCqJo/g6CCTwXCXGMzQUFkmQFDPV0WwuEFToYmhMO94bk//J8/XhXGDKiOQ5hREvN4qgXCKHQVCjMUegdKrTebMigGH2yUXp9B"
checkStep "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"
checkStep "51CVEeBz3H85uvu9vFVzHotv7val93L/WQgmL/+/7/u7fv/eGs+Ia3d/7vXaTzvlgo5ee//9/e/72vnDrfgmCAWD4KgAAaDIPAomglCqEomhJFGIQsIVMQIGpOktSmD5kE8JkQWhAEOUYAhFG6JISBbAMCQVBV3sVVXVnvMiRSNx2USwJB0LQOAtWcmy3LxfsaSjA5CA4/fAXNqPM6JVzFh3BNFURwzgwCpMiw0tI5wmhlDuNIhg/BgxDiFpKhKGWcYaiNAGBIXgTAUVQ5FbP0kRjHzS0tUNRvDURAHEkDwNEhBlgQKKl0MbxkCA+/Pw2yxAxP25kbokwrBnEEQIjzPiGE/CWVcJZviDFGQYhB4IgqBikYhCVGsxS2BmWZIRIhMKqI4ZgmB2doRkTCCIAs5QIDggKsvRyLZr+YE8aPixACE4RgwZGXZ2koPQdMxw8/Hg5MTYSCoIg8BUiKGxHjrLzWSkMJJLwogGBWdYIR3ihApBiBYDgRAeBAVGkdwABqKol1WguFXEeHoignBaGAxEcZwJAqK402hkHI5GKJ4kgACGJAGM4JiqN2cIXjQGQXETK0LQpCLAE+QnC7RcCR8Hrm0Vy6GjB8I4/vApM6WEhJLwogGBWEIXgTAwBB1FkDwCAnfUmSVB3QEGUsHfVlgwsEQbHtxUfQgg//EkUcp4AhMO/Ieg0gQg/4bar/s9/2SrPRm+vsZ+ztv+dLsmPYSBArBcFQAAtBkHw6BjBEIAUTwSBVCUzQqGjZ0UQzATKMQAMeQsIVJUxAhYk6QEHZrk5wOInRkTSwH7c8nB41gcBGJ41z/fASDEDY/QnhpBZFCQsq4SyeFLMAhzEyIaQWgRBNCOckcYzwyB3GkQw/AIWkqE254PjXDyF4EgRCQ2BXUkJ5GQHmrLvQuksXxhCDIswg4ReL5UjQTyEpRhFW2Wp6hGBmtIXgJFoUh6C+aobkYPypomluSAA//DokwrhMLZUuI8OopgmBRDGCkGIGgNAUOQclJBaGEN4Fyhj9A"
checkStep "AAawRmAlZ7/uVT6/7hgp4eOeV/30re5vHE0S9p4L6+oVl9JyN5nEAAWrY0j7OOOBzD0NRcEZDEf7Wyqu/ZaBoPm8eDLuqlV7/VAs/Yv3KFcJQAADAEBwFAVAECwfBHqcjSiKLq0oSOKPqMADAdTs8yfQf9EHR8DhV1Sx4Px3AdCcAyTN7a+/DQZhfj5F+nUHcm5ewVd/zSAkCwBAtA0HTdPv6k3zxRIMgQMeuYsKAcUxms//BkE4wXyxChnVOoEJ4VgsBygI+2/kgjNNGW8zcHVPqZDPAKwwxBYEN/P7AwIsS/3r9Pm68/svAxiOdfv2/Yqz/3+CEL60997v7tP/fbNQsoT33v/v3+8/s1AxiOd19RrK5m8TCAAAeAZtiRP6H5ujjTw8AxROmsq7fmDAaBoPm6ee1JvnjjUqQfvpBuDIbgMIKkogm4bmvB4/PAJSsv4UQCFTMOmEf5vk9JTDu1dVLr2/rAY/xCo9eLIQmgVBlCuEUAIDgAAGAICgLAqAIEg/COU5GlEVWUpRlcUeUZAGHEc8xcIlzECyBNj68PzBFHA0CwdAZD8qzxRF0MfDCDA4/fA//F4vUAlQMnHiM4rg8CyRI040gXHhOcnQTD4ojQjfGOPEZwXB5FA9B+/Pg//EcKI+yfJ7TmG8w4n5OqeUzGeAA"
checkStep "4AOolSCKOE2+6+T/vIAlV6r4QY/r7P9fqQEWpfaW9z//+f/bE0vBTpZ1P//7//zWAtw6nmV/93v/e30A79CUaW93/f+f/IEs+KDpZ1f//5//PXAtwenmV/9/v/3vHB9bwUaW93//+//2FvmKYSKYKgPAKNoLg5A6IIlAAYfhRDipZbhmZSb4UniBQpCxBsAQ4DdKsXQwI624IB2qIfEFRwZGORojmdX+/Dw//AyTkZ5dySjxFPEuSEJ4VgsBCV4bRjhgAZCWFUK4SQBgMACAYAgIAuAoCgQA+LA/AMTQzBZFUlB6FoJgFACfoTh3LCgoviCL2LIYEjb07TxIWjAyMoHiMJ//J4exGkkHiK4EhcGsWw/fB+/PA//L4/vB+/fw/fECW0NJSwrAZD8I5XQCgUAaBgSFevUQ4Vg7AyGgvGbKud8LY2wDAAkUQpBdBMHQHBpEAA7LUMAAA1WifMBJYxSjEDdTuS8KQoCPSEOQbhPDRPeKstY0QKApCgSF2LIYEdbQ+IcmZaQml3JjLeIclISwrA3BEOwnjTBBByEsKoUwlgCAZAEAwAARAcBA+D4Hg/FaOIrA9CoYUnhuJuDAzCkmxBGbVkP6GQ3jMF2UklIBQKAHAQDARMgZBO0YzitKyH13o7RmCtF6MMFwHAVBgZBSz4AjtKyHdDo7RmCbKAhWACa5iXnhsHj4Whsn43w9iNIJPEVwJC5MwaBBF0wQhgyADFeYMb4BA"
checkStep "DhmgB4CpZ1P/v7//TVgoVznmV/8/v/3PbhZ/UQaW9z//+//2FIa18pZ1fv/79v+NQ3rhkmV/93v/e33Ar/ESaW93/b+//sFm9TIpZ1f/v7//bXw6rglmV/9/n/3PVBiW9ZaW93/f+//2FIa1npZ1f//7/9bXw6rMkmV/9/v///lB0CrvgACAYAgIAuAoCgQAA/B8Dw/CzE83QzBoXgmAevIAi+KKsA4IgFAWRYRhwHWkoTh9CK9IYkPFG3o3npD+3YNiyOm9Y/kNIiK8/fgSDDQ6SojgUCKKAGGYeg6HKwIRjsJe8IrgdNqyIzguR23YZpCI6hITy/fCuXsBJ5hoCORInBAgKUtU+0kGZOTkmeFLEmw8bZvw8gFASCosgkE+kYUhMGWRYRhFJS04xj9NsWgOA//Bw//A+/LAdA8/vg//Gw//D+/jg//J8/XhgFdTiE8KwdAZD8Ix3A4QDMMw8AZT0BSmkPC3LSe4omDO/C6ekpwmCdSYYg5BKwoJjCIbBEVQODqKYEjka2T8PZKSCgUAOAoFAUqQcAvX0XRhFo4AcEwCAdK8xRZnoElG6SohirMFEmCUDwHAVB4IgFACfo4hpDrD0RQRBaWYplIZeDMs4wSkgXBuDIbA0AQxBRMUXUiSgPOK7YeF+ZgZgHSu0MmqRyOjOIlGGg0lQDFXZKIMFoGgPAqCAzCcoRaGfNAKeY6gtMaP5fjphbBOScDZASXCdEAdgkJxwLIliCSpIS8VIIHzWl7FJPcUzBnfBdPyUYThOJQxDTHwYDzFM6QfAJkOkUQoxQphuE6IooA0kRBEM2wcBjO0HQJsUE/CaMcvI5hoCyZAFkMYSuOF+SRsL4NgCBiQA/Ms1zFsDJrQ2TokCjNYT1hlpI02YYx/kZDPAAQQABAMAQEAXAUBQIAQDARMUuUnE4ThHE2PJqQ0gSDDQUUozwUAfAUFAmFINDKRqB2NgbI6IoowvhuHZKspQnEY6gZP2g8no0wAEdEUUA0BQZDx6E0KawKk9EbF+NMb4BA"
checkStep "MBriAvEGOMu/+93DEnUePFY44w+/2vTumi5bwkhjj7/f//5aLQZl3OOG+9z3f/ikogV674Y43P//9LWAUWp/499fPgi9ebQIa8un/9/vdfefj3Atc6e+3//2959PfT0g575f//b3n/36N0vDKn/9/vdf+//3w7uIc+3//3959deD0yp75f//f3n3/9NRDmvn/9//df+fv3Q/Ooc+3//395/PgDv7iw5f///zn337M0vDKn/9//Pfe/H0Q/Ooc+3///85/NPD97gy5f///zn//DN0vDKKZ4AgWAeOYxgtDuYIFCAIVgbEuJ4Kh5ZmeoQC4XhzG+PYihVCeT4yngmMIgqDWQICmJPutoYnYVmP6yo6c+H52jvT+/Pw/fCaqkZ5IU5nlSG5ocjkRibACDYlg3ESQZhDNXcvRNGN1ccTSQ7280D6Gw//A+PEabQQ4iWDLIKQ8BZoh2B2I4YgDIA9dkiRxCBMcAynC1eA8/HgbKhNmfUhI3x8C7D0NQQDPEcSzsn//C8folQ6hQDGE4uA/jURTuD7D8Qo1Q4igAZCWFUK44wlgCAZAEAwAARAcGwFAVAECwfBwqBgiLOqovjUMUgyoExsEzxmITpc5TQTHDMIAgqGctz//C2FknJJ02k2eVIydMvw8EhfiCsA4UxRoyPLlMyR5G9McYi0C6Ao6g0VaHYfg0Img4wI6hEaLcx9g1BnVCrcQRGETPUIB+V4shGXGEApF0GqBR9jRJaHYjgjB+OR6HRt8GIcRIhyPLlMyR5GJjgEUSLglB+JIRhSQuL0aIKw6gCEfQ0OwGBHDglB+3wRhLIhEaJEaQdADCcXgDDSXFFw+AdDE0gjCQuEVNsJxWLKCw0B8/3g//H4/PC//TIKAFQ4/vC//Xw/fG+/3A+/7w//H8/Hi//REFIkwug3AKEgfCqOEFoIR4iWDPAAQJDtAsYwFDVIsPQ3AAkKwNBPEo6gFEutMh4xQQgMBrCOOcJoAgBAiAoCgQAwEERIIBhqDbFeMEW5gipHgDSC/sV4IU5nlSK3ApF0PhPFKToOwDjtCXB3I8k4BA"
checkStep "ahGidgAt53bQz+/dzkMo4y3mfvBN//3NWygiLvgACAYAgIAOD4CgKACBolg6AGEAA+BosgRFmJo5g/KWCIWA9B0BQWBVZ8HxGHDZUTRxJ9aMvQwAdDkYAcqw8H+G4/PA//DIgyRoyPLlUu5NSRiSG9OuZsuYDxuhEApAcAQLAbHcxwxDYBl6PK3QHAVH06xbgwFrDmPsmwhAqO4an1M8GwPhiERBaq8AAk1/9/X/7D8YURmo7X//7f9/v3rRFZiuf9/v/t7z7b8RW/ho1//+3uPv/xJZ9HiW//7f7+8/Gnk9eBa9/v/t7z//zSENz+z/+7/uPvvXHL9FyO/7v/7+8+PlMQzs/8v/+v7z/7UygJX+z/+7/uP//3JD0M7P/7/f7+8+md08NC78v//t7z7/XyANz+z/+/3uP/vVJNfjwO/7/f7+8/PoMQzs/8/v+v7z7b2Rz+Atz//6/uPv/VJN7D0O//r/7+8/+lMYyl/8/v+v7z//gygJX+z//+XPN79iTZ9FWO//7f9/v3DSNYiu/8/v/t7z772xzaEtz//+3uPv/hJN7D0O//7f7+8/Gm08NC78/v/t7z//jyANz+37+7/uH8exLR0Orf/3/f9vPwTVFZiu/9/v/1Tzev6UWfhl3//+X//79WVRmo7f//7f7+8+Ogs0XI79/v/t7z7fiySfhs3//+3uP/vJKLvVwe//7f7+8/XwER7sWQABAMAQEAnBcBQFAhA0SQdADCAgfAmJo5AHBE6pMgDBWRAcDRonyA1qsPQ/khIdF2JYJg5B0BwfEbcKDEfokRvjbGbI2NkAIFgDAaB45gFD2O4ihUIOeAOCIMgOOSkBDDEERft+GdF2JoVglAiFYIkhbAO3IImPOlBydMvQ3ABNMP5TwRoyPG5ocjkROM5AEcuRQMfcKDk7Yeh9B6GIoBFQA8/HjlMlZ2F8GQhARI8x5xwWh2EfCmPsmIwhgBOEYbAIZghBa64pjSMWvpQA4NjqOE+xpohI7Fu6cEq8jROK3IZkjCW4AGrYgiFLI/C//B4/fGlByeEEpCRuj5F2HofyQkuC7EqNoVglAiFAFccDzWJ4Y01rGFxH6LU+ZpkROK3IZE4YhxKOMIdlXMyF5+l8LA0Ew/fJ+/rxylzN7CeDoQgIEWsoNDLA+/Hg//T8/fjyHDFqQk7Yeh9B6GIoBMYS7GvgcJiCI0LwqBLAg//C8/fA//J4/fBxH6Lw4EcDh//G8//A//R4/fC4/vC//Xw/fG+/3wtg4D4GC+/7w//H8/Hi//R0XA+/Tx//K8/3i//Xw/fO+/3h//e8//jbBnC+EsL4NgCBiQQjihIPGeAA"
checkStep "nkR4AIAOYYJhKFg0HeGoZAcfA/DAAUbJ+xEk8MBLWakYI4wEhkKhCeC0DwXALLcHRci4FPFGNsJIRg2AuG4sAjHkEQHCvAahYHgvAujgnYO/pIpHe0yUagzBNTWg4fgUFUeQWj4FFEKAkBIDhrACAYAA4Pg7DSI4fAxEkEQfEjA6pYHgvAWWA8Sz6JXs4dwuj4F7KGCkGIGgNAGB49BtKMRwtoJH/CWDsJIRg2AyD4aAY8gkAeBA8Iy6JeHoiwCoWI9KSOsZY5gbDSI41CtKUeQwhbHPQKB8EoHgJA2B4LAomhIOKHJnVUjkDbGWOIhg/BgqBWoYXk4ShEGCkGIGgRAeBAiZ4QkJPKXFe4iw7gmCqIoZAXGMzA5A8WwWkzBFE6HQ5h0OTOC4PyG1K/f7ecwzaoMHMskQlCQ6D/H8MQzA4+gkEaRg/BAAqtE/YCSemgFLNSMEcYiQSlQBPB6BYZB/Oo1hdIpWKGYEQ7jnCjG2EkIwZBg5SKH58ncWe4xEOpB6L0MZBSyhNDLHcbQCB/DIsEtOsDJ1SxAjAafUAIDQGCXBEAwAAwfA3Hkkw/AiJIJgTF6j49hRAgfPCDJpR1kLCvDaK4ZQ7DLLA/OYXk1TiLRdOvDqplXZXxQg0AxAsBwIAvPAxVEGS1sqJXEeH0Uwzg2HrB2EkIQbA5BcNAiJY8gkAOVYEAoFFljseSOLiwx7gKC9FCo0rI5wmhlDuN4fgXLgfPuJpaW1kLCvDaK4ZQ7jSAPBMBwOAfBAVCUzQqDRc8IS5I5sAVD4CkFKmkIalyqAxMoOl2SkIyhItFk0ANA+/DwonMLpayocR4dQTBVE0IyxMmMU0oMw7reCDBSDEDwGAt0AxVo3g2CSagGA/MuFEdIVzFh3BNFURwxs+CJH2MscwtB/DAhlEJxuIxlAqTptkERuJJpBpUeZ8qIjyFh3BNF0Iqm2Qg0AxAsBwIAQcF3kM5R5qqJXEeH0Uwzg2H"
checkStep "NgGHIuApZ1TQy7tbrFENUz/et/9/oZtNeB0SpvgACAYAgIAuAoCgQAAA/AUWwoCzE0cAANBkEQGDrIsIRAEFW84BOGgcA+JIdgkOC9YwjdYucpwz/fACJcPIgSIlgFhiGKNGqEQPgIBvCcHwXARqQaBxcyJsiQ7AbEcMQWB+JoHhGT+lZPh7CtGuHUyo3xNj1F7GSAkCwBAtA8cw2BXMkCxxDgkAyYg0CaD1go+h2B2I4Yg9CkDQ6ApfE1ybADCCXESoEQPgIBvCcHQ2ATA8FwDKVnEpi0C6AY6gqDKgosh2B2IA+7Y3EMZQGIbSSZsL4NgCB6hUkolQ6hQDqDYQg7CQuEVNsJB5DA+/HQlq4HTGWhsnQjkWDhHuHsL4NgCBhLWHMIb2wDgDev2/+f0s2+HELys/96/7vTza7ZQMFX+3v9v3PNrt/BxiM7f/+7e7H3xmGETxl/97v7t/fnfdQsIz+3v/u3f/B+yRRmo7f/+7+7+w5NHELysXQABAMAQEAXAUBQIAtEUHwgAAgfAmJ4vCQTABQc5qvRoohSjheFIbgJAeQp6kvBmpgYOC9UGYFh2B2IIrAlN8HxGnbBPJKZ074mx6idDJASB4AgWAeOY7gLGSh44BANBEHQAEnOQbIXu6bU/Q7AbEsXgqD2mor2ng9AhiGKNGqHQkgXBuDIbgJA+C4BlqTiUBCDoTg0CQuEVNkkRhNvpoEkSjOCaEIVAJHw/fD6bsk5r3ug3AKEICh7HqxA+Z4tjdKau4eD+J8/vg/PbyWhsnQjElU0PReJg//DUiJJTlqdTmUJQmmLK58/ng+GlBKQ8BZoh2B2I4YAkLRVDbSs1C2pQCN4IADD8/HgyHUA5/fALawwATH+/LQ8h+CVqifMZYFyeCpUsLZPwug3AKEA/M82xgwnErQ2ToRCsxkjAyBcKoMQlqdTmUR1j9APJGkNb4BA"
checkStep "OATxAIBMIOaSff+/pFgox6r4QY1L7f9rWAUWpfaW9Ek8+f2aBQL18nf/f/PaWb3ggFdWb+ggBOEAAsSQdCFw0KQsAAsiw8AHQsvQoH9IsDjGG4uAA1WifMBJYxSjxQ9AeF4OgsBmA4LgHUqOJSlwB+G4zh4GmpoVk//A8GpZS0jnClM6dczYdxuhEApAcAQLAPHsdwFDpQc8QqA3IcTAAxBsAQ9DHQsvwpDtVkOwgHXuoICMI4/fA5Jys8OZpRoohSjhKB0DISwrAZDMBQ1JAqOYBRjhbKVq2NZSlKRTRaJkeQdADC8hA5Xqe8GppSQgMBrCKFcJoAQGABAMAQEAXAUBQIA/FAwPAzE0cwKC9IsDTdA3FAQTALAEARhF7FEMyGDJdE6xlLWjALB+/LQIhAKhUCWEKao0YoSA9AiE8KwdAZD8FQ1JRqAoDg/IvHyesCZPhGJ6A1aorwOBtCsEQsAzDQuocIvRuHUyo3xNj1F7GSAkCwBAtA8cw2BXMkCxxDSLoDgpDqOYgi+Vin5+ixQuDIbgJA+CAzXsnIlRXhdCaFYJgYBsMwBBDCcXAA//HoSV8jJDrQ2TIlidJTR2F8GQhgwF3DiCMIb2wDgEW/iLalqcNHA0nFK787v79TzabXQsIz+zv/u3vP//GRRmo7P/+7e////TFFZiu/87/7/RzabXQsIz+3v9v3f7D+2RRmo7f/+b+/z/HYHGRj1/97v797z/vaUkJ6+3v/u3////8RRmo7NfQwAHCAAWJoOhWBiFAYegQP6RYHWfhSG9OuZsuY3gnDuYAEHwpDXu+EEKao0YoeAuDIcgPHAUdwCC3WOFcTpS1uJTqUJ6TQLh0DGE4ugPEI/S1j+CLaCCkJYVQpgLBFAyAIAgBAiA4CgKACB4vAAWRoHh6AuLA0EQAEXu6bEKao0YoXBmA4bgZKA0BwfEbcuFk9YFyeCNS0BqvRXhdCWCIWg5BIXUOk4DLaKZ074mx6idDJASB4AgWAeOY7gLGSh44BAaCIOgFACgowiTHar4dlLXAniAadg//A8GoBS3l0BtESPEawdh+G7F6KsTo2gYBfCCFNUaMUJgeARCeF4OgsBmA4LgHUqOJSFIZgOBKxY9mJV4TBOreLoBS3lQDqDYQg7Ca64pjCBAdA0ow//CuF8/J7xKk9EakoDUfjuC7EqNoVglAiFAWG4Th6L625SjgUKEoRCQ1BNK8/3gTBHXupUpa3kJVqE9JolQ6hQDqDYQg7CwgJtbAJ0ApF8/PgyHMd4/PBDFqUtoJ+xkhVI7J0IRJFpUsLBCkJtg//C8//gTB3C+EsL4NgCBiQA/M82RCtPBrQ2ToRiSKU2QOE7dUGTFNsby//B+/jwpgyA9NGkNb4BA"
checkStep "TgMJB4CGOOs/v9/5HlEhVeb444+f3vvvWSEW5thjj7/d//+cJRYl3GOOu//977vlEhVeb444+/3/vfXSEW5tjhi/b/f7A/AIal3OOO89v3/5HLw6HM54443/f/vv1AiW5daW9iUv6BdlBIT90pZ1bCvoVuWGgF9ammVvJ9re5/zA0SPtuH2UYXgCBAgrEmn5hgkTGXY8jnC+ZJ6h8ZamYpmFD2O44hpHKkY+GwBIJp8pw9ITHkfylM3WAa/YBG//LIsxsniF3L2gk8wJC5MUoaKyKhSDDQ6SojgUCKKoYAFTsxT8KbQEVQdCqLogCMXwcC+/DQikFEOgYfB//D4/vA+/Pw/fCSo8hw/BTMQ5Fd0w/fDSksgwBE7L+/fwbkGCDLCCkJYVQpgLBFAyAIAgBAiA4CgKACB4vAAMTBAgjAWAYFhwHWkYvgSP+U4vi9SaFhyOON5gnhm//TojzfkSDDQ6SojgUCKKIpjkFghBmHo+hENymIrgqMEVSAO//RI7xfl7FbQSeIqgTEyZoHhNZAoCVLl0IRa6VMhZvw8gFASCosgPJGVYFhFJS0oV0/fFO8lcsQ4ZlwKHUiE8KQ2ATPUQz8NkJpn0UkDJlM6dczYdxGidDJASBoFgFDuY44BdAUdg3OqS5gisBmvdIZYRBhZDPAOwwxh9/t/PfLwIsybHDF/3+/2BEghyK9dcc47fv/znJELy8987v/t/vdAKYosy7zv//3+/2BsghyKvf/+7f7/bHgDGKr8+97//t/vdgPYosybdPspwuAFCAAXJMPzDBJnMuw4HPF8zS0D5z0MxSNLGsdwxDTPUIx8NgDQSS5Th7RmOI/kLZutA0+xCM+/HQYjZPFLuXsBJ5hoCqTMWYlQphBIdJ0RQKBFFUMALcsv4UQxCRFciQOD1JougCKwcBzJgDW//BYaQikFE2XcKIhyHC/HMxg5CmTAc86/vA9FOmMNIRyCC7LOFEEITwqgSBXCKAkBQAADAEBwFAVAECwfBwMF4Th/K2PJqQ0gSDDQUUozw6iNE7GcAQLAPHsYw2BXMkCxxDAycBH8M0MaQHnuEKK0Z4wXyxChnVCrcQxdAZDkBx0DFSUQT8Nz3AHB8pQuFTH8vxHHldADD0kRyH4//A//Jw//C+/bQYjZPtqiEFVY4QphBIdJoDgCIiKMcYrwshHA"
checkStep "LAW4ohGpZ1TQy5/bjEAtUznmVPBJv/v9UQ0QNfZ2+m0v91/TIYRn1lZ7bS/3///hgp4y3m9vI1/+eXhAyUPdb2/iU//7dkCBT90tZ/bS/+X/LOIs0T3m9vJ93//f2QwUPdb2/m0/7//ZDRD81tZ/bS////POIs0TPeVf1L94//EEyEf94V9Vv87//fQQL18rf1Hty39vWIgF9Sv+Vf0K/3/KpQG0L96X9Vv0n//iDaIv0rf1X9y9//nNkB9Sv+Vf1Lf//f2QmwZ96X9Vv8///jDaIv0nf/fv97tDghgp8Sf+9/9+/3/aQCmiL/53/3f//7d4IYRn1nf/f/faWbzggo9ae+9/9/95/vQCWkZ/53/3/v/1/fIYRn1nf/f//7/b/hgp8Sf+9/9/////QCWkZvgACAYAgIAuAoCgCECBodgNCAA/AMTQzBZF8HxGHdEkSAANBsAQnCBQUYxeBpDsNRXNWjQxEiK4/PA//DIgSIlgFhiGKNGqEQPgIBvCcHQ2ATA8FwDKVnEpy3AzU0KCMMw8AZToHiSYmqZPh//E8/vg/K3L2gk8QUBnIkzQPC44j1Q4/vARamHosgRF//NYFyeCNSUShDCCTw//Bi0MPQZBjK4Xz//D8/Hh//JUyo3xNj1F7GSAkCwBAtA8cw2BXMkCxxDA0EQcABQUYxeBnO0Wx2Ed1EVwJCwRALA0pg/NSIJ0l3A+/zw//G2YUaYASXCdEkSQRBpDgQQWOh//KMnZBgkAyY8/3hdBvBUIQECOIouA//XYOzCAJBkxgcK//fw/fI+/HRoohSjhKB0DISwrA3BkNwEAfB8gS1JRqYZgDCSGougiACTAGT5VkESCd5NgGJA+/LxkqwGzeuXsBJ5hoCORInhCVGNa30//JKNMApLhOCSJooAI6i2YKhZqmQLKvZPhdTKE8/ni7FbQSeIqgTEyZAg//VUpK+xkhVI7J0IRJFpUsLRgs//WsL4NgCBiQA/M82Rgs//XsCZPhGJKpg//YUpa3kJVCk9/Pj1BDymN8AgBHDFv3+92BKgN7VwO/+/e73bHgFGRj1/9a/5/TzabZQsoz63r9n/vP//7BxiOrfv2f+/9v+vGEL6s+9a/5/f/f7aQMlX63r9n/////9BxiOrfv+/+7qcvjGFZiv+96/7v//9OdUole63v9v3f2qXpBxiOrf/2/e//7fVHET5l+97/7tfvdgbYEN2bFI0OwGBAAAZF8HxGHAo2S8jJIBLWaMGqHwrATA8NwMlbBRPeKUyo3xNjdDJASB4AgWAeOY7gLGSh44hUBuR4mAAxBsXwpDbT0V7TQoohSjh6BEJ4Vg7AyGYCgvAeQp6kIVCH4zh4GAHgEoznC3jAWgh//AMpKsxsniF3L2gk8QUB1JGLsSo0wAkuE6IoYwpggAZCWFUK4SQBgMACAYAgIAuAoCgQA+LAQWB/RsxRKBAaCIAi0B2morWfjQRDlGDVCoHwrATA8NwMlbBlM6dczY3QCgUAOAoFgnD2O4ihUIOeAQcA7Fc6w2Ed1+EEKao0YoeARCeF4OgsBmA4LgHUqOJSF4IgPFSIJ0l3AghB6hI5jxUSr5VkoOw//A+/vwkqwGzeuXsBJ5hoCORInhCVGNyuJJDEUA8/PhLNjpWhsnQjElU8vRRs//KMWo0wAkuE6IIlgiCUEQ+AwwAZGUCzUNhWUezeC7mA//Po+S0ldBvBUIQEC9Qk85/PC3L2gk8QUBnIkzArFEUAA//FoSV8jJDrQ2ToRiSKSpYXiAZ//HYXwbAFCEhA+Z4tjAZ//JYFyeCNSUSB//LoS1uJTqEI7/vBlPGKklYQ2shHA"
#print axioms excluded_17
elab "closeCatalogue" : command => emitFinish supportBook.size
closeCatalogue
#print axioms contradiction
end
end Ququart.Resolution

namespace Ququart.Resolution
open scoped Classical

/-- Encode a finite initial segment of the truth table of P. -/
noncomputable def pack (P : Nat → Prop) : Nat → Nat
  | 0 => 0
  | n+1 => if P n then pack P n ||| 2^n else pack P n

lemma pack_spec (P : Nat → Prop) (n i : Nat) :
    (pack P n).testBit i = true ↔ i < n ∧ P i := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack]
    by_cases h : i = n
    · subst i
      by_cases hp : P n <;> simp [hp, ih]
    · have he : i < n + 1 ↔ i < n := by omega
      by_cases hp : P n <;> simp [hp, Ne.symm h, ih, he]

def indices (m : Nat) : List Nat := (List.range 9).filter (fun i => m.testBit i)

noncomputable def minor (v : Nat → Ray) (m : Nat) : ℂ :=
  if m < 512 then
    match indices m with
    | [i,j,a,b] => bracket (v i) (v j) (v a) (v b)
    | _ => 0
  else 0

noncomputable def table (v : Nat → Ray) := pack (fun m => minor v m ≠ 0) 512

lemma table_support (v : Nat → Ray) (m : Nat) :
    (table v).testBit m = true ↔ minor v m ≠ 0 := by
  rw [table, pack_spec]
  by_cases h : m < 512
  · simp [h]
  · simp [minor, h]

private def sortedOK : Bool :=
  (List.range 9).all fun i => (List.range 9).all fun j => if i < j then
    (List.range 9).all fun a => if j < a then
      (List.range 9).all fun b => if a < b then
        let m := 2^i + 2^j + 2^a + 2^b
        decide (m < 512) && indices m == [i,j,a,b]
      else true
    else true
  else true

set_option maxHeartbeats 3000000 in
private theorem sortedOK_true : sortedOK = true := by decide +kernel

theorem coordinates (v : Nat → Ray) : Cert.Coordinates v (minor v) := by
  intro i j a b hij hja hab hb
  have hh := sortedOK_true
  unfold sortedOK at hh
  have h₁ := List.all_eq_true.mp hh i (List.mem_range.mpr (by omega))
  have h₂ := List.all_eq_true.mp h₁ j (List.mem_range.mpr (by omega))
  rw [if_pos hij] at h₂
  have h₃ := List.all_eq_true.mp h₂ a (List.mem_range.mpr (by omega))
  rw [if_pos hja] at h₃
  have h₄ := List.all_eq_true.mp h₃ b (List.mem_range.mpr hb)
  simp only [if_pos hab, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h₄
  rw [minor, if_pos h₄.1, h₄.2]

theorem table_model (v : Nat → Ray) : ∃ d, Cert.Model (table v) d :=
  ⟨_, (coordinates v).model (table_support v)⟩

end Ququart.Resolution
#print axioms Ququart.Resolution.table_model
namespace Ququart.Resolution

private def shapeOK : Bool :=
  (List.range 512).all fun m =>
    let four := (indices m).length == 4
    (oldMask.testBit m == (decide (m < 256) && four)) &&
    (ninthMask.testBit m == (decide (256 ≤ m) && four))

set_option maxHeartbeats 3000000 in
private theorem shapeOK_true : shapeOK = true := by decide +kernel

theorem mask_shape {m : Nat} (hm : m < 512) :
    oldMask.testBit m = (decide (m < 256) && ((indices m).length == 4)) ∧
    ninthMask.testBit m = (decide (256 ≤ m) && ((indices m).length == 4)) := by
  have hh := List.all_eq_true.mp shapeOK_true m (List.mem_range.mpr hm)
  simpa only [Bool.and_eq_true, beq_iff_eq] using hh

theorem table_shape {v : Nat → Ray} {m : Nat} (h : (table v).testBit m = true) :
    m < 512 ∧ (indices m).length = 4 := by
  rw [table_support, minor] at h
  split at h
  · refine ⟨by assumption, ?_⟩
    split at h
    · rename_i i j a b he
      simp [he]
    · exact (h rfl).elim
  · exact (h rfl).elim

noncomputable def baseTable (v : Nat → Ray) := table v &&& oldMask
noncomputable def extraTable (v : Nat → Ray) := table v &&& ninthMask

lemma base_support (v : Nat → Ray) (m : Nat) :
    (baseTable v).testBit m = true ↔ m < 256 ∧ minor v m ≠ 0 := by
  rw [baseTable, Nat.testBit_and, Bool.and_eq_true]
  by_cases h : (table v).testBit m = true
  · obtain ⟨hm,hlen⟩ := table_shape h
    simp [h, (mask_shape hm).1, hlen, (table_support v m).mp h]
  · rw [← table_support]
    simp [h]

lemma base_normalized (v : Nat → Ray) : baseTable v &&& oldMask = baseTable v := by
  simp [baseTable]

lemma table_union (v : Nat → Ray) : baseTable v ||| extraTable v = table v := by
  apply Nat.eq_of_testBit_eq
  intro m
  rw [baseTable, extraTable, Nat.testBit_or, Nat.testBit_and, Nat.testBit_and]
  cases h : (table v).testBit m with
  | false => simp
  | true =>
    obtain ⟨hm,hlen⟩ := table_shape h
    rw [(mask_shape hm).1, (mask_shape hm).2]
    by_cases hl : m < 256
    · simp [hlen,hl]
    · simp [hlen, Nat.le_of_not_gt hl]

theorem base_model (v : Nat → Ray) : ∃ d, Cert.Model (baseTable v) d := by
  let d := fun m => if m < 256 then minor v m else 0
  refine ⟨d, Cert.Coordinates.model (v := Function.update v 8 0) ?_ ?_⟩
  · intro i j a b hij hja hab hb
    dsimp [d]
    rw [Function.update_of_ne (by omega : i ≠ 8), Function.update_of_ne (by omega : j ≠ 8),
      Function.update_of_ne (by omega : a ≠ 8)]
    by_cases h : b = 8
    · subst b
      rw [if_neg (show ¬ 2^i + 2^j + 2^a + 2^8 < (256 : Nat) from Nat.not_lt_of_le (Nat.le_add_left 256 _)), Function.update_self]
      exact (Matrix.det_eq_zero_of_row_eq_zero (A := rows (v i) (v j) (v a) 0)
        (3 : Fin 4) (fun _ => rfl)).symm
    · have hpow (x k : Nat) (hx : x ≤ k) : 2^x ≤ (2:Nat)^k :=
        Nat.pow_le_pow_right (by decide) hx
      have hi := hpow i 4 (by omega)
      have hj := hpow j 5 (by omega)
      have ha := hpow a 6 (by omega)
      have hb' := hpow b 7 (by omega)
      rw [if_pos (by omega), Function.update_of_ne h, coordinates v i j a b hij hja hab hb]
  · intro m
    by_cases h : m < 256 <;> simp [base_support, d, h]
end Ququart.Resolution
#print axioms Ququart.Resolution.base_model
#print axioms Ququart.Resolution.table_union

namespace Ququart.Resolution
open Submodule

def points (v : Nat → Ray) (m : Nat) : Set Ray := v '' {i | i ∈ indices m}

lemma points_mem {v : Nat → Ray} {m i : Nat} (hi : i < 9) (h : m.testBit i = true) :
    v i ∈ points v m :=
  ⟨i, List.mem_filter.mpr ⟨List.mem_range.mpr hi,h⟩, rfl⟩

lemma bracket_span (x y z w : Ray) :
    bracket x y z w ≠ 0 ↔ span ℂ (Set.range (rows x y z w).row) = ⊤ := by
  have hc : Fintype.card (Fin 4) = Module.finrank ℂ Ray := by simp [Ray]
  rw [bracket, ← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det,
    ← Matrix.linearIndependent_rows_iff_isUnit]
  exact ⟨fun h => h.span_eq_top_of_card_eq_finrank hc,
    fun h => linearIndependent_of_top_le_span_of_card_eq_finrank h.ge hc⟩

lemma points_four (v : Nat → Ray) {m i j a b : Nat} (h : indices m = [i,j,a,b]) :
    points v m = Set.range (rows (v i) (v j) (v a) (v b)).row := by
  ext x
  constructor
  · rintro ⟨k,hk,rfl⟩
    change k ∈ indices m at hk
    simp only [h, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl | rfl | rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    · exact ⟨3,rfl⟩
  · rintro ⟨k,rfl⟩
    fin_cases k
    · exact ⟨i, show i ∈ indices m by simp [h], rfl⟩
    · exact ⟨j, show j ∈ indices m by simp [h], rfl⟩
    · exact ⟨a, show a ∈ indices m by simp [h], rfl⟩
    · exact ⟨b, show b ∈ indices m by simp [h], rfl⟩

theorem table_span (v : Nat → Ray) {m : Nat} (hm : m < 512)
    (hlen : (indices m).length = 4) :
    (table v).testBit m = true ↔ span ℂ (points v m) = ⊤ := by
  rw [table_support, minor, if_pos hm]
  obtain ⟨i,j,a,b,he⟩ : ∃ i j a b, indices m = [i,j,a,b] := by
    revert hlen
    generalize indices m = l
    intro h
    match l with
    | [i,j,a,b] => exact ⟨i,j,a,b,rfl⟩
    | [] | [_] | [_,_] | [_,_,_] | _::_::_::_::_::_ => simp at h
  rw [points_four v he, he]
  exact bracket_span _ _ _ _

end Ququart.Resolution
#print axioms Ququart.Resolution.table_span

namespace Ququart.Resolution

theorem bit_lt {x i n : Nat} (hx : x < 2^n) (hi : x.testBit i = true) : i < n := by
  by_contra! h
  have hh := Nat.testBit_lt_two_pow (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) h))
  simp [hh] at hi

theorem bit_clear (x i j : Nat) :
    (clearBit x i).testBit j = true ↔ x.testBit j = true ∧ j ≠ i := by
  by_cases h : i = j
  · subst j
    simp [clearBit]
  · simp [clearBit,h,Ne.symm h]

theorem bit_set (x i j : Nat) :
    (x ||| (1 <<< i)).testBit j = true ↔ j = i ∨ x.testBit j = true := by
  by_cases h : i = j
  · subst j
    simp [Nat.shiftLeft_eq]
  · simp [Nat.shiftLeft_eq,h,Ne.symm h]

theorem impossible_false (p : Nat) : ¬ impossible.fits p := by
  intro h
  have a := h.1 0 (by decide)
  have b := h.2 0 (by decide)
  simp [a] at b

lemma fold_bit {α : Type} (f : α → Nat) (l : List α) (u i : Nat) :
    (l.foldl (fun x z => x ||| f z) u).testBit i = true ↔
      u.testBit i = true ∨ ∃ z ∈ l, (f z).testBit i = true := by
  induction l generalizing u with
  | nil => simp
  | cons a l ih => simp only [List.foldl_cons, ih, Nat.testBit_or, Bool.or_eq_true,
      List.mem_cons, or_assoc]; grind

lemma spread_bit {x y j : Nat} (hj : j < 9) (hy : y.testBit j = true) :
    (spread x y).testBit (x ||| (1 <<< j)) = true := by
  let f := fun k => if y.testBit k then 1 <<< (x ||| (1 <<< k)) else 0
  have h : ∀ u k : Nat, (if y.testBit k then u ||| (1 <<< (x ||| (1 <<< k))) else u) =
      u ||| f k := by
    intro u k
    unfold f
    split <;> simp
  unfold spread
  simp_rw [h]
  apply (fold_bit f _ _ _).mpr
  exact Or.inr ⟨j,List.mem_range.mpr hj, by simp [f,hy,Nat.shiftLeft_eq]⟩

end Ququart.Resolution

namespace Ququart.Resolution
open Submodule

def labels (x : Nat) := (indices x).toFinset

lemma labels_card (x : Nat) : (labels x).card = (indices x).length :=
  List.toFinset_card_of_nodup (List.nodup_range.filter _)

lemma labels_mem (x i : Nat) : i ∈ labels x ↔ i < 9 ∧ x.testBit i = true := by
  simp [labels, indices]

lemma labels_set (x : Nat) {i : Nat} (hi : i < 9) :
    labels (x ||| (1 <<< i)) = insert i (labels x) := by
  ext j
  rw [Finset.mem_insert, labels_mem, labels_mem, bit_set]
  grind

lemma clear_set (x : Nat) {i : Nat} (hi : x.testBit i = true) :
    clearBit x i ||| (1 <<< i) = x := by
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [bit_set, bit_clear]
  grind

lemma points_set (v : Nat → Ray) (x : Nat) {i : Nat} (hi : i < 9) :
    points v (x ||| (1 <<< i)) = insert (v i) (points v x) := by
  have he (m : Nat) : points v m = v '' (labels m : Set Nat) := by
    simp [points, labels]
  rw [he, he, labels_set x hi, Finset.coe_insert, Set.image_insert_eq]

lemma rank_points (v : Nat → Ray) (x : Nat) :
    Module.finrank ℂ (span ℂ (points v x)) ≤ (labels x).card := by
  classical
  have he : points v x = (↑((labels x).image v) : Set Ray) := by
    simp [points, labels]
  rw [he]
  exact (finrank_span_finset_le_card (R := ℂ) _).trans Finset.card_image_le

lemma table_exchange {v : Nat → Ray} {x y i : Nat}
    (hx : (table v).testBit x = true) (hy : (table v).testBit y = true)
    (hi : x.testBit i = true) (hiy : y.testBit i = false) :
    ∃ j, j < 9 ∧ y.testBit j = true ∧ x.testBit j = false ∧
      (table v).testBit (clearBit x i ||| (1 <<< j)) = true := by
  obtain ⟨hxb,hxl⟩ := table_shape hx
  obtain ⟨hyb,hyl⟩ := table_shape hy
  have hxt := (table_span v hxb hxl).mp hx
  have hyt := (table_span v hyb hyl).mp hy
  have hi9 : i < 9 := bit_lt (n := 9) hxb hi
  let z := clearBit x i
  have hz : z ||| (1 <<< i) = x := clear_set x hi
  have hc : (labels z).card = 3 := by
    have h := labels_set z hi9
    have hn : i ∉ labels z := by simp [z,labels_mem,bit_clear]
    rw [hz] at h
    rw [← labels_card, h, Finset.card_insert_of_notMem hn] at hxl
    omega
  have hne : span ℂ (points v z) ≠ ⊤ := by
    intro ht
    have h := rank_points v z
    rw [ht, hc] at h
    simp [Ray] at h
  obtain ⟨j,hj,hout⟩ : ∃ j ∈ indices y, v j ∉ span ℂ (points v z) := by
    by_contra! h
    apply hne
    apply top_unique
    rw [← hyt]
    apply span_le.mpr
    rintro _ ⟨j,hj,rfl⟩
    exact h j hj
  obtain ⟨hj9,hjy⟩ := List.mem_filter.mp hj
  have hjb := List.mem_range.mp hj9
  have hji : j ≠ i := by rintro rfl; simp [hiy] at hjy
  have hjz : z.testBit j = false := by
    cases h : z.testBit j with
    | false => rfl
    | true => exact (hout (subset_span (points_mem hjb h))).elim
  have hjx : x.testBit j = false := by simpa [z,clear_other _ hji.symm] using hjz
  refine ⟨j,hjb,hjy,hjx,?_⟩
  have hb : z ||| (1 <<< j) < 512 := by
    apply Nat.or_lt_two_pow (n := 9)
    · exact Nat.xor_lt_two_pow (n := 9) hxb (lt_of_le_of_lt Nat.and_le_left hxb)
    · rw [Nat.shiftLeft_eq, one_mul]
      exact Nat.pow_lt_pow_right (by decide) hjb
  have hl : (indices (z ||| (1 <<< j))).length = 4 := by
    rw [← labels_card, labels_set z hjb, Finset.card_insert_of_notMem
      (show j ∉ labels z by simp [labels_mem,hjz]),hc]
  apply (table_span v hb hl).mpr
  rw [← hz, points_set v z hi9] at hxt
  rw [points_set v z hjb]
  apply top_unique
  rw [← hxt]
  apply span_le.mpr
  intro u hu
  rcases hu with rfl | hu
  · exact mem_span_insert_exchange (by rw [hxt]; trivial) hout
  · exact subset_span (Set.mem_insert_of_mem _ hu)

theorem exchange_sound (v : Nat → Ray) (x y i : Nat) :
    ¬ (exchange x y i).fits (table v) := by
  unfold exchange
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro fit
    have hx := fit.1 x (by simp [Nat.shiftLeft_eq])
    have hy := fit.1 y (by simp [Nat.shiftLeft_eq])
    obtain ⟨j,hj,hjy,hjx,hnew⟩ := table_exchange hx hy h.1 h.2
    have no := fit.2 _ (spread_bit hj (by simp [hjy,hjx]))
    simp [hnew] at no
  · exact impossible_false _

end Ququart.Resolution
#print axioms Ququart.Resolution.exchange_sound

namespace Ququart.Resolution

theorem base_exchange_sound (v : Nat → Ray) (x y i : Nat) :
    ¬ (exchange x y i).fits (baseTable v) := by
  unfold exchange
  split
  · rename_i h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    intro fit
    obtain ⟨hxb,hx⟩ := (base_support v x).mp (fit.1 x (by simp [Nat.shiftLeft_eq]))
    obtain ⟨hyb,hy⟩ := (base_support v y).mp (fit.1 y (by simp [Nat.shiftLeft_eq]))
    obtain ⟨j,hj,hjy,hjx,hnew⟩ := table_exchange
      ((table_support v x).mpr hx) ((table_support v y).mpr hy) h.1 h.2
    have hj8 := bit_lt (n := 8) hyb hjy
    have hb : clearBit x i ||| (1 <<< j) < 256 := by
      apply Nat.or_lt_two_pow (n := 8)
      · exact Nat.xor_lt_two_pow (n := 8) hxb (lt_of_le_of_lt Nat.and_le_left hxb)
      · rw [Nat.shiftLeft_eq, one_mul]
        exact Nat.pow_lt_pow_right (by decide) hj8
    have yes := (base_support v _).mpr ⟨hb,(table_support v _).mp hnew⟩
    have no := fit.2 _ (spread_bit hj (by simp [hjy,hjx]))
    simp [yes] at no
  · exact impossible_false _

end Ququart.Resolution
#print axioms Ququart.Resolution.base_exchange_sound

namespace Ququart.Resolution
open Submodule

lemma pack_lt (P : Nat → Prop) (n : Nat) : pack P n < 2^n := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  simp [← Bool.not_eq_true, pack_spec, Nat.not_lt_of_ge hi]

lemma labels_pack {s : Set Nat} {n : Nat} (hn : n ≤ 9) (hs : s ⊆ Set.Iio n) :
    (labels (pack (· ∈ s) n) : Set Nat) = s := by
  ext i
  rw [Finset.mem_coe, labels_mem, pack_spec]
  exact ⟨fun h => h.2.2, fun h => ⟨lt_of_lt_of_le (hs h) hn,hs h,h⟩⟩

lemma points_labels (v : Nat → Ray) (m : Nat) :
    points v m = v '' (labels m : Set Nat) := by simp [points, labels]

lemma extend_table {v : Nat → Ray} {s : Set Nat} {n : Nat}
    (hn : n ≤ 9) (hs : LinearIndepOn ℂ v s) (hsub : s ⊆ Set.Iio n)
    (ht : span ℂ (v '' Set.Iio n) = ⊤) :
    ∃ m < 2^n, (table v).testBit m = true ∧ s ⊆ (labels m : Set Nat) := by
  let m := pack (· ∈ hs.extend hsub) n
  have he : (labels m : Set Nat) = hs.extend hsub := labels_pack hn (hs.extend_subset hsub)
  have hspan : span ℂ (points v m) = ⊤ := by
    rw [points_labels,he,hs.span_image_extend_eq_span_image hsub,ht]
  have hb : m < 2^n := pack_lt _ _
  refine ⟨m,hb,?_,he.symm ▸ hs.subset_extend hsub⟩
  have hi := hs.linearIndepOn_extend hsub
  rw [← he] at hi
  have hl : (indices m).length = 4 := by
    have hc := linearIndependent_iff_card_eq_finrank_span.mp hi
    rw [points_labels, Set.image_eq_range] at hspan
    change span ℂ (Set.range fun i : ↥(labels m) => v i) = ⊤ at hspan
    change Fintype.card ↥(labels m) = Module.finrank ℂ
      (span ℂ (Set.range fun i : ↥(labels m) => v i)) at hc
    rw [hspan, Fintype.card_coe, labels_card] at hc
    simpa [Ray] using hc
  exact (table_span v (lt_of_lt_of_le hb (Nat.pow_le_pow_right (by decide) hn)) hl).mpr hspan

lemma seed_spans {v : Nat → Ray} (h : seed.fits (baseTable v)) {n : Nat} (hn : 4 ≤ n) :
    span ℂ (v '' Set.Iio n) = ⊤ := by
  have hh := (base_support v 15).mp (h.1 15 (by decide))
  have hs := (table_span v (m := 15) (by decide) (by decide)).mp
    ((table_support v 15).mpr hh.2)
  apply top_unique
  rw [← hs]
  apply span_mono
  apply Set.image_mono
  intro i hi
  have hbit := (List.mem_filter.mp (show i ∈ indices 15 from hi)).2
  exact lt_of_lt_of_le (bit_lt (n := 4) (by decide) hbit) hn

private theorem positions_ok : ((List.range 256).all fun m =>
    oldMask.testBit m == positions.contains m) = true := by decide +kernel

lemma positions_iff {m : Nat} (hm : m < 256) : m ∈ positions ↔ (indices m).length = 4 := by
  have h := List.all_eq_true.mp positions_ok m (List.mem_range.mpr hm)
  simp only [beq_iff_eq, (mask_shape (m := m) (by omega)).1, decide_eq_true hm,
    Bool.true_and] at h
  rw [← List.contains_iff_mem, ← h, beq_iff_eq]

lemma fold_include (l : List Nat) (p : Nat → Bool) {m : Nat} (hm : m ∈ l)
    (hp : p m = true) :
    (l.foldl (fun u j => if p j then u ||| (1 <<< j) else u) 0).testBit m = true := by
  let f := fun j => if p j then 1 <<< j else 0
  have h (u j : Nat) : (if p j then u ||| (1 <<< j) else u) = u ||| f j := by
    unfold f
    split <;> simp
  simp_rw [h]
  exact (fold_bit f _ _ _).mpr (Or.inr ⟨m,hm,by simp [f,hp,Nat.shiftLeft_eq]⟩)

def SimpleRays (v : Nat → Ray) (n : Nat) : Prop :=
  ∀ i j, i < j → j < n → LinearIndepOn ℂ v ({i,j} : Set Nat)

theorem independent_sound {v : Nat → Ray} (hs : SimpleRays v 8)
    (h : seed.fits (baseTable v)) (i j : Nat) : ¬ (independent i j).fits (baseTable v) := by
  unfold independent
  split
  · rename_i htest
    simp only [decide_eq_true_eq] at htest
    obtain ⟨m,hm,ht,hsub⟩ := extend_table (n := 8) (by decide) (hs i j htest.1 htest.2)
      (by simp [Set.insert_subset_iff, htest.2, htest.1.trans htest.2]) (seed_spans h (by decide))
    have hi := ((labels_mem m i).mp (hsub (by simp : i ∈ ({i,j} : Set Nat)))).2
    have hj := ((labels_mem m j).mp (hsub (by simp : j ∈ ({i,j} : Set Nat)))).2
    have hy := (base_support v m).mpr ⟨hm, (table_support v m).mp ht⟩
    have hp := (positions_iff hm).mpr (table_shape ht).2
    intro fit
    have hn := fit.2 m (fold_include positions (fun k => k.testBit i && k.testBit j) hp
      (by simp [hi,hj]))
    simp [hy] at hn
  · exact impossible_false _

set_option maxRecDepth 4096 in
theorem distinct_sound {v : Nat → Ray} (hs : SimpleRays v 9)
    (h : seed.fits (baseTable v)) (i : Nat) : ¬ (distinct i).fits (table v) := by
  unfold distinct
  split
  · rename_i hi
    obtain ⟨m,hm,ht,hsub⟩ := extend_table (n := 9) (by decide) (hs i 8 hi (by decide))
      (by simp [Set.insert_subset_iff, show i < 9 by omega]) (seed_spans h (by decide))
    have hx := ((labels_mem m i).mp (hsub (by simp : i ∈ ({i,8} : Set Nat)))).2
    have hy := ((labels_mem m 8).mp (hsub (by simp : 8 ∈ ({i,8} : Set Nat)))).2
    have hge : 256 ≤ m := by
      by_contra! hlt
      have hh := bit_lt (n := 8) hlt hy
      omega
    have hp : ninthMask.testBit m = true := by
      simp [(mask_shape hm).2,hge,(table_shape ht).2]
    intro fit
    have hn := fit.2 m (fold_include (List.range 512) (fun k => ninthMask.testBit k && k.testBit i)
      (List.mem_range.mpr hm) (by simp [hp,hx]))
    simp [ht] at hn
  · exact impossible_false _

end Ququart.Resolution
#print axioms Ququart.Resolution.independent_sound
#print axioms Ququart.Resolution.distinct_sound

namespace Ququart
open Submodule

/-- Selecting either vector independently at each of the four positions
always gives a spanning family. -/
def Transversal (x y : Fin 4 → Ray) : Prop :=
  ∀ r : Fin 4 → Bool, span ℂ (Set.range fun i => if r i then y i else x i) = ⊤

namespace Resolution

theorem add_bit {m i : Nat} (h : m.testBit i = false) : m + 2^i = m ||| 2^i := by
  let k := 2^(i+1)
  have hlo : m % k < 2^i := by
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have hz : m / 2^i % 2 = 0 := by
      simp only [decide_eq_false_iff_not] at h
      omega
    dsimp [k]
    rw [pow_succ, Nat.mod_mul, hz, mul_zero, add_zero]
    exact Nat.mod_lt _ (by positivity)
  have hhi : m % k + 2^i < 2^(i+1) := by rw [pow_succ]; omega
  calc
    m + 2^i = k * (m / k) + (m % k + 2^i) := by rw [← add_assoc, Nat.div_add_mod]
    _ = k * (m / k) ||| (m % k ||| 2^i) := by
      rw [← Nat.or_two_pow_eq_add_of_lt hlo] at hhi
      rw [← Nat.or_two_pow_eq_add_of_lt hlo]
      exact Nat.two_pow_add_eq_or_of_lt hhi _
    _ = m ||| 2^i := by
      rw [← Nat.or_assoc, ← Nat.two_pow_add_eq_or_of_lt (i := i+1)
        (b := m % k) (by exact Nat.mod_lt _ (by unfold k; positivity)), Nat.div_add_mod]

lemma sum_bits {a b c d : Nat} (h : [a,b,c,d].Nodup) :
    2^a + 2^b + 2^c + (2:Nat)^d = 2^a ||| 2^b ||| 2^c ||| 2^d := by
  simp at h
  rw [add_bit (m := 2^a) (i := b) (by simp [h]),
    add_bit (m := 2^a ||| 2^b) (i := c) (by simp [h]),
    add_bit (m := 2^a ||| 2^b ||| 2^c) (i := d) (by simp [h])]

lemma bits_span {v : Nat → Ray} (f : Fin 4 → Nat)
    (hd : [f 0,f 1,f 2,f 3].Nodup)
    (ht : (table v).testBit (2^(f 0) + 2^(f 1) + 2^(f 2) + 2^(f 3)) = true) :
    span ℂ (Set.range fun i => v (f i)) = ⊤ := by
  rw [sum_bits hd] at ht
  obtain ⟨hb,hl⟩ := table_shape ht
  have hh := (table_span v hb hl).mp ht
  apply top_unique
  rw [← hh]
  apply span_mono
  rintro _ ⟨j,hj,rfl⟩
  have he := (List.mem_filter.mp (show j ∈ indices _ from hj)).2
  simp only [Nat.testBit_or, Bool.or_eq_true, Nat.testBit_two_pow, decide_eq_true_eq] at he
  rcases he with ((h|h)|h)|h
  · exact ⟨0,congrArg v h⟩
  · exact ⟨1,congrArg v h⟩
  · exact ⟨2,congrArg v h⟩
  · exact ⟨3,congrArg v h⟩

lemma shift_choice {x n : Nat} (h : x.testBit n = true) (a b : Nat) (r : Bool) :
    ((x <<< a) ||| (x <<< b)).testBit (n + if r then b else a) = true := by
  cases r <;> simp [h]

lemma allChoices_bit (t a b c d : Nat) (r : Fin 4 → Bool) :
    (allChoices t (1 <<< a) (1 <<< b) (1 <<< c) (1 <<< d)).testBit
      (2^(if r 0 then a else t+0) + 2^(if r 1 then b else t+1) +
       2^(if r 2 then c else t+2) + 2^(if r 3 then d else t+3)) = true := by
  let m := (1 <<< (1 <<< t)) ||| (1 <<< (1 <<< a))
  have h : m.testBit (if r 0 then 1 <<< a else 1 <<< t) = true := by
    cases hr : r 0 <;> simp [m,Nat.shiftLeft_eq]
  have h' := shift_choice (shift_choice (shift_choice h
    (2 <<< t) (1 <<< b) (r 1)) (4 <<< t) (1 <<< c) (r 2)) (8 <<< t) (1 <<< d) (r 3)
  have he (u k : Nat) (x : Bool) : 2^(if x then u else t+k) =
      (if x then 1 <<< u else (2:Nat)^k <<< t) := by
    cases x <;> simp [pow_add,Nat.shiftLeft_eq,mul_comm]
  rw [he, he, he, he]
  exact h'

end Resolution
end Ququart

namespace Ququart.Resolution

def NoPair (v : Nat → Ray) (t n : Nat) : Prop :=
  ∀ w : Fin 4 → Nat, (∀ i, validColumn t (w i) = true ∧ w i < n) →
    ¬ Transversal (fun i => v (t + i.val)) (fun i => v (w i))

lemma sep_column {t a : Nat} (ht : t = 0 ∨ t = 4)
    (ha : validColumn t a = true) (i : Fin 4) : a ≠ t + i.val := by
  simp [validColumn] at ha
  omega

lemma pick_nodup {t : Nat} (ht : t = 0 ∨ t = 4) {w : Fin 4 → Nat}
    (hw : ∀ i, validColumn t (w i) = true)
    (hd : [w 0,w 1,w 2,w 3].Nodup) (r : Fin 4 → Bool) :
    let f := fun i : Fin 4 => if r i then w i else t + i.val
    [f 0,f 1,f 2,f 3].Nodup := by
  intro f
  have he (i j : Fin 4) (h : i ≠ j) (h' : w i ≠ w j) : f i ≠ f j := by
    have hi := sep_column ht (hw i) j
    have hj := sep_column ht (hw j) i
    unfold f
    split <;> split <;> omega
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, not_false_eq_true, and_true, not_or] at hd ⊢
  exact ⟨⟨he 0 1 (by decide) hd.1.1,he 0 2 (by decide) hd.1.2.1,he 0 3 (by decide) hd.1.2.2⟩,
    ⟨he 1 2 (by decide) hd.2.1.1,he 1 3 (by decide) hd.2.1.2⟩,
    he 2 3 (by decide) hd.2.2⟩

theorem matching_sound {v : Nat → Ray} {t n : Nat} (ht : t = 0 ∨ t = 4)
    (hn : NoPair v t n) {a b c d : Nat} (hb : ∀ i ∈ [a,b,c,d], i < n) :
    ¬ (matching t a b c d).fits (table v) := by
  unfold matching
  split
  · rename_i h
    simp only [Bool.and_eq_true, decide_eq_true_eq,List.all_eq_true] at h
    let w : Fin 4 → Nat := ![a,b,c,d]
    have hw (i : Fin 4) : w i ∈ [a,b,c,d] := by fin_cases i <;> simp [w]
    intro fit
    apply hn w (fun i => ⟨h.1 _ (hw i), hb _ (hw i)⟩)
    intro r
    let f := fun i : Fin 4 => if r i then w i else t + i.val
    have hd := pick_nodup ht (w := w) (fun i => h.1 _ (hw i)) h.2 r
    have hs := bits_span (v := v) f hd (fit.1 _ (allChoices_bit t a b c d r))
    simpa only [f,apply_ite v] using hs
  · exact impossible_false _

theorem root_matching_sound {v : Nat → Ray} (hn : NoPair v 0 8) (a b c d : Nat) :
    ¬ (rootRule [] (.m a b c d)).fits (baseTable v) := by
  simp only [rootRule]
  split
  · exact impossible_false _
  · rename_i h
    simp only [List.contains_iff_mem] at h
    by_cases htest : [a,b,c,d].all (validColumn 0) = true ∧ [a,b,c,d].Nodup
    · have hlt : ∀ i ∈ [a,b,c,d], i < 8 := by
        intro i hi
        have hv := List.all_eq_true.mp htest.1 i hi
        have hne : i ≠ 8 := by rintro rfl; contradiction
        simp [validColumn, hne] at hv
        exact hv.2
      intro fit
      apply matching_sound (Or.inl rfl) hn hlt
      constructor
      · intro i hi
        exact (table_support v i).mpr ((base_support v i).mp (fit.1 i hi)).2
      · simp [matching,htest.1,htest.2]
    · simpa only [matching,Bool.and_eq_true,decide_eq_true_eq,if_neg htest] using
        impossible_false (baseTable v)

theorem nine_matching_sound {v : Nat → Ray} {t : Nat} (ht : t = 0 ∨ t = 4)
    (hn : NoPair v t 9) (a b c d : Nat) : ¬ (matching t a b c d).fits (table v) := by
  by_cases h : [a,b,c,d].all (validColumn t) = true
  · refine matching_sound ht hn ?_
    intro i hi
    have hv := List.all_eq_true.mp h i hi
    simp [validColumn] at hv
    omega
  · simpa [matching,h] using impossible_false (table v)

end Ququart.Resolution
#print axioms Ququart.Resolution.root_matching_sound
#print axioms Ququart.Resolution.nine_matching_sound

namespace Ququart.Resolution
open Submodule

lemma support_bit (p x i : Nat) :
    (support p x).testBit i = true ↔ i < 8 ∧ x.testBit i = false ∧
      p.testBit (x ||| (1 <<< i)) = true := by
  let t (j : Nat) := !(x.testBit j) && p.testBit (x ||| (1 <<< j))
  let f (j : Nat) := if t j then 1 <<< j else 0
  have he (u j : Nat) : (if t j then u ||| (1 <<< j) else u) = u ||| f j := by
    unfold f
    split <;> simp
  change ((List.range 8).foldl (fun u j => if t j then u ||| (1 <<< j) else u) 0).testBit i =
    true ↔ _
  simp_rw [he]
  rw [fold_bit]
  have h (j : Nat) : (f j).testBit i = true ↔ j = i ∧ t j = true := by
    by_cases ht : t j = true <;> simp [f, ht, Nat.shiftLeft_eq, Nat.testBit_two_pow]
  simp [h,t]

lemma exists_bit {m : Nat} (h : m ≠ 0) : ∃ i, m.testBit i = true := by
  by_contra! hh
  apply h
  apply Nat.eq_of_testBit_eq
  intro i
  simp [hh]

lemma base_bit (v : Nat → Ray) {x : Nat} (hx : x < 256) :
    (baseTable v).testBit x = true ↔ (table v).testBit x = true := by
  simp [base_support,table_support,hx]

lemma points_congr {v w : Nat → Ray} {x : Nat} (hx : x < 256)
    (he : ∀ i < 8, w i = v i) : points w x = points v x := by
  apply Set.image_congr
  intro i hi
  exact he i (bit_lt (n := 8) hx (List.mem_filter.mp (show i ∈ indices x from hi)).2)

lemma add_label_lt {x i n : Nat} (hx : x < 2^n) (hi : i < n) :
    x ||| (1 <<< i) < 2^n := by
  apply Nat.or_lt_two_pow hx
  rw [Nat.shiftLeft_eq,one_mul]
  exact Nat.pow_lt_pow_right (by decide) hi

lemma base_congr {v w : Nat → Ray} (he : ∀ i < 8, w i = v i) : baseTable w = baseTable v := by
  apply Nat.eq_of_testBit_eq
  intro x
  apply Bool.eq_iff_iff.mpr
  by_cases hx : x < 256
  · rw [base_bit w hx, base_bit v hx]
    by_cases hl : (indices x).length = 4
    · have h : x < 512 := by omega
      rw [table_span w h hl,table_span v h hl,points_congr hx he]
    · exact ⟨fun h => (hl (table_shape h).2).elim,fun h => (hl (table_shape h).2).elim⟩
  · simp [base_support,hx]

lemma spanning_form {s : Set Ray} {u : Ray} (h : span ℂ (insert u s) = ⊤)
    (hs : span ℂ s ≠ ⊤) :
    ∃ f : Module.Dual ℂ Ray, f ≠ 0 ∧
      ∀ y, span ℂ (insert y s) = ⊤ ↔ f y ≠ 0 := by
  obtain ⟨f,hf,hker⟩ := (span ℂ s).exists_le_ker_of_lt_top hs.lt_top
  refine ⟨f,hf,fun y => ⟨?_,?_⟩⟩
  · intro ht hy
    have hh : span ℂ (insert y s) ≤ LinearMap.ker f := by
      apply span_le.mpr
      rintro x (rfl | hx)
      · exact LinearMap.mem_ker.mpr hy
      · exact hker (subset_span hx)
    rw [ht] at hh
    exact hf (LinearMap.ker_eq_top.mp (top_unique hh))
  · intro hy
    have hout : y ∉ span ℂ s := fun hmem => hy (LinearMap.mem_ker.mp (hker hmem))
    apply top_unique
    rw [← h]
    apply span_le.mpr
    rintro x (rfl | hx)
    · exact mem_span_insert_exchange (by rw [h]; trivial) hout
    · exact subset_span (Set.mem_insert_of_mem _ hx)

end Ququart.Resolution

namespace Ququart.Resolution
open Submodule

structure Represents (v : Nat → Ray) (x : Nat) (f : Module.Dual ℂ Ray) : Prop where
  nonzero : f ≠ 0
  old : ∀ i, i < 8 → ((support (baseTable v) x).testBit i = true ↔ f (v i) ≠ 0)
  ninth : ∀ w : Nat → Ray, (∀ i < 8, w i = v i) →
    ((table w).testBit (256+x) = true ↔ f (w 8) ≠ 0)

lemma labels_insert_len {x i : Nat} (hi : i < 9) (hx : x.testBit i = false) :
    (indices (x ||| (1 <<< i))).length = (labels x).card + 1 := by
  rw [← labels_card, labels_set x hi, Finset.card_insert_of_notMem
    (show i ∉ labels x by simp [labels_mem,hx])]

theorem support_form (v : Nat → Ray) {x : Nat} (hx : x < 256)
    (hs : support (baseTable v) x ≠ 0) : ∃ f, Represents v x f := by
  obtain ⟨i,hi⟩ := exists_bit hs
  obtain ⟨hi8,hxi,hb⟩ := (support_bit _ _ _).mp hi
  rw [base_bit v (add_label_lt (n := 8) hx hi8)] at hb
  obtain ⟨h512,hfour⟩ := table_shape hb
  have ht := (table_span v h512 hfour).mp hb
  rw [points_set v x (by omega : i < 9)] at ht
  rw [labels_insert_len (by omega : i < 9) hxi] at hfour
  have hcard : (labels x).card = 3 := by omega
  have hne : span ℂ (points v x) ≠ ⊤ := by
    intro he
    have hr := rank_points v x
    rw [he,hcard] at hr
    simp [Ray] at hr
  obtain ⟨f,hf,hspan⟩ := spanning_form ht hne
  refine ⟨f,hf,?_,?_⟩
  · intro j hj
    rw [support_bit, ← hspan]
    by_cases h : x.testBit j = true
    · have hp : v j ∈ points v x := points_mem (by omega) h
      rw [Set.insert_eq_of_mem hp]
      simp [h,hne]
    · have hj9 : j < 9 := by omega
      have hlen : (indices (x ||| (1 <<< j))).length = 4 := by
        rw [labels_insert_len hj9 (by simpa using h),hcard]
      rw [base_bit v (add_label_lt (n := 8) hx hj),
        table_span v (add_label_lt (n := 9) (by omega) hj9) hlen, points_set v x hj9]
      simp [hj,h]
  · intro w hw
    have h8 : x.testBit 8 = false := Nat.testBit_lt_two_pow hx
    have he : 256 + x = x ||| (1 <<< 8) := by
      rw [Nat.add_comm]
      exact add_bit h8
    have hlen : (indices (x ||| (1 <<< 8))).length = 4 := by
      rw [labels_insert_len (by decide) h8,hcard]
    rw [he, table_span w (add_label_lt (n := 9) (by omega) (by decide)) hlen,
      points_set w x (by decide : 8 < 9), points_congr hx hw, hspan]

end Ququart.Resolution
#print axioms Ququart.Resolution.support_form

namespace Ququart.Resolution

theorem root_avoids {v : Nat → Ray} (hs : SimpleRays v 8) (hp : NoPair v 0 8)
    (h : seed.fits (baseTable v))
    (hmin : ∀ perm k yes, ¬ (inverted perm k yes).fits (baseTable v)) :
    ∀ a, ¬ (rootRule [] a).fits (baseTable v) := by
  intro a
  cases a with
  | e x y i => exact base_exchange_sound v x y i
  | m a b c d => exact root_matching_sound hp a b c d
  | d i j => exact independent_sound hs h i j
  | s perm k yes => exact hmin perm k yes
  | b _ => exact impossible_false _

theorem nine_avoids {v : Nat → Ray} {t : Nat} (ht : t = 0 ∨ t = 4)
    (hs : SimpleRays v 9) (hp : NoPair v t 9) (h : seed.fits (baseTable v)) :
    ∀ a, ¬ (rule t [] a).fits (table v) := by
  intro a
  cases a with
  | e x y i => exact exchange_sound v x y i
  | m a b c d => exact nine_matching_sound ht hp a b c d
  | d i => exact distinct_sound hs h i
  | b _ => exact impossible_false _

theorem initial_fits (v : Nat → Ray) {u : Nat}
    (hu : ∀ i, u.testBit i = true → (table v).testBit i = true) :
    (initial (baseTable v) u).fits (table v) := by
  constructor
  · intro i hi
    simp only [initial,baseTable,Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,
      Bool.and_eq_true] at hi
    exact hi.elim And.left (hu i)
  · intro i hi
    simp only [initial,baseTable,Nat.testBit_xor,Nat.testBit_and] at hi
    cases hm : oldMask.testBit i <;> cases ht : (table v).testBit i <;> simp_all

theorem force_fits (v : Nat → Ray) (r : Need) (t : Nat)
    (ha : (table v).testBit (256+r.h) = true)
    (hb : (table v).testBit (256+r.k) = true)
    (hc : r.l ≠ 0 → r.side = t → (table v).testBit (256+r.l) = true) :
    (initial (baseTable v) (r.force t)).fits (table v) := by
  apply initial_fits
  intro i hi
  simp only [Need.force,Nat.testBit_or,Bool.or_eq_true, Nat.shiftLeft_eq,one_mul,
    Nat.testBit_two_pow,decide_eq_true_eq] at hi
  rcases hi with (h|h)|h
  · exact h ▸ ha
  · exact h ▸ hb
  · split at h
    · rename_i htest
      simp only [Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at htest
      simp only [Nat.testBit_two_pow,decide_eq_true_eq] at h
      exact h ▸ hc htest.1 htest.2
    · simp at h

end Ququart.Resolution
#print axioms Ququart.Resolution.root_avoids
#print axioms Ququart.Resolution.nine_avoids
#print axioms Ququart.Resolution.force_fits

namespace Ququart.Resolution

def score (p : Nat) : List Nat → Nat
  | [] => 0
  | i::l => (if p.testBit i then 2^l.length else 0) + score p l

theorem score_bound (p : Nat) (l : List Nat) : score p l < 2^l.length := by
  induction l with
  | nil => simp [score]
  | cons i l ih =>
    rw [score,List.length_cons,pow_succ]
    split <;> omega

theorem score_lt {p q k : Nat} {l : List Nat} (hk : k < l.length)
    (he : ∀ i ∈ l.take k, p.testBit i = q.testBit i)
    (hp : p.testBit (l.getD k 0) = true) (hq : q.testBit (l.getD k 0) = false) :
    score q l < score p l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons i l ih =>
    cases k with
    | zero =>
      change p.testBit i = true at hp
      change q.testBit i = false at hq
      simp only [score,hp,hq,if_true,Bool.false_eq_true,if_false,zero_add]
      have h := score_bound q l
      omega
    | succ k =>
      have hi := he i (by simp)
      rw [score,score,hi]
      apply Nat.add_lt_add_left
      exact ih (by simpa using hk) (fun j hj => he j (by simp [hj])) hp hq

lemma used_bit {yes used p : Nat} (h : (Cube.mk yes (used ^^^ (used &&& yes))).fits p)
    {j : Nat} (hj : used.testBit j = true) : p.testBit j = yes.testBit j := by
  cases hy : yes.testBit j
  · exact h.2 j (by simp [hy,hj])
  · exact h.1 j hy

lemma prefix_at {l : List Nat} {k : Nat} (hk : k < l.length) :
    l.getD k 0 ∈ l.take (k+1) ∧ ∀ i ∈ l.take k, i ∈ l.take (k+1) := by
  induction l generalizing k with
  | nil => simp at hk
  | cons i l ih =>
    cases k with
    | zero => simp [List.getD]
    | succ k =>
      obtain ⟨hm,hs⟩ := ih (k := k) (by simpa using hk)
      constructor
      · exact List.mem_cons_of_mem _ hm
      · intro j hj
        rcases List.mem_cons.mp hj with rfl | hj
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hs _ hj)

def RelabelClosed (old : Nat → Prop) : Prop :=
  ∀ p, old p → ∀ perm, validPerm perm = true →
    ∃ q, old q ∧ ∀ i ∈ positions, q.testBit i = p.testBit (imageMask perm i)

theorem minimal_table {old : Nat → Prop} (hne : ∃ p, old p) (hc : RelabelClosed old) :
    ∃ p, old p ∧ ∀ perm k yes, ¬ (inverted perm k yes).fits p := by
  classical
  have hex : ∃ n, ∃ p, old p ∧ score p positions = n := by
    obtain ⟨p,hp⟩ := hne
    exact ⟨_,p,hp,rfl⟩
  obtain ⟨p,hp,hmin⟩ := Nat.find_spec hex
  refine ⟨p,hp,?_⟩
  intro perm k yes
  unfold inverted
  dsimp only
  split
  · rename_i h
    simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true,
      beq_iff_eq] at h
    obtain ⟨⟨⟨⟨hv,hk⟩,ha⟩,hb⟩,he⟩ := h
    obtain ⟨q,hq,hperm⟩ := hc p hp perm hv
    have hk' : k < positions.length := hk
    obtain ⟨hm,hs⟩ := prefix_at hk'
    intro fit
    let f := imageMask perm
    let l := positions.take (k+1)
    let g (j : Nat) := (1 <<< j) ||| (1 <<< f j)
    let used := l.foldl (fun u j => u ||| g j) 0
    have hfit : (Cube.mk yes (used ^^^ (used &&& yes))).fits p := by
      simpa only [used,l,g,f,Nat.or_assoc] using fit
    have both (j : Nat) (hj : j ∈ l) :
        p.testBit j = yes.testBit j ∧ q.testBit j = yes.testBit (f j) := by
      rw [hperm j (List.mem_of_mem_take hj)]
      exact ⟨used_bit hfit ((fold_bit g l 0 j).mpr (Or.inr
        ⟨j,hj,by simp [g,Nat.shiftLeft_eq]⟩)),
        used_bit hfit ((fold_bit g l 0 (f j)).mpr (Or.inr
        ⟨j,hj,by simp [g,Nat.shiftLeft_eq]⟩))⟩
    have hlt : score q positions < score p positions := by
      apply score_lt hk'
      · intro j hj
        obtain ⟨h₁,h₂⟩ := both j (hs j hj)
        exact h₁.trans ((he j hj).trans h₂.symm)
      · exact (both _ hm).1.trans ha
      · exact (both _ hm).2.trans hb
    exact (Nat.not_lt_of_le (Nat.find_min' hex ⟨q,hq,rfl⟩)) (hmin ▸ hlt)
  · exact impossible_false _

end Ququart.Resolution
#print axioms Ququart.Resolution.minimal_table

namespace Ququart.Resolution

def patterns (A : (Nat → Ray) → Prop) (p : Nat) : Prop :=
  ∃ v, A v ∧ baseTable v = p

def signatures (B : Nat → (Nat → Ray) → Prop) (p t s : Nat) : Prop :=
  ∃ w, B t w ∧ baseTable w = p ∧ extraTable w = s

def Meets (B : Nat → (Nat → Ray) → Prop) (v : Nat → Ray) (r : Need) (t : Nat) : Prop :=
  ∃ w, B t w ∧ (∀ i < 8, w i = v i) ∧
    (table w).testBit (256+r.h) = true ∧ (table w).testBit (256+r.k) = true ∧
    (r.l ≠ 0 → r.side = t → (table w).testBit (256+r.l) = true)

/-- Requirements on families of actual vectors. The conditions concern
choices of bases, the allowed extra vectors and changes of labelling. -/
structure Realization where
  A : (Nat → Ray) → Prop
  B : Nat → (Nat → Ray) → Prop
  inhabited : ∃ v, A v
  relabel : RelabelClosed (patterns A)
  seeded : ∀ v, A v → seed.fits (baseTable v)
  simple : ∀ v, A v → SimpleRays v 8
  unpaired : ∀ v, A v → NoPair v 0 8
  restrict : ∀ t w, B t w → A w
  side : ∀ t w, B t w → t = 0 ∨ t = 4
  simple9 : ∀ t w, B t w → SimpleRays w 9
  unpaired9 : ∀ t w, B t w → NoPair w t 9
  meet : ∀ v, A v → ∀ r : Need, r.valid (baseTable v) = true →
    Meets B v r 4 ∨ Meets B v r 0
  swap : ∀ t v, B t v → ∀ w i perm,
    swapped (baseTable v) (extraTable v) t w i perm = true → patterns A w

theorem Meets.fits {B : Nat → (Nat → Ray) → Prop} {v r t} (h : Meets B v r t) :
    ∃ s, signatures B (baseTable v) t s ∧
      (initial (baseTable v) (r.force t)).fits (baseTable v ||| s) := by
  obtain ⟨w,hw,he,ha,hb,hc⟩ := h
  rw [← base_congr he]
  refine ⟨extraTable w,⟨w,hw,rfl,rfl⟩,?_⟩
  rw [table_union]
  exact force_fits w r t ha hb hc

def Realization.obstruction (R : Realization) : Obstruction where
  old := patterns R.A
  extra := signatures R.B
  minimal := by
    obtain ⟨w,hw⟩ := R.inhabited
    obtain ⟨_,⟨v,hv,rfl⟩,hmin⟩ := minimal_table ⟨_,w,hw,rfl⟩ R.relabel
    have h := R.seeded v hv
    exact ⟨_,⟨v,hv,rfl⟩,h,root_avoids (R.simple v hv) (R.unpaired v hv) h hmin⟩
  normalized := by
    rintro _ ⟨v,_,rfl⟩
    exact base_normalized v
  model := by
    rintro _ ⟨v,_,rfl⟩
    exact base_model v
  model9 := by
    rintro _ _ _ ⟨v,_,rfl,rfl⟩
    rw [table_union]
    exact table_model v
  needed := by
    rintro _ ⟨v,hv,rfl⟩ r hr
    exact (R.meet v hv r hr).imp Meets.fits Meets.fits
  normalized9 := by
    rintro _ _ _ ⟨v,_,rfl,rfl⟩
    rw [table_union]
    rfl
  sound9 := by
    rintro _ t _ ⟨v,hv,rfl,rfl⟩
    rw [table_union]
    exact nine_avoids (R.side t v hv) (R.simple9 t v hv) (R.unpaired9 t v hv)
      (R.seeded v (R.restrict t v hv))
  swap := by
    rintro _ t _ ⟨v,hv,rfl,rfl⟩
    exact R.swap t v hv

end Ququart.Resolution
#print axioms Ququart.Resolution.Realization.obstruction

namespace Ququart.Resolution

/-- t is the start of the other half of the tuple. -/
def Slot (t i : Nat) : Prop := (t = 4 ∧ i < 4) ∨ (t = 0 ∧ 4 ≤ i ∧ i < 8)

lemma Slot.lt {t i : Nat} (h : Slot t i) : i < 8 := by unfold Slot at h; omega

lemma Slot.unique {s t i : Nat} (h : Slot s i) (h' : Slot t i) : s = t := by
  unfold Slot at *
  omega

lemma support_lt (p x : Nat) : support p x < 256 := by
  apply Nat.lt_pow_two_of_testBit (n := 8)
  intro i hi
  simp [← Bool.not_eq_true,support_bit,Nat.not_lt_of_ge hi]

private theorem singleton_check : ((List.range 256).all fun m =>
    if (m &&& (m-1)) == 0 then decide ((indices m).length ≤ 1) else true) = true := by
  decide +kernel

lemma singleton_index {m i j : Nat} (hm : m < 256) (hs : m &&& (m-1) = 0)
    (hi : m.testBit i = true) (hj : m.testBit j = true) : j = i := by
  have hh := List.all_eq_true.mp singleton_check m (List.mem_range.mpr hm)
  simp only [hs,beq_self_eq_true,if_true,decide_eq_true_eq] at hh
  have mem (k : Nat) (hk : m.testBit k = true) : k ∈ indices m :=
    List.mem_filter.mpr ⟨List.mem_range.mpr (Nat.lt_succ_of_lt (bit_lt (n := 8) hm hk)),hk⟩
  have h₁ := mem i hi
  have h₂ := mem j hj
  cases he : indices m with
  | nil => simp [he] at h₁
  | cons a l =>
    cases l with
    | nil => simp [he] at h₁ h₂; exact h₂.trans h₁.symm
    | cons b l => simp [he] at hh

lemma zeros_two {m : Nat} (h : ((List.range 8).filter
    (fun i => !(m.testBit i))).length ≥ 2) :
    ∃ i j, i < j ∧ j < 8 ∧ m.testBit i = false ∧ m.testBit j = false := by
  let l := (List.range 8).filter (fun i => !(m.testBit i))
  have hd : l.Nodup := List.nodup_range.filter _
  change l.length ≥ 2 at h
  have mem (i : Nat) (hi : i ∈ l) : i < 8 ∧ m.testBit i = false := by simpa [l] using hi
  match l with
  | [] | [_] => simp at h
  | a::b::_ =>
    have ha := mem a (by simp)
    have hb := mem b (by simp)
    have hab : a ≠ b := by
      exact fun ha' => (List.nodup_cons.mp hd).1 (by simp [ha'])
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨a,b,hlt,hb.1,ha.2,hb.2⟩
    · exact ⟨b,a,hgt,ha.1,hb.2,ha.2⟩

lemma simple_pair {v : Nat → Ray} (hs : SimpleRays v 8) {i j : Nat} (hi : i < j) (hj : j < 8) :
    LinearIndependent ℂ (![v j,v i] : Fin 2 → Ray) := by
  have h := hs i j hi hj
  have hne : v i ≠ 0 := by
    intro he
    have hh := (LinearIndepOn.pair_iff v hi.ne).mp h 1 0 (by simp [he])
    exact one_ne_zero hh.1
  exact linearIndependent_fin2.mpr ⟨hne,(linearIndepOn_pair_iff v hi.ne hne).mp h⟩

/-- All original contributions come from a single side and have one ratio.
A different ratio on that side must satisfy the third test, if present. -/
structure Demand (v : Nat → Ray) (r : Need) (i t : Nat) (h k : Module.Dual ℂ Ray) : Prop where
  reprH : Represents v r.h h
  reprK : Represents v r.k k
  slot : Slot t i
  hi : h (v i) ≠ 0
  ki : k (v i) ≠ 0
  fixed : ∀ j < 8, h (v j) ≠ 0 → k (v j) ≠ 0 →
    Slot t j ∧ h (v j) * k (v i) = h (v i) * k (v j)
  third : r.l ≠ 0 → r.side = t ∧ ∃ l : Module.Dual ℂ Ray, Represents v r.l l ∧
    ∀ x, l x = 0 → h x * k (v i) = h (v i) * k x

end Ququart.Resolution

namespace Ququart.Resolution

lemma mask_slot {m t j : Nat}
    (ht : (t = 4 ∧ m &&& 15 = m) ∨ (t = 0 ∧ m &&& 240 = m))
    (hj : m.testBit j = true) : Slot t j := by
  rcases ht with ⟨rfl,h⟩ | ⟨rfl,h⟩
  · have hh := congrArg (fun x : Nat => x.testBit j) h
    simp [hj] at hh
    exact Or.inl ⟨rfl,bit_lt (n := 4) (by decide) hh⟩
  · have hh := congrArg (fun x : Nat => x.testBit j) h
    simp [hj] at hh
    have hj8 := bit_lt (n := 8) (by decide) hh
    refine Or.inr ⟨rfl,?_,hj8⟩
    by_contra! hlt
    interval_cases j <;> contradiction

theorem demand_exists {v : Nat → Ray} {r : Need} (hs : SimpleRays v 8)
    (hr : r.valid (baseTable v) = true) :
    ∃ i t h k, Demand v r i t h k := by
  let p := baseTable v
  let a := support p r.h
  let b := support p r.k
  let c := support p r.l
  let m := a &&& b
  simp only [Need.valid,Bool.and_eq_true,decide_eq_true_eq,bne_iff_ne] at hr
  obtain ⟨⟨⟨⟨ha,hb,hc⟩,_⟩,hne⟩,htest⟩ := hr
  obtain ⟨i,hi⟩ := exists_bit hne
  change m.testBit i = true at hi
  have hm : m < 256 := lt_of_le_of_lt Nat.and_le_left (support_lt _ _)
  have hi8 := bit_lt (n := 8) hm hi
  have hai : a.testBit i = true ∧ b.testBit i = true := by simpa [m] using hi
  obtain ⟨h,hh⟩ := support_form v ha (show a ≠ 0 from fun e => by simp [e] at hai)
  obtain ⟨k,hk⟩ := support_form v hb (show b ≠ 0 from fun e => by simp [e] at hai)
  have hvi := (hh.old i hi8).mp hai.1
  have kvi := (hk.old i hi8).mp hai.2
  have contrib (j : Nat) (hj : j < 8) (h₁ : h (v j) ≠ 0) (h₂ : k (v j) ≠ 0) :
      m.testBit j = true := by
    exact (by rw [Nat.testBit_and,Bool.and_eq_true]; exact
      ⟨(hh.old j hj).mpr h₁,(hk.old j hj).mpr h₂⟩ : (a &&& b).testBit j = true)
  by_cases hl : r.l = 0
  · rw [if_pos (beq_iff_eq.mpr hl),beq_iff_eq] at htest
    obtain ⟨t,ht⟩ : ∃ t, Slot t i := by
      by_cases h4 : i < 4
      · exact ⟨4,Or.inl ⟨rfl,h4⟩⟩
      · exact ⟨0,Or.inr ⟨rfl,by omega,hi8⟩⟩
    refine ⟨i,t,h,k,hh,hk,ht,hvi,kvi,?_,fun hne => (hne hl).elim⟩
    intro j hj hjh hjk
    have he := singleton_index hm htest hi (contrib j hj hjh hjk)
    subst j
    exact ⟨ht,rfl⟩
  · rw [if_neg (by simpa using hl : ¬ (r.l == 0) = true)] at htest
    simp only [Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq,bne_iff_ne,beq_iff_eq] at htest
    obtain ⟨⟨⟨⟨hcn,hsub⟩,hdis⟩,hside⟩,hlen⟩ := htest
    obtain ⟨l,hll⟩ := support_form v hc hcn
    have hzero (j : Nat) (hj : j < 8) (hz : (a ||| b).testBit j = false) :
        h (v j) = 0 ∧ k (v j) = 0 ∧ l (v j) = 0 := by
      have hh' := congrArg (fun z : Nat => z.testBit j) (show c &&& (a ||| b) = c from hsub)
      rw [Nat.testBit_and, hz, Bool.and_false] at hh'
      have h₀ : a.testBit j = false ∧ b.testBit j = false := by simpa using hz
      exact ⟨Classical.byContradiction fun hx => Bool.false_ne_true (h₀.1.symm.trans ((hh.old j hj).mpr hx)),
        Classical.byContradiction fun hx => Bool.false_ne_true (h₀.2.symm.trans ((hk.old j hj).mpr hx)),
        Classical.byContradiction fun hx => Bool.false_ne_true (hh'.trans ((hll.old j hj).mpr hx))⟩
    have hcz (j : Nat) (hj : j < 8) (hmj : m.testBit j = true) : l (v j) = 0 := by
      by_contra hx
      have hjc : c.testBit j = true := (hll.old j hj).mpr hx
      have he := congrArg (fun z : Nat => z.testBit j) (show c &&& m = 0 from hdis)
      simp [hjc,hmj] at he
    obtain ⟨u,w,huw,hw,hu0,hw0⟩ := zeros_two hlen
    have hu := simple_pair hs huw hw
    have hz : ∀ j : Fin 2, h (![v w,v u] j) = 0 ∧ k (![v w,v u] j) = 0 ∧
        l (![v w,v u] j) = 0 := by
      intro j
      fin_cases j
      · exact hzero w hw hw0
      · exact hzero u (huw.trans hw) hu0
    have he := pencil (by simp [Ray]) h k l _ hu hz hll.nonzero (v i) hvi (hcz i hi8 hi)
    refine ⟨i,r.side,h,k,hh,hk,mask_slot hside hi,hvi,kvi,?_,fun _ => ⟨rfl,l,hll,he⟩⟩
    intro j hj hjh hjk
    have hbit := contrib j hj hjh hjk
    exact ⟨mask_slot hside hbit,he _ (hcz j hj hbit)⟩

end Ququart.Resolution
#print axioms Ququart.Resolution.demand_exists

namespace Ququart.Resolution

def Fresh (v : Nat → Ray) (t : Nat) (x : Ray) : Prop :=
  ∀ j, Slot t j → ∀ c : ℂ, c • v j ≠ x

structure Hosts {ι : Type*} (a : ι → Ray) (B : Nat → (Nat → Ray) → Prop)
    (v : Nat → Ray) (t : Nat) : Prop where
  chosen : ∀ i, Slot t i → v i ∈ Set.range a
  extend : ∀ j, Fresh v t (a j) → B t (Function.update v 8 (a j))

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ray} {b : κ → Ray}
  {B : Nat → (Nat → Ray) → Prop} {v : Nat → Ray} {r : Need}
  {i t s : Nat} {h k : Module.Dual ℂ Ray}

theorem Demand.meets (D : Demand v r i t h k) (hab : Balanced a b)
    (A : Hosts a B v t) (C : Hosts b B v s) (hne : t ≠ s) :
    Meets B v r t ∨ Meets B v r s := by
  obtain ⟨j,hj⟩ := A.chosen i D.slot
  have hh : h (a j) ≠ 0 := hj.symm ▸ D.hi
  have hk : k (a j) ≠ 0 := hj.symm ▸ D.ki
  have active (x : Ray) (hx : h x ≠ 0) (kx : k x ≠ 0)
      (u : Nat) (hu : u < 8) (c : ℂ) (he : c • v u = x) :
      Slot t u ∧ h x * k (v i) = h (v i) * k x := by
    subst x
    have hu' : h (v u) ≠ 0 := fun hz => hx (by simp [hz])
    have ku' : k (v u) ≠ 0 := fun hz => kx (by simp [hz])
    obtain ⟨hs,heq⟩ := D.fixed u hu hu' ku'
    refine ⟨hs,?_⟩
    rw [map_smul,map_smul,smul_eq_mul,smul_eq_mul,mul_assoc,heq]
    ring
  have extend (x : Ray) (q : Nat) (hB : B q (Function.update v 8 x))
      (hx : h x ≠ 0) (kx : k x ≠ 0)
      (he : t = q → h x * k (v i) ≠ h (v i) * k x) : Meets B v r q := by
    let w := Function.update v 8 x
    have hw (u : Nat) (hu : u < 8) : w u = v u := Function.update_of_ne (by omega) _ _
    have hw8 : w 8 = x := Function.update_self _ _ _
    refine ⟨w,hB,hw,(D.reprH.ninth w hw).mpr (by rwa [hw8]),
      (D.reprK.ninth w hw).mpr (by rwa [hw8]),?_⟩
    intro hl hq
    obtain ⟨hst,l,hll,hfixed⟩ := D.third hl
    apply (hll.ninth w hw).mpr
    rw [hw8]
    exact fun hz => he (hst.symm.trans hq) (hfixed x hz)
  rcases escape (h ∘ a) (k ∘ a) (h ∘ b) (k ∘ b) (hab h k) j hh hk with
    ⟨u,hu,ku,hd⟩ | ⟨u,hu,ku⟩
  · have hd' : h (a u) * k (v i) ≠ h (v i) * k (a u) := by
      simpa only [Function.comp_apply,hj] using hd
    have hf : Fresh v t (a u) :=
      fun z hz c hc => hd' (active _ hu ku z hz.lt c hc).2
    exact Or.inl (extend _ t (A.extend u hf) hu ku (fun _ => hd'))
  · have hf : Fresh v s (b u) :=
      fun z hz c hc => hne ((active _ hu ku z hz.lt c hc).1.unique hz)
    exact Or.inr (extend _ s (C.extend u hf) hu ku (fun he => (hne he).elim))

theorem balanced_meet (hab : Balanced a b) (hs : SimpleRays v 8)
    (A : Hosts a B v 4) (C : Hosts b B v 0) (hr : r.valid (baseTable v) = true) :
    Meets B v r 4 ∨ Meets B v r 0 := by
  obtain ⟨u,q,f,g,D⟩ := demand_exists hs hr
  rcases D.slot with ⟨rfl,_⟩ | ⟨rfl,_⟩
  · exact D.meets hab A C (by decide)
  · exact (D.meets hab.symm C A (by decide)).symm

end Ququart.Resolution
#print axioms Ququart.Resolution.balanced_meet

namespace Ququart.Resolution
open Submodule

def Apart (U V : Set Ray) : Prop :=
  ∀ x ∈ U, x ≠ 0 → ∀ y ∈ V, y ≠ 0 → ∀ c : ℂ, c • x ≠ y

def NoTransversal (U V : Set Ray) : Prop :=
  ∀ x y : Fin 4 → Ray, (∀ i, x i ∈ U) → (∀ i, y i ∈ V) → ¬ Transversal x y

structure Selection (U V : Set Ray) (v : Nat → Ray) : Prop where
  left : ∀ i, i < 4 → v i ∈ U
  right : ∀ i, 4 ≤ i → i < 8 → v i ∈ V
  seedFit : seed.fits (baseTable v)

def Chosen (U V : Set Ray) (v : Nat → Ray) : Prop := Selection U V v ∨ Selection V U v

def Added (U V : Set Ray) (t : Nat) (v : Nat → Ray) : Prop :=
  (t = 4 ∧ v 8 ∈ U) ∨ (t = 0 ∧ v 8 ∈ V)

def Extended (U V : Set Ray) (t : Nat) (v : Nat → Ray) : Prop :=
  SimpleRays v 9 ∧
    ((Selection U V v ∧ Added U V t v) ∨ (Selection V U v ∧ Added V U t v))

variable {U V : Set Ray} {v w : Nat → Ray}

lemma Apart.symm (h : Apart U V) : Apart V U := by
  intro y hy hy0 x hx hx0 c hc
  by_cases hz : c = 0
  · exact hx0 (by rw [← hc,hz,zero_smul])
  · exact h x hx hx0 y hy hy0 c⁻¹ (by rw [← hc,inv_smul_smul₀ hz])

lemma NoTransversal.symm (h : NoTransversal U V) : NoTransversal V U := by
  intro y x hy hx ht
  apply h x y hx hy
  intro r
  simpa only [Bool.not_eq_true', Bool.eq_false_iff, ite_not] using ht (fun i => !(r i))

lemma Selection.congr (S : Selection U V v) (he : ∀ i < 8, w i = v i) : Selection U V w := by
  constructor
  · intro i hi
    rw [he i (by omega)]
    exact S.left i hi
  · intro i hi hj
    rw [he i hj]
    exact S.right i hi hj
  · rw [base_congr he]
    exact S.seedFit

lemma table_indep {m : Nat} (h : (table v).testBit m = true) :
    LinearIndepOn ℂ v (labels m : Set Nat) := by
  obtain ⟨hb,hl⟩ := table_shape h
  have ht := (table_span v hb hl).mp h
  rw [points_labels,Set.image_eq_range] at ht
  change span ℂ (Set.range fun i : ↥(labels m) => v i) = ⊤ at ht
  exact linearIndependent_of_top_le_span_of_card_eq_finrank ht.ge
    (by simp [labels_card,hl,Ray])

lemma left_labels (i : Nat) : i ∈ labels 15 ↔ i < 4 := by
  rw [labels_mem]
  constructor
  · exact fun h => bit_lt (n := 4) (by decide) h.2
  · intro h
    interval_cases i <;> decide

lemma right_labels (i : Nat) : i ∈ labels 240 ↔ 4 ≤ i ∧ i < 8 := by
  rw [labels_mem]
  constructor
  · intro h
    have hi := bit_lt (n := 8) (by decide) h.2
    interval_cases i <;> first | decide | contradiction
  · rintro ⟨hi,hj⟩
    interval_cases i <;> decide

lemma Selection.left_indep (S : Selection U V v) : LinearIndepOn ℂ v (Set.Iio 4) := by
  have h := (base_bit v (x := 15) (by decide)).mp (S.seedFit.1 15 (by decide))
  exact (table_indep h).mono fun i hi => (left_labels i).mpr hi

lemma Selection.right_indep (S : Selection U V v) : LinearIndepOn ℂ v (Set.Ico 4 8) := by
  have h := (base_bit v (x := 240) (by decide)).mp (S.seedFit.1 240 (by decide))
  exact (table_indep h).mono fun i hi => (right_labels i).mpr hi

lemma Selection.ne_zero (S : Selection U V v) (i : Nat) (hi : i < 8) : v i ≠ 0 := by
  by_cases h : i < 4
  · exact S.left_indep.ne_zero h
  · exact S.right_indep.ne_zero ⟨by omega,hi⟩

theorem Selection.simple (S : Selection U V v) (hd : Apart U V) : SimpleRays v 8 := by
  intro i j hij hj
  by_cases h : j < 4
  · exact S.left_indep.mono (by simp [Set.insert_subset_iff,h,hij.trans h])
  by_cases hi : i < 4
  · have h₁ := S.ne_zero i (by omega)
    exact (linearIndepOn_pair_iff v hij.ne h₁).mpr
      (hd _ (S.left i hi) h₁ _ (S.right j (by omega) hj) (S.ne_zero j hj))
  · exact S.right_indep.mono (by simp [Set.insert_subset_iff]; omega)

theorem Selection.simple9 (S : Selection U V v) (hd : Apart U V) {t : Nat}
    (ha : Added U V t v) (hf : Fresh v t (v 8)) : SimpleRays v 9 := by
  intro i j hij hj
  by_cases h : j < 8
  · exact S.simple hd i j hij h
  have he : j = 8 := by omega
  subst j
  have hi := S.ne_zero i hij
  apply (linearIndepOn_pair_iff v hij.ne hi).mpr
  rcases ha with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · by_cases h4 : i < 4
    · exact hf i (Or.inl ⟨rfl,h4⟩)
    have hne : v 8 ≠ 0 := fun h0 => hf 0 (Or.inl ⟨rfl,by decide⟩) 0 (by simp [h0])
    exact hd.symm _ (S.right i (by omega) hij) hi _ hx hne
  · by_cases h4 : i < 4
    · have hne : v 8 ≠ 0 := fun h0 => hf 4 (Or.inr ⟨rfl,by decide,by decide⟩) 0 (by simp [h0])
      exact hd _ (S.left i h4) hi _ hx hne
    exact hf i (Or.inr ⟨rfl,by omega,hij⟩)

end Ququart.Resolution
#print axioms Ququart.Resolution.Selection.simple9

namespace Ququart.Resolution
variable {U V : Set Ray} {v : Nat → Ray} {t : Nat}

theorem Selection.unpaired (S : Selection U V v) (hn : NoTransversal U V) :
    NoPair v 0 8 := by
  intro w hw
  apply hn
  · intro i
    exact S.left _ (by omega)
  · intro i
    obtain ⟨h,h8⟩ := hw i
    simp [validColumn] at h
    exact S.right _ (by omega) h8

theorem Selection.unpaired9 (S : Selection U V v) (hn : NoTransversal U V)
    (ha : Added U V t v) : NoPair v t 9 := by
  intro w hw
  rcases ha with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · apply hn.symm
    · intro i
      exact S.right _ (by omega) (by omega)
    · intro i
      have h := (hw i).1
      simp [validColumn] at h
      rcases h with h | h
      · rwa [h]
      · exact S.left _ h
  · apply hn
    · intro i
      exact S.left _ (by omega)
    · intro i
      have h := (hw i).1
      simp [validColumn] at h
      rcases h with h | h
      · rwa [h]
      · exact S.right _ h.1 h.2

lemma Extended.symm (e : Extended U V t v) : Extended V U t v := ⟨e.1,e.2.symm⟩

lemma Extended.restrict (e : Extended U V t v) : Chosen U V v :=
  e.2.imp And.left And.left

lemma Extended.side (e : Extended U V t v) : t = 0 ∨ t = 4 := by
  rcases e.2 with ⟨_,h⟩ | ⟨_,h⟩ <;> exact (h.imp And.left And.left).symm

lemma Extended.unpaired (e : Extended U V t v) (hn : NoTransversal U V) : NoPair v t 9 := by
  rcases e.2 with ⟨S,h⟩ | ⟨S,h⟩
  · exact S.unpaired9 hn h
  · exact S.unpaired9 hn.symm h

lemma Selection.add (S : Selection U V v) (hd : Apart U V) {x : Ray}
    (ha : (t = 4 ∧ x ∈ U) ∨ (t = 0 ∧ x ∈ V)) (hf : Fresh v t x) :
    Extended U V t (Function.update v 8 x) := by
  let w := Function.update v 8 x
  have he (i : Nat) (hi : i < 8) : w i = v i := Function.update_of_ne (by omega) _ _
  have hw : w 8 = x := Function.update_self _ _ _
  have S' := S.congr he
  have ha' : Added U V t w := by unfold Added; rwa [hw]
  refine ⟨S'.simple9 hd ha' ?_, Or.inl ⟨S',ha'⟩⟩
  intro j hj
  rw [hw,he j hj.lt]
  exact hf j hj

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ray} {b : κ → Ray}

theorem Selection.meet (S : Selection (Set.range a) (Set.range b) v)
    (hd : Apart (Set.range a) (Set.range b)) (hab : Balanced a b)
    {r : Need} (hr : r.valid (baseTable v) = true) :
    Meets (Extended (Set.range a) (Set.range b)) v r 4 ∨
    Meets (Extended (Set.range a) (Set.range b)) v r 0 := by
  refine balanced_meet hab (S.simple hd) ?_ ?_ hr
  · constructor
    · intro i hi
      exact S.left i (by unfold Slot at hi; omega)
    · intro j hj
      exact S.add hd (Or.inl ⟨rfl,j,rfl⟩) hj
  · constructor
    · intro i hi
      exact S.right i (by unfold Slot at hi; omega) hi.lt
    · intro j hj
      exact S.add hd (Or.inr ⟨rfl,j,rfl⟩) hj

lemma Meets.flip {r : Need} (h : Meets (Extended U V) v r t) : Meets (Extended V U) v r t := by
  obtain ⟨w,hw,hrest⟩ := h
  exact ⟨w,hw.symm,hrest⟩

theorem Chosen.meet (S : Chosen (Set.range a) (Set.range b) v)
    (hd : Apart (Set.range a) (Set.range b)) (hab : Balanced a b)
    {r : Need} (hr : r.valid (baseTable v) = true) :
    Meets (Extended (Set.range a) (Set.range b)) v r 4 ∨
    Meets (Extended (Set.range a) (Set.range b)) v r 0 := by
  rcases S with S | S
  · exact S.meet hd hab hr
  · exact (S.meet hd.symm hab.symm hr).imp Meets.flip Meets.flip

end Ququart.Resolution
#print axioms Ququart.Resolution.Chosen.meet
#print axioms Ququart.Resolution.Extended.unpaired

namespace Ququart.Resolution
open Submodule

lemma select_four {U : Set Ray} (h : span ℂ U = ⊤) :
    ∃ x : Fin 4 → Ray, Set.range x ⊆ U ∧ span ℂ (Set.range x) = ⊤ := by
  let b := Module.Basis.ofSpan h.ge
  let e := b.indexEquiv (Pi.basisFun ℂ (Fin 4))
  refine ⟨b.reindex e, ?_, (b.reindex e).span_eq⟩
  rw [Module.Basis.range_reindex]
  exact Module.Basis.ofSpan_subset h.ge

lemma seed_iff (v : Nat → Ray) :
    seed.fits (baseTable v) ↔
      (baseTable v).testBit 15 = true ∧ (baseTable v).testBit 240 = true := by
  constructor
  · intro h
    exact ⟨h.1 15 (by decide),h.1 240 (by decide)⟩
  · rintro ⟨hl,hr⟩
    constructor
    · intro i hi
      simp only [seed,Nat.shiftLeft_eq,one_mul,Nat.testBit_or,Bool.or_eq_true,
        Nat.testBit_two_pow,decide_eq_true_eq] at hi
      rcases hi with rfl | rfl
      · exact hl
      · exact hr
    · simp [seed]

lemma select_bases {U V : Set Ray} (hu : span ℂ U = ⊤) (hv : span ℂ V = ⊤) :
    ∃ v, Selection U V v := by
  obtain ⟨x,hx,hxs⟩ := select_four hu
  obtain ⟨y,hy,hys⟩ := select_four hv
  let v : Nat → Ray := fun i =>
    if h : i < 4 then x ⟨i,h⟩ else if k : i < 8 then y ⟨i-4,by omega⟩ else 0
  refine ⟨v,?_,?_,?_⟩
  · intro i hi
    exact hx ⟨⟨i,hi⟩,by simp [v,hi]⟩
  · intro i hi hj
    exact hy ⟨⟨i-4,by omega⟩,by simp [v,hj,Nat.not_lt_of_ge hi]⟩
  rw [seed_iff,base_bit v (by decide : 15 < 256),base_bit v (by decide : 240 < 256),
    table_span v (by decide : 15 < 512) (by decide),
    table_span v (by decide : 240 < 512) (by decide),points_labels,points_labels]
  constructor
  · apply top_unique
    rw [← hxs]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    exact ⟨i.val,(left_labels _).mpr i.isLt,by simp [v,i.isLt]⟩
  · apply top_unique
    rw [← hys]
    apply span_mono
    rintro _ ⟨i,rfl⟩
    refine ⟨4+i.val,(right_labels _).mpr (by omega),?_⟩
    simp [v, show ¬4+i.val < 4 by omega, show 4+i.val < 8 by omega]

def SwapClosed (U V : Set Ray) : Prop :=
  ∀ t v, Extended U V t v → ∀ w i perm,
    swapped (baseTable v) (extraTable v) t w i perm = true → patterns (Chosen U V) w

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ray} {b : κ → Ray}

def frameRealization (ha : span ℂ (Set.range a) = ⊤) (hb : span ℂ (Set.range b) = ⊤)
    (hab : Balanced a b) (hd : Apart (Set.range a) (Set.range b))
    (hn : NoTransversal (Set.range a) (Set.range b))
    (hr : RelabelClosed (patterns (Chosen (Set.range a) (Set.range b))))
    (hw : SwapClosed (Set.range a) (Set.range b)) : Realization where
  A := Chosen (Set.range a) (Set.range b)
  B := Extended (Set.range a) (Set.range b)
  inhabited := by
    obtain ⟨v,hv⟩ := select_bases ha hb
    exact ⟨v,Or.inl hv⟩
  relabel := hr
  seeded := fun _ h => h.elim Selection.seedFit Selection.seedFit
  simple := fun _ h => h.elim (fun s => s.simple hd) (fun s => s.simple hd.symm)
  unpaired := fun _ h => h.elim (fun s => s.unpaired hn) (fun s => s.unpaired hn.symm)
  restrict := fun _ _ e => e.restrict
  side := fun _ _ e => e.side
  simple9 := fun _ _ e => e.1
  unpaired9 := fun _ _ e => e.unpaired hn
  meet := fun _ h _ hv => h.meet hd hab hv
  swap := hw

end Ququart.Resolution
#print axioms Ququart.Resolution.frameRealization

namespace Ququart.Resolution

theorem position_lt {m : Nat} (h : m ∈ positions) : m < 256 := by
  have hh : (positions.all (fun i => decide (i < 256))) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hh m h)

lemma label_eq_of_absent (v : Nat → Ray) {i m : Nat} (h : m.testBit i = false) :
    points (Function.update v i (v 8)) m = points v m := by
  apply Set.image_congr
  intro j hj
  apply Function.update_of_ne
  intro he
  subst j
  have hh := (List.mem_filter.mp (show i ∈ indices m from hj)).2
  simp [h] at hh

theorem replace_bit (v : Nat → Ray) {i m : Nat} (hi : i < 8) (hm : m < 256)
    (hl : (indices m).length = 4) :
    (baseTable (Function.update v i (v 8))).testBit m =
      (table v).testBit (if m.testBit i then 256 + clearBit m i else m) := by
  let w := Function.update v i (v 8)
  apply Bool.eq_iff_iff.mpr
  rw [base_bit w hm,table_span w (by omega) hl]
  cases h : m.testBit i with
  | false =>
    rw [if_neg (by decide),table_span v (by omega) hl,label_eq_of_absent v h]
  | true =>
    let z := clearBit m i
    have hz : z < 256 :=
      Nat.xor_lt_two_pow (n := 8) hm (lt_of_le_of_lt Nat.and_le_left hm)
    have hzi : z.testBit i = false := by simp [z,clearBit]
    have hz8 : z.testBit 8 = false := Nat.testBit_lt_two_pow hz
    have hm' : z ||| (1 <<< i) = m := clear_set m h
    have he : 256 + z = z ||| (1 <<< 8) := (Nat.add_comm _ _).trans (add_bit hz8)
    have hl' : (indices (z ||| (1 <<< 8))).length = 4 := by
      rw [labels_insert_len (by decide) hz8,← labels_insert_len (by omega : i < 9) hzi,hm',hl]
    have hb : z ||| (1 <<< 8) < 512 := by rw [← he]; omega
    rw [if_pos rfl,he,table_span v hb hl']
    have hw : points w m = insert (v 8) (points v z) := by
      calc
        points w m = points w (z ||| (1 <<< i)) := congrArg (points w) hm'.symm
        _ = insert (w i) (points w z) := points_set w z (by omega)
        _ = insert (v 8) (points v z) := by
          rw [label_eq_of_absent v hzi,show w i = v 8 from Function.update_self _ _ _]
    rw [hw,points_set v z (by decide : 8 < 9)]

end Ququart.Resolution
#print axioms Ququart.Resolution.replace_bit

namespace Ququart.Resolution
variable {U V : Set Ray} {v : Nat → Ray} {t i : Nat}

theorem Selection.replace (S : Selection U V v) (ha : Added U V t v)
    (hi : i < 8) (hs : (if t = 4 then 15 else 240 : Nat).testBit i = true)
    (ht : (table v).testBit (256 + clearBit (if t = 4 then 15 else 240) i) = true) :
    Selection U V (Function.update v i (v 8)) := by
  have hl := replace_bit v hi (by decide : 15 < 256) (by decide)
  have hr := replace_bit v hi (by decide : 240 < 256) (by decide)
  obtain ⟨hl',hr'⟩ := (seed_iff v).mp S.seedFit
  rw [base_bit v (by decide : 15 < 256)] at hl'
  rw [base_bit v (by decide : 240 < 256)] at hr'
  rcases ha with ⟨rfl,hx⟩ | ⟨rfl,hx⟩
  · change (15 : Nat).testBit i = true at hs
    have hi4 := bit_lt (n := 4) (by decide) hs
    have hno : (240 : Nat).testBit i = false := by interval_cases i <;> decide
    refine ⟨?_,?_,?_⟩
    · intro j hj
      by_cases he : j = i
      · simpa [he] using hx
      · rw [Function.update_of_ne he]
        exact S.left j hj
    · intro j hj hk
      rw [Function.update_of_ne (by omega : j ≠ i)]
      exact S.right j hj hk
    · rw [seed_iff,hl,hr,if_pos hs,if_neg (by simp [hno])]
      exact ⟨ht,hr'⟩
  · change (240 : Nat).testBit i = true at hs
    have hi4 := ((right_labels i).mp ((labels_mem 240 i).mpr ⟨by omega,hs⟩)).1
    have hno : (15 : Nat).testBit i = false := by interval_cases i <;> decide
    refine ⟨?_,?_,?_⟩
    · intro j hj
      rw [Function.update_of_ne (by omega : j ≠ i)]
      exact S.left j hj
    · intro j hj hk
      by_cases he : j = i
      · simpa [he] using hx
      · rw [Function.update_of_ne he]
        exact S.right j hj hk
    · rw [seed_iff,hl,hr,if_pos hs,if_neg (by simp [hno])]
      exact ⟨hl',ht⟩

def RelabelBack (old : Nat → Prop) : Prop :=
  ∀ p, old p → ∀ w perm, validPerm perm = true → w &&& oldMask = w →
    (∀ m ∈ positions, p.testBit m = w.testBit (imageMask perm m)) → old w

theorem swap_of_relabel (h : RelabelBack (patterns (Chosen U V))) : SwapClosed U V := by
  intro t v e w i perm hs
  simp only [swapped,table_union,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,
    List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨⟨⟨_,hi⟩,hside⟩,ht⟩,hp⟩,hw⟩,hall⟩ := hs
  have hold : Chosen U V (Function.update v i (v 8)) := by
    rcases e.2 with ⟨S,ha⟩ | ⟨S,ha⟩
    · exact Or.inl (S.replace ha hi hside ht)
    · exact Or.inr (S.replace ha hi hside ht)
  apply h _ ⟨_,hold,rfl⟩ w perm hp hw
  intro m hm
  have hb := position_lt hm
  exact (replace_bit v hi hb ((positions_iff hb).mp hm)).trans (hall m hm)

end Ququart.Resolution
#print axioms Ququart.Resolution.swap_of_relabel

namespace Ququart.Resolution

def Blocks (e : Equiv.Perm Nat) : Prop :=
  (∀ i < 8, e i < 8) ∧ (∀ i < 8, e.symm i < 8) ∧
  ((∀ i < 8, e i < 4 ↔ i < 4) ∨ (∀ i < 8, e i < 4 ↔ 4 ≤ i))

lemma Blocks.symm {e : Equiv.Perm Nat} (h : Blocks e) : Blocks e.symm := by
  refine ⟨h.2.1,h.1,?_⟩
  rcases h.2.2 with he | he
  · left
    intro i hi
    simpa using (he _ (h.2.1 i hi)).symm
  · right
    intro i hi
    have hh := he _ (h.2.1 i hi)
    rw [Equiv.apply_symm_apply] at hh
    omega

private def small : List Nat := [1,2,4,8]
private def large : List Nat := [16,32,64,128]

private lemma decode {x : Nat} (hx : x ∈ small ++ large) :
    x.log2 < 8 ∧ x = 2^x.log2 := by
  simp [small,large] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide

private lemma first_block {p l : List Nat} (h : (p.take 4).Perm l)
    (hl : l = small ∨ l = large) {i : Nat} (hi : i < 4) (hp : i < p.length) :
    p[i].log2 < 4 ↔ l = small := by
  have hh : p[i] ∈ l := h.mem_iff.mp (by
    have ht : i < (p.take 4).length := by simp [hi,hp]
    simpa using List.getElem_mem (l := p.take 4) ht)
  rcases hl with rfl | rfl <;> simp [small,large] at hh <;>
    rcases hh with hh|hh|hh|hh <;> rw [hh] <;> decide

private lemma last_block {p l : List Nat} (h : (p.drop 4).Perm l)
    (hl : l = small ∨ l = large) {i : Nat} (hi : 4 ≤ i) (hp : i < p.length) :
    p[i].log2 < 4 ↔ l = small := by
  have ht : i - 4 < (p.drop 4).length := by rw [List.length_drop]; omega
  have hh := h.mem_iff.mp (List.getElem_mem ht)
  simp only [List.getElem_drop, Nat.add_sub_of_le hi] at hh
  rcases hl with rfl | rfl <;> simp [small,large] at hh <;>
    rcases hh with hh|hh|hh|hh <;> rw [hh] <;> decide

theorem decode_perm {p : List Nat} (h : validPerm p = true) :
    p.length = 8 ∧ ∃ e : Equiv.Perm Nat, Blocks e ∧ ∀ (i : Nat) (hi : i < p.length),
      p[i] = 2^(e i) := by
  have hp : ((p.take 4).Perm small ∧ (p.drop 4).Perm large) ∨
      ((p.take 4).Perm large ∧ (p.drop 4).Perm small) := by
    simp only [validPerm,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq] at h
    have ht := (List.perm_insertionSort (· ≤ ·) (p.take 4)).symm
    have hd := (List.perm_insertionSort (· ≤ ·) (p.drop 4)).symm
    rcases h with ⟨ha,hb⟩ | ⟨hb,ha⟩ <;> rw [ha] at ht <;> rw [hb] at hd
    · exact Or.inl ⟨ht,hd⟩
    · exact Or.inr ⟨ht,hd⟩
  have hall : p.Perm (small ++ large) := by
    rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · simpa only [List.take_append_drop] using ha.append hb
    · simpa only [List.take_append_drop] using (ha.append hb).trans List.perm_append_comm
  have hn : p.length = 8 := hall.length_eq
  have hd : p.Nodup := hall.nodup_iff.mpr (by decide)
  let f (i : Nat) := if hi : i < p.length then p[i].log2 else i
  have spec (i : Nat) (hi : i < p.length) : f i < 8 ∧ p[i] = 2^(f i) := by
    simp only [f,dif_pos hi]
    exact decode (hall.mem_iff.mp (List.getElem_mem hi))
  have inj : Function.Injective f := by
    intro i j he
    by_cases hi : i < p.length
    · by_cases hj : j < p.length
      · exact hd.getElem_inj_iff.mp ((spec i hi).2.trans (by rw [he,← (spec j hj).2]))
      · have hb := (spec i hi).1
        rw [he,show f j = j from dif_neg hj] at hb
        omega
    · by_cases hj : j < p.length
      · have hb := (spec j hj).1
        rw [← he,show f i = i from dif_neg hi] at hb
        omega
      · simpa [f,hi,hj] using he
  have surj : Function.Surjective f := by
    intro j
    by_cases hj : j < 8
    · have hmem : 2^j ∈ small ++ large := by interval_cases j <;> decide
      obtain ⟨i,hi,he⟩ := List.mem_iff_getElem.mp (hall.mem_iff.mpr hmem)
      exact ⟨i,Nat.pow_right_injective (by decide : 1 < 2) ((spec i hi).2.symm.trans he)⟩
    · exact ⟨j,dif_neg (by omega)⟩
  let e := Equiv.ofBijective f ⟨inj,surj⟩
  refine ⟨hn,e,⟨fun i hi => (spec i (by omega)).1,?_,?_⟩,fun i hi => (spec i hi).2⟩
  · intro j hj
    by_contra! hge
    have he : e (e.symm j) = e.symm j := dif_neg (by omega)
    rw [Equiv.apply_symm_apply] at he
    omega
  · rcases hp with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · left
      intro i hi
      have hi' : i < p.length := by omega
      change f i < 4 ↔ _
      rw [show f i = p[i].log2 from dif_pos hi']
      by_cases h4 : i < 4
      · exact (first_block ha (Or.inl rfl) h4 hi').trans (by simp [h4])
      · exact (last_block hb (Or.inr rfl) (by omega) hi').trans (by simp [h4,large,small])
    · right
      intro i hi
      have hi' : i < p.length := by omega
      change f i < 4 ↔ _
      rw [show f i = p[i].log2 from dif_pos hi']
      by_cases h4 : i < 4
      · exact (first_block ha (Or.inr rfl) h4 hi').trans (by simp [large,small,Nat.not_le.mpr h4])
      · exact (last_block hb (Or.inl rfl) (by omega) hi').trans (by simp [Nat.le_of_not_gt h4])

end Ququart.Resolution
#print axioms Ququart.Resolution.decode_perm

namespace Ququart.Resolution

noncomputable def permMask (e : Equiv.Perm Nat) (m : Nat) :=
  pack (fun i => m.testBit (e.symm i) = true) 8

variable {e : Equiv.Perm Nat} {m : Nat}

theorem permMask_lt (e : Equiv.Perm Nat) (m : Nat) : permMask e m < 256 :=
  pack_lt _ _

lemma perm_bit (he : Blocks e) (hm : m < 256) (i : Nat) :
    (permMask e m).testBit i = m.testBit (e.symm i) := by
  apply Bool.eq_iff_iff.mpr
  rw [permMask,pack_spec]
  refine ⟨And.right,fun hi => ⟨?_,hi⟩⟩
  simpa using he.1 _ (bit_lt (n := 8) hm hi)

lemma perm_cancel (he : Blocks e) (hm : m < 256) : permMask e (permMask e.symm m) = m := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [perm_bit he (permMask_lt _ _),perm_bit he.symm hm,Equiv.symm_symm,Equiv.apply_symm_apply]

lemma perm_labels (he : Blocks e) (hm : m < 256) :
    labels (permMask e m) = (labels m).map e.toEmbedding := by
  ext i
  rw [labels_mem,perm_bit he hm,Finset.mem_map]
  constructor
  · rintro ⟨_,hi⟩
    exact ⟨e.symm i,(labels_mem m _).mpr ⟨Nat.lt_succ_of_lt (bit_lt (n := 8) hm hi),hi⟩,
      e.apply_symm_apply i⟩
  · rintro ⟨j,hj,rfl⟩
    have hh := ((labels_mem m j).mp hj).2
    exact ⟨Nat.lt_succ_of_lt (he.1 _ (bit_lt (n := 8) hm hh)),by simpa using hh⟩

lemma perm_positions (he : Blocks e) (hm : m ∈ positions) : permMask e m ∈ positions := by
  have hb := position_lt hm
  rw [positions_iff (permMask_lt _ _),← labels_card,perm_labels he hb,
    Finset.card_map,labels_card]
  exact (positions_iff hb).mp hm

theorem transport_bit (v : Nat → Ray) (he : Blocks e) (hm : m ∈ positions) :
    (baseTable (v ∘ e)).testBit m = (baseTable v).testBit (permMask e m) := by
  have hb := position_lt hm
  have hp := permMask_lt e m
  have hl := (positions_iff hb).mp hm
  have hl' := (positions_iff hp).mp (perm_positions he hm)
  apply Bool.eq_iff_iff.mpr
  rw [base_bit _ hb, base_bit _ hp, table_span _ (by omega) hl,table_span _ (by omega) hl',
    points_labels,points_labels,perm_labels he hb,Finset.coe_map,Set.image_image]
  rfl

theorem image_eq {p : List Nat} (hlen : p.length = 8) (he : Blocks e)
    (hp : ∀ (i : Nat) (hi : i < p.length), p[i] = 2^(e i)) (hm : m < 256) :
    imageMask p m = permMask e m := by
  let l := (List.range 8).zip p
  let f (z : Nat × Nat) := if m.testBit z.1 then z.2 else 0
  have hh (u : Nat) (z : Nat × Nat) :
      (if m.testBit z.1 then u ||| z.2 else u) = u ||| f z := by
    unfold f
    split <;> simp
  have hll : l.length = 8 := by simp [l,hlen]
  have at_i (i : Nat) (hi : i < l.length) :
      f l[i] = if m.testBit i then 2^(e i) else 0 := by
    have hi' : i < p.length := by omega
    simp [f,l,hp i hi']
  apply Nat.eq_of_testBit_eq
  intro j
  apply Bool.eq_iff_iff.mpr
  rw [perm_bit he hm,imageMask]
  simp_rw [hh]
  rw [fold_bit]
  simp only [Nat.zero_testBit,Bool.false_eq_true,false_or]
  rw [List.exists_mem_iff_getElem]
  constructor
  · rintro ⟨i,hi,h⟩
    rw [at_i i hi] at h
    split at h
    · rename_i hbit
      rw [Nat.testBit_two_pow,decide_eq_true_eq] at h
      simpa [← h] using hbit
    · simp at h
  · intro h
    have hi : e.symm j < l.length := by rw [hll]; exact bit_lt (n := 8) hm h
    refine ⟨e.symm j,hi,?_⟩
    rw [at_i _ hi,if_pos h,Equiv.apply_symm_apply,Nat.testBit_two_pow_self]

end Ququart.Resolution
#print axioms Ququart.Resolution.transport_bit
#print axioms Ququart.Resolution.image_eq

namespace Ququart.Resolution

lemma bit_left (i : Nat) : (15 : Nat).testBit i = true ↔ i < 4 := by
  rw [← left_labels,labels_mem]
  exact ⟨fun h => ⟨Nat.lt_of_lt_of_le (bit_lt (n := 4) (by decide) h) (by decide),h⟩,
    And.right⟩

lemma bit_right (i : Nat) : (240 : Nat).testBit i = true ↔ 4 ≤ i ∧ i < 8 := by
  rw [← right_labels,labels_mem]
  exact ⟨fun h => ⟨Nat.lt_succ_of_lt (bit_lt (n := 8) (by decide) h),h⟩,And.right⟩

lemma perm_halves {e : Equiv.Perm Nat} (he : Blocks e) :
    (permMask e 15 = 15 ∧ permMask e 240 = 240) ∨
    (permMask e 15 = 240 ∧ permMask e 240 = 15) := by
  have hb (j : Nat) : e.symm j < 8 ↔ j < 8 :=
    ⟨fun h => by simpa using he.1 _ h, he.2.1 j⟩
  rcases he.symm.2.2 with hh | hh
  · left
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [perm_bit he (by decide),bit_left,bit_left]
      by_cases hi : i < 8
      · exact hh _ hi
      · have := hb i
        omega
    · apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [perm_bit he (by decide),bit_right,bit_right,hb]
      by_cases hi : i < 8
      · have := hh _ hi
        omega
      · simp [hi]
  · right
    constructor
    · apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [perm_bit he (by decide),bit_left,bit_right]
      by_cases hi : i < 8
      · have := hh _ hi
        omega
      · have := hb i
        omega
    · apply Nat.eq_of_testBit_eq
      intro i
      apply Bool.eq_iff_iff.mpr
      rw [perm_bit he (by decide),bit_right,bit_left,hb]
      by_cases hi : i < 8
      · have := hh _ hi
        omega
      · omega

variable {U V : Set Ray} {v : Nat → Ray} {e : Equiv.Perm Nat}

theorem Selection.permute (S : Selection U V v) (he : Blocks e) : Chosen U V (v ∘ e) := by
  have hs : seed.fits (baseTable (v ∘ e)) := by
    obtain ⟨ha,hb⟩ := (seed_iff v).mp S.seedFit
    rw [seed_iff,transport_bit v he (by decide : 15 ∈ positions),
      transport_bit v he (by decide : 240 ∈ positions)]
    rcases perm_halves he with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · rw [hl,hr]; exact ⟨ha,hb⟩
    · rw [hl,hr]; exact ⟨hb,ha⟩
  rcases he.2.2 with h | h
  · left
    refine ⟨fun i hi => S.left _ ((h i (by omega)).mpr hi),?_,hs⟩
    intro i hi hj
    have := h i hj
    exact S.right (e i) (by omega) (he.1 _ hj)
  · right
    refine ⟨?_,fun i hi hj => S.left _ ((h i hj).mpr hi),hs⟩
    intro i hi
    have hj : i < 8 := by omega
    have := h i hj
    exact S.right (e i) (by omega) (he.1 _ hj)

lemma Chosen.permute (S : Chosen U V v) (he : Blocks e) : Chosen U V (v ∘ e) :=
  S.elim (fun h => h.permute he) (fun h => Or.symm (h.permute he))

theorem chosen_relabel (U V : Set Ray) : RelabelClosed (patterns (Chosen U V)) := by
  rintro _ ⟨v,hv,rfl⟩ p hp
  obtain ⟨hlen,e,he,hd⟩ := decode_perm hp
  refine ⟨_,⟨_,hv.permute he,rfl⟩,?_⟩
  intro m hm
  rw [image_eq hlen he hd (position_lt hm),transport_bit v he hm]

lemma outside_positions {m w : Nat} (hw : w &&& oldMask = w) (hm : m ∉ positions) :
    w.testBit m = false := by
  cases h : w.testBit m with
  | false => rfl
  | true =>
    have hh := congrArg (fun x : Nat => x.testBit m) hw
    simp [h] at hh
    have hb : m < 256 := bit_lt (n := 256) (by decide) hh
    rw [(mask_shape (m := m) (by omega)).1] at hh
    exact (hm ((positions_iff hb).mpr (by simpa [hb] using hh))).elim

theorem chosen_back (U V : Set Ray) : RelabelBack (patterns (Chosen U V)) := by
  rintro _ ⟨v,hv,rfl⟩ w p hp hw hall
  obtain ⟨hlen,e,he,hd⟩ := decode_perm hp
  refine ⟨_,hv.permute he.symm,?_⟩
  apply Nat.eq_of_testBit_eq
  intro m
  by_cases hm : m ∈ positions
  · rw [transport_bit v he.symm hm]
    have hpos := perm_positions he.symm hm
    have hh := hall _ hpos
    rw [image_eq hlen he hd (position_lt hpos),perm_cancel he (position_lt hm)] at hh
    exact hh
  · rw [outside_positions (base_normalized _) hm,outside_positions hw hm]

end Ququart.Resolution
#print axioms Ququart.Resolution.chosen_relabel
#print axioms Ququart.Resolution.chosen_back

namespace Ququart.Resolution
open Submodule

theorem disjoint_of_exclusion (exclude : Obstruction → False)
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ray} {b : κ → Ray}
    (ha : span ℂ (Set.range a) = ⊤) (hb : span ℂ (Set.range b) = ⊤)
    (hab : Balanced a b) (hd : Apart (Set.range a) (Set.range b)) :
    ∃ x y : Fin 4 → Ray, (∀ i, x i ∈ Set.range a) ∧ (∀ i, y i ∈ Set.range b) ∧
      Transversal x y := by
  by_contra! h
  have hn : NoTransversal (Set.range a) (Set.range b) := h
  exact exclude (frameRealization ha hb hab hd hn (chosen_relabel _ _)
    (swap_of_relabel (chosen_back _ _))).obstruction

end Ququart.Resolution
#print axioms Ququart.Resolution.disjoint_of_exclusion

namespace Ququart
open Submodule

/-- Two spanning families of complex four-vectors with equal frame operators
and no shared nonzero ray admit four pairs whose sixteen transversals span. -/
theorem disjoint_transversal
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ray} {b : κ → Ray}
    (ha : span ℂ (Set.range a) = ⊤) (hb : span ℂ (Set.range b) = ⊤)
    (hab : Balanced a b) (hd : Resolution.Apart (Set.range a) (Set.range b)) :
    ∃ x y : Fin 4 → Ray, (∀ i, x i ∈ Set.range a) ∧ (∀ i, y i ∈ Set.range b) ∧
      Transversal x y :=
  Resolution.disjoint_of_exclusion Resolution.contradiction ha hb hab hd

end Ququart
#print axioms Ququart.disjoint_transversal
namespace Ququart
open Submodule
open scoped Classical ComplexConjugate

namespace Split

variable {ι κ : Type*} {a : ι → Ray} {b : κ → Ray}
  {x : Ray} {f : Module.Dual ℂ Ray}

noncomputable def project (x : Ray) (f : Module.Dual ℂ Ray) : Ray →ₗ[ℂ] Ray :=
  LinearMap.id - f.smulRight x

lemma project_apply (v : Ray) : project x f v = v - f v • x := rfl

lemma kills (hx : f x = 1) (v : Ray) : f (project x f v) = 0 := by
  simp [project_apply,hx]

noncomputable def axis (x : Ray) (f : Module.Dual ℂ Ray) (b : κ → Ray) (j : κ) :=
  if project x f (b j) = 0 then (0 : Ray) else x

noncomputable def left (x : Ray) (f : Module.Dual ℂ Ray) (a : ι → Ray) (b : κ → Ray) :
    (ι ⊕ κ) ⊕ (ι ⊕ κ) → Ray :=
  let g := Sum.elim (project x f ∘ a) (axis x f b)
  Sum.elim g g

noncomputable def right (x : Ray) (f : Module.Dual ℂ Ray) (b : κ → Ray) : κ ⊕ κ → Ray :=
  Sum.elim (fun j => project x f (b j) + axis x f b j)
           (fun j => project x f (b j) - axis x f b j)

lemma balance [Fintype ι] [Fintype κ] (hab : Balanced a b) (x : Ray) (f : Module.Dual ℂ Ray) :
    Balanced (left x f a b) (right x f b) := by
  intro h k
  have he := hab (h.comp (project x f)) (k.comp (project x f))
  simp only [LinearMap.comp_apply] at he
  simp only [left,right,Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,Function.comp_apply,he]
  rw [← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [map_add,map_sub]
  ring

lemma right_mem {y : Ray} (hy : y ∈ Set.range (right x f b)) :
    ∃ (j : κ) (c : ℂ), y = project x f (b j) + c • axis x f b j ∧ c ≠ 0 := by
  obtain ⟨j,rfl⟩ := hy
  cases j with
  | inl i => exact ⟨i,1,by simp [right],one_ne_zero⟩
  | inr i => exact ⟨i,-1,by simp [right,sub_eq_add_neg],neg_ne_zero.mpr one_ne_zero⟩

lemma left_mem {y : Ray} (hy : y ∈ Set.range (left x f a b)) :
    y = x ∨ y = 0 ∨ ∃ i, y = project x f (a i) := by
  obtain ⟨j,rfl⟩ := hy
  rcases j with (i|i) | (i|i)
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · simp only [left,Sum.elim_inl,Sum.elim_inr,axis]; split <;> simp
  · exact Or.inr (Or.inr ⟨i,rfl⟩)
  · simp only [left,Sum.elim_inr,axis]; split <;> simp

theorem apart (hx : f x = 1) (a : ι → Ray) (b : κ → Ray) :
    Resolution.Apart (Set.range (left x f a b)) (Set.range (right x f b)) := by
  intro u hu hu0 y hy hy0 c hc
  obtain ⟨j,d,he,hd⟩ := right_mem hy
  have hj : project x f (b j) ≠ 0 := by
    intro hz
    exact hy0 (by simp [he,axis,hz])
  rw [axis,if_neg hj] at he
  have hyf : f y = d := by rw [he,map_add,kills hx,map_smul,hx,smul_eq_mul,mul_one,zero_add]
  rcases left_mem hu with huX | rfl | ⟨i,rfl⟩
  · subst u
    have hcd : c = d := by simpa [hx,hyf] using congrArg f hc
    rw [hcd,he] at hc
    exact hj (add_right_cancel (show project x f (b j) + d • x = 0 + d • x by
      rw [← hc,zero_add]))
  · exact hu0 rfl
  · exact hd (by rw [← hyf,← hc,map_smul,kills hx,smul_zero])

end Split
end Ququart
#print axioms Ququart.Split.balance
#print axioms Ququart.Split.apart

namespace Ququart.Split
open Submodule
variable {ι κ : Type*} {a : ι → Ray} {b : κ → Ray}
  {x : Ray} {f : Module.Dual ℂ Ray}

lemma recover_mem {S : Submodule ℂ Ray} (hx : x ∈ S) {v : Ray} (hv : project x f v ∈ S) :
    v ∈ S := by
  simpa only [project_apply,sub_add_cancel] using S.add_mem hv (S.smul_mem (f v) hx)

lemma some_projection (hb : span ℂ (Set.range b) = ⊤) (x : Ray) (f : Module.Dual ℂ Ray) :
    ∃ j, project x f (b j) ≠ 0 := by
  by_contra! h
  have he : span ℂ ({x} : Set Ray) = ⊤ := by
    apply top_unique
    rw [← hb]
    apply span_le.mpr
    rintro _ ⟨j,rfl⟩
    exact recover_mem (f := f) (subset_span (Set.mem_singleton x)) (by rw [h]; exact zero_mem _)
  have hc := finrank_span_le_card (R := ℂ) ({x} : Set Ray)
  rw [he] at hc
  simp [Ray] at hc

theorem left_span (ha : span ℂ (Set.range a) = ⊤) (hb : span ℂ (Set.range b) = ⊤)
    (x : Ray) (f : Module.Dual ℂ Ray) : span ℂ (Set.range (left x f a b)) = ⊤ := by
  obtain ⟨j,hj⟩ := some_projection hb x f
  have hx : x ∈ Set.range (left x f a b) :=
    ⟨.inl (.inr j),by simp [left,axis,hj]⟩
  apply top_unique
  rw [← ha]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact recover_mem (f := f) (subset_span hx) (subset_span ⟨.inl (.inl i),rfl⟩)

theorem right_span (hb : span ℂ (Set.range b) = ⊤) (x : Ray) (f : Module.Dual ℂ Ray) :
    span ℂ (Set.range (right x f b)) = ⊤ := by
  let S := span ℂ (Set.range (right x f b))
  have plus (j : κ) : project x f (b j) + axis x f b j ∈ S := subset_span ⟨.inl j,rfl⟩
  have minus (j : κ) : project x f (b j) - axis x f b j ∈ S := subset_span ⟨.inr j,rfl⟩
  obtain ⟨j,hj⟩ := some_projection hb x f
  have hx : x ∈ S := by
    have hh := S.sub_mem (plus j) (minus j)
    rw [axis,if_neg hj] at hh
    have he : project x f (b j) + x - (project x f (b j) - x) = (2 : ℂ) • x := by
      rw [two_smul]; abel
    rw [he] at hh
    exact (S.smul_mem_iff (by norm_num : (2 : ℂ) ≠ 0)).mp hh
  apply top_unique
  rw [← hb]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  have hi : axis x f b i ∈ S := by unfold axis; split; exact zero_mem _; exact hx
  exact recover_mem (f := f) hx (by simpa using S.sub_mem (plus i) hi)

end Ququart.Split
#print axioms Ququart.Split.left_span
#print axioms Ququart.Split.right_span
namespace Ququart.Split
open Submodule

variable {ι κ : Type*} {a : ι → Ray} {b : κ → Ray}
  {x : Ray} {f : Module.Dual ℂ Ray}

def Near (x u v : Ray) : Prop := ∀ S : Submodule ℂ Ray, x ∈ S → v ∈ S → u ∈ S

lemma project_near (x : Ray) (f : Module.Dual ℂ Ray) (v : Ray) : Near x (project x f v) v :=
  fun S hx hv => S.sub_mem hv (S.smul_mem (f v) hx)

lemma lift_left (hx : x ∈ Set.range a) {u : Ray} (hu : u ∈ Set.range (left x f a b)) :
    ∃ v ∈ Set.range a, Near x u v := by
  rcases left_mem hu with rfl | rfl | ⟨i,rfl⟩
  · exact ⟨_,hx,fun _ h _ => h⟩
  · exact ⟨_,hx,fun _ _ _ => zero_mem _⟩
  · exact ⟨_,⟨i,rfl⟩,project_near _ _ _⟩

lemma lift_right {u : Ray} (hu : u ∈ Set.range (right x f b)) :
    ∃ v ∈ Set.range b, Near x u v := by
  obtain ⟨i,c,he,_⟩ := right_mem hu
  refine ⟨_,⟨i,rfl⟩,?_⟩
  intro S hx hv
  have ha : axis x f b i ∈ S := by unfold axis; split; exact zero_mem _; exact hx
  rw [he]
  exact S.add_mem (project_near _ _ _ S hx hv) (S.smul_mem c ha)

lemma has_axis (hf : f x = 1) {u y : Fin 4 → Ray}
    (hu : ∀ i, u i ∈ Set.range (left x f a b)) (ht : Transversal u y) :
    ∃ j, u j = x := by
  by_contra! h
  have hspan : span ℂ (Set.range u) = ⊤ := by simpa using ht (fun _ => false)
  have hk : span ℂ (Set.range u) ≤ LinearMap.ker f := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    rcases left_mem (hu i) with he | he | ⟨j,he⟩
    · exact (h i he).elim
    · rw [he,map_zero]
    · rw [he,kills hf]
  rw [hspan] at hk
  exact one_ne_zero (hf.symm.trans (LinearMap.mem_ker.mp (hk (show x ∈ ⊤ from trivial))))

theorem lift_transversal (hf : f x = 1) (hx : x ∈ Set.range a)
    {c : ℂ} (hc : c ≠ 0) (hy : c • x ∈ Set.range b) {u y : Fin 4 → Ray}
    (hu : ∀ i, u i ∈ Set.range (left x f a b)) (hv : ∀ i, y i ∈ Set.range (right x f b))
    (ht : Transversal u y) :
    ∃ p q : Fin 4 → Ray, (∀ i, p i ∈ Set.range a) ∧ (∀ i, q i ∈ Set.range b) ∧
      Transversal p q := by
  obtain ⟨d,hd⟩ := has_axis hf hu ht
  choose p hp hnp using fun i => lift_left hx (hu i)
  choose q hq hnq using fun i => lift_right (hv i)
  let P := Function.update p d x
  let Q := Function.update q d (c • x)
  refine ⟨P,Q,?_,?_,?_⟩
  · intro i
    by_cases h : i = d
    · simpa [P,h] using hx
    · simpa [P,h] using hp i
  · intro i
    by_cases h : i = d
    · simpa [Q,h] using hy
    · simpa [Q,h] using hq i
  intro r
  let S := span ℂ (Set.range fun i => if r i then Q i else P i)
  have mem (i : Fin 4) : (if r i then Q i else P i) ∈ S := subset_span ⟨i,rfl⟩
  have haxis : x ∈ S := by
    have hh := mem d
    cases h : r d with
    | false => simpa [P,h] using hh
    | true => exact (S.smul_mem_iff hc).mp (by simpa [Q,h] using hh)
  apply top_unique
  rw [← ht (Function.update r d false)]
  apply span_le.mpr
  rintro _ ⟨i,rfl⟩
  by_cases h : i = d
  · simpa [h,hd] using haxis
  change (if Function.update r d false i then y i else u i) ∈ S
  rw [Function.update_of_ne h]
  cases hr : r i with
  | false => exact hnp i S haxis (by simpa [P,hr,h] using mem i)
  | true => exact hnq i S haxis (by simpa [Q,hr,h] using mem i)

end Ququart.Split
#print axioms Ququart.Split.lift_transversal
namespace Ququart
open Submodule

/-- Two finite spanning families in complex dimension four with equal frame
operators admit four pairs for which every transversal spans. -/
theorem balanced_transversal
    {ι κ : Type*} [Fintype ι] [Fintype κ] {a : ι → Ray} {b : κ → Ray}
    (ha : span ℂ (Set.range a) = ⊤) (hb : span ℂ (Set.range b) = ⊤)
    (hab : Balanced a b) :
    ∃ p q : Fin 4 → Ray, (∀ i, p i ∈ Set.range a) ∧ (∀ i, q i ∈ Set.range b) ∧
      Transversal p q := by
  by_cases hd : Resolution.Apart (Set.range a) (Set.range b)
  · exact disjoint_transversal ha hb hab hd
  unfold Resolution.Apart at hd
  push Not at hd
  obtain ⟨x,hx,hx0,y,hy,hy0,c,hc⟩ := hd
  have hc0 : c ≠ 0 := by
    intro he
    exact hy0 (by rw [← hc,he,zero_smul])
  obtain ⟨f,hf⟩ := Module.Projective.exists_dual_eq_one ℂ hx0
  obtain ⟨u,v,hu,hv,ht⟩ := disjoint_transversal (Split.left_span ha hb x f)
    (Split.right_span hb x f) (Split.balance hab x f) (Split.apart hf a b)
  exact Split.lift_transversal hf hx hc0 (by rwa [hc]) hu hv ht

end Ququart
#print axioms Ququart.balanced_transversal
namespace Ququart
open Matrix Submodule
open scoped MatrixOrder ComplexConjugate ComplexOrder

abbrev Operator := Matrix (Fin 4) (Fin 4) ℂ

namespace Effects

lemma factor {M : Operator} (hM : M.PosSemidef) : ∃ R : Operator, M = R * Rᴴ := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hM.nonneg
  exact ⟨Bᴴ,by rw [conjTranspose_conjTranspose,← star_eq_conjTranspose]; exact hB⟩

lemma trace_zero {ρ R : Operator} (hρ : ρ.PosSemidef) (ht : (ρ * (R * Rᴴ)).trace = 0) :
    ρ * R = 0 := by
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.nonneg
  rw [star_eq_conjTranspose] at hB
  have he : B * R = 0 := by
    apply trace_conjTranspose_mul_self_eq_zero_iff.mp
    rw [conjTranspose_mul,Matrix.mul_assoc,← Matrix.mul_assoc Bᴴ B R,
      ← hB, ← trace_mul_cycle']
    exact ht
  rw [hB,Matrix.mul_assoc,he,mul_zero]

lemma trace_zero_col {ρ M R : Operator} (hρ : ρ.PosSemidef)
    (ht : (ρ * M).trace = 0) (he : M = R * Rᴴ) (j : Fin 4) :
    ρ.mulVecLin (R.col j) = 0 := by
  subst M
  have hz := trace_zero hρ ht
  funext i
  exact congrArg (fun A : Operator => A i j) hz

variable {B : Type*} [Fintype B]
def Parseval {ι : Type*} [Fintype ι] (v : ι → Ray) : Prop :=
  ∀ i j, ∑ k, v k i * conj (v k j) = (1 : Operator) i j

lemma columns {M R : B → Operator} (hs : ∑ b, M b = 1)
    (hr : ∀ b, M b = R b * (R b)ᴴ) :
    Parseval (fun t : B × Fin 4 => (R t.1).col t.2) := by
  intro i j
  rw [Fintype.sum_prod_type, ← hs, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro b _
  rw [hr b,Matrix.mul_apply]
  rfl

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {v : ι → Ray} {w : κ → Ray}

lemma coord (hv : Parseval v) (j : Fin 4) :
    ∑ k, conj (v k j) • v k = Pi.single j (1 : ℂ) := by
  funext i
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp_rw [mul_comm (conj _)]
  rw [hv i j,Matrix.one_apply,Pi.single_apply]

lemma spans (hv : Parseval v) : span ℂ (Set.range v) = ⊤ := by
  apply top_unique
  intro z _
  have h (j : Fin 4) : Pi.single j (1 : ℂ) ∈ span ℂ (Set.range v) := by
    rw [← coord hv j]
    exact Submodule.sum_mem _ (fun k _ => Submodule.smul_mem _ _ (subset_span ⟨k,rfl⟩))
  have hz : z = ∑ j, z j • Pi.single j (1 : ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  rw [hz]
  exact Submodule.sum_mem _ (fun j _ => Submodule.smul_mem _ _ (h j))

lemma dual_expansion (k : Module.Dual ℂ Ray) (u : Ray) :
    k u = ∑ j, u j * k (Pi.single j (1 : ℂ)) := by
  have hu : u = ∑ j, u j • Pi.single j (1 : ℂ) := by
    funext i
    simp [Finset.sum_apply,Pi.single_apply]
  calc
    k u = k (∑ j, u j • Pi.single j (1 : ℂ)) := congrArg k hu
    _ = _ := by simp [map_sum]

lemma evaluation (hv : Parseval v) (h k : Module.Dual ℂ Ray) :
    ∑ i, h (v i) * conj (k (v i)) =
      ∑ j, h (Pi.single j (1 : ℂ)) * conj (k (Pi.single j (1 : ℂ))) := by
  simp_rw [dual_expansion k (v _),map_sum,map_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have he := congrArg h (coord hv j)
  simp only [map_sum,map_smul,smul_eq_mul] at he
  rw [← he, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  ring

lemma balanced (hv : Parseval v) (hw : Parseval w) : Balanced v w :=
  fun h k => (evaluation hv h k).trans (evaluation hw h k).symm

end Effects
end Ququart
#print axioms Ququart.Effects.factor
#print axioms Ququart.Effects.trace_zero_col
#print axioms Ququart.Effects.columns
#print axioms Ququart.Effects.spans
#print axioms Ququart.Effects.balanced
namespace Ququart
open Matrix Submodule
open scoped Classical ComplexOrder

lemma message_exists {p q : Fin 4 → Ray} (ht : Transversal p q)
    (ρ : Operator) (hρ : ρ.trace = 1) (L R : Fin 4 → Prop)
    (hl : ∀ i, ¬ L i → ρ.mulVecLin (p i) = 0)
    (hr : ∀ i, ¬ R i → ρ.mulVecLin (q i) = 0) : ∃ i, L i ∧ R i := by
  by_contra! h
  let r (i : Fin 4) : Bool := decide (L i)
  have he : span ℂ (Set.range fun i => if r i then q i else p i) ≤
      LinearMap.ker ρ.mulVecLin := by
    apply span_le.mpr
    rintro _ ⟨i,rfl⟩
    apply LinearMap.mem_ker.mpr
    by_cases hi : L i
    · simpa [r,hi] using hr i (h i hi)
    · simpa [r,hi] using hl i hi
  rw [ht r] at he
  have hz : ρ = 0 := by
    ext i j
    have hh := LinearMap.mem_ker.mp (he (show Pi.single j (1 : ℂ) ∈ ⊤ from trivial))
    simpa [Matrix.mulVecLin_apply,Matrix.mulVec_single_one] using congrFun hh i
  simp [hz] at hρ

/-- Any two ququart POVMs admit four fixed response pairs. Every density
matrix has a pair for which neither response has probability zero. -/
theorem four_responses {B : Type*} [Fintype B] (M : Fin 2 → B → Operator)
    (hM : ∀ y b, (M y b).PosSemidef) (hs : ∀ y, ∑ b, M y b = 1) :
    ∃ g : Fin 4 → Fin 2 → B, ∀ ρ : Operator, ρ.PosSemidef → ρ.trace = 1 →
      ∃ i, ∀ y, (ρ * M y (g i y)).trace ≠ 0 := by
  choose D hD using fun y b => Effects.factor (hM y b)
  let a (y : Fin 2) (t : B × Fin 4) := (D y t.1).col t.2
  have hp (y : Fin 2) : Effects.Parseval (a y) := Effects.columns (hs y) (hD y)
  obtain ⟨p,q,hp',hq',ht⟩ := balanced_transversal (Effects.spans (hp 0))
    (Effects.spans (hp 1)) (Effects.balanced (hp 0) (hp 1))
  choose u hu using hp'
  choose v hv using hq'
  let g (i : Fin 4) : Fin 2 → B := ![(u i).1,(v i).1]
  refine ⟨g,?_⟩
  intro ρ hρ htr
  let W (y : Fin 2) (i : Fin 4) := (ρ * M y (g i y)).trace ≠ 0
  have hleft (i : Fin 4) (h : ¬ W 0 i) : ρ.mulVecLin (p i) = 0 := by
    rw [← hu i]
    exact Effects.trace_zero_col hρ (not_ne_iff.mp h) (hD 0 (u i).1) (u i).2
  have hright (i : Fin 4) (h : ¬ W 1 i) : ρ.mulVecLin (q i) = 0 := by
    rw [← hv i]
    exact Effects.trace_zero_col hρ (not_ne_iff.mp h) (hD 1 (v i).1) (v i).2
  obtain ⟨i,hi,hj⟩ := message_exists ht ρ htr (W 0) (W 1) hleft hright
  refine ⟨i,?_⟩
  intro y
  fin_cases y
  · exact hi
  · exact hj

/-- A perfect quantum strategy with two settings in dimension four induces
a deterministic classical strategy with four messages, for any promise. -/
theorem classical_of_perfect {X B : Type*} [Fintype B]
    (P : X → Fin 2 → Prop) (win : X → Fin 2 → B → Prop)
    (ρ : X → Operator) (M : Fin 2 → B → Operator)
    (hρ : ∀ x, (ρ x).PosSemidef) (htr : ∀ x, (ρ x).trace = 1)
    (hM : ∀ y b, (M y b).PosSemidef) (hs : ∀ y, ∑ b, M y b = 1)
    (hperfect : ∀ x y b, P x y → ¬ win x y b → (ρ x * M y b).trace = 0) :
    ∃ (f : X → Fin 4) (g : Fin 4 → Fin 2 → B), ∀ x y, P x y → win x y (g (f x) y) := by
  obtain ⟨g,hg⟩ := four_responses M hM hs
  choose f hf using fun x => hg (ρ x) (hρ x) (htr x)
  refine ⟨f,g,?_⟩
  intro x y hP
  by_contra hlose
  exact hf x y (hperfect x y _ hP hlose)

end Ququart
#print axioms Ququart.message_exists
#print axioms Ququart.four_responses
#print axioms Ququart.classical_of_perfect
