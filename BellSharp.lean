import Mathlib

/-!
# Sharpness of the quantum Bell locality setting bound

Theorem: BellSharp.sharp
Problem: https://lefttosolve.com/physics/p/sharp-quantum-bell-setting-bound

The families of inequalities are based on Zambrini Cruzeiro and Gisin,
arXiv:2611.37893v1, sections 7–10. Both restrict to a four-bit inequality
with a rational qubit violation. A single mixture with tight deterministic
strategies has local extensions after deleting any one Bob setting.
-/

/-! ## Mixing -/

/- A common quantum perturbation can be made local on every deletion.
The ambient space can include a leading coordinate for normalization. -/

noncomputable section
namespace BellSharp
open Finset

variable {E V Z : Type} [AddCommGroup E] [Module ℝ E] [Fintype V] [Fintype Z]

theorem signed_weights (v : V → E) (q : E)
    (h : ∀ F : E →ₗ[ℝ] ℝ, (∀ i, F (v i) = 0) → F q = 0) :
    ∃ c : V → ℝ, ∑ i, c i • v i = q := by
  apply (Submodule.mem_span_range_iff_exists_fun ℝ).mp
  by_contra hn
  obtain ⟨F, hF, hz⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  apply hF
  apply h F
  intro i
  have hv : F (v i) ∈ (Submodule.span ℝ (Set.range v)).map F :=
    Submodule.mem_map_of_mem (Submodule.subset_span (Set.mem_range_self i))
  rwa [hz, Submodule.mem_bot] at hv

/-- All signed decompositions use the same dilution. The coefficients added to
the signed part are constant across vertices and across omitted settings. -/
theorem dilute [Nonempty V] (c : Z → V → ℝ) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ (Fintype.card V : ℝ) * α + ε = 1 ∧
      ∀ z i, 0 ≤ α + ε * c z i := by
  let L : ℝ := 1 + ∑ z, ∑ i, |c z i|
  have hL : 0 < L := by unfold L; positivity
  let D := (Fintype.card V : ℝ) * L + 1
  have hD : 0 < D := by unfold D; positivity
  refine ⟨L/D,1/D, by positivity, by positivity, ?_, ?_⟩
  · rw [← mul_div_assoc, ← add_div, div_self hD.ne']
  · intro z i
    have h₁ : |c z i| ≤ ∑ j, |c z j| :=
      single_le_sum (f := fun j => |c z j|) (fun _ _ => abs_nonneg _) (mem_univ i)
    have h₂ : (∑ j, |c z j|) ≤ ∑ y, ∑ j, |c y j| :=
      single_le_sum (f := fun y => ∑ j, |c y j|) (fun _ _ => by positivity) (mem_univ z)
    have hl : 0 ≤ L + c z i := by unfold L; linarith [neg_le_abs (c z i)]
    rw [div_mul_eq_mul_div, one_mul, ← add_div]
    exact div_nonneg hl hD.le

theorem simultaneous_mix [Nonempty V] (v : V → E) (q : E) (D : Z → E →ₗ[ℝ] E)
    (h : ∀ z (F : E →ₗ[ℝ] ℝ), (∀ i, F (D z (v i)) = 0) → F (D z q) = 0) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ (Fintype.card V : ℝ) * α + ε = 1 ∧
      ∀ z, ∃ w : V → ℝ, (∀ i, 0 ≤ w i) ∧
        D z ((∑ i, α • v i) + ε • q) = ∑ i, w i • D z (v i) := by
  choose c hc using fun z => signed_weights (fun i => D z (v i)) (D z q) (h z)
  obtain ⟨α,ε,ha,he,hs,hw⟩ := dilute c
  refine ⟨α,ε,ha,he,hs,fun z => ⟨fun i => α + ε * c z i,hw z,?_⟩⟩
  rw [map_add, map_sum, map_smul, ← hc z, Finset.smul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [map_smul, add_smul, mul_smul]

end BellSharp
end

/-! ## Saturation -/

/- A deletion annihilator can be tested by flipping one indifferent bit.
This statement is independent of the number of outcomes and the geometry
of either family of tight inequalities. -/
noncomputable section
namespace BellSharp
open Finset

variable {X A Y : Type} [Fintype X] [Fintype Y]

/-- A constant and one term for each of Alice's settings. -/
def AdditiveOnStrings (f : (X → A) → ℝ) : Prop :=
  ∃ (c : ℝ) (u : X → A → ℝ), ∀ a, f a = c + ∑ x, u x (a x)

def evalBits (h : (X → A) → ℝ) (t : Y → (X → A) → ℝ)
    (a : X → A) (b : Y → Bool) : ℝ :=
  h a + ∑ y, if b y then t y a else 0

def Saturates (l : Y → (X → A) → ℝ) (a : X → A) (b : Y → Bool) : Prop :=
  ∀ y, (if b y then l y a else 0) = min 0 (l y a)

def minimizing (l : Y → (X → A) → ℝ) (a : X → A) (y : Y) : Bool :=
  decide (l y a < 0)

omit [Fintype X] [Fintype Y] in
lemma minimizes (l : Y → (X → A) → ℝ) (a : X → A) :
    Saturates l a (minimizing l a) := by
  intro y
  by_cases h : l y a < 0
  · simp [minimizing,h,min_eq_right h.le]
  · simp [minimizing,h,min_eq_left (le_of_not_gt h)]

omit [Fintype X] in
lemma bit_lower (l : Y → (X → A) → ℝ) (g : (X → A) → ℝ)
    (hg : ∀ a, g a + ∑ y, min 0 (l y a) = 0) (a : X → A) (b : Y → Bool) :
    0 ≤ evalBits g l a b := by
  unfold evalBits
  conv_lhs => rw [← hg a]
  apply add_le_add_right
  exact sum_le_sum fun y _ => by split <;> simp

omit [Fintype X] in
lemma bit_tight (l : Y → (X → A) → ℝ) (g : (X → A) → ℝ)
    (hg : ∀ a, g a + ∑ y, min 0 (l y a) = 0) (a : X → A) (b : Y → Bool)
    (hb : Saturates l a b) : evalBits g l a b = 0 := by
  unfold evalBits
  rw [sum_congr rfl (fun y _ => hb y)]
  exact hg a

omit [Fintype X] in
lemma indifferent (l : Y → (X → A) → ℝ)
    (h : (X → A) → ℝ) (t : Y → (X → A) → ℝ)
    (kill : ∀ a b, Saturates l a b → evalBits h t a b = 0)
    (y : Y) (a : X → A) (hy : l y a = 0) : t y a = 0 := by
  classical
  let b := minimizing l a
  let b' := Function.update b y true
  have hb : Saturates l a b := minimizes l a
  have hb' : Saturates l a b' := by
    intro w
    by_cases hw : w = y
    · subst w; simp [hy]
    · simpa only [b',Function.update_of_ne hw] using hb w
  have he : evalBits h t a b' = evalBits h t a b + t y a := by
    unfold evalBits
    have hs : (∑ i : Y, if i = y then t i a else 0) = t y a := by simp
    rw [add_assoc, ← hs, ← sum_add_distrib]
    apply congrArg (h a + ·)
    refine sum_congr rfl fun w _ => ?_
    by_cases hw : w = y
    · subst w; simp [b',b,minimizing,hy]
    · simp [b',hw]
  rw [kill a b' hb',kill a b hb,zero_add] at he
  exact he.symm

/-- Two concrete obligations for the setting family. First the zeros of
each coefficient determine that coefficient up to scale. Second the minima
have just the constant relation modulo additive functions. -/
structure Rigidity (l : Y → (X → A) → ℝ) : Prop where
  zeros : ∀ y (f : (X → A) → ℝ), AdditiveOnStrings f →
    (∀ a, l y a = 0 → f a = 0) → ∃ c : ℝ, ∀ a, f a = c * l y a
  relation : ∀ c : Y → ℝ, AdditiveOnStrings (fun a => ∑ y, c y * min 0 (l y a)) →
    ∀ y z, c y = c z

lemma deletion_zero (l : Y → (X → A) → ℝ) (rig : Rigidity l)
    (h : (X → A) → ℝ) (t : Y → (X → A) → ℝ)
    (hh : AdditiveOnStrings h) (ht : ∀ y, AdditiveOnStrings (t y))
    (z : Y) (hz : ∀ a, t z a = 0)
    (kill : ∀ a b, Saturates l a b → evalBits h t a b = 0) :
    ∀ a b, evalBits h t a b = 0 := by
  classical
  have coeff (y : Y) : ∃ c : ℝ, (y = z → c = 0) ∧ ∀ a, t y a = c * l y a := by
    by_cases hy : y = z
    · subst y
      exact ⟨0,fun _ => rfl,fun a => by simp [hz]⟩
    obtain ⟨c,hc⟩ := rig.zeros y (t y) (ht y) (indifferent l h t kill y)
    exact ⟨c,fun e => (hy e).elim,hc⟩
  choose c hc he using coeff
  have eq (a : X → A) : h a + ∑ y, c y * min 0 (l y a) = 0 := by
    conv_rhs => rw [← kill a (minimizing l a) (minimizes l a)]
    unfold evalBits
    congr 1
    refine sum_congr rfl fun y _ => ?_
    rw [← minimizes l a y, he y]
    split <;> simp
  have add : AdditiveOnStrings (fun a => ∑ y, c y * min 0 (l y a)) := by
    obtain ⟨r,u,hu⟩ := hh
    refine ⟨-r,fun x i => -u x i,fun a => ?_⟩
    rw [sum_neg_distrib]
    linarith only [eq a,hu a]
  have zero (y) : c y = 0 := (rig.relation c add y z).trans (hc z rfl)
  intro a b
  have h0 := eq a
  simp [zero] at h0
  simp [evalBits,h0,he,zero]

end BellSharp
end

/-! ## Cells -/

/- Inequalities associated to a partition into coordinate cells. -/
noncomputable section
namespace BellSharp
open Finset

variable {X A Y : Type} [Fintype X] [DecidableEq X] [DecidableEq A]

omit [DecidableEq A] in
lemma change_term (u : X → A → ℝ) (a : X → A) (x : X) (v : A) :
    (∑ i, u i (Function.update a x v i)) - ∑ i, u i (a i) = u x v - u x (a x) := by
  rw [← sum_sub_distrib, sum_eq_single x]
  · simp
  · intro i _ hi
    simp [hi]
  · simp

namespace Cells

def Fits (p : X → A) (s : Finset X) (a : X → A) : Prop :=
  ∀ x, x ∉ s → a x = p x

def miss (p : X → A) (s : Finset X) (x : X) (v : A) : ℝ :=
  if x ∈ s ∨ v = p x then 0 else 1

def score (p : X → A) (s : Finset X) (a : X → A) : ℝ :=
  -1 + ∑ x, miss p s x (a x)

lemma additive (p : X → A) (s : Finset X) : AdditiveOnStrings (score p s) :=
  ⟨-1,miss p s,fun _ => rfl⟩

lemma centered (p : X → A) (s : Finset X) (a : X → A) (ha : Fits p s a) :
    score p s a = -1 := by
  unfold score
  have h (x : X) : miss p s x (a x) = 0 := by
    by_cases hx : x ∈ s
    · simp [miss,hx]
    · simp [miss,ha x hx]
  simp [h]

lemma outside (p : X → A) (s : Finset X) (a : X → A) (ha : ¬ Fits p s a) :
    0 ≤ score p s a := by
  unfold Fits at ha
  push Not at ha
  obtain ⟨x,hx,hv⟩ := ha
  have h : miss p s x (a x) ≤ ∑ i, miss p s i (a i) :=
    single_le_sum (f := fun i => miss p s i (a i))
      (fun _ _ => by unfold miss; split <;> norm_num) (mem_univ x)
  rw [show miss p s x (a x) = 1 by simp [miss,hx,hv]] at h
  unfold score
  linarith

lemma score_update (p : X → A) (s : Finset X) (a : X → A) (x : X) (v : A) :
    score p s (Function.update a x v) - score p s a =
      miss p s x v - miss p s x (a x) := by
  unfold score
  rw [add_sub_add_left_eq_sub, change_term]

lemma one_wrong (p : X → A) (s : Finset X) (x : X) (v : A) (hx : x ∉ s) (hv : v ≠ p x) :
    score p s (Function.update p x v) = 0 := by
  have h := score_update p s p x v
  rw [centered p s p (fun _ _ => rfl)] at h
  simp [miss,hx,hv] at h
  linarith

lemma zeros [Nontrivial A] (p : X → A) (s : Finset X) (fixed : ∃ j, j ∉ s)
    (f : (X → A) → ℝ) (hf : AdditiveOnStrings f)
    (hz : ∀ a, score p s a = 0 → f a = 0) : ∃ c : ℝ, ∀ a, f a = c * score p s a := by
  obtain ⟨d,u,hu⟩ := hf
  have diff (a : X → A) (x : X) (v : A) :
      f (Function.update a x v) - f a = u x v - u x (a x) := by
    rw [hu,hu,add_sub_add_left_eq_sub,change_term]
  have delta (x : X) (v : A) : u x v - u x (p x) = -f p * miss p s x v := by
    by_cases hx : x ∈ s
    · obtain ⟨j,hj⟩ := fixed
      obtain ⟨w,hw⟩ := exists_ne (p j)
      let b := Function.update p j w
      have hb : score p s b = 0 := one_wrong p s j w hj hw
      have hb' : score p s (Function.update b x v) = 0 := by
        simpa [hb,miss,hx] using score_update p s b x v
      have h := diff b x v
      rw [hz _ hb', hz _ hb] at h
      have hne : x ≠ j := by rintro rfl; contradiction
      simpa [miss,hx,b,hne] using h.symm
    · by_cases hv : v = p x
      · simp [miss,hv]
      · have h := diff p x v
        rw [hz _ (one_wrong p s x v hx hv)] at h
        simpa [miss,hx,hv] using h.symm
  refine ⟨-f p, fun a => ?_⟩
  have h := sum_congr (s₁ := univ) rfl (fun x _ => delta x (a x))
  rw [sum_sub_distrib,← mul_sum] at h
  unfold score
  rw [mul_add, h.symm, hu a, hu p]
  ring


variable [Fintype Y]

structure Partition (p : Y → X → A) (s : Y → Finset X) : Prop where
  cover : ∀ a, ∃! y, Fits (p y) (s y) a
  fixed : ∀ y, ∃ j, j ∉ s y
  free : ∀ x, ∃ y, x ∈ s y

variable {p : Y → X → A} {s : Y → Finset X}

lemma weighted (P : Partition p s) (c : Y → ℝ) (a : X → A) (y : Y)
    (hy : Fits (p y) (s y) a) :
    ∑ i, c i * min 0 (score (p i) (s i) a) = -c y := by
  rw [sum_eq_single y]
  · rw [centered _ _ _ hy, min_eq_right (by norm_num : (-1 : ℝ) ≤ 0)]
    ring
  · intro j _ hj
    have h : ¬Fits (p j) (s j) a := fun hj' => hj ((P.cover a).unique hj' hy)
    rw [min_eq_left (outside _ _ _ h), mul_zero]
  · simp

lemma balance (P : Partition p s) (a : X → A) :
    1 + ∑ y, min 0 (score (p y) (s y) a) = 0 := by
  obtain ⟨y,hy,_⟩ := P.cover a
  have h := weighted P (fun _ => 1) a y hy
  simp only [one_mul] at h
  rw [h,add_neg_cancel]

lemma rigidity [Nontrivial A] (P : Partition p s) :
    Rigidity (fun y => score (p y) (s y)) := by
  refine ⟨fun y => zeros (p y) (s y) (P.fixed y), ?_⟩
  rintro c ⟨d,u,hu⟩
  have value (a : X → A) (y : Y) (hy : Fits (p y) (s y) a) :
      d + ∑ i, u i (a i) = -c y := (hu a).symm.trans (weighted P c a y hy)
  have constant (x : X) (v w : A) : u x v = u x w := by
    obtain ⟨y,hx⟩ := P.free x
    have eq (b : A) : u x b = u x (p y x) := by
      have hb : Fits (p y) (s y) (Function.update (p y) x b) := by
        intro j hj
        exact Function.update_of_ne (show j ≠ x by rintro rfl; contradiction) _ _
      have h := change_term u (p y) x b
      linarith only [h, value _ y hb, value (p y) y (fun _ _ => rfl)]
    exact (eq v).trans (eq w).symm
  intro y z
  have he : (∑ i, u i (p y i)) = ∑ i, u i (p z i) :=
    sum_congr rfl fun i _ => constant i _ _
  linarith only [he,value (p y) y (fun _ _ => rfl),value (p z) z (fun _ _ => rfl)]

end Cells
end BellSharp
end

/-! ## Lines -/

noncomputable section
namespace BellSharp.Lines
open Cells Finset
open scoped Classical

variable {X A : Type} [DecidableEq X] [Zero A] [One A]

def mark (i : X) (x : X) : A := if x = i then 1 else 0

def point (σ : Equiv.Perm X) (iv : X × A) : X → A :=
  Function.update (mark iv.1) (σ iv.1) iv.2

abbrev Index (σ : Equiv.Perm X) (A : Type) [Zero A] [One A] :=
  X ⊕ {a : X → A // a ∉ Set.range (point σ)}

def base (σ : Equiv.Perm X) : Index σ A → X → A
  | .inl i => mark i
  | .inr a => a.val

def free (σ : Equiv.Perm X) : Index σ A → Finset X
  | .inl i => {σ i}
  | .inr _ => ∅

variable {σ : Equiv.Perm X}

omit [DecidableEq X] in
lemma moved (hc : ∀ i, σ (σ i) ≠ i) (i : X) : σ i ≠ i := by
  intro hi
  exact hc i (by rw [hi,hi])

lemma fits_point (i : X) (v : A) :
    Fits (mark i) {σ i} (point σ (i,v)) := by
  intro j hj
  simp only [mem_singleton] at hj
  exact Function.update_of_ne hj _ _

lemma eq_point {i : X} {a : X → A} (h : Fits (mark i) {σ i} a) :
    point σ (i,a (σ i)) = a := by
  funext x
  by_cases hx : x = σ i
  · subst x; simp [point]
  · simp [point,hx,h x (by simpa using hx)]

variable [NeZero (1 : A)]

lemma unique_line (hc : ∀ i, σ (σ i) ≠ i) {a : X → A} {i j : X}
    (hi : Fits (mark i) {σ i} a) (hj : Fits (mark j) {σ j} a) : i = j := by
  by_contra h
  have force {r t : X} (hrt : r ≠ t)
      (hr : Fits (mark r) {σ r} a) (ht : Fits (mark t) {σ t} a) : r = σ t := by
    by_contra hn
    have hr' : a r = 1 := by rw [hr r (by simp [Ne.symm (moved hc r)])]; simp [mark]
    have ht' : a r = 0 := by rw [ht r (by simp [hn])]; simp [mark,hrt]
    exact one_ne_zero (hr'.symm.trans ht')
  exact hc i (by rw [← force (Ne.symm h) hj hi, ← force h hi hj])

lemma injective (hc : ∀ i, σ (σ i) ≠ i) :
    Function.Injective (point σ : X × A → X → A) := by
  rintro ⟨i,v⟩ ⟨j,w⟩ he
  have hij := unique_line hc (fits_point (σ := σ) i v) (he.symm ▸ fits_point (σ := σ) j w)
  subst j
  have hw := congrFun he (σ i)
  simp [point] at hw
  rw [hw]

omit [DecidableEq X] [Zero A] [One A] [NeZero (1 : A)] in
lemma singleton {a b : X → A} (h : Fits b ∅ a) : a = b :=
  funext (fun x => h x (by simp))

lemma cover (hc : ∀ i, σ (σ i) ≠ i) (a : X → A) :
    ∃! y : Index σ A, Fits (base σ y) (free σ y) a := by
  by_cases ha : a ∈ Set.range (point σ)
  · obtain ⟨⟨i,v⟩,rfl⟩ := ha
    refine ⟨.inl i, fits_point i v, ?_⟩
    rintro (j | b) hj
    · exact congrArg Sum.inl (unique_line hc hj (fits_point i v))
    · exact (b.property ⟨(i,v),singleton hj⟩).elim
  · refine ⟨.inr ⟨a,ha⟩,fun _ _ => rfl,?_⟩
    rintro (j | b) hj
    · exact (ha ⟨(j,a (σ j)),eq_point hj⟩).elim
    · exact congrArg Sum.inr (Subtype.ext (singleton hj).symm)

lemma partition [Nonempty X] (hc : ∀ i, σ (σ i) ≠ i) :
    Partition (base σ : Index σ A → X → A) (free σ) := by
  refine ⟨cover hc,?_,?_⟩
  · rintro (i | b)
    · exact ⟨i,by simp [free,Ne.symm (moved hc i)]⟩
    · exact ⟨Classical.arbitrary X,by simp [free]⟩
  · intro j
    exact ⟨.inl (σ.symm j), by simp [free]⟩

private lemma complement_count {D E : Type} [Fintype D] [Fintype E] (p : E → Prop)
    [Fintype {x // ¬p x}] (e : D ≃ {x // p x}) :
    Fintype.card {x // ¬p x} = Fintype.card E - Fintype.card D := by
  rw [Fintype.card_subtype_compl p, Fintype.card_congr e]

lemma count [Fintype X] [Fintype A] (hc : ∀ i, σ (σ i) ≠ i) :
    Fintype.card (Index σ A) = Fintype.card A ^ Fintype.card X -
      Fintype.card X * (Fintype.card A - 1) := by
  have hi := injective (A := A) hc
  have h := Fintype.card_le_of_injective _ hi
  rw [Fintype.card_prod,Fintype.card_fun] at h
  let e : (X × A) ≃ {a : X → A // a ∈ Set.range (point σ)} := Equiv.ofInjective _ hi
  rw [Fintype.card_sum, complement_count (fun a : X → A => a ∈ Set.range (point σ)) e,
      Fintype.card_prod, Fintype.card_fun,Nat.mul_sub,Nat.mul_one]
  have h₁ : Fintype.card X ≤ Fintype.card X * Fintype.card A :=
    Nat.le_mul_of_pos_right _ Fintype.card_pos
  omega


def cycle (n : ℕ) : Equiv.Perm (Fin (n+3)) := Equiv.addRight 1

lemma cycle_ok (n : ℕ) (i : Fin (n+3)) : cycle n (cycle n i) ≠ i := by
  change i + 1 + 1 ≠ i
  rw [add_assoc]
  intro h
  have he : (1 + 1 : Fin (n+3)) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have := congrArg Fin.val he
  rw [Fin.val_add, Fin.val_one, Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at this
  omega

end BellSharp.Lines
end

/-! ## Grid -/

/- Two Alice settings. Both the exceptional coefficient and the grid
coefficients are differences of two surjective binary functions. -/
noncomputable section
namespace BellSharp.Grid
open Finset
variable {A : Type}

def strip (r c : A → ℝ) (a : Fin 2 → A) : ℝ := c (a 1) - r (a 0)

lemma strip_add (r c : A → ℝ) : AdditiveOnStrings (strip r c) := by
  refine ⟨0, ![fun i => -r i, c],fun a => ?_⟩
  simp [strip,Fin.sum_univ_two,sub_eq_neg_add]

lemma strip_zero (r c : A → ℝ) (hr : ∀ i, r i = 0 ∨ r i = 1)
    (hc : ∀ i, c i = 0 ∨ c i = 1)
    (x₀ x₁ y₀ y₁ : A) (hx₀ : r x₀ = 0) (hx₁ : r x₁ = 1)
    (hy₀ : c y₀ = 0) (hy₁ : c y₁ = 1)
    (f : (Fin 2 → A) → ℝ) (hf : AdditiveOnStrings f)
    (hz : ∀ a, strip r c a = 0 → f a = 0) :
    ∃ k : ℝ, ∀ a, f a = k * strip r c a := by
  obtain ⟨b,u,hu⟩ := hf
  have eq (x y : A) (h : r x = c y) : b + (u 0 x + u 1 y) = 0 := by
    have e := hz ![x,y] (by simp [strip,h])
    rw [hu,Fin.sum_univ_two] at e
    exact e
  have h₀ := eq x₀ y₀ (hx₀.trans hy₀.symm)
  have h₁ := eq x₁ y₁ (hx₁.trans hy₁.symm)
  refine ⟨u 0 x₀ - u 0 x₁, fun a => ?_⟩
  rw [hu,Fin.sum_univ_two,strip]
  rcases hr (a 0) with h | h <;> rcases hc (a 1) with g | g <;> rw [g,h]
  · linarith only [eq _ _ (h.trans g.symm)]
  · linarith only [eq _ _ (h.trans hy₀.symm),eq _ _ (hx₁.trans g.symm),h₀]
  · linarith only [eq _ _ (h.trans hy₁.symm),eq _ _ (hx₀.trans g.symm),h₁]
  · linarith only [eq _ _ (h.trans g.symm)]

variable [DecidableEq A] [Zero A]

abbrev NZ (A : Type) [Zero A] := {a : A // a ≠ 0}
abbrev Index (A : Type) [Zero A] := Option (NZ A × NZ A)

def row : Index A → A → ℝ
  | none => fun x => if x = 0 then 1 else 0
  | some ij => fun x => if x = ij.1.val then 1 else 0

def col : Index A → A → ℝ
  | none => fun y => if y = 0 then 0 else 1
  | some ij => fun y => if y = ij.2.val then 1 else 0

def score (i : Index A) := strip (row i) (col i)

lemma zeros [Nontrivial A] (i : Index A) (f : (Fin 2 → A) → ℝ)
    (hf : AdditiveOnStrings f) (hz : ∀ a, score i a = 0 → f a = 0) :
    ∃ k : ℝ, ∀ a, f a = k * score i a := by
  have hr (x : A) : row i x = 0 ∨ row i x = 1 := by cases i <;> simp [row] <;> grind
  have hc (x : A) : col i x = 0 ∨ col i x = 1 := by cases i <;> simp [col] <;> grind
  obtain ⟨v,hv⟩ := exists_ne (0 : A)
  rcases i with _ | ⟨x,y⟩
  · exact strip_zero _ _ hr hc v 0 0 v (by simp [row,hv]) (by simp [row])
      (by simp [col]) (by simp [col,hv]) f hf hz
  · exact strip_zero _ _ hr hc 0 x.val 0 y.val (by simp [row,Ne.symm x.property])
      (by simp [row]) (by simp [col,Ne.symm y.property]) (by simp [col]) f hf hz


variable [Fintype A]

def weighted (w : Index A → ℝ) (x y : A) :=
  ∑ z, w z * min 0 (score z ![x,y])

lemma at_zero (w : Index A → ℝ) (y : A) :
    weighted w 0 y = if y = 0 then -w none else 0 := by
  unfold weighted
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h (i j : NZ A) : min 0 (score (some (i,j)) ![0,y]) = 0 := by
    simp [score,strip,row,col,Ne.symm i.property]
    split <;> norm_num
  simp only [h, mul_zero, sum_const_zero, add_zero]
  by_cases hy : y = 0 <;> simp [score,strip,row,col,hy]

lemma at_row (w : Index A → ℝ) (i : NZ A) (y : A) :
    weighted w i.val y =
      (∑ j : NZ A, if y = j.val then w (some (i,j)) else 0) -
        ∑ j : NZ A, w (some (i,j)) := by
  unfold weighted
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  have h : min 0 (score none ![i.val,y]) = 0 := by
    simp [score,strip,row,col,i.property]
    split <;> norm_num
  rw [h,mul_zero,zero_add,sum_eq_single i]
  · rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    by_cases hy : y = j.val <;> simp [score,strip,row,col,hy]
  · intro k _ hk
    refine sum_eq_zero fun j _ => ?_
    have hne : i.val ≠ k.val := fun e => hk (Subtype.ext e.symm)
    simp [score,strip,row,col,hne]
    split <;> norm_num
  · simp

lemma indicator_sum (w : NZ A → ℝ) (j : NZ A) :
    (∑ k : NZ A, if j.val = k.val then w k else 0) = w j := by
  rw [sum_eq_single j]
  · simp
  · intro k _ h
    exact if_neg (fun e => h (Subtype.ext e.symm))
  · simp

lemma rigidity [Nontrivial A] : Rigidity (score (A := A)) := by
  refine ⟨zeros,?_⟩
  rintro w ⟨d,u,hu⟩
  have eq (x y : A) : weighted w x y = d + (u 0 x + u 1 y) := by
    simpa [weighted,Fin.sum_univ_two] using hu ![x,y]
  have agree (z : Index A) : w z = w none := by
    rcases z with _ | ⟨i,j⟩
    · rfl
    have mix : weighted w i.val j.val - weighted w i.val 0 =
        weighted w 0 j.val - weighted w 0 0 := by
      simp only [eq]
      ring
    rw [at_zero,at_zero,at_row,at_row,indicator_sum (fun k => w (some (i,k))) j] at mix
    have h (k : NZ A) : (0 : A) ≠ k.val := Ne.symm k.property
    simp [h,j.property] at mix
    linarith
  exact fun y z => (agree y).trans (agree z).symm


def offset (a : Fin 2 → A) : ℝ :=
  (if a 0 = 0 then 1 else Fintype.card (NZ A) : ℝ) - (if a 1 = 0 then 0 else 1)

lemma offset_add : AdditiveOnStrings (offset (A := A)) := by
  refine ⟨0, ![fun x => if x = 0 then 1 else (Fintype.card (NZ A) : ℝ),
    fun y => -(if y = 0 then (0 : ℝ) else 1)], fun a => ?_⟩
  simp [offset,Fin.sum_univ_two,sub_eq_add_neg]

lemma balance (a : Fin 2 → A) : offset a + ∑ z, min 0 (score z a) = 0 := by
  have ha : ![a 0, a 1] = a := by funext i; fin_cases i <;> rfl
  have hw : (∑ z, min 0 (score z a)) = weighted (fun _ => 1) (a 0) (a 1) := by
    simp [weighted,ha]
  rw [hw]
  by_cases hx : a 0 = 0
  · rw [hx, at_zero]
    by_cases hy : a 1 = 0 <;> simp [offset,hx,hy]
  · have h := at_row (fun _ => 1) (⟨a 0,hx⟩ : NZ A) (a 1)
    rw [h]
    by_cases hy : a 1 = 0
    · have hne (j : NZ A) : a 1 ≠ j.val := by rw [hy]; exact Ne.symm j.property
      simp only [if_neg (hne _)]
      simp [offset,hx,hy]
    · have e := indicator_sum (fun _ => 1) (⟨a 1,hy⟩ : NZ A)
      rw [e]
      simp [offset,hx,hy]

lemma count : Fintype.card (Index A) = Fintype.card A ^ 2 - 2 * (Fintype.card A - 1) := by
  have h : Fintype.card (NZ A) = Fintype.card A - 1 := by
    rw [Fintype.card_subtype_compl (fun x : A => x = 0)]
    simp
  rw [Fintype.card_option,Fintype.card_prod,h]
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero (Fintype.card_pos (α := A)).ne'
  rw [hk,Nat.succ_sub_one]
  rw [show (k+1)^2 = k*k + 1 + 2*k by ring, Nat.add_sub_cancel]

end BellSharp.Grid
end

/-! ## Wires -/

/- How to wire a binary two-setting experiment into a larger one. -/
noncomputable section
namespace BellSharp

inductive Wire where
  | fixed (v : Bool)
  | first
  | second
  deriving DecidableEq, Fintype

def Wire.read (r c : Bool) : Wire → Bool
  | .fixed v => v
  | .first => r
  | .second => c

def answer {A : Type} [Zero A] [One A] (r c : Bool) (w : Wire) : A :=
  if Wire.read r c w then 1 else 0

def bit (b : Bool) : ℝ := if b then 1 else 0

def chsh (r c s t : Bool) : ℝ :=
  1 - bit r + bit s * (bit r + bit c - 1) + bit t * (bit r - bit c)

structure Test (X A Y : Type) [Fintype X] [Fintype Y] [Zero A] [One A] where
  g : (X → A) → ℝ
  l : Y → (X → A) → ℝ
  add_g : AdditiveOnStrings g
  add_l : ∀ y, AdditiveOnStrings (l y)
  balance : ∀ a, g a + ∑ y, min 0 (l y a) = 0
  rigid : Rigidity l
  alice : X → Wire
  bob : Y → Wire
  recover : ∀ r c s t : Bool,
    evalBits g l (answer r c ∘ alice) (Wire.read s t ∘ bob) = chsh r c s t

end BellSharp
end

/-! ## LineTest -/

noncomputable section
namespace BellSharp.Lines
open Cells Finset
open scoped Classical

variable {X A : Type} [DecidableEq X] [DecidableEq A] [Zero A] [One A] [NeZero (1 : A)]
variable {σ : Equiv.Perm X}

omit [DecidableEq A] in
lemma off_lines (hc : ∀ i, σ (σ i) ≠ i) :
    (fun _ : X => (0 : A)) ∉ Set.range (point σ) := by
  rintro ⟨⟨j,v⟩,h⟩
  have he := congrFun h j
  simp [point,mark,Ne.symm (moved hc j)] at he

def alice (σ : Equiv.Perm X) (i x : X) : Wire :=
  if x = i then .first else if x = σ i then .second else .fixed false

variable [Fintype X]

def bob (σ : Equiv.Perm X) (i : X) : Index σ A → Wire
  | .inl j => if j = i then .fixed true else if j = σ i then .second else .fixed false
  | .inr a => if a.val = (fun _ => 0) then .first else .fixed false

omit [NeZero (1 : A)] in
lemma reduce_score (i : X) (hi : σ i ≠ i) (p : X → A) (s : Finset X)
    (hp : ∀ x, x ≠ i → x ≠ σ i → p x = 0) (r c : Bool) :
    score p s (answer r c ∘ alice σ i) =
      -1 + (miss p s i (if r then 1 else 0) + miss p s (σ i) (if c then 1 else 0)) := by
  unfold score
  rw [← sum_subset (subset_univ ({i,σ i} : Finset X))]
  · rw [sum_pair (Ne.symm hi)]
    simp [answer,alice,Wire.read,hi]
  · intro j _ hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    simp [answer,alice,hj.1,hj.2,Wire.read,miss,hp j hj.1 hj.2]

variable [Fintype A]

lemma recover (hc : ∀ i, σ (σ i) ≠ i) (i : X) (r c s t : Bool) :
    evalBits (fun _ => 1) (fun y : Index σ A => score (base σ y) (free σ y))
      (answer r c ∘ alice σ i) (Wire.read s t ∘ bob σ i) = chsh r c s t := by
  let a := (answer r c ∘ alice σ i : X → A)
  let w : Index σ A → ℝ := fun y =>
    if Wire.read s t (bob σ i y) then score (base σ y) (free σ y) a else 0
  let z : {a : X → A // a ∉ Set.range (point σ)} := ⟨fun _ => 0,off_lines hc⟩
  have hi := moved hc i
  have left : (∑ j, w (.inl j)) = w (.inl i) + w (.inl (σ i)) := by
    rw [← sum_subset (subset_univ ({i,σ i} : Finset X)),sum_pair (Ne.symm hi)]
    intro j _ hj
    simp only [mem_insert,mem_singleton,not_or] at hj
    simp [w,bob,hj.1,hj.2,Wire.read]
  have right : (∑ b, w (.inr b)) = w (.inr z) := by
    rw [sum_eq_single z]
    · intro b _ hb
      have h : b.val ≠ (fun _ => 0) := fun he => hb (Subtype.ext he)
      simp [w,bob,h,Wire.read]
    · simp
  have h₀ : score (fun _ => 0) ∅ a = bit r + bit c - 1 := by
    unfold a
    rw [reduce_score i hi _ _ (by intros; rfl)]
    cases r <;> cases c <;> norm_num [miss,bit]
  have h₁ : score (mark i) {σ i} a = -bit r := by
    unfold a
    rw [reduce_score i hi _ _ (fun x hx _ => by simp [mark,hx])]
    cases r <;> norm_num [miss,bit,mark,Ne.symm hi]
  have h₂ : score (mark (σ i)) {σ (σ i)} a = bit r - bit c := by
    unfold a
    rw [reduce_score i hi _ _ (fun x _ hx => by simp [mark,hx])]
    cases r <;> cases c <;>
      norm_num [miss,bit,mark,Ne.symm hi,Ne.symm (hc i),Ne.symm (moved hc (σ i))]
  change 1 + ∑ y, w y = _
  rw [Fintype.sum_sum_type,left,right]
  cases s <;> cases t <;>
    simp [w,bob,hi,Wire.read,base,free,z,h₀,h₁,h₂,chsh,bit] <;> ring

def test [Nontrivial A] (hc : ∀ i, σ (σ i) ≠ i) (i : X) : Test X A (Index σ A) where
  g := fun _ => 1
  l := fun y => score (base σ y) (free σ y)
  add_g := ⟨1,fun _ _ => 0,by simp⟩
  add_l := fun _ => additive _ _
  balance := by
    let : Nonempty X := ⟨i⟩
    exact balance (partition hc)
  rigid := by
    let : Nonempty X := ⟨i⟩
    exact rigidity (partition hc)
  alice := alice σ i
  bob := bob σ i
  recover := recover hc i

end BellSharp.Lines
end

/-! ## GridTest -/

noncomputable section
namespace BellSharp.Grid
open Finset
variable {A : Type} [DecidableEq A] [Zero A] [One A] [NeZero (1 : A)] [Fintype A]

def one : NZ A := ⟨1,one_ne_zero⟩

def alice : Fin 2 → Wire := ![.second,.first]

def bob : Index A → Wire
  | none => .first
  | some (i,j) => if i = one then (if j = one then .second else .fixed true)
                  else .fixed false

def responses (r c : Bool) : Fin 2 → A := answer r c ∘ alice

lemma contribution (r c s t : Bool) :
    (∑ i : NZ A, ∑ j : NZ A,
      if Wire.read s t (bob (some (i,j))) then score (some (i,j)) (responses r c) else 0)
    = bit t * (bit r - bit c) - ((Fintype.card (NZ A) : ℝ) - 1) * bit c := by
  rw [sum_eq_single one]
  · have key (j : NZ A) :
        (if Wire.read s t (bob (some (one,j))) then
            score (some (one,j)) (responses r c) else 0) =
        (if j = one then bit t * (bit r - bit c) + bit c else 0) - bit c := by
      by_cases hj : j = one
      · subst j
        cases r <;> cases c <;> cases t <;>
          norm_num [bob,Wire.read,score,strip,row,col,responses,answer,alice,one,bit]
      · have hv : (1 : A) ≠ j.val := fun h => hj (Subtype.ext h.symm)
        simp only [bob, if_neg hj,Wire.read]
        cases r <;> cases c <;>
          norm_num [score,strip,row,col,responses,answer,alice,Wire.read,one,bit,hv,
            Ne.symm j.property]
    simp_rw [key]
    rw [sum_sub_distrib]
    simp
    ring
  · intro i _ hi
    simp [bob,hi,Wire.read]
  · simp

lemma recover (r c s t : Bool) :
    evalBits (offset (A := A)) score (responses r c) (Wire.read s t ∘ bob) =
      chsh r c s t := by
  unfold evalBits
  rw [Fintype.sum_option,Fintype.sum_prod_type]
  simp only [Function.comp_apply]
  rw [contribution]
  have h : score (none : Index A) (responses r c) = bit r + bit c - 1 := by
    cases r <;> cases c <;>
      norm_num [score,strip,row,col,responses,answer,alice,Wire.read,bit]
  rw [h]
  cases r <;> cases c <;> cases s <;>
    simp [chsh,bob,Wire.read,offset,responses,answer,alice,bit] <;> ring

def test [Nontrivial A] : Test (Fin 2) A (Index A) where
  g := offset
  l := score
  add_g := offset_add
  add_l := fun i => strip_add (row i) (col i)
  balance := balance
  rigid := rigidity
  alice := alice
  bob := bob
  recover := recover

end BellSharp.Grid
end

/-! ## Signed -/

/- The signed four-bit distribution is a device for linear calculations.
Only its two-party marginals are used as probabilities. -/
noncomputable section
namespace BellSharp

abbrev Bits := Bool × Bool × Bool × Bool

def signBit (v : Bool) : ℝ := if v then -1 else 1

def signed (p : Bits) : ℝ :=
  let R := signBit p.1
  let C := signBit p.2.1
  let S := signBit p.2.2.1
  let T := signBit p.2.2.2
  (5 - 3*R*S - 4*C*S - 3*R*T + 4*C*T) / 80

lemma signed_total : ∑ p, signed p = 1 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, signed, signBit]

lemma violation :
    ∑ p : Bits, signed p * chsh p.1 p.2.1 p.2.2.1 p.2.2.2 = -1/5 := by
  norm_num [Fintype.sum_prod_type, Fintype.sum_bool, signed, signBit, chsh, bit]

namespace Test
variable {X A Y : Type} [Fintype X] [Fintype Y] [Zero A] [One A] (T : Test X A Y)

def aStr (p : Bits) : X → A := answer p.1 p.2.1 ∘ T.alice
def bStr (p : Bits) : Y → Bool := Wire.read p.2.2.1 p.2.2.2 ∘ T.bob

lemma negative : ∑ p : Bits, signed p * evalBits T.g T.l (T.aStr p) (T.bStr p) = -1/5 := by
  simp only [aStr,bStr,T.recover]
  exact violation

end Test
end BellSharp
end

/-! ## Coordinates -/

/- Use all pair entries, together with a normalization coordinate. -/
noncomputable section
namespace BellSharp
open Finset

abbrev Table (X A Y : Type) := ℝ × (Y → Bool → X → A → ℝ)

variable {X A Y : Type} [DecidableEq X] [DecidableEq A] [DecidableEq Y]

def vertex (a : X → A) (b : Y → Bool) : Table X A Y :=
  (1, fun y j x i => if b y = j ∧ a x = i then 1 else 0)

def drop (z : Y) : Table X A Y →ₗ[ℝ] Table X A Y where
  toFun p := (p.1,fun y => if y = z then 0 else p.2 y)
  map_add' p q := by
    refine Prod.ext rfl (funext fun y => ?_)
    by_cases h : y = z <;> simp [h]
  map_smul' c p := by
    refine Prod.ext rfl (funext fun y => ?_)
    by_cases h : y = z <;> simp [h]

def atom (y : Y) (j : Bool) (x : X) (i : A) : Table X A Y :=
  (0, fun w k u v => if w = y ∧ j = k ∧ u = x ∧ i = v then 1 else 0)

variable [Fintype X] [Fintype Y]

lemma expand_vertex (a : X → A) (b : Y → Bool) :
    vertex a b = ((1,0) : Table X A Y) + ∑ y, ∑ x, atom y (b y) x (a x) := by
  refine Prod.ext ?_ ?_
  · simp [vertex,Prod.fst_sum,atom]
  · funext w k u v
    simp only [vertex,Prod.snd_add,Prod.snd_sum,zero_add,Finset.sum_apply,atom]
    rw [sum_eq_single w]
    · rw [sum_eq_single u]
      · simp
      · intro x _ hx
        simp [Ne.symm hx]
      · simp
    · intro y _ hy
      simp [Ne.symm hy]
    · simp

lemma expand_dual (L : Table X A Y →ₗ[ℝ] ℝ) (z : Y) :
    ∃ h t, AdditiveOnStrings (X := X) (A := A) h ∧ (∀ y : Y, AdditiveOnStrings (t y)) ∧
      (∀ a, t z a = 0) ∧ ∀ a b, L (drop z (vertex a b)) = evalBits h t a b := by
  let F := L.comp (drop z)
  let d (y : Y) (j : Bool) (x : X) (i : A) := F (atom y j x i)
  let h (a : X → A) := F (1,0) + ∑ y, ∑ x, d y false x (a x)
  let t (y : Y) (a : X → A) := ∑ x, (d y true x (a x) - d y false x (a x))
  refine ⟨h,t,⟨F (1,0),fun x i => ∑ y, d y false x i,fun a => ?_⟩,
    fun y => ⟨0,fun x i => d y true x i - d y false x i,fun a => (zero_add _).symm⟩,?_,?_⟩
  · unfold h
    rw [sum_comm]
  · have zero (j x i) : drop z (atom z j x i : Table X A Y) = 0 := by
      refine Prod.ext rfl (funext fun y => ?_)
      by_cases hy : y = z <;> simp [drop,hy,atom,funext_iff]
    intro a
    simp [t,d,F,zero]
  · intro a b
    change F (vertex a b) = _
    rw [expand_vertex,map_add,map_sum]
    unfold evalBits h
    rw [add_assoc, ← sum_add_distrib]
    apply congrArg (F (1,0) + ·)
    refine sum_congr rfl fun y _ => ?_
    rw [map_sum]
    cases hb : b y <;> simp [t,sum_sub_distrib,d]

end BellSharp
end

/-! ## WeightModel -/

noncomputable section
namespace BellSharp
open Finset
open scoped Classical

variable {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y] [Zero A] [One A]

namespace Test
variable (T : Test X A Y)

abbrev Tight := {ab : (X → A) × (Y → Bool) // Saturates T.l ab.1 ab.2}

def tightV (i : T.Tight) := vertex i.val.1 i.val.2

def signedTable : Table X A Y := ∑ p, signed p • vertex (T.aStr p) (T.bStr p)

lemma perturb :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ (Fintype.card T.Tight : ℝ) * α + ε = 1 ∧
      ∀ z, ∃ w : T.Tight → ℝ, (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧
        drop z ((∑ i, α • T.tightV i) + ε • T.signedTable) =
          ∑ i, w i • drop z (T.tightV i) := by
  let : Nonempty T.Tight := ⟨⟨(fun _ => 0,minimizing T.l (fun _ => 0)),minimizes _ _⟩⟩
  have kill (z : Y) (F : Table X A Y →ₗ[ℝ] ℝ)
      (hk : ∀ i, F (drop z (T.tightV i)) = 0) : F (drop z T.signedTable) = 0 := by
    obtain ⟨h,t,hh,ht,hz,he⟩ := expand_dual F z
    have tight (a b) (ha : Saturates T.l a b) : evalBits h t a b = 0 :=
      (he a b).symm.trans (hk ⟨(a,b),ha⟩)
    have all := deletion_zero T.l T.rigid h t hh ht z hz tight
    simp [signedTable,map_sum,map_smul,he,all]
  obtain ⟨α,ε,ha,he,hs,hw⟩ := simultaneous_mix T.tightV T.signedTable drop kill
  refine ⟨α,ε,ha,he,hs,fun z => ?_⟩
  obtain ⟨w,hn,eq⟩ := hw z
  refine ⟨w,hn,?_,eq⟩
  have h := congrArg Prod.fst eq
  simp [drop,Prod.fst_sum, tightV, vertex, signedTable,signed_total] at h
  linarith

end Test
end BellSharp
end

/-! ## Functional -/

/- Every bit score with additive coefficients is a linear observable
on the table. Read Alice's marginal at a single Bob setting. -/
noncomputable section
namespace BellSharp
open Finset

variable {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq A] [Zero A] [One A]

def entry (y : Y) (j : Bool) (x : X) (i : A) : Table X A Y →ₗ[ℝ] ℝ where
  toFun p := p.2 y j x i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

def slice (y : Y) (j : Bool) (x : X) (u : A → ℝ) : Table X A Y →ₗ[ℝ] ℝ :=
  ∑ i, u i • entry y j x i

omit [Fintype X] [Fintype Y] [Zero A] [One A] in
lemma slice_vertex (a : X → A) (b : Y → Bool) (y : Y) (j : Bool) (x : X) (u : A → ℝ) :
    slice y j x u (vertex a b) = if b y = j then u (a x) else 0 := by
  by_cases h : b y = j <;>
    simp [slice, LinearMap.sum_apply, entry, vertex, h, mul_ite]

omit [Zero A] [One A] in
lemma represent (g : (X → A) → ℝ) (l : Y → (X → A) → ℝ)
    (hg : AdditiveOnStrings g) (hl : ∀ y, AdditiveOnStrings (l y)) (x₀ : X) (y₀ : Y) :
    ∃ F : Table X A Y →ₗ[ℝ] ℝ, ∀ a b, F (vertex a b) = evalBits g l a b := by
  obtain ⟨d,u,hu⟩ := hg
  unfold AdditiveOnStrings at hl
  choose e v hv using hl
  let G : Table X A Y →ₗ[ℝ] ℝ := d • LinearMap.fst ℝ ℝ _ +
    ∑ x, (slice y₀ false x (u x) + slice y₀ true x (u x))
  let L (y : Y) : Table X A Y →ₗ[ℝ] ℝ :=
    slice y true x₀ (fun _ => e y) + ∑ x, slice y true x (v y x)
  refine ⟨G + ∑ y, L y,fun a b => ?_⟩
  have gval : G (vertex a b) = g a := by
    rw [hu]
    cases h : b y₀ <;>
      simp [G, LinearMap.sum_apply, slice_vertex, h, show (vertex a b).1 = 1 from rfl]
  rw [LinearMap.add_apply,gval,LinearMap.sum_apply]
  unfold evalBits
  apply congrArg (g a + ·)
  refine sum_congr rfl fun y _ => ?_
  cases h : b y <;> simp [L,LinearMap.sum_apply,slice_vertex,h,hv]

namespace Test
open scoped Classical
variable [DecidableEq X] [DecidableEq Y]
variable (T : Test X A Y)

lemma separate (x₀ : X) (y₀ : Y) (α ε : ℝ) (he : 0 < ε) :
    ∃ F : Table X A Y →ₗ[ℝ] ℝ, (∀ a b, 0 ≤ F (vertex a b)) ∧
      F ((∑ i, α • T.tightV i) + ε • T.signedTable) < 0 := by
  classical
  obtain ⟨F,hF⟩ := represent T.g T.l T.add_g T.add_l x₀ y₀
  refine ⟨F,fun a b => by rw [hF]; exact bit_lower _ _ T.balance _ _,?_⟩
  have h (i : T.Tight) : F (T.tightV i) = 0 :=
    (hF _ _).trans (bit_tight _ _ T.balance _ _ i.property)
  have hn : F T.signedTable = -1/5 := by
    rw [signedTable,map_sum]
    simp only [map_smul,smul_eq_mul,hF]
    exact T.negative
  simp only [map_add,map_sum,map_smul,h,mul_zero,sum_const_zero,zero_add,hn,smul_eq_mul]
  linarith

end Test
end BellSharp
end

/-! ## Sizes -/

noncomputable section
namespace BellSharp
open scoped Classical

variable {X A Y Z : Type} [Fintype X] [Fintype Y] [Fintype Z] [Zero A] [One A]

def Test.rename (T : Test X A Y) (e : Y ≃ Z) : Test X A Z where
  g := T.g
  l := fun z => T.l (e.symm z)
  add_g := T.add_g
  add_l := fun z => T.add_l (e.symm z)
  balance := by
    intro a
    rw [Equiv.sum_comp e.symm (fun y => min 0 (T.l y a))]
    exact T.balance a
  rigid := by
    refine ⟨fun z => T.rigid.zeros (e.symm z),?_⟩
    intro c hc y z
    have h : AdditiveOnStrings (fun a => ∑ i, c (e i) * min 0 (T.l i a)) := by
      convert hc using 1
      funext a
      simpa using e.sum_comp (fun j => c j * min 0 (T.l (e.symm j) a))
    simpa using T.rigid.relation (c ∘ e) h (e.symm y) (e.symm z)
  alice := T.alice
  bob := T.bob ∘ e.symm
  recover := by
    intro r c s t
    rw [← T.recover r c s t]
    unfold evalBits
    apply congrArg (_ + ·)
    exact e.symm.sum_comp (fun y =>
      if Wire.read s t (T.bob y) then T.l y (answer r c ∘ T.alice) else 0)

def bound (n k : ℕ) := k^n - n*(k-1)

lemma sized [DecidableEq A] [Nontrivial A] [NeZero (1 : A)] [Fintype A]
    (n : ℕ) (hn : 2 ≤ n) :
    Nonempty (Fin (bound n (Fintype.card A))) ∧
    Nonempty (Test (Fin n) A (Fin (bound n (Fintype.card A)))) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [Nat.add_comm 2 m]
  cases m with
  | zero =>
    let e := Fintype.equivFinOfCardEq (Grid.count (A := A))
    exact ⟨⟨e none⟩,⟨Grid.test.rename e⟩⟩
  | succ k =>
    have h : Fintype.card (Lines.Index (Lines.cycle k) A) =
        bound (k+3) (Fintype.card A) := by
      simpa [bound] using Lines.count (A := A) (Lines.cycle_ok k)
    let e := Fintype.equivFinOfCardEq h
    exact ⟨⟨e (.inl 0)⟩,⟨(Lines.test (Lines.cycle_ok k) 0).rename e⟩⟩

end BellSharp
end

/-! ## Binary -/

noncomputable section
namespace BellSharp
open Finset
open scoped Classical

variable {X A Y : Type} [Fintype X] [Fintype A] [Fintype Y]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y]

/-- A single finite hidden variable with deterministic responses on each side.
Full Bob strings suffice because at a deleted setting any extension works. -/
def Local (p : Table X A Y) : Prop :=
  ∃ (I : Type) (_fi : Fintype I) (w : I → ℝ) (a : I → X → A) (b : I → Y → Bool),
    (∀ i, 0 ≤ w i) ∧ (∑ i, w i = 1) ∧ p = ∑ i, w i • vertex (a i) (b i)

variable [Zero A] [One A]

def Test.mix (T : Test X A Y) (α ε : ℝ) : Table X A Y :=
  (∑ i, α • T.tightV i) + ε • T.signedTable

theorem Test.witness (T : Test X A Y) (x₀ : X) (y₀ : Y) :
    ∃ α ε : ℝ, 0 < α ∧ 0 < ε ∧ (Fintype.card T.Tight : ℝ) * α + ε = 1 ∧
      (T.mix α ε).1 = 1 ∧ ¬ Local (T.mix α ε) ∧
      ∀ z, ∃ q : Table X A Y, Local q ∧ drop z (T.mix α ε) = drop z q := by
  obtain ⟨α,ε,ha,he,hs,hw⟩ := T.perturb
  refine ⟨α,ε,ha,he,hs,?_,?_,?_⟩
  · simpa [mix,Prod.fst_sum,tightV,vertex,signedTable,signed_total] using hs
  · obtain ⟨F,hF,hn⟩ := T.separate x₀ y₀ α ε he
    rintro ⟨I,fi,w,a,b,hpos,_,eq⟩
    change F (T.mix α ε) < 0 at hn
    rw [eq,map_sum] at hn
    exact hn.not_ge (sum_nonneg fun i _ => by
      rw [map_smul,smul_eq_mul]
      exact mul_nonneg (hpos i) (hF _ _))
  · intro z
    obtain ⟨w,hpos,h1,h⟩ := hw z
    refine ⟨∑ i, w i • T.tightV i,⟨T.Tight,inferInstance,w,fun i => i.val.1,
      fun i => i.val.2,hpos,h1,rfl⟩,?_⟩
    rw [map_sum]
    simp only [map_smul]
    exact h


theorem binary_witness (n k : ℕ) (hn : 2 ≤ n) :
    ∃ (T : Test (Fin n) (Fin (k+2)) (Fin (bound n (k+2)))) (α ε : ℝ),
      0 < α ∧ 0 < ε ∧ (Fintype.card T.Tight : ℝ) * α + ε = 1 ∧
      (T.mix α ε).1 = 1 ∧ ¬ Local (T.mix α ε) ∧
      ∀ z, ∃ q, Local q ∧ drop z (T.mix α ε) = drop z q := by
  have h := sized (A := Fin (k+2)) n hn
  rw [Fintype.card_fin] at h
  obtain ⟨⟨y⟩,⟨T⟩⟩ := h
  exact ⟨T,T.witness ⟨0,by omega⟩ y⟩

end BellSharp
end

/-! ## Qubit -/

/- Rational projectors for all four possible wirings on each side.
The second Bob observable is (-3 Z + 4 X)/5 for the chosen bit convention. -/
noncomputable section
namespace BellSharp.Qubit
open Matrix
open scoped Matrix ComplexOrder

abbrev M := Matrix (Fin 2) (Fin 2) ℂ

def plus (bob : Bool) : Wire → M
  | .fixed v => if v then 0 else 1
  | .first => if bob then !![1/5,-2/5; -2/5,4/5] else !![1,0; 0,0]
  | .second => if bob then !![1/5,2/5; 2/5,4/5] else !![1/2,1/2; 1/2,1/2]

def effect (bob : Bool) (w : Wire) (b : Bool) : M :=
  if b then 1 - plus bob w else plus bob w

lemma projection (bob : Bool) (w : Wire) :
    (plus bob w)ᴴ = plus bob w ∧ plus bob w * plus bob w = plus bob w := by
  cases w with
  | fixed v => cases v <;> simp [plus]
  | first | second =>
    cases bob <;> constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      norm_num [plus,Matrix.mul_apply,Fin.sum_univ_two]

lemma positive (bob : Bool) (w : Wire) (b : Bool) : (effect bob w b).PosSemidef := by
  obtain ⟨hs,hp⟩ := projection bob w
  have h := Matrix.posSemidef_conjTranspose_mul_self (effect bob w b)
  cases b
  · simpa [effect,hs,hp] using h
  · have eq : (1 - plus bob w)ᴴ * (1 - plus bob w) = 1 - plus bob w := by
      rw [conjTranspose_sub,conjTranspose_one,hs,sub_mul,one_mul,mul_sub,mul_one,hp,
        sub_self,sub_zero]
    simpa only [effect,if_true,eq] using h

lemma complete (bob : Bool) (w : Wire) : ∑ b, effect bob w b = 1 := by
  simp [effect]

def marginal (w v : Wire) (a b : Bool) : ℝ :=
  ∑ p : Bits, if Wire.read p.1 p.2.1 w = a ∧ Wire.read p.2.2.1 p.2.2.2 v = b
    then signed p else 0

def pair (E F : M) : ℂ := (∑ i, ∑ j, E i j * F i j) / 2

lemma wire_cases (w : Wire) :
    w = .fixed false ∨ w = .fixed true ∨ w = .first ∨ w = .second := by
  cases w with
  | fixed v => cases v <;> simp
  | first | second => simp

set_option maxHeartbeats 3200000 in
lemma born (w v : Wire) (a b : Bool) :
    (marginal w v a b : ℂ) = pair (effect false w a) (effect true v b) := by
  rcases wire_cases w with rfl | rfl | rfl | rfl <;>
    rcases wire_cases v with rfl | rfl | rfl | rfl <;>
    cases a <;> cases b <;>
    simp [marginal,Fintype.sum_prod_type,Wire.read,pair,Fin.sum_univ_two,effect,plus,
      Matrix.one_apply] <;> norm_num [signed,signBit]

end BellSharp.Qubit
end

/-! ## Entangled -/

/- A pure state supported on pairs of matching labels. -/
noncomputable section
namespace BellSharp
open Matrix
open scoped Matrix Kronecker ComplexOrder

variable {D : Type} [DecidableEq D] [Fintype D]

def ket (u : D → ℝ) (p : D × D) : ℂ := if p.1 = p.2 then u p.1 else 0

def density (u : D → ℝ) : Matrix (D × D) (D × D) ℂ :=
  vecMulVec (ket u) (star (ket u))

lemma density_psd (u : D → ℝ) : (density u).PosSemidef :=
  posSemidef_vecMulVec_self_star _

lemma density_trace (u : D → ℝ) :
    (density u).trace = ∑ i, (u i : ℂ) * u i := by
  simp [density,trace,Fintype.sum_prod_type,ket,vecMulVec_apply,ite_mul]

lemma density_eval (u : D → ℝ) (M N : Matrix D D ℂ) :
    (density u * (M ⊗ₖ N)).trace =
      ∑ i, ∑ j, (u i : ℂ) * u j * (M j i * N j i) := by
  simp [density,trace,Fintype.sum_prod_type,ket,vecMulVec_apply,Matrix.mul_apply,
    Matrix.kroneckerMap_apply,apply_ite (starRingEnd ℂ),ite_mul,mul_ite,Finset.sum_ite_irrel]

end BellSharp
end

/-! ## Flags -/

noncomputable section
namespace BellSharp
open Matrix
open scoped Matrix Kronecker ComplexOrder

variable {I : Type} [DecidableEq I] [Fintype I]

def amp (α ε : ℝ) : I ⊕ Fin 2 → ℝ
  | .inl _ => Real.sqrt α
  | .inr _ => Real.sqrt (ε/2)

def block (d : I → ℂ) (E : Qubit.M) : Matrix (I ⊕ Fin 2) (I ⊕ Fin 2) ℂ :=
  fromBlocks (diagonal d) 0 0 E

lemma root_mul (a : ℝ) (ha : 0 ≤ a) :
    (Real.sqrt a : ℂ) * Real.sqrt a = (a : ℂ) := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt ha]

lemma amp_trace (α ε : ℝ) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (hs : (Fintype.card I : ℝ) * α + ε = 1) :
    (density (amp (I := I) α ε)).trace = 1 := by
  rw [density_trace,Fintype.sum_sum_type]
  simp only [amp,root_mul _ ha,root_mul _ (show 0 ≤ ε / 2 by positivity)]
  simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Fintype.card_fin]
  have h : (Fintype.card I : ℂ) * α + ε = 1 := by exact_mod_cast hs
  rw [← h]
  push_cast
  ring

lemma blocks_eval (α ε : ℝ) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (d f : I → ℂ) (E F : Qubit.M) :
    (density (amp α ε) * (block d E ⊗ₖ block f F)).trace =
      (∑ i, (α : ℂ) * (d i * f i)) + ε * Qubit.pair E F := by
  rw [density_eval,Fintype.sum_sum_type]
  have hh : 0 ≤ ε / 2 := by positivity
  simp only [Fintype.sum_sum_type,amp,root_mul _ ha, root_mul _ hh]
  simp [block,diagonal_apply,ite_mul,mul_ite]
  unfold Qubit.pair
  simp only [Fin.sum_univ_two]
  ring

end BellSharp
end

/-! ## Effects -/

noncomputable section
namespace BellSharp
open Matrix
open scoped Matrix ComplexOrder

def out {A : Type} [Zero A] [One A] (b : Bool) : A := if b then 1 else 0

def liftEffect {A : Type} [Zero A] [One A] [DecidableEq A] (side : Bool) (w : Wire) (a : A) :=
  ∑ b : Bool, if out b = a then Qubit.effect side w b else 0

variable {A I : Type} [Zero A] [One A] [DecidableEq A] [Fintype A]
  [DecidableEq I] [Fintype I]

lemma lift_total (side : Bool) (w : Wire) :
    ∑ a : A, liftEffect side w a = 1 := by
  unfold liftEffect
  rw [Finset.sum_comm]
  simpa using Qubit.complete side w

omit [Fintype A] in
lemma lift_proj [NeZero (1 : A)] (side : Bool) (w : Wire) (a : A) :
    (liftEffect side w a)ᴴ * liftEffect side w a = liftEffect side w a := by
  obtain ⟨hs,hp⟩ := Qubit.projection side w
  by_cases h : a = 0
  · subst a
    simp [liftEffect,out,Qubit.effect,hs,hp]
  by_cases g : a = 1
  · subst a
    simp [liftEffect,out,Qubit.effect,hs,sub_mul,mul_sub,hp]
  simp [liftEffect,out,Ne.symm h,Ne.symm g]

def detector (f : I → A) (side : Bool) (w : Wire) (a : A) :=
  block (fun i => if f i = a then 1 else 0) (liftEffect side w a)

omit [Fintype A] in
lemma detector_psd [NeZero (1 : A)] (f : I → A) (side : Bool) (w : Wire) (a : A) :
    (detector f side w a).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (detector f side w a)
  let d : I → ℂ := fun i => if f i = a then 1 else 0
  have hd : (diagonal d)ᴴ * diagonal d = diagonal d := by
    ext i j : 1
    by_cases h₁ : i = j <;> simp [d,h₁]
  change ((block d (liftEffect side w a))ᴴ * block d (liftEffect side w a)).PosSemidef at h
  simp only [block,fromBlocks_conjTranspose,conjTranspose_zero,fromBlocks_multiply,
    Matrix.zero_mul,Matrix.mul_zero,add_zero,zero_add,hd,lift_proj] at h
  exact h

omit [Fintype I] in
lemma detector_total (f : I → A) (side : Bool) (w : Wire) :
    ∑ a, detector f side w a = 1 := by
  ext i j : 1
  rw [Matrix.sum_apply]
  cases i <;> cases j
  · simp [detector,block,diagonal_apply,Matrix.one_apply]
  · simp [detector,block]
  · simp [detector,block]
  · simp [detector,block,← Matrix.sum_apply,lift_total,Matrix.one_apply]

end BellSharp
end

/-! ## Born -/

noncomputable section
namespace BellSharp
open Matrix Finset
open scoped Matrix Kronecker ComplexOrder Classical

variable {X A Y B : Type} [DecidableEq A] [DecidableEq B] [Zero A] [One A] [Zero B] [One B]

def pad (p : Table X A Y) (a : A) (b : B) (x : X) (y : Y) :=
  ∑ j : Bool, if out j = b then p.2 y j x a else 0

lemma lift_left (w : Wire) (a : A) (E : Qubit.M) :
    Qubit.pair (liftEffect false w a) E =
      ∑ i : Bool, if out i = a then Qubit.pair (Qubit.effect false w i) E else 0 := by
  unfold liftEffect Qubit.pair
  simp only [Fintype.sum_bool,Matrix.add_apply,add_mul,Finset.sum_add_distrib,add_div]
  by_cases h : out true = a <;> by_cases k : out false = a <;> simp [h,k]

lemma lift_right (v : Wire) (b : B) (E : Qubit.M) :
    Qubit.pair E (liftEffect true v b) =
      ∑ j : Bool, if out j = b then Qubit.pair E (Qubit.effect true v j) else 0 := by
  unfold liftEffect Qubit.pair
  simp only [Fintype.sum_bool,Matrix.add_apply,mul_add,Finset.sum_add_distrib,add_div]
  by_cases h : out true = b <;> by_cases k : out false = b <;> simp [h,k]

variable [Fintype X] [Fintype Y]

lemma signed_entry (T : Test X A Y) (a : A) (x : X) (y : Y) (j : Bool) :
    T.signedTable.2 y j x a =
      ∑ i : Bool, if out i = a then Qubit.marginal (T.alice x) (T.bob y) i j else 0 := by
  have cond (i : Bool) : (if out i = a then Qubit.marginal (T.alice x) (T.bob y) i j else 0) =
      ∑ p : Bits, if out i = a then
        (if Wire.read p.1 p.2.1 (T.alice x) = i ∧ Wire.read p.2.2.1 p.2.2.2 (T.bob y) = j
        then signed p else 0) else 0 := by
    by_cases h : out i = a <;> simp [h,Qubit.marginal]
  simp only [Test.signedTable,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,Pi.smul_apply,
    smul_eq_mul,vertex,cond]
  conv_rhs => rw [Finset.sum_comm]
  refine sum_congr rfl fun p _ => ?_
  rw [sum_eq_single (Wire.read p.1 p.2.1 (T.alice x))]
  · simp [Test.aStr,Test.bStr,answer,out,mul_ite,and_comm,ite_and]
  · intro i _ hi
    simp [Ne.symm hi]
  · simp

lemma signed_born (T : Test X A Y) (a : A) (b : B) (x : X) (y : Y) :
    (pad T.signedTable a b x y : ℂ) =
      Qubit.pair (liftEffect false (T.alice x) a) (liftEffect true (T.bob y) b) := by
  rw [lift_right,pad,Complex.ofReal_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [signed_entry,lift_left]
  simp [apply_ite Complex.ofReal,Qubit.born]


def readPad (a : A) (b : B) (x : X) (y : Y) : Table X A Y →ₗ[ℝ] ℝ where
  toFun p := pad p a b x y
  map_add' p q := by
    simp [pad,ite_add_zero,Finset.sum_add_distrib]
  map_smul' c p := by
    simp [pad,mul_add,mul_ite]

omit [Fintype X] [Fintype Y] [Zero A] [One A] in
lemma pad_vertex (f : X → A) (g : Y → Bool) (a : A) (b : B) (x : X) (y : Y) :
    readPad a b x y (vertex f g) =
      (if f x = a then 1 else 0) * (if out (g y) = b then 1 else 0) := by
  change pad _ _ _ _ _ = _
  unfold pad
  rw [sum_eq_single (g y)]
  · simp [vertex,mul_ite,and_comm,ite_and]
  · intro j _ hj
    simp [vertex,Ne.symm hj]
  · simp

variable [DecidableEq X] [DecidableEq Y] [Fintype A]

lemma mix_born (T : Test X A Y) (α ε : ℝ) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (a : A) (b : B) (x : X) (y : Y) :
    (pad (T.mix α ε) a b x y : ℂ) =
    (density (amp α ε) *
      (detector (fun i : T.Tight => i.val.1 x) false (T.alice x) a ⊗ₖ
       detector (fun i : T.Tight => out (i.val.2 y)) true (T.bob y) b)).trace := by
  unfold detector
  rw [blocks_eval _ _ ha he,← signed_born]
  change ((readPad a b x y (T.mix α ε) : ℝ) : ℂ) = _
  rw [Test.mix,map_add,map_sum,map_smul,Complex.ofReal_add]
  congr 1
  · rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul,Test.tightV,pad_vertex]
    simp [apply_ite Complex.ofReal]
  · change ((ε * pad T.signedTable a b x y : ℝ) : ℂ) = _
    rw [Complex.ofReal_mul]

end BellSharp
end

/-! ## Locality -/

noncomputable section
namespace BellSharp
open Finset
open scoped Classical

variable {X A Y B : Type} [Fintype X] [Fintype A] [Fintype Y] [Fintype B]
  [DecidableEq X] [DecidableEq A] [DecidableEq Y] [DecidableEq B]

def LocalOn (S : Finset Y) (p : A → B → X → Y → ℝ) : Prop :=
  ∃ w : (X → A) → (S → B) → ℝ, (∀ f g, 0 ≤ w f g) ∧ (∑ f, ∑ g, w f g = 1) ∧
    ∀ a b x (y : S), p a b x y.val =
      ∑ f, ∑ g, w f g * (if f x = a then 1 else 0) * (if g y = b then 1 else 0)

variable [Zero B] [One B]

omit [Fintype B] [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
lemma local_erase_aux {p q : Table X A Y} (z : Y) (h : drop z p = drop z q)
    (a : A) (b : B) (x : X) (y : ↥(univ.erase z)) :
    pad p a b x y.val = pad q a b x y.val := by
  have hne := (mem_erase.mp y.property).1
  have he := congrFun (congrArg Prod.snd h) y.val
  simp [drop,hne] at he
  simp [pad,he]

lemma local_erase {p q : Table X A Y} (z : Y) (hq : Local q) (h : drop z p = drop z q) :
    LocalOn (univ.erase z) (pad p : A → B → X → Y → ℝ) := by
  obtain ⟨I,fi,w,f,g,hn,hs,eq⟩ := hq
  let S := univ.erase z
  let r (i : I) (y : S) : B := out (g i y.val)
  let W (u : X → A) (v : S → B) := ∑ i, if f i = u ∧ r i = v then w i else 0
  have push (H : (X → A) → (S → B) → ℝ) :
      ∑ u, ∑ v, W u v * H u v = ∑ i, w i * H (f i) (r i) := by
    unfold W
    simp only [Finset.sum_mul]
    simp_rw [Finset.sum_comm (α := I)]
    simp [ite_mul,ite_and]
  refine ⟨W,fun u v => sum_nonneg fun i _ => by split; exact hn i; exact le_rfl,?_,?_⟩
  · simpa [hs] using push (fun _ _ => 1)
  · intro a b x y
    rw [local_erase_aux z h]
    change readPad a b x y.val q = _
    rw [eq,map_sum]
    simp only [map_smul,smul_eq_mul,pad_vertex,mul_assoc]
    exact (push (fun u v => (if u x = a then 1 else 0) * (if v y = b then 1 else 0))).symm

def decode (b : B) : Bool := decide (b = 1)

omit [Fintype B] [Fintype X] [Fintype A] [DecidableEq X] [DecidableEq A] in
lemma decode_out [NeZero (1 : B)] (j : Bool) : decode (out j : B) = j := by
  cases j <;> simp [decode,out]

lemma spread {I : Type} [Fintype I] (P : Prop) [Decidable P] (f : I → ℝ) :
    (if P then ∑ i, f i else 0) = ∑ i, if P then f i else 0 := by
  by_cases h : P <;> simp [h]

lemma full_local [NeZero (1 : B)] (p : Table X A Y) (hp : p.1 = 1)
    (h : LocalOn univ (pad p : A → B → X → Y → ℝ)) : Local p := by
  obtain ⟨w,hn,hs,hw⟩ := h
  let all (y : Y) : ↥(univ : Finset Y) := ⟨y,mem_univ _⟩
  refine ⟨(X → A) × (↥(univ : Finset Y) → B),inferInstance,fun i => w i.1 i.2,
    Prod.fst, fun i y => decode (i.2 (all y)), fun i => hn _ _,?_,?_⟩
  · rw [Fintype.sum_prod_type]; exact hs
  refine Prod.ext ?_ ?_
  · simp [Prod.fst_sum,vertex,hp,Fintype.sum_prod_type,hs]
  · funext y j x a
    have reduce : (∑ b : B, if decode b = j then pad p a b x y else 0) = p.2 y j x a := by
      simp only [pad,spread]
      rw [sum_comm]
      have inner (i : Bool) :
          (∑ b : B, if decode b = j then (if out i = b then p.2 y i x a else 0) else 0) =
            if i = j then p.2 y i x a else 0 := by
        rw [sum_eq_single (out i)]
        · simp [decode_out]
        · intro b _ hb
          simp [Ne.symm hb]
        · simp
      simp only [inner]
      simp
    rw [← reduce,Fintype.sum_prod_type]
    have hw' (b : B) := hw a b x (all y)
    simp only [all] at hw'
    simp only [hw',spread,Prod.snd_sum,Finset.sum_apply,Prod.smul_snd,
      Pi.smul_apply,smul_eq_mul,vertex]
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun g _ => ?_
    rw [sum_eq_single (g (all y))]
    · simp [all,mul_ite,ite_and]
    · intro b _ hb
      simp [show g ⟨y,mem_univ y⟩ ≠ b from Ne.symm hb]
    · simp

end BellSharp
end

/-! ## Quantum -/

noncomputable section
namespace BellSharp
open Matrix
open scoped Matrix Kronecker ComplexOrder Classical

variable {X A Y B D : Type} [Fintype A] [Fintype B] [Fintype D] [DecidableEq D]

def Quantum (p : A → B → X → Y → ℝ) : Prop :=
  ∃ (d : ℕ), 0 < d ∧
    ∃ (ρ : Matrix (Fin d × Fin d) (Fin d × Fin d) ℂ)
      (M : X → A → Matrix (Fin d) (Fin d) ℂ)
      (N : Y → B → Matrix (Fin d) (Fin d) ℂ),
      (ρ.PosSemidef ∧ ρ.trace = 1) ∧
      (∀ x, (∀ a, (M x a).PosSemidef) ∧ ∑ a, M x a = 1) ∧
      (∀ y, (∀ b, (N y b).PosSemidef) ∧ ∑ b, N y b = 1) ∧
      ∀ a b x y, (p a b x y : ℂ) = (ρ * (M x a ⊗ₖ N y b)).trace

lemma finite_model [Nonempty D] (u : D → ℝ)
    (M : X → A → Matrix D D ℂ) (N : Y → B → Matrix D D ℂ)
    (hu : (density u).trace = 1)
    (hM : ∀ x, (∀ a, (M x a).PosSemidef) ∧ ∑ a, M x a = 1)
    (hN : ∀ y, (∀ b, (N y b).PosSemidef) ∧ ∑ b, N y b = 1)
    (p : A → B → X → Y → ℝ)
    (hp : ∀ a b x y, (p a b x y : ℂ) = (density u * (M x a ⊗ₖ N y b)).trace) :
    Quantum p := by
  let e := (Fintype.equivFin D).symm
  have total {C : Type} [Fintype C] (L : C → Matrix D D ℂ) (h : ∑ c, L c = 1) :
      ∑ c, (L c).submatrix e e = 1 := by
    ext i j : 1
    have hh := congrArg (fun U : Matrix D D ℂ => U (e i) (e j)) h
    simpa [Matrix.sum_apply,Matrix.one_apply,e.injective.eq_iff] using hh
  refine ⟨Fintype.card D,Fintype.card_pos,density (u ∘ e),
    fun x a => (M x a).submatrix e e,fun y b => (N y b).submatrix e e,
    ⟨density_psd _,?_⟩,
    fun x => ⟨fun a => ((hM x).1 a).submatrix e,total _ (hM x).2⟩,
    fun y => ⟨fun b => ((hN y).1 b).submatrix e,total _ (hN y).2⟩,?_⟩
  · rw [density_trace,← hu,density_trace]
    exact e.sum_comp (fun i => (u i : ℂ) * u i)
  · intro a b x y
    rw [hp,density_eval,density_eval]
    symm
    let H (i j : D) : ℂ := (u i : ℂ) * u j * (M x a j i * N y b j i)
    refine Eq.trans ?_ (e.sum_comp (fun i => ∑ j, H i j))
    exact Finset.sum_congr rfl fun i _ => e.sum_comp (H (e i))

variable [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y] [DecidableEq A]
  [DecidableEq B] [Zero A] [One A] [NeZero (1 : A)] [Zero B] [One B] [NeZero (1 : B)]

lemma mix_quantum (T : Test X A Y) (α ε : ℝ) (ha : 0 ≤ α) (he : 0 ≤ ε)
    (hs : (Fintype.card T.Tight : ℝ) * α + ε = 1) :
    Quantum (pad (T.mix α ε) : A → B → X → Y → ℝ) := by
  exact finite_model (amp (I := T.Tight) α ε)
    (fun x => detector (fun i : T.Tight => i.val.1 x) false (T.alice x))
    (fun y => detector (fun i : T.Tight => out (i.val.2 y)) true (T.bob y))
    (amp_trace α ε ha he hs)
    (fun _ => ⟨detector_psd _ _ _,detector_total _ _ _⟩)
    (fun _ => ⟨detector_psd _ _ _,detector_total _ _ _⟩)
    _ (mix_born T α ε ha he)

end BellSharp
end

/-! ## Result -/

noncomputable section
namespace BellSharp

/-- Sharpness of the setting bound for arbitrary finite outcome counts. -/
theorem sharp (X A B : ℕ) (hX : 2 ≤ X) (hA : 2 ≤ A) (hB : 2 ≤ B) :
    ∃ p : Fin A → Fin B → Fin X → Fin (bound X A) → ℝ,
      Quantum p ∧ ¬ LocalOn Finset.univ p ∧
      ∀ y : Fin (bound X A), LocalOn (Finset.univ.erase y) p := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hA
  obtain ⟨l,rfl⟩ := Nat.exists_eq_add_of_le hB
  rw [Nat.add_comm 2 k,Nat.add_comm 2 l]
  obtain ⟨T,α,ε,ha,he,hs,h1,hn,hw⟩ := binary_witness X k hX
  refine ⟨pad (T.mix α ε),mix_quantum T α ε ha.le he.le hs,
    fun h => hn (full_local _ h1 h),fun z => ?_⟩
  obtain ⟨q,hq,h⟩ := hw z
  exact local_erase _ hq h

end BellSharp
end
