import OMAReductions.R_mo_515645_R1
import Mathlib

-- Reduction mo-515645.R1.H2.R2 of step mo-515645.R1.H2
-- Credit: @Falcury

/-!
The proposed flow from rank k+1 to rank k is prescribed by a network,
so existence of some matching does not imply the needed edge signs.
Here the tests use the uncorrected network only.

We construct the rational clipping scale by maximizing a finite list
of ratios. The weighted Laplacian has a rational solution by duality.
For each edge, solve a second problem with a unit transfer between
its endpoints. Normalize this response to have boundary values 0 and 1.
Reciprocity expresses the sign of the desired current as a comparison
of the averages of this harmonic function on the two ranks.
-/

namespace OMA.R_mo_515645_R1_H2_R2

open Finset OMA.R_mo_515645_R1
open scoped Classical

variable {S T : Type} [Fintype S] [Fintype T]

/-- Every mask chooses the linear term on one set and the capacity on
its complement. Maximize the lower bound on the scale from each mask. -/
lemma balance_caps (L v : T → ℚ) (hl : ∀ t, 0 ≤ L t) (hv : ∀ t, 0 ≤ v t)
    (hs : ∑ t, L t ≤ ∑ t, v t) (hp : ∀ t, 0 < v t → 0 < L t) :
    ∃ μ : ℚ, 1 ≤ μ ∧ ∑ t, min (v t) (μ * L t) = ∑ t, L t := by
  by_cases hz : ∑ t, L t = 0
  · have hh := (sum_eq_zero_iff_of_nonneg (fun t _ => hl t)).mp hz
    refine ⟨1, le_rfl, sum_congr rfl fun t ht => ?_⟩
    rw [one_mul, hh t ht, min_eq_right (hv t)]
  have hw : 0 < ∑ t, L t := lt_of_le_of_ne (sum_nonneg fun t _ => hl t) (Ne.symm hz)
  let A (P : T → Bool) := ∑ t, if P t then L t else 0
  let B (P : T → Bool) := ∑ t, if P t then 0 else v t
  let R (P : T → Bool) := ((∑ t, L t) - B P) / A P
  obtain ⟨P,_,hmax⟩ := exists_max_image (univ : Finset (T → Bool)) R univ_nonempty
  have h1 : 1 ≤ R P := by
    have := hmax (fun _ => true) (mem_univ _)
    simpa [R,A,B,hz] using this
  have ha (Q : T → Bool) : 0 ≤ A Q := by
    apply sum_nonneg
    intro t _
    split <;> simp [hl]
  have hpa : 0 < A P := by
    by_contra! h
    have he := le_antisymm h (ha P)
    norm_num [R, he] at h1
  have hex (Q : T → Bool) :
      R P * A Q + B Q = ∑ t, if Q t then R P * L t else v t := by
    dsimp only [A, B]
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun t _ => ?_
    split <;> simp
  refine ⟨R P, h1, le_antisymm ?_ ?_⟩
  · calc
      _ ≤ ∑ t, if P t then R P * L t else v t := by
        refine sum_le_sum fun t _ => ?_
        split
        · exact min_le_right _ _
        · exact min_le_left _ _
      _ = ∑ t, L t := by
        rw [← hex, show R P * A P = (∑ t, L t) - B P from div_mul_cancel₀ _ hpa.ne', sub_add_cancel]
  let Q : T → Bool := fun t => decide (R P * L t ≤ v t)
  have he : (∑ t, min (v t) (R P * L t)) = R P * A Q + B Q := by
    rw [hex]
    refine sum_congr rfl fun t _ => ?_
    simp only [Q, decide_eq_true_eq]
    split <;> rename_i h
    · exact min_eq_right h
    · exact min_eq_left (le_of_not_ge h)
  rw [he]
  by_cases h : A Q = 0
  · have hz' := (sum_eq_zero_iff_of_nonneg (s := univ)
      (f := fun t => if Q t then L t else 0)
      (by intro t _; split <;> simp [hl])).mp h
    rw [h, mul_zero, zero_add]
    refine hs.trans (sum_le_sum fun t ht => ?_)
    split
    · rename_i htq
      by_contra! hvp
      have hh := hz' t ht
      rw [if_pos htq] at hh
      exact (hp t hvp).ne' hh
    · exact le_rfl
  have hx := (div_le_iff₀ (lt_of_le_of_ne (ha Q) (Ne.symm h))).mp (hmax Q (mem_univ _))
  exact sub_le_iff_le_add.mp hx

/-- Symmetry is not needed for this finite-dimensional range test. -/
lemma represent {V : Type} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    (B : V →ₗ[ℚ] Module.Dual ℚ V) (F : Module.Dual ℚ V)
    (h : ∀ x, B x x = 0 → F x = 0) : ∃ y, B y = F := by
  change F ∈ LinearMap.range B
  rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range B)]
  exact (Submodule.mem_dualAnnihilator F).mpr fun x hx =>
    h x ((Submodule.mem_dualCoannihilator x).mp hx (B x) ⟨x, rfl⟩)

/-- The weighted incidence energy. -/
lemma poisson (c : S → T → ℚ) (hc : ∀ s t, 0 ≤ c s t)
    (w : S → ℚ) (d : T → ℚ)
    (hcompat : ∀ (u : S → ℚ) (v : T → ℚ), (∀ s t, 0 < c s t → u s = v t) →
      ∑ s, w s * u s = ∑ t, d t * v t) :
    ∃ (u : S → ℚ) (v : T → ℚ), ∀ (a : S → ℚ) (b : T → ℚ),
      (∑ s, ∑ t, c s t * (u s - v t) * (a s - b t)) =
        (∑ s, w s * a s) - ∑ t, d t * b t := by
  let B : ((S → ℚ) × (T → ℚ)) →ₗ[ℚ] Module.Dual ℚ ((S → ℚ) × (T → ℚ)) :=
    LinearMap.mk₂ ℚ (fun x y : (S → ℚ) × (T → ℚ) =>
      ∑ s, ∑ t, c s t * (x.1 s - x.2 t) * (y.1 s - y.2 t))
      (by
        intro x y z
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      (by
        intro r x y
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      (by
        intro x y z
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, ← sum_add_distrib]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
      (by
        intro r x y
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul, mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)
  let F : Module.Dual ℚ ((S → ℚ) × (T → ℚ)) :=
    { toFun := fun x => (∑ s, w s * x.1 s) - ∑ t, d t * x.2 t
      map_add' := by
        intro x y
        simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add, sum_add_distrib]
        ring
      map_smul' := by
        intro r x
        simp only [Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, RingHom.id_apply,
          smul_eq_mul, mul_sub, mul_sum, mul_left_comm r] }
  have hk (x : (S → ℚ) × (T → ℚ)) (hx : B x x = 0) : F x = 0 := by
    have hn (s : S) (t : T) : 0 ≤ c s t * (x.1 s - x.2 t) * (x.1 s - x.2 t) := by
      rw [mul_assoc, ← sq]
      exact mul_nonneg (hc s t) (sq_nonneg _)
    change (∑ s, ∑ t, c s t * (x.1 s - x.2 t) * (x.1 s - x.2 t)) = 0 at hx
    apply sub_eq_zero.mpr
    apply hcompat
    intro s t ht
    have hr := (sum_eq_zero_iff_of_nonneg (fun s _ => sum_nonneg fun t _ => hn s t)).mp hx s (mem_univ _)
    have hz := (sum_eq_zero_iff_of_nonneg (fun t _ => hn s t)).mp hr t (mem_univ _)
    rw [mul_assoc, mul_eq_zero, or_iff_right ht.ne', mul_self_eq_zero] at hz
    exact sub_eq_zero.mp hz
  obtain ⟨x,hx⟩ := represent B F hk
  exact ⟨x.1, x.2, fun a b => DFunLike.congr_fun hx (a,b)⟩

/-- Unit transfer from the column endpoint to the row endpoint of an edge. -/
lemma dipole (c : S → T → ℚ) (hc : ∀ s t, 0 ≤ c s t)
    (i : S) (j : T) (he : 0 < c i j) :
    ∃ (f : S → ℚ) (g : T → ℚ), f i < g j ∧ ∀ (a : S → ℚ) (b : T → ℚ),
      (∑ s, ∑ t, c s t * (f s - g t) * (a s - b t)) = b j - a i := by
  let w (s : S) : ℚ := if s = i then -1 else 0
  let d (t : T) : ℚ := if t = j then -1 else 0
  have eval (a : S → ℚ) (b : T → ℚ) :
      (∑ s, w s * a s) - ∑ t, d t * b t = b j - a i := by
    simp [w,d,ite_mul]
    ring
  obtain ⟨f,g,h⟩ := poisson c hc w d (by
    intro a b hab
    apply sub_eq_zero.mp
    rw [eval, hab i j he, sub_self])
  simp_rw [eval] at h
  refine ⟨f,g,?_,h⟩
  have hn (s : S) (t : T) : 0 ≤ c s t * (f s - g t) * (f s - g t) := by
    rw [mul_assoc, ← sq]
    exact mul_nonneg (hc s t) (sq_nonneg _)
  have heq := h f g
  have hnn := sum_nonneg (s := univ) (fun s _ =>
    sum_nonneg (s := univ) fun t _ => hn s t)
  rw [heq] at hnn
  by_contra! hle
  have hz : g j - f i = 0 := by linarith
  rw [hz] at heq
  have hz' := h (fun _ => 0) (fun _ => 1)
  have vanish (s : S) (hs : s ∈ univ) (t : T) (ht : t ∈ univ) :
      c s t * (f s - g t) = 0 := by
    have hr := (sum_eq_zero_iff_of_nonneg (fun s _ => sum_nonneg fun t _ => hn s t)).mp heq s hs
    have hst := (sum_eq_zero_iff_of_nonneg (fun t _ => hn s t)).mp hr t ht
    rcases mul_eq_zero.mp hst with h0 | h0
    · exact h0
    · rw [h0,mul_zero]
  simp [fun s t => vanish s (mem_univ _) t (mem_univ _)] at hz'

/-- Transfer the edge test to the prescribed loads by reciprocity. -/
lemma edge_sign (c : S → T → ℚ) (hc : ∀ s t, 0 ≤ c s t)
    (w : S → ℚ) (d : T → ℚ) (hmass : ∑ s, w s = ∑ t, d t)
    (u : S → ℚ) (v : T → ℚ)
    (hsol : ∀ (a : S → ℚ) (b : T → ℚ),
      (∑ s, ∑ t, c s t * (u s - v t) * (a s - b t)) =
        (∑ s, w s * a s) - ∑ t, d t * b t)
    (i : S) (j : T) (he : 0 < c i j)
    (htest : ∀ (f : S → ℚ) (g : T → ℚ), f i = 0 → g j = 1 →
      (∀ (a : S → ℚ) (b : T → ℚ), a i = 0 → b j = 0 →
        (∑ s, ∑ t, c s t * (f s - g t) * (a s - b t)) = 0) →
      ∑ s, w s * f s ≤ ∑ t, d t * g t) :
    v j ≤ u i := by
  obtain ⟨f,g,hfg,h⟩ := dipole c hc i j he
  let D := g j - f i
  have hD : 0 < D := sub_pos.mpr hfg
  have hT := htest (fun s => (f s - f i) / D) (fun t => (g t - f i) / D)
    (by simp) (div_self hD.ne') (by
      intro a b ha hb
      calc
        _ = (∑ s, ∑ t, c s t * (f s - g t) * (a s - b t)) / D := by
          simp only [sum_div]
          exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
        _ = 0 := by rw [h, hb, ha, sub_self, zero_div])
  simp only [← mul_div_assoc, mul_sub, sum_sub_distrib, ← sum_div, ← sum_mul] at hT
  rw [hmass, div_le_div_iff_of_pos_right hD, sub_le_sub_iff_right] at hT
  have hrec : v j - u i = (∑ s, w s * f s) - ∑ t, d t * g t := by
    rw [← h u v, ← hsol f g]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  exact sub_nonpos.mp (hrec.trans_le (sub_nonpos.mpr hT))

/-- Recover row and column sums by testing coordinate vectors. -/
lemma balance_equations (c : S → T → ℚ) (w : S → ℚ) (d : T → ℚ)
    (u : S → ℚ) (v : T → ℚ)
    (hsol : ∀ (a : S → ℚ) (b : T → ℚ),
      (∑ s, ∑ t, c s t * (u s - v t) * (a s - b t)) =
        (∑ s, w s * a s) - ∑ t, d t * b t) :
    (∀ s, ∑ t, c s t * (u s - v t) = w s) ∧
    (∀ t, ∑ s, c s t * (u s - v t) = d t) := by
  constructor
  · intro i
    have hr := hsol (fun s => if s = i then 1 else 0) (fun _ => 0)
    simpa [← sum_mul, mul_ite] using hr
  · intro j
    have ht := hsol (fun _ => 0) (fun t => if t = j then 1 else 0)
    simpa [mul_ite] using ht

lemma network (w : S → ℚ) (v : T → ℚ) (E : S → T → Prop)
    (hw : ∀ s, 0 ≤ w s) (hv : ∀ t, 0 ≤ v t)
    (hpos : ∀ s t, E s t → 0 < w s ∧ 0 < v t)
    (hrow : ∀ s, 0 < w s → 0 < ∑ t, if E s t then v t else 0)
    (hcol : ∀ t, 0 < v t → 0 < ∑ s, if E s t then w s else 0)
    (htotal : ∑ s, w s ≤ ∑ t, v t)
    (hconn : ∀ (u : S → ℚ) (z : T → ℚ), (∀ s t, E s t → u s = z t) →
      ∃ r : ℚ, (∀ s, 0 < w s → u s = r) ∧ (∀ t, 0 < v t → z t = r)) :
    let c s t := if E s t then w s * v t / (∑ u, if E s u then v u else 0) else 0
    let L t := ∑ s, c s t
    let m (q : T → ℚ) s := (∑ t, c s t * q t) / w s
    (∀ μ : ℚ, 1 ≤ μ → (∑ t, min (v t) (μ * L t)) = ∑ s, w s →
      ∀ i j, E i j → ∀ (f : S → ℚ) (g : T → ℚ), f i = 0 → g j = 1 →
      (∀ (a : S → ℚ) (b : T → ℚ), a i = 0 → b j = 0 →
        (∑ s, ∑ t, c s t * (f s - g t) * (a s - b t)) = 0) →
      ∑ s, w s * f s ≤ ∑ t, min (v t) (μ * L t) * g t) →
    ∃ μ : ℚ, 1 ≤ μ ∧ ∃ q, (∀ s t, E s t → q t ≤ 1 + m q s) ∧
      ∀ t, ∑ s, c s t * (1 + m q s - q t) = min (v t) (μ * L t) := by
  intro c L m htest
  have hcpos (s : S) (t : T) (he : E s t) : 0 < c s t := by
    obtain ⟨hs,ht⟩ := hpos s t he
    dsimp only [c]
    rw [if_pos he]
    exact div_pos (mul_pos hs ht) (hrow s hs)
  have hc0 (s : S) (t : T) (he : ¬ E s t) : c s t = 0 := if_neg he
  have hc (s : S) (t : T) : 0 ≤ c s t := by
    by_cases he : E s t
    · exact (hcpos s t he).le
    · exact (hc0 s t he).ge
  have hsum (s : S) : ∑ t, c s t = w s := by
    by_cases hs : 0 < w s
    · calc
        _ = w s * (∑ t, if E s t then v t else 0) / (∑ t, if E s t then v t else 0) := by
          rw [mul_sum, sum_div]
          refine sum_congr rfl fun t _ => ?_
          dsimp only [c]
          split <;> simp
        _ = w s := mul_div_cancel_right₀ _ (hrow s hs).ne'
    rw [le_antisymm (le_of_not_gt hs) (hw s)]
    exact sum_eq_zero fun t _ => hc0 s t (fun h => hs (hpos s t h).1)
  have hL : ∑ t, L t = ∑ s, w s := by
    dsimp only [L]
    rw [sum_comm]
    exact sum_congr rfl fun s _ => hsum s
  have hLp (t : T) (ht : 0 < v t) : 0 < L t := by
    have hex : ∃ s, E s t := by
      by_contra! h
      have hh := hcol t ht
      simp [h] at hh
    obtain ⟨s,hs⟩ := hex
    exact sum_pos' (fun s _ => hc s t) ⟨s,mem_univ _,hcpos s t hs⟩
  obtain ⟨μ,hμ,hcap⟩ := balance_caps L v (fun t => sum_nonneg fun s _ => hc s t)
    hv (hL.trans_le htotal) hLp
  let d t := min (v t) (μ * L t)
  have hmass : ∑ t, d t = ∑ s, w s := hcap.trans hL
  have hcompat (x : S → ℚ) (y : T → ℚ) (hxy : ∀ s t, 0 < c s t → x s = y t) :
      ∑ s, w s * x s = ∑ t, d t * y t := by
    obtain ⟨r,hx,hy⟩ := hconn x y fun s t he => hxy s t (hcpos s t he)
    calc
      _ = (∑ s, w s) * r := by
        rw [sum_mul]
        refine sum_congr rfl fun s _ => ?_
        rcases (hw s).eq_or_lt with h | h
        · rw [← h, zero_mul, zero_mul]
        · rw [hx s h]
      _ = ∑ t, d t * y t := by
        rw [← hmass, sum_mul]
        refine sum_congr rfl fun t _ => ?_
        rcases (hv t).eq_or_lt with h | h
        · have hz : L t = 0 := sum_eq_zero fun s _ => hc0 s t (fun he => (hpos s t he).2.ne h)
          simp [d, hz, ← h]
        · rw [hy t h]
  obtain ⟨u,q,hsol⟩ := poisson c hc w d hcompat
  obtain ⟨hu,hq⟩ := balance_equations c w d u q hsol
  have heq (s : S) (hs : 0 < w s) : 1 + m q s = u s := by
    have hh := hu s
    simp only [mul_sub, sum_sub_distrib, ← sum_mul, hsum] at hh
    dsimp only [m]
    rw [add_div_eq_mul_add_div _ _ hs.ne', div_eq_iff hs.ne']
    linarith
  refine ⟨μ,hμ,q,?_,?_⟩
  · intro s t he
    rw [heq s (hpos s t he).1]
    exact edge_sign c hc w d hmass.symm u q hsol s t (hcpos s t he) (htest μ hμ hmass s t he)
  · intro t
    refine Eq.trans ?_ (hq t)
    refine sum_congr rfl fun s _ => ?_
    by_cases he : E s t
    · rw [heq s (hpos s t he).1]
    · rw [hc0 s t he,zero_mul,zero_mul]

/-- Connectivity on positive shapes only. The zero-mass tuples are
isolated vertices in the encoding of compositions. -/
def H1 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  ∀ (u : (Fin (k+1) → Fin (n+1)) → ℚ) (z : (Fin k → Fin (n+1)) → ℚ),
    (∀ s t, E s t → u s = z t) →
    ∃ r : ℚ, (∀ s, 0 < w s → u s = r) ∧ (∀ t, 0 < v t → z t = r)

/-- Compare the two averages of the function harmonic off one edge's
endpoints, with boundary values 0 on the fine side and 1 on the coarse
side. The vanishing energy pairing says exactly that every other vertex
is harmonic, by testing one coordinate at a time. -/
def H2 : Prop :=
  ∀ (n k : ℕ), k < n →
    (k + 1).factorial * Nat.stirlingSecond n (k + 1) ≤ k.factorial * Nat.stirlingSecond n k →
  let a (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joins (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < a s ∧ 0 < b t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := b
  let v := a
  let E := fun t s => joins s t
  let c s t := @ite ℚ (E s t) (Classical.propDecidable _)
    (w s * v t / (∑ u, @ite ℚ (E s u) (Classical.propDecidable _) (v u) 0)) 0
  let L t := ∑ s, c s t
  ∀ μ : ℚ, 1 ≤ μ → (∑ t, min (v t) (μ * L t)) = ∑ s, w s →
    ∀ i j, E i j →
    ∀ (f : (Fin (k+1) → Fin (n+1)) → ℚ) (g : (Fin k → Fin (n+1)) → ℚ),
    f i = 0 → g j = 1 →
    (∀ (x : (Fin (k+1) → Fin (n+1)) → ℚ) (y : (Fin k → Fin (n+1)) → ℚ),
      x i = 0 → y j = 0 →
      (∑ s, ∑ t, c s t * (f s - g t) * (x s - y t)) = 0) →
    ∑ s, w s * f s ≤ ∑ t, min (v t) (μ * L t) * g t

-- Shape translations follow word_match_down by @wispiANt in the parent reduction.
theorem main : H1 → H2 → OMA.R_mo_515645_R1.H2 := by
  intro hconn htest n k hk hsize
  let C := {f : Fin n → Fin k // Function.Surjective f}
  let D := {f : Fin n → Fin (k + 1) // Function.Surjective f}
  let x (f : C) (i : Fin k) : Fin (n + 1) :=
    ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
  let y (f : D) (i : Fin (k + 1)) : Fin (n + 1) :=
    ⟨(univ.filter fun a => f.1 a = i).card, Nat.lt_succ_of_le (by
      simpa only [Fintype.card_fin] using
        Finset.card_le_univ (univ.filter fun a => f.1 a = i))⟩
  let a (s : Fin k → Fin (n + 1)) : ℚ := (univ.filter fun f => x f = s).card
  let b (t : Fin (k + 1) → Fin (n + 1)) : ℚ := (univ.filter fun f => y f = t).card
  let aFormula (s : Fin k → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (s i).val) ∧ ∑ i, (s i).val = n then
      n.factorial / (∏ i, (s i).val.factorial) else 0 : ℕ) : ℚ)
  let bFormula (t : Fin (k + 1) → Fin (n + 1)) : ℚ :=
    ((if (∀ i, 0 < (t i).val) ∧ ∑ i, (t i).val = n then
      n.factorial / (∏ i, (t i).val.factorial) else 0 : ℕ) : ℚ)
  let joinFormula (s : Fin k → Fin (n + 1)) (t : Fin (k + 1) → Fin (n + 1)) :=
    0 < aFormula s ∧ 0 < bFormula t ∧ ∃ g : Fin (k + 1) → Fin k, Monotone g ∧ Function.Surjective g ∧
      ∀ i, (s i).val = ∑ j ∈ univ.filter (fun j => g j = i), (t j).val
  let w := bFormula
  let v := aFormula
  let E := fun t s => joinFormula s t
  have hkpos : 0 < k := by
    by_contra hn
    have hz : k = 0 := by omega
    subst k
    cases n with
    | zero => omega
    | succ n => simp [Nat.stirlingSecond_one_right, Nat.stirlingSecond_succ_zero] at hsize
  have hn := (shape_neighbors n k hk).2 hkpos
  have ha : aFormula = a := by
    funext s
    dsimp only [aFormula, a]
    exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n k s).symm
  have hb : bFormula = b := by
    funext t
    dsimp only [bFormula, b]
    exact congrArg (fun z : ℕ => (z : ℚ)) (bounded_shape_weight n (k + 1) t).symm
  have hneighbor : ∀ s, 0 < w s →
      0 < ∑ t, @ite ℚ (E s t) (Classical.propDecidable _) (v t) 0 := by
    simpa only [w, v, E, joinFormula, ha, hb] using hn
  have hw : ∀ s, 0 ≤ w s := fun s => Nat.cast_nonneg _
  have hv : ∀ t, 0 ≤ v t := fun t => Nat.cast_nonneg _
  have hneighbor' : ∀ t, 0 < v t →
      0 < ∑ s, @ite ℚ (E s t) (Classical.propDecidable _) (w s) 0 := by
    simpa only [w, v, E, joinFormula, ha, hb] using (shape_neighbors n k hk).1
  have hc : ∑ t, a t = (Fintype.card C : ℚ) := by
    have hh := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset C)) (f := x) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ] at hh
    dsimp only [a]
    exact_mod_cast hh.symm
  have hf : ∑ s, b s = (Fintype.card D : ℚ) := by
    have hh := Finset.card_eq_sum_card_fiberwise
      (s := (univ : Finset D)) (f := y) (t := univ) (fun _ _ => mem_univ _)
    rw [card_univ] at hh
    dsimp only [b]
    exact_mod_cast hh.symm
  have htot : ∑ s, w s ≤ ∑ t, v t := by
    dsimp only [w, v]
    rw [ha,hb,hc,hf]
    dsimp only [C,D]
    rw [PartitionRank.cardinal_surjections, PartitionRank.cardinal_surjections]
    exact_mod_cast hsize
  exact network w v E hw hv (fun s t h => ⟨h.2.1,h.1⟩) hneighbor hneighbor'
    htot (hconn n k hk hsize) (htest n k hk hsize)

end OMA.R_mo_515645_R1_H2_R2
