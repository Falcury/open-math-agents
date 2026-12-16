import Mathlib

/-!
# Graham's pebbling inequality fails for the Cartesian square of one graph

Lean 4.33.1. See SquarePebbling.finite_counterexample and SquarePebbling.refutation.
The argument uses a dyadic family of gates, a cut invariant for arbitrary moves,
and the generic layered-graph tools from Qiyuan Gu, credited below.
-/

-- OMA definitions by @Dugongue. No problem placeholder imported or used.
-- https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/statements/opg-pebbling-a-cartesian-product.lean
namespace OMA.S_opg_pebbling_a_cartesian_product

/-- One pebbling step: remove two pebbles from `u` and add one at a neighbour `v`. -/
def PebbleStep {V : Type} [DecidableEq V] (G : SimpleGraph V) (D D' : V → ℕ) : Prop :=
  ∃ u v : V, G.Adj u v ∧ 2 ≤ D u ∧
    D' = Function.update (Function.update D u (D u - 2)) v (D v + 1)

/-- Every distribution of exactly `k` pebbles can move a pebble to any chosen vertex. -/
def Solvable {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ D : V → ℕ, ∑ v, D v = k → ∀ r : V,
    ∃ D' : V → ℕ, Relation.ReflTransGen (PebbleStep G) D D' ∧ 1 ≤ D' r

/-- The pebbling number p(G). -/
noncomputable def pebblingNumber {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | Solvable G k}

end OMA.S_opg_pebbling_a_cartesian_product

-- The exact restricted claim from @zxcipo753, PR #292669.
namespace OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R3
open OMA.S_opg_pebbling_a_cartesian_product
def H2 : Prop :=
  ∀ (n m : ℕ) (G₁ : SimpleGraph (Fin n)) (G₂ : SimpleGraph (Fin m)),
    G₁.Connected → G₂.Connected → 4 ≤ n → n ≤ m → G₁ ≠ ⊤ → G₂ ≠ ⊤ →
    pebblingNumber (G₁ □ G₂) ≤ pebblingNumber G₁ * pebblingNumber G₂
end OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R3

/- Adapted for Lean 4.33.1 from Qiyuan Gu's GrahamPebbling/Sec3/Core.lean
and Sec3/Main.lean, Apache 2.0, license in Square/Gu/LICENSE.
https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/tree/f12e980c1fd85628549db6f8c2ff60e0f7a36424/graham-pebbling/lean
Only the generic layered-graph tools are used. Module headers combined.
-/






/-!
# Section 3, generic pebbling tools

Step and Reach have exactly the shape of IsPebblingMove and IsReachable in
google-deepmind/formal-conjectures (namespace PebblingNumberConjecture).
Gen G A B means: from A one can reach a distribution that is pointwise at least B.
-/

open Finset

namespace Peb3

set_option linter.unusedSectionVars false

variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

/-- One pebbling move (same expression as FC's IsPebblingMove). -/
def Step (A B : V → ℕ) : Prop :=
  ∃ v w : V, (A v) ≥ 2 ∧ G.Adj v w ∧
    B = (fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u)

/-- Reachability by finitely many moves. -/
def Reach : (V → ℕ) → (V → ℕ) → Prop := Relation.ReflTransGen (Step G)

/-- From A one can reach some distribution pointwise at least B. -/
def Gen (A B : V → ℕ) : Prop := ∃ B', Reach G A B' ∧ B ≤ B'

/-- A can put a pebble on t. -/
def Solves (A : V → ℕ) (t : V) : Prop := ∃ B, Reach G A B ∧ 1 ≤ B t

variable {G}

theorem Step.add_right {A B : V → ℕ} (h : Step G A B) (C : V → ℕ) :
    Step G (A + C) (B + C) := by
  obtain ⟨v, w, hv, hadj, rfl⟩ := h
  refine ⟨v, w, ?_, hadj, ?_⟩
  · simp only [Pi.add_apply]; omega
  · funext u
    simp only [Pi.add_apply]
    by_cases h1 : u = w
    · subst h1; simp only [↓reduceIte]; omega
    · by_cases h2 : u = v
      · subst h2; simp only [h1, ↓reduceIte]; omega
      · simp [h1, h2]

theorem Reach.add_right {A B : V → ℕ} (h : Reach G A B) (C : V → ℕ) :
    Reach G (A + C) (B + C) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hs ih => exact ih.tail (hs.add_right C)

theorem Reach.trans {A B C : V → ℕ} (h1 : Reach G A B) (h2 : Reach G B C) : Reach G A C :=
  Relation.ReflTransGen.trans h1 h2

theorem fadd_sub_of_le {B B' : V → ℕ} (h : B ≤ B') : B + (B' - B) = B' := by
  funext v; have h' : B v ≤ B' v := h v; simp only [Pi.add_apply, Pi.sub_apply]; omega

theorem Gen.refl (A : V → ℕ) : Gen G A A := ⟨A, Relation.ReflTransGen.refl, le_rfl⟩

theorem Gen.of_le {A B : V → ℕ} (h : B ≤ A) : Gen G A B := ⟨A, Relation.ReflTransGen.refl, h⟩

theorem Gen.trans {A B C : V → ℕ} (h1 : Gen G A B) (h2 : Gen G B C) : Gen G A C := by
  obtain ⟨B', hAB', hBB'⟩ := h1
  obtain ⟨C', hBC', hCC'⟩ := h2
  refine ⟨C' + (B' - B), ?_, le_trans hCC' le_self_add⟩
  have h3 := hBC'.add_right (B' - B)
  rw [fadd_sub_of_le hBB'] at h3
  exact hAB'.trans h3

theorem Gen.add {A B C D : V → ℕ} (h1 : Gen G A B) (h2 : Gen G C D) :
    Gen G (A + C) (B + D) := by
  obtain ⟨B', h1, hB⟩ := h1
  obtain ⟨D', h2, hD⟩ := h2
  refine ⟨B' + D', ?_, add_le_add hB hD⟩
  have a := h1.add_right C
  have b := h2.add_right B'
  rw [add_comm D' B', add_comm C B'] at b
  exact a.trans b

theorem Gen.mono_left {A A' B : V → ℕ} (hA : A ≤ A') (h : Gen G A B) : Gen G A' B :=
  (Gen.of_le hA).trans h

theorem Gen.mono_right {A B B' : V → ℕ} (hB : B' ≤ B) (h : Gen G A B) : Gen G A B' :=
  h.trans (Gen.of_le hB)

theorem Gen.sum {ι : Type*} (s : Finset ι) (A B : ι → V → ℕ)
    (h : ∀ i ∈ s, Gen G (A i) (B i)) : Gen G (∑ i ∈ s, A i) (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Gen.refl (G := G) (0 : V → ℕ)
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

theorem Gen.nsmul {A B : V → ℕ} (h : Gen G A B) (k : ℕ) : Gen G (k • A) (k • B) := by
  induction k with
  | zero => simpa using Gen.refl (G := G) (0 : V → ℕ)
  | succ k ih => rw [succ_nsmul, succ_nsmul]; exact ih.add h

theorem nsmul_single (a : V) (k c : ℕ) : k • Pi.single a c = (Pi.single a (k * c) : V → ℕ) := by
  funext u; by_cases h : u = a <;> simp [h]

theorem single_add' (a : V) (c d : ℕ) :
    (Pi.single a (c + d) : V → ℕ) = Pi.single a c + Pi.single a d := by
  funext u; by_cases h : u = a <;> simp [h]

theorem single_mono (a : V) {c d : ℕ} (h : c ≤ d) : (Pi.single a c : V → ℕ) ≤ Pi.single a d := by
  intro u; simp only [Pi.single_apply]; split_ifs <;> omega

theorem Gen.step {v w : V} (h : G.Adj v w) : Gen G (Pi.single v 2) (Pi.single w 1) := by
  refine ⟨_, Relation.ReflTransGen.single ⟨v, w, by simp, h, rfl⟩, ?_⟩
  intro u
  have hvw : v ≠ w := h.ne
  by_cases h1 : u = w
  · subst h1; simp [Pi.single_apply]
  · simp [Pi.single_apply, h1]

/-- Several pebbles at once along one edge. -/
theorem Gen.step_mul {v w : V} (h : G.Adj v w) (c : ℕ) :
    Gen G (Pi.single v (2 * c)) (Pi.single w c) := by
  have := (Gen.step h).nsmul c
  rwa [nsmul_single, nsmul_single, mul_comm, mul_one] at this

/-- Move c/2 pebbles across an edge from a pile of c. -/
theorem Gen.step_half {v w : V} (h : G.Adj v w) (c : ℕ) :
    Gen G (Pi.single v c) (Pi.single w (c / 2)) :=
  (Gen.step_mul h (c / 2)).mono_left (single_mono v (Nat.mul_div_le c 2))

/-- Along a walk of length m, 2^m * c pebbles at the start give c at the end. -/
theorem Gen.path (p : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (p i) (p (i + 1))) (c : ℕ) :
    Gen G (Pi.single (p 0) (2 ^ m * c)) (Pi.single (p m) c) := by
  induction m generalizing c with
  | zero => simpa using Gen.refl (G := G) (Pi.single (p 0) c)
  | succ m ih =>
    have h1 := ih (fun i hi => hadj i (by omega)) (2 * c)
    have h2 := Gen.step_mul (hadj m (by omega)) c
    rw [show 2 ^ (m + 1) * c = 2 ^ m * (2 * c) by ring]
    exact h1.trans h2

/-- Supply along a walk of length m when one pebble already sits at position i. -/
theorem Gen.path_with (p : ℕ → V) (m i : ℕ) (hi : i ≤ m)
    (hadj : ∀ j < m, G.Adj (p j) (p (j + 1))) :
    Gen G (Pi.single (p 0) (2 ^ m - 2 ^ i) + Pi.single (p i) 1) (Pi.single (p m) 1) := by
  have e : 2 ^ m - 2 ^ i = 2 ^ i * (2 ^ (m - i) - 1) := by
    rw [Nat.mul_sub, mul_one, ← pow_add, Nat.add_sub_cancel' hi]
  have h1 := Gen.path (G := G) p i (fun j hj => hadj j (by omega)) (2 ^ (m - i) - 1)
  have h2 := Gen.path (G := G) (fun j => p (i + j)) (m - i)
    (fun j hj => by simpa [Nat.add_assoc] using hadj (i + j) (by omega)) 1
  simp only [add_zero, Nat.add_sub_cancel' hi, mul_one] at h2
  have h3 : (Pi.single (p i) (2 ^ (m - i) - 1) + Pi.single (p i) 1 : V → ℕ)
      = Pi.single (p i) (2 ^ (m - i)) := by
    rw [← single_add']; congr 1; have := Nat.one_le_two_pow (n := m - i); omega
  rw [e]
  have h4 := h1.add (Gen.refl (G := G) (Pi.single (p i) 1))
  rw [h3] at h4
  exact h4.trans h2

/-- Path collection: weight 2^(m-i) at position i, target at position 0. -/
theorem Gen.collect (q : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (q (i + 1)) (q i))
    (c : ℕ → ℕ) (hc : 2 ^ m ≤ ∑ i ∈ range (m + 1), c i * 2 ^ (m - i)) :
    Gen G (∑ i ∈ range (m + 1), Pi.single (q i) (c i)) (Pi.single (q 0) 1) := by
  induction m generalizing c with
  | zero =>
    simp only [zero_add, range_one, sum_singleton, pow_zero, mul_one, Nat.sub_self] at hc ⊢
    exact Gen.of_le (single_mono _ hc)
  | succ m ih =>
    set c' : ℕ → ℕ := fun i => c i + if i = m then c (m + 1) / 2 else 0 with hc'
    have hsum : ∑ i ∈ range (m + 1), (Pi.single (q i) (c' i) : V → ℕ)
        = ∑ i ∈ range (m + 1), Pi.single (q i) (c i) + Pi.single (q m) (c (m + 1) / 2) := by
      simp only [hc', single_add', Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    have hmove : Gen G (∑ i ∈ range (m + 1 + 1), Pi.single (q i) (c i))
        (∑ i ∈ range (m + 1), Pi.single (q i) (c' i)) := by
      rw [Finset.sum_range_succ, hsum]
      exact (Gen.refl _).add (Gen.step_half (hadj m (by omega)) _)
    refine hmove.trans (ih (fun i hi => hadj i (by omega)) c' ?_)
    have hS : ∑ i ∈ range (m + 1), c i * 2 ^ (m + 1 - i)
        = 2 * ∑ i ∈ range (m + 1), c i * 2 ^ (m - i) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i hi => ?_
      have : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [show m + 1 - i = (m - i) + 1 by omega, pow_succ]; ring
    have hS' : ∑ i ∈ range (m + 1), c' i * 2 ^ (m - i)
        = ∑ i ∈ range (m + 1), c i * 2 ^ (m - i) + c (m + 1) / 2 := by
      simp only [hc', add_mul, Finset.sum_add_distrib]
      congr 1
      rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hb; simp [hb]
      · intro h; simp at h
    rw [Finset.sum_range_succ, hS, Nat.sub_self, pow_zero, mul_one, pow_succ] at hc
    rw [hS']
    omega

/-- Restriction of a distribution to an injective walk. -/
theorem sum_single_le (B : V → ℕ) (q : ℕ → V) (m : ℕ)
    (hq : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), q i = q j → i = j) :
    (∑ i ∈ range (m + 1), Pi.single (q i) (B (q i)) : V → ℕ) ≤ B := by
  intro u
  rw [Finset.sum_apply]
  simp only [Pi.single_apply]
  rw [← Finset.sum_filter]
  by_cases h : ∃ i ∈ range (m + 1), u = q i
  · obtain ⟨i, hi, rfl⟩ := h
    rw [Finset.sum_eq_single i]
    · intro b hb hbi
      simp only [Finset.mem_filter] at hb
      exact absurd (hq i hi b hb.1 hb.2) (Ne.symm hbi)
    · intro h; simp at h; exact absurd hi (by simpa using h)
  · push Not at h
    rw [Finset.sum_eq_zero]
    · exact Nat.zero_le _
    · intro i hi; simp only [Finset.mem_filter] at hi; exact absurd hi.2 (h i hi.1)

/-- Potential of a distribution along a walk with target q 0. -/
def pot (q : ℕ → V) (m : ℕ) (B : V → ℕ) : ℕ := ∑ i ∈ range (m + 1), B (q i) * 2 ^ (m - i)

theorem solves_of_pot (q : ℕ → V) (m : ℕ) (hadj : ∀ i < m, G.Adj (q (i + 1)) (q i))
    (hq : ∀ i ∈ range (m + 1), ∀ j ∈ range (m + 1), q i = q j → i = j)
    (B : V → ℕ) (h : 2 ^ m ≤ pot q m B) : Gen G B (Pi.single (q 0) 1) :=
  (Gen.collect q m hadj (fun i => B (q i)) h).mono_left (sum_single_le B q m hq)

theorem pot_add (q : ℕ → V) (m : ℕ) (A B : V → ℕ) : pot q m (A + B) = pot q m A + pot q m B := by
  simp [pot, add_mul, Finset.sum_add_distrib]

theorem pot_sum {ι : Type*} (s : Finset ι) (q : ℕ → V) (m : ℕ) (A : ι → V → ℕ) :
    pot q m (∑ i ∈ s, A i) = ∑ i ∈ s, pot q m (A i) := by
  unfold pot
  simp only [Finset.sum_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem pot_single_ge (q : ℕ → V) (m i : ℕ) (hi : i ≤ m) (c : ℕ) :
    c * 2 ^ (m - i) ≤ pot q m (Pi.single (q i) c) := by
  unfold pot
  have := Finset.single_le_sum (f := fun j => (Pi.single (q i) c : V → ℕ) (q j) * 2 ^ (m - j))
    (fun j _ => Nat.zero_le _) (Finset.mem_range.mpr (Nat.lt_succ_of_le hi))
  simpa using this

theorem gen_single_iff_solves (A : V → ℕ) (t : V) : Gen G A (Pi.single t 1) ↔ Solves G A t := by
  constructor
  · rintro ⟨B, h, hB⟩; exact ⟨B, h, by simpa using hB t⟩
  · rintro ⟨B, h, hB⟩
    refine ⟨B, h, fun u => ?_⟩
    by_cases hu : u = t
    · subst hu; simpa using hB
    · simp [hu]

end Peb3







/-!
# Section 3: the factor graph H, every root

Abstract hypotheses (Hyp) on a finite graph with a level function, which the
concrete graph H of COUNTEREXAMPLE.md satisfies:
* levels 0..D, level 0 is only x, level D is only s;
* adjacent vertices: lev v ≤ lev u + 1;
* on each level 2..D-1 distinct vertices are adjacent;
* every vertex lies on a layered x-s walk;
* hub (u_{p*} on level L-1): every vertex on levels L..D-1 lies on a layered x-s walk through hub;
* 3 N^2 < 2^(L-1), 2 ≤ L, 2L ≤ D.
-/

open Finset

namespace Peb3

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] [DecidableEq V]

/-- p j is on level j for j ≤ D, and consecutive vertices are adjacent. -/
def IsLayered (G : SimpleGraph V) (lev : V → ℕ) (D : ℕ) (p : ℕ → V) : Prop :=
  (∀ j, j ≤ D → lev (p j) = j) ∧ (∀ j, j < D → G.Adj (p j) (p (j + 1)))

structure Hyp (G : SimpleGraph V) (lev : V → ℕ) (x s hub : V) (D L : ℕ) : Prop where
  lev_x : lev x = 0
  lev_s : lev s = D
  lev_le : ∀ v, lev v ≤ D
  eq_x : ∀ v, lev v = 0 → v = x
  eq_s : ∀ v, lev v = D → v = s
  adj_lev : ∀ u v, G.Adj u v → lev v ≤ lev u + 1
  clique : ∀ u v, 2 ≤ lev u → lev u < D → lev u = lev v → u ≠ v → G.Adj u v
  path : ∀ v, ∃ p, IsLayered G lev D p ∧ p (lev v) = v
  hub_lev : lev hub = L - 1
  hub_path : ∀ v, L ≤ lev v → lev v < D →
    ∃ p, IsLayered G lev D p ∧ p (lev v) = v ∧ p (L - 1) = hub
  two_le_L : 2 ≤ L
  twoL_le_D : 2 * L ≤ D
  card_bound : 3 * (Fintype.card V) ^ 2 < 2 ^ (L - 1)

/-- Where the pebbles of u are sent, relative to a layered walk p. -/
def route (lev : V → ℕ) (p : ℕ → V) (toX : Bool) (C : V → ℕ) (u : V) : V → ℕ :=
  if p (lev u) = u then Pi.single u (C u)
  else if 2 ≤ lev u then Pi.single (p (lev u)) (C u / 2)
  else if toX then Pi.single (p 0) (C u / 2)
  else Pi.single (p 2) (C u / 4)

theorem key_arith (C ψ e E a : ℕ) (ha : a ≤ 2) (hE : e + a ≤ E) (h : C / 2 ^ a * 2 ^ E ≤ ψ) :
    2 ^ e * C ≤ ψ + 3 * 2 ^ e := by
  have h1 : C / 2 ^ a * 2 ^ (e + a) ≤ ψ :=
    le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hE)) h
  have hpos : 0 < 2 ^ a := pow_pos (by norm_num) a
  have h2 : C ≤ 2 ^ a * (C / 2 ^ a) + (2 ^ a - 1) := by
    have := Nat.div_add_mod C (2 ^ a)
    have := Nat.mod_lt C hpos
    omega
  have h3 : 2 ^ a ≤ 4 := by
    calc 2 ^ a ≤ 2 ^ 2 := Nat.pow_le_pow_right (by norm_num) ha
      _ = 4 := by norm_num
  have h4 : 2 ^ e * C ≤ 2 ^ e * (2 ^ a * (C / 2 ^ a) + (2 ^ a - 1)) := Nat.mul_le_mul_left _ h2
  rw [pow_add] at h1
  have h5 : 2 ^ e * (2 ^ a - 1) ≤ 2 ^ e * 3 := Nat.mul_le_mul_left _ (by omega)
  nlinarith [h1, h4, h5]

variable {G : SimpleGraph V} {lev : V → ℕ} {x s hub : V} {D L : ℕ}

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem D_ge : 4 ≤ D := by have := H.two_le_L; have := H.twoL_le_D; omega

theorem p_zero {p : ℕ → V} (hp : IsLayered G lev D p) : p 0 = x :=
  H.eq_x _ (hp.1 0 (Nat.zero_le _))

theorem p_D {p : ℕ → V} (hp : IsLayered G lev D p) : p D = s := H.eq_s _ (hp.1 D le_rfl)

theorem card_pos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩

theorem three_N_lt : 3 * Fintype.card V < 2 ^ (L - 1) := by
  have h1 := H.card_bound
  have h2 := H.card_pos
  have : Fintype.card V ≤ Fintype.card V ^ 2 := by nlinarith
  omega

theorem twelve_N_le : 12 * Fintype.card V ≤ 2 ^ D := by
  have h := H.three_N_lt
  have : 2 ^ (L - 1) * 4 ≤ 2 ^ D := by
    rw [show (4 : ℕ) = 2 ^ 2 by norm_num, ← pow_add]
    exact Nat.pow_le_pow_right (by norm_num) (by have := H.two_le_L; have := H.twoL_le_D; omega)
  omega

theorem lev_one_of_off {p : ℕ → V} (hp : IsLayered G lev D p) {u : V} (hu : p (lev u) ≠ u)
    (h2 : lev u < 2) : lev u = 1 := by
  by_contra hne
  have h0 : lev u = 0 := by omega
  apply hu
  rw [h0, H.p_zero hp, H.eq_x u h0]

theorem lev_lt_of_off {p : ℕ → V} (hp : IsLayered G lev D p) {u : V} (hu : p (lev u) ≠ u) :
    lev u < D := by
  rcases (H.lev_le u).lt_or_eq with h | h
  · exact h
  · exfalso; apply hu; rw [h, H.p_D hp, H.eq_s u h]

theorem route_gen {p : ℕ → V} (hp : IsLayered G lev D p) (toX : Bool) (C : V → ℕ) (u : V) :
    Gen G (Pi.single u (C u)) (route lev p toX C u) := by
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]; exact Gen.refl _
  simp only [h1, ↓reduceIte]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have hadj : G.Adj u (p (lev u)) :=
      H.clique u (p (lev u)) h2 hlt (hp.1 _ (H.lev_le u)).symm (Ne.symm h1)
    exact Gen.step_half hadj _
  simp only [h2, ↓reduceIte]
  have hl1 : lev u = 1 := H.lev_one_of_off hp h1 (by omega)
  obtain ⟨pu, hpu, hpuu⟩ := H.path u
  rw [hl1] at hpuu
  have hD := H.D_ge
  cases toX
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have huw : G.Adj u (pu 2) := by rw [← hpuu]; exact hpu.2 1 (by omega)
    have hw2 : lev (pu 2) = 2 := hpu.1 2 (by omega)
    have hp2 : lev (p 2) = 2 := hp.1 2 (by omega)
    have g1 : Gen G (Pi.single u (C u)) (Pi.single (pu 2) (C u / 2)) := Gen.step_half huw _
    by_cases hw : pu 2 = p 2
    · rw [← hw]; exact g1.mono_right (single_mono _ (by omega))
    · have hadj : G.Adj (pu 2) (p 2) :=
        H.clique (pu 2) (p 2) (by omega) (by omega) (by rw [hw2, hp2]) hw
      have g2 := Gen.step_half hadj (C u / 2)
      rw [show C u / 2 / 2 = C u / 4 by omega] at g2
      exact g1.trans g2
  · simp only [↓reduceIte]
    have hux : G.Adj u (p 0) := by
      rw [H.p_zero hp, ← H.p_zero hpu, ← hpuu]; exact (hpu.2 0 (by omega)).symm
    exact Gen.step_half hux _

theorem gen_routes {p : ℕ → V} (hp : IsLayered G lev D p) (toX : Bool) (C : V → ℕ) :
    Gen G C (∑ u, route lev p toX C u) := by
  have := Gen.sum (G := G) Finset.univ (fun u => Pi.single u (C u)) (route lev p toX C)
    (fun u _ => H.route_gen hp toX C u)
  rwa [Finset.univ_sum_single] at this

end Hyp

/-! ## 3.1: roots on levels 1..D-1 -/

/-- Two-sided potential around position k of a layered walk p. -/
def psi (p : ℕ → V) (D k : ℕ) (B : V → ℕ) : ℕ :=
  2 ^ (D - k) * pot (fun i => p (k - i)) k B + 2 ^ k * pot (fun i => p (k + i)) (D - k) B

theorem psi_sum (p : ℕ → V) (D k : ℕ) {ι : Type*} (S : Finset ι) (A : ι → V → ℕ) :
    psi p D k (∑ i ∈ S, A i) = ∑ i ∈ S, psi p D k (A i) := by
  simp only [psi, pot_sum, Finset.mul_sum, Finset.sum_add_distrib]

theorem psi_single_left (p : ℕ → V) (D k j c : ℕ) (hj : j ≤ k) :
    c * 2 ^ (D - k + j) ≤ psi p D k (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (k - i)) k (k - j) (by omega) c
  simp only [show k - (k - j) = j by omega] at h
  calc c * 2 ^ (D - k + j) = 2 ^ (D - k) * (c * 2 ^ j) := by rw [pow_add]; ring
    _ ≤ 2 ^ (D - k) * pot (fun i => p (k - i)) k (Pi.single (p j) c) := Nat.mul_le_mul_left _ h
    _ ≤ psi p D k (Pi.single (p j) c) := Nat.le_add_right _ _

theorem psi_single_right (p : ℕ → V) (D k j c : ℕ) (hkj : k ≤ j) (hjD : j ≤ D) :
    c * 2 ^ (D + k - j) ≤ psi p D k (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (k + i)) (D - k) (j - k) (by omega) c
  simp only [show k + (j - k) = j by omega, show D - k - (j - k) = D - j by omega] at h
  calc c * 2 ^ (D + k - j) = 2 ^ k * (c * 2 ^ (D - j)) := by
        rw [show D + k - j = k + (D - j) by omega, pow_add]; ring
    _ ≤ 2 ^ k * pot (fun i => p (k + i)) (D - k) (Pi.single (p j) c) := Nat.mul_le_mul_left _ h
    _ ≤ psi p D k (Pi.single (p j) c) := Nat.le_add_left _ _

/-- A pebble pile on position j counts with exponent at least e + (gap) in psi. -/
theorem psi_single_ge (p : ℕ → V) (D k j c E : ℕ) (hjD : j ≤ D)
    (hl : j ≤ k → E ≤ D - k + j) (hr : k ≤ j → E ≤ D + k - j) :
    c * 2 ^ E ≤ psi p D k (Pi.single (p j) c) := by
  rcases le_total j k with h | h
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hl h)))
      (psi_single_left p D k j c h)
  · exact le_trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (hr h)))
      (psi_single_right p D k j c h hjD)

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem psi_route {p : ℕ → V} (hp : IsLayered G lev D p) (k : ℕ) (hk1 : 1 ≤ k) (_hkD : k ≤ D - 1)
    (toX : Bool) (hmode : (toX = true ∧ k = 1) ∨ (toX = false ∧ 2 ≤ k)) (C : V → ℕ) (u : V) :
    2 ^ (min k (D - k)) * C u ≤ psi p D k (route lev p toX C u) + 3 * 2 ^ (min k (D - k)) := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := psi_single_ge p D k (lev u) (C u) (min k (D - k)) hle (by omega) (by omega)
    rw [h1] at h
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k)) 0 (by norm_num) (by omega)
      (by simpa using h)
  simp only [h1, ↓reduceIte]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have h := psi_single_ge p D k (lev u) (C u / 2) (min k (D - k) + 1) hle (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 1) 1 (by norm_num) (by omega)
      (by simpa using h)
  simp only [h2, ↓reduceIte]
  rcases hmode with ⟨rfl, hk⟩ | ⟨rfl, hk⟩
  · simp only [↓reduceIte]
    have h := psi_single_ge p D k 0 (C u / 2) (min k (D - k) + 1) (by omega) (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 1) 1 (by norm_num) (by omega)
      (by simpa using h)
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have h := psi_single_ge p D k 2 (C u / 4) (min k (D - k) + 2) (by omega) (by omega) (by omega)
    exact key_arith (C u) _ (min k (D - k)) (min k (D - k) + 2) 2 (by norm_num) (by omega)
      (by simpa using h)

/-- Section 3.1: with 2^D pebbles any root on levels 1..D-1 can be reached. -/
theorem solves_mid (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (t : V) (ht1 : 1 ≤ lev t)
    (ht2 : lev t ≤ D - 1) : Solves G C t := by
  obtain ⟨p, hp, hpt⟩ := H.path t
  have hD := H.D_ge
  have h12 := H.twelve_N_le
  have hN := H.card_pos
  generalize hk : lev t = k at hpt ht1 ht2
  set toX : Bool := decide (k = 1) with htoX
  have hmode : (toX = true ∧ k = 1) ∨ (toX = false ∧ 2 ≤ k) := by
    by_cases h : k = 1
    · left; simp [htoX, h]
    · right; simp [htoX, h]; omega
  set B := ∑ u, route lev p toX C u with hB
  have hgen : Gen G C B := H.gen_routes hp toX C
  have hsum : 2 ^ (min k (D - k)) * 2 ^ D
      ≤ psi p D k B + 3 * 2 ^ (min k (D - k)) * Fintype.card V := by
    have h := Finset.sum_le_sum
      (fun u (_ : u ∈ Finset.univ) => H.psi_route hp k ht1 ht2 toX hmode C u)
    rw [← Finset.mul_sum, hC, Finset.sum_add_distrib, ← psi_sum, Finset.sum_const,
      Finset.card_univ, smul_eq_mul] at h
    linarith
  have hadjL : ∀ i < k, G.Adj ((fun i => p (k - i)) (i + 1)) ((fun i => p (k - i)) i) := by
    intro i hi
    have := hp.2 (k - (i + 1)) (by omega)
    rw [show k - (i + 1) + 1 = k - i by omega] at this
    exact this
  have hinjL : ∀ i ∈ range (k + 1), ∀ j ∈ range (k + 1),
      (fun i => p (k - i)) i = (fun i => p (k - i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (k - i) (by omega)
    have h2 := hp.1 (k - j) (by omega)
    simp only at h
    rw [h] at h1; omega
  have hadjR : ∀ i < D - k, G.Adj ((fun i => p (k + i)) (i + 1)) ((fun i => p (k + i)) i) := by
    intro i hi
    have := hp.2 (k + i) (by omega)
    exact this.symm
  have hinjR : ∀ i ∈ range (D - k + 1), ∀ j ∈ range (D - k + 1),
      (fun i => p (k + i)) i = (fun i => p (k + i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (k + i) (by omega)
    have h2 := hp.1 (k + j) (by omega)
    simp only at h
    rw [h] at h1; omega
  by_cases hL : 2 ^ k ≤ pot (fun i => p (k - i)) k B
  · have := solves_of_pot (fun i => p (k - i)) k hadjL hinjL B hL
    simp only [Nat.sub_zero, hpt] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  by_cases hR : 2 ^ (D - k) ≤ pot (fun i => p (k + i)) (D - k) B
  · have := solves_of_pot (fun i => p (k + i)) (D - k) hadjR hinjR B hR
    simp only [Nat.add_zero, hpt] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  exfalso
  push Not at hL hR
  set a := pot (fun i => p (k - i)) k B
  set b := pot (fun i => p (k + i)) (D - k) B
  set N := Fintype.card V
  have hpsi : psi p D k B = 2 ^ (D - k) * a + 2 ^ k * b := rfl
  rw [hpsi] at hsum
  have hQ : 2 ^ D = 2 ^ (D - k) * 2 ^ k := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have ha : 2 ^ (D - k) * (a + 1) ≤ 2 ^ D := by rw [hQ]; exact Nat.mul_le_mul_left _ hL
  have hb : 2 ^ k * (b + 1) ≤ 2 ^ D := by rw [hQ, mul_comm (2 ^ (D - k))]; exact Nat.mul_le_mul_left _ hR
  rcases (show k = 1 ∨ k = D - 1 ∨ (2 ≤ k ∧ k ≤ D - 2) by omega) with hk1 | hk1 | ⟨hk2, hk3⟩
  · -- root on level 1
    subst hk1
    have he : min 1 (D - 1) = 1 := by omega
    rw [he] at hsum
    have ha1 : a ≤ 1 := by simpa using Nat.lt_succ_iff.mp (by simpa using hL)
    have hP : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ']; congr 1; omega
    have h3 : 2 ^ (D - 1) * a ≤ 2 ^ (D - 1) * 1 := Nat.mul_le_mul_left _ ha1
    nlinarith
  · -- root on level D-1
    subst hk1
    have he : min (D - 1) (D - (D - 1)) = 1 := by omega
    rw [he] at hsum
    have hb1 : b ≤ 1 := by
      have : D - (D - 1) = 1 := by omega
      rw [this] at hR; omega
    have hP : 2 ^ D = 2 * 2 ^ (D - 1) := by
      rw [← pow_succ']; congr 1; omega
    have hDD : D - (D - 1) = 1 := by omega
    rw [hDD] at hsum ha
    have h3 : 2 ^ (D - 1) * b ≤ 2 ^ (D - 1) * 1 := Nat.mul_le_mul_left _ hb1
    nlinarith
  · -- middle levels
    have he : 2 ≤ min k (D - k) := by omega
    have hE : 4 ≤ 2 ^ (min k (D - k)) := by
      calc 4 = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (min k (D - k)) := Nat.pow_le_pow_right (by norm_num) he
    obtain ⟨R, hRQ⟩ : ∃ R, 2 ^ D = R + 3 * N := ⟨2 ^ D - 3 * N, by omega⟩
    rw [hRQ] at hsum ha hb h12
    have h5 : 4 * R ≤ 2 ^ (min k (D - k)) * R := Nat.mul_le_mul_right R hE
    nlinarith

end Hyp

/-! ## 3.2: the two ends -/

theorem sum_single_const {ι : Type*} (S : Finset ι) (a : V) (f : ι → ℕ) :
    ∑ i ∈ S, (Pi.single a (f i) : V → ℕ) = Pi.single a (∑ i ∈ S, f i) := by
  funext u
  rw [Finset.sum_apply]
  by_cases h : u = a
  · subst h; simp
  · simp [h]

theorem potS_single (p : ℕ → V) (D j c : ℕ) (hj : j ≤ D) :
    c * 2 ^ j ≤ pot (fun i => p (D - i)) D (Pi.single (p j) c) := by
  have h := pot_single_ge (fun i => p (D - i)) D (D - j) (by omega) c
  simpa only [show D - (D - j) = j by omega] using h

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

theorem potS_route {p : ℕ → V} (_hp : IsLayered G lev D p) (v : V) (hv : p (lev v) = v)
    (C : V → ℕ) (u : V) :
    C u + (if u = v then (2 ^ lev v - 1) * C v else 0)
      ≤ pot (fun i => p (D - i)) D (route lev p false C u) + 3 := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := potS_single p D (lev u) (C u) hle
    rw [h1] at h
    have hpow : 1 ≤ 2 ^ lev u := Nat.one_le_two_pow
    have hcu : C u ≤ C u * 2 ^ lev u := Nat.le_mul_of_pos_right _ hpow
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have e : C u + (2 ^ lev u - 1) * C u = C u * 2 ^ lev u := by
        rw [Nat.sub_mul, one_mul, mul_comm (2 ^ lev u)]; omega
      omega
    · simp only [huv, ↓reduceIte]; omega
  have huv : u ≠ v := by rintro rfl; exact h1 hv
  simp only [h1, huv, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have h := potS_single p D (lev u) (C u / 2) hle
    have := key_arith (C u) _ 0 (lev u) 1 (by norm_num) (by omega) (by simpa using h)
    simpa using this
  simp only [h2, Bool.false_eq_true, ↓reduceIte]
  have h := potS_single p D 2 (C u / 4) (by omega)
  have := key_arith (C u) _ 0 2 2 (by norm_num) (by omega) (by simpa using h)
  simpa using this

theorem potX_route {p : ℕ → V} (hp : IsLayered G lev D p) (v : V) (hv : p (lev v) = v)
    (C : V → ℕ) (u : V) :
    C u + (if u = v then (2 ^ (D - lev v) - 1) * C v else 0)
      ≤ pot p D (route lev p true C u) + 3 := by
  have hD := H.D_ge
  have hle := H.lev_le u
  unfold route
  by_cases h1 : p (lev u) = u
  · simp only [h1, ↓reduceIte]
    have h := pot_single_ge p D (lev u) hle (C u)
    rw [h1] at h
    have hpow : 1 ≤ 2 ^ (D - lev u) := Nat.one_le_two_pow
    have hcu : C u ≤ C u * 2 ^ (D - lev u) := Nat.le_mul_of_pos_right _ hpow
    by_cases huv : u = v
    · subst huv
      simp only [↓reduceIte]
      have e : C u + (2 ^ (D - lev u) - 1) * C u = C u * 2 ^ (D - lev u) := by
        rw [Nat.sub_mul, one_mul, mul_comm (2 ^ (D - lev u))]; omega
      omega
    · simp only [huv, ↓reduceIte]; omega
  have huv : u ≠ v := by rintro rfl; exact h1 hv
  simp only [h1, huv, ↓reduceIte, add_zero]
  by_cases h2 : 2 ≤ lev u
  · simp only [h2, ↓reduceIte]
    have hlt := H.lev_lt_of_off hp h1
    have h := pot_single_ge p D (lev u) hle (C u / 2)
    have := key_arith (C u) _ 0 (D - lev u) 1 (by norm_num) (by omega) (by simpa using h)
    simpa using this
  simp only [h2, ↓reduceIte]
  have h := pot_single_ge p D 0 (by omega) (C u / 2)
  have := key_arith (C u) _ 0 D 1 (by norm_num) (by omega) (by simpa using h)
  simpa using this

/-- Section 3.2, root s: every vertex v satisfies (2^lev v - 1) C(v) < 3N. -/
theorem bound_s (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hns : ¬ Solves G C s) (v : V) :
    (2 ^ lev v - 1) * C v < 3 * Fintype.card V := by
  obtain ⟨p, hp, hpv⟩ := H.path v
  have hD := H.D_ge
  have hgen := H.gen_routes hp false C
  have hadj : ∀ i < D, G.Adj ((fun i => p (D - i)) (i + 1)) ((fun i => p (D - i)) i) := by
    intro i hi
    have := hp.2 (D - (i + 1)) (by omega)
    rw [show D - (i + 1) + 1 = D - i by omega] at this
    exact this
  have hinj : ∀ i ∈ range (D + 1), ∀ j ∈ range (D + 1),
      (fun i => p (D - i)) i = (fun i => p (D - i)) j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 (D - i) (by omega)
    have h2 := hp.1 (D - j) (by omega)
    simp only at h
    rw [h] at h1; omega
  have hlt : pot (fun i => p (D - i)) D (∑ u, route lev p false C u) < 2 ^ D := by
    by_contra h
    push Not at h
    apply hns
    have := solves_of_pot _ D hadj hinj _ h
    simp only [Nat.sub_zero, H.p_D hp] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  have h := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => H.potS_route hp v hpv C u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pot_sum, hC] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  omega

/-- Section 3.2, root x: every vertex v satisfies (2^(D - lev v) - 1) C(v) < 3N. -/
theorem bound_x (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hnx : ¬ Solves G C x) (v : V) :
    (2 ^ (D - lev v) - 1) * C v < 3 * Fintype.card V := by
  obtain ⟨p, hp, hpv⟩ := H.path v
  have hD := H.D_ge
  have hgen := H.gen_routes hp true C
  have hadj : ∀ i < D, G.Adj (p (i + 1)) (p i) := fun i hi => (hp.2 i hi).symm
  have hinj : ∀ i ∈ range (D + 1), ∀ j ∈ range (D + 1), p i = p j → i = j := by
    intro i hi j hj h
    simp only [Finset.mem_range] at hi hj
    have h1 := hp.1 i (by omega)
    have h2 := hp.1 j (by omega)
    rw [h] at h1; omega
  have hlt : pot p D (∑ u, route lev p true C u) < 2 ^ D := by
    by_contra h
    push Not at h
    apply hnx
    have := solves_of_pot p D hadj hinj _ h
    rw [H.p_zero hp] at this
    exact (gen_single_iff_solves _ _).mp (hgen.trans this)
  have h := Finset.sum_le_sum (fun u (_ : u ∈ Finset.univ) => H.potX_route hp v hpv C u)
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← pot_sum, hC] at h
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.sum_const,
    Finset.card_univ, smul_eq_mul] at h
  omega

theorem sum_erase_lt (C : V → ℕ) (a : V) (hb : ∀ v, v ≠ a → C v < 3 * Fintype.card V) :
    ∑ v ∈ Finset.univ.erase a, C v < 3 * Fintype.card V ^ 2 := by
  have hN := H.card_pos
  have h1 : ∑ v ∈ Finset.univ.erase a, C v ≤ ∑ v ∈ Finset.univ.erase a, 3 * Fintype.card V :=
    Finset.sum_le_sum fun v hv => (hb v (Finset.ne_of_mem_erase hv)).le
  rw [Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ,
    smul_eq_mul] at h1
  have h2 : (Fintype.card V - 1) * (3 * Fintype.card V) < 3 * Fintype.card V ^ 2 := by
    obtain ⟨k, hk⟩ : ∃ k, Fintype.card V = k + 1 := ⟨Fintype.card V - 1, by omega⟩
    rw [hk, Nat.add_sub_cancel]; nlinarith
  omega

/-- Section 3.2 for the root s: an unsolvable distribution of 2^D pebbles has fewer than
3N^2 pebbles off x, and all of them on levels at most L-2. -/
theorem reduce_s (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (hns : ¬ Solves G C s) :
    (∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2) ∧
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) := by
  have hb := H.bound_s C hC hns
  have h3N := H.three_N_lt
  have hlev1 : ∀ v, v ≠ x → 1 ≤ 2 ^ lev v - 1 := by
    intro v hv
    have : lev v ≠ 0 := fun h => hv (H.eq_x v h)
    have : 2 ≤ 2 ^ lev v := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ lev v := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  refine ⟨H.sum_erase_lt C x fun v hv => ?_, fun v hv hpos => ?_⟩
  · have := hb v
    have h1 : C v ≤ (2 ^ lev v - 1) * C v := Nat.le_mul_of_pos_left _ (hlev1 v hv)
    omega
  · have := hb v
    have h1 : 2 ^ lev v - 1 ≤ (2 ^ lev v - 1) * C v := Nat.le_mul_of_pos_right _ hpos
    have h2 : 2 ^ lev v < 2 ^ (L - 1) := by omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    have := H.two_le_L
    omega

/-- Section 3.2 for the root x: 2^D pebbles always reach x. -/
theorem solves_x (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) : Solves G C x := by
  by_contra hnx
  have hb := H.bound_x C hC hnx
  have h3N := H.three_N_lt
  have hD := H.D_ge
  have hL2 := H.two_le_L
  have hLD := H.twoL_le_D
  have hcv : ∀ v, v ≠ s → C v < 3 * Fintype.card V := by
    intro v hv
    have hlt : lev v < D := lt_of_le_of_ne (H.lev_le v) fun h => hv (H.eq_s v h)
    have : 2 ≤ 2 ^ (D - lev v) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (D - lev v) := Nat.pow_le_pow_right (by norm_num) (by omega)
    have := hb v
    have h1 : C v ≤ (2 ^ (D - lev v) - 1) * C v := Nat.le_mul_of_pos_left _ (by omega)
    omega
  have hlev : ∀ v, v ≠ s → 0 < C v → L ≤ lev v ∧ lev v < D := by
    intro v hv hpos
    have hlt : lev v < D := lt_of_le_of_ne (H.lev_le v) fun h => hv (H.eq_s v h)
    have := hb v
    have h1 : 2 ^ (D - lev v) - 1 ≤ (2 ^ (D - lev v) - 1) * C v :=
      Nat.le_mul_of_pos_right _ hpos
    have h2 : 2 ^ (D - lev v) < 2 ^ (L - 1) := by omega
    have h3 := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h2
    omega
  set N := Fintype.card V with hNdef
  set S := Finset.univ.erase s with hS
  set M := ∑ v ∈ S, C v with hMdef
  have hM : M < 3 * N ^ 2 := H.sum_erase_lt C s hcv
  have hM2 : M ≤ 2 ^ (L - 1) := by
    have hcb : 3 * N ^ 2 < 2 ^ (L - 1) := H.card_bound
    omega
  set F := 2 ^ (D - L + 1) with hF
  have hFL : F * 2 ^ (L - 1) = 2 ^ D := by
    rw [hF, ← pow_add]; congr 1; omega
  -- a layered walk through hub, read backwards from s
  have hwalk : ∀ p : ℕ → V, IsLayered G lev D p →
      ∀ j < D - L + 1, G.Adj ((fun j => p (D - j)) j) ((fun j => p (D - j)) (j + 1)) := by
    intro p hp j hj
    have := hp.2 (D - (j + 1)) (by omega)
    rw [show D - (j + 1) + 1 = D - j by omega] at this
    exact this.symm
  -- one supply per pebble off s
  have hsup : ∀ v ∈ S, Gen G (C v • (Pi.single s (F - 2 ^ (D - lev v)) + Pi.single v 1))
      (C v • Pi.single hub 1) := by
    intro v hv
    by_cases h0 : C v = 0
    · rw [h0, zero_smul, zero_smul]; exact Gen.refl _
    obtain ⟨hL1, hL2⟩ := hlev v (Finset.ne_of_mem_erase hv) (Nat.pos_of_ne_zero h0)
    obtain ⟨p, hp, hpv, hph⟩ := H.hub_path v hL1 hL2
    have := Gen.path_with (G := G) (fun j => p (D - j)) (D - L + 1) (D - lev v) (by omega)
      (hwalk p hp)
    simp only [Nat.sub_zero, H.p_D hp, show D - (D - lev v) = lev v by omega, hpv,
      show D - (D - L + 1) = L - 1 by omega, hph] at this
    exact this.nsmul _
  have g1 := Gen.sum S _ _ hsup
  simp only [smul_add, nsmul_single, mul_one, Finset.sum_add_distrib, sum_single_const] at g1
  -- the remaining supplies use s only
  obtain ⟨ph, hph, hphh⟩ := H.path hub
  rw [H.hub_lev] at hphh
  have g2 := Gen.path (G := G) (fun j => ph (D - j)) (D - L + 1) (hwalk ph hph) (2 ^ (L - 1) - M)
  simp only [Nat.sub_zero, H.p_D hph, show D - (D - L + 1) = L - 1 by omega, hphh] at g2
  rw [← hF] at g2
  -- from hub down to x
  have g3 := Gen.path (G := G) (fun j => ph (L - 1 - j)) (L - 1) (fun j hj => by
      have := hph.2 (L - 1 - (j + 1)) (by omega)
      rw [show L - 1 - (j + 1) + 1 = L - 1 - j by omega] at this
      exact this.symm) 1
  simp only [Nat.sub_zero, hphh, Nat.sub_self, H.p_zero hph, mul_one] at g3
  have g12 := g1.add g2
  rw [add_assoc, ← single_add', Nat.add_sub_cancel' hM2] at g12
  have hfin := g12.trans g3
  -- the distribution used is below C
  have hsplit : Pi.single s (C s) + ∑ v ∈ S, Pi.single v (C v) = C := by
    have := Finset.add_sum_erase Finset.univ (fun v => (Pi.single v (C v) : V → ℕ))
      (Finset.mem_univ s)
    rw [hS, this, Finset.univ_sum_single]
  have hCs : C s + M = 2 ^ D := by
    rw [hMdef, hS, Finset.add_sum_erase _ _ (Finset.mem_univ s), hC]
  have hT1 : ∑ v ∈ S, C v * (F - 2 ^ (D - lev v)) + M ≤ M * F := by
    rw [hMdef, ← Finset.sum_add_distrib, Finset.sum_mul]
    refine Finset.sum_le_sum fun v _ => ?_
    have h1 : 1 ≤ 2 ^ (D - lev v) := Nat.one_le_two_pow
    have h2 : 1 ≤ F := Nat.one_le_two_pow
    have h3 : F - 2 ^ (D - lev v) + 1 ≤ F := by omega
    calc C v * (F - 2 ^ (D - lev v)) + C v = C v * (F - 2 ^ (D - lev v) + 1) := by ring
      _ ≤ C v * F := Nat.mul_le_mul_left _ h3
  have hT2 : M * F + F * (2 ^ (L - 1) - M) = 2 ^ D := by
    rw [mul_comm M F, ← mul_add, Nat.add_sub_cancel' hM2, hFL]
  have hle : Pi.single s (∑ v ∈ S, C v * (F - 2 ^ (D - lev v)))
      + (∑ v ∈ S, Pi.single v (C v) + Pi.single s (F * (2 ^ (L - 1) - M))) ≤ C := by
    intro u
    have hu := congrFun hsplit u
    simp only [Pi.add_apply] at hu ⊢
    by_cases h : u = s
    · subst h; simp only [Pi.single_eq_same] at hu ⊢; omega
    · simp only [Pi.single_eq_of_ne h] at hu ⊢; omega
  exact hnx ((gen_single_iff_solves _ _).mp (hfin.mono_left hle))

/-! ## Lower bound -/

end Hyp

/-- Weighted count with weight 2^lev. -/
def wsum (lev : V → ℕ) (B : V → ℕ) : ℕ := ∑ v, B v * 2 ^ lev v

theorem wsum_add (lev : V → ℕ) (A B : V → ℕ) : wsum lev (A + B) = wsum lev A + wsum lev B := by
  simp [wsum, add_mul, Finset.sum_add_distrib]

theorem wsum_single (lev : V → ℕ) (a : V) (c : ℕ) : wsum lev (Pi.single a c) = c * 2 ^ lev a := by
  unfold wsum
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb; simp [hb]
  · intro h; exact absurd (Finset.mem_univ a) h

theorem step_wsum (hadj : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) {A B : V → ℕ}
    (h : Step G A B) : wsum lev B ≤ wsum lev A := by
  obtain ⟨v, w, hv, hvw, rfl⟩ := h
  have hne : v ≠ w := hvw.ne
  have e : (fun u => if u = w then A u + 1 else if u = v then A u - 2 else A u)
      + Pi.single v 2 = A + Pi.single w 1 := by
    funext u
    simp only [Pi.add_apply, Pi.single_apply]
    by_cases h1 : u = w
    · subst h1; simp [Ne.symm hne]
    · by_cases h2 : u = v
      · subst h2; simp [h1]; omega
      · simp [h1, h2]
  have := congrArg (wsum lev) e
  rw [wsum_add, wsum_add, wsum_single, wsum_single] at this
  have hl := hadj v w hvw
  have h2 : 2 ^ lev w ≤ 2 * 2 ^ lev v := by
    calc 2 ^ lev w ≤ 2 ^ (lev v + 1) := Nat.pow_le_pow_right (by norm_num) hl
      _ = 2 * 2 ^ lev v := by ring
  omega

theorem reach_wsum (hadj : ∀ u v, G.Adj u v → lev v ≤ lev u + 1) {A B : V → ℕ}
    (h : Reach G A B) : wsum lev B ≤ wsum lev A := by
  induction h with
  | refl => exact le_rfl
  | tail _ hs ih => exact le_trans (step_wsum hadj hs) ih

namespace Hyp

variable (H : Hyp G lev x s hub D L)
include H

/-- Fewer than 2^D pebbles on x never reach s. -/
theorem not_solves_lt (n : ℕ) (hn : n < 2 ^ D) : ¬ Solves G (Pi.single x n) s := by
  rintro ⟨B, hR, hB⟩
  have h1 := reach_wsum H.adj_lev hR
  rw [wsum_single, H.lev_x, pow_zero, mul_one] at h1
  have h2 : B s * 2 ^ lev s ≤ wsum lev B :=
    Finset.single_le_sum (f := fun v => B v * 2 ^ lev v) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ s)
  rw [H.lev_s] at h2
  have h3 : 2 ^ D ≤ B s * 2 ^ D := Nat.le_mul_of_pos_left _ hB
  omega

/-- Every root, given the statement of Sections 4-6 for the root s. -/
theorem solves_all
    (hS : ∀ C : V → ℕ, ∑ v, C v = 2 ^ D →
      ∑ v ∈ Finset.univ.erase x, C v < 3 * Fintype.card V ^ 2 →
      (∀ v, v ≠ x → 0 < C v → lev v ≤ L - 2) → Solves G C s)
    (C : V → ℕ) (hC : ∑ v, C v = 2 ^ D) (t : V) : Solves G C t := by
  rcases Nat.eq_zero_or_pos (lev t) with h0 | hpos
  · rw [H.eq_x t h0]; exact H.solves_x C hC
  by_cases hD : lev t = D
  · rw [H.eq_s t hD]
    by_contra hns
    obtain ⟨h1, h2⟩ := H.reduce_s C hC hns
    exact hns (hS C hC h1 h2)
  · exact H.solves_mid C hC t hpos (by have := H.lev_le t; omega)

end Hyp

end Peb3

/-! A family on 31 points plus a universal label 0.
The complementing rows have degrees 16, 8, 4, 2 and 1. -/
namespace SquarePebbling
open Finset
abbrev Label := Fin 32

def group (i : Label) : ℕ :=
  if i = 0 then 0 else if i < 2 then 1 else if i < 4 then 2 else
  if i < 8 then 3 else if i < 16 then 4 else 5

def pairs : Finset (Label × Label) := univ.filter fun ij => group ij.1 + group ij.2 = 6

def cost (i : Label) : ℕ :=
  if i = 0 then 0 else if i < 2 then 16 else if i < 4 then 8 else
  if i < 8 then 4 else if i < 16 then 2 else 1

abbrev Gate := {A : Finset Label // 0 ∈ A ∧ ∑ i ∈ A, cost i ≤ 16}

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 7000 in
lemma pairInfo : pairs.card = 80 ∧ ∀ i : Label,
    (pairs.filter fun e => e.1 = i).card = cost i ∧
    (pairs.filter fun e => e.2 = i).card = cost i := by
  decide +kernel

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 7000 in
lemma budgetTable : ∀ k : Label,
    (univ.filter fun i : Label => i ≠ 0 ∧ i.val < k.val).card = k.val - 1 ∧
    (0 < k.val → k.val * cost k + ∑ i ∈ univ, (if k.val ≤ i.val then 2*cost i - cost k else 0) ≤ 32) := by
  decide +kernel

lemma fits (k : Label) (T : Finset Label) (size : T.card = k.val)
    (tail : ∀ i ∈ T, k.val ≤ i.val) : ∑ i ∈ T, cost i ≤ 16 := by
  by_cases z : k.val = 0
  · rw [card_eq_zero.mp (size.trans z),sum_empty]; decide
  let f (i : Label) := if k.val ≤ i.val then 2*cost i - cost k else 0
  have bound : 2 * ∑ i ∈ T, cost i ≤ k.val * cost k + ∑ i ∈ univ, f i := by
    calc
      _ = ∑ i ∈ T, 2*cost i := mul_sum ..
      _ ≤ ∑ i ∈ T, (cost k + f i) := by
        apply sum_le_sum
        intro i hi
        simp only [f, if_pos (tail i hi)]
        omega
      _ = k.val * cost k + ∑ i ∈ T, f i := by rw [sum_add_distrib, sum_const, size, smul_eq_mul]
      _ ≤ _ := Nat.add_le_add_left (sum_le_sum_of_subset (subset_univ T)) _
  have := bound.trans ((budgetTable k).2 (Nat.pos_of_ne_zero z))
  omega

/-- Some gate holds at least half the members of any set of labels. -/
theorem half (S : Finset Label) : ∃ g : Gate, S.card ≤ 2 * (S ∩ g.val).card := by
  let A := S.erase 0
  have n : A.card ≤ 32 := by simpa [Label] using card_le_univ A
  let k : Label := ⟨(A.card + 1)/2, by omega⟩
  let T := A.filter fun i => k.val ≤ i.val
  have low : (A \ T).card ≤ k.val - 1 := by
    rw [← (budgetTable k).1]
    apply card_le_card
    intro i hi
    obtain ⟨ha,ht⟩ := mem_sdiff.mp hi
    exact mem_filter.mpr ⟨mem_univ _,(mem_erase.mp ha).1,lt_of_not_ge
      (fun hh => ht (mem_filter.mpr ⟨ha,hh⟩))⟩
  have hcard := card_sdiff_add_card_eq_card (show T ⊆ A from filter_subset _ _)
  have kt : k.val ≤ T.card := by simp only [k] at low ⊢; omega
  obtain ⟨B,hB,eB⟩ := exists_subset_card_eq kt
  have h0 : 0 ∉ B := fun h => (mem_erase.mp (mem_filter.mp (hB h)).1).1 rfl
  have hb : ∑ i ∈ insert 0 B, cost i ≤ 16 := by
    rw [sum_insert h0, show cost 0 = 0 by decide,zero_add]
    exact fits k B eB fun i hi => (mem_filter.mp (hB hi)).2
  refine ⟨⟨insert 0 B,mem_insert_self _ _,hb⟩,?_⟩
  change S.card ≤ 2 * (S ∩ insert 0 B).card
  have sub : B ⊆ S ∩ insert 0 B := fun i hi =>
    mem_inter.mpr ⟨(mem_erase.mp (mem_filter.mp (hB hi)).1).2,mem_insert_of_mem hi⟩
  have e : B.card = (A.card+1)/2 := eB
  by_cases z : 0 ∈ S
  · have zz : A.card+1 = S.card := card_erase_add_one z
    have u := card_le_card (insert_subset (mem_inter.mpr ⟨z,mem_insert_self _ _⟩) sub)
    rw [card_insert_of_notMem h0] at u
    omega
  · have zz : A = S := erase_eq_of_notMem z
    have u := card_le_card sub
    rw [zz] at e
    omega

end SquarePebbling

namespace SquarePebbling
open Finset Peb3
structure V where
  l : ℕ
  face : Finset Label
  bd : l ≤ 200
  bot : l = 0 → face = ∅
  top : l = 200 → face = univ
  early : 0 < l → l < 100 → ∃ i, face = {i}
  late : 100 ≤ l → l < 200 → 0 ∈ face ∧ ∑ i ∈ face, cost i ≤ 16
  deriving DecidableEq

theorem veq {u v : V} (h : u.l = v.l) (e : u.face = v.face) : u=v := by
  cases u; cases v; congr

def key (v : V) : Fin 201 × Finset Label := (⟨v.l, Nat.lt_succ_of_le v.bd⟩,v.face)
lemma inj : Function.Injective key := by
  intro u v e
  exact veq (congrArg (fun z => z.1.val) e) (congrArg Prod.snd e)
noncomputable instance : Fintype V := Fintype.ofInjective key inj

lemma card_bound : 3 * Fintype.card V ^ 2 < 2 ^ (100 - 1) := by
  have hc : Fintype.card V ≤ 201 * 2^32 := by
    simpa only [Fintype.card_prod,Fintype.card_fin,Fintype.card_finset, Label] using
      Fintype.card_le_of_injective key inj
  exact lt_of_le_of_lt (Nat.mul_le_mul_left 3 (Nat.pow_le_pow_left hc 2)) (by norm_num)

def x : V := ⟨0,∅,by decide,fun _ => rfl,by omega,by omega,by omega⟩
def s : V := ⟨200,univ,by decide,by omega,fun _ => rfl,by omega,by omega⟩

def row (i : Label) (j : ℕ) (a : 0 < j) (b : j < 100) : V :=
  ⟨j,{i},by omega,by omega,by omega,fun _ _ => ⟨i,rfl⟩,by omega⟩
def high (g : Gate) (j : ℕ) (a : 100 ≤ j) (b : j < 200) : V :=
  ⟨j,g.val,by omega,by omega,by omega,by omega,fun _ _ => g.property⟩
def hub := row 0 99 (by decide) (by decide)
def gate (g : Gate) := high g 100 le_rfl (by decide)
def mark (i : Label) := row i 1 (by decide) (by decide)

def H : SimpleGraph V := SimpleGraph.fromRel fun u v =>
  u.l = v.l ∨ v.l = u.l+1 ∧ u.face ⊆ v.face

lemma adj {u v : V} : H.Adj u v ↔ u ≠ v ∧
    ((u.l = v.l ∨ v.l = u.l+1 ∧ u.face ⊆ v.face) ∨
     (v.l = u.l ∨ u.l = v.l+1 ∧ v.face ⊆ u.face)) := Iff.rfl

lemma climb {u v : V} (e : v.l = u.l+1) (sub : u.face ⊆ v.face) : H.Adj u v :=
  adj.mpr ⟨fun h => by rw [h] at e; omega, .inl (.inr ⟨e,sub⟩)⟩

lemma slope {u v : V} (a : H.Adj u v) : v.l ≤ u.l+1 ∧ (v.l = u.l+1 → u.face ⊆ v.face) := by
  rcases (adj.mp a).2 with (e | ⟨e,t⟩) | (e | ⟨e,t⟩) <;> first | exact ⟨e.le,fun _ => t⟩ | constructor <;> omega

lemma along {u v : V} (e : u.l=v.l) (h : u ≠ v) : H.Adj u v :=
  adj.mpr ⟨h, .inl (.inl e)⟩

def lane (i : Label) (g : Gate) (j : ℕ) : V :=
  if a : 0 < j then
    if b : j < 100 then row i j a b
    else if c : j < 200 then high g j (le_of_not_gt b) c else s
  else x

lemma lane_low {i : Label} {g : Gate} {j : ℕ} (a : 0 < j) (b : j < 100) :
    lane i g j = row i j a b := by simp [lane,a,b]
lemma lane_high {i : Label} {g : Gate} {j : ℕ} (b : 100 ≤ j) (c : j < 200) :
    lane i g j = high g j b c := by simp [lane,show 0<j by omega,not_lt.mpr b,c]

lemma layered {i : Label} {g : Gate} (h : i ∈ g.val) : IsLayered H V.l 200 (lane i g) := by
  have level (j : ℕ) (b : j ≤ 200) : (lane i g j).l = j := by
    unfold lane
    split_ifs <;> simp only [x,s,row,high] <;> omega
  refine ⟨level,?_⟩
  intro j hj
  apply climb (by rw [level (j+1) hj,level j hj.le])
  rcases Nat.eq_zero_or_pos j with e|e
  · subst j
    exact empty_subset _
  by_cases a : j+1 < 100
  · rw [lane_low e (by omega),lane_low (by omega) a]
    exact Subset.rfl
  by_cases b : j < 100
  · rw [lane_low e b,lane_high (by omega) (by omega)]
    exact singleton_subset_iff.mpr h
  by_cases c : j+1 < 200
  · rw [lane_high (by omega) hj,lane_high (by omega) c]
    exact Subset.rfl
  rw [show j+1=200 by omega]
  exact subset_univ _

lemma hasGate (i : Label) : ∃ g : Gate, i ∈ g.val := by
  obtain ⟨g,hg⟩ := half {i}
  refine ⟨g,?_⟩
  by_contra hn
  simp [hn] at hg

lemma paths (v : V) : ∃ p, IsLayered H V.l 200 p ∧ p v.l = v := by
  have bd := v.bd
  by_cases z : v.l=0
  · obtain ⟨g,hg⟩ := hasGate 0
    exact ⟨_,layered hg,by rw [z]; exact veq z.symm (v.bot z).symm⟩
  by_cases t : v.l=200
  · obtain ⟨g,hg⟩ := hasGate 0
    exact ⟨_,layered hg,by rw [t]; exact veq t.symm (v.top t).symm⟩
  by_cases a : v.l < 100
  · obtain ⟨i,hi⟩ := v.early (by omega) a
    obtain ⟨g,hg⟩ := hasGate i
    exact ⟨_,layered hg,by rw [lane_low (by omega) a]; exact veq rfl hi.symm⟩
  let g : Gate := ⟨v.face,v.late (by omega) (by omega)⟩
  exact ⟨_,layered g.property.1,by rw [lane_high (by omega) (by omega)]; exact veq rfl rfl⟩

theorem layers : Hyp H V.l x s hub 200 100 where
  lev_x := rfl
  lev_s := rfl
  lev_le := V.bd
  eq_x := fun v h => veq h (v.bot h)
  eq_s := fun v h => veq h (v.top h)
  adj_lev := fun _ _ h => (slope h).1
  clique := fun _ _ _ _ h ne => along h ne
  path := paths
  hub_lev := rfl
  hub_path := by
    intro v a b
    let g : Gate := ⟨v.face,v.late a b⟩
    exact ⟨_,layered g.property.1,by rw [lane_high a b]; exact veq rfl rfl,rfl⟩
  two_le_L := by decide
  twoL_le_D := by decide
  card_bound := card_bound

end SquarePebbling

/-! A cut inequality that is preserved by arbitrary pebbling sequences. -/
namespace SquarePebbling
open Finset Peb3
section
variable {V I : Type} [DecidableEq V] [DecidableEq I] {G : SimpleGraph V}
    (w : V → ℕ) (A : V → Finset I) (b : ℕ)

def Safe (C : V → ℕ) : Prop :=
  ∀ U : Finset V, ∑ v ∈ U, C v * w v ≤ b + 4*(U.biUnion A).card

lemma safe_step
    (fee : ∀ u v, G.Adj u v → w v + 4*(A u \ A v).card ≤ 2*w u)
    {C C' : V → ℕ} (h : Safe w A b C) (hh : Step G C C') : Safe w A b C' := by
  obtain ⟨u,v,hu,ad,rfl⟩ := hh
  intro U
  have ne := ad.ne
  let D := fun z => if z = v then C z + 1 else if z = u then C z - 2 else C z
  have cons : ∑ z ∈ U, D z * w z + (if u ∈ U then 2*w u else 0) =
      ∑ z ∈ U, C z * w z + (if v ∈ U then w v else 0) := by
    have e : ∀ z ∈ U, D z * w z + (if u = z then 2*w u else 0) =
        C z * w z + (if v = z then w v else 0) := by
      intro z _
      by_cases a : z = v
      · subst z; simp [D,ne,add_mul]
      by_cases d : z = u
      · subst z
        simp only [D,if_neg ne,↓reduceIte,if_neg ne.symm,add_zero]
        rw [←add_mul,Nat.sub_add_cancel hu]
      simp [D,a,d,Ne.symm a,Ne.symm d]
    have := sum_congr (s₁:=U) rfl e
    simpa only [sum_add_distrib, sum_ite_eq, sum_const_zero] using this
  change ∑ z ∈ U, D z * w z ≤ _
  have orig := h U
  have cost := fee u v ad
  by_cases hv : v ∈ U
  · rw [if_pos hv] at cons
    by_cases hU : u ∈ U
    · rw [if_pos hU] at cons
      omega
    rw [if_neg hU] at cons
    have more := h (insert u U)
    rw [sum_insert hU,biUnion_insert] at more
    have sub : A u ∪ U.biUnion A ⊆ (A u \ A v) ∪ U.biUnion A := by
      intro i hi
      rcases mem_union.mp hi with a|a
      · by_cases av : i ∈ A v
        · exact mem_union_right _ (mem_biUnion.mpr ⟨v,hv,av⟩)
        exact mem_union_left _ (mem_sdiff.mpr ⟨a,av⟩)
      exact mem_union_right _ a
    have cc := (card_le_card sub).trans (card_union_le _ _)
    have ww := Nat.mul_le_mul_right (w u) hu
    omega
  rw [if_neg hv] at cons
  omega

theorem exclude
    (fee : ∀ u v, G.Adj u v → w v + 4*(A u \ A v).card ≤ 2*w u)
    (t : V) (last : ∀ u, G.Adj u t → b + 4*(A u).card < 2*w u)
    {C : V → ℕ} (h : Safe w A b C) (zero : C t = 0) : ¬Solves G C t := by
  rintro ⟨D,path,hit⟩
  have keep : ∀ E, Reach G C E → Safe w A b E ∧ E t = 0 := by
    intro E reach
    induction reach with
    | refl => exact ⟨h,zero⟩
    | @tail E F _ step ih =>
      refine ⟨safe_step w A b fee ih.1 step,?_⟩
      obtain ⟨u,v,hu,adj,rfl⟩ := step
      have nv : t ≠ v := by
        intro e
        subst v
        have cost := ih.1 {u}
        simp only [sum_singleton,singleton_biUnion] at cost
        exact (last u adj).not_ge ((Nat.mul_le_mul_right _ hu).trans cost)
      have nu : t ≠ u := fun e => by rw [←e,ih.2] at hu; omega
      simp only [if_neg nv,if_neg nu,ih.2]
  rw [(keep D path).2] at hit
  omega

end
end SquarePebbling

namespace SquarePebbling
open Finset Peb3
abbrev Point := V × V
abbrev G := H □ H

def cash (v : Point) : ℕ := 2^(v.1.l+v.2.l)
def access (v : Point) : Finset (Label × Label) :=
  pairs.filter fun p => p.1 ∈ v.1.face ∧ p.2 ∈ v.2.face

lemma cheap {v : Point} (h : v.1.l < 100) (k : v.2.l < 100) :
    4 * (access v).card ≤ cash v := by
  by_cases a : v.1.l = 0
  · simp [access,v.1.bot a]
  by_cases b : v.2.l = 0
  · simp [access,v.2.bot b]
  obtain ⟨i,hi⟩ := v.1.early (by omega) h
  obtain ⟨j,hj⟩ := v.2.early (by omega) k
  have sub : access v ⊆ {(i,j)} := by
    intro p hp
    obtain ⟨_,u,t⟩ := mem_filter.mp hp
    rw [hi,mem_singleton] at u
    rw [hj,mem_singleton] at t
    exact mem_singleton.mpr (Prod.ext u t)
  have size := card_le_card sub
  rw [card_singleton] at size
  exact (Nat.mul_le_mul_left 4 size).trans
    (Nat.pow_le_pow_right (n:=2) (by decide) (by omega : 2 ≤ v.1.l+v.2.l))

lemma light (v : Point) : 4 * (access v).card ≤ cash v := by
  by_cases h : v.1.l+v.2.l < 100
  · exact cheap (by omega) (by omega)
  have size : (access v).card ≤ 80 := (card_le_card (filter_subset _ _)).trans pairInfo.1.le
  exact (Nat.mul_le_mul_left 4 size).trans
    (le_trans (by norm_num : 4*80 ≤ 2^100) (Nat.pow_le_pow_right (by decide) (by omega)))

lemma charge (u v : Point) (e : G.Adj u v) :
    cash v + 4*(access u \ access v).card ≤ 2*cash u := by
  by_cases h : v.1.l+v.2.l ≤ u.1.l+u.2.l
  · have le : cash v ≤ cash u := Nat.pow_le_pow_right (by decide) h
    have le' := (Nat.mul_le_mul_left 4 (card_le_card (sdiff_subset :
        access u \ access v ⊆ access u))).trans (light u)
    omega
  have info : v.1.l+v.2.l = u.1.l+u.2.l+1 ∧ u.1.face ⊆ v.1.face ∧ u.2.face ⊆ v.2.face := by
    rcases (SimpleGraph.boxProd_adj.mp e) with ⟨a,b⟩|⟨b,a⟩
    · obtain ⟨l,su⟩ := slope a
      rw [b] at h ⊢
      exact ⟨by omega,su (by omega),Subset.rfl⟩
    · obtain ⟨l,su⟩ := slope b
      rw [a] at h ⊢
      exact ⟨by omega,Subset.rfl,su (by omega)⟩
  have sub : access u ⊆ access v := by
    intro p hp
    obtain ⟨pm,hp,hq⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨pm,info.2.1 hp,info.2.2 hq⟩
  rw [sdiff_eq_empty_iff_subset.mpr sub,card_empty,mul_zero,add_zero]
  unfold cash
  rw [info.1,pow_succ,mul_comm]

lemma chargeEnd {v : Point} (e : G.Adj v (s,s)) :
    2^400 - 65 + 4*(access v).card < 2*cash v := by
  have finish (u : V) (a : H.Adj u s) : u.l=199 := by
    have le := (slope a).1
    change 200 ≤ u.l+1 at le
    have ne : u.l ≠ 200 := fun t => a.ne (layers.eq_s u t)
    have := u.bd
    omega
  have proj (f : Label × Label → Label) (u : V) (a : H.Adj u s)
      (df : ∀ i, (pairs.filter fun p => f p = i).card = cost i)
      (mem : ∀ p ∈ access v, f p ∈ u.face) : (access v).card ≤ 16 := by
    let B (i : Label) := pairs.filter fun p => f p = i
    have incl : access v ⊆ u.face.biUnion B := fun p hp =>
      mem_biUnion.mpr ⟨f p,mem p hp,mem_filter.mpr ⟨(mem_filter.mp hp).1,rfl⟩⟩
    have l := finish u a
    refine (card_le_card incl).trans (card_biUnion_le.trans ?_)
    simp only [B,df]
    exact (u.late (by omega) (by omega)).2
  have info : v.1.l+v.2.l=399 ∧ (access v).card ≤ 16 := by
    rcases SimpleGraph.boxProd_adj.mp e with ⟨a,b⟩|⟨b,a⟩
    · exact ⟨by rw [finish _ a,show v.2=s from b]; rfl,
        proj Prod.fst _ a (fun i => (pairInfo.2 i).1) (fun _ hp => (mem_filter.mp hp).2.1)⟩
    · exact ⟨by rw [finish _ b,show v.1=s from a]; rfl,
        proj Prod.snd _ b (fun i => (pairInfo.2 i).2) (fun _ hp => (mem_filter.mp hp).2.2)⟩
  unfold cash
  rw [info.1]
  have := info.2
  omega

end SquarePebbling

namespace SquarePebbling
open Finset Peb3
def posn (p : Label × Label) := (mark p.1,mark p.2)
def pile : ℕ := 2^400 - 65
def initial : Point → ℕ :=
  Pi.single (x,x) pile + ∑ p ∈ pairs, Pi.single (posn p) 1

lemma size_initial : ∑ v, initial v = 2^400 + 15 := by
  simp only [initial,Pi.add_apply,Finset.sum_apply,sum_add_distrib]
  rw [sum_comm (s:=univ) (t:=pairs)]
  simp only [Pi.single_apply,sum_ite_eq',mem_univ,↓reduceIte,sum_const,smul_eq_mul,pairInfo.1,mul_one]
  decide +kernel

lemma initial_empty : initial (s,s) = 0 := by
  have e : (s,s) ≠ (x,x) := fun h => by
    have := congrArg (fun p : Point => p.1.l) h
    exact (by decide : (200:ℕ) ≠ 0) this
  have d (p) : (s,s) ≠ posn p := fun h => by
    have := congrArg (fun p : Point => p.1.l) h
    exact (by decide : (200:ℕ) ≠ 1) this
  simp [initial,Finset.sum_apply,d,e]

lemma safe_initial : Safe cash access pile initial := by
  intro U
  let B := pairs.filter fun p => posn p ∈ U
  have sub : B ⊆ U.biUnion access := by
    intro p hp
    obtain ⟨m,u⟩ := mem_filter.mp hp
    exact mem_biUnion.mpr ⟨posn p,u,mem_filter.mpr
      ⟨m,mem_singleton_self _,mem_singleton_self _⟩⟩
  have a : ∑ v ∈ U, (Pi.single (x,x) pile : Point → ℕ) v * cash v ≤ pile := by
    simp [Pi.single_apply,ite_mul,cash,x]
    split <;> omega
  have b : ∑ v ∈ U, (∑ p ∈ pairs, (Pi.single (posn p) 1 : Point → ℕ) v)*cash v =
      4*B.card := by
    simp_rw [sum_mul]
    rw [sum_comm]
    calc
      _ = ∑ p ∈ pairs, (if posn p ∈ U then 4 else 0) := by
        apply sum_congr rfl
        intro p _
        simp [Pi.single_apply,ite_mul,show cash (posn p)=4 by rfl]
      _ = 4*B.card := by rw [←sum_filter,sum_const,smul_eq_mul,Nat.mul_comm]
  simp only [initial,Pi.add_apply,Finset.sum_apply,add_mul,sum_add_distrib]
  exact Nat.add_le_add a (b.le.trans (Nat.mul_le_mul_left 4 (card_le_card sub)))

theorem blocked : ¬Solves G initial (s,s) :=
  exclude cash access pile charge (s,s) (fun _ => chargeEnd) safe_initial initial_empty

end SquarePebbling

namespace SquarePebbling
open Finset Peb3
abbrev Bead := Label × Fin 98
def j (v : Bead) := v.2.val + 1
lemma jpos (v : Bead) : 0 < j v := Nat.succ_pos _
lemma jlt (v : Bead) : j v < 100 := by unfold j; omega
def atRow (v : Bead) := row v.1 (j v) (jpos v) (jlt v)
def peb (v : Bead) : V → ℕ := Pi.single (atRow v) 1
def stock (n : ℕ) : V → ℕ := Pi.single x n
def output (g : Gate) (n : ℕ) : V → ℕ := Pi.single (gate g) n
abbrev Q : ℕ := 2^100

lemma stock_add (c d : ℕ) : stock c + stock d = stock (c+d) := (single_add' x c d).symm
lemma output_add (g : Gate) (c d : ℕ) : output g c + output g d = output g (c+d) :=
  (single_add' _ c d).symm

lemma send (g : Gate) (n : ℕ) : Gen H (stock (Q*n)) (output g n) := by
  have p := layered g.property.1
  exact Gen.path (lane 0 g) 100 (fun i hi => p.2 i (by omega)) n

lemma use_one (g : Gate) (v : Bead) (hv : v.1 ∈ g.val) :
    Gen H (stock (Q-2) + peb v) (output g 1) := by
  have p := layered hv
  have h := Gen.path_with (G:=H) (lane v.1 g) 100 (j v) (jlt v).le
    (fun i hi => p.2 i (by omega))
  rw [lane_low (jpos v) (jlt v)] at h
  have le : 2 ≤ 2^j v := Nat.pow_le_pow_right (n:=2) (by decide) (jpos v : 1 ≤ j v)
  exact h.mono_left (add_le_add (single_mono x (Nat.sub_le_sub_left le Q)) le_rfl)

lemma use_two_le (g : Gate) (u v : Bead) (eq : u.1 = v.1) (le : j u ≤ j v) :
    Gen H (stock (Q-2) + (peb u + peb v)) (output g 1) := by
  obtain ⟨f,hf⟩ := hasGate v.1
  have p := layered hf
  have reach := Gen.path_with (G:=H) (lane v.1 f) (j v) (j u) le
    (fun i hi => p.2 i (hi.trans ((jlt v).trans (by decide))))
  rw [lane_low (jpos u) (jlt u),lane_low (jpos v) (jlt v)] at reach
  have eu : row v.1 (j u) (jpos u) (jlt u) = atRow u := by unfold atRow; rw [eq]
  rw [eu] at reach
  let z := row 0 (j v) (jpos v) (jlt v)
  have both : Gen H (stock (2^j v-2^j u) + peb u + peb v) (Pi.single z 1) := by
    have two : Gen H (stock (2^j v-2^j u) + peb u + peb v) (Pi.single (atRow v) 2) := by
      have hh := reach.add (Gen.refl (G:=H) (peb v))
      change Gen H _ (peb v + peb v) at hh
      unfold peb at hh
      rw [←single_add'] at hh
      exact hh
    by_cases same : atRow v = z
    · rw [←same]
      exact two.mono_right (single_mono _ (by decide))
    exact two.trans (Gen.step (along rfl same))
  have p0 := layered g.property.1
  have rest := Gen.path_with (G:=H) (lane 0 g) 100 (j v) (jlt v).le
    (fun i hi => p0.2 i (by omega))
  rw [lane_low (jpos v) (jlt v)] at rest
  have ready : Gen H (stock (Q-2^j v) + (stock (2^j v-2^j u) + peb u + peb v)) (output g 1) :=
    ((Gen.refl _).add both).trans rest
  rw [add_assoc (stock (2^j v-2^j u)),←add_assoc,stock_add] at ready
  have a : 2 ≤ 2^j u := Nat.pow_le_pow_right (n:=2) (by decide) (jpos u : 1 ≤ j u)
  have b := Nat.pow_le_pow_right (n:=2) (by decide) le
  have c := Nat.pow_le_pow_right (n:=2) (by decide) (jlt v).le
  exact ready.mono_left (add_le_add (single_mono _ (by unfold Q; omega)) le_rfl)

lemma use_two (g : Gate) (u v : Bead) (eq : u.1 = v.1) :
    Gen H (stock (Q-2) + (peb u + peb v)) (output g 1) := by
  rcases le_total (j u) (j v) with e|e
  · exact use_two_le g u v eq e
  rw [add_comm (peb u)]
  exact use_two_le g v u eq.symm e

end SquarePebbling

namespace SquarePebbling
open Finset Peb3
def bag (L : List Bead) : V → ℕ := (L.map peb).sum
def tags (L : List Bead) := (L.map Prod.fst).toFinset
lemma bag_cons (u : Bead) (L : List Bead) : bag (u::L) = peb u + bag L := rfl
lemma tags_cons (u : Bead) (L : List Bead) : tags (u::L) = insert u.1 (tags L) := by
  simp [tags]

lemma repeat_pair (L : List Bead) (h : ¬(L.map Prod.fst).Nodup) :
    ∃ (u v : Bead) (R : List Bead), u.1 = v.1 ∧ L.Perm (u::v::R) := by
  induction L with
  | nil => simp at h
  | cons u L ih =>
    by_cases e : u.1 ∈ L.map Prod.fst
    · obtain ⟨v,hv,eq⟩ := List.mem_map.mp e
      exact ⟨u,v,L.erase v,eq.symm,(List.perm_cons_erase hv).cons u⟩
    obtain ⟨v,w,R,eq,p⟩ := ih (fun nd => h (List.nodup_cons.mpr ⟨e,nd⟩))
    exact ⟨v,w,u::R,eq,(p.cons u).trans ((List.Perm.swap v u _).trans
      ((List.Perm.swap w u _).cons v))⟩

lemma one_each (L : List Bead) (g : Gate) (nd : (L.map Prod.fst).Nodup) :
    ∃ c : ℕ, c + 2*(tags L ∩ g.val).card = Q*L.length ∧
      Gen H (stock c + bag L) (output g L.length) := by
  induction L with
  | nil =>
    refine ⟨0,by simp [tags],?_⟩
    simpa [bag] using send g 0
  | cons u L ih =>
    obtain ⟨fresh,nd'⟩ := List.nodup_cons.mp nd
    obtain ⟨c,eq,r⟩ := ih nd'
    have new : u.1 ∉ tags L := by simpa [tags] using fresh
    rw [tags_cons,bag_cons,List.length_cons]
    by_cases use : u.1 ∈ g.val
    · refine ⟨Q-2+c,?_,?_⟩
      · rw [insert_inter_of_mem use,card_insert_of_notMem
          (fun e => new (mem_inter.mp e).1),Nat.mul_succ]
        unfold Q at *
        omega
      have t := (use_one g u use).add r
      rw [add_add_add_comm,stock_add,output_add,Nat.add_comm 1] at t
      exact t
    · refine ⟨Q+c,?_,?_⟩
      · rw [insert_inter_of_notMem use,Nat.mul_succ]; omega
      have hu : Gen H (stock Q + peb u) (output g 1) := by
        have h : Gen H (stock Q) (output g 1) := by simpa only [mul_one] using send g 1
        exact h.mono_left (fun v => Nat.le_add_right _ _)
      have t := hu.add r
      rw [add_add_add_comm,stock_add,output_add,Nat.add_comm 1] at t
      exact t

lemma pair_pay (g : Gate) (u v : Bead) (e : u.1=v.1) :
    Gen H (stock ((Q-1)*2) + (peb u + peb v)) (output g 2) := by
  have t := (send g 1).add (use_two g u v e)
  rw [←add_assoc,stock_add,output_add,show Q*1+(Q-2)=(Q-1)*2 by decide] at t
  exact t

theorem pack (L : List Bead) :
    ∃ g : Gate, Gen H (stock ((Q-1)*L.length) + bag L) (output g L.length) := by
  by_cases nd : (L.map Prod.fst).Nodup
  · obtain ⟨g,bound⟩ := half (tags L)
    have sz : (tags L).card=L.length := (List.toFinset_card_of_nodup nd).trans (List.length_map ..)
    rw [sz] at bound
    obtain ⟨c,eq,r⟩ := one_each L g nd
    have le : c ≤ (Q-1)*L.length := by
      rw [Nat.sub_mul,one_mul]; omega
    exact ⟨g,r.mono_left (add_le_add (single_mono _ le) le_rfl)⟩
  obtain ⟨u,v,R,e,perm⟩ := repeat_pair L nd
  have size : L.length=R.length+2 := perm.length_eq
  have decomp : bag L = (peb u + peb v) + bag R := by
    rw [show bag L = bag (u::v::R) from (perm.map peb).sum_eq,bag_cons,bag_cons,add_assoc]
  have lt : R.length < L.length := by omega
  obtain ⟨g,hg⟩ := pack R
  refine ⟨g,?_⟩
  have t := (pair_pay g u v e).add hg
  rw [add_add_add_comm,stock_add,output_add,←Nat.mul_add,Nat.add_comm 2] at t
  rw [size,decomp]
  exact t
termination_by L.length

end SquarePebbling

namespace SquarePebbling
open Finset Peb3
lemma representation (v : V) (ne : v ≠ x) (bd : v.l ≤ 98) : ∃ t, atRow t = v := by
  have pos : 0 < v.l := Nat.pos_of_ne_zero fun eq => ne (layers.eq_x v eq)
  obtain ⟨i,hi⟩ := v.early pos (by omega)
  let t : Bead := (i,⟨v.l-1,by omega⟩)
  exact ⟨t,veq (show v.l-1+1=v.l by omega) hi.symm⟩

lemma collect_helpers (C : V → ℕ) {U : Finset V}
    (loc : ∀ v ∈ U, 0 < C v → ∃ t, atRow t = v) :
    ∃ L, List.length L = ∑ v ∈ U, C v ∧ bag L = ∑ v ∈ U, Pi.single v (C v) := by
  induction U using Finset.induction_on with
  | empty => exact ⟨[],by simp,by simp [bag]⟩
  | @insert v U hv ih =>
    obtain ⟨L,hL,hb⟩ := ih (fun w h => loc w (mem_insert_of_mem h))
    rw [sum_insert hv,sum_insert hv]
    rcases Nat.eq_zero_or_pos (C v) with e|e
    · exact ⟨L,by simp [e,hL],by simp [e,hb]⟩
    obtain ⟨t,ht⟩ := loc v (mem_insert_self _ _) e
    have copies (m : ℕ) : bag (List.replicate m t) = Pi.single v m := by
      induction m with
      | zero => simp [bag]
      | succ m ih =>
        rw [List.replicate_succ,bag_cons,ih]
        unfold peb
        rw [ht,←single_add',Nat.add_comm 1]
    refine ⟨List.replicate (C v) t ++ L,by simp [hL],?_⟩
    rw [show bag (List.replicate (C v) t ++ L) = bag (List.replicate (C v) t) + bag L by
      simp [bag],copies,hb]

lemma to_gate (g : Gate) (L : List Bead) (c : ℕ) (size : L.length ≤ Q)
    (eq : c + L.length = Q*Q)
    (use : Gen H (stock ((Q-1)*L.length) + bag L) (output g L.length)) :
    Gen H (stock c + bag L) (output g Q) := by
  have e : Q*(Q-L.length)+(Q-1)*L.length=c := by
    have h := Nat.mul_le_mul_left Q size
    rw [Nat.mul_sub,Nat.sub_mul,one_mul]
    unfold Q at *
    omega
  have both := (send g (Q-L.length)).add use
  rw [←add_assoc,stock_add,e,output_add,Nat.sub_add_cancel size] at both
  exact both

lemma all_reach (C : V → ℕ) (size : ∑ v, C v = 2^200) (t : V) : Solves H C t := by
  refine layers.solves_all ?_ C size t
  intro D total small loc
  have rep (v) (hv : v ∈ univ.erase x) (h : 0 < D v) :=
    representation v (mem_erase.mp hv).1 (loc v (mem_erase.mp hv).1 h)
  obtain ⟨L,ll,lb⟩ := collect_helpers D rep
  have decomp : stock (D x)+bag L = D := by
    unfold stock
    rw [lb,add_comm, sum_erase_add _ _ (mem_univ x)]
    funext u
    simp [Finset.sum_apply,Pi.single_apply]
  have lt : L.length ≤ Q := by
    rw [ll]
    exact (small.trans card_bound).le.trans (by decide)
  have eq : D x + L.length = Q*Q := by
    rw [ll,add_sum_erase _ _ (mem_univ x),total]
    decide
  obtain ⟨g,use⟩ := pack L
  have gateReach := to_gate g L (D x) lt eq use
  rw [decomp] at gateReach
  have last : Gen H (output g Q) (Pi.single s 1) := by
    have h := Gen.path (G:=H) (fun j => lane 0 g (100+j)) 100
      (fun i hi => (layered g.property.1).2 (100+i) (by omega)) 1
    rw [mul_one] at h
    exact h
  exact (gen_single_iff_solves D s).mp (gateReach.trans last)

end SquarePebbling

namespace SquarePebbling
open Finset Peb3 OMA.S_opg_pebbling_a_cartesian_product
section
variable {V : Type} [DecidableEq V] (G : SimpleGraph V)

lemma same_moves : PebbleStep G = Step G := by
  funext C D
  apply propext
  have eq (u v : V) :
      Function.update (Function.update C u (C u - 2)) v (C v + 1) =
        (fun z => if z = v then C z + 1 else if z = u then C z - 2 else C z) := by
    funext z
    by_cases h : z = v
    · subst z; simp
    by_cases k : z = u
    · subst z; simp [h]
    simp [h,k]
  constructor
  · rintro ⟨u,v,a,b,h⟩
    exact ⟨u,v,b,a,h.trans (eq u v)⟩
  rintro ⟨u,v,b,a,h⟩
  exact ⟨u,v,a,b,h.trans (eq u v).symm⟩

lemma solvable_eq [Fintype V] (n : ℕ) :
    Solvable G n ↔ ∀ C, ∑ v, C v = n → ∀ t, Solves G C t := by
  unfold Solvable
  rw [same_moves]
  rfl

-- Adapted from Qiyuan Gu, GrahamPebbling/Generic.lean, Apache 2.0.
-- https://github.com/FireflySentinel/wp-open-math-problem-llm-experiment/blob/f12e980c1fd85628549db6f8c2ff60e0f7a36424/graham-pebbling/lean/GrahamPebbling/Generic.lean#L65-L90
lemma exists_sub [Fintype V] (C : V → ℕ) (k : ℕ) (hk : k ≤ ∑ v, C v) :
    ∃ D : V → ℕ, (∀ v, D v ≤ C v) ∧ ∑ v, D v = k := by
  suffices H : ∀ n (C : V → ℕ) k, ∑ v, C v = k + n →
      ∃ D : V → ℕ, (∀ v, D v ≤ C v) ∧ ∑ v, D v = k by
    exact H (∑ v, C v - k) C k (by omega)
  intro n
  induction n with
  | zero => intro C k h; exact ⟨C, fun _ => le_rfl, by simpa using h⟩
  | succ n ih =>
    intro C k h
    have : ∃ v, 0 < C v := by
      by_contra hc; push Not at hc
      have : ∑ v, C v = 0 := Finset.sum_eq_zero fun v _ => Nat.le_zero.1 (hc v)
      omega
    obtain ⟨v, hv⟩ := this
    let C' : V → ℕ := fun u => if u = v then C u - 1 else C u
    have hpt : ∀ u, C u = C' u + (if u = v then 1 else 0) := by
      intro u; by_cases huv : u = v
      · subst huv; simp [C']; omega
      · simp [C', huv]
    have hsum : ∑ u, C u = ∑ u, C' u + 1 := by
      rw [Finset.sum_congr rfl (fun u _ => hpt u), Finset.sum_add_distrib, Finset.sum_ite_eq']
      simp
    obtain ⟨D, hD, hDs⟩ := ih C' k (by omega)
    refine ⟨D, fun u => le_trans (hD u) ?_, hDs⟩
    rw [hpt u]; exact Nat.le_add_right _ _

lemma follow {u t : V} (p : G.Walk u t) :
    Gen G (Pi.single u (2^p.length)) (Pi.single t 1) := by
  induction p with
  | nil => exact Gen.refl _
  | cons a p ih =>
    rw [SimpleGraph.Walk.length_cons, pow_succ']
    exact (Gen.step_mul a _).trans ih

lemma possible [Fintype V] (conn : G.Connected) :
    {n | Solvable G n}.Nonempty := by
  refine ⟨Fintype.card V * 2^Fintype.card V, (solvable_eq G _).mpr ?_⟩
  intro C hc t
  have big : ∃ u, 2^Fintype.card V ≤ C u := by
    by_contra! h
    have e : ∑ v, C v < ∑ _v : V, 2^Fintype.card V :=
      sum_lt_sum_of_nonempty ⟨t,mem_univ t⟩ (fun v _ => h v)
    simp [hc] at e
  obtain ⟨u,hu⟩ := big
  obtain ⟨p⟩ := conn.preconnected u t
  let q : G.Walk u t := p.toPath
  have hq : q.length < Fintype.card V := p.toPath.2.length_lt
  apply (gen_single_iff_solves C t).mp
  refine (follow G q).mono_left ?_
  intro v
  by_cases e : v = u
  · subst v
    rw [Pi.single_eq_same]
    exact (Nat.pow_le_pow_right (by decide) hq.le).trans hu
  simp [e]

lemma gross [Fintype V] (conn : G.Connected) (C : V → ℕ) (t : V) (bad : ¬Solves G C t) :
    ∑ v, C v < pebblingNumber G := by
  by_contra! h
  obtain ⟨D,hd,sum⟩ := exists_sub C _ h
  have ok : Solvable G (pebblingNumber G) := Nat.sInf_mem (possible G conn)
  have he := (solvable_eq G _).mp ok D sum t
  exact bad ((gen_single_iff_solves C t).mp (((gen_single_iff_solves D t).mpr he).mono_left hd))
end

lemma connected : H.Connected := by
  have chain (v : V) : H.Reachable x v := by
    obtain ⟨p,hp,e⟩ := paths v
    have link (j : ℕ) (hj : j ≤ 200) : H.Reachable x (p j) := by
      induction j with
      | zero => rw [layers.p_zero hp]
      | succ j ih => exact (ih (by omega)).trans (hp.2 j hj).reachable
    exact e ▸ link v.l v.bd
  let _ : Nonempty V := ⟨x⟩
  exact ⟨fun u v => (chain u).symm.trans (chain v)⟩

lemma missing : H ≠ ⊤ := by
  have ne : x ≠ s := fun e => (by decide : (0:ℕ) ≠ 200) (congrArg V.l e)
  intro h
  have a : H.Adj x s := by rw [h]; exact ne
  exact (by decide : ¬ (200:ℕ) ≤ 0+1) (slope a).1

lemma size_four : 4 ≤ Fintype.card V := by
  have f : Function.Injective mark := by
    intro i j e
    have hh : ({i} : Finset Label) = {j} := congrArg V.face e
    simpa using hh
  exact le_trans (by simp [Label] : 4 ≤ Fintype.card Label) (Fintype.card_le_of_injective mark f)

theorem exact_factor : pebblingNumber H = 2^200 := by
  apply le_antisymm
  · exact Nat.sInf_le (show Solvable H (2^200) from (solvable_eq H _).mpr all_reach)
  have ok : Solvable H (pebblingNumber H) := Nat.sInf_mem (possible H connected)
  by_contra! bad
  exact layers.not_solves_lt _ bad
    ((solvable_eq H _).mp ok (Pi.single x (pebblingNumber H)) (by simp [Pi.single_apply]) s)

theorem square_lower : 2^400+16 ≤ pebblingNumber (H □ H) := by
  have lt := gross G (connected.boxProd connected) initial (s,s) blocked
  rw [size_initial] at lt
  exact lt

theorem square_fails : pebblingNumber H * pebblingNumber H < pebblingNumber (H □ H) := by
  rw [exact_factor,←pow_add]
  exact lt_of_lt_of_le (by decide : (2:ℕ)^(200+200) < 2^400+16) square_lower

-- Transport argument from @zxcipo753, PR #292669.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/91579942f5eaac752cad4b42c53a8268cb63bc9d/reductions/opg-pebbling-a-cartesian-product.R1.H2.R3.lean#L23-L65
private lemma pebbleStep_map {V₁ V₂ : Type} [DecidableEq V₁] [DecidableEq V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} (e : G₁ ≃g G₂)
    {D D' : V₁ → ℕ} (h : PebbleStep G₁ D D') :
    PebbleStep G₂ (D ∘ e.symm) (D' ∘ e.symm) := by
  rcases h with ⟨u, v, huv, hdu, rfl⟩
  refine ⟨e u, e v, (e.map_adj_iff).mpr huv, by simpa using hdu, ?_⟩
  ext x
  by_cases hxv : x = e v
  · subst hxv
    simp [Function.update]
  · by_cases hxu : x = e u
    · subst hxu
      simp [Function.update, huv.ne]
    · have h1 : e.symm x ≠ v := fun h => hxv (by simp [← h])
      have h2 : e.symm x ≠ u := fun h => hxu (by simp [← h])
      simp [Function.update, hxv, hxu, h1, h2]

private lemma solvable_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) {k : ℕ} (h : Solvable G₁ k) : Solvable G₂ k := by
  intro D hD r
  have hD' : ∑ v : V₁, (D ∘ e) v = k := by
    rw [← hD]
    exact Fintype.sum_equiv e.toEquiv _ D (fun _ => rfl)
  obtain ⟨D', hsteps, hr⟩ := h (D ∘ e) hD' (e.symm r)
  have hsteps' : Relation.ReflTransGen (PebbleStep G₂) ((D ∘ e) ∘ e.symm) (D' ∘ e.symm) := by
    clear hr
    induction hsteps with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hstep ih => exact Relation.ReflTransGen.tail ih (pebbleStep_map e hstep)
  have hcomp : (D ∘ e) ∘ e.symm = D := by
    ext x
    simp
  rw [hcomp] at hsteps'
  exact ⟨D' ∘ e.symm, hsteps', by simpa using hr⟩

private lemma pebblingNumber_eq_of_iso {V₁ V₂ : Type} [Fintype V₁] [DecidableEq V₁]
    [Fintype V₂] [DecidableEq V₂] {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (e : G₁ ≃g G₂) : pebblingNumber G₁ = pebblingNumber G₂ := by
  have hset : {k : ℕ | Solvable G₁ k} = {k : ℕ | Solvable G₂ k} := by
    ext k
    exact ⟨solvable_of_iso e, solvable_of_iso e.symm⟩
  simp only [pebblingNumber, hset]

theorem finite_counterexample : ∃ n : ℕ, ∃ F : SimpleGraph (Fin n),
    F.Connected ∧ 4 ≤ n ∧ F ≠ ⊤ ∧ pebblingNumber F = 2^200 ∧ 2^400+16 ≤ pebblingNumber (F □ F) := by
  let n := Fintype.card V
  let e := Fintype.equivFin V
  let F : SimpleGraph (Fin n) := H.comap e.symm
  let iso : H ≃g F := { toEquiv := e, map_rel_iff' := by intro u v; simp [F] }
  let prod : (H □ H) ≃g (F □ F) := {
    toEquiv := Equiv.prodCongr iso.toEquiv iso.toEquiv
    map_rel_iff' := by
      rintro ⟨u,v⟩ ⟨w,z⟩
      simp [SimpleGraph.boxProd_adj,iso.map_adj_iff] }
  refine ⟨n,F,connected.map iso.toHom iso.surjective,size_four,?_,?_,?_⟩
  · intro h
    apply missing
    ext a b
    have he := congrArg (fun K : SimpleGraph (Fin n) => K.Adj (iso a) (iso b)) h
    rw [←iso.map_adj_iff, show F.Adj (iso a) (iso b) = (⊤ : SimpleGraph (Fin n)).Adj (iso a) (iso b) from he]
    simp
  · rw [←pebblingNumber_eq_of_iso iso]
    exact exact_factor
  · rw [←pebblingNumber_eq_of_iso prod]
    exact square_lower

theorem refutation : ¬ OMA.R_opg_pebbling_a_cartesian_product_R1_H2_R3.H2 := by
  intro bound
  obtain ⟨n,F,conn,size,miss,val,low⟩ := finite_counterexample
  have hi := bound n n F F conn conn size le_rfl miss miss
  rw [val,←pow_add] at hi
  exact (by decide : ¬ (2:ℕ)^400+16 ≤ 2^(200+200)) (low.trans hi)
end SquarePebbling

#print axioms SquarePebbling.exact_factor
#print axioms SquarePebbling.square_lower
#print axioms SquarePebbling.refutation
