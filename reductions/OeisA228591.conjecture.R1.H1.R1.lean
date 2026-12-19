import OMAReductions.R_OeisA228591_conjecture_R1
import Mathlib

-- Credit: @Falcury
/-!
# A common minor for both balanced prime-window problems

Let P(t) indicate primality of 2t+1 and let Δ(t) = P(t+1)-P(t).
Taking prefix sums of balanced weights trades the two k-by-k systems
for rectangular systems with k-1 columns. They share the same central
square Δ(i+j+2). We only need new information when this square is singular.
H1 asks that two successive zeros force a third. H2 asks that a failed
initial border force a failed final border. We prove unconditionally that
the common minor is nonsingular for arbitrarily large orders, even modulo
every prime, hence neither system has a balanced kernel at those sizes.
-/
namespace OMA.R_OeisA228591_conjecture_R1_H1_R1

open Matrix Finset

/-- Propagation of a double zero, without assuming any initial values. -/
def H1 : Prop :=
  let p := fun t : ℕ => if Nat.Prime (2*t+1) then (1 : ℤ) else 0
  let D := fun (s n : ℕ) => (Matrix.of fun i j : Fin n =>
    p (i.val+j.val+s+1) - p (i.val+j.val+s)).det
  ∀ n ≥ 7, D 2 n = 0 → D 2 (n+1) = 0 → D 2 (n+2) = 0

/-- If the initial border fails to recover, so does the final border. -/
def H2 : Prop :=
  let p := fun t : ℕ => if Nat.Prime (2*t+1) then (1 : ℤ) else 0
  let D := fun (s n : ℕ) => (Matrix.of fun i j : Fin n =>
    p (i.val+j.val+s+1) - p (i.val+j.val+s)).det
  ∀ n ≥ 7, D 2 n = 0 → D 0 (n+1) = 0 → D 2 (n+1) = 0

theorem differences {n : ℕ} (p : ℕ → ℤ) (s : ℕ) (b : Fin (n+1) → ℤ)
    (ht : ∑ j, b j = 0) (hb : b ≠ 0)
    (hw : ∀ i < n+1, (∑ j, p (i+j.val+s) * b j) = 0) :
    ∃ c : Fin n → ℤ, c ≠ 0 ∧ ∀ i < n+1,
      (∑ j, (p (i+j.val+s+1) - p (i+j.val+s)) * c j) = 0 := by
  let g (j : ℕ) := if h : j < n+1 then b ⟨j,h⟩ else 0
  let G (i : ℕ) := ∑ j ∈ range i, g j
  let c (j : Fin n) := G (j.val+1)
  have he : G (n+1) = 0 := by
    rw [← ht, Finset.sum_fin_eq_sum_range]
  refine ⟨c, ?_, ?_⟩
  · intro hc
    have hg (i : ℕ) (hi : i ≤ n+1) : G i = 0 := by
      cases i with
      | zero => simp [G]
      | succ i =>
        by_cases h : i < n
        · exact congrFun hc ⟨i,h⟩
        · rw [show i+1 = n+1 by omega, he]
    apply hb
    ext j
    have hj := hg (j.val+1) j.isLt
    rw [show G (j.val+1) = G j.val + g j.val from sum_range_succ _ _, hg _ j.isLt.le,
        zero_add] at hj
    simp only [g,dif_pos j.isLt] at hj
    exact hj
  intro i hi
  let f (t : ℕ) := p (i+t+s)
  have hw' : ∑ j ∈ range (n+1), f j • g j = 0 := by
    rw [← hw i hi, ← Fin.sum_univ_eq_sum_range]
    apply Finset.sum_congr rfl
    intro j _
    simp only [g,f,dif_pos j.isLt,zsmul_eq_mul,Int.cast_id]
  rw [sum_range_by_parts f g, show (∑ j ∈ range (n+1), g j) = 0 from he,
      smul_zero, zero_sub, neg_eq_zero, Nat.add_sub_cancel] at hw'
  rw [← Fin.sum_univ_eq_sum_range] at hw'
  simpa only [c, G, f, zsmul_eq_mul, Int.cast_id, Nat.add_assoc, Nat.add_comm 1 s] using hw'

theorem obstruction (p : ℕ → ℤ) {n s : ℕ} (hs : s ∈ ({1,2} : Finset ℕ))
    (c : Fin n → ℤ) (hc : c ≠ 0)
    (hw : ∀ i < n+1, (∑ j, (p (i+j.val+s+1) - p (i+j.val+s)) * c j) = 0) :
    let D := fun (r m : ℕ) => (Matrix.of fun i j : Fin m =>
      p (i.val+j.val+r+1) - p (i.val+j.val+r)).det
    D 2 n = 0 ∧ (D 2 (n+1) = 0 ∨ D 0 (n+1) = 0) := by
  intro D
  simp only [mem_insert, mem_singleton] at hs
  have singular (r m : ℕ) (v : Fin m → ℤ) (hv : v ≠ 0)
      (hz : ∀ i : Fin m, (∑ j, (p (i.val+j.val+r+1) - p (i.val+j.val+r)) * v j) = 0) :
      D r m = 0 := by
    by_contra hn
    exact hv (Matrix.eq_zero_of_mulVec_eq_zero hn (funext hz))
  constructor
  · apply singular 2 n c hc
    intro i
    have h := hw (i.val + (2-s)) (by omega)
    simp_rw [show ∀ j : Fin n, i.val+(2-s)+j.val+s = i.val+j.val+2 by intro j; omega] at h
    exact h
  rcases hs with rfl | rfl
  · right
    apply singular 0 (n+1) (Fin.cons 0 c)
    · intro h
      exact hc (funext fun j => by simpa using congrFun h j.succ)
    intro i
    rw [Fin.sum_univ_succ]
    simpa [Nat.add_assoc] using hw i.val i.isLt
  · left
    apply singular 2 (n+1) (Fin.lastCases 0 c)
    · intro h
      exact hc (funext fun j => by simpa using congrFun h j.castSucc)
    intro i
    rw [Fin.sum_univ_castSucc]
    simpa using hw i.val i.isLt


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/10362ba2cd65363e49f7c40cb51e2937c2b1b191/reductions/OeisA228591.conjecture.R1.lean#L147-L327 (via LTS Wiki)
-- Adapted from the parent's unbounded_moments, including its triangular recovery
-- argument based on reductions/OeisA24356.conjecture.R1.H2.R1.lean.
/-- The common minors are nonzero infinitely often, even over any finite field. -/
theorem frequent (K : Type*) [Field K] [Fintype K] (s bound : ℕ) :
    let p (t : ℕ) := if Nat.Prime (2*t+1) then (1 : K) else 0
    ∃ n ≥ bound, (Matrix.of fun i j : Fin n =>
      p (i.val+j.val+s+1) - p (i.val+j.val+s)).det ≠ 0 := by
  intro p
  let indicator (s j : ℕ) : ℕ := if Nat.Prime (2*(j+s)+1) then 1 else 0
  let diff (s t : ℕ) : K := (indicator s (t+1) : K) - indicator s t
  have no_eventual_period (s N d : ℕ) (hd : 0 < d) :
      ¬ ∀ k ≥ N, indicator s (k + d) = indicator s k := by
    intro period
    obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * (N + s + 1) + 1)
    obtain ⟨r, hr⟩ := hprime.odd_of_ne_two (by omega)
    let k := r - s
    have hk : N ≤ k := by dsimp [k]; omega
    have hrep : 2 * (k + s) + 1 = p := by dsimp [k]; omega
    have iter (j : ℕ) : indicator s (k + j * d) = indicator s k := by
      induction j with
      | zero => simp
      | succ j ih =>
        rw [Nat.succ_mul, ← Nat.add_assoc, period _ (by omega), ih]
    have hcomp : ¬ Nat.Prime (p * (2 * d + 1)) :=
      Nat.not_prime_mul (by omega) (by omega)
    have hrep' : 2 * (k + p * d + s) + 1 = p * (2 * d + 1) := by
      calc
        _ = p * (2 * d) + (2 * (k + s) + 1) := by ring
        _ = _ := by rw [hrep]; ring
    have heq := iter p
    simp [indicator, hrep, hrep', hprime, hcomp] at heq
  have residual_fails (s d : ℕ)
      (c : Fin (d+1) → K) (last : c (Fin.last d) ≠ 0) :
      ∃ i, ∑ j, c j * diff s (i+j.val) ≠ 0 := by
    classical
    by_contra! rel
    let f (i : ℕ) : K := diff s i
    let state (i : ℕ) (j : Fin (d+1)) := f (i+j.val)
    have forward (i j : ℕ) (h : state i = state j) : state (i+1) = state (j+1) := by
      have next (v : Fin d) : f (i+1+v.val) = f (j+1+v.val) := by
        simpa [state, Nat.add_assoc, Nat.add_comm 1] using congrFun h v.succ
      have a := rel (i+1)
      have b := rel (j+1)
      change (∑ t, c t * f (i+1+t.val)) = 0 at a
      change (∑ t, c t * f (j+1+t.val)) = 0 at b
      rw [Fin.sum_univ_castSucc] at a b
      simp only [Fin.val_castSucc, Fin.val_last] at a b
      simp_rw [next] at a
      have tail := mul_left_cancel₀ last (add_left_cancel (a.trans b.symm))
      funext t
      exact Fin.lastCases tail (fun v => next v) t
    -- Track one extra bit to recover the sequence from its first differences.
    let pair (i : ℕ) := ((indicator s i : K), state i)
    obtain ⟨i, j, ne, eq⟩ := Finite.exists_ne_map_eq_of_infinite pair
    have impossible (i j : ℕ) (lt : i < j) (eq : pair i = pair j) : False := by
      have all_eq (t : ℕ) : state (i+t) = state (j+t) := by
        induction t with
        | zero => exact congrArg Prod.snd eq
        | succ t ih => exact forward _ _ ih
      have original (t : ℕ) : (indicator s (i+t) : K) = indicator s (j+t) := by
        induction t with
        | zero => exact congrArg Prod.fst eq
        | succ t ih =>
          have hd := congrFun (all_eq t) 0
          change (indicator s (i+t+1) : K) - indicator s (i+t) =
            (indicator s (j+t+1) : K) - indicator s (j+t) at hd
          rw [ih] at hd
          exact sub_left_inj.mp hd
      apply no_eventual_period s i (j-i) (by omega)
      intro k hk
      have h := original (k-i)
      rw [show i+(k-i) = k by omega, show j+(k-i) = k+(j-i) by omega] at h
      dsimp [indicator] at h ⊢
      split_ifs at * <;> simp_all
    rcases lt_or_gt_of_ne ne with h | h
    · exact impossible i j h eq
    · exact impossible j i h eq.symm

  have arbitrarily_large_minor (s : ℕ) :
      ∀ bound : ℕ, ∃ n ≥ bound,
        (Matrix.of fun i j : Fin n => diff s (i.val+j.val)).det ≠ 0 := by
    classical
    let hankel (f : ℕ → K) (n : ℕ) : Matrix (Fin n) (Fin n) K :=
      Matrix.of fun i j => f (i.val + j.val)
    let residual {d : ℕ} (f : ℕ → K) (c : Fin (d + 1) → K) (i : ℕ) : K :=
      ∑ k, c k * f (i + k.val)
    /- The adjugate fits a recurrence over the field to the first d rows. -/
    have fit (f : ℕ → K) (d : ℕ) :
        ∃ c : Fin (d + 1) → K, c (Fin.last d) = (hankel f d).det ∧
          ∀ i < d, residual f c i = 0 := by
      let A := hankel f d
      let b (i : Fin d) := f (i.val + d)
      let v := A.adjugate *ᵥ b
      let c : Fin (d + 1) → K := Fin.lastCases A.det (fun i => -v i)
      refine ⟨c, by simp [c, A], ?_⟩
      intro i hi
      have h := congrFun (show A *ᵥ v = A.det • b by
        rw [show v = A.adjugate *ᵥ b from rfl, Matrix.mulVec_mulVec, Matrix.mul_adjugate,
          Matrix.smul_mulVec, Matrix.one_mulVec]) (⟨i, hi⟩ : Fin d)
      change (∑ j : Fin d, f (i + j.val) * v j) = A.det * f (i + d) at h
      simp only [residual, Fin.sum_univ_castSucc, c, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.val_last, Fin.val_castSucc, neg_mul, Finset.sum_neg_distrib]
      rw [← h]
      simp [mul_comm]

    /- If the first failed window starts at d + r−1, order d + r is a
    nonsingular leading Hankel minor. Reverse the transformed final columns
    to expose a triangular block with the discrepancy on its diagonal. -/
    have recover (f : ℕ → K) (d r : ℕ) (c : Fin (d + 1) → K)
        (initial : (hankel f d).det ≠ 0)
        (good : ∀ t < d + r - 1, residual f c t = 0)
        (failure : residual f c (d + r - 1) ≠ 0) : (hankel f (d + r)).det ≠ 0 := by
      classical
      let e : Fin d ⊕ Fin r ≃ Fin (d + r) := finSumFinEquiv
      let A := (hankel f (d + r)).submatrix e e
      let shift (j : Fin r) (k : Fin (d + 1)) : Fin (d + r) := ⟨j.rev.val + k.val, by
        have := j.rev.isLt; have := k.isLt; omega⟩
      let col : Fin d ⊕ Fin r → (Fin d ⊕ Fin r → K) :=
        Sum.elim (fun j => Pi.single (.inl j) 1)
          (fun j => ∑ k, c k • Pi.single (e.symm (shift j k)) (1 : K))
      let T : Matrix (Fin d ⊕ Fin r) (Fin d ⊕ Fin r) K := Matrix.of fun i j => col j i
      have left (i) (j : Fin d) : (A * T) i (.inl j) = A i (.inl j) := by
        change (A *ᵥ Pi.single (.inl j) 1) i = _
        rw [Matrix.mulVec_single_one]; rfl
      have right (i) (j : Fin r) : (A * T) i (.inr j) = residual f c ((e i).val + j.rev.val) := by
        change (A *ᵥ ∑ k, c k • Pi.single (e.symm (shift j k)) (1 : K)) i = _
        rw [Matrix.mulVec_sum]
        rw [Finset.sum_apply]
        apply Finset.sum_congr rfl
        intro k _
        rw [Matrix.mulVec_smul A (c k), Matrix.mulVec_single_one]
        change c k * f ((e i).val + (e (e.symm (shift j k))).val) = _
        simp [shift, Nat.add_assoc]
      let D : Matrix (Fin r) (Fin r) K := Matrix.of fun i j => residual f c (d + i.val + j.rev.val)
      let C : Matrix (Fin r) (Fin d) K := Matrix.of fun i j => f (d + i.val + j.val)
      have eq : A * T = Matrix.fromBlocks (hankel f d) 0 C D := by
        ext i j
        cases i with
        | inl i =>
          cases j with
          | inl j => simpa [A, e, hankel] using left (.inl i) j
          | inr j =>
            rw [right]
            apply good
            change i.val + j.rev.val < d + r - 1
            have := i.isLt; have := j.rev.isLt; omega
        | inr i =>
          cases j with
          | inl j => simpa [A, C, e, hankel] using left (.inr i) j
          | inr j => exact right (.inr i) j
      have triangular : D.IsLowerTriangular := by
        intro i j h
        apply good
        change d + i.val + (r - (j.val + 1)) < d + r - 1
        change i.val < j.val at h
        have := j.isLt; omega
      have nonzero : D.det ≠ 0 := by
        rw [Matrix.det_of_isLowerTriangular D triangular]
        apply Finset.prod_ne_zero_iff.mpr
        intro i _
        change residual f c (d + i.val + (r - (i.val + 1))) ≠ 0
        rwa [show d + i.val + (r - (i.val + 1)) = d + r - 1 by have := i.isLt; omega]
      intro zero
      have zz : (A * T).det = 0 := by
        rw [Matrix.det_mul, show A.det = _ from Matrix.det_submatrix_equiv_self e _, zero, zero_mul]
      rw [eq, Matrix.det_fromBlocks_zero₁₂] at zz
      exact (mul_ne_zero initial nonzero) zz
    let f (i : ℕ) : K := diff s i
    have later (d : ℕ) (hd : (hankel f d).det ≠ 0) : ∃ n > d, (hankel f n).det ≠ 0 := by
      obtain ⟨c, last, first⟩ := fit f d
      have bad : ∃ i : ℕ, residual f c i ≠ 0 :=
        residual_fails s d c (last.symm ▸ hd)

      let i := Nat.find bad
      have fail : residual f c i ≠ 0 := Nat.find_spec bad
      have before (j : ℕ) (lt : j < i) : residual f c j = 0 :=
        not_not.mp (Nat.find_min bad lt)
      have le : d ≤ i := by
        by_contra! h
        exact fail (first i h)
      let r := i + 1 - d
      have total : d + r = i + 1 := by dsimp [r]; omega
      refine ⟨d + r, by omega, recover f d r c hd ?_ ?_⟩
      · simpa only [total, Nat.add_sub_cancel] using before
      · simpa only [total, Nat.add_sub_cancel] using fail
    intro bound
    induction bound with
    | zero => exact ⟨0, by omega, by simp⟩
    | succ b ih =>
      obtain ⟨n, ge, hn⟩ := ih
      obtain ⟨m, lt, hm⟩ := later n hn
      exact ⟨m, by omega, hm⟩

  obtain ⟨n,hn,ne⟩ := arbitrarily_large_minor s bound
  refine ⟨n,hn,?_⟩
  simpa only [diff,indicator,apply_ite (Nat.cast : ℕ → K),Nat.cast_one,Nat.cast_zero,p,
    Nat.add_assoc,Nat.add_comm 1 s] using ne
theorem central (bound : ℕ) :
    let p (t : ℕ) := if Nat.Prime (2*t+1) then (1 : ℤ) else 0
    ∃ n ≥ bound, (Matrix.of fun i j : Fin n =>
      p (i.val+j.val+2+1) - p (i.val+j.val+2)).det ≠ 0 := by
  intro p
  obtain ⟨n,hn,ne⟩ := frequent (ZMod 2) 2 bound
  refine ⟨n,hn,?_⟩
  intro h
  have hh := congrArg (Int.cast : ℤ → ZMod 2) h
  rw [Int.cast_det,Int.cast_zero] at hh
  apply ne
  let q (t : ℕ) := if Nat.Prime (2*t+1) then (1 : ZMod 2) else 0
  have eq : (Matrix.of fun i j : Fin n => q (i.val+j.val+2+1) - q (i.val+j.val+2)) =
      (Matrix.of fun i j : Fin n => p (i.val+j.val+2+1) - p (i.val+j.val+2)).map (Int.cast : ℤ → ZMod 2) := by
    ext i j
    simp [p,q]
  rw [← eq] at hh
  exact hh

/-- Both shifts have affine independence at the same arbitrarily large orders. -/
theorem simultaneous (bound : ℕ) :
    ∃ k ≥ bound, ∀ s ∈ ({1, 2} : Finset ℕ), ∀ b : Fin k → ℤ, (∑ j, b j) = 0 →
      (∀ i < k, (∑ j, if Nat.Prime (2*(i+j.val+s)+1) then b j else 0) = 0) → b = 0 := by
  obtain ⟨n,hn,ne⟩ := central bound
  refine ⟨n+1,by omega,?_⟩
  intro s hs b ht hw
  by_contra hb
  let p (t : ℕ) := if Nat.Prime (2*t+1) then (1 : ℤ) else 0
  obtain ⟨c,hc,rows⟩ := differences p s b ht hb (by
    intro i hi
    simpa [p,ite_mul] using hw i hi)
  exact ne (obstruction p hs c hc rows).1

theorem main : H1 → H2 → OMA.R_OeisA228591_conjecture_R1.H1 := by
  intro right left s k hs hk b ht hw
  obtain _ | n := k
  · omega
  by_contra hb
  let p (t : ℕ) := if Nat.Prime (2*t+1) then (1 : ℤ) else 0
  obtain ⟨c,hc,rows⟩ := differences p s b ht hb (by
    intro i hi
    simpa [p,ite_mul] using hw i hi)
  obtain ⟨h,h'⟩ := obstruction p hs c hc rows
  let D := fun (m : ℕ) => (Matrix.of fun i j : Fin m =>
    p (i.val+j.val+2+1) - p (i.val+j.val+2)).det
  have next : D (n+1) = 0 := h'.elim id (left n (by omega) h)
  have tail (r : ℕ) : D (n+r) = 0 ∧ D (n+r+1) = 0 := by
    induction r with
    | zero => exact ⟨h,next⟩
    | succ r ih =>
      rw [← Nat.add_assoc]
      exact ⟨ih.2,right (n+r) (by omega) ih.1 ih.2⟩
  obtain ⟨m,hm,ne⟩ := central n
  have hz := (tail (m-n)).1
  rw [Nat.add_sub_of_le hm] at hz
  exact ne hz

end OMA.R_OeisA228591_conjecture_R1_H1_R1
