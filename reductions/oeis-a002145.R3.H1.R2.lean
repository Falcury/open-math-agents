import OMAReductions.R_oeis_a002145_R3

-- Reduction oeis-a002145.R3.H1.R2 of step oeis-a002145.R3.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a002145_R3_H1_R2

open Finset

/-- Subtract two from the bit-length-weighted prime indicator on the
odd numbers. Only the cubic term retains the ternary correlation. -/
private lemma expansion {α : Type} (D : Finset (α × α × α)) (w : α → ℤ)
    (rot : ∀ f : α → α → α → ℤ, ∑ t ∈ D, f t.1 t.2.1 t.2.2 = ∑ t ∈ D, f t.2.1 t.2.2 t.1) :
    ∑ t ∈ D, w t.1 * w t.2.1 * w t.2.2 =
      (∑ t ∈ D, (w t.1 - 2) * (w t.2.1 - 2) * (w t.2.2 - 2)) +
      6 * (∑ t ∈ D, w t.1 * w t.2.1) - (12 * (∑ t ∈ D, w t.1) - 8 * (D.card : ℤ)) := by
  have pair (x y z : ℤ) : x*y*z =
      (x-2)*(y-2)*(z-2) + 2*(x*y + y*z + z*x) - 4*(x+y+z) + 8 := by ring
  have he (t : α × α × α) := pair (w t.1) (w t.2.1) (w t.2.2)
  have h1 := rot (fun x _ _ => w x)
  have h2 := rot (fun _ y _ => w y)
  have h12 := rot (fun x y _ => w x * w y)
  have h23 := rot (fun _ y z => w y * w z)
  simp only [he, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
  rw [← h23, ← h12, ← h2, ← h1]
  ring

private lemma identity (p : ℕ) :
  let D := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  let w := fun i : Fin (p+1) => if i.val.Prime then (↑(p.log2+1 : ℕ) : ℤ) else 0
  let T := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime ∧
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  (T.card : ℤ) * (↑(p.log2+1 : ℕ) : ℤ)^3 =
    (∑ t ∈ D, (w t.1 - 2) * (w t.2.1 - 2) * (w t.2.2 - 2)) +
    6 * (∑ t ∈ D, w t.1 * w t.2.1) - (12 * (∑ t ∈ D, w t.1) - 8 * (D.card : ℤ)) := by
  intro D w T
  have rot (f : Fin (p+1) → Fin (p+1) → Fin (p+1) → ℤ) :
      ∑ t ∈ D, f t.1 t.2.1 t.2.2 = ∑ t ∈ D, f t.2.1 t.2.2 t.1 := by
    refine sum_bij' (fun t _ => (t.2.2,t.1,t.2.1)) (fun t _ => (t.2.1,t.2.2,t.1))
      ?_ ?_ (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    all_goals
      intro t ht
      simp only [D, mem_filter, mem_univ, true_and] at ht ⊢
      omega
  rw [← expansion D w rot]
  have hT : T = D.filter fun t => t.1.val.Prime ∧ t.2.1.val.Prime ∧ t.2.2.val.Prime := by
    ext t
    simp only [T, D, mem_filter]
    tauto
  rw [hT, ← nsmul_eq_mul, ← sum_const, sum_filter]
  refine sum_congr rfl fun t _ => ?_
  by_cases a : t.1.val.Prime <;> by_cases b : t.2.1.val.Prime <;>
    by_cases c : t.2.2.val.Prime <;> simp [w,a,b,c,pow_succ]

/-- A lower bound for all ordered pairs of odd primes with sum below p. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=3 → 1048576 < p →
  let D := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  let w := fun i : Fin (p+1) => if i.val.Prime then (↑(p.log2+1 : ℕ) : ℤ) else 0
  (p : ℤ)^2 ≤ ∑ t ∈ D, w t.1 * w t.2.1

/-- A first moment with only one prime coordinate, corrected for the size of the simplex. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=3 → 1048576 < p →
  let D := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  let w := fun i : Fin (p+1) => if i.val.Prime then (↑(p.log2+1 : ℕ) : ℤ) else 0
  5 * (12 * (∑ t ∈ D, w t.1) - 8 * (D.card : ℤ)) ≤ 22 * (p : ℤ)^2

/-- A one-sided bound on the signed convolution after removing the constant two. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p%4=3 → 1048576 < p →
  let D := (univ : Finset (Fin (p+1) × Fin (p+1) × Fin (p+1))).filter fun t =>
    t.1.val%2=1 ∧ t.2.1.val%2=1 ∧ t.2.2.val%2=1 ∧ t.1.val+t.2.1.val+t.2.2.val=p
  let w := fun i : Fin (p+1) => if i.val.Prime then (↑(p.log2+1 : ℕ) : ℤ) else 0
  2 * (∑ t ∈ D, (w t.1 - 2) * (w t.2.1 - 2) * (w t.2.2 - 2)) ≥ -((p : ℤ)^2)

theorem main : H1 → H2 → H3 → OMA.R_oeis_a002145_R3.H1 := by
  intro h1 h2 h3 p hp hr hl T
  have a := h1 p hp hr hl
  have b := h2 p hp hr hl
  have c := h3 p hp hr hl
  have d := identity p
  dsimp only at a b c d
  change (T.card : ℤ) * (↑(p.log2+1 : ℕ) : ℤ)^3 = _ at d
  have pos : 0 < (p : ℤ)^2 := by positivity
  have h : (p : ℤ)^2 < (T.card : ℤ) * (↑(p.log2+1 : ℕ) : ℤ)^3 := by
    linarith only [a,b,c,d,pos]
  apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < (p.log2+1)^3)).mpr
  exact_mod_cast h

end OMA.R_oeis_a002145_R3_H1_R2
