import FormalConjectures.ErdosProblems.«406»
import Mathlib

-- Reduction Erdos406.erdos_406.R2 of Erdős Problem 406
-- Credit: @Falcury

/-! Digit sum growth under addition of a shifted copy.

If the ternary digits of x lie in {0,1}, every shift r gives the same
increase s(x) in the ternary digit sum s(x + 3^r x) relative to s(x).
At x = 4^m and r = 1 this is the increase from one power of four to the
next. The upper estimate below needs just one shift, allowed to vary
with m. Both comparisons use the sublinear scale m^(2/3). -/

namespace OMA.R_Erdos406_erdos_406_R2

open Nat

/-- Two possibly different words can be superimposed with no carry. -/
theorem superpose {x y : ℕ} (hx : digits 3 x ⊆ [0,1]) (hy : digits 3 y ⊆ [0,1]) :
    (digits 3 (x+y)).sum = (digits 3 x).sum + (digits 3 y).sum := by
  induction x using Nat.strong_induction_on generalizing y with
  | h x ih =>
    by_cases zx : x = 0
    · simp [zx]
    by_cases zy : y = 0
    · simp [zy]
    have dx := digits_eq_cons_digits_div (by decide : 1 < 3) zx
    have dy := digits_eq_cons_digits_div (by decide : 1 < 3) zy
    rw [dx, List.cons_subset] at hx
    rw [dy, List.cons_subset] at hy
    obtain ⟨rx, tx⟩ := hx
    obtain ⟨ry, ty⟩ := hy
    simp at rx ry
    have h := ih (x/3) (by omega) tx ty
    rw [digits_eq_cons_digits_div (by decide : 1 < 3) (show x+y ≠ 0 by omega), dx, dy,
      show (x+y)/3 = x/3+y/3 by omega]
    simp only [List.sum_cons, h]
    omega

private theorem shift {x : ℕ} (hx : digits 3 x ⊆ [0,1]) (r : ℕ) :
    digits 3 (3^r*x) ⊆ [0,1] ∧ (digits 3 (3^r*x)).sum = (digits 3 x).sum := by
  by_cases z : x=0
  · simp [z]
  induction r with
  | zero => simpa using hx
  | succ r ih =>
    rw [pow_succ', mul_assoc, digits_base_mul (by decide) (by positivity)]
    simp [List.cons_subset, ih.1, ih.2]

theorem all_shifts {x : ℕ} (hx : digits 3 x ⊆ [0,1]) (r : ℕ) :
    (digits 3 ((1+3^r)*x)).sum = 2*(digits 3 x).sum := by
  obtain ⟨copy, same⟩ := shift hx r
  rw [add_mul, one_mul, superpose hx copy, same, two_mul]

/-- On taking r = 1 we get maximal growth on the powers of four. -/
theorem next_power {m : ℕ} (h : digits 3 (4^m) ⊆ [0,1]) :
    (digits 3 (4^(m+1))).sum = 2*(digits 3 (4^m)).sum := by
  rw [pow_succ']
  exact all_shifts h 1

private theorem even_exponent (k : ℕ) (h : digits 3 (2^k) ⊆ [0,1]) :
    2^k = 4^(k/2) := by
  have p : 2^(2*(k/2)) = 4^(k/2) := by rw [pow_mul]; rfl
  by_cases even : k%2=0
  · rwa [show 2*(k/2)=k by omega] at p
  have f : 2^k = 4^(k/2)*2 := by
    conv => lhs; rw [show k=2*(k/2)+1 by omega, pow_succ, p]
  have low : 2^k % 3 ∈ [0,1] := h (by
    rw [digits_eq_cons_digits_div (by decide : 1 < 3) (by positivity)]
    exact List.mem_cons_self)
  have rem : 4^(k/2) % 3 = 1 := by rw [Nat.pow_mod]; simp
  rw [f, Nat.mul_mod, rem] at low
  contradiction

/-- A lower estimate on a single digit sum, well below a linear bound. -/
def H1 : Prop := ∃ a : ℕ, ∀ m : ℕ, a ≤ m →
  m^2 < (digits 3 (4^m)).sum ^ 3

/-- A bound for the increase at some positive shift. The shift 1
compares consecutive powers of four, with no odd exponents involved. -/
def H2 : Prop := ∃ b : ℕ, ∀ m : ℕ, b ≤ m → ∃ r : ℕ, 1 ≤ r ∧
  ((digits 3 ((1+3^r)*4^m)).sum - (digits 3 (4^m)).sum)^3 ≤ m^2

theorem main : H1 → H2 → type_of% @Erdos406.erdos_406 := by
  rintro ⟨a, lower⟩ ⟨b, upper⟩
  apply ((Set.finite_Iic (a+b)).image (fun m : ℕ => 4^m)).subset
  rintro x ⟨⟨k, hk⟩, h⟩
  have hx : x = 4^(k/2) := hk.trans (even_exponent k (hk ▸ h))
  refine ⟨k/2, ?_, hx.symm⟩
  change k/2 ≤ a+b
  by_contra fail
  rw [hx] at h
  obtain ⟨r, _, step⟩ := upper (k/2) (by omega)
  rw [all_shifts h r, two_mul, Nat.add_sub_cancel] at step
  exact (lower (k/2) (by omega)).not_ge step

end OMA.R_Erdos406_erdos_406_R2
