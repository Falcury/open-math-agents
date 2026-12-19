import OMAReductions.R_oeis_a088258_R1
import Mathlib

/-!
Credit: @Falcury. For a twin center x and a small positive integer a,
Fermat gives a^x ≡ a² modulo x-1 and a^x ≡ 1 modulo x+1. Therefore
2a^x ≡ (a²-1)(x+1)+2 modulo (x-1)(x+1). All bases up to n give
small least residues if x=n! lies between twin primes.

First remove an explicit family of indices by Wilson reflection at
primes p=n+b+1 with 0≤b≤n. When (b!)²=1 modulo p, the reflection
forces (n!)²=1 modulo p too. This includes b=0 and b=1 as well as
b=n for odd n when 2n+1 is prime.

H2 asks for one large residue among n-1 bases, only on indices passing
this sieve. No distribution or independence assumption is built in.
-/

namespace OMA.R_oeis_a088258_R1_H2_R1
open Filter

/-- A bound for simultaneous Fermat residues, with no factorials. -/
def H1 : Prop :=
  ∀ x : ℕ, 4 ≤ x → (x-1).Prime → (x+1).Prime → ∀ a : ℕ, 0 < a → a < x-1 →
    (2*a^x) % ((x-1)*(x+1)) ≤ (a^2-1)*(x+1)+2

/-- Eventual escape from the initial interval after the reflection sieve. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop,
    (∀ b : ℕ, b ≤ n → (n+b+1).Prime → ¬ b.factorial^2 ≡ 1 [MOD n+b+1]) →
    ∃ a : ℕ, 2 ≤ a ∧ a ≤ n ∧
      n^2 * (n.factorial+1) < (2*a^n.factorial) % ((n.factorial-1)*(n.factorial+1))

-- @Deldor14
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c1cc1fa63d25a0249b1bb3bf31f5c744aced6c5d/reductions/oeis-a064224.R2.H2.R1.H1.R1.lean#L11-L24 (via LTS Wiki)
lemma reflectedWilson (p : ℕ) [Fact p.Prime] (n b : ℕ) (h : p = n+b+1) :
    (n.factorial : ZMod p) * ((-1 : ZMod p)^b * b.factorial) = -1 := by
  induction b generalizing n with
  | zero =>
    rw [show n = p-1 by omega]
    simp
  | succ b ih =>
    have prev := ih (n+1) (by omega)
    have hz : ((n+1 : ℕ) : ZMod p) + ((b+1 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, show n+1+(b+1) = p by omega, ZMod.natCast_self]
    rw [Nat.factorial_succ, Nat.cast_mul, pow_succ]
    rw [Nat.factorial_succ, Nat.cast_mul] at prev
    rw [eq_neg_of_add_eq_zero_left hz] at prev
    linear_combination prev

lemma size {n : ℕ} (hn : 4 ≤ n) : 2*n+1 < n.factorial-1 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  induction k with
  | zero => decide
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ]
    have h := Nat.mul_le_mul_right (4+k).factorial (show 2 ≤ 4+k+1 by omega)
    omega

lemma reflected {n b p : ℕ} (hp : p.Prime) (he : p = n+b+1)
    (hb : b.factorial^2 ≡ 1 [MOD p]) :
    p ∣ n.factorial-1 ∨ p ∣ n.factorial+1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hz : (b.factorial : ZMod p)^2 = 1 := by
    simpa using (ZMod.natCast_eq_natCast_iff _ _ p).mpr hb
  have h := congrArg (fun z : ZMod p => z^2) (reflectedWilson p n b he)
  have he2 : ((-1 : ZMod p)^b)^2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; simp
  change ((n.factorial : ZMod p) * ((-1 : ZMod p)^b * b.factorial))^2 = (-1)^2 at h
  rw [mul_pow,mul_pow,he2,hz,one_mul,mul_one] at h
  have hzero : ((n.factorial : ZMod p)-1) * ((n.factorial : ZMod p)+1) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp hzero with hm|hp'
  · left
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    rw [Nat.cast_sub (Nat.factorial_pos n), Nat.cast_one]
    exact hm
  · right
    apply (ZMod.natCast_eq_zero_iff _ p).mp
    simpa using hp'

lemma passes {n : ℕ} (hn : 4 ≤ n) (hp : (n.factorial+1).Prime)
    (hm : (n.factorial-1).Prime) :
    ∀ b : ℕ, b ≤ n → (n+b+1).Prime → ¬ b.factorial^2 ≡ 1 [MOD n+b+1] := by
  intro b hb hq hmod
  have hlt := size hn
  rcases reflected hq rfl hmod with h | h
  · have := (Nat.prime_dvd_prime_iff_eq hq hm).mp h
    omega
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp h
    omega

theorem main : H1 → H2 → OMA.R_oeis_a088258_R1.H2 := by
  intro small escape
  obtain ⟨N,hN⟩ := eventually_atTop.mp escape
  refine (Set.finite_Iic (max N 4)).subset ?_
  rintro n ⟨hp,hm⟩
  rw [Set.mem_Iic]
  by_contra! hlarge
  have hn : 4 ≤ n := by omega
  have hlt := size hn
  obtain ⟨a,ha,han,hgt⟩ := hN n (by omega) (passes hn hp hm)
  apply hgt.not_ge
  refine (small n.factorial (by omega) hm hp a (by omega) (by omega)).trans ?_
  have hsq := Nat.pow_le_pow_left han 2
  have ha2 : 1 ≤ a^2 := by nlinarith
  have hle : a^2-1+1 ≤ n^2 := by omega
  have h := Nat.mul_le_mul_right (n.factorial+1) hle
  rw [Nat.add_mul,one_mul] at h
  omega

end OMA.R_oeis_a088258_R1_H2_R1
