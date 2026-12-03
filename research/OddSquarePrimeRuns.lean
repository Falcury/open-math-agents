import Mathlib
import FormalConjectures.Wikipedia.Schinzel
import OMAStatements.S_oeis_a354499

/-! Conditional unboundedness of OEIS A354499. Schinzel's hypothesis is an explicit
argument. For every odd prime, one nonsquare avoids all square offsets at once. -/
namespace OddSquarePrimeRuns
open Polynomial
open OMA.S_oeis_a354499

def offset (i : ℕ) := (2*i+1)^2

/-- One residue avoids divisibility for all indices, even before truncating the family. -/
theorem avoids_prime (p : ℕ) (hp : p.Prime) : ∃ t : ℕ, ∀ i, ¬p ∣ t+offset i := by
  by_cases h : p = 2
  · subst p
    refine ⟨0,fun i => ?_⟩
    simp [offset, Nat.dvd_iff_mod_eq_zero, Nat.pow_mod, Nat.add_mod]
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨u,hu⟩ := FiniteField.exists_nonsquare (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  refine ⟨(-u).val, fun i hd => hu ⟨2*(i : ZMod p)+1, ?_⟩⟩
  have he := (ZMod.natCast_eq_zero_iff _ _).mpr hd
  push_cast [offset] at he
  rw [ZMod.natCast_zmod_val] at he
  linear_combination -he

/-- For any finite sieve there is a positive shift for which all odd-square
values survive. The same shift works for infinitely many indices simultaneously. -/
theorem evades_finite_sieve (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (L : ℕ) :
    ∃ n > L, ∀ p ∈ P, ∀ i, ¬p ∣ offset i + 2*n := by
  classical
  let Q := insert 2 P
  have hQ (p : ℕ) (hp : p ∈ Q) : p.Prime := by
    rcases Finset.mem_insert.mp hp with rfl | h
    · exact Nat.prime_two
    · exact hP p h
  let r (p : ℕ) := if hp : p.Prime then (avoids_prime p hp).choose else 0
  have hr {p : ℕ} (h : p.Prime) (i : ℕ) : ¬ p ∣ r p + offset i := by
    simpa [r,h] using (avoids_prime p h).choose_spec i
  obtain ⟨k,hk⟩ := Nat.chineseRemainderOfFinset r id Q (fun p hp => (hQ p hp).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (hQ p hp) (hQ q hq)).mpr hne)
  let M := ∏ p ∈ Q, p
  let t := k + M*(2*L+2)
  have hM : 0 < M := Finset.prod_pos fun p hp => (hQ p hp).pos
  have good (p : ℕ) (hp : p ∈ Q) (i : ℕ) : ¬ p ∣ t+offset i := by
    have d : p ∣ M := Finset.dvd_prod_of_mem id hp
    have z := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left d (2*L+2))
    have ht : t ≡ r p [MOD p] := by simpa [t] using (hk p hp).add z
    exact fun h => hr (hQ p hp) i (((ht.add_right (offset i)).dvd_iff (dvd_refl p)).mp h)
  have parity := good 2 (Finset.mem_insert_self 2 P) 0
  simp only [offset, Nat.mul_zero, zero_add, one_pow, Nat.dvd_iff_mod_eq_zero] at parity
  have he : 2*(t/2) = t := by omega
  have large : 2*L+2 ≤ t := by dsimp [t]; nlinarith
  exact ⟨t/2, by omega, fun p hp i => by
    rw [he,Nat.add_comm]
    exact good p (Finset.mem_insert_of_mem hp) i⟩

noncomputable def poly (i : ℕ) : ℤ[X] := X+C (offset i : ℤ)
noncomputable def family (m : ℕ) := (Finset.range (m+1)).image poly

theorem admissible (m : ℕ) : SchinzelCondition (family m) := by
  intro p hp
  obtain ⟨t,ht⟩ := avoids_prime p hp
  refine ⟨t, fun f hf => ?_⟩
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
  simpa [poly] using (show ¬ (p : ℤ) ∣ ((t+offset i : ℕ) : ℤ) by exact_mod_cast ht i)

theorem shape (i : ℕ) : BunyakovskyCondition (poly i) := by
  refine ⟨?_,?_,?_⟩
  · exact (degree_X_add_C _).ge
  · simpa [poly, sub_eq_add_neg] using (irreducible_X_sub_C (-(offset i : ℤ)))
  · rw [show (poly i).leadingCoeff = 1 from monic_X_add_C _]; decide

theorem composite_exists (n : ℕ) : Set.Nonempty {k : ℕ | ¬ ((2*k+1)^2+2*n).Prime} := by
  by_cases hn : n = 0
  · exact ⟨0,by simp [hn]⟩
  refine ⟨2*n+1,?_⟩
  change ¬ ((2*(2*n+1)+1)^2+2*n).Prime
  rw [show (2*(2*n+1)+1)^2+2*n = (2*n+1)*(4*(2*n+1)+5) by ring]
  exact Nat.not_prime_mul (by omega) (by omega)

/-- Runs of exactly one prime occur arbitrarily far out, unconditionally.
For each prime p congruent to 1 modulo 6, the next offset p+8 is divisible by 3. -/
theorem arbitrarily_large_singletons (L : ℕ) : ∃ n > L, a n = 1 := by
  obtain ⟨p,hp,hL,hr⟩ := Nat.exists_prime_gt_modEq_one (2*L+6) (by decide : 6 ≠ 0)
  change p % 6 = 1 % 6 at hr
  let n := p / 2
  have he : 2*n+1 = p := by dsimp [n]; omega
  have good : ((2*0+1)^2+2*n).Prime := by simpa [Nat.add_comm] using (he.symm ▸ hp : (2*n+1).Prime)
  have bad : ¬ ((2*1+1)^2+2*n).Prime := by
    intro prime
    have d : 3 ∣ ((2*1+1)^2+2*n) := by
      norm_num
      rw [Nat.dvd_iff_mod_eq_zero]
      omega
    have := (Nat.dvd_prime prime).mp d
    norm_num at this
    omega
  have hu : a n ≤ 1 := Nat.sInf_le (s := {k : ℕ | ¬ ((2*k+1)^2+2*n).Prime}) bad
  have hbad := Nat.sInf_mem (composite_exists n)
  change ¬ ((2*a n+1)^2+2*n).Prime at hbad
  have hn : a n ≠ 0 := by
    intro h
    rw [h] at hbad
    exact hbad good
  exact ⟨n,by dsimp [n]; omega,by omega⟩

/-- Assuming H, arbitrarily large arguments have runs of any prescribed minimum length. -/
theorem unbounded (hypothesis : type_of% @Schinzel.schinzel_conjecture) (m L : ℕ) :
    ∃ n > L, m ≤ a n := by
  have hh := hypothesis (family m) (fun f hf => by
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hf
    exact shape i) (admissible m)
  obtain ⟨t,ht,htL⟩ := (Set.infinite_coe_iff.mp hh).exists_gt (2*L+2)
  have prime_at (i : ℕ) (hi : i ≤ m) : (t+offset i).Prime := by
    have hh := ht (poly i) (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega),rfl⟩)
    have he : (poly i).eval (t : ℤ) = ((t+offset i : ℕ) : ℤ) := by simp [poly]
    rw [he, Int.natAbs_natCast] at hh
    exact hh
  have hp : (t+1).Prime := by simpa [offset] using prime_at 0 (Nat.zero_le _)
  have par := hp.eq_two_or_odd
  have he : 2*(t/2) = t := by omega
  refine ⟨t/2, by omega, ?_⟩
  have hbad := Nat.sInf_mem (composite_exists (t/2))
  change ¬ ((2*a (t/2)+1)^2 + 2*(t/2)).Prime at hbad
  by_contra! h
  have good := prime_at (a (t/2)) (Nat.le_of_lt h)
  exact hbad (by simpa [he,offset,Nat.add_comm] using good)

/-- The upper bound in the original conjecture contradicts Schinzel's hypothesis H. -/
theorem incompatible (hypothesis : type_of% @Schinzel.schinzel_conjecture) :
    ¬ (type_of% @OMA.S_oeis_a354499.main) := by
  obtain ⟨n,hn,hr⟩ := unbounded hypothesis 19 0
  intro h
  have := h.1 n hn
  omega

end OddSquarePrimeRuns
