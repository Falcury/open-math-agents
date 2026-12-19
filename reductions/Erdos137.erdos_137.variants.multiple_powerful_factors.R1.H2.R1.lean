import OMAReductions.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1
import Mathlib.RingTheory.Radical.NatInt

/-!
Credit: @Falcury. Overlap all translates of the seven shifts from @FelixDou's
identity in the merged R2 reduction. Put y=u+5. The difference between
(y+5)(y+1)^3(y-4)^2 and (y-5)(y-1)^3(y+4)^2 is 432y, with bounded gcd.
This motivates the fixed radical estimate H2 with exponent 17/3 below 6.

Write D(x) for the product of primes occurring exactly once in x. H2
forces the product of D over the seven shifts to exceed u^4. If all those
primes are small, multiply over n consecutive values of u, and apply H1
to each of the seven columns. This is inconsistent already for t > b²/2.
No estimate on the rate of growth of t relative to b is needed above that.

Source for the shifts: https://github.com/lefttosolve2/open-math-agents/blob/6ca037177030d42d7386d3ee69854eaf28aa996f/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.lean (via LTS Wiki)
-/

open Filter Finset UniqueFactorizationMonoid

namespace OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1_H2_R1

/-- Each prime contributes at most one more multiple than in [1,n].
The product is thus bounded by n! times the primorial of b. -/
def H1 : Prop :=
  ∀ a : ℕ, 0 < a → ∀ᶠ b : ℕ in atTop, ∀ m : ℕ,
    let n := b / a - 10
    (∏ i ∈ Ioc 0 n, ∏ p ∈ (Nat.primesLE b).filter (fun p => p ∣ m + i), p) ^ 14
      ≤ b ^ (15 * n)

/-- A radical estimate for just one fixed pattern of translates. -/
def H2 : Prop :=
  ∀ᶠ u : ℕ in atTop, (u + 10) ^ 17 ≤
    (∏ j ∈ ({0,1,4,5,6,9,10} : Finset ℕ), radical (u + j)) ^ 3

-- @nathanrblum-lab
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6ca037177030d42d7386d3ee69854eaf28aa996f/reductions/Erdos137.erdos_137.variants.multiple_powerful_factors.R2.H2.R1.lean#L23-L42 (via LTS Wiki)
lemma radical_sq_le_single (n : ℕ) (hn : n ≠ 0) :
    radical n ^ 2 ≤ n * ∏ p ∈ n.primeFactors.filter (fun p => ¬ p ^ 2 ∣ n), p := by
  calc
    _ = ∏ p ∈ n.primeFactors, p ^ 2 := by
      rw [Nat.radical_eq_prod_primeFactors, Finset.prod_pow]
    _ ≤ ∏ p ∈ n.primeFactors,
        p ^ n.factorization p * (if ¬ p ^ 2 ∣ n then p else 1) := by
      apply Finset.prod_le_prod'
      intro p hp
      obtain ⟨hprime, hdvd, _⟩ := Nat.mem_primeFactors.mp hp
      by_cases hd : p ^ 2 ∣ n
      · simpa [hd] using Nat.pow_le_pow_right hprime.pos
          ((hprime.pow_dvd_iff_le_factorization hn).mp hd)
      · have hpos := hprime.factorization_pos_of_dvd hn hdvd
        have hlt : ¬ 2 ≤ n.factorization p :=
          fun h => hd ((hprime.pow_dvd_iff_le_factorization hn).mpr h)
        have he : n.factorization p = 1 := by omega
        rw [if_pos hd, he, pow_one, pow_two]
    _ = _ := by
      rw [Finset.prod_mul_distrib, ← Nat.prod_primeFactors_pow_factorization hn, Finset.prod_filter]

lemma row {u : ℕ} (hu : 0 < u) (S : Finset ℕ) (hc : S.card = 7)
    (hs : ∀ j ∈ S, j ≤ 10) (D : ℕ → ℕ)
    (hD : ∀ j ∈ S, radical (u+j) ^ 2 ≤ (u+j) * D (u+j))
    (hr : (u+10)^17 ≤ (∏ j ∈ S, radical (u+j))^3) :
    u^4 ≤ ∏ j ∈ S, D (u+j) := by
  let R := ∏ j ∈ S, radical (u+j)
  let A := ∏ j ∈ S, D (u+j)
  have he : R^2 ≤ (u+10)^7 * A := by
    dsimp [R,A]
    rw [← prod_pow, ← hc, ← prod_const, ← prod_mul_distrib]
    exact prod_le_prod' (fun j hj => (hD j hj).trans
      (Nat.mul_le_mul_right _ (Nat.add_le_add_left (hs j hj) u)))
  have hp : (u+10)^21 * (u^4)^3 ≤ (u+10)^21 * A^3 := calc
    _ ≤ (u+10)^21 * ((u+10)^4)^3 := by gcongr; omega
    _ = (u+10)^33 := by ring
    _ ≤ (u+10)^34 := Nat.pow_le_pow_right (by omega) (by decide)
    _ = ((u+10)^17)^2 := by ring
    _ ≤ (R^3)^2 := Nat.pow_le_pow_left hr _
    _ = (R^2)^3 := by ring
    _ ≤ ((u+10)^7 * A)^3 := Nat.pow_le_pow_left he _
    _ = _ := by ring
  exact (Nat.pow_le_pow_iff_left (by decide : 3 ≠ 0)).mp
    (Nat.le_of_mul_le_mul_left hp (by positivity))

lemma height {b t : ℕ} (hb : 256 < b) (ht : b^2 < t + b) : b^15 < t^8 := by
  have ht' : b^2 ≤ 2*t := by nlinarith
  have hh : 256 * b^15 < 256 * t^8 := calc
    _ < b * b^15 := Nat.mul_lt_mul_of_pos_right hb (by positivity)
    _ = (b^2)^8 := by ring
    _ ≤ (2*t)^8 := Nat.pow_le_pow_left ht' _
    _ = _ := by ring
  exact Nat.lt_of_mul_lt_mul_left hh

theorem main : H1 → H2 → OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1.H2 := by
  classical
  intro budget bound a ha
  obtain ⟨U,hU⟩ := eventually_atTop.mp bound
  filter_upwards [budget a ha, eventually_gt_atTop 256, eventually_ge_atTop U,
    eventually_ge_atTop (11*a)] with b hb hb' hU' hlarge
  intro t ht hs
  let n := b/a - 10
  have hn : 0 < n := Nat.sub_pos_of_lt ((Nat.le_div_iff_mul_le ha).mpr hlarge)
  have hl := Nat.div_le_self b a
  let S : Finset ℕ := {0,1,4,5,6,9,10}
  have hc : S.card = 7 := by decide
  have hS : ∀ j ∈ S, j ≤ 10 := by decide
  let D := fun x : ℕ => ∏ p ∈ (Nat.primesLE b).filter (fun p => p ∣ x), p
  by_contra hno
  have hr (i : ℕ) (hi : i ∈ Ioc 0 n) :
      t^4 ≤ ∏ j ∈ S, D (t+i+j) := by
    obtain ⟨hi0,hin⟩ := mem_Ioc.mp hi
    refine (Nat.pow_le_pow_left (Nat.le_add_right t i) 4).trans
      (row (by omega) S hc hS D ?_ (hU _ (by omega)))
    intro j hj
    have hj' := hS j hj
    have hout : t+i+j ≤ t+b/a := by dsimp [n] at hin; omega
    apply (radical_sq_le_single _ (by omega : t+i+j ≠ 0)).trans
    apply Nat.mul_le_mul_left
    apply prod_le_prod_of_subset_of_one_le'
    · intro p hp
      obtain ⟨hpf,hns⟩ := mem_filter.mp hp
      obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hpf
      have hpb : p ≤ b := le_of_not_gt fun h =>
        hno ⟨t+i+j,p,by omega,hout,h,hpr,hd,hns⟩
      exact mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨hpb,hpr⟩,hd⟩
    · intro p hp _
      exact (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.pos
  have hcol (j : ℕ) : (∏ i ∈ Ioc 0 n, D (t+i+j))^14 ≤ b^(15*n) := by
    simp_rw [show ∀ i : ℕ, t+i+j = t+j+i by intro i; omega]
    exact hb (t+j)
  have htotal : ((t^4)^n)^14 ≤ (b^(15*n))^7 := calc
    _ = (∏ _i ∈ Ioc 0 n, t^4)^14 := by simp
    _ ≤ (∏ i ∈ Ioc 0 n, ∏ j ∈ S, D (t+i+j))^14 := Nat.pow_le_pow_left (prod_le_prod' hr) _
    _ = ∏ j ∈ S, (∏ i ∈ Ioc 0 n, D (t+i+j))^14 := by rw [Finset.prod_comm, Finset.prod_pow]
    _ ≤ ∏ _j ∈ S, b^(15*n) := prod_le_prod' (fun j _ => hcol j)
    _ = _ := by rw [prod_const,hc]
  have hlt : b^15 < t^8 := height hb' (by omega)
  apply (not_lt_of_ge htotal)
  calc
    _ = (b^15)^(n*7) := by rw [← pow_mul, ← pow_mul, Nat.mul_assoc]
    _ < (t^8)^(n*7) := Nat.pow_lt_pow_left hlt (by positivity)
    _ = _ := by simp only [← pow_mul]; ring_nf

end OMA.R_Erdos137_erdos_137_variants_multiple_powerful_factors_R1_H2_R1
