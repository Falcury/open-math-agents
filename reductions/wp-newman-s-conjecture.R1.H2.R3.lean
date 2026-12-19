import OMAReductions.R_wp_newman_s_conjecture_R1

-- Reduction wp-newman-s-conjecture.R1.H2.R3 of step wp-newman-s-conjecture.R1.H2
-- Credit: @Falcury

/-!
# Multiplicative generation of partition residues

For each modulus, separate the arithmetic of finding generators from the question
of realizing their products. A proper subgroup of the units admits a nontrivial
annihilating character, which can be raised to a power of prime order. A value
with gcd p can be normalized to p by lifting a unit from the quotient modulus.
This leaves only the assembly of divisors, using a single prime at each step,
followed by multiplication by a unit.

Each condition is necessary for surjectivity. No distribution or frequency
hypothesis is made, and the index realizing a product can be unrelated to
the indices of the factors.
-/

namespace OMA.R_wp_newman_s_conjecture_R1_H2_R3

/-- A multiplicatively closed set of units is everything as soon as it
escapes the kernel of every character of prime order. -/
private lemma unit_test {G : Type} [CommGroup G] [Finite G] (P : G → Prop)
    (one : P 1) (mul : ∀ a b, P a → P b → P (a * b))
    (detect : ∀ χ : G →* ℂˣ, (orderOf χ).Prime → ∃ u, P u ∧ χ u ≠ 1) :
    ∀ x, P x := by
  classical
  have pow (a : G) (ha : P a) (k : ℕ) : P (a ^ k) := by
    induction k with
    | zero => simpa
    | succ k ih => rw [pow_succ]; exact mul _ _ ih ha
  have inv (a : G) (ha : P a) : P a⁻¹ := by
    have e : a ^ (orderOf a - 1) = a⁻¹ := by
      apply mul_right_cancel (b := a)
      rw [← pow_succ, Nat.sub_add_cancel (orderOf_pos a), pow_orderOf_eq_one, inv_mul_cancel]
    exact e ▸ pow a ha (orderOf a - 1)
  let S : Subgroup G := {
    carrier := {x | P x}
    one_mem' := one
    mul_mem' := mul _ _
    inv_mem' := inv _
  }
  intro x
  change x ∈ S
  apply (CommGroup.forall_monoidHom_apply_eq_one_iff ℂ S x).mp
  intro χ hχ
  by_contra hx
  have hne : χ ≠ 1 := fun h => hx (by rw [h]; rfl)
  let : Finite (G →* ℂˣ) :=
    Finite.of_equiv G (CommGroup.monoidHom_mulEquiv_of_hasEnoughRootsOfUnity G ℂ).some.symm.toEquiv
  have hn := orderOf_pos χ
  have ht : orderOf χ ≠ 1 := mt orderOf_eq_one_iff.mp hne
  let p := (orderOf χ).minFac
  have hp : p.Prime := Nat.minFac_prime ht
  have horder : orderOf (χ ^ (orderOf χ / p)) = p :=
    orderOf_pow_orderOf_div hn.ne' (Nat.minFac_dvd _)
  obtain ⟨u, hu, hbad⟩ := detect _ (horder.symm ▸ hp : (orderOf (χ ^ (orderOf χ / p))).Prime)
  apply hbad
  rw [MonoidHom.pow_apply, hχ u hu, one_pow]

/-- A partition count whose gcd with M is p can be turned into p by a unit.
Lift the inverse from M/p before multiplying back by p. -/
private lemma normalize_gcd {M a p : ℕ} [NeZero M] (h : Nat.gcd a M = p) :
    ∃ u : (ZMod M)ˣ, (a : ZMod M) * (u : ZMod M) = (p : ZMod M) := by
  have hdiv : p ∣ M := h ▸ Nat.gcd_dvd_right a M
  have ha : p ∣ a := h ▸ Nat.gcd_dvd_left a M
  have hc : Nat.Coprime (a / p) (M / p) := by
    rw [← h]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_ne_zero_right (NeZero.ne M)).bot_lt
  have hh : IsUnit ((a / p : ℕ) : ZMod (M / p)) :=
    (ZMod.isUnit_iff_coprime _ _).mpr hc
  have hd := Nat.div_dvd_of_dvd hdiv
  obtain ⟨u, hu⟩ := ZMod.unitsMap_surjective hd hh.unit⁻¹
  have hv : ((a / p : ℕ) : ZMod (M / p)) * (u.val.val : ZMod (M / p)) = 1 := by
    rw [← ZMod.cast_eq_val u.val, ← ZMod.unitsMap_val hd u, hu]
    exact hh.mul_val_inv
  have hm : (a / p * u.val.val) ≡ 1 [MOD M / p] :=
    (ZMod.natCast_eq_natCast_iff ..).mp (by simpa using hv)
  have he := hm.mul_left' p
  rw [Nat.mul_div_cancel' hdiv, ← mul_assoc, Nat.mul_div_cancel' ha, mul_one] at he
  refine ⟨u, ?_⟩
  simpa using (ZMod.natCast_eq_natCast_iff ..).mpr he

/-- Restricted products. It suffices to append one unit or one prime gcd,
and only while the product of the two gcds still divides M. -/
def H1 : Prop :=
  ∀ M : ℕ, 1 < M → ¬ IsPrimePow M → ∀ i j : ℕ,
    let a := Fintype.card (Nat.Partition i)
    let b := Fintype.card (Nat.Partition j)
    (b.gcd M = 1 ∨ (b.gcd M).Prime) → a.gcd M * b.gcd M ∣ M →
      ∃ k : ℕ, (Fintype.card (Nat.Partition k) : ZMod M) = (a : ZMod M) * (b : ZMod M)

/-- No character of prime order is identically one on the invertible values. -/
def H2 : Prop :=
  ∀ M : ℕ, 1 < M → ¬ IsPrimePow M →
    ∀ χ : (ZMod M)ˣ →* ℂˣ, (orderOf χ).Prime →
      ∃ u : (ZMod M)ˣ, (∃ n : ℕ, (Fintype.card (Nat.Partition n) : ZMod M) = u.val) ∧ χ u ≠ 1

/-- Only one gcd witness per distinct prime divisor of M. -/
def H3 : Prop :=
  ∀ M : ℕ, 1 < M → ¬ IsPrimePow M → ∀ p : ℕ, p.Prime → p ∣ M →
    ∃ n : ℕ, (Fintype.card (Nat.Partition n)).gcd M = p

theorem main : H1 → H2 → H3 → OMA.R_wp_newman_s_conjecture_R1.H2 := by
  intro prod chars seeds M hM hpp r hr
  let : NeZero M := ⟨by omega⟩
  let P (a : ZMod M) := ∃ i : ℕ, (Fintype.card (Nat.Partition i) : ZMod M) = a
  have one : P 1 := ⟨0, by simp⟩
  have append_unit {a : ZMod M} (ha : P a) (u : (ZMod M)ˣ) (hu : P u.val) :
      P (a * u.val) := by
    obtain ⟨i, rfl⟩ := ha
    obtain ⟨j, hj⟩ := hu
    have hg : (Fintype.card (Nat.Partition j)).gcd M = 1 :=
      (ZMod.isUnit_iff_coprime _ _).mp (hj.symm ▸ u.isUnit)
    rw [← hj]
    exact prod M hM hpp i j (.inl hg) (by rw [hg, mul_one]; exact Nat.gcd_dvd_right _ _)
  have units : ∀ u : (ZMod M)ˣ, P u.val :=
    unit_test (fun u : (ZMod M)ˣ => P u.val) one
      (fun a b ha hb => append_unit ha b hb) (chars M hM hpp)
  have prime (p : ℕ) (hp : p.Prime) (hd : p ∣ M) : P (p : ZMod M) := by
    obtain ⟨i, hi⟩ := seeds M hM hpp p hp hd
    obtain ⟨u, hu⟩ := normalize_gcd hi
    rw [← hu]
    exact append_unit ⟨i, rfl⟩ u (units u)
  have divisor (d : ℕ) : d ∣ M → P (d : ZMod M) := by
    induction d using induction_on_primes with
    | zero => exact fun hd => (NeZero.ne M (Nat.eq_zero_of_zero_dvd hd)).elim
    | one => intro _; simpa using one
    | prime_mul p a hp ih =>
      intro hd
      have ha := dvd_of_mul_left_dvd hd
      have hpd := dvd_of_mul_right_dvd hd
      obtain ⟨i, hi⟩ := ih ha
      obtain ⟨j, hj⟩ := prime p hp hpd
      have gi := ((ZMod.natCast_eq_natCast_iff ..).mp hi).gcd_eq
      have gj := ((ZMod.natCast_eq_natCast_iff ..).mp hj).gcd_eq
      rw [Nat.gcd_eq_left ha] at gi
      rw [Nat.gcd_eq_left hpd] at gj
      rw [Nat.cast_mul, mul_comm, ← hi, ← hj]
      exact prod M hM hpp i j (.inr (gj.symm ▸ hp)) (by rw [gi, gj, mul_comm]; exact hd)
  have all : P (r : ZMod M) := by
    obtain ⟨d, hd, u, hu, he⟩ := ZMod.eq_unit_mul_divisor (r : ZMod M)
    rw [he, mul_comm]
    exact append_unit (divisor d hd) hu.unit (units hu.unit)
  obtain ⟨i, hi⟩ := all
  exact ⟨i, ((ZMod.natCast_eq_natCast_iff' ..).mp hi).trans (Nat.mod_eq_of_lt hr)⟩

end OMA.R_wp_newman_s_conjecture_R1_H2_R3
