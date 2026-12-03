import OMAStatements.S_oeis_a271365

/-! Finite fibers for the mixed sum of powers in Zhi-Wei Sun's A271365,
and the exact multiplicity of the seven exceptional values. -/
namespace MixedPowerFibers

abbrev Tuple := ℕ × ℕ × ℕ × ℕ × ℕ

def weight (q : Tuple) : ℕ :=
  q.1^2 + q.2.1^3 + q.2.2.1^4 + q.2.2.2.1^5 + q.2.2.2.2^6

def fiber (n : ℕ) : Set Tuple := {q | 0 < q.1 ∧ weight q = n}

theorem finite_fiber (n : ℕ) : (fiber n).Finite := by
  apply (Set.finite_Iic ((n,n,n,n,n) : Tuple)).subset
  rintro ⟨u,v,x,y,z⟩ ⟨_,h⟩
  change u^2 + v^3 + x^4 + y^5 + z^6 = n at h
  change u ≤ n ∧ v ≤ n ∧ x ≤ n ∧ y ≤ n ∧ z ≤ n
  exact ⟨(Nat.le_self_pow (by decide : 2 ≠ 0) u).trans (by omega),
    (Nat.le_self_pow (by decide : 3 ≠ 0) v).trans (by omega),
    (Nat.le_self_pow (by decide : 4 ≠ 0) x).trans (by omega),
    (Nat.le_self_pow (by decide : 5 ≠ 0) y).trans (by omega),
    (Nat.le_self_pow (by decide : 6 ≠ 0) z).trans (by omega)⟩

theorem positive_iff (n : ℕ) :
    0 < OMA.S_oeis_a271365.a n ↔ (fiber n).Nonempty :=
  Set.ncard_pos (finite_fiber n)

theorem multiple_iff (n : ℕ) :
    1 < OMA.S_oeis_a271365.a n ↔ ∃ p q, p ∈ fiber n ∧ q ∈ fiber n ∧ p ≠ q :=
  Set.one_lt_ncard_iff (finite_fiber n)

private def box : Finset Tuple :=
  Finset.range 8 ×ˢ Finset.range 4 ×ˢ Finset.range 3 ×ˢ Finset.range 3 ×ˢ Finset.range 2

private def smallFiber (n : ℕ) : Finset Tuple :=
  box.filter fun q => 0 < q.1 ∧ weight q = n

private theorem below {m k e n : ℕ} (hm : m^e ≤ n) (hk : n < k^e) : m < k := by
  by_contra! h
  exact (not_le_of_gt hk) ((Nat.pow_le_pow_left h e).trans hm)

theorem small_count {n : ℕ} (hn : n ≤ 56) :
    OMA.S_oeis_a271365.a n = (smallFiber n).card := by
  change (fiber n).ncard = _
  rw [← Set.ncard_coe_finset]
  congr 1
  ext ⟨u,v,x,y,z⟩
  simp only [smallFiber, Finset.mem_coe, Finset.mem_filter, fiber, Set.mem_ofPred_eq]
  refine ⟨fun h => ⟨?_, h⟩, fun h => h.2⟩
  have hw := h.2
  change u^2 + v^3 + x^4 + y^5 + z^6 = n at hw
  simp only [box, Finset.mem_product, Finset.mem_range]
  exact ⟨below (e := 2) (n := 56) (by omega) (by decide),
    below (e := 3) (n := 56) (by omega) (by decide),
    below (e := 4) (n := 56) (by omega) (by decide),
    below (e := 5) (n := 56) (by omega) (by decide),
    below (e := 6) (n := 56) (by omega) (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem exceptional_count {n : ℕ} (hn : n ∈ ({1,8,15,16,23,24,56} : Finset ℕ)) :
    OMA.S_oeis_a271365.a n = 1 := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h | h | h | h | h | h | h <;> subst n <;>
    rw [small_count (by decide)] <;> decide

end MixedPowerFibers
