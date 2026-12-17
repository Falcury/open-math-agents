import OMAReductions.R_oeis_a031934_R1

-- Reduction oeis-a031934.R1.H1.R2 of step oeis-a031934.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a031934_R1_H1_R2
open OMA.S_oeis_a031934

/-!
# A second moment criterion for consecutive primes

No rate of growth of the number of distance-16 prime pairs is assumed.
It suffices to control their distributions at fixed prime and semiprime
moduli, with a 10% allowance in the joint densities. Only the shifts
4, 6, 10 and 12 require these estimates.

For each shift, count the primes from a fixed finite set which divide
the shifted integer. The mean is at least the sum S of their reciprocals.
Use the second factorial moment so that only distinct moduli occur.
Each missing shift costs S² in the sum of squared deviations from S.
With S ≥ 40 at most one eighth of the pairs can miss a given shift.
-/

open Finset Filter
open scoped Classical

theorem growth_forces_infinite (h : OMA.R_oeis_a031934_R1.H2) :
    gap16Set.Infinite := by
  intro hf
  have hf' : (Set.ofPred IsGap16Prime).Finite := hf
  let k := #hf'.toFinset
  have hh := h (k+1) (by omega)
  rw [Nat.add_sub_cancel, Nat.nth_of_card_le hf' (show k ≤ k by omega),
    Nat.nth_of_card_le hf' (show k ≤ k+1 by omega)] at hh
  simp at hh

lemma reciprocal_pool (B : ℕ) :
    ∃ Q : Finset ℕ, (∀ d ∈ Q, Nat.Prime d ∧ B ≤ d) ∧
      40 ≤ ∑ d ∈ Q, (1:ℝ)/d := by
  by_contra! h
  apply Nat.Primes.not_summable_one_div
  let F : Finset ℕ := range B
  apply summable_of_sum_le (c := (∑ d ∈ F, (1:ℝ)/d)+40) (fun d => by positivity)
  intro U
  let V := U.image (fun d => d.val)
  have he : ∑ d ∈ V, (1:ℝ)/d = ∑ d ∈ U, (1:ℝ)/d.val := by
    exact sum_image (f := fun d : ℕ => (1:ℝ)/d) (fun _ _ _ _ hh => Subtype.ext hh)
  have hh : ∑ d ∈ V \ F, (1:ℝ)/d < 40 := by
    apply h
    intro d hd
    obtain ⟨hu,hf⟩ := mem_sdiff.mp hd
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hu
    exact ⟨p.prop,le_of_not_gt (fun h => hf (mem_range.mpr h))⟩
  have hv : V ⊆ F ∪ (V \ F) := by intro i hi; simp; tauto
  rw [← he]
  apply le_trans (sum_le_sum_of_subset_of_nonneg hv (fun _ _ _ => by positivity))
  rw [sum_union (show Disjoint F (V \ F) from disjoint_left.mpr fun _ h h' => (mem_sdiff.mp h').2 h)]
  exact add_le_add le_rfl hh.le

lemma zero_moment {A Q : Finset ℕ} (f : ℕ → ℕ → ℝ)
    (hi : ∀ p d, f p d * f p d = f p d)
    (hl : ∀ d ∈ Q, (#A:ℝ)*(1/(d:ℝ)) ≤ ∑ p ∈ A, f p d)
    (hu : ∀ d ∈ Q, ∀ e ∈ Q, d ≠ e →
      (∑ p ∈ A, f p d * f p e) ≤ 11/10 * (#A:ℝ)*(1/(d:ℝ))*(1/(e:ℝ)))
    (hs : 40 ≤ ∑ d ∈ Q, (1:ℝ)/d)
    (Z : Finset ℕ) (hz : Z ⊆ A) (hn : ∀ p ∈ Z, ∀ d ∈ Q, f p d = 0) :
    8 * #Z ≤ #A := by
  let S := ∑ d ∈ Q, (1:ℝ)/d
  let r (p : ℕ) := ∑ d ∈ Q, f p d
  have hr : (#A:ℝ)*S ≤ ∑ p ∈ A, r p := by
    unfold r S
    rw [sum_comm (s := A),mul_sum]
    exact sum_le_sum hl
  have hr2 : ∑ p ∈ A, r p ^ 2 ≤ 11/10*(#A:ℝ)*S^2 + ∑ p ∈ A, r p := by
    have row (d : ℕ) (hd : d ∈ Q) :
        (∑ p ∈ A, f p d * r p) ≤ 11/10*(#A:ℝ)*(1/d)*S + ∑ p ∈ A, f p d := by
      unfold r S
      simp only [mul_sum]
      rw [sum_comm (s := A), ← sum_ite_eq_of_mem Q d (fun i => ∑ p ∈ A, f p i) hd,
        ← sum_add_distrib]
      refine sum_le_sum fun e he => ?_
      by_cases h : d = e
      · subst e
        simp only [hi,if_true]
        exact le_add_of_nonneg_left (by positivity)
      · rw [if_neg h,add_zero]
        exact hu d hd e he h
    have h := sum_le_sum row
    rw [sum_comm (s := Q),sum_add_distrib,← sum_mul,← mul_sum,
      sum_comm (s := Q)] at h
    simpa only [← sum_mul,← sq,mul_assoc, S, r] using h
  have hv : (#Z:ℝ)*S^2 ≤ ∑ p ∈ A, (r p-S)^2 := by
    calc
      _ = ∑ _p ∈ Z, S^2 := by simp
      _ = ∑ p ∈ Z, (r p-S)^2 := by
        apply sum_congr rfl
        intro p hp
        have h : r p = 0 := sum_eq_zero (hn p hp)
        rw [h,zero_sub,neg_sq]
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg hz (fun _ _ _ => sq_nonneg _)
  simp_rw [sub_sq, sum_add_distrib, sum_sub_distrib, sum_const,nsmul_eq_mul,
    ← sum_mul, ← mul_sum] at hv
  change 40 ≤ S at hs
  have hh : (8:ℝ)*#Z ≤ #A := by
    apply le_of_mul_le_mul_right _ (show 0 < S^2 by have : 0 < S := (by linarith); positivity)
    have h1 := mul_le_mul_of_nonneg_left hr (show 0 ≤ 2*S-1 by linarith)
    have h2 := mul_nonneg (show 0 ≤ (#A:ℝ)*S by have : 0 ≤ S := (by linarith); positivity)
      (sub_nonneg.mpr hs)
    linarith
  exact_mod_cast hh

lemma possible_shifts {p q : ℕ} (h : 3 < p) (hp : p.Prime) (hp' : (p+16).Prime)
    (hl : p < q) (hu : q < p+16) (hq : q.Prime) :
    ∃ j ∈ ({4,6,10,12} : Finset ℕ), q = p+j := by
  have hh (n : ℕ) (hn : 3 < n) (hn' : n.Prime) :
      n%2 ≠ 0 ∧ n%3 ≠ 0 := by
    constructor
    · intro he
      have := hn'.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero he)
      omega
    · intro he
      have := hn'.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero he)
      omega
  have a := hh _ h hp
  have b := hh _ (by omega : 3 < p+16) hp'
  have c := hh _ (by omega : 3 < q) hq
  have hp3 : p%3 = 1 := by
    have := Nat.add_mod p 16 3
    omega
  have hq3 : (p+(q-p))%3 ≠ 0 := by rw [Nat.add_sub_of_le hl.le]; exact c.2
  rw [Nat.add_mod,hp3] at hq3
  have hp2 : (q-p)%2 = 0 := by omega
  refine ⟨q-p,?_,by omega⟩
  simp only [mem_insert,mem_singleton]
  omega

lemma shift_estimate {A Q : Finset ℕ} (j : ℕ)
    (hs : 40 ≤ ∑ d ∈ Q, (1:ℝ)/d)
    (hm : ∀ p ∈ A, ∀ d ∈ Q, 1 < d ∧ d < p)
    (hl : ∀ d ∈ Q, (#A:ℝ)*(1/(d:ℝ)) ≤ ↑(#(A.filter fun p => d ∣ p+j)))
    (hu : ∀ d ∈ Q, ∀ e ∈ Q, d ≠ e →
      (↑(#(A.filter fun p => d ∣ p+j ∧ e ∣ p+j)) : ℝ) ≤
        11/10 * (#A:ℝ)*(1/(d:ℝ))*(1/(e:ℝ))) :
    8 * #(A.filter fun p => (p+j).Prime) ≤ #A := by
  let f (p d : ℕ) := if d ∣ p+j then (1:ℝ) else 0
  refine zero_moment (Q := Q) f ?_ ?_ ?_ hs _ (filter_subset _ _) ?_
  · intro p d
    unfold f
    split <;> norm_num
  · intro d hd
    simpa [f,← sum_filter] using hl d hd
  · intro d hd e he h
    have hh (p : ℕ) : f p d * f p e = if d ∣ p+j ∧ e ∣ p+j then (1:ℝ) else 0 := by
      unfold f
      by_cases h1 : d ∣ p+j <;> by_cases h2 : e ∣ p+j <;> simp [h1,h2]
    simp_rw [hh, ← sum_filter]
    simpa using hu d hd e he h
  · intro p hp d hd
    obtain ⟨hp',hpq⟩ := mem_filter.mp hp
    obtain ⟨hl,hu⟩ := hm p hp' d hd
    apply if_neg
    intro h
    have := hpq.eq_one_or_self_of_dvd d h
    omega

theorem half_of_pairs (A Q : Finset ℕ)
    (hp : ∀ p ∈ A, 3 < p ∧ Nat.Prime p ∧ Nat.Prime (p+16))
    (hs : 40 ≤ ∑ d ∈ Q, (1:ℝ)/d)
    (hm : ∀ p ∈ A, ∀ d ∈ Q, 1 < d ∧ d < p)
    (hl : ∀ j ∈ ({4,6,10,12} : Finset ℕ), ∀ d ∈ Q,
      (#A:ℝ)*(1/(d:ℝ)) ≤ ↑(#(A.filter fun p => d ∣ p+j)))
    (hu : ∀ j ∈ ({4,6,10,12} : Finset ℕ), ∀ d ∈ Q, ∀ e ∈ Q, d ≠ e →
      (↑(#(A.filter fun p => d ∣ p+j ∧ e ∣ p+j)) : ℝ) ≤
        11/10 * (#A:ℝ)*(1/(d:ℝ))*(1/(e:ℝ))) :
    #A ≤ 2 * #(A.filter IsGap16Prime) := by
  let J : Finset ℕ := {4,6,10,12}
  let Z (j : ℕ) := A.filter fun p => (p+j).Prime
  have hh (j : ℕ) (hj : j ∈ J) : 8 * #(Z j) ≤ #A :=
    shift_estimate j hs hm (hl j hj) (hu j hj)
  have hc : #(A.filter fun p => ¬ IsGap16Prime p) ≤ ∑ j ∈ J, #(Z j) := by
    apply le_trans _ (card_biUnion_le (s := J) (t := Z))
    apply card_le_card
    intro p h
    obtain ⟨ha,hb⟩ := mem_filter.mp h
    obtain ⟨h3,hl',hr⟩ := hp p ha
    have hex : ∃ q, p < q ∧ q < p+16 ∧ Nat.Prime q := by
      by_contra! hno
      exact hb ⟨hl',hr,hno⟩
    obtain ⟨q,h1,h2,hq⟩ := hex
    obtain ⟨j,hj,rfl⟩ := possible_shifts h3 hl' hr h1 h2 hq
    exact mem_biUnion.mpr ⟨j,hj,mem_filter.mpr ⟨ha,hq⟩⟩
  have hsum := sum_le_sum hh
  rw [← mul_sum, sum_const, show #J = 4 by decide, smul_eq_mul] at hsum
  have ht := card_filter_add_card_filter_not (s := A) IsGap16Prime
  omega

-- Unbounded pairs with arbitrary intervening primes.
def H1 : Prop :=
  ∀ M : ℕ, ∃ p : ℕ, M < p ∧ p.Prime ∧ (p+16).Prime

-- One-prime lower bounds and two-prime upper bounds, each with fixed moduli.
-- There is no uniformity requirement on the threshold in X.
def H2 : Prop :=
  ∃ B : ℕ, ∀ j ∈ ({4,6,10,12} : Finset ℕ), ∀ d : ℕ, Nat.Prime d → B ≤ d →
    ∀ M : ℕ, ∀ᶠ X : ℕ in atTop,
      let A := (Ioc M X).filter (fun p => p.Prime ∧ (p+16).Prime)
      (#A:ℝ)*(1/(d:ℝ)) ≤ ↑(#(A.filter fun p => d ∣ p+j))

def H3 : Prop :=
  ∃ B : ℕ, ∀ j ∈ ({4,6,10,12} : Finset ℕ),
    ∀ d e : ℕ, Nat.Prime d → Nat.Prime e → B ≤ d → B ≤ e → d ≠ e →
    ∀ M : ℕ, ∀ᶠ X : ℕ in atTop,
      let A := (Ioc M X).filter (fun p => p.Prime ∧ (p+16).Prime)
      (↑(#(A.filter fun p => d ∣ p+j ∧ e ∣ p+j)) : ℝ) ≤
        11/10 * (#A:ℝ)*(1/(d:ℝ))*(1/(e:ℝ))

theorem main : H1 → H2 → H3 → OMA.R_oeis_a031934_R1.H1 := by
  rintro h1 ⟨B,h2⟩ ⟨C,h3⟩
  intro hf
  obtain ⟨y,hy⟩ := hf.bddAbove
  obtain ⟨Q,hQ,hs⟩ := reciprocal_pool (max B C)
  let M := y + 3 + Q.sup id
  obtain ⟨p,hp,hpr,hpr'⟩ := h1 M
  let J : Finset ℕ := {4,6,10,12}
  let A (X : ℕ) := (Ioc M X).filter (fun a => a.Prime ∧ (a+16).Prime)
  have hl : ∀ᶠ X in atTop, ∀ j ∈ J, ∀ d ∈ Q, (#(A X):ℝ)*(1/(d:ℝ)) ≤
      ↑(#((A X).filter fun a => d ∣ a+j)) := by
    refine (eventually_all_finset J).mpr fun j hj =>
      (eventually_all_finset Q).mpr fun d hd => ?_
    exact h2 j hj d (hQ d hd).1 ((le_max_left _ _).trans (hQ d hd).2) M
  have hu : ∀ᶠ X in atTop, ∀ j ∈ J, ∀ d ∈ Q, ∀ e ∈ Q, d ≠ e →
      (↑(#((A X).filter fun a => d ∣ a+j ∧ e ∣ a+j)) : ℝ) ≤
        11/10 * (#(A X):ℝ)*(1/(d:ℝ))*(1/(e:ℝ)) := by
    refine (eventually_all_finset J).mpr fun j hj =>
      (eventually_all_finset Q).mpr fun d hd =>
        (eventually_all_finset Q).mpr fun e he => ?_
    by_cases h : d = e
    · exact Eventually.of_forall (fun _ hne => (hne h).elim)
    exact (h3 j hj d e (hQ d hd).1 (hQ e he).1 ((le_max_right _ _).trans (hQ d hd).2)
      ((le_max_right _ _).trans (hQ e he).2) h M).mono fun _ hb _ => hb
  obtain ⟨X,hx,hxl,hxu⟩ := ((eventually_ge_atTop p).and (hl.and hu)).exists
  have hh (a : ℕ) (ha : a ∈ A X) : M < a ∧ a.Prime ∧ (a+16).Prime :=
    ⟨(mem_Ioc.mp (mem_filter.mp ha).1).1,(mem_filter.mp ha).2⟩
  have count := half_of_pairs (A X) Q
    (fun a ha => ⟨by have := (hh a ha).1; unfold M at this; omega, (hh a ha).2⟩) hs
    (fun a ha d hd => ⟨(hQ d hd).1.one_lt,by
      have := (hh a ha).1
      have hd' : d ≤ Q.sup id := le_sup (f := id) hd
      unfold M at this
      omega⟩) hxl hxu
  have hpos : 0 < #(A X) := card_pos.mpr
    ⟨p,mem_filter.mpr ⟨mem_Ioc.mpr ⟨hp,hx⟩,hpr,hpr'⟩⟩
  obtain ⟨a,ha⟩ := card_pos.mp
    (show 0 < #((A X).filter IsGap16Prime) by omega)
  obtain ⟨ha',ha''⟩ := mem_filter.mp ha
  have hle : a ≤ y := hy (show a ∈ gap16Set from ha'')
  have := (hh a ha').1
  unfold M at this
  omega

end OMA.R_oeis_a031934_R1_H1_R2
