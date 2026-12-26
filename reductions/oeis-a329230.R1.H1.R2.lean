import OMAReductions.R_oeis_a329230_R1

/-!
Two moment constraints for the prime grasshopper tail.

A distinct tail fills the nonsquares. Multiplying its values by four
therefore permutes them, forcing both their first and second moments
to vanish. Summation by parts transfers these identities to the signed
odd labels. Only the first four moves use clockwise priority below.
The two remaining signing problems impose no greedy rule.
-/

-- Credit: @Falcury

namespace OMA.R_oeis_a329230_R1_H1_R2

open Finset

variable {p : ℕ} [Fact p.Prime]

lemma small_nz (k : ℕ) (hk : 0 < k) (lt : k < p) : (k : ZMod p) ≠ 0 :=
  fun e => (Nat.le_of_dvd hk ((ZMod.natCast_eq_zero_iff k p).mp e)).not_gt lt

lemma nonsquare_cap (hp : 7 < p) (S : Finset (ZMod p))
    (hS : ∀ a ∈ S, ¬IsSquare a) : S.card ≤ p/2 := by
  have hc : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; omega
  have single (a : ZMod p) : 0 ≤ 1 - quadraticChar (ZMod p) a := by
    by_cases hz : a = 0
    · simp [hz]
    rcases quadraticChar_dichotomy hz with h|h <;> omega
  have sub := sum_le_sum_of_subset_of_nonneg (f := fun a => 1 - quadraticChar (ZMod p) a)
    (subset_univ S) (fun a _ _ => single a)
  have eq : (∑ a ∈ S, (1 - quadraticChar (ZMod p) a)) = ∑ _ ∈ S, (2:ℤ) := by
    refine sum_congr rfl fun a ha => ?_
    have : quadraticChar (ZMod p) a = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr (hS a ha)
    omega
  rw [eq, sum_sub_distrib, quadraticChar_sum_zero hc] at sub
  simp only [sum_const, nsmul_eq_mul, card_univ, ZMod.card, mul_one, sub_zero] at sub
  omega

lemma moments (hp : 7 < p) (f : ℕ → ZMod p)
    (inj : ∀ i j : ℕ, i < j → j ≤ p/2 → f i ≠ f j)
    (ns : ∀ j : ℕ, 0 < j → j ≤ p/2 → ¬ IsSquare (f j)) :
    (∑ j ∈ range (p/2), f (j+1)) = 0 ∧
    (∑ j ∈ range (p/2), f (j+1)^2) = 0 := by
  let S := (range (p/2)).image (fun i => f (i+1))
  have hi : Set.InjOn (fun i => f (i+1)) ↑(range (p/2)) := by
    intro i hi j hj eq
    simp only [mem_coe, mem_range] at hi hj
    rcases lt_trichotomy i j with h|h|h
    · exact False.elim (inj (i+1) (j+1) (by omega) (by omega) eq)
    · exact h
    · exact False.elim (inj (j+1) (i+1) (by omega) (by omega) eq.symm)
  have hs : S.card = p/2 := (card_image_of_injOn hi).trans (card_range _)
  have hns : ∀ a ∈ S, ¬IsSquare a := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact ns _ (by omega) (mem_range.mp hi)
  have h2 : (2 : ZMod p) ≠ 0 := by simpa using small_nz 2 (by decide) (by omega : 2 < p)
  have h4 : (4 : ZMod p) ≠ 0 := by simpa using small_nz 4 (by decide) (by omega : 4 < p)
  have h3 : (3 : ZMod p) ≠ 0 := by simpa using small_nz 3 (by decide) (by omega : 3 < p)
  have h5 : (5 : ZMod p) ≠ 0 := by simpa using small_nz 5 (by decide) (by omega : 5 < p)
  have perm : S.image (fun a => 4*a) = S := by
    have incl : S.image (fun a => 4*a) ⊆ S := by
      intro b hb
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hb
      by_contra miss
      have ns' : ¬IsSquare (4*a) := by
        rintro ⟨z,hz⟩
        apply hns a ha
        refine ⟨z/2, ?_⟩
        field_simp
        linear_combination hz
      have b := nonsquare_cap hp (insert (4*a) S) (by
        intro c hc
        rcases mem_insert.mp hc with rfl|h
        · exact ns'
        · exact hns _ h)
      rw [card_insert_of_notMem miss, hs] at b
      omega
    apply eq_of_subset_of_card_le incl
    exact (card_image_of_injOn (fun _ _ _ _ h => mul_left_cancel₀ h4 h)).ge
  have mom (k : ℕ) (nk : (4 : ZMod p)^k - 1 ≠ 0) : (∑ a ∈ S, a^k) = 0 := by
    have eq : (4 : ZMod p)^k * (∑ a ∈ S, a^k) = ∑ a ∈ S, a^k := by
      calc
        _ = ∑ a ∈ S, (4*a)^k := by simp only [mul_sum, mul_pow]
        _ = ∑ a ∈ S.image (fun a => 4*a), a^k :=
          (sum_image (fun _ _ _ _ h => mul_left_cancel₀ h4 h)).symm
        _ = _ := by rw [perm]
    exact (mul_eq_zero.mp (show ((4 : ZMod p)^k-1)*(∑ a ∈ S, a^k) = 0 by
      rw [sub_mul, one_mul, eq, sub_self])).resolve_left nk
  have m1 := mom 1 (by convert h3 using 1; ring)
  have m2 := mom 2 (by convert mul_ne_zero h3 h5 using 1; ring)
  unfold S at m1 m2
  rw [sum_image hi] at m1 m2
  simpa only [pow_one] using And.intro m1 m2

lemma telescope (g : ℕ → ZMod p) (h0 : g 0 = 0)
    (mod4 : p%4 = 3) (hz : (∑ j ∈ range (p/2), g (j+1)) = 0) :
    (∑ j ∈ range (p/2), (2*(j : ZMod p)+1)*(g (j+1)-g j)) = 0 := by
  have formula (m : ℕ) :
      (∑ j ∈ range m, (2*(j : ZMod p)+1)*(g (j+1)-g j)) =
        (2*(m : ZMod p)+1)*g m - 2*∑ j ∈ range m, g (j+1) := by
    induction m with
    | zero => simp [h0]
    | succ m ih =>
      rw [sum_range_succ, ih, sum_range_succ, Nat.cast_succ]
      ring
  have e : 2*((p/2 : ℕ) : ZMod p)+1 = 0 := by
    calc
      _ = ((2*(p/2)+1 : ℕ) : ZMod p) := by push_cast; rfl
      _ = (p : ZMod p) := by rw [show 2*(p/2)+1=p by omega]
      _ = 0 := ZMod.natCast_self p
  rw [formula, e, hz]
  ring

lemma forced (hp : 7 < p) (f : ℕ → ZMod p) (h0 : f 0 = 0)
    (ns : ∀ j : ℕ, 0 < j → j ≤ p/2 → ¬ IsSquare (f j))
    (step : ∀ j : ℕ, j+1 ≤ p/2 →
        let r := f j + 4*(2*(j : ZMod p)+1)
        let l := f j - 4*(2*(j : ZMod p)+1)
        (f (j+1) = r ∨ f (j+1) = l) ∧
        ((¬ IsSquare r ∧ (∀ i ≤ j, f i ≠ r)) → f (j+1) = r)) :
    f 2 = f 1 + 4*(2*(1 : ZMod p)+1) ∨ f 4 = f 3 + 4*(2*(3 : ZMod p)+1) := by
  have n4 : (4 : ZMod p) ≠ 0 := by simpa using small_nz 4 (by decide) (by omega : 4 < p)
  have n7 : (7 : ZMod p) ≠ 0 := by simpa using small_nz 7 (by decide) (by omega : 7 < p)
  have h8 : p ≠ 8 := by
    intro eq
    have hh := (Fact.out : p.Prime)
    rw [eq] at hh
    exact (by decide : ¬ Nat.Prime 8) hh
  have n8 : (8 : ZMod p) ≠ 0 := by simpa using small_nz 8 (by decide) (by omega : 8 < p)
  have n12 : (4 : ZMod p)*3 ≠ 0 := mul_ne_zero n4
    (by simpa using small_nz 3 (by decide) (by omega : 3 < p))
  have sq : IsSquare (4 : ZMod p) := ⟨2, by ring⟩
  have h1 : f 1 = -4 := by
    rcases (step 0 (by omega)).1 with h|h
    · exfalso
      apply ns 1 (by decide) (by omega)
      convert sq using 1
      simpa [h0] using h
    · simpa [h0] using h
  by_cases r1 : f 2 = f 1 + 4*(2*(1 : ZMod p)+1)
  · exact Or.inl r1
  right
  have a := step 1 (by omega)
  simp only [Nat.cast_one, Nat.reduceAdd] at a
  have h2 : f 2 = -16 := by
    rw [a.1.resolve_left r1, h1]
    ring
  have sq8 : IsSquare (8 : ZMod p) := by
    have e : f 1 + 4*(2*(1 : ZMod p)+1) = 8 := by rw [h1]; ring
    by_contra hn
    apply r1
    apply a.2
    rw [e]
    refine ⟨hn, ?_⟩
    intro i hi
    interval_cases i
    · rw [h0]; exact Ne.symm n8
    · rw [h1]; intro he; apply n12; linear_combination -he
  have h3 : f 3 = -36 := by
    have s := (step 2 (by omega)).1
    simp only [Nat.cast_ofNat, Nat.reduceAdd] at s
    rcases s with h|h
    · exfalso
      apply ns 3 (by decide) (by omega)
      rw [h,h2,show (-16 : ZMod p)+4*(2*2+1)=4 by ring]
      exact sq
    · rw [h,h2]; ring
  have s := (step 3 (by omega)).2
  simp only [Nat.cast_ofNat, Nat.reduceAdd] at s
  apply s
  rw [h3,show (-36 : ZMod p)+4*(2*3+1) = -8 by ring]
  constructor
  · intro hm
    have prod := (hm.div sq8).mul sq
    rw [show (-8 : ZMod p)/8*4 = -4 by field_simp] at prod
    apply ns 1 (by decide) (by omega)
    rwa [h1]
  · intro i hi
    interval_cases i
    · rw [h0]; exact Ne.symm (neg_ne_zero.mpr n8)
    · rw [h1]; intro he; apply n4; linear_combination he
    · rw [h2]; intro he; apply n8; linear_combination -he
    · rw [h3]; intro he; apply mul_ne_zero n4 n7; linear_combination -he

/-- A sign word with a positive second label. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p%4 = 3 →
    ∀ s : ℕ → ZMod p, (∀ j, s j = 1 ∨ s j = -1) →
      let d := fun j : ℕ => 2*(j : ZMod p)+1
      let F := fun k : ℕ => ∑ j ∈ range k, 4*s j*d j
      (∑ j ∈ range (p/2), s j*(d j)^2) = 0 →
      (∑ j ∈ range (p/2), s j*(d j)^2*(F j+2*s j*d j)) = 0 →
      s 1 = 1 →
      (∃ i j : ℕ, i < j ∧ j ≤ p/2 ∧ F i = F j) ∨
      ∃ j : ℕ, 0 < j ∧ j ≤ p/2 ∧ IsSquare (F j)

/-- Negative second label and positive fourth label. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 7 < p → p%4 = 3 →
    ∀ s : ℕ → ZMod p, (∀ j, s j = 1 ∨ s j = -1) →
      let d := fun j : ℕ => 2*(j : ZMod p)+1
      let F := fun k : ℕ => ∑ j ∈ range k, 4*s j*d j
      (∑ j ∈ range (p/2), s j*(d j)^2) = 0 →
      (∑ j ∈ range (p/2), s j*(d j)^2*(F j+2*s j*d j)) = 0 →
      s 1 = -1 → s 3 = 1 →
      (∃ i j : ℕ, i < j ∧ j ≤ p/2 ∧ F i = F j) ∨
      ∃ j : ℕ, 0 < j ∧ j ≤ p/2 ∧ IsSquare (F j)

set_option maxHeartbeats 900000 in
theorem main : H1 → H2 → OMA.R_oeis_a329230_R1.H1 := by
  intro one three p pp hp hm
  let : Fact p.Prime := ⟨pp⟩
  rintro ⟨f,h0,inj,ns,step⟩
  let d := fun j : ℕ => 2*(j : ZMod p)+1
  let s := fun j : ℕ => if f (j+1) = f j + 4*d j then (1 : ZMod p) else -1
  let F := fun k : ℕ => ∑ j ∈ range k, 4*s j*d j
  have sign (j : ℕ) : s j = 1 ∨ s j = -1 := by unfold s; split <;> simp
  have diff (j : ℕ) (hj : j < p/2) : f (j+1) = f j + 4*s j*d j := by
    have e : f (j+1) = f j + 4*d j ∨ f (j+1) = f j - 4*d j := (step j hj).1
    unfold s
    split
    · rename_i h
      simpa only [mul_one] using h
    · rename_i h
      rw [e.resolve_left h]
      ring
  have pref (k : ℕ) (hk : k ≤ p/2) : F k = f k := by
    induction k with
    | zero => simp [F, h0]
    | succ k ih =>
      rw [diff k hk, ← ih (by omega)]
      exact sum_range_succ _ k
  obtain ⟨m1, m2⟩ := moments hp f inj ns
  have first : (∑ j ∈ range (p/2), s j*(d j)^2) = 0 := by
    have n4 : (4 : ZMod p) ≠ 0 := by simpa using small_nz 4 (by decide) (by omega : 4 < p)
    apply mul_left_cancel₀ n4
    rw [mul_zero, mul_sum, ← telescope f h0 hm m1]
    refine sum_congr rfl fun j hj => ?_
    rw [diff j (mem_range.mp hj)]
    unfold d
    ring
  have second : (∑ j ∈ range (p/2), s j*(d j)^2*(F j+2*s j*d j)) = 0 := by
    have n2 : (2 : ZMod p) ≠ 0 := by simpa using small_nz 2 (by decide) (by omega : 2 < p)
    have n8 : (8 : ZMod p) ≠ 0 := by
      rw [show (8 : ZMod p) = 2^3 by ring]
      exact pow_ne_zero _ n2
    apply mul_left_cancel₀ n8
    rw [mul_zero, mul_sum, ← telescope (fun j => f j ^ 2) (by simp [h0]) hm m2]
    refine sum_congr rfl fun j hj => ?_
    have lt := mem_range.mp hj
    rw [pref j lt.le, diff j lt]
    unfold d
    ring
  have bad : (∃ i j : ℕ, i < j ∧ j ≤ p/2 ∧ F i = F j) ∨
      ∃ j : ℕ, 0 < j ∧ j ≤ p/2 ∧ IsSquare (F j) := by
    by_cases h : s 1 = 1
    · exact one p pp hp hm s sign first second h
    · apply three p pp hp hm s sign first second ((sign 1).resolve_left h)
      have hs : ¬ f 2 = f 1 + 4*(2*(1 : ZMod p)+1) := by
        intro e
        apply h
        simp [s,d,e]
      have r := (forced hp f h0 ns step).resolve_left hs
      simp [s,d,r]
  rcases bad with ⟨i,j,hi,hj,e⟩|⟨j,hj,hj',q⟩
  · rw [pref i (hi.le.trans hj), pref j hj] at e
    exact inj i j hi hj e
  · rw [pref j hj'] at q
    exact ns j hj hj' q

end OMA.R_oeis_a329230_R1_H1_R2
