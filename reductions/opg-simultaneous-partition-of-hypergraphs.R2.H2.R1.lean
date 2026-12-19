import OMAReductions.R_opg_simultaneous_partition_of_hypergraphs_R2

/-!
# Pinning vertices of high degree in either family

Credit: @Falcury
Source: https://www.openproblemgarden.org/op/simultaneous_partition_of_hypergraphs

The two edge counts need not be comparable. Pin all vertices of degree above
m^(1-1/(2r)) in their own family, using the union of the two sets. The first
hypothesis asks only for two conditional means on this common set. The second
is a scalar bounded differences inequality on a finite product space.
The sum of squared residual sensitivities is at most r m^(2-1/(2r)).
-/

namespace OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1
open OMA.S_opg_simultaneous_partition_of_hypergraphs Finset Filter Asymptotics
open scoped Classical

def H1 : Prop :=
  ∀ r : ℕ, 2 ≤ r → ∃ g : ℕ → ℝ, g =o[atTop] (fun m : ℕ => (m:ℝ)) ∧
    ∀ (V : Type) [Fintype V] [DecidableEq V] (H K : Finset (Finset V)),
    (∀ e ∈ H, e.card = r) → (∀ e ∈ K, e.card = r) →
    ((H.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ H, (#{f ∈ H | 2 ≤ (e ∩ f).card} : ℝ)) →
    ((K.card:ℝ) ^ (3/4:ℝ))^2 < (∑ e ∈ K, (#{f ∈ K | 2 ≤ (e ∩ f).card} : ℝ)) →
    let heavy := fun (L : Finset (Finset V)) (v : V) =>
      (L.card:ℝ) ^ (1 - 2 * (1 / (4 * (r:ℝ)))) < (#{e ∈ L | v ∈ e} : ℝ)
    ∃ a : V → Fin r, ∀ L ∈ ({H,K} : Finset (Finset (Finset V))),
      (r.factorial : ℝ) * L.card / (r : ℝ)^r - g L.card ≤
        (∑ c : V → Fin r, (numMeetingAll
          (fun v => if heavy H v ∨ heavy K v then a v else c v) L : ℝ)) /
          Fintype.card (V → Fin r)

def H2 : Prop :=
  ∀ (V : Type) [Fintype V] [DecidableEq V] (r : ℕ), 2 ≤ r →
    ∀ (X : (V → Fin r) → ℝ) (b : V → ℝ),
    (∀ (v : V) (c d : V → Fin r), (∀ w, w ≠ v → c w = d w) →
      X c - X d ≤ b v) →
    let μ := (∑ c, X c) / Fintype.card (V → Fin r)
    ∑ c, (X c - μ)^2 ≤ (Fintype.card (V → Fin r) : ℝ) * ∑ v, b v ^ 2

variable {V : Type} [Fintype V] [DecidableEq V] {r : ℕ}

omit [Fintype V] in
theorem sensitivity (L : Finset (Finset V)) (v : V) (c d : V → Fin r)
    (same : ∀ w, w ≠ v → c w = d w) :
    (numMeetingAll c L : ℝ) - numMeetingAll d L ≤ (#{e ∈ L | v ∈ e} : ℝ) := by
  let good := fun (a : V → Fin r) (e : Finset V) => ∀ j, ∃ w ∈ e, a w = j
  have sub : L.filter (good c) ⊆ L.filter (good d) ∪ L.filter (fun e => v ∈ e) := by
    intro e he
    obtain ⟨hl,hc⟩ := mem_filter.mp he
    by_cases h : v ∈ e
    · exact mem_union_right _ (mem_filter.mpr ⟨hl,h⟩)
    refine mem_union_left _ (mem_filter.mpr ⟨hl,?_⟩)
    intro j
    obtain ⟨w,hw,eq⟩ := hc j
    exact ⟨w,hw,(same w (by rintro rfl; contradiction)).symm.trans eq⟩
  apply sub_le_iff_le_add'.mpr
  unfold numMeetingAll
  exact_mod_cast (card_le_card sub).trans (card_union_le _ _)

theorem fluctuation (var : H2) (hr : 2 ≤ r) (L : Finset (Finset V))
    (hl : ∀ e ∈ L, e.card = r) (pos : 0 < L.card)
    (P : V → Prop) [DecidablePred P] (a : V → Fin r) (δ : ℝ)
    (small : ∀ v, ¬ P v → (#{e ∈ L | v ∈ e} : ℝ) ≤
      (L.card:ℝ) ^ (1 - 2 * δ)) :
    let X := fun c : V → Fin r =>
      (numMeetingAll (fun v => if P v then a v else c v) L : ℝ)
    let μ := (∑ c, X c) / Fintype.card (V → Fin r)
    ∑ c, (X c - μ)^2 ≤ (Fintype.card (V → Fin r) : ℝ) *
      (r * ((L.card:ℝ) ^ (1 - δ)) ^ 2) := by
  intro X μ
  let deg := fun v : V => (#{e ∈ L | v ∈ e} : ℝ)
  let b := fun v => if P v then (0 : ℝ) else deg v
  have lip (v : V) (c d : V → Fin r) (same : ∀ w, w ≠ v → c w = d w) :
      X c - X d ≤ b v := by
    by_cases h : P v
    · have eq : (fun w => if P w then a w else c w) =
          (fun w => if P w then a w else d w) := by
        funext w
        by_cases e : w = v
        · simp [e,h]
        · rw [same w e]
      simp only [X,eq,b,if_pos h,sub_self,le_refl]
    · rw [show b v = deg v from if_neg h]
      apply sensitivity L v (fun w => if P w then a w else c w)
        (fun w => if P w then a w else d w)
      intro w hw
      rw [same w hw]
  have total : ∑ v, deg v = (L.card:ℝ) * r := by
    have count : ∀ v, deg v = ∑ e ∈ L, if v ∈ e then (1:ℝ) else 0 := by
      intro v
      simp [deg]
    simp_rw [count]
    rw [sum_comm]
    calc
      _ = ∑ _e ∈ L, (r : ℝ) := by
        refine sum_congr rfl fun e he => ?_
        simp [hl e he]
      _ = _ := by simp
  refine (var V r hr X b lip).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have p : 0 < (L.card:ℝ) := by exact_mod_cast pos
  calc
    _ ≤ ∑ v, deg v * (L.card:ℝ) ^ (1 - 2 * δ) := by
      refine sum_le_sum fun v _ => ?_
      have n : 0 ≤ deg v := by unfold deg; positivity
      by_cases h : P v
      · simp only [b,if_pos h,zero_pow (by decide : 2 ≠ 0)]
        positivity
      · rw [show b v = deg v from if_neg h,sq]
        exact mul_le_mul_of_nonneg_left (small v h) n
    _ = _ := by
      rw [← sum_mul,total,sq,← Real.rpow_add p]
      rw [show 1 - δ + (1 - δ) = 1 + (1 - 2 * δ) by ring,Real.rpow_add p,Real.rpow_one]
      ring

theorem joint {A : Type} [Fintype A] [Nonempty A] (X Y : A → ℝ)
    (u v s t R : ℝ) (hs : 0 < s) (ht : 0 < t)
    (hx : ∑ c, (X c - u)^2 ≤ (Fintype.card A : ℝ) * (R * s^2))
    (hy : ∑ c, (Y c - v)^2 ≤ (Fintype.card A : ℝ) * (R * t^2)) :
    ∃ c, u - (R + 1) * s ≤ X c ∧ v - (R + 1) * t ≤ Y c := by
  have bound : ∑ c, ((X c - u)^2 / s^2 + (Y c - v)^2 / t^2) ≤
      ∑ _c : A, (R + R) := by
    rw [sum_add_distrib,← sum_div,← sum_div,sum_const,card_univ,nsmul_eq_mul,mul_add]
    apply add_le_add
    · exact (div_le_iff₀ (by positivity : 0 < s^2)).mpr (by rwa [mul_assoc])
    · exact (div_le_iff₀ (by positivity : 0 < t^2)).mpr (by rwa [mul_assoc])
  obtain ⟨c,_,hc⟩ := Finset.exists_le_of_sum_le univ_nonempty bound
  have one (x m z : ℝ) (hz : 0 < z) (h : (x-m)^2 / z^2 ≤ R + R) :
      m - (R + 1) * z ≤ x := by
    rw [← div_pow] at h
    have low : -(R + 1) ≤ (x-m) / z := by nlinarith [sq_nonneg ((x-m)/z + 1)]
    rw [le_div_iff₀ hz] at low
    linarith
  exact ⟨c,one _ _ _ hs ((le_add_of_nonneg_right (by positivity)).trans hc),
    one _ _ _ ht ((le_add_of_nonneg_left (by positivity)).trans hc)⟩

theorem saving (δ : ℝ) (hd : 0 < δ) (hd' : δ < 1) :
    (fun m : ℕ => (m:ℝ) ^ (1 - δ)) =o[atTop] (fun m : ℕ => (m:ℝ)) := by
  apply (isLittleO_iff_tendsto (fun m h => by rw [h, Real.zero_rpow (by linarith)])).mpr
  refine ((tendsto_rpow_neg_atTop hd).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  change (m:ℝ) ^ (-δ) = _
  rw [show -δ = 1 - δ - 1 by ring, Real.rpow_sub (by positivity), Real.rpow_one]

theorem main : H1 → H2 → OMA.R_opg_simultaneous_partition_of_hypergraphs_R2.H2 := by
  intro core var r hr
  have : NeZero r := ⟨by omega⟩
  let δ : ℝ := 1 / (4 * (r:ℝ))
  have hr' : (2:ℝ) ≤ r := by exact_mod_cast hr
  have hd : 0 < δ := by unfold δ; positivity
  have hd' : δ < 1 := by
    unfold δ
    exact (div_lt_iff₀ (by positivity)).mpr (by linarith)
  obtain ⟨g,hg,hcore⟩ := core r hr
  refine ⟨fun m => g m + ((r:ℝ)+1) * (m:ℝ) ^ (1-δ),
    hg.add ((saving δ hd hd').const_mul_left _), ?_⟩
  intro V inst dec H K h k oh ok
  have ph : 0 < H.card := by
    by_contra! h0
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h0),sum_empty] at oh
    exact (sq_nonneg _).not_gt oh
  have pk : 0 < K.card := by
    by_contra! h0
    rw [card_eq_zero.mp (Nat.eq_zero_of_le_zero h0),sum_empty] at ok
    exact (sq_nonneg _).not_gt ok
  let heavy := fun (L : Finset (Finset V)) (v : V) =>
    (L.card:ℝ) ^ (1 - 2 * δ) < (#{e ∈ L | v ∈ e} : ℝ)
  let P := fun v => heavy H v ∨ heavy K v
  obtain ⟨a,ha⟩ := hcore V H K h k oh ok
  let paint := fun (c : V → Fin r) v => if P v then a v else c v
  let X := fun L (c : V → Fin r) => (numMeetingAll (paint c) L : ℝ)
  let μ := fun L => (∑ c, X L c) / Fintype.card (V → Fin r)
  have mh : (r.factorial : ℝ) * H.card / (r : ℝ)^r - g H.card ≤ μ H :=
    ha H (by simp)
  have mk : (r.factorial : ℝ) * K.card / (r : ℝ)^r - g K.card ≤ μ K :=
    ha K (by simp)
  have vh := fluctuation var hr H h ph P a δ
    (fun _ hn => le_of_not_gt (fun e => hn (Or.inl e)))
  have vk := fluctuation var hr K k pk P a δ
    (fun _ hn => le_of_not_gt (fun e => hn (Or.inr e)))
  obtain ⟨c,ch,ck⟩ := joint (X H) (X K) (μ H) (μ K)
    ((H.card:ℝ) ^ (1-δ)) ((K.card:ℝ) ^ (1-δ)) r
    (by positivity) (by positivity) vh vk
  refine ⟨paint c, ?_, ?_⟩
  · rw [← sub_sub]
    exact (sub_le_sub mh (le_refl _)).trans ch
  · rw [← sub_sub]
    exact (sub_le_sub mk (le_refl _)).trans ck

end OMA.R_opg_simultaneous_partition_of_hypergraphs_R2_H2_R1
