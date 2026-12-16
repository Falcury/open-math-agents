import OMAReductions.R_CatchUp_value_of_even_mul_succ_self_div_two_R1

/-!
# Weighted descent in Catch-Up

An available deficit D is nonlosing when the top of the board is at
most D+3m, D ≥ 4m+5, and counters 2 through D are present. There is
no parity condition. In particular every sufficiently high reply b
to opening 1 is covered by taking D = b-1.

In a descent from D to D+h keep track of the total face value of
missing low counters, plus the excess of surviving high counters over
D+2m. An upward step from d to z through w spends w-z below D but
removes w above D. This compensates for the high part of the cost.
Meanwhile the original interval strictly between 3m and D is untouched.
-/

-- Credit: @Falcury
namespace OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R2

open CatchUp Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6192e9a2d81f6d98629913a94f0c95269d64a6a/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R3.lean#L230-L512 (via LTS Wiki)
lemma valueAux_add_right (S : Finset ℕ) :
    ∀ (s_me s_opp k : ℕ) (isFirst : Bool),
      valueAux S (s_me + k) (s_opp + k) isFirst = valueAux S s_me s_opp isFirst := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro s_me s_opp k isFirst
    rw [valueAux, valueAux]
    by_cases hE : S = ∅
    · simp [hE]
    · simp only [hE, ↓reduceIte]
      have hsum : (s_me + k + S.sum (fun x => x) < s_opp + k) ↔
          (s_me + S.sum (fun x => x) < s_opp) := by omega
      by_cases hlt : s_me + S.sum (fun x => x) < s_opp
      · have hlt' : s_me + k + S.sum (fun x => x) < s_opp + k := hsum.mpr hlt
        simp [hlt, hlt']
      · have hlt' : ¬ (s_me + k + S.sum (fun x => x) < s_opp + k) := by omega
        simp only [hlt, hlt', ↓reduceIte]
        congr 1
        apply List.map_congr_left
        intro x _
        have hlt_card : S.erase x.1 ⊂ S := Finset.erase_ssubset x.2
        cases isFirst with
        | true =>
          simp only [↓reduceIte]
          have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
          rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hge : (s_me + k + x.1 ≥ s_opp + k) ↔ (s_me + x.1 ≥ s_opp) := by omega
          by_cases hc : s_me + x.1 ≥ s_opp
          · have hc' : s_me + k + x.1 ≥ s_opp + k := hge.mpr hc
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card s_opp (s_me + x.1) k false]
          · have hc' : ¬ (s_me + k + x.1 ≥ s_opp + k) := by omega
            simp only [hc, hc', ↓reduceIte]
            have hme : s_me + k + x.1 = (s_me + x.1) + k := by omega
            rw [hme, ih (S.erase x.1) hlt_card (s_me + x.1) s_opp k false]

lemma valueAux_shift_sub (S : Finset ℕ) (s_me s_opp : ℕ) (h : s_me ≤ s_opp)
    (isFirst : Bool) :
    valueAux S s_me s_opp isFirst = valueAux S 0 (s_opp - s_me) isFirst := by
  have h1 : s_me = 0 + s_me := by omega
  have h2 : s_opp = (s_opp - s_me) + s_me := by omega
  conv_lhs => rw [h1, h2]
  exact valueAux_add_right S 0 (s_opp - s_me) s_me isFirst

lemma foldl_eq_win_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .win ↔ a = .win ∨ b = .win) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .win ↔ (acc = .win ∨ .win ∈ os) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, ih, hf]
    tauto

lemma best_eq_win_iff (os : List Outcome) :
    Outcome.best os = .win ↔ .win ∈ os := by
  unfold Outcome.best
  rw [foldl_eq_win_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma foldl_eq_loss_of_spec {f : Outcome → Outcome → Outcome}
    (hf : ∀ a b, f a b = .loss ↔ a = .loss ∧ b = .loss) (os : List Outcome) (acc : Outcome) :
    os.foldl f acc = .loss ↔ (acc = .loss ∧ ∀ o ∈ os, o = .loss) := by
  induction os generalizing acc with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.mem_cons, forall_eq_or_imp, ih, hf]
    tauto

lemma best_eq_loss_iff (os : List Outcome) :
    Outcome.best os = .loss ↔ ∀ o ∈ os, o = .loss := by
  unfold Outcome.best
  rw [foldl_eq_loss_of_spec (by intro a b; cases a <;> cases b <;> simp)]
  simp

lemma neg_eq_loss_iff {o : Outcome} : o.neg = .loss ↔ o = .win := by
  cases o <;> simp [Outcome.neg]

lemma neg_eq_win_iff {o : Outcome} : o.neg = .win ↔ o = .loss := by
  cases o <;> simp [Outcome.neg]

/- ### Move primitives (state value `valueAux S 0 d false`) -/

lemma sum_id_eq (S : Finset ℕ) : S.sum (fun x => x) = S.sum id := rfl

lemma loss_underpick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hlt : x < d) :
    valueAux (S.erase x) 0 (d - x) false = .loss := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  simp only [hne, ↓reduceIte] at hL
  by_cases hsum : 0 + S.sum (fun y => y) < d
  · rw [valueAux]
    by_cases hE : S.erase x = ∅
    · simp only [hE, ↓reduceIte]
      have hgt : d - x > 0 := by omega
      simp [hgt]
    · simp only [hE, ↓reduceIte]
      have hsum' : 0 + (S.erase x).sum (fun y => y) < d - x := by
        have hadd := Finset.add_sum_erase S (fun y => y) hx
        omega
      simp only [hsum', ↓reduceIte]
  · simp only [hsum, ↓reduceIte] at hL
    rw [best_eq_loss_iff] at hL
    have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
    have hout := hL _ (List.mem_map_of_mem hmem)
    simp only [Bool.false_eq_true, ↓reduceIte] at hout
    have hnotge : ¬ (0 + x ≥ d) := by omega
    simp only [hnotge, ↓reduceIte] at hout
    rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
    simpa using hout

lemma loss_underpick_set {S U : Finset ℕ} {d : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : U ⊆ S) (hlt : U.sum id < d) :
    valueAux (S \ U) 0 (d - U.sum id) false = .loss := by
  induction U using Finset.induction_on generalizing S d with
  | empty =>
    simpa using hL
  | @insert x U' hxU' ih =>
    have hxS : x ∈ S := hsub (Finset.mem_insert_self x U')
    have hsum_ins : (insert x U').sum id = x + U'.sum id := Finset.sum_insert hxU'
    have hxlt : x < d := by omega
    have hL1 : valueAux (S.erase x) 0 (d - x) false = .loss := loss_underpick hL hxS hxlt
    have hsub' : U' ⊆ S.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun h => hxU' (h ▸ hy), hsub (Finset.mem_insert_of_mem hy)⟩
    have hlt' : U'.sum id < d - x := by omega
    have hL2 := ih hL1 hsub' hlt'
    have hset : (S.erase x) \ U' = S \ insert x U' := by
      ext y
      simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_insert]
      tauto
    have hdiff : d - x - U'.sum id = d - (insert x U').sum id := by omega
    rw [hset, hdiff] at hL2
    exact hL2

lemma loss_catch_pick {S : Finset ℕ} {d x : ℕ}
    (hL : valueAux S 0 d false = .loss) (hx : x ∈ S) (hge : d ≤ x) :
    valueAux (S.erase x) 0 (x - d) false = .win := by
  rw [valueAux] at hL
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt] at hL
  rw [best_eq_loss_iff] at hL
  have hmem : (⟨x, hx⟩ : {y // y ∈ S}) ∈ S.attach.toList := by simp
  have hout := hL _ (List.mem_map_of_mem hmem)
  simp only [Bool.false_eq_true, ↓reduceIte] at hout
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_loss_iff] at hout
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
  simpa using hout

lemma win_of_catch_pick_loss {S : Finset ℕ} {d x : ℕ}
    (hx : x ∈ S) (hge : d ≤ x) (hL : valueAux (S.erase x) 0 (x - d) false = .loss) :
    valueAux S 0 d false = .win := by
  rw [valueAux]
  have hne : S ≠ ∅ := Finset.ne_empty_of_mem hx
  have hnotlt : ¬ (0 + S.sum (fun y => y) < d) := by
    have hle : x ≤ S.sum (fun y => y) :=
      Finset.single_le_sum (f := fun y => y) (fun _ _ => Nat.zero_le _) hx
    omega
  simp only [hne, ↓reduceIte, hnotlt]
  rw [best_eq_win_iff]
  apply List.mem_map.mpr
  refine ⟨⟨x, hx⟩, by simp, ?_⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  have hge' : 0 + x ≥ d := by omega
  simp only [hge', ↓reduceIte, neg_eq_win_iff]
  rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false]
  simpa using hL

lemma loss_completed_turn {S A : Finset ℕ} {d z : ℕ}
    (hL : valueAux S 0 d false = .loss) (hsub : A ⊆ S) (hz : z ∈ A)
    (hge : d ≤ A.sum id) (hlt : (A.erase z).sum id < d) :
    valueAux (S \ A) 0 (A.sum id - d) false = .win := by
  have hPsub : A.erase z ⊆ S := Finset.Subset.trans (Finset.erase_subset z A) hsub
  have hL1 : valueAux (S \ A.erase z) 0 (d - (A.erase z).sum id) false = .loss :=
    loss_underpick_set hL hPsub hlt
  have hzmem : z ∈ S \ A.erase z :=
    Finset.mem_sdiff.mpr ⟨hsub hz, Finset.notMem_erase z A⟩
  have hsumA : z + (A.erase z).sum id = A.sum id := Finset.add_sum_erase A id hz
  have hzge : d - (A.erase z).sum id ≤ z := by omega
  have hW := loss_catch_pick hL1 hzmem hzge
  have hset : (S \ A.erase z).erase z = S \ A := by
    ext y
    simp only [Finset.mem_erase, Finset.mem_sdiff]
    by_cases hyz : y = z
    · subst hyz; simp [hz]
    · simp [hyz]
  have hdiff : z - (d - (A.erase z).sum id) = A.sum id - d := by omega
  rw [hset, hdiff] at hW
  exact hW

lemma exists_winning_turn_of_win (S : Finset ℕ) :
    ∀ {d : ℕ}, 0 < d → valueAux S 0 d false = .win →
      ∃ Y ⊆ S, ∃ z ∈ Y, d ≤ Y.sum id ∧ (Y.erase z).sum id < d ∧
        valueAux (S \ Y) 0 (Y.sum id - d) false = .loss := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro d hd hW
    rw [valueAux] at hW
    by_cases hE : S = ∅
    · simp only [hE, ↓reduceIte] at hW
      have hgt : d > 0 := hd
      simp [hgt] at hW
    · simp only [hE, ↓reduceIte] at hW
      by_cases hsum : 0 + S.sum (fun y => y) < d
      · simp only [hsum, ↓reduceIte] at hW
        exact Outcome.noConfusion hW
      · simp only [hsum, ↓reduceIte] at hW
        rw [best_eq_win_iff] at hW
        rcases List.mem_map.mp hW with ⟨⟨x, hx⟩, _, hout⟩
        simp only [Bool.false_eq_true, ↓reduceIte] at hout
        by_cases hge : 0 + x ≥ d
        · simp only [hge, ↓reduceIte, neg_eq_win_iff] at hout
          rw [valueAux_shift_sub (S.erase x) d (0 + x) (by omega) false] at hout
          refine ⟨{x}, Finset.singleton_subset_iff.mpr hx, x, Finset.mem_singleton_self x,
            by simpa using hge, by simp [hd], ?_⟩
          have hset : S \ {x} = S.erase x := Finset.sdiff_singleton_eq_erase x S
          rw [hset]
          simpa using hout
        · simp only [hge, ↓reduceIte] at hout
          rw [valueAux_shift_sub (S.erase x) (0 + x) d (by omega) false] at hout
          have hlt : x < d := by omega
          have hW' : valueAux (S.erase x) 0 (d - x) false = .win := by simpa using hout
          rcases ih (S.erase x) (Finset.erase_ssubset hx) (by omega) hW' with
            ⟨Y', hY'sub, z, hzY', hY'ge, hY'lt, hY'L⟩
          have hxY' : x ∉ Y' := fun h => (Finset.mem_erase.mp (hY'sub h)).1 rfl
          have hxz : x ≠ z := fun h => hxY' (h ▸ hzY')
          refine ⟨insert x Y', Finset.insert_subset hx (Finset.Subset.trans hY'sub (Finset.erase_subset x S)),
            z, Finset.mem_insert_of_mem hzY', ?_, ?_, ?_⟩
          · have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            omega
          · have herase : (insert x Y').erase z = insert x (Y'.erase z) :=
              Finset.erase_insert_of_ne hxz
            have hsum_er : ((insert x Y').erase z).sum id = x + (Y'.erase z).sum id := by
              rw [herase, Finset.sum_insert (fun h => hxY' (Finset.mem_of_mem_erase h))]; rfl
            omega
          · have hset : S \ insert x Y' = (S.erase x) \ Y' := by
              ext y
              simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
              tauto
            have hsum_ins : (insert x Y').sum id = x + Y'.sum id := Finset.sum_insert hxY'
            have hdiff : (insert x Y').sum id - d = Y'.sum id - (d - x) := by omega
            rw [hset, hdiff]
            exact hY'L

lemma exists_winning_opening_of_zero_win {S : Finset ℕ} (hW : valueAux S 0 0 false = .win) :
    ∃ w ∈ S, valueAux (S.erase w) 0 w false = .loss := by
  rw [valueAux] at hW
  by_cases hE : S = ∅
  · simp [hE] at hW
  · simp only [hE, ↓reduceIte] at hW
    have hnotlt : ¬ (0 + S.sum (fun y => y) < 0) := by omega
    simp only [hnotlt, ↓reduceIte] at hW
    rw [best_eq_win_iff] at hW
    rcases List.mem_map.mp hW with ⟨⟨w, hw⟩, _, hout⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add, ge_iff_le, Nat.zero_le,
      neg_eq_win_iff] at hout
    exact ⟨w, hw, hout⟩

lemma exact_sum_gt {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss) :
    b < w := by
  by_contra hle
  have hne : w ≠ b := (Finset.mem_erase.mp hw).1
  have hwlt : w < b := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hL1 : valueAux (S.erase w) 0 (b - w) false = .loss := loss_underpick hLb hwS hwlt
  have hb' : b ∈ S.erase w := Finset.mem_erase.mpr ⟨hne.symm, hb⟩
  have hW : valueAux ((S.erase w).erase b) 0 (b - (b - w)) false = .win :=
    loss_catch_pick hL1 hb' (by omega)
  have hcomm : (S.erase w).erase b = (S.erase b).erase w := Finset.erase_right_comm
  have hdiff : b - (b - w) = w := by omega
  rw [hcomm, hdiff] at hW
  rw [hLw] at hW
  exact Outcome.noConfusion hW

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a6192e9a2d81f6d98629913a94f0c95269d64a6a/reductions/CatchUp.value_of_even_mul_succ_self_div_two.R3.lean#L521-L650 (via LTS Wiki)
-- Adaptation: request an exact block only AFTER the short picks P.
-- Just its last element needs to exceed the gap.
theorem flexible_gap {S : Finset ℕ} {b w : ℕ}
    (hb : b ∈ S) (hLb : valueAux S 0 b false = .loss)
    (hw : w ∈ S.erase b) (hbw : b < w)
    (hLw : valueAux ((S.erase b).erase w) 0 w false = .loss)
    (hcb : w - b < b)
    (blocks : ∀ P : Finset ℕ, P.sum id < w-b →
      ∃ (A : Finset ℕ) (u : ℕ), A ⊆ ((S.erase b).erase w) \ P ∧
        A.sum id = b ∧ u ∈ A ∧ w-b < u) :
    ∃ z ∈ (S.erase b).erase w, b < z ∧ z < w ∧
      ∃ U ⊆ ((S.erase b).erase w).erase z, U.sum id = w - z ∧ U.sum id < w - b := by
  set C : Finset ℕ := (S.erase b).erase w
  set c : ℕ := w - b
  have hc_pos : 0 < c := by omega
  have hwS : w ∈ S := Finset.mem_of_mem_erase hw
  have hne_wb : w ≠ b := (Finset.mem_erase.mp hw).1
  have hbC : b ∉ C := fun h => (Finset.mem_erase.mp (Finset.mem_of_mem_erase h)).1 rfl
  have hSw : S.erase w = insert b C := by
    ext x
    simp only [C, Finset.mem_erase, Finset.mem_insert]
    by_cases hxb : x = b
    · subst hxb; simp [hne_wb.symm, hb]
    · simp [hxb]
  have hWc : valueAux (insert b C) 0 c false = .win := by
    have h1 := loss_catch_pick hLb hwS (by omega)
    rw [hSw] at h1
    exact h1
  rcases exists_winning_turn_of_win (insert b C) hc_pos hWc with
    ⟨Y, hYsub, z, hzY, hYge, hYlt, hYL⟩
  by_cases hbY : b ∈ Y
  · -- Case 2: `b ∈ Y`. Since `b > c`, `b` must be the final pick `z`.
    have hbz : b = z := by
      by_contra hne
      have hb_er : b ∈ Y.erase z := Finset.mem_erase.mpr ⟨hne, hbY⟩
      have hble : b ≤ (Y.erase z).sum id :=
        Finset.single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hb_er
      omega
    subst hbz
    set P : Finset ℕ := Y.erase b
    have hPsub : P ⊆ C := by
      intro x hx
      have hne : x ≠ b := (Finset.mem_erase.mp hx).1
      have hmem := hYsub (Finset.mem_of_mem_erase hx)
      exact (Finset.mem_insert.mp hmem).resolve_left hne
    have hPt : P.sum id < c := hYlt
    have hSdiff : insert b C \ Y = C \ P := by
      ext x
      simp only [P, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hxb : x = b
      · subst hxb; simp [hbY, hbC]
      · simp [hxb]
    have hYsum : Y.sum id = b + P.sum id := (Finset.add_sum_erase Y id hbY).symm
    have hLe : valueAux (C \ P) 0 (b + P.sum id - c) false = .loss := by
      rw [hSdiff, hYsum] at hYL
      exact hYL
    have hL2 : valueAux (C \ P) 0 (w - P.sum id) false = .loss :=
      loss_underpick_set hLw hPsub (by omega)
    obtain ⟨A,a0,hAsubCP,hAsum,ha0,ha0_gt⟩ := blocks P hPt
    have hA_er_lt : (A.erase a0).sum id < b + P.sum id - c := by
      have hadd : a0 + (A.erase a0).sum id = A.sum id := Finset.add_sum_erase A id ha0
      omega
    have hW_cross : valueAux ((C \ P) \ A) 0 (A.sum id - (b + P.sum id - c)) false = .win :=
      loss_completed_turn hLe hAsubCP ha0 (by omega) hA_er_lt
    have hL_cross : valueAux ((C \ P) \ A) 0 ((w - P.sum id) - A.sum id) false = .loss :=
      loss_underpick_set hL2 hAsubCP (by omega)
    have heq_def : A.sum id - (b + P.sum id - c) = (w - P.sum id) - A.sum id := by omega
    rw [heq_def, hL_cross] at hW_cross
    exact Outcome.noConfusion hW_cross
  · -- Case 1: `b ∉ Y`, so `Y ⊆ C`.
    have hYsubC : Y ⊆ C := by
      intro x hx
      have hne : x ≠ b := fun h => hbY (h ▸ hx)
      exact (Finset.mem_insert.mp (hYsub hx)).resolve_left hne
    have hSdiff : insert b C \ Y = insert b (C \ Y) := by
      ext x
      simp only [Finset.mem_sdiff, Finset.mem_insert]
      by_cases hxb : x = b
      · subst hxb; simp [hbY]
      · simp [hxb]
    rw [hSdiff] at hYL
    by_cases hltw : Y.sum id < w
    · -- Subcase 1a: `Y.sum id < w` — underpick `Y` from `V(C, w) = .loss`, then `{b}` wins!
      have hL1 : valueAux (C \ Y) 0 (w - Y.sum id) false = .loss := loss_underpick_set hLw hYsubC hltw
      have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
      have herase_b : (insert b (C \ Y)).erase b = C \ Y := Finset.erase_insert hb_not_CY
      have hW1 : valueAux (insert b (C \ Y)) 0 (Y.sum id - c) false = .win := by
        apply win_of_catch_pick_loss (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [herase_b]
        have hdiff : b - (Y.sum id - c) = w - Y.sum id := by omega
        rw [hdiff]
        exact hL1
      rw [hYL] at hW1
      exact Outcome.noConfusion hW1
    · by_cases hgtw : w < Y.sum id
      · -- Subcase 1b: `w < Y.sum id` — `Y` is a legal completed turn from `(C, w)`, contradicting subsum of `b`!
        have hW1 : valueAux (C \ Y) 0 (Y.sum id - w) false = .win :=
          loss_completed_turn hLw hYsubC hzY (by omega) (by omega)
        have hb_not_CY : b ∉ C \ Y := fun h => hbC (Finset.mem_sdiff.mp h).1
        have hL1 : valueAux ((insert b (C \ Y)).erase b) 0 ((Y.sum id - c) - b) false = .loss :=
          loss_underpick hYL (Finset.mem_insert_self b (C \ Y)) (by omega)
        rw [Finset.erase_insert hb_not_CY] at hL1
        have hdiff : (Y.sum id - c) - b = Y.sum id - w := by omega
        rw [hdiff, hW1] at hL1
        exact Outcome.noConfusion hL1
      · -- Subcase 1c: `Y.sum id = w` — extract `z` and `U = Y.erase z`!
        have hYeq : Y.sum id = w := by omega
        have hzC : z ∈ C := hYsubC hzY
        have hadd : z + (Y.erase z).sum id = w := by
          rw [← hYeq]; exact Finset.add_sum_erase Y id hzY
        have hzb : b < z := by omega
        have hzw : z < w := by
          have hz_ne_w : z ≠ w := (Finset.mem_erase.mp hzC).1
          omega
        refine ⟨z, hzC, hzb, hzw, Y.erase z, ?_, by omega, by omega⟩
        intro x hx
        exact Finset.mem_erase.mpr
          ⟨(Finset.mem_erase.mp hx).1, hYsubC (Finset.mem_of_mem_erase hx)⟩

lemma room (m h : ℕ) (hh : h ≤ 2*m) :
    let k := min (m + 2*h + 4) (2*m + h/2 + 2)
    m*(m+1) + 4*m*h + 2 + 6*m < k*(k+1) := by
  intro k
  rcases min_choice (m + 2*h + 4) (2*m + h/2 + 2) with e|e
  · unfold k
    rw [e]
    nlinarith
  · have lower : 4*m+h+3 ≤ 2*k := by unfold k; omega
    have mul := Nat.pow_le_pow_left lower 2
    have pos : 0 ≤ (2*(m:ℤ)-h)*(6*m-h) := mul_nonneg (by omega) (by omega)
    have p : 8*m*h ≤ 12*m^2 + h^2 := by
      have : (8:ℤ)*m*h ≤ 12*m^2 + (h:ℤ)^2 := by linarith only [pos]
      exact_mod_cast this
    nlinarith only [mul,p,Nat.zero_le m,Nat.zero_le h,Nat.zero_le k]

lemma twice_range (n : ℕ) :
    2 * (∑ i ∈ range (n+1), i) = n*(n+1) := by
  rw [Nat.mul_comm, sum_range_id_mul_two, Nat.add_sub_cancel, Nat.mul_comm]

lemma union_bound (X Y : Finset ℕ) : (X ∪ Y).sum id ≤ X.sum id + Y.sum id := by
  have t := sum_union_inter (s₁ := X) (s₂ := Y) (f := id)
  exact (Nat.le_add_right _ _).trans_eq t

/-- Covering each disjoint pair costs at least its smaller member. -/
lemma missing_pair (B : Finset ℕ) (d k h : ℕ) (sep : 2*k < d) (hk : h ≤ k)
    (budget : 2*B.sum id + h*(h+1) < k*(k+1)) :
    ∃ p, h < p ∧ p ≤ k ∧ p ∉ B ∧ d-p ∉ B := by
  by_contra! no
  let f (p : ℕ) := if p ∈ B then p else d-p
  have sub : (Ico (h+1) (k+1)).image f ⊆ B := by
    intro x hx
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨l,u⟩ := mem_Ico.mp hp
    unfold f
    split_ifs with e
    · exact e
    · exact no p l (by omega) e
  have inj : Set.InjOn f (↑(Ico (h+1) (k+1))) := by
    intro x hx y hy eq
    have := (mem_Ico.mp hx).2
    have := (mem_Ico.mp hy).2
    unfold f at eq
    split_ifs at eq <;> omega
  have le : (∑ i ∈ Ico (h+1) (k+1), i) ≤ B.sum id := by
    refine le_trans ?_ (sum_le_sum_of_subset (f := id) sub)
    rw [sum_image inj]
    apply sum_le_sum
    intro i hi
    have := (mem_Ico.mp hi).2
    simp only [id, f]
    split <;> omega
  have sum := sum_Ico_consecutive (fun i : ℕ => i) (Nat.zero_le (h+1))
    (Nat.succ_le_succ hk)
  simp only [Nat.Ico_zero_eq_range, Nat.succ_eq_add_one] at sum
  have := twice_range h
  have := twice_range k
  omega

lemma supply (S P : Finset ℕ) (D m h w : ℕ) (large : 4*m+5 ≤ D)
    (gt : D+h < w) (top : w ≤ D+3*m)
    (mid : ∀ i, 3*m < i → i < D → i ∈ S)
    (budget : h ≤ 2*m →
      2*((Ico 1 D \ S).sum id + S.sum (fun i => i-(D+2*m))) + h*(h+1) ≤
        m*(m+1) + 4*m*h + 2)
    (small : P.sum id < w-(D+h)) :
    ∃ (A : Finset ℕ) (u : ℕ), A ⊆ ((S.erase (D+h)).erase w) \ P ∧
        A.sum id = D+h ∧ u ∈ A ∧ w-(D+h) < u := by
  have pair : ∃ p, h < p ∧ 2*p < D+h ∧ w-(D+h) < D+h-p ∧
      p ∈ S \ P ∧ D+h-p ∈ S \ P := by
    by_cases hh : h ≤ 2*m
    · let k := min (m + 2*h + 4) (2*m + h/2 + 2)
      let B := (Ico 1 D \ S) ∪ P
      have ub : B.sum id ≤ (Ico 1 D \ S).sum id + P.sum id := union_bound _ _
      have lim : 2*B.sum id + h*(h+1) < k*(k+1) := by
        apply lt_of_le_of_lt _ (room m h hh)
        have := budget hh
        omega
      have sep : 2*k < D+h := by unfold k; omega
      obtain ⟨p,hp,hk,ha,hb⟩ :=
        missing_pair B (D+h) k h sep (by unfold k; omega) lim
      have good (x : ℕ) (hx : x ∉ B) (lo : 1 ≤ x) (hi : x < D) : x ∈ S \ P := by
        simp only [B,mem_union,mem_sdiff,mem_Ico,lo,hi,true_and,not_or,not_not] at hx
        exact mem_sdiff.mpr hx
      refine ⟨p,hp,by omega,by unfold k at hk; omega,good _ ha (by omega) (by omega),
        good _ hb (by omega) (by omega)⟩
    · have good (x : ℕ) (lo : 3*m < x) (hi : x < D) : x ∈ S \ P := by
        refine mem_sdiff.mpr ⟨mid x lo hi, fun hx => ?_⟩
        have : x ≤ P.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) hx
        omega
      exact ⟨3*m+1,by omega,by omega,by omega,good _ (by omega) (by omega),
        good _ (by omega) (by omega)⟩
  obtain ⟨p,ph,ps,gap,hp,hq⟩ := pair
  have incl (x : ℕ) (hx : x ∈ S \ P) (lt : x < D+h) :
      x ∈ ((S.erase (D+h)).erase w) \ P := by
    obtain ⟨mem,notMem⟩ := mem_sdiff.mp hx
    exact mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mem⟩⟩,notMem⟩
  refine ⟨{p,D+h-p}, D+h-p, ?_, ?_, by simp, gap⟩
  · intro x hx
    simp only [mem_insert,mem_singleton] at hx
    rcases hx with rfl|rfl
    · exact incl _ hp (by omega)
    · exact incl _ hq (by omega)
  · rw [sum_pair (by omega : p ≠ D+h-p)]
    simp only [id]
    omega

lemma cost_step (h k m : ℕ) (hk : h < k) (km : k ≤ 2*m) :
    4*m*h + 2*(2*m-k) + k*(k+1) ≤ 4*m*k + h*(h+1) := by
  have e : (0:ℤ) ≤ ((k:ℤ)-h-1)*(4*m-h-k-1) := mul_nonneg (by omega) (by omega)
  have a : (4:ℤ)*m*h + 2*(2*(m:ℤ)-k) + k*(k+1) ≤ 4*(m:ℤ)*k + h*(h+1) := by
    linarith only [e,show (h:ℤ)+1 ≤ k by omega]
  have cast : ((2*m-k : ℕ):ℤ) = 2*(m:ℤ)-k := by omega
  rw [← cast] at a
  exact_mod_cast a

lemma pay (S U : Finset ℕ) (D m h w z : ℕ) (hw : w ∈ S)
    (gt : D+h < z) (lt : z < w) (su : U.sum id = w-z)
    (budget : h ≤ 2*m →
      2*((Ico 1 D \ S).sum id + S.sum (fun i => i-(D+2*m))) + h*(h+1) ≤
        m*(m+1) + 4*m*h + 2) :
    let T := ((S.erase (D+h)).erase w) \ U
    let k := z-D
    k ≤ 2*m →
      2*((Ico 1 D \ T).sum id + T.sum (fun i => i-(D+2*m))) + k*(k+1) ≤
        m*(m+1) + 4*m*k + 2 := by
  intro T k km
  have hk : h < k := by unfold k; omega
  have lo : Ico 1 D \ T ⊆ (Ico 1 D \ S) ∪ U := by
    intro x hx
    by_cases hU : x ∈ U
    · exact mem_union_right _ hU
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    have := (mem_Ico.mp hl).2
    exact mem_union_left _ (mem_sdiff.mpr ⟨hl,fun hs => hn (mem_sdiff.mpr
      ⟨mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,hs⟩⟩,hU⟩)⟩)
  have el : (Ico 1 D \ T).sum id ≤ (Ico 1 D \ S).sum id + U.sum id :=
    (sum_le_sum_of_subset lo).trans (union_bound _ _)
  have sub : T ⊆ S.erase w := by
    intro x hx
    obtain ⟨ne,hx⟩ := mem_erase.mp (mem_sdiff.mp hx).1
    exact mem_erase.mpr ⟨ne,mem_of_mem_erase hx⟩
  let f := fun i : ℕ => i-(D+2*m)
  have ey : T.sum f + f w ≤ S.sum f := by
    rw [← sum_erase_add _ f hw]
    exact Nat.add_le_add_right (sum_le_sum_of_subset sub) _
  have ep : U.sum id ≤ f w + (2*m-k) := by
    unfold f k
    unfold k at km
    omega
  have old := budget (hk.le.trans km)
  have change := cost_step h k m hk km
  unfold f at ey ep
  omega

/-- A loss forces a new loss at a strictly larger available deficit,
preserving the mass bound up to the point where the protected interval
alone supplies every needed pair. -/
theorem weighted_descent (D m : ℕ) (large : 4*m+5 ≤ D)
    (S : Finset ℕ) (h : ℕ)
    (top : ∀ i ∈ S, i ≤ D+3*m)
    (mem : D+h ∈ S)
    (mid : ∀ i, 3*m < i → i < D → i ∈ S)
    (budget : h ≤ 2*m →
      2*((Ico 1 D \ S).sum id + S.sum (fun i => i-(D+2*m))) + h*(h+1) ≤
        m*(m+1) + 4*m*h + 2) :
    valueAux S 0 (D+h) false ≠ .loss := by
  induction S using Finset.strongInduction generalizing h with
  | H S ih =>
    intro loss
    have tie := loss_catch_pick loss mem (le_refl _)
    rw [Nat.sub_self] at tie
    obtain ⟨w,hw,lw⟩ := exists_winning_opening_of_zero_win tie
    have gt := exact_sum_gt mem loss hw lw
    have hwS := mem_of_mem_erase hw
    have bound := top w hwS
    obtain ⟨z,hz,gtz,ltz,U,sub,su,small⟩ :=
      flexible_gap mem loss hw gt lw (by omega)
        (fun P => supply S P D m h w large gt bound mid budget)
    let T := ((S.erase (D+h)).erase w) \ U
    have subT : T ⊆ S.erase (D+h) :=
      sdiff_subset.trans (erase_subset _ _)
    have lt : T ⊂ S := lt_of_le_of_lt subT (erase_ssubset mem)
    have mt : z ∈ T := mem_sdiff.mpr ⟨hz,fun e => (mem_erase.mp (sub e)).1 rfl⟩
    have newMid : ∀ i, 3*m < i → i < D → i ∈ T := by
      intro i lo hi
      refine mem_sdiff.mpr ⟨mem_erase.mpr ⟨by omega,mem_erase.mpr ⟨by omega,mid i lo hi⟩⟩,?_⟩
      intro e
      have : i ≤ U.sum id := single_le_sum (f := id) (fun _ _ => Nat.zero_le _) e
      omega
    have next := loss_underpick_set lw (sub.trans (erase_subset _ _)) (by omega)
    rw [show w-U.sum id = D+(z-D) by omega] at next
    exact ih T lt (z-D) (fun i hi => top i (mem_of_mem_erase (subT hi)))
      (by rwa [show D+(z-D) = z by omega]) newMid (pay S U D m h w z hwS gtz ltz su budget) next

/-- No assumptions on holes above D, and no parity restriction. -/
theorem upper_nonloss (D m : ℕ) (large : 4*m+5 ≤ D)
    (S : Finset ℕ) (top : ∀ i ∈ S, i ≤ D+3*m)
    (low : ∀ i, 2 ≤ i → i ≤ D → i ∈ S) :
    valueAux S 0 D false ≠ .loss := by
  by_cases zero : m = 0
  · intro loss
    have mem := low D (by omega) le_rfl
    have tie := loss_catch_pick loss mem (le_refl _)
    rw [Nat.sub_self] at tie
    obtain ⟨w,hw,lw⟩ := exists_winning_opening_of_zero_win tie
    have := exact_sum_gt mem loss hw lw
    have := top w (mem_of_mem_erase hw)
    omega
  apply weighted_descent D m large S 0 top (low D (by omega) le_rfl)
    (fun i l u => low i (by omega) u.le)
  intro _
  have sub : Ico 1 D \ S ⊆ {1} := by
    intro x hx
    obtain ⟨hl,hn⟩ := mem_sdiff.mp hx
    obtain ⟨l,u⟩ := mem_Ico.mp hl
    exact mem_singleton.mpr (by by_contra e; exact hn (low x (by omega) u.le))
  have small : (Ico 1 D \ S).sum id ≤ 1 := by
    simpa using sum_le_sum_of_subset (f := id) sub
  let f := fun i : ℕ => i-(D+2*m)
  have ex : S.sum f ≤ ∑ i ∈ range (m+1), i := by
    let B := Ico (D+2*m) (D+3*m+1)
    have subB : S.filter (fun i => D+2*m ≤ i) ⊆ B := by
      intro i hi
      obtain ⟨mem,lo⟩ := mem_filter.mp hi
      exact mem_Ico.mpr ⟨lo,Nat.lt_succ_iff.mpr (top i mem)⟩
    have e : (S.filter (fun i => D+2*m ≤ i)).sum f = S.sum f := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      unfold f
      split <;> omega
    rw [← e]
    apply le_trans (sum_le_sum_of_subset subB)
    unfold B
    rw [sum_Ico_eq_sum_range,show D+3*m+1-(D+2*m) = m+1 by omega]
    simp
  have := twice_range m
  unfold f at ex
  simp only [Nat.add_zero,Nat.mul_zero,Nat.zero_mul]
  omega

/-- For a reply b in the upper band the deficit b-1 is available,
and the entire low interval is present. -/
theorem high_answer {N b : ℕ} (ub : b ≤ N) (high : 4*N+23 ≤ 7*(b-1)) :
    valueAux ((Icc 2 N).erase b) 0 (b-1) false ≠ .loss := by
  let m := (N-(b-1)+2)/3
  apply upper_nonloss (b-1) m (by unfold m; omega)
  · intro i hi
    have := (mem_Icc.mp (mem_of_mem_erase hi)).2
    unfold m
    omega
  · intro i hi le
    exact mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨hi,by omega⟩⟩

/-- Below the band, a loss after b ≥ 4 persists under taking b-2
or, when available, b-3. This leaves constant deficits on intervals
with two holes at distance two or three. -/
lemma small_witness {N b : ℕ} (lo : 4 ≤ b) (hi : b ≤ N)
    (loss : valueAux ((Icc 2 N).erase b) 0 (b-1) false = .loss) :
    valueAux (((Icc 2 N).erase b).erase (b-2)) 0 1 false = .loss ∧
    (5 ≤ b → valueAux (((Icc 2 N).erase b).erase (b-3)) 0 2 false = .loss) := by
  have take (t : ℕ) (ht : 2 ≤ t) (u : t < b-1) :=
    loss_underpick loss (show t ∈ (Icc 2 N).erase b from
      mem_erase.mpr ⟨by omega,mem_Icc.mpr ⟨ht,by omega⟩⟩) u
  constructor
  · have := take (b-2) (by omega) (by omega)
    rwa [show b-1-(b-2) = 1 by omega] at this
  · intro hb
    have := take (b-3) (by omega) (by omega)
    rwa [show b-1-(b-3) = 2 by omega] at this

/-- Nonloss against the two smallest replies. -/
def H1 : Prop :=
  ∀ N : ℕ, Even (N * (N+1) / 2) →
    (2 ≤ N → valueAux (Icc 3 N) 0 1 false ≠ .loss) ∧
    (3 ≤ N → valueAux (insert 2 (Icc 4 N)) 0 2 false ≠ .loss)

/-- For each lower pair of holes at least one of the two constant-deficit
defenses works. At b=4 only the first is legal. -/
def H2 : Prop :=
  ∀ N : ℕ, Even (N * (N+1) / 2) → ∀ b : ℕ, 4 ≤ b → b ≤ N →
    7*(b-1) < 4*N+23 →
    valueAux (((Icc 2 N).erase b).erase (b-2)) 0 1 false ≠ .loss ∨
    (5 ≤ b ∧ valueAux (((Icc 2 N).erase b).erase (b-3)) 0 2 false ≠ .loss)

theorem main : H1 → H2 → OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1.H1 := by
  intro small holes N even _ win
  have e : (Icc 1 N).erase 1 = Icc 2 N := by
    ext x
    simp only [mem_erase,mem_Icc]
    omega
  rw [e] at win
  obtain ⟨Y,sub,b,hb,_,hpre,loss⟩ := exists_winning_turn_of_win _ (by decide : 0 < 1) win
  have one : Y = {b} := by
    ext x
    rw [mem_singleton]
    refine ⟨fun hx => ?_,by rintro rfl; exact hb⟩
    by_contra ne
    have : x ≤ (Y.erase b).sum id :=
      single_le_sum (f := id) (fun _ _ => Nat.zero_le _) (mem_erase.mpr ⟨ne,hx⟩)
    have := (mem_Icc.mp (sub hx)).1
    omega
  rw [one,sdiff_singleton_eq_erase,sum_singleton,id] at loss
  obtain ⟨lo,hi⟩ := mem_Icc.mp (sub hb)
  by_cases high : 4*N+23 ≤ 7*(b-1)
  · exact high_answer hi high loss
  by_cases h2 : b = 2
  · subst b
    have eq : (Icc 2 N).erase 2 = Icc 3 N := by
      ext x
      simp only [mem_erase,mem_Icc]
      omega
    rw [eq] at loss
    exact (small N even).1 hi loss
  by_cases h3 : b = 3
  · subst b
    have eq : (Icc 2 N).erase 3 = insert 2 (Icc 4 N) := by
      ext x
      simp only [mem_erase,mem_insert,mem_Icc]
      omega
    rw [eq] at loss
    exact (small N even).2 hi loss
  have low : 4 ≤ b := by omega
  obtain ⟨a,c⟩ := small_witness low hi loss
  rcases holes N even b low hi (by omega) with ha|⟨ge,hc⟩
  · exact ha a
  · exact hc (c ge)

end OMA.R_CatchUp_value_of_even_mul_succ_self_div_two_R1_H1_R2
