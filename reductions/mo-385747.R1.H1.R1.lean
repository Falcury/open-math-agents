import OMAReductions.R_mo_385747_R1

-- Reduction mo-385747.R1.H1.R1 of step mo-385747.R1.H1
-- Credit: @Falcury

namespace OMA.R_mo_385747_R1_H1_R1

open OMA.S_mo_385747

/-- Only one residue of offsets, only adjacent pairs, and exceptions are
allowed. At each scale both trajectories need only be followed while
they are below the explicit ceiling P. -/
def H1 : Prop :=
  ∀ B : ℕ, ∃ d ≥ B,
    let N := 10^d
    let P := 10^N
    let g := fun t : ℕ => t + 1 + (Nat.digits 10 t).sum
    ∃ E : Finset ℕ, (E.card + 1) * (60*(d+2) + 1) ≤ N ∧
      ∀ t : ℕ, 10*N ≤ t → t+9 ≤ 11*N → t%9 = 0 → t ∉ E →
        ∃ i j : ℕ, g^[i] t = g^[j] (t+9) ∧ g^[i] t < P

/-- Disjoint intervals of w+1 integers cannot all contain exceptions. -/
def H2 : Prop :=
  ∀ (A N w : ℕ) (E : Finset ℕ), (E.card + 1) * (w+1) ≤ N →
    ∃ u ≥ A, u+w ≤ A+N ∧ ∀ t : ℕ, u ≤ t → t ≤ u+w → t ∉ E

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/mo-385747.R1.lean
-- Digit lemmas from R1, with local names to avoid private declarations.
private theorem river_pos {n : ℕ} (hn : 0 < n) : 0 < (Nat.digits 10 n).sum := by
  have hne : Nat.digits 10 n ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn.ne'
  exact lt_of_lt_of_le (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 10 hn.ne'))
    (List.le_sum_of_mem (List.getLast_mem hne))

private theorem river_bound {d n : ℕ} (hn : n < 10 ^ d) : (Nat.digits 10 n).sum ≤ 9 * d := by
  have aux : ∀ l : List ℕ, (∀ a ∈ l, a < 10) → l.sum ≤ 9 * l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro h
      have h₀ := h a (by simp)
      have h₁ := ih (fun t ht => h t (by simp [ht]))
      simp only [List.sum_cons, List.length_cons]
      omega
  exact (aux _ (fun _ h => Nat.digits_lt_base (by decide : 1 < 10) h)).trans
    (Nat.mul_le_mul_left _ ((Nat.digits_length_le_iff (by decide : 1 < 10) n).mpr hn))

private theorem river_block {d x : ℕ} (hx : x < 10 ^ d) : (Nat.digits 10 (10^d + x)).sum = 1 + (Nat.digits 10 x).sum := by
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le ((Nat.digits_length_le_iff (by decide : 1 < 10) x).mpr hx)
  have h := Nat.digits_append_zeroes_append_digits (n := x) (m := 1) (k := k)
    (by decide : 1 < 10) (by decide)
  rw [← hk, mul_one, Nat.add_comm x] at h
  rw [← h, Nat.digits_of_lt 10 1 (by decide) (by decide)]
  simp [Nat.add_comm]


lemma cross (a W x : ℕ) (hx : 0 < x) (hxa : x ≤ a)
    (hstep : ∀ y, y < a → f y ≤ a+W) :
    ∃ i : ℕ, a ≤ f^[i] x ∧ f^[i] x ≤ a+W := by
  have grow (i : ℕ) : x+i ≤ f^[i] x := by
    induction i with
    | zero => simp
    | succ i ih =>
      rw [Function.iterate_succ_apply']
      have hd := river_pos (show 0 < f^[i] x by omega)
      change x + (i+1) ≤ f^[i] x + (Nat.digits 10 (f^[i] x)).sum
      omega
  have h : ∃ i : ℕ, a ≤ f^[i] x := ⟨a, by have := grow a; omega⟩
  refine ⟨Nat.find h, Nat.find_spec h, ?_⟩
  cases hi : Nat.find h with
  | zero => simpa using hxa.trans (Nat.le_add_right a W)
  | succ i =>
    have hy := Nat.find_min h (show i < Nat.find h by omega)
    rw [Function.iterate_succ_apply']
    exact hstep _ (lt_of_not_ge hy)

lemma phase (x : ℕ) (hx : ¬ 3 ∣ x) : ∃ j ≤ 5, (f^[j] x)%9 = 1 := by
  have r (y : ℕ) : f y % 9 = (2 * (y%9)) % 9 := by
    have h := Nat.modEq_nine_digits_sum y
    unfold Nat.ModEq at h
    unfold f
    omega
  have h (j : ℕ) : (f^[j+1] x)%9 = (2*((f^[j] x)%9))%9 := by
    rw [Function.iterate_succ_apply', r]
  have h0 : (f^[0] x)%9 = x%9 := rfl
  have h1 := h 0
  have h2 := h 1
  have h3 := h 2
  have h4 := h 3
  have h5 := h 4
  norm_num only at h1 h2 h3 h4 h5
  have cases9 : x%9 = 1 ∨ x%9 = 2 ∨ x%9 = 4 ∨ x%9 = 5 ∨ x%9 = 7 ∨ x%9 = 8 := by omega
  rcases cases9 with he|he|he|he|he|he
  · exact ⟨0, by decide, he⟩
  · exact ⟨5, by decide, by rw [h5,h4,h3,h2,h1,h0,he]⟩
  · exact ⟨4, by decide, by rw [h4,h3,h2,h1,h0,he]⟩
  · exact ⟨1, by decide, by rw [h1,h0,he]⟩
  · exact ⟨2, by decide, by rw [h2,h1,h0,he]⟩
  · exact ⟨3, by decide, by rw [h3,h2,h1,h0,he]⟩

lemma keeps (x i : ℕ) (hx : ¬ 3 ∣ x) : ¬ 3 ∣ f^[i] x := by
  induction i with
  | zero => exact hx
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h := Nat.modEq_nine_digits_sum (f^[i] x)
    unfold Nat.ModEq at h
    change ¬ 3 ∣ f^[i] x + (Nat.digits 10 (f^[i] x)).sum
    omega

lemma enter (d x u : ℕ) (hx : 0 < x) (h3 : ¬ 3 ∣ x)
    (hu : 10*10^d ≤ u) (hv : u+60*(d+2) ≤ 11*10^d)
    (hp : 11*10^d < 10^(10^d : ℕ)) (hxP : x ≤ 10^(10^d : ℕ)) :
    ∃ t : ℕ, u ≤ t ∧ t ≤ u+60*(d+2) ∧ t%9 = 0 ∧
      ∃ i : ℕ, f^[i] x = 10^(10^d : ℕ) + t := by
  let N := 10^d
  let P := 10^N
  let W := 1 + 9*(d+2)
  change 10*N ≤ u at hu
  change u+60*(d+2) ≤ 11*N at hv
  change 11*N < P at hp
  change x ≤ P at hxP
  have small (y : ℕ) (hl : P ≤ y) (hy : y ≤ P+11*N) : f y ≤ y+W := by
    obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hl
    have ht : t < 10^(d+2) := by
      rw [pow_add]
      change t < N*100
      omega
    have hb := river_block (d := N) (show t < P by omega)
    change (Nat.digits 10 (P+t)).sum = 1 + (Nat.digits 10 t).sum at hb
    have hds := river_bound ht
    change P+t+(Nat.digits 10 (P+t)).sum ≤ P+t+(1+9*(d+2))
    omega
  have hw : 6*W ≤ 60*(d+2) := by unfold W; omega
  obtain ⟨i, hi, hi'⟩ := cross (P+u) W x hx (by omega) (by
    intro y hy
    by_cases h : y < P
    · have hds := river_bound (d := N) h
      unfold f
      omega
    · have := small y (by omega) (by omega)
      omega)
  obtain ⟨j,hj,hr⟩ := phase _ (keeps x i h3)
  have follow (l : ℕ) (hl : l ≤ 5) :
      P+u ≤ f^[l] (f^[i] x) ∧ f^[l] (f^[i] x) ≤ P+u+W+l*W := by
    induction l with
    | zero => simpa using And.intro hi hi'
    | succ l ih =>
      obtain ⟨ha,hb⟩ := ih (by omega)
      have hm := Nat.mul_le_mul_right W (show l ≤ 4 by omega)
      have hs := small (f^[l] (f^[i] x)) (by omega) (by omega)
      have hg (y : ℕ) : y ≤ f y := Nat.le_add_right _ _
      rw [Function.iterate_succ_apply', Nat.succ_mul]
      exact ⟨ha.trans (hg _), by omega⟩
  obtain ⟨ha,hb⟩ := follow j hj
  have hm := Nat.mul_le_mul_right W hj
  have hp9 : P ≡ 1 [MOD 9] := by
    simpa [P] using (show 10 ≡ 1 [MOD 9] by decide).pow N
  unfold Nat.ModEq at hp9
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le (show P ≤ f^[j] (f^[i] x) by omega)
  refine ⟨t, by omega, by omega, by omega, j+i, ?_⟩
  rw [Function.iterate_add_apply, ht]

lemma shift (D t j : ℕ) (g : ℕ → ℕ)
    (hg : ∀ x, g x = x + 1 + (Nat.digits 10 x).sum)
    (h : g^[j] t < 10^D) :
    f^[j] (10^D + t) = 10^D + g^[j] t := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', hg] at h
    have ht : g^[j] t < 10^D := by omega
    rw [Function.iterate_succ_apply', ih ht, Function.iterate_succ_apply', hg]
    change 10^D + g^[j] t + (Nat.digits 10 (10^D + g^[j] t)).sum = _
    rw [river_block ht]
    omega

lemma join_paths {x y z : ℕ} (h : ∃ i j : ℕ, f^[i] x = f^[j] y)
    (h' : ∃ i j : ℕ, f^[i] y = f^[j] z) : ∃ i j : ℕ, f^[i] x = f^[j] z := by
  obtain ⟨i,j,hij⟩ := h
  obtain ⟨a,b,hab⟩ := h'
  refine ⟨a+i,j+b,?_⟩
  rw [Function.iterate_add_apply, hij, ← Function.iterate_add_apply, Nat.add_comm a j,
    Function.iterate_add_apply, hab, Function.iterate_add_apply]

lemma chain (P u v : ℕ)
    (step : ∀ t, u ≤ t → t+9 ≤ v → t%9 = 0 →
      ∃ i j : ℕ, f^[i] (P+t) = f^[j] (P+(t+9)))
    (x y : ℕ) (hx : u ≤ x) (hxy : x ≤ y) (hy : y ≤ v) (hx9 : x%9 = 0)
    (hy9 : y%9 = 0) : ∃ i j : ℕ, f^[i] (P+x) = f^[j] (P+y) := by
  induction y using Nat.strong_induction_on with
  | h y ih =>
    by_cases h : x = y
    · exact ⟨0,0,by rw [h]⟩
    have h' := ih (y-9) (by omega) (by omega) (by omega) (by omega)
    have he := step (y-9) (by omega) (by omega) (by omega)
    rw [Nat.sub_add_cancel (by omega : 9 ≤ y)] at he
    exact join_paths h' he

lemma large (d : ℕ) (h : 2 ≤ d) : d+2 ≤ 10^d := by
  induction d, h using Nat.le_induction with
  | base => decide
  | succ d h ih => rw [pow_succ]; omega

theorem main : H1 → H2 → OMA.R_mo_385747_R1.H1 := by
  intro sparse pack n hn h3
  have hn1 : 1 < n := lt_of_le_of_lt (one_le_pow₀ (by decide : (1 : ℕ) ≤ 10)) hn
  clear hn
  obtain ⟨d,hd,E,he,hedge⟩ := sparse (n+2)
  let N := 10^d
  let P := 10^N
  let g := fun t : ℕ => t + 1 + (Nat.digits 10 t).sum
  have hg (x : ℕ) : g x = x + 1 + (Nat.digits 10 x).sum := rfl
  obtain ⟨u,hu,hv,huE⟩ := pack (10*N) N (60*(d+2)) E he
  have hv' : u + 60*(d+2) ≤ 11*N := by omega
  have hN : d+2 ≤ N := large d (by omega)
  have hp : 11*N < P := by
    have hh : 10^(d+2) ≤ P := Nat.pow_le_pow_right (by decide : 0 < 10) hN
    rw [pow_add] at hh
    change N * 100 ≤ P at hh
    omega
  have step (t : ℕ) (ht : u ≤ t) (ht' : t+9 ≤ u+60*(d+2)) (ht9 : t%9 = 0) :
      ∃ i j : ℕ, f^[i] (P+t) = f^[j] (P+(t+9)) := by
    obtain ⟨i,j,hij,hi⟩ := hedge t (hu.trans ht) (ht'.trans hv') ht9 (huE t ht (by omega))
    change g^[i] t = g^[j] (t+9) at hij
    change g^[i] t < P at hi
    have hj : g^[j] (t+9) < P := hij ▸ hi
    refine ⟨i,j,?_⟩
    exact (shift N t i g hg hi).trans ((congrArg (P + ·) hij).trans
      (shift N (t+9) j g hg hj).symm)
  obtain ⟨x,hx,hx',hx9,i,hi⟩ := enter d n u (by omega) h3 hu hv' hp (by change n ≤ P; omega)
  obtain ⟨y,hy,hy',hy9,j,hj⟩ := enter d 1 u (by decide) (by decide) hu hv' hp
    (by change 1 ≤ P; omega)
  have hh : ∃ a b : ℕ, f^[a] (P+x) = f^[b] (P+y) := by
    rcases le_total x y with h | h
    · exact chain _ _ _ step _ _ hx h hy' hx9 hy9
    · obtain ⟨a,b,hab⟩ := chain _ _ _ step _ _ hy h hx' hy9 hx9
      exact ⟨b,a,hab.symm⟩
  obtain ⟨a,b,hab⟩ := hh
  refine ⟨1,by decide,hn1,a+i,b+j,?_⟩
  rw [Function.iterate_add_apply, Function.iterate_add_apply, hi, hj]
  exact hab

end OMA.R_mo_385747_R1_H1_R1
