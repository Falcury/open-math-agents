import OMAReductions.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1
import Mathlib

/-! # Iterated factorial splits and the sharp binary upper cutoff -/

-- Reduction Erdos400.erdos_400.parts.ii.R1.H2.R1.H2.R1.H2.R1
-- Credit: @Falcury
-- The upper argument is based on Eric Li, arXiv:2606.23661, Lemma 3.2 and
-- Theorem 1.2. We sum the column inequalities only up to floor(log₂ n),
-- comparing to an auxiliary excess no larger than n.

open Filter Finset
open scoped Classical

namespace OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1_H2_R1

lemma column {k D : ℕ} (a : Fin k → ℕ) (hk : 0 < k) (hD : 0 < D) :
    (∑ i, a i) / D ≤ (∑ i, a i / D) + (k-1) := by
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hD, Nat.succ_eq_add_one, Nat.add_assoc, Nat.sub_add_cancel hk, add_mul, Finset.sum_mul]
  have h : (∑ i, a i) < ∑ i, (a i / D * D + D) := by
    have : NeZero k := ⟨hk.ne'⟩
    apply Finset.sum_lt_sum_of_nonempty univ_nonempty
    intro i _
    have ht := Nat.mod_add_div (a i) D
    rw [mul_comm D] at ht
    have := Nat.mod_lt (a i) hD
    omega
  simpa [sum_add_distrib] using h

lemma two_count {u L : ℕ} (h : Nat.log 2 u ≤ L) :
    u - (Nat.digits 2 u).sum = ∑ j ∈ Ico 1 (L+1), u / 2^j := by
  rw [← Nat.sub_one_mul_factorization_factorial Nat.prime_two,
    Nat.factorization_factorial Nat.prime_two (Nat.lt_succ_of_le h)]
  simp

lemma capacity {k n v : ℕ} (a : Fin k → ℕ) (hk : 0 < k) (ha : ∀ i, a i ≤ n)
    (hd : (∑ i, (a i - (Nat.digits 2 (a i)).sum)) ≤ n - (Nat.digits 2 n).sum)
    (hv : v ≤ n) (hs : n + v ≤ ∑ i, a i) :
    v - (Nat.digits 2 v).sum ≤ Nat.log 2 n * (k-1) := by
  let L := Nat.log 2 n
  let J := Ico 1 (L+1)
  have he (i : Fin k) : a i - (Nat.digits 2 (a i)).sum = ∑ j ∈ J, a i / 2^j :=
    two_count (Nat.log_mono_right (ha i))
  simp_rw [he] at hd
  rw [sum_comm, two_count (le_refl (Nat.log 2 n))] at hd
  have hh : ∑ j ∈ J, (n / 2^j + v / 2^j) ≤
      ∑ j ∈ J, ((∑ i, a i / 2^j) + (k-1)) := by
    apply sum_le_sum
    intro j _
    exact Nat.div_add_div_le_add_div.trans ((Nat.div_le_div_right hs).trans
      (column a hk (pow_pos (by decide : 0 < 2) j)))
  rw [sum_add_distrib, sum_add_distrib, sum_const, smul_eq_mul] at hh
  have hj : J.card = Nat.log 2 n := by simp [J, L]
  rw [hj] at hh
  rw [two_count (Nat.log_mono_right (b := 2) hv)]
  change (∑ j ∈ J, n / 2^j) + (∑ j ∈ J, v / 2^j) ≤ _ at hh
  apply Nat.le_of_add_le_add_left (a := ∑ j ∈ J, n / 2^j)
  exact hh.trans (Nat.add_le_add_right hd _)

lemma sq_pow {j : ℕ} (hj : 4 ≤ j) : j*j ≤ 2^j := by
  induction j, hj using Nat.le_induction with
  | base => decide
  | succ j hj ih =>
    rw [pow_succ]
    nlinarith

-- Credit: @jonas-klesen, binary digit estimate from the merged upper bound
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/31dcb624fe0798da7a8dce98871e7a88fb3ad97a/proofs/Erdos400.erdos_400.variants.upper_bound.lean
lemma small_weight {v j : ℕ} (hv : v < 2^j) :
    (Nat.digits 2 v).sum ≤ j := by
  rcases Nat.eq_zero_or_pos v with rfl | h
  · simp
  have hw : (Nat.digits 2 v).sum ≤ (Nat.digits 2 v).length • 1 :=
    List.sum_le_card_nsmul _ _ (fun d hd => by
      have := Nat.digits_lt_base (by decide : 1 < 2) hd
      omega)
  rw [Nat.length_digits 2 v (by decide) h.ne', smul_eq_mul, mul_one] at hw
  exact hw.trans (Nat.log_lt_of_lt_pow h.ne' hv)

lemma window {L k q : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hL : (4*(q*k) + 8)*q ≤ L) :
    let D := L / q
    let v := L*(k-1) + D
    v ≤ 2^L ∧ (Nat.digits 2 v).sum < D := by
  intro D v
  have hd : 4*(q*k)+8 ≤ D := (Nat.le_div_iff_mul_le hq).mpr hL
  have hd' : D ≤ L := Nat.div_le_self _ _
  have lt : L < (D+1)*q := (Nat.div_lt_iff_lt_mul hq).mp (Nat.lt_succ_self _)
  have he : v ≤ L*k := by
    have : L*(k-1) + L = L*k := by rw [← Nat.mul_succ, Nat.succ_eq_add_one, Nat.sub_add_cancel hk]
    unfold v
    omega
  have hlt : v < 2^(D-1) := by
    calc
      v < (D+1)*q*k := he.trans_lt (Nat.mul_lt_mul_of_pos_right lt hk)
      _ ≤ (D-1)*(D-1) := by
        rw [mul_assoc (D+1)]
        have hh : D = (D-1)+1 := by omega
        nlinarith [Nat.mul_le_mul_right (D+1) hd]
      _ ≤ 2^(D-1) := sq_pow (by omega)
  exact ⟨hlt.le.trans (Nat.pow_le_pow_right (by decide) (by omega)),
    (small_weight hlt).trans_lt (by omega)⟩

lemma upper_grid {k q n : ℕ} (hk : 0 < k) (hq : 0 < q)
    (hn : 2 ≤ n) (hl : (4*(q*k)+8)*q ≤ Nat.log 2 n)
    (a : Fin k → ℕ) (ha : ∀ i, a i ≤ n)
    (hd : (∑ i, (a i - (Nat.digits 2 (a i)).sum)) ≤ n - (Nat.digits 2 n).sum) :
    ¬ n ^ ((k-1)*q+1) ≤ 2 ^ (q * ((∑ i, a i) - n)) := by
  intro hit
  let L := Nat.log 2 n
  let v := L*(k-1) + L/q
  have low : 2^L ≤ n := Nat.pow_log_le_self _ (by omega)
  have hpow := (Nat.pow_le_pow_left low ((k-1)*q+1)).trans hit
  rw [← pow_mul] at hpow
  have hx := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow
  have ve : v ≤ (∑ i, a i) - n := by
    apply Nat.le_of_mul_le_mul_left _ hq
    unfold v
    nlinarith [Nat.mul_div_le L q]
  obtain ⟨hv,hw⟩ := window hk hq hl
  have vp : 0 < v := by
    have : 0 < L/q := Nat.lt_of_le_of_lt (Nat.zero_le _) hw
    unfold v
    omega
  have hc := capacity a hk ha hd (hv.trans low) (by change n+v ≤ _; omega)
  change v - (Nat.digits 2 v).sum ≤ L*(k-1) at hc
  change (Nat.digits 2 v).sum < L/q at hw
  unfold v at *
  omega

/-- Most inputs admit a binary split with nearly one full binary logarithm
of excess. The two-factor problem only, at a common scale for the block. -/
def H1 : Prop :=
  ∀ r M : ℕ, 1 ≤ r → 1 ≤ M → ∀ᶠ x : ℕ in atTop,
    let d := (Nat.log 2 x + 1) - (Nat.log 2 x + 1) / r
    let edge (n b : ℕ) := 2 ≤ b ∧ b ≤ n ∧ ∃ a : ℕ, a ≤ n ∧ n + d ≤ a + b ∧
      ∀ p : ℕ, p.Prime →
        (a - (Nat.digits p a).sum) + (b - (Nat.digits p b).sum) ≤ n - (Nat.digits p n).sum
    M * ((Icc 2 x).filter (fun n => ¬ ∃ b, edge n b)).card ≤ x

/-- A small set of possible children cannot trap all the choices of many
parents with at least one choice. Neither the number of factors nor an
iterated splitting process occurs in this expansion estimate. -/
def H2 : Prop :=
  ∀ r M : ℕ, 1 ≤ r → 1 ≤ M → ∃ P : ℕ, 1 ≤ P ∧ ∀ᶠ x : ℕ in atTop,
    let d := (Nat.log 2 x + 1) - (Nat.log 2 x + 1) / r
    let edge (n b : ℕ) := 2 ≤ b ∧ b ≤ n ∧ ∃ a : ℕ, a ≤ n ∧ n + d ≤ a + b ∧
      ∀ p : ℕ, p.Prime →
        (a - (Nat.digits p a).sum) + (b - (Nat.digits p b).sum) ≤ n - (Nat.digits p n).sum
    ∀ D : Finset ℕ, D ⊆ Icc 2 x → P * D.card ≤ x →
      M * ((Icc 2 x).filter (fun n =>
        (∃ b, edge n b) ∧ ∀ b, edge n b → b ∈ D)).card ≤ x

lemma iterate (full : H1) (expand : H2) (r : ℕ) (hr : 1 ≤ r) (u : ℕ) :
    ∀ M : ℕ, 1 ≤ M → ∀ᶠ x : ℕ in atTop,
    let d := (Nat.log 2 x + 1) - (Nat.log 2 x + 1) / r
    ∃ D : Finset ℕ, D ⊆ Icc 2 x ∧ M * D.card ≤ x ∧
      ∀ n ∈ Icc 2 x, n ∉ D → ∃ a : Fin (u+1) → ℕ,
        (∀ i, a i ≤ n) ∧ n + u*d ≤ ∑ i, a i ∧
        ∀ p : ℕ, p.Prime →
          (∑ i, (a i - (Nat.digits p (a i)).sum)) ≤ n - (Nat.digits p n).sum := by
  induction u with
  | zero =>
    intro M _
    filter_upwards with x
    intro d
    refine ⟨∅, empty_subset _, by simp, ?_⟩
    intro n _ _
    exact ⟨fun _ => n, fun _ => le_rfl, by simp, by simp⟩
  | succ u ih =>
    intro M hM
    obtain ⟨P,hP,htrap⟩ := expand r (2*M) hr (by omega)
    filter_upwards [ih P hP, full r (2*M) hr (by omega), htrap] with x prev low trap
    intro d
    let edge (n b : ℕ) := 2 ≤ b ∧ b ≤ n ∧ ∃ a : ℕ, a ≤ n ∧ n + d ≤ a + b ∧
      ∀ p : ℕ, p.Prime →
        (a - (Nat.digits p a).sum) + (b - (Nat.digits p b).sum) ≤ n - (Nat.digits p n).sum
    obtain ⟨D,hD,hsize,hgood⟩ := prev
    let U := (Icc 2 x).filter (fun n => ¬ ∃ b, edge n b)
    let V := (Icc 2 x).filter (fun n => (∃ b, edge n b) ∧ ∀ b, edge n b → b ∈ D)
    have hU : 2*M * U.card ≤ x := low
    have hV : 2*M * V.card ≤ x := trap D hD hsize
    refine ⟨U ∪ V, union_subset (filter_subset _ _) (filter_subset _ _), ?_, ?_⟩
    · apply (Nat.mul_le_mul_left M (card_union_le U V)).trans
      nlinarith
    intro n hn hnot
    have hsome : ∃ b, edge n b := by
      by_contra no
      exact hnot (mem_union_left _ (mem_filter.mpr ⟨hn,no⟩))
    have hfree : ∃ b, edge n b ∧ b ∉ D := by
      by_contra! h
      exact hnot (mem_union_right _ (mem_filter.mpr ⟨hn,hsome,h⟩))
    obtain ⟨b,⟨hb,hbn,a,ha,hs,hp⟩,hne⟩ := hfree
    obtain ⟨z,hz,hzsum,hzp⟩ := hgood b (mem_Icc.mpr ⟨hb,hbn.trans (mem_Icc.mp hn).2⟩) hne
    refine ⟨Fin.cons a z, ?_, ?_, ?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using ha
      · simpa using (hz j).trans hbn
    · change b + u*d ≤ ∑ i, z i at hzsum
      rw [Fin.sum_univ_succ, Nat.succ_mul]
      simp only [Fin.cons_zero, Fin.cons_succ]
      omega
    · intro p hprime
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      exact (Nat.add_le_add_left (hzp p hprime) _).trans (hp p hprime)

lemma grid_lower {k n x q : ℕ} (hk : 2 ≤ k) (hq : 1 ≤ q) (hn : n ≤ x)
    (a : Fin k → ℕ)
    (hs : n + (k-1)*((Nat.log 2 x + 1) - (Nat.log 2 x + 1) / ((k-1)*q)) ≤ ∑ i, a i) :
    n ^ ((k-1)*q-1) ≤ 2 ^ (q * ((∑ i, a i) - n)) := by
  let L := Nat.log 2 x + 1
  let r := (k-1)*q
  have hr : 1 ≤ r := Nat.mul_pos (by omega) hq
  have hl : n ≤ 2^L := hn.trans (Nat.lt_pow_succ_log_self (by decide : 1 < 2) x).le
  have hdiv : L*(r-1) ≤ r*(L - L/r) := by
    rw [Nat.mul_sub, Nat.mul_sub, mul_one, mul_comm L r]
    exact Nat.sub_le_sub_left (Nat.mul_div_le L r) _
  apply (Nat.pow_le_pow_left hl (r-1)).trans
  rw [← pow_mul]
  apply Nat.pow_le_pow_right (by decide : 0 < 2)
  apply hdiv.trans
  rw [show r = q*(k-1) from mul_comm _ _, mul_assoc]
  apply Nat.mul_le_mul_left
  dsimp only [L, r] at *
  rw [mul_comm q (k-1)]
  omega

theorem main : H1 → H2 → OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1.H2 := by
  intro full expand k hk
  obtain ⟨u,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  refine ⟨u, ?_⟩
  intro q hq
  let N := 2 ^ ((4*(q*(u+1))+8)*q)
  have hr : 1 ≤ u*q := Nat.mul_pos (by omega) hq
  filter_upwards [iterate full expand (u*q) hr u (2*q) (by omega),
    eventually_ge_atTop (2*q*N)] with x splits hx
  intro hit
  obtain ⟨D,_,size,good⟩ := splits
  refine ⟨u*q-1, by omega, ?_⟩
  have small : ((Icc 2 x).filter (fun n => ¬ (hit n (u*q-1) ∧ ¬ hit n (u*q-1+2))))
      ⊆ D ∪ range N := by
    intro n h
    obtain ⟨hn,hbad⟩ := mem_filter.mp h
    obtain ⟨lo,hi⟩ := mem_Icc.mp hn
    by_contra miss
    have nd : n ∉ D := fun h => miss (mem_union_left _ h)
    have large : N ≤ n := le_of_not_gt (fun h => miss (mem_union_right _ (mem_range.mpr h)))
    obtain ⟨a,ha,hs,hp⟩ := good n hn nd
    apply hbad
    constructor
    · exact ⟨a,ha,fun p h _ => hp p h, grid_lower hk hq hi a hs⟩
    · rintro ⟨b,hb,hp',hpow⟩
      have hl := Nat.le_log_of_pow_le (by decide : 1 < 2) large
      apply upper_grid (k := u+1) (by omega) hq lo hl b hb (hp' 2 Nat.prime_two lo)
      rwa [show (u+1-1)*q+1 = u*q-1+2 by rw [Nat.add_sub_cancel]; omega]
  apply (Nat.mul_le_mul_left q ((card_le_card small).trans (card_union_le _ _))).trans
  rw [card_range]
  nlinarith

end OMA.R_Erdos400_erdos_400_parts_ii_R1_H2_R1_H2_R1_H2_R1
