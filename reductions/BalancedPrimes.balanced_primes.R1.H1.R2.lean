import OMAReductions.R_BalancedPrimes_balanced_primes_R1
import Mathlib

-- Reduction BalancedPrimes.balanced_primes.R1.H1.R2
-- Credit: @Falcury

/-!
For k = 270 r start with the residue 47 modulo 30030, which also
forces all unwanted neighbors to be composite. First prove a lower
bound at sifting level 2^r, of order 2^k/k³. The Brun-Hooley argument
below uses translated shifts, a dyadic central binomial estimate, and
at most one residue per quotient by three in each block of primes.
The remaining questions concern survival to the cube-root threshold
and the three moments of Liouville signs on the survivors.
-/

namespace OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2

open Finset Filter
namespace BalancedSieve

-- Credit: @LordMike for the Brun-Hooley sieve in Erdos675.erdos_675.variants.brun.R1.H1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/Erdos675.erdos_675.variants.brun.R1.H1.lean
-- Adapted here to allow translated intervals of shifts, needed for dyadic windows.
set_option maxHeartbeats 0 in
lemma adm_card_lt :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W),
    ∀ b ∈ W, A.card < b := by
  intro Adm A N M W hadm b hb

  have h1 : A.card ≤ N := by
    obtain ⟨t,ht⟩ := hadm.1
    have := Finset.card_le_card ht
    rw [Nat.card_Icc] at this
    omega
  have h2 := (hadm.2.2 b hb).1
  omega

set_option maxHeartbeats 0 in
lemma adm_mono :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  ∀ (A : Finset ℕ) (N M : ℕ) (W S : Finset ℕ) (_hadm : Adm A N M W) (_hS : S ⊆ W),
    Adm A N M S := by
  intro Adm A N M W S hadm hS
  exact ⟨hadm.1, ⟨Set.Pairwise.mono (Finset.coe_subset.mpr hS) hadm.2.1.1,
    fun p hp => hadm.2.1.2 p (hS hp)⟩, fun b hb => hadm.2.2 b (hS hb)⟩

set_option maxHeartbeats 0 in
lemma hit_mod (b a M k : ℕ) : b ∣ a + M * (k % b) ↔ b ∣ a + M * k :=
  Nat.ModEq.dvd_iff (((Nat.mod_modEq k b).mul_left M).add_left a) dvd_rfl

set_option maxHeartbeats 0 in
lemma hit_mod_of_dvd (b d a M k : ℕ) (hbd : b ∣ d) :
    b ∣ a + M * (k % d) ↔ b ∣ a + M * k :=
  Nat.ModEq.dvd_iff ((((Nat.mod_modEq k d).of_dvd hbd).mul_left M).add_left a) dvd_rfl

set_option maxHeartbeats 0 in
lemma hit_unique (A : Finset ℕ) (N M b k a a' : ℕ) (hA : (∃ t : ℕ, A ⊆ Icc (t+1) (t+N))) (hb : N < b)
    (ha : a ∈ A) (ha' : a' ∈ A) (h : b ∣ a + M * k) (h' : b ∣ a' + M * k) : a = a' := by
  obtain ⟨t,hA⟩ := hA
  have hA1 := Finset.mem_Icc.mp (hA ha)
  have hA2 := Finset.mem_Icc.mp (hA ha')
  rcases le_total a a' with hle | hle
  · have key : b ∣ a' + M * k - (a + M * k) := Nat.dvd_sub h' h
    have e : a' + M * k - (a + M * k) = a' - a := by omega
    rw [e] at key
    have := Nat.eq_zero_of_dvd_of_lt key (by omega)
    omega
  · have key : b ∣ a + M * k - (a' + M * k) := Nat.dvd_sub h h'
    have e : a + M * k - (a' + M * k) = a - a' := by omega
    rw [e] at key
    have := Nat.eq_zero_of_dvd_of_lt key (by omega)
    omega

set_option maxHeartbeats 0 in
lemma hit_exists (M b a : ℕ) (hb : 0 < b) (hc : Nat.Coprime M b) :
    ∃ r, r < b ∧ b ∣ a + M * r := by
  have : NeZero b := ⟨hb.ne'⟩
  refine ⟨(-(a : ZMod b) * ((ZMod.unitOfCoprime M hc)⁻¹ : (ZMod b)ˣ)).val, ZMod.val_lt _, ?_⟩
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [ZMod.natCast_zmod_val, ← ZMod.coe_unitOfCoprime M hc, mul_comm (-(a : ZMod b)) _,
    Units.mul_inv_cancel_left]
  exact add_neg_cancel _

set_option maxHeartbeats 0 in
lemma hit_inj (M b a r r' : ℕ) (hc : Nat.Coprime M b) (hr : r < b) (hr' : r' < b)
    (h : b ∣ a + M * r) (h' : b ∣ a + M * r') : r = r' := by
  rcases le_total r r' with hle | hle
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + M * (r + d) = (a + M * r) + M * d := by ring
    rw [e] at h'
    have h2 : b ∣ M * d := (Nat.dvd_add_right h).mp h'
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
    have e : a + M * (r' + d) = (a + M * r') + M * d := by ring
    rw [e] at h
    have h2 : b ∣ M * d := (Nat.dvd_add_right h').mp h
    have h3 : b ∣ d := Nat.Coprime.dvd_of_dvd_mul_left hc.symm h2
    have := Nat.eq_zero_of_dvd_of_lt h3 (by omega)
    omega

set_option maxHeartbeats 0 in
lemma res_card (A : Finset ℕ) (N M b : ℕ) (hA : (∃ t : ℕ, A ⊆ Icc (t+1) (t+N))) (hb : N < b)
    (hc : Nat.Coprime M b) :
    ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r)).card = A.card := by
  choose f hf using fun a => hit_exists M b a (by omega) hc
  have himg : (range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r) = A.image f := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hr, a, ha, hdvd⟩
      exact ⟨a, ha, (hit_inj M b a r (f a) hc hr (hf a).1 hdvd (hf a).2).symm⟩
    · rintro ⟨a, ha, rfl⟩
      exact ⟨(hf a).1, a, ha, (hf a).2⟩
  rw [himg, Finset.card_image_of_injOn]
  intro a ha a' ha' heq
  have h1 := (hf a).2
  rw [heq] at h1
  exact hit_unique A N M b (f a') a a' hA hb ha ha' h1 (hf a').2

set_option maxHeartbeats 0 in
lemma crt_card (m n : ℕ) (h : Nat.Coprime m n) (hm : 0 < m) (hn : 0 < n) (P Q : ℕ → Prop)
    [DecidablePred P] [DecidablePred Q] :
    ((range (m * n)).filter (fun k => P (k % m) ∧ Q (k % n))).card =
      ((range m).filter P).card * ((range n).filter Q).card := by
  rw [← Finset.card_product]
  apply Finset.card_bij (fun k _ => (k % m, k % n))
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range]
    exact ⟨⟨Nat.mod_lt _ hm, hk.2.1⟩, Nat.mod_lt _ hn, hk.2.2⟩
  · intro k hk k' hk' heq
    simp only [Finset.mem_filter, Finset.mem_range] at hk hk'
    simp only [Prod.mk.injEq] at heq
    have h1 : k ≡ k' [MOD m] := heq.1
    have h2 : k ≡ k' [MOD n] := heq.2
    have h3 : k ≡ k' [MOD m * n] := (Nat.modEq_and_modEq_iff_modEq_mul h).mp ⟨h1, h2⟩
    unfold Nat.ModEq at h3
    rwa [Nat.mod_eq_of_lt hk.1, Nat.mod_eq_of_lt hk'.1] at h3
  · rintro ⟨r, s⟩ hrs
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_range] at hrs
    obtain ⟨⟨hrm, hPr⟩, hsn, hQs⟩ := hrs
    have hex : ∃ c, c < m * n ∧ c % m = r ∧ c % n = s := by
      refine ⟨(Nat.chineseRemainder h r s).1, Nat.chineseRemainder_lt_mul h r s hm.ne' hn.ne', ?_, ?_⟩
      · have := (Nat.chineseRemainder h r s).2.1
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hrm)
      · have := (Nat.chineseRemainder h r s).2.2
        unfold Nat.ModEq at this
        exact this.trans (Nat.mod_eq_of_lt hsn)
    obtain ⟨c, hlt, hcm, hcn⟩ := hex
    exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, by rw [hcm, hcn]; exact ⟨hPr, hQs⟩⟩,
      by simp [hcm, hcn]⟩

set_option maxHeartbeats 0 in
lemma period_card :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W)
    (S : Finset ℕ) (_hS : S ⊆ W),
    ((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k)).card =
      A.card ^ S.card := by
  intro Adm A N M W hadm S hS
  revert hS
  induction S using Finset.induction_on with
  | empty => intro _; simp
  | @insert b S hbS ih =>
    intro hS
    have hbW : b ∈ W := hS (Finset.mem_insert_self b S)
    have hSW : S ⊆ W := fun x hx => hS (Finset.mem_insert_of_mem hx)
    have ih' := ih hSW
    have hbN := (hadm.2.2 b hbW).1
    have hc : Nat.Coprime M b := (hadm.2.2 b hbW).2
    have hbpos : 0 < b := by omega
    have hSpos : 0 < ∏ x ∈ S, x := Finset.prod_pos (fun x hx => by
      have := (hadm.2.2 x (hSW hx)).1
      omega)
    have hcop : Nat.Coprime b (∏ x ∈ S, x) := by
      apply Nat.Coprime.prod_right
      intro x hx
      apply hadm.2.1.1 (Finset.mem_coe.mpr hbW) (Finset.mem_coe.mpr (hSW hx))
      rintro rfl
      exact hbS hx
    have hfilt : (range (b * ∏ x ∈ S, x)).filter (fun k => ∀ y ∈ insert b S, ∃ a ∈ A, y ∣ a + M * k) =
        (range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + M * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x))) := by
      apply Finset.filter_congr
      intro k _
      have hb' : (∃ a ∈ A, b ∣ a + M * k) ↔ (∃ a ∈ A, b ∣ a + M * (k % b)) := by
        simp only [hit_mod]
      have hS' : (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * k) ↔
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x)) := by
        constructor
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mpr hd⟩
        · intro h y hy
          obtain ⟨a, ha, hd⟩ := h y hy
          have hdv : y ∣ ∏ x ∈ S, x := Finset.dvd_prod_of_mem (fun c => c) hy
          exact ⟨a, ha, (hit_mod_of_dvd y _ a M k hdv).mp hd⟩
      simp only [Finset.forall_mem_insert]
      exact and_congr hb' hS'
    have hcrt : ((range (b * ∏ x ∈ S, x)).filter (fun k => (∃ a ∈ A, b ∣ a + M * (k % b)) ∧
          (∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * (k % ∏ x ∈ S, x)))).card =
        ((range b).filter (fun r => ∃ a ∈ A, b ∣ a + M * r)).card *
          ((range (∏ x ∈ S, x)).filter (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * r)).card :=
      crt_card b (∏ x ∈ S, x) hcop hbpos hSpos (fun r => ∃ a ∈ A, b ∣ a + M * r)
        (fun r => ∀ y ∈ S, ∃ a ∈ A, y ∣ a + M * r)
    rw [Finset.prod_insert hbS, Finset.card_insert_of_notMem hbS, pow_succ', hfilt, hcrt,
      res_card A N M b hadm.1 hbN hc, ih']

set_option maxHeartbeats 0 in
lemma periodic_count_mul_aux1 (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s : ℕ) :
    ((Ico s (s + d)).filter P).card = ((range d).filter P).card := by
  have hP : Function.Periodic P d := fun k => propext (hper k)
  rw [Nat.filter_Ico_card_eq_of_periodic s d P hP, Nat.count_eq_card_filter_range]

set_option maxHeartbeats 0 in
lemma periodic_count_mul (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (q : ℕ) :
    ((Ico 1 (1 + q * d)).filter P).card = q * ((range d).filter P).card := by
  induction q with
  | zero => simp
  | succ q ih =>
    have e : 1 + (q + 1) * d = (1 + q * d) + d := by ring
    have hle1 : 1 ≤ 1 + q * d := Nat.le_add_right 1 _
    have hle2 : 1 + q * d ≤ 1 + q * d + d := Nat.le_add_right _ _
    rw [e, ← Finset.Ico_union_Ico_eq_Ico hle1 hle2, Finset.filter_union,
      Finset.card_union_of_disjoint
        (Finset.disjoint_filter_filter (Finset.Ico_disjoint_Ico_consecutive _ _ _)),
      ih, periodic_count_mul_aux1 P d hper (1 + q * d)]
    ring

set_option maxHeartbeats 0 in
lemma periodic_window (P : ℕ → Prop) [DecidablePred P] (d : ℕ)
    (hper : ∀ k, P (k + d) ↔ P k) (s r : ℕ) (hr : r ≤ d) :
    ((Ico s (s + r)).filter P).card ≤ ((range d).filter P).card := by
  rw [← periodic_count_mul_aux1 P d hper s]
  exact Finset.card_le_card
    (Finset.filter_subset_filter _ (Finset.Ico_subset_Ico_right (by omega)))

set_option maxHeartbeats 0 in
lemma periodic_count_nat (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    x / d * ((range d).filter P).card ≤ ((Icc 1 x).filter P).card ∧
      ((Icc 1 x).filter P).card ≤
        x / d * ((range d).filter P).card + ((range d).filter P).card := by
  have hI : Icc 1 x = Ico 1 (1 + x / d * d) ∪ Ico (1 + x / d * d) (1 + x / d * d + x % d) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ico]
    have h := Nat.div_add_mod' x d
    omega
  have hsplit : (Icc 1 x).filter P = (Ico 1 (1 + x / d * d)).filter P ∪
      (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P := by
    rw [hI, Finset.filter_union]
  have hA := periodic_count_mul P d hper (x / d)
  have hB := periodic_window P d hper (1 + x / d * d) (x % d) (Nat.mod_lt x hd).le
  have hU := Finset.card_union_le ((Ico 1 (1 + x / d * d)).filter P)
    ((Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P)
  have hL := Finset.card_le_card (Finset.subset_union_left
    (s₁ := (Ico 1 (1 + x / d * d)).filter P)
    (s₂ := (Ico (1 + x / d * d) (1 + x / d * d + x % d)).filter P))
  rw [← hsplit] at hU hL
  constructor <;> omega

set_option maxHeartbeats 0 in
lemma periodic_count (P : ℕ → Prop) [DecidablePred P] (d : ℕ) (hd : 0 < d)
    (hper : ∀ k, P (k + d) ↔ P k) (x : ℕ) :
    |(((Icc 1 x).filter P).card : ℝ) - x * ((((range d).filter P).card : ℝ) / d)| ≤
      (((range d).filter P).card : ℝ) := by
  obtain ⟨h1, h2⟩ := periodic_count_nat P d hd hper x
  have hdR : (0 : ℝ) < d := by exact_mod_cast hd
  have hdne : (d : ℝ) ≠ 0 := hdR.ne'
  have hq := Nat.div_add_mod' x d
  have hr := Nat.mod_lt x hd
  have h1R : ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) ≤
      (((Icc 1 x).filter P).card : ℝ) := by
    exact_mod_cast h1
  have h2R : (((Icc 1 x).filter P).card : ℝ) ≤
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) + (((range d).filter P).card : ℝ) := by
    exact_mod_cast h2
  have hxR : (x : ℝ) = ((x / d : ℕ) : ℝ) * d + ((x % d : ℕ) : ℝ) := by
    exact_mod_cast hq.symm
  have hcd : (((range d).filter P).card : ℝ) ≤ d := by
    have := Finset.card_filter_le (range d) P
    rw [Finset.card_range] at this
    exact_mod_cast this
  have hrd : ((x % d : ℕ) : ℝ) ≤ d := by exact_mod_cast hr.le
  have hr0 : (0 : ℝ) ≤ ((x % d : ℕ) : ℝ) := Nat.cast_nonneg _
  have hcdiv0 : (0 : ℝ) ≤ (((range d).filter P).card : ℝ) / d :=
    div_nonneg (Nat.cast_nonneg _) hdR.le
  have hE : (d : ℝ) * ((((range d).filter P).card : ℝ) / d) = (((range d).filter P).card : ℝ) := by
    field_simp
  have he0 : 0 ≤ ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) :=
    mul_nonneg hr0 hcdiv0
  have he1 : ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) ≤
      (((range d).filter P).card : ℝ) := by
    have := mul_le_mul_of_nonneg_right hrd hcdiv0
    linarith
  have hkey : (x : ℝ) * ((((range d).filter P).card : ℝ) / d) =
      ((x / d : ℕ) : ℝ) * (((range d).filter P).card : ℝ) +
        ((x % d : ℕ) : ℝ) * ((((range d).filter P).card : ℝ) / d) := by
    rw [hxR]
    linear_combination ((x / d : ℕ) : ℝ) * hE
  rw [abs_le]
  constructor <;> linarith

set_option maxHeartbeats 0 in
lemma cnt_bound :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W)
    (S : Finset ℕ) (_hS : S ⊆ W) (x : ℕ),
    |∑ k ∈ Icc 1 x, ind A M S k - x * ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ))| ≤
      (A.card : ℝ) ^ S.card := by
  intro Adm ind A N M W hadm S hS x
  have hdpos : 0 < ∏ b ∈ S, b := Finset.prod_pos (fun b hb => by
    have := (hadm.2.2 b (hS hb)).1
    omega)
  have key : ∀ k, ∀ b ∈ S, ∀ a, b ∣ a + M * (k + ∏ c ∈ S, c) ↔ b ∣ a + M * k := by
    intro k b hb a
    have hbd : b ∣ ∏ c ∈ S, c := Finset.dvd_prod_of_mem (fun c => c) hb
    have h := hit_mod_of_dvd b (∏ c ∈ S, c) a M (k + ∏ c ∈ S, c) hbd
    rw [Nat.add_mod_right, hit_mod_of_dvd b (∏ c ∈ S, c) a M k hbd] at h
    exact h.symm
  have hper : ∀ k, (∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * (k + ∏ c ∈ S, c)) ↔
      (∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k) := by
    intro k
    constructor
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mp hd⟩
    · intro h b hb
      obtain ⟨a, ha, hd⟩ := h b hb
      exact ⟨a, ha, (key k b hb a).mpr hd⟩
  have hpc := periodic_count (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k) (∏ c ∈ S, c) hdpos hper x
  have hcard : ((((range (∏ b ∈ S, b)).filter (fun k => ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k)).card : ℕ) : ℝ) =
      (A.card : ℝ) ^ S.card := by
    rw [period_card A N M W hadm S hS]
    push_cast
    ring
  have hprod : ∏ b ∈ S, ((A.card : ℝ) / (b : ℝ)) =
      (A.card : ℝ) ^ S.card / ((∏ b ∈ S, b : ℕ) : ℝ) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Nat.cast_prod]
  simp only [ind, Finset.sum_boole]
  rw [hprod]
  rw [hcard] at hpc
  exact hpc

/- ## Block P: sums of products of block weights -/

set_option maxHeartbeats 0 in
lemma ind_union :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  ∀ (A : Finset ℕ) (M : ℕ) (R S : Finset ℕ) (k : ℕ),
    ind A M (R ∪ S) k = ind A M R k * ind A M S k := by
  intro ind A M R S k
  simp only [ind, Finset.forall_mem_union]
  split_ifs <;> simp_all

set_option maxHeartbeats 0 in
lemma block_lhs :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  ∀ (A : Finset ℕ) (M : ℕ) (R P : Finset ℕ) (c : ℕ → ℝ) (F : ℕ → ℝ) (x : ℕ),
    ∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * ∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k := by
  intro ind phi A M R P c F x
  have ind_union : ∀ (A : Finset ℕ) (M : ℕ) (R S : Finset ℕ) (k : ℕ),
    ind A M (R ∪ S) k = ind A M R k * ind A M S k := ind_union
  have h : ∀ k, ind A M R k * (F k * phi A M P c k) =
      ∑ S ∈ P.powerset, c S.card * (ind A M (R ∪ S) k * F k) := by
    intro k
    simp only [phi, Finset.mul_sum, ind_union]
    refine Finset.sum_congr rfl (fun S _ => ?_)
    ring
  simp only [h, Finset.mul_sum]
  exact Finset.sum_comm

set_option maxHeartbeats 0 in
lemma block_rhs :
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  ∀ (g : ℝ) (R P : Finset ℕ) (_hRP : Disjoint R P) (c : ℕ → ℝ) (δ X : ℝ),
    X * (∏ b ∈ R, (g / (b : ℝ))) * (δ * dens g P c) =
      ∑ S ∈ P.powerset, c S.card * (X * (∏ b ∈ R ∪ S, (g / (b : ℝ))) * δ) := by
  intro dens g R P hRP c δ X
  simp only [dens, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.prod_union (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP)]
  ring

set_option maxHeartbeats 0 in
lemma block_err :
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  ∀ (g : ℝ) (R P : Finset ℕ) (_hRP : Disjoint R P) (c : ℕ → ℝ) (E : ℝ),
    ∑ S ∈ P.powerset, |c S.card| * (g ^ (R ∪ S).card * E) = g ^ R.card * (E * mass g P c) := by
  intro mass g R P hRP c E
  simp only [mass, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun S hS => ?_)
  rw [Finset.card_union_of_disjoint (Finset.disjoint_of_subset_right (Finset.mem_powerset.mp hS) hRP),
    pow_add]
  ring

set_option maxHeartbeats 0 in
lemma block_step :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  ∀ (A : Finset ℕ) (M : ℕ) (R P : Finset ℕ) (_hRP : Disjoint R P) (c : ℕ → ℝ)
    (F : ℕ → ℝ) (δ E : ℝ) (x : ℕ)
    (_h : ∀ S, S ⊆ P → |∑ k ∈ Icc 1 x, ind A M (R ∪ S) k * F k
        - x * (∏ b ∈ R ∪ S, ((A.card : ℝ) / (b : ℝ))) * δ| ≤ (A.card : ℝ) ^ (R ∪ S).card * E),
    |∑ k ∈ Icc 1 x, ind A M R k * (F k * phi A M P c k)
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * (δ * dens A.card P c)| ≤
      (A.card : ℝ) ^ R.card * (E * mass A.card P c) := by
  intro ind phi dens mass A M R P hRP c F δ E x h
  rw [block_lhs, block_rhs _ _ _ hRP, ← block_err _ _ _ hRP, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun S hS => ?_)
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (h S (Finset.mem_powerset.mp hS)) (abs_nonneg _)

set_option maxHeartbeats 0 in
lemma prod_main :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (_hPW : ∀ j, P j ⊆ W) (_hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) (R : Finset ℕ) (_hR : R ⊆ W) (_hRP : ∀ j, j < n → Disjoint R (P j)),
    |∑ k ∈ Icc 1 x, ind A M R k * ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := by
  intro Adm ind phi dens mass A N M W hadm P hPW hdisj c x n R hR hRP
  induction n generalizing R with
  | zero =>
    simp only [Finset.prod_range_zero, mul_one]
    exact cnt_bound A N M W hadm R hR x
  | succ n ih =>
    simp only [Finset.prod_range_succ]
    exact block_step A M R (P n) (hRP n (Nat.lt_succ_self n)) (c n)
      (fun k => ∏ j ∈ range n, phi A M (P j) (c j) k)
      (∏ j ∈ range n, dens A.card (P j) (c j)) (∏ j ∈ range n, mass A.card (P j) (c j)) x
      (fun S hS => ih (R ∪ S) (Finset.union_subset hR (hS.trans (hPW n)))
        (fun j hj => Finset.disjoint_union_left.mpr
          ⟨hRP j (by omega), Finset.disjoint_of_subset_left hS (hdisj n j (by omega))⟩))

set_option maxHeartbeats 0 in
lemma sum_prod_phi :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (_hPW : ∀ j, P j ⊆ W) (_hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ),
    |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      ∏ j ∈ range n, mass A.card (P j) (c j) := by
  intro Adm ind phi dens mass A N M W hadm P hPW hdisj c x n
  have prod_main : ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (hPW : ∀ j, P j ⊆ W) (hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j))
    (c : ℕ → ℕ → ℝ) (x n : ℕ) (R : Finset ℕ) (hR : R ⊆ W) (hRP : ∀ j, j < n → Disjoint R (P j)),
    |∑ k ∈ Icc 1 x, ind A M R k * ∏ j ∈ range n, phi A M (P j) (c j) k
        - x * (∏ b ∈ R, ((A.card : ℝ) / (b : ℝ))) * ∏ j ∈ range n, dens A.card (P j) (c j)| ≤
      (A.card : ℝ) ^ R.card * ∏ j ∈ range n, mass A.card (P j) (c j) := prod_main
  have h := prod_main A N M W hadm P hPW hdisj c x n ∅ (Finset.empty_subset _)
    (fun j _ => Finset.disjoint_empty_left _)
  simpa [ind] using h

/- ## Block B: pointwise Bonferroni and Hooley inequalities -/

set_option maxHeartbeats 0 in
lemma phi_eq_sum :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ),
    phi A M P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).powerset, c S.card := by
  intro ind phi A M P c k
  simp only [phi, ind, mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  congr 1
  ext S
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_iff]
  constructor
  · rintro ⟨h1, h2⟩ x hx
    exact ⟨h1 hx, h2 x hx⟩
  · intro h
    exact ⟨fun x hx => (h hx).1, fun x hx => (h hx).2⟩

set_option maxHeartbeats 0 in
lemma phi_eq_choose :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
    (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card
  let _hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (_hL : nu A M P k ≤ L),
    phi A M P c k = ∑ i ∈ range (L + 1), c i * ((nu A M P k).choose i : ℝ) := by
  intro ind phi nu hi A M P c k L hL
  have phi_eq_sum : ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ),
    phi A M P c k =
      ∑ S ∈ (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).powerset, c S.card := phi_eq_sum
  have hc : (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card = nu A M P k := rfl
  have hsub : Finset.range (nu A M P k + 1) ⊆ Finset.range (L + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [phi_eq_sum, Finset.sum_powerset_apply_card, hc, Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [nsmul_eq_mul, mul_comm]
  · intro i _ hi
    rw [Finset.mem_range, not_lt] at hi
    rw [Nat.choose_eq_zero_of_lt (show nu A M P k < i by omega), zero_smul]

set_option maxHeartbeats 0 in
lemma phiU_eq :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
    (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let _hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ),
    phi A M P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A M P k).choose i : ℝ) := by
  intro ind phi nu cU hi A M P m k
  have phi_eq_choose : ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A M P k ≤ L),
    phi A M P c k = ∑ i ∈ range (L + 1), c i * ((nu A M P k).choose i : ℝ) := phi_eq_choose
  have hL : nu A M P k ≤ nu A M P k + m := Nat.le_add_right _ _
  rw [phi_eq_choose A M P (cU m) k (nu A M P k + m) hL]
  have hsub : Finset.range (m + 1) ⊆ Finset.range (nu A M P k + m + 1) :=
    Finset.range_subset_range.mpr (by omega)
  rw [← Finset.sum_subset hsub]
  · refine Finset.sum_congr rfl (fun i hi => ?_)
    have hi' : i ≤ m := by
      rw [Finset.mem_range] at hi
      omega
    simp only [cU, if_pos hi']
  · intro i _ hi
    have hi' : ¬ i ≤ m := by
      rw [Finset.mem_range, not_lt] at hi
      omega
    simp only [cU, if_neg hi', zero_mul]

set_option maxHeartbeats 0 in
lemma phiE_eq :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
    (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let _hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ),
    phi A M P (cE m) k = ((nu A M P k).choose (m + 1) : ℝ) := by
  intro ind phi nu cE hi A M P m k
  have phi_eq_choose : ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k L : ℕ)
    (hL : nu A M P k ≤ L),
    phi A M P c k = ∑ i ∈ range (L + 1), c i * ((nu A M P k).choose i : ℝ) := phi_eq_choose
  rw [phi_eq_choose A M P (cE m) k (nu A M P k + (m + 1)) (Nat.le_add_right _ _)]
  rw [Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro h
    exfalso
    apply h
    rw [Finset.mem_range]
    omega

set_option maxHeartbeats 0 in
lemma alt_choose_bounds (m n : ℕ) (hm : Even m) :
    (if n = 0 then (1 : ℝ) else 0) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ∧
      ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * (n.choose i : ℝ) ≤
        (if n = 0 then (1 : ℝ) else 0) + (n.choose (m + 1) : ℝ) := by
  rcases n with _ | n
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((0 : ℕ).choose i : ℝ) = 1 := by
      rw [Finset.sum_eq_single 0]
      · simp
      · intro b _ hb
        rw [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hb)]
        simp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos m)) h
    rw [hs]
    simp
  · have hs : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((n + 1).choose i : ℝ) = (n.choose m : ℝ) := by
      have h2 := congrArg (Int.cast : ℤ → ℝ) (Int.alternating_sum_range_choose_eq_choose (n := n) (m := m))
      push_cast at h2
      simpa [hm.neg_one_pow] using h2
    rw [hs, Nat.choose_succ_succ', if_neg (by omega : ¬ (n + 1 = 0))]
    have h0 : (0 : ℝ) ≤ (n.choose m : ℝ) := Nat.cast_nonneg _
    have h1 : (0 : ℝ) ≤ (n.choose (m + 1) : ℝ) := Nat.cast_nonneg _
    push_cast
    constructor <;> linarith

set_option maxHeartbeats 0 in
lemma phiU_bounds :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
    (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ) (_hm : Even m),
    (if nu A M P k = 0 then (1 : ℝ) else 0) ≤ phi A M P (cU m) k ∧
      phi A M P (cU m) k ≤ (if nu A M P k = 0 then (1 : ℝ) else 0) + phi A M P (cE m) k := by
  intro ind phi nu cU cE A M P m k hm
  have phiU_eq : ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ),
    phi A M P (cU m) k = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * ((nu A M P k).choose i : ℝ) := phiU_eq
  have phiE_eq : ∀ (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (m k : ℕ),
    phi A M P (cE m) k = ((nu A M P k).choose (m + 1) : ℝ) := phiE_eq
  rw [phiU_eq, phiE_eq]
  exact alt_choose_bounds m _ hm

set_option maxHeartbeats 0 in
lemma sum_prod_ite_succ (n : ℕ) (e u : ℕ → ℝ) :
    ∑ j ∈ range (n + 1), ∏ i ∈ range (n + 1), (if i = j then e i else u i) =
      (∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i)) * u n
        + (∏ i ∈ range n, u i) * e n := by
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  have h1 : ∀ j ∈ range n, (∏ i ∈ range (n + 1), (if i = j then e i else u i)) =
      (∏ i ∈ range n, (if i = j then e i else u i)) * u n := by
    intro j hj
    have hj' : j < n := Finset.mem_range.mp hj
    rw [Finset.prod_range_succ, if_neg (show ¬ (n = j) by omega)]
  have h2 : ∏ i ∈ range (n + 1), (if i = n then e i else u i) = (∏ i ∈ range n, u i) * e n := by
    rw [Finset.prod_range_succ, if_pos rfl]
    congr 1
    exact Finset.prod_congr rfl (fun i hi => if_neg (show ¬ (i = n) by
      have := Finset.mem_range.mp hi
      omega))
  rw [Finset.sum_range_succ, Finset.sum_congr rfl h1, ← Finset.sum_mul, h2]

set_option maxHeartbeats 0 in
lemma prod_ite_mul (n j : ℕ) (hj : j < n) (e u : ℕ → ℝ) :
    (∏ i ∈ range n, (if i = j then e i else u i)) * u j = e j * ∏ i ∈ range n, u i := by
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  have hmem : j ∈ range n := Finset.mem_range.mpr hj
  have h1 : ∏ i ∈ (range n).erase j, (if i = j then e i else u i) =
      ∏ i ∈ (range n).erase j, u i :=
    Finset.prod_congr rfl (fun i hi => if_neg (Finset.ne_of_mem_erase hi))
  rw [← Finset.mul_prod_erase (range n) (fun i => if i = j then e i else u i) hmem,
    ← Finset.mul_prod_erase (range n) u hmem, h1, if_pos rfl]
  ring

set_option maxHeartbeats 0 in
lemma hooley (n : ℕ) (t u e : ℕ → ℝ) (h0 : ∀ j, 0 ≤ t j) (h1 : ∀ j, t j ≤ u j)
    (h2 : ∀ j, u j ≤ t j + e j) :
    ∏ j ∈ range n, u j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) ≤
      ∏ j ∈ range n, t j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hu : ∀ j, 0 ≤ u j := fun j => le_trans (h0 j) (h1 j)
    have he : ∀ j, 0 ≤ e j := fun j => by linarith [h0 j, h1 j, h2 j]
    have hU : 0 ≤ ∏ i ∈ range n, u i := Finset.prod_nonneg (fun i _ => hu i)
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then e i else u i) :=
      Finset.sum_nonneg (fun j _ => Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact he i
        · exact hu i))
    rw [sum_prod_ite_succ, Finset.prod_range_succ u n, Finset.prod_range_succ t n]
    nlinarith [mul_le_mul_of_nonneg_right ih (h0 n), mul_nonneg hU (sub_nonneg.mpr (h2 n)),
      mul_nonneg hS (sub_nonneg.mpr (h1 n))]

set_option maxHeartbeats 0 in
lemma ind_sift :
  let nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
    (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card
  ∀ (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (_hPW : ∀ j, P j ⊆ W) (_hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j) (k : ℕ),
    (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k then (1 : ℝ) else 0) =
      ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := by
  intro nu A M W P n hPW hcov k
  have hiff : (∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k) ↔ (∀ j ∈ range n, nu A M (P j) k = 0) := by
    constructor
    · intro h j hj
      unfold nu
      rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro b hb hex
      obtain ⟨a, ha, hdiv⟩ := hex
      exact h b (hPW j hb) a ha hdiv
    · intro h b hb a ha hdiv
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      have h0 := h j (Finset.mem_range.mpr hj)
      have hpos : 0 < nu A M (P j) k := by
        unfold nu
        apply Finset.card_pos.mpr
        exact ⟨b, Finset.mem_filter.mpr ⟨hbj, a, ha, hdiv⟩⟩
      omega
  rw [Finset.prod_boole]
  by_cases h : ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k
  · rw [if_pos h, if_pos (hiff.mp h)]
  · rw [if_neg h, if_neg (fun h' => h (hiff.mpr h'))]

set_option maxHeartbeats 0 in
lemma sift_pointwise :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let _nu (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (k : ℕ) : ℕ :=
    (P.filter (fun b => ∃ a ∈ A, b ∣ a + M * k)).card
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  ∀ (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (_hPW : ∀ j, P j ⊆ W) (_hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (_hm : ∀ j, Even (m j)) (k : ℕ),
    ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      (if ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k then (1 : ℝ) else 0) := by
  intro ind phi nu cU cE A M W P n hPW hcov m hm k
  rw [ind_sift A M W P n hPW hcov k]
  have h0 : ∀ j, (0 : ℝ) ≤ (if nu A M (P j) k = 0 then (1 : ℝ) else 0) := fun j => by
    split_ifs <;> norm_num
  have h1 : ∀ j, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) ≤ phi A M (P j) (cU (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).1
  have h2 : ∀ j, phi A M (P j) (cU (m j)) k ≤
      (if nu A M (P j) k = 0 then (1 : ℝ) else 0) + phi A M (P j) (cE (m j)) k :=
    fun j => (phiU_bounds A M (P j) (m j) k (hm j)).2
  have key : ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k)
      ≤ ∏ j ∈ range n, (if nu A M (P j) k = 0 then (1 : ℝ) else 0) :=
    hooley n (fun j => if nu A M (P j) k = 0 then (1 : ℝ) else 0)
      (fun j => phi A M (P j) (cU (m j)) k) (fun j => phi A M (P j) (cE (m j)) k) h0 h1 h2
  have hc : ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ j ∈ range n, ∏ i ∈ range n,
          (if i = j then phi A M (P i) (cE (m i)) k else phi A M (P i) (cU (m i)) k) := by
    apply Finset.sum_congr rfl
    intro j _
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hc]
  exact key

set_option maxHeartbeats 0 in
lemma sieve_sum :
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (x : ℕ) : Finset ℕ :=
    (Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k)
  ∀ (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (P : ℕ → Finset ℕ) (n : ℕ)
    (_hPW : ∀ j, P j ⊆ W) (_hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (_hm : ∀ j, Even (m j)) (x : ℕ),
    ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
        - ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n,
            phi A M (P i) (if i = j then cE (m i) else cU (m i)) k ≤
      ((sift A M W x).card : ℝ) := by
  intro ind phi cU cE sift A M W P n hPW hcov m hm x
  unfold sift
  rw [Finset.natCast_card_filter]
  have h : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      = ∑ k ∈ Icc 1 x, ∑ j ∈ range n, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k :=
    Finset.sum_comm
  rw [h, ← Finset.sum_sub_distrib]
  apply Finset.sum_le_sum
  intro k _
  exact sift_pointwise A M W P n hPW hcov m hm k

set_option maxHeartbeats 0 in
lemma sieve_lower :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let ind (A : Finset ℕ) (M : ℕ) (S : Finset ℕ) (k : ℕ) : ℝ :=
    if ∀ b ∈ S, ∃ a ∈ A, b ∣ a + M * k then 1 else 0
  let _phi (A : Finset ℕ) (M : ℕ) (P : Finset ℕ) (c : ℕ → ℝ) (k : ℕ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ind A M S k
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (x : ℕ) : Finset ℕ :=
    (Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k)
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W)
    (P : ℕ → Finset ℕ) (n : ℕ) (_hPW : ∀ j, P j ⊆ W)
    (_hdisj : ∀ i j, i ≠ j → Disjoint (P i) (P j)) (_hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ P j)
    (m : ℕ → ℕ) (_hm : ∀ j, Even (m j)) (x : ℕ),
    x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
          - ∑ j ∈ range n, ∏ i ∈ range n,
              dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
        - (∏ j ∈ range n, mass A.card (P j) (cU (m j))
          + ∑ j ∈ range n, ∏ i ∈ range n,
              mass A.card (P i) (if i = j then cE (m i) else cU (m i))) ≤
      ((sift A M W x).card : ℝ) := by
  intro Adm ind phi dens mass cU cE sift A N M W hadm P n hPW hdisj hcov m hm x
  have h0 : |∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k
      - x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))| ≤
        ∏ j ∈ range n, mass A.card (P j) (cU (m j)) :=
    sum_prod_phi A N M W hadm P hPW hdisj (fun j => cU (m j)) x n
  have h1 : ∀ j, |∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      - x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))| ≤
        ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    fun j => sum_prod_phi A N M W hadm P hPW hdisj (fun i => if i = j then cE (m i) else cU (m i)) x n
  have hs := sieve_sum A M W P n hPW hcov m hm x
  have hl : x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∏ j ∈ range n, mass A.card (P j) (cU (m j))
      ≤ ∑ k ∈ Icc 1 x, ∏ j ∈ range n, phi A M (P j) (cU (m j)) k := by
    have := (abs_le.mp h0).1
    linarith
  have hu : ∀ j, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    intro j
    have := (abs_le.mp (h1 j)).2
    linarith
  have hsumu : ∑ j ∈ range n, ∑ k ∈ Icc 1 x, ∏ i ∈ range n, phi A M (P i) (if i = j then cE (m i) else cU (m i)) k
      ≤ ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i))) :=
    Finset.sum_le_sum (fun j _ => hu j)
  have hsplit : ∑ j ∈ range n, (x * ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i))
        + ∑ j ∈ range n, ∏ i ∈ range n, mass A.card (P i) (if i = j then cE (m i) else cU (m i)) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  have hD : x * (∏ j ∈ range n, dens A.card (P j) (cU (m j))
      - ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)))
      = x * ∏ j ∈ range n, dens A.card (P j) (cU (m j))
        - x * ∑ j ∈ range n, ∏ i ∈ range n, dens A.card (P i) (if i = j then cE (m i) else cU (m i)) :=
    mul_sub _ _ _
  linarith

/- ## Block R: the remainder -/

set_option maxHeartbeats 0 in
lemma mass_nonneg :
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  ∀ (g : ℝ) (_hg : 0 ≤ g) (P : Finset ℕ) (c : ℕ → ℝ),
    0 ≤ mass g P c := by
  intro mass g hg P c
  unfold mass
  exact Finset.sum_nonneg (fun S _ => mul_nonneg (abs_nonneg _) (pow_nonneg hg _))

set_option maxHeartbeats 0 in
lemma mass_eq :
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  ∀ (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ),
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := by
  intro mass g P c
  unfold mass
  rw [Finset.sum_powerset_apply_card (fun i => |c i| * g ^ i)]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [nsmul_eq_mul]

set_option maxHeartbeats 0 in
lemma choose_sum_le (p m : ℕ) (t : ℝ) (ht : 0 ≤ t) :
    ∑ i ∈ range (m + 2), (p.choose i : ℝ) * t ^ i ≤ (1 + t * p) ^ (m + 1) := by
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  rw [add_comm 1, add_pow (t * (p : ℝ)) 1 (m + 1)]
  apply Finset.sum_le_sum
  intro i hi
  have hi' : i ≤ m + 1 := by
    rw [Finset.mem_range] at hi
    omega
  have h1 : (p.choose i : ℝ) ≤ (p : ℝ) ^ i := by exact_mod_cast Nat.choose_le_pow p i
  have h2 : (1 : ℝ) ≤ ((m + 1).choose i : ℝ) := by exact_mod_cast Nat.choose_pos hi'
  have h3 : 0 ≤ t ^ i := pow_nonneg ht i
  have h4 : (p.choose i : ℝ) * t ^ i ≤ (p : ℝ) ^ i * t ^ i := mul_le_mul_of_nonneg_right h1 h3
  have h5 : t ^ i * (p : ℝ) ^ i * 1 ≤ t ^ i * (p : ℝ) ^ i * ((m + 1).choose i : ℝ) :=
    mul_le_mul_of_nonneg_left h2 (mul_nonneg h3 (pow_nonneg (Nat.cast_nonneg p) i))
  rw [one_pow, mul_one, mul_pow]
  nlinarith [h4, h5]

set_option maxHeartbeats 0 in
lemma mass_le :
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let _hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (g : ℝ) (_hg : 0 ≤ g) (P : Finset ℕ) (m : ℕ),
    mass g P (cU m) + mass g P (cE m) ≤ (1 + g * P.card) ^ (m + 1) := by
  intro mass cU cE hi g hg P m
  have mass_eq : ∀ (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ),
    mass g P c = ∑ i ∈ range (P.card + 1), (P.card.choose i : ℝ) * (|c i| * g ^ i) := mass_eq
  have hterm : ∀ i, (P.card.choose i : ℝ) * (|cU m i| * g ^ i) + (P.card.choose i : ℝ) * (|cE m i| * g ^ i)
      = if i ≤ m + 1 then (P.card.choose i : ℝ) * g ^ i else 0 := by
    intro i
    unfold cU cE
    by_cases h1 : i ≤ m
    · have h2 : i ≠ m + 1 := by omega
      have h3 : i ≤ m + 1 := by omega
      simp [h1, h2, h3, abs_pow]
    · by_cases h2 : i = m + 1
      · subst h2
        simp
      · have h3 : ¬ i ≤ m + 1 := by omega
        simp [h1, h2, h3]
  rw [mass_eq, mass_eq, ← Finset.sum_add_distrib]
  calc ∑ i ∈ range (P.card + 1), ((P.card.choose i : ℝ) * (|cU m i| * g ^ i) + (P.card.choose i : ℝ) * (|cE m i| * g ^ i))
      = ∑ i ∈ range (P.card + 1), (if i ≤ m + 1 then (P.card.choose i : ℝ) * g ^ i else 0) :=
        Finset.sum_congr rfl (fun i _ => hterm i)
    _ = ∑ i ∈ (range (P.card + 1)).filter (fun i => i ≤ m + 1), (P.card.choose i : ℝ) * g ^ i :=
        (Finset.sum_filter _ _).symm
    _ ≤ ∑ i ∈ range (m + 2), (P.card.choose i : ℝ) * g ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢
          omega
        · intro i _ _
          exact mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hg _)
    _ ≤ (1 + g * (P.card : ℝ)) ^ (m + 1) := choose_sum_le P.card m g hg

set_option maxHeartbeats 0 in
lemma prod_add_ge (n : ℕ) (a b : ℕ → ℝ) (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) :
    ∏ j ∈ range n, a j + ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then b i else a i) ≤
      ∏ j ∈ range n, (a j + b j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hS : 0 ≤ ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then b i else a i) := by
      apply Finset.sum_nonneg
      intro j _
      apply Finset.prod_nonneg
      intro i _
      split_ifs
      · exact hb i
      · exact ha i
    rw [sum_prod_ite_succ n b a]
    simp only [Finset.prod_range_succ]
    nlinarith [mul_le_mul_of_nonneg_right ih (add_nonneg (ha n) (hb n)), mul_nonneg hS (hb n)]

set_option maxHeartbeats 0 in
lemma wsum_le (c n : ℕ) :
    ∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j)) ≤ 2 ^ (n + 1) * (c + 4) := by
  have key : ∀ n : ℕ, (∑ j ∈ range n, 2 ^ (j + 1) * (c + 2 * (n - j))) + 2 * c + 4 * n + 8
      = 2 ^ (n + 1) * (c + 4) := by
    intro n
    induction n with
    | zero => simp; ring
    | succ n ih =>
      rw [Finset.sum_range_succ']
      have h : ∀ j ∈ range n, 2 ^ (j + 1 + 1) * (c + 2 * (n + 1 - (j + 1)))
          = 2 * (2 ^ (j + 1) * (c + 2 * (n - j))) := by
        intro j _
        have hj : n + 1 - (j + 1) = n - j := by omega
        rw [hj]
        ring
      rw [Finset.sum_congr rfl h, ← Finset.mul_sum]
      simp only [Nat.sub_zero, zero_add, pow_one]
      rw [pow_succ 2 (n + 1)]
      nlinarith [ih]
  linarith [key n]

set_option maxHeartbeats 0 in
lemma mm_even :
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (a n j : ℕ),
    Even (mm a n j) := by
  intro mm a n j
  unfold mm
  exact even_two_mul _

set_option maxHeartbeats 0 in
lemma rem_factor :
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (g a n j : ℕ) (P : Finset ℕ) (_hP : 1 + g * P.card ≤ hi j),
    (1 + (g : ℝ) * P.card) ^ (mm a n j + 1) ≤
      (2 : ℝ) ^ (1 * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
  intro hi mm g a n j P hP
  have hn : 1 + g * P.card ≤ hi j ^ 1 := by simpa using hP
  have hR : (1 + (g : ℝ) * P.card) ≤ ((hi j : ℕ) : ℝ) ^ 1 := by exact_mod_cast hn
  have hmm : mm a n j + 1 = (2 * a + 1) + 2 * (n - j) := by
    unfold mm
    omega
  have hhi : ((hi j : ℕ) : ℝ) = (2 : ℝ) ^ (2 ^ (j + 1)) := by
    unfold hi
    norm_num
  calc (1 + (g : ℝ) * P.card) ^ (mm a n j + 1)
      ≤ (((hi j : ℕ) : ℝ) ^ 1) ^ (mm a n j + 1) :=
        pow_le_pow_left₀ (by positivity) hR _
    _ = (2 : ℝ) ^ (2 ^ (j + 1) * (1 * (mm a n j + 1))) := by
        rw [hhi, ← pow_mul, ← pow_mul]
    _ ≤ (2 : ℝ) ^ (1 * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        apply pow_le_pow_right₀ (by norm_num)
        rw [← hmm]
        apply le_of_eq
        ring

set_option maxHeartbeats 0 in
lemma rem_bound :
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (g a n : ℕ) (P : ℕ → Finset ℕ) (_hP : ∀ j, 1 + g * (P j).card ≤ hi j),
    ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1) ≤
      ((2 : ℝ) ^ 2 ^ n) ^ (2 * 1 * (2 * a + 5)) := by
  intro hi mm g a n P hP
  have hE : ∑ j ∈ range n, 1 * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))
      ≤ 2 ^ n * (2 * 1 * (2 * a + 5)) := by
    rw [← Finset.mul_sum]
    calc 1 * ∑ j ∈ range n, 2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j))
        ≤ 1 * (2 ^ (n + 1) * (2 * a + 1 + 4)) :=
          Nat.mul_le_mul_left _ (wsum_le (2 * a + 1) n)
      _ = 2 ^ n * (2 * 1 * (2 * a + 5)) := by ring
  calc ∏ j ∈ range n, (1 + (g : ℝ) * (P j).card) ^ (mm a n j + 1)
      ≤ ∏ j ∈ range n, (2 : ℝ) ^ (1 * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) :=
        Finset.prod_le_prod (fun j _ => by positivity)
          (fun j _ => rem_factor g a n j (P j) (hP j))
    _ = (2 : ℝ) ^ (∑ j ∈ range n, 1 * (2 ^ (j + 1) * ((2 * a + 1) + 2 * (n - j)))) := by
        rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ (2 : ℝ) ^ (2 ^ n * (2 * 1 * (2 * a + 5))) :=
        pow_le_pow_right₀ (by norm_num) hE
    _ = ((2 : ℝ) ^ 2 ^ n) ^ (2 * 1 * (2 * a + 5)) := by rw [← pow_mul]

/- ## Block M: the main term -/

set_option maxHeartbeats 0 in
lemma esym_zero :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (P : Finset ℕ),
    esym t P 0 = 1 := by
  intro esym t P
  unfold esym
  simp

set_option maxHeartbeats 0 in
lemma esym_insert :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (_hb : b ∉ P) (i : ℕ),
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := by
  intro esym t P b hb i
  have hdisj : Disjoint (P.powersetCard (i + 1)) ((P.powersetCard i).image (insert b)) := by
    rw [Finset.disjoint_left]
    intro S hS hS'
    obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hS'
    exact hb ((Finset.mem_powersetCard.mp hS).1 (Finset.mem_insert_self b T))
  have hinj : Set.InjOn (insert b) ((P.powersetCard i : Finset (Finset ℕ)) : Set (Finset ℕ)) := by
    intro T hT T' hT' h
    have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT)).1 h')
    have hT'b : b ∉ T' := fun h' => hb ((Finset.mem_powersetCard.mp (Finset.mem_coe.mp hT')).1 h')
    have h1 : (insert b T).erase b = (insert b T').erase b := by rw [h]
    rwa [Finset.erase_insert hTb, Finset.erase_insert hT'b] at h1
  unfold esym
  rw [Finset.powersetCard_succ_insert hb, Finset.sum_union hdisj, Finset.sum_image hinj,
    Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro T hT
  have hTb : b ∉ T := fun h' => hb ((Finset.mem_powersetCard.mp hT).1 h')
  rw [Finset.prod_insert hTb]

set_option maxHeartbeats 0 in
lemma esym_nonneg :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (P : Finset ℕ) (_ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ),
    0 ≤ esym t P i := by
  intro esym t P ht i
  unfold esym
  apply Finset.sum_nonneg
  intro S hS
  apply Finset.prod_nonneg
  intro b hb
  exact ht b ((Finset.mem_powersetCard.mp hS).1 hb)

set_option maxHeartbeats 0 in
lemma dens_eq :
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ),
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := by
  intro dens esym g P c
  unfold dens esym
  have hmaps : ∀ S ∈ P.powerset, S.card ∈ range (P.card + 1) := fun S hS => by
    rw [Finset.mem_range]
    have := Finset.card_le_card (Finset.mem_powerset.mp hS)
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.powersetCard_eq_filter, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [(Finset.mem_powersetCard.mp hS).2]

set_option maxHeartbeats 0 in
lemma dens_cU :
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (g : ℝ) (P : Finset ℕ) (m : ℕ),
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
  intro dens cU esym g P m
  have dens_eq : ∀ (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ),
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := dens_eq
  have hz : ∀ x, P.card < x → esym (fun b => g / (b : ℝ)) P x = 0 := by
    intro x hx
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hx, Finset.sum_empty]
  rw [dens_eq]
  calc ∑ i ∈ range (P.card + 1), cU m i * esym (fun b => g / (b : ℝ)) P i
      = ∑ i ∈ range (P.card + m + 2), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          rw [hz x (by omega), mul_zero]
    _ = ∑ i ∈ range (m + 1), cU m i * esym (fun b => g / (b : ℝ)) P i := by
        symm
        apply Finset.sum_subset
        · intro x hx
          simp only [Finset.mem_range] at hx ⊢
          omega
        · intro x _ hx
          simp only [Finset.mem_range, not_lt] at hx
          simp [cU, show ¬ x ≤ m by omega]
    _ = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := by
        apply Finset.sum_congr rfl
        intro x hx
        have hx' : x ≤ m := by
          simp only [Finset.mem_range] at hx
          omega
        simp [cU, hx']

set_option maxHeartbeats 0 in
lemma dens_cE :
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  let _hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (g : ℝ) (P : Finset ℕ) (m : ℕ),
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := by
  intro dens cE esym hi g P m
  have dens_eq : ∀ (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ),
    dens g P c = ∑ i ∈ range (P.card + 1), c i * esym (fun b => g / (b : ℝ)) P i := dens_eq
  rw [dens_eq, Finset.sum_eq_single (m + 1)]
  · simp [cE]
  · intro i _ hi
    simp [cE, hi]
  · intro hn
    have hn' : P.card < m + 1 := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    unfold esym
    rw [Finset.powersetCard_eq_empty.mpr hn', Finset.sum_empty]
    simp

set_option maxHeartbeats 0 in
lemma altsum_insert :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (_hb : b ∉ P) (m : ℕ),
    ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t (insert b P) i =
      ∑ i ∈ range (m + 2), (-1 : ℝ) ^ i * esym t P i
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
  intro esym t P b hb m
  have esym_insert : ∀ (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ),
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := esym_insert
  have esym_zero : ∀ (t : ℕ → ℝ) (P : Finset ℕ),
    esym t P 0 = 1 := esym_zero
  have e1 : ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t (insert b P) (i + 1)
      = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ (i + 1) * esym t P (i + 1)
        - t b * ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [esym_insert t P b hb i]
    ring
  rw [show m + 2 = m + 1 + 1 from rfl]
  rw [Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t (insert b P) i) (m + 1),
    Finset.sum_range_succ' (fun i => (-1 : ℝ) ^ i * esym t P i) (m + 1)]
  rw [e1]
  simp only [esym_zero]
  ring

set_option maxHeartbeats 0 in
lemma bonf_aux1 :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (i : ℕ),
    esym t ∅ (i + 1) = 0 := by
  intro esym t i
  unfold esym
  rw [Finset.powersetCard_eq_empty.mpr (show (∅ : Finset ℕ).card < i + 1 by simp)]
  simp

set_option maxHeartbeats 0 in
lemma bonf_aux2 :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (m : ℕ),
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := by
  intro esym t m
  have bonf_aux1 : ∀ (t : ℕ → ℝ) (i : ℕ),
    esym t ∅ (i + 1) = 0 := bonf_aux1
  have esym_zero : ∀ (t : ℕ → ℝ) (P : Finset ℕ),
    esym t P 0 = 1 := esym_zero
  rw [Finset.sum_range_succ']
  simp [bonf_aux1, esym_zero]

set_option maxHeartbeats 0 in
lemma bonf :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (P : Finset ℕ) (_ht : ∀ b ∈ P, 0 ≤ t b ∧ t b ≤ 1) (m : ℕ),
    (Even m → ∏ b ∈ P, (1 - t b) ≤ ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i) ∧
      (Odd m → ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t P i ≤ ∏ b ∈ P, (1 - t b)) := by
  intro esym t P ht m
  have esym_zero : ∀ (t : ℕ → ℝ) (P : Finset ℕ),
    esym t P 0 = 1 := esym_zero
  have bonf_aux2 : ∀ (t : ℕ → ℝ) (m : ℕ),
    ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym t ∅ i = 1 := bonf_aux2
  revert ht m
  refine Finset.induction_on P ?_ ?_
  · intro ht m
    rw [Finset.prod_empty, bonf_aux2]
    exact ⟨fun _ => le_rfl, fun _ => le_rfl⟩
  · intro b P hb ih ht m
    have htb : 0 ≤ t b ∧ t b ≤ 1 := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c ∧ t c ≤ 1 := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    rw [Finset.prod_insert hb]
    have hP1 : ∏ c ∈ P, (1 - t c) ≤ 1 :=
      Finset.prod_le_one (fun c hc => by linarith [(hPt c hc).2])
        (fun c hc => by linarith [(hPt c hc).1])
    have hP0 : 0 ≤ ∏ c ∈ P, (1 - t c) :=
      Finset.prod_nonneg (fun c hc => by linarith [(hPt c hc).2])
    cases m with
    | zero =>
      simp only [zero_add, Finset.sum_range_one, esym_zero, pow_zero, one_mul]
      refine ⟨fun _ => ?_, fun h => absurd (Nat.odd_iff.mp h) (by norm_num)⟩
      nlinarith [mul_nonneg htb.1 hP0]
    | succ m' =>
      have hA : ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t (insert b P) i =
          ∑ i ∈ range (m' + 1 + 1), (-1 : ℝ) ^ i * esym t P i
            - t b * ∑ i ∈ range (m' + 1), (-1 : ℝ) ^ i * esym t P i :=
        altsum_insert t P b hb m'
      have ihA := ih hPt (m' + 1)
      have ihB := ih hPt m'
      rw [hA]
      rcases Nat.even_or_odd m' with he | ho
      · have hodd : Odd (m' + 1) := he.add_one
        refine ⟨fun h => absurd h (Nat.not_even_iff_odd.mpr hodd), fun _ => ?_⟩
        nlinarith [ihA.2 hodd, ihB.1 he, mul_nonneg htb.1 (sub_nonneg.2 (ihB.1 he))]
      · have hev : Even (m' + 1) := ho.add_one
        refine ⟨fun _ => ?_, fun h => absurd h (Nat.not_odd_iff_even.mpr hev)⟩
        nlinarith [ihA.1 hev, ihB.2 ho, mul_nonneg htb.1 (sub_nonneg.2 (ihB.2 ho))]

set_option maxHeartbeats 0 in
lemma pow_succ_add_le (s u : ℝ) (hs : 0 ≤ s) (hu : 0 ≤ u) (i : ℕ) :
    s ^ (i + 1) + (i + 1) * u * s ^ i ≤ (s + u) ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ k ih =>
    push_cast
    have h1 := mul_le_mul_of_nonneg_right ih (add_nonneg hs hu)
    have h2 : 0 ≤ ((k : ℝ) + 1) * u * u * s ^ k := by positivity
    have e1 : (s + u) ^ (k + 1 + 1) = (s + u) ^ (k + 1) * (s + u) := pow_succ _ _
    have e2 : s ^ (k + 1 + 1) = s ^ k * s * s := by ring
    have e3 : s ^ (k + 1) = s ^ k * s := by ring
    rw [e3] at h1
    rw [e1, e2, e3]
    nlinarith [h1, h2]

set_option maxHeartbeats 0 in
lemma esym_le :
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (t : ℕ → ℝ) (P : Finset ℕ) (_ht : ∀ b ∈ P, 0 ≤ t b) (i : ℕ),
    esym t P i ≤ (∑ b ∈ P, t b) ^ i / (i.factorial : ℝ) := by
  intro esym t P ht i
  have esym_zero : ∀ (t : ℕ → ℝ) (P : Finset ℕ),
    esym t P 0 = 1 := esym_zero
  have bonf_aux1 : ∀ (t : ℕ → ℝ) (i : ℕ),
    esym t ∅ (i + 1) = 0 := bonf_aux1
  have esym_insert : ∀ (t : ℕ → ℝ) (P : Finset ℕ) (b : ℕ) (hb : b ∉ P) (i : ℕ),
    esym t (insert b P) (i + 1) = esym t P (i + 1) + t b * esym t P i := esym_insert
  revert ht i
  refine Finset.induction_on P ?_ ?_
  · intro ht i
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [bonf_aux1]
      simp
  · intro b P hb ih ht i
    have htb : 0 ≤ t b := ht b (Finset.mem_insert_self b P)
    have hPt : ∀ c ∈ P, 0 ≤ t c := fun c hc => ht c (Finset.mem_insert_of_mem hc)
    have hS : 0 ≤ ∑ c ∈ P, t c := Finset.sum_nonneg hPt
    rw [Finset.sum_insert hb]
    cases i with
    | zero => simp [esym_zero]
    | succ k =>
      rw [esym_insert t P b hb k]
      have ih1 := ih hPt (k + 1)
      have ih0 := ih hPt k
      have key := pow_succ_add_le (∑ c ∈ P, t c) (t b) hS htb k
      have hF : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
      have hk : (0 : ℝ) < (k.factorial : ℝ) := by positivity
      have hfac : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
        rw [Nat.factorial_succ]
        push_cast
        ring
      have eq1 : (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
          + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ))
          = ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
              / ((k + 1).factorial : ℝ) := by
        rw [hfac]
        field_simp
      have hle : ((∑ c ∈ P, t c) ^ (k + 1) + ((k : ℝ) + 1) * t b * (∑ c ∈ P, t c) ^ k)
            / ((k + 1).factorial : ℝ)
          ≤ (t b + ∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
        refine div_le_div_of_nonneg_right ?_ hF.le
        rw [add_comm (t b) (∑ c ∈ P, t c)]
        exact key
      calc esym t P (k + 1) + t b * esym t P k
          ≤ (∑ c ∈ P, t c) ^ (k + 1) / ((k + 1).factorial : ℝ)
              + t b * ((∑ c ∈ P, t c) ^ k / (k.factorial : ℝ)) :=
            add_le_add ih1 (mul_le_mul_of_nonneg_left ih0 htb)
        _ = _ := eq1
        _ ≤ _ := hle

set_option maxHeartbeats 0 in
lemma one_sub_ge_exp (G t : ℝ) (hG : 0 ≤ G) (ht : 0 ≤ t) (h : t * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * t)) ≤ 1 - t := by
  have h1 : 0 ≤ 1 - t := by nlinarith
  have h2 := Real.add_one_le_exp ((G + 1) * t)
  have key : 1 ≤ (1 - t) * Real.exp ((G + 1) * t) := by
    nlinarith [mul_le_mul_of_nonneg_left h2 h1, mul_nonneg ht (sub_nonneg.mpr h)]
  rw [Real.exp_neg, inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]
  linarith

set_option maxHeartbeats 0 in
lemma V_ge_exp (G : ℝ) (hG : 0 ≤ G) (t : ℕ → ℝ) (P : Finset ℕ)
    (ht : ∀ b ∈ P, 0 ≤ t b ∧ t b * (G + 1) ≤ G) :
    Real.exp (-((G + 1) * ∑ b ∈ P, t b)) ≤ ∏ b ∈ P, (1 - t b) := by
  have hsum : -((G + 1) * ∑ b ∈ P, t b) = ∑ b ∈ P, -((G + 1) * t b) := by
    rw [Finset.mul_sum, Finset.sum_neg_distrib]
  rw [hsum, Real.exp_sum]
  exact Finset.prod_le_prod (fun b _ => Real.exp_nonneg _)
    (fun b hb => one_sub_ge_exp G (t b) hG (ht b hb).1 (ht b hb).2)

set_option maxHeartbeats 0 in
lemma block_V :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W) (P : Finset ℕ)
    (_hP : P ⊆ W) (m : ℕ) (_hm : Even m),
    0 < ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ∧
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤ dens A.card P (cU m) := by
  intro Adm dens cU A N M W hadm P hP m hm
  let esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  have dens_cU : ∀ (g : ℝ) (P : Finset ℕ) (m : ℕ),
    dens g P (cU m) = ∑ i ∈ range (m + 1), (-1 : ℝ) ^ i * esym (fun b => g / (b : ℝ)) P i := dens_cU
  have hbd : ∀ b ∈ P, (A.card : ℝ) < (b : ℝ) ∧ 0 < (b : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M W hadm b (hP hb)
    have h2 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    exact ⟨h2, lt_of_le_of_lt (Nat.cast_nonneg _) h2⟩
  constructor
  · apply Finset.prod_pos
    intro b hb
    have h3 : (A.card : ℝ) / (b : ℝ) < 1 := (div_lt_one (hbd b hb).2).mpr (hbd b hb).1
    linarith
  · rw [dens_cU]
    exact (bonf (fun b => (A.card : ℝ) / (b : ℝ)) P
      (fun b hb => ⟨div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _),
        (div_le_one (hbd b hb).2).mpr (hbd b hb).1.le⟩) m).1 hm

set_option maxHeartbeats 0 in
lemma block_eps_num :
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let _esym (t : ℕ → ℝ) (P : Finset ℕ) (i : ℕ) : ℝ :=
    ∑ S ∈ P.powersetCard i, ∏ b ∈ S, t b
  ∀ (g : ℝ) (_hg : 0 ≤ g) (P : Finset ℕ)
    (_hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 2) (m : ℕ),
    0 ≤ dens g P (cE m) ∧
      dens g P (cE m) ≤ (2 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
  intro dens cE esym g hg P hsum m
  have dens_cE : ∀ (g : ℝ) (P : Finset ℕ) (m : ℕ),
    dens g P (cE m) = esym (fun b => g / (b : ℝ)) P (m + 1) := dens_cE
  have hnn : ∀ b ∈ P, 0 ≤ g / (b : ℝ) := fun b _ => div_nonneg hg (Nat.cast_nonneg _)
  rw [dens_cE]
  refine ⟨esym_nonneg _ P hnn (m + 1), ?_⟩
  have e : ∑ b ∈ P, g / (b : ℝ) = g * ∑ b ∈ P, 1 / (b : ℝ) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro b _
    ring
  have hs : ∑ b ∈ P, g / (b : ℝ) ≤ 2 * g := by
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum hg
    linarith
  have hs0 : 0 ≤ ∑ b ∈ P, g / (b : ℝ) := Finset.sum_nonneg hnn
  calc esym (fun b => g / (b : ℝ)) P (m + 1)
      ≤ (∑ b ∈ P, g / (b : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := esym_le _ P hnn (m + 1)
    _ ≤ (2 * g) ^ (m + 1) / ((m + 1).factorial : ℝ) := by
      gcongr

set_option maxHeartbeats 0 in
lemma block_V_exp :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W)
    (P : Finset ℕ) (_hP : P ⊆ W) (_hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 2),
    Real.exp (-(((A.card : ℝ) + 1) * (2 * (A.card : ℝ)))) ≤
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
  intro Adm A N M W hadm P hP hsum
  have hcond : ∀ b ∈ P, 0 ≤ (A.card : ℝ) / (b : ℝ) ∧
      (A.card : ℝ) / (b : ℝ) * ((A.card : ℝ) + 1) ≤ (A.card : ℝ) := by
    intro b hb
    have h1 : A.card < b := adm_card_lt A N M W hadm b (hP hb)
    have h3 : (A.card : ℝ) < (b : ℝ) := by exact_mod_cast h1
    have h2 : (A.card : ℝ) + 1 ≤ (b : ℝ) := by exact_mod_cast h1
    have hb0 : (0 : ℝ) < (b : ℝ) := lt_of_le_of_lt (Nat.cast_nonneg _) h3
    refine ⟨div_nonneg (Nat.cast_nonneg _) hb0.le, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hb0]
    exact mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
  have hV := V_ge_exp (A.card : ℝ) (Nat.cast_nonneg _) (fun b => (A.card : ℝ) / (b : ℝ)) P hcond
  have hsum' : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) ≤ 2 * (A.card : ℝ) := by
    have e : ∑ b ∈ P, (A.card : ℝ) / (b : ℝ) = (A.card : ℝ) * ∑ b ∈ P, 1 / (b : ℝ) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro b _
      ring
    rw [e]
    have := mul_le_mul_of_nonneg_left hsum (Nat.cast_nonneg (α := ℝ) A.card)
    linarith
  have hle : Real.exp (-(((A.card : ℝ) + 1) * (2 * (A.card : ℝ)))) ≤
      Real.exp (-(((A.card : ℝ) + 1) * ∑ b ∈ P, (A.card : ℝ) / (b : ℝ))) := by
    apply Real.exp_le_exp.mpr
    have := mul_le_mul_of_nonneg_left hsum' (by positivity : (0 : ℝ) ≤ (A.card : ℝ) + 1)
    linarith
  exact le_trans hle hV

set_option maxHeartbeats 0 in
lemma block_eps :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W) (P : Finset ℕ)
    (_hP : P ⊆ W) (_hsum : ∑ b ∈ P, (1 / (b : ℝ)) ≤ 2) (m : ℕ),
    0 ≤ dens A.card P (cE m) ∧
      dens A.card P (cE m) / ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) ≤
        (2 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (2 * (A.card : ℝ))) := by
  intro Adm dens cE A N M W hadm P hP hsum m
  obtain ⟨h0, hle⟩ := block_eps_num (A.card : ℝ) (Nat.cast_nonneg _) P hsum m
  have hV := block_V A N M W hadm P hP 0 ⟨0, rfl⟩
  have hVe := block_V_exp A N M W hadm P hP hsum
  refine ⟨h0, ?_⟩
  have h1 : Real.exp (((A.card : ℝ) + 1) * (2 * (A.card : ℝ))) *
      Real.exp (-(((A.card : ℝ) + 1) * (2 * (A.card : ℝ)))) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have h2 : 1 ≤ Real.exp (((A.card : ℝ) + 1) * (2 * (A.card : ℝ))) *
      ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hVe (Real.exp_pos (((A.card : ℝ) + 1) * (2 * (A.card : ℝ)))).le
    linarith
  have hQ : 0 ≤ (2 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := by positivity
  rw [div_le_iff₀ hV.1]
  calc dens (A.card : ℝ) P (cE m)
      ≤ (2 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) := hle
    _ ≤ (2 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          (Real.exp (((A.card : ℝ) + 1) * (2 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ))) := le_mul_of_one_le_right hQ h2
    _ = (2 * (A.card : ℝ)) ^ (m + 1) / ((m + 1).factorial : ℝ) *
          Real.exp (((A.card : ℝ) + 1) * (2 * (A.card : ℝ))) *
            ∏ b ∈ P, (1 - (A.card : ℝ) / (b : ℝ)) := by ring

set_option maxHeartbeats 0 in
lemma main_term (n : ℕ) (sg V ε : ℕ → ℝ) (hV : ∀ j, 0 < V j) (hsg : ∀ j, V j ≤ sg j)
    (hε : ∀ j, 0 ≤ ε j) (hsum : ∑ j ∈ range n, ε j / V j ≤ 1 / 2) :
    1 / 2 * ∏ j ∈ range n, V j ≤
      ∏ j ∈ range n, sg j - ∑ j ∈ range n, ∏ i ∈ range n, (if i = j then ε i else sg i) := by
  have hP0 : 0 ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_nonneg (fun i _ => le_trans (hV i).le (hsg i))
  have hX : ∀ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ε j / V j * ∏ i ∈ range n, sg i := by
    intro j hj
    have hjn : j < n := Finset.mem_range.mp hj
    have hXnn : 0 ≤ ∏ i ∈ range n, (if i = j then ε i else sg i) :=
      Finset.prod_nonneg (fun i _ => by
        split_ifs
        · exact hε i
        · exact le_trans (hV i).le (hsg i))
    have hkey := prod_ite_mul n j hjn ε sg
    have hm : (∏ i ∈ range n, (if i = j then ε i else sg i)) * V j ≤
        (∏ i ∈ range n, (if i = j then ε i else sg i)) * sg j :=
      mul_le_mul_of_nonneg_left (hsg j) hXnn
    rw [div_mul_eq_mul_div, le_div_iff₀ (hV j)]
    linarith
  have hXsum : ∑ j ∈ range n, (∏ i ∈ range n, (if i = j then ε i else sg i)) ≤
      ∑ j ∈ range n, ε j / V j * ∏ i ∈ range n, sg i := Finset.sum_le_sum hX
  rw [← Finset.sum_mul] at hXsum
  have h2 : (∑ j ∈ range n, ε j / V j) * ∏ i ∈ range n, sg i ≤ 1 / 2 * ∏ i ∈ range n, sg i :=
    mul_le_mul_of_nonneg_right hsum hP0
  have hV' : ∏ i ∈ range n, V i ≤ ∏ i ∈ range n, sg i :=
    Finset.prod_le_prod (fun i _ => (hV i).le) (fun i _ => hsg i)
  linarith

/- The prime moduli in a dyadic block all divide the same central binomial. -/
lemma dyadic_card (W : Finset ℕ) (pr : ∀ p ∈ W, Nat.Prime p) (i : ℕ)
    (hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)) : (W.card : ℝ) * i ≤ 2 * 2 ^ i := by
  have rel : (W : Set ℕ).Pairwise (fun a b : ℕ => IsRelPrime a b) := fun a ha b hb hab =>
    Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (pr a ha) (pr b hb)).mpr hab)
  have dv : (∏ b ∈ W, b) ∣ Nat.centralBinom (2^i) := by
    refine Finset.prod_dvd_of_isRelPrime rel ?_
    intro b hb
    rw [Nat.centralBinom_eq_two_mul_choose,two_mul]
    exact (pr b hb).dvd_choose_add (hW b hb).1 (hW b hb).1 (by
      have := (hW b hb).2
      rw [pow_succ] at this
      omega)
  have hh : (2:ℕ)^(W.card*i) ≤ 2^(2*2^i) := by
    rw [mul_comm W.card,pow_mul,pow_mul 2 2]
    exact (Finset.pow_card_le_prod W (fun b => b) (2^i) (fun b hb => (hW b hb).1.le)).trans
      ((Nat.le_of_dvd (Nat.centralBinom_pos _) dv).trans (Nat.centralBinom_le_four_pow _))
  exact_mod_cast (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hh

set_option maxHeartbeats 0 in
lemma dyadic_sum :
  let _hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (W : Finset ℕ) (_hco : ∀ p ∈ W, Nat.Prime p) (i : ℕ) (_hi : 1 ≤ i)
    (_hW : ∀ b ∈ W, 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)),
    ∑ b ∈ W, (1 / (b : ℝ)) ≤ 2 / i := by
  intro hi W hco i hi hW
  have hi' : (1 : ℝ) ≤ i := by exact_mod_cast hi
  have hc := dyadic_card W hco i hW
  have hpos : (0 : ℝ) < 2 ^ i := by positivity
  have hle : ∀ b ∈ W, 1 / (b : ℝ) ≤ 1 / (2 : ℝ) ^ i := by
    intro b hb
    have h1 : (2 : ℝ) ^ i < b := by exact_mod_cast (hW b hb).1
    exact one_div_le_one_div_of_le hpos h1.le
  have hsum := Finset.sum_le_card_nsmul W (fun b => 1 / (b : ℝ)) (1 / (2 : ℝ) ^ i) hle
  rw [nsmul_eq_mul] at hsum
  have hfin : (W.card : ℝ) * (1 / (2 : ℝ) ^ i) ≤ 2 / i := by
    rw [mul_one_div, div_le_div_iff₀ hpos (by linarith)]
    linarith
  exact le_trans hsum hfin

set_option maxHeartbeats 0 in
lemma dyadic_cover (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) :
    ∃ i, i ∈ Ico (2 ^ j) (2 ^ (j + 1)) ∧ 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) := by
  have hp1 : 1 ≤ 2 ^ 2 ^ j := Nat.one_le_two_pow
  have hx1 : 2 ^ 2 ^ j ≤ b - 1 := by omega
  have hx0 : b - 1 ≠ 0 := by omega
  have hA : 2 ^ Nat.log 2 (b - 1) ≤ b - 1 := Nat.pow_log_le_self 2 hx0
  have hB : b - 1 < 2 ^ (Nat.log 2 (b - 1) + 1) := Nat.lt_pow_succ_log_self (by norm_num) _
  have hi1 : 2 ^ j < Nat.log 2 (b - 1) + 1 :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp (lt_of_le_of_lt hx1 hB)
  have hi2 : Nat.log 2 (b - 1) < 2 ^ (j + 1) :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1 : ℕ) < 2)).mp
      (lt_of_le_of_lt hA (lt_of_lt_of_le (by omega) h2))
  exact ⟨Nat.log 2 (b - 1), Finset.mem_Ico.mpr ⟨by omega, hi2⟩, by omega, by omega⟩

set_option maxHeartbeats 0 in
lemma dyadic_split (j b : ℕ) (h1 : 2 ^ 2 ^ j < b) (h2 : b ≤ 2 ^ 2 ^ (j + 1)) (f : ℝ)
    (hf : 0 ≤ f) :
    f ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by
  obtain ⟨i, hI, hlt, hle⟩ := dyadic_cover j b h1 h2
  calc f = (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) := by rw [if_pos ⟨hlt, hle⟩]
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0) :=
      Finset.single_le_sum (f := fun i => if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then f else 0)
        (fun k _ => by split_ifs <;> linarith) hI

set_option maxHeartbeats 0 in
lemma superdyadic_sum (W : Finset ℕ) (hco : ∀ p ∈ W, Nat.Prime p) (j : ℕ)
    (hW : ∀ b ∈ W, 2 ^ 2 ^ j < b ∧ b ≤ 2 ^ 2 ^ (j + 1)) : ∑ b ∈ W, (1 / (b : ℝ)) ≤ 2 := by
  have hstep : ∀ b ∈ W, (1 / (b : ℝ)) ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := by
    intro b hb
    have hb1 : 0 ≤ 1 / (b : ℝ) := by positivity
    exact dyadic_split j b (hW b hb).1 (hW b hb).2 _ hb1
  have hsum : ∑ b ∈ W, (1 / (b : ℝ)) ≤ ∑ b ∈ W, ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) :=
    Finset.sum_le_sum hstep
  rw [Finset.sum_comm] at hsum
  have hblock : ∀ i ∈ Ico (2 ^ j) (2 ^ (j + 1)),
      ∑ b ∈ W, (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) ≤ 2 / 2 ^ j := by
    intro i hI
    have hI' : 2 ^ j ≤ i := (Finset.mem_Ico.mp hI).1
    have hpos : 1 ≤ i := le_trans Nat.one_le_two_pow hI'
    have hd := dyadic_sum (W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)))
      (fun p hp => hco p (mem_filter.mp hp).1) i hpos
      (fun b hb => (Finset.mem_filter.mp hb).2)
    rw [← Finset.sum_filter]
    have hcast : (2 : ℝ) ^ j ≤ (i : ℝ) := by exact_mod_cast hI'
    calc ∑ b ∈ W.filter (fun b => 2 ^ i < b ∧ b ≤ 2 ^ (i + 1)), (1 / (b : ℝ))
        ≤ 2 / (i : ℝ) := hd
      _ ≤ 2 / 2 ^ j := div_le_div_of_nonneg_left (by norm_num) (by positivity) hcast
  have hc : 2 ^ (j + 1) - 2 ^ j = 2 ^ j := by rw [pow_succ]; omega
  calc ∑ b ∈ W, (1 / (b : ℝ))
      ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), ∑ b ∈ W,
          (if 2 ^ i < b ∧ b ≤ 2 ^ (i + 1) then (1 / (b : ℝ)) else 0) := hsum
    _ ≤ ∑ i ∈ Ico (2 ^ j) (2 ^ (j + 1)), (2 / 2 ^ j : ℝ) := Finset.sum_le_sum hblock
    _ = 2 := by
      rw [Finset.sum_const, Nat.card_Ico, hc, nsmul_eq_mul]
      push_cast
      field_simp

set_option maxHeartbeats 0 in
lemma blk_sum :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W) (j : ℕ),
    ∑ b ∈ blk W j, (1 / (b : ℝ)) ≤ 2 := by
  intro Adm lo hi blk A N M W hadm j
  have hsub : blk W j ⊆ W := Finset.filter_subset _ _
  have hco : ∀ p ∈ blk W j, Nat.Prime p := fun p hp => (hadm.2.1.2 p (hsub hp)).2
  rcases Nat.eq_zero_or_pos j with hj | hj
  · subst hj
    have hlo0 : lo 0 = 0 := by unfold lo; rw [if_pos rfl]
    have hhi0 : hi 0 = 4 := by unfold hi; norm_num
    have empty : blk W 0 = ∅ := by
      apply eq_empty_of_forall_notMem
      intro b hb
      have hl := (hadm.2.1.2 b (hsub hb)).1
      have hu := (mem_filter.mp hb).2.2
      change b ≤ hi 0 at hu
      omega
    rw [empty,sum_empty]
    norm_num
  · have hlo : lo j = 2 ^ 2 ^ j := by unfold lo; rw [if_neg (by omega)]
    refine superdyadic_sum (blk W j) hco j (fun b hb => ?_)
    unfold blk at hb
    obtain ⟨_, hb1, hb2⟩ := Finset.mem_filter.mp hb
    rw [hlo] at hb1
    exact ⟨hb1, hb2⟩

set_option maxHeartbeats 0 in
lemma blk_sub :
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  ∀ (W : Finset ℕ) (j : ℕ),
    blk W j ⊆ W := by
  intro lo hi blk W j
  unfold blk
  exact Finset.filter_subset _ _

set_option maxHeartbeats 0 in
lemma blk_disj :
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  ∀ (W : Finset ℕ) (i j : ℕ) (_hij : i ≠ j),
    Disjoint (blk W i) (blk W j) := by
  intro lo hi blk W i j hij
  have key : ∀ p q : ℕ, p < q → Disjoint (blk W p) (blk W q) := by
    intro p q hpq
    rw [Finset.disjoint_left]
    intro b hbp hbq
    unfold blk at hbp hbq
    have h1 := (Finset.mem_filter.mp hbp).2.2
    have h2 := (Finset.mem_filter.mp hbq).2.1
    have hq : q ≠ 0 := by omega
    have hlo : lo q = 2 ^ 2 ^ q := by unfold lo; rw [if_neg hq]
    have hle : hi p ≤ lo q := by
      rw [hlo]
      unfold hi
      have h3 : 2 ^ (p + 1) ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      exact Nat.pow_le_pow_right (by norm_num) h3
    omega
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

set_option maxHeartbeats 0 in
lemma blk_cover_aux1 :
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  ∀ (b : ℕ) (_hb : 1 ≤ b) (m : ℕ),
    b ≤ 2 ^ 2 ^ (m + 1) → ∃ j, j < m + 1 ∧ lo j < b ∧ b ≤ hi j := by
  intro lo hi b hb m
  induction m with
  | zero =>
    intro hm
    refine ⟨0, by norm_num, ?_, hm⟩
    show (if (0 : ℕ) = 0 then 0 else 2 ^ 2 ^ 0) < b
    rw [if_pos rfl]
    omega
  | succ m ih =>
    intro hm
    by_cases h : b ≤ 2 ^ 2 ^ (m + 1)
    · obtain ⟨j, hj, h1, h2⟩ := ih h
      exact ⟨j, by omega, h1, h2⟩
    · refine ⟨m + 1, by omega, ?_, hm⟩
      unfold lo
      rw [if_neg (by omega)]
      omega

set_option maxHeartbeats 0 in
lemma blk_cover :
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  ∀ (W : Finset ℕ) (n : ℕ) (_hn : 1 ≤ n) (_hW : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n),
    ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j := by
  intro lo hi blk W n hn hW b hb

  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨j, hj, h1, h2⟩ := blk_cover_aux1 b (hW b hb).1 m (hW b hb).2
  exact ⟨j, hj, by unfold blk; exact Finset.mem_filter.mpr ⟨hb, h1, h2⟩⟩

set_option maxHeartbeats 0 in
lemma blk_card :
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  ∀ (W : Finset ℕ) (_pr : ∀ p ∈ W, 13 < p ∧ Nat.Prime p) (j : ℕ),
    1 + 3 * (blk W j).card ≤ hi j := by
  intro lo hi blk W pr j
  have good (p) (hp : p ∈ blk W j) : 13 < p ∧ p ≤ hi j ∧ ¬2 ∣ p ∧ ¬3 ∣ p := by
    obtain ⟨hl,pp⟩ := pr p (mem_filter.mp hp).1
    refine ⟨hl,(mem_filter.mp hp).2.2,?_,?_⟩
    · exact fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two pp).mp d; omega
    exact fun d => by have := (Nat.prime_dvd_prime_iff_eq Nat.prime_three pp).mp d; omega
  have small : (blk W j).card ≤ (Icc 1 ((hi j - 1)/3)).card := by
    apply card_le_card_of_injOn (fun p => p/3)
    · intro p hp
      have := good p hp
      rw [mem_coe,mem_Icc]
      dsimp only
      omega
    intro p hp q hq h
    have := good p hp
    have := good q hq
    dsimp only at h
    omega
  rw [Nat.card_Icc] at small
  have : 0 < hi j := Nat.two_pow_pos _
  omega

set_option maxHeartbeats 0 in
lemma prod_blk :
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  ∀ (W : Finset ℕ) (n : ℕ) (_hcov : ∀ b ∈ W, ∃ j, j < n ∧ b ∈ blk W j)
    (f : ℕ → ℝ),
    ∏ j ∈ range n, ∏ b ∈ blk W j, f b = ∏ b ∈ W, f b := by
  intro lo hi blk W n hcov f
  have hU : (range n).biUnion (blk W) = W := by
    ext b
    constructor
    · intro hb
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hb
      exact blk_sub W j hj
    · intro hb
      obtain ⟨j, hj, hbj⟩ := hcov b hb
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_range.mpr hj, hbj⟩
  have hdisj : ((range n : Finset ℕ) : Set ℕ).PairwiseDisjoint (blk W) :=
    fun i _ j _ hij => blk_disj W i j hij
  conv_rhs => rw [← hU]
  rw [Finset.prod_biUnion hdisj]

/- ## Block N: numerics -/

set_option maxHeartbeats 0 in
lemma pow_fact_le (s : ℝ) (hs : 0 ≤ s) (q0 q : ℕ) (h0 : 2 * s ≤ q0) (hq : q0 ≤ q) :
    s ^ q / (q.factorial : ℝ) ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base =>
    have h := Real.pow_div_factorial_le_exp s hs q0
    have e : Real.exp s * 2 ^ q0 / 2 ^ q0 = Real.exp s := by field_simp
    rw [e]
    exact h
  | succ q hq ih =>
    have hfac : s ^ (q + 1) / ((q + 1).factorial : ℝ) = s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1)) := by
      rw [Nat.factorial_succ]
      push_cast
      field_simp
      ring
    have hqR : (q0 : ℝ) ≤ q := by exact_mod_cast hq
    have hratio : s / ((q : ℝ) + 1) ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have hnn : 0 ≤ s / ((q : ℝ) + 1) := by positivity
    have hE : 0 ≤ Real.exp s * 2 ^ q0 / 2 ^ q := by positivity
    rw [hfac]
    calc s ^ q / (q.factorial : ℝ) * (s / ((q : ℝ) + 1))
        ≤ (Real.exp s * 2 ^ q0 / 2 ^ q) * (1 / 2) := mul_le_mul ih hratio hnn hE
      _ = Real.exp s * 2 ^ q0 / 2 ^ (q + 1) := by
        rw [pow_succ]
        field_simp

set_option maxHeartbeats 0 in
lemma geom_tail (n : ℕ) : ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) ≤ 1 / 3 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have key : ∑ j ∈ range (n + 1), (1 / 4 : ℝ) ^ (n + 1 - j)
        = 1 / 4 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) + 1 / 4 := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      congr 1
      · apply Finset.sum_congr rfl
        intro j hj
        rw [Finset.mem_range] at hj
        have hsub : n + 1 - j = (n - j) + 1 := by omega
        rw [hsub, pow_succ]
        ring
      · simp
    rw [key]
    linarith

set_option maxHeartbeats 0 in
lemma ratio_term :
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (s G : ℝ) (_hs : 0 ≤ s) (q0 a n j : ℕ) (_h0 : 2 * s ≤ q0)
    (_ha1 : q0 ≤ 2 * a + 1) (_ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)),
    s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
  intro mm s G hs q0 a n j h0 ha1 ha2
  have hmm : mm a n j + 1 = 2 * a + 2 * (n - j) + 1 := by unfold mm; omega
  have hq : q0 ≤ mm a n j + 1 := by unfold mm; omega
  have h1 := pow_fact_le s hs q0 (mm a n j + 1) h0 hq
  have hE : Real.exp s * Real.exp ((G + 1) * s) = Real.exp ((G + 2) * s) := by
    rw [← Real.exp_add]
    ring_nf
  have hpos : 0 ≤ Real.exp ((G + 1) * s) := (Real.exp_pos _).le
  have h4 : (4 : ℝ) ^ (n - j) = 2 ^ (2 * (n - j)) := by
    rw [pow_mul]
    norm_num
  have hpow : (2 : ℝ) ^ (mm a n j + 1) = 2 ^ (2 * a) * 2 * 4 ^ (n - j) := by
    rw [hmm, h4]
    ring
  calc s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ (Real.exp s * 2 ^ q0 / 2 ^ (mm a n j + 1)) * Real.exp ((G + 1) * s) :=
        mul_le_mul_of_nonneg_right h1 hpos
    _ = (Real.exp s * Real.exp ((G + 1) * s)) * 2 ^ q0 / 2 ^ (mm a n j + 1) := by ring
    _ = Real.exp ((G + 2) * s) * 2 ^ q0 / 2 ^ (mm a n j + 1) := by rw [hE]
    _ ≤ 2 ^ (2 * a) / 2 ^ (mm a n j + 1) := by gcongr
    _ = 1 / 2 * (1 / 4 : ℝ) ^ (n - j) := by
      rw [hpow, one_div_pow]
      field_simp

set_option maxHeartbeats 0 in
lemma ratio_sum :
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (s G : ℝ) (_hs : 0 ≤ s) (q0 a n : ℕ) (_h0 : 2 * s ≤ q0) (_ha1 : q0 ≤ 2 * a + 1)
    (_ha2 : Real.exp ((G + 2) * s) * 2 ^ q0 ≤ 2 ^ (2 * a)),
    ∑ j ∈ range n, s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s) ≤
      1 / 2 := by
  intro mm s G hs q0 a n h0 ha1 ha2
  calc ∑ j ∈ range n, s ^ (mm a n j + 1) / ((mm a n j + 1).factorial : ℝ) * Real.exp ((G + 1) * s)
      ≤ ∑ j ∈ range n, 1 / 2 * (1 / 4 : ℝ) ^ (n - j) :=
        Finset.sum_le_sum (fun j _ => ratio_term s G hs q0 a n j h0 ha1 ha2)
    _ = 1 / 2 * ∑ j ∈ range n, (1 / 4 : ℝ) ^ (n - j) := by rw [Finset.mul_sum]
    _ ≤ 1 / 2 * (1 / 3) := mul_le_mul_of_nonneg_left (geom_tail n) (by norm_num)
    _ ≤ 1 / 2 := by norm_num

set_option maxHeartbeats 0 in
lemma exists_n (y : ℕ) (hy : 2 ≤ y) : ∃ n : ℕ, 1 ≤ n ∧ y ≤ 2 ^ 2 ^ n ∧ 2 ^ 2 ^ n ≤ y ^ 2 := by
  classical
  have h1 : y ≤ 2 ^ y := (@Nat.lt_two_pow_self y).le
  have hex : ∃ n, y ≤ 2 ^ 2 ^ n := ⟨y, le_trans h1 (Nat.pow_le_pow_right (by norm_num) h1)⟩
  have hspec : y ≤ 2 ^ 2 ^ (Nat.find hex) := Nat.find_spec hex
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0] at hspec
    norm_num at hspec
    have hy2 : y = 2 := by omega
    subst hy2
    exact ⟨1, le_refl _, by norm_num, by norm_num⟩
  · obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := ⟨Nat.find hex - 1, by omega⟩
    have hmin : ¬ y ≤ 2 ^ 2 ^ k := Nat.find_min hex (by omega)
    have hlt : 2 ^ 2 ^ k < y := not_le.mp hmin
    rw [hk] at hspec
    refine ⟨k + 1, by omega, hspec, ?_⟩
    have heq : 2 ^ 2 ^ (k + 1) = (2 ^ 2 ^ k) ^ 2 := by rw [← pow_mul, ← pow_succ]
    rw [heq]
    exact Nat.pow_le_pow_left hlt.le 2

set_option maxHeartbeats 0 in
lemma eps_sum :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W) (n q0 a : ℕ)
    (_h0 : 2 * (2 * (A.card : ℝ)) ≤ q0) (_ha1 : q0 ≤ 2 * a + 1)
    (_ha2 : Real.exp (((A.card : ℝ) + 2) * (2 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)),
    ∑ j ∈ range n, dens A.card (blk W j) (cE (mm a n j)) /
        ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) ≤ 1 / 2 := by
  intro Adm dens cE lo hi blk mm A N M W hadm n q0 a h0 ha1 ha2
  refine le_trans (Finset.sum_le_sum fun j _ =>
    (block_eps A N M W hadm (blk W j) (blk_sub W j) (blk_sum A N M W hadm j) (mm a n j)).2) ?_
  exact ratio_sum (2 * (A.card : ℝ)) (A.card : ℝ) (by positivity) q0 a n h0 ha1 ha2

set_option maxHeartbeats 0 in
lemma main_part :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let dens (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, c S.card * ∏ b ∈ S, (g / (b : ℝ))
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W) (n q0 a : ℕ)
    (_hn : 1 ≤ n) (_hWn : ∀ b ∈ W, b ≤ 2 ^ 2 ^ n)
    (_h0 : 2 * (2 * (A.card : ℝ)) ≤ q0) (_ha1 : q0 ≤ 2 * a + 1)
    (_ha2 : Real.exp (((A.card : ℝ) + 2) * (2 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a)),
    1 / 2 * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) ≤
      ∏ j ∈ range n, dens A.card (blk W j) (cU (mm a n j))
        - ∑ j ∈ range n, ∏ i ∈ range n,
            dens A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i)) := by
  intro Adm dens cU cE lo hi blk mm A N M W hadm n q0 a hn hWn h0 ha1 ha2
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, hWn b hb⟩
  have hcov := blk_cover W n hn hn'
  have hWeq : ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ)) =
      ∏ j ∈ range n, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) :=
    (prod_blk W n hcov _).symm
  have hV : ∀ j, 0 < ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) := fun j =>
    (block_V A N M W hadm (blk W j) (blk_sub W j) (mm a n j) (mm_even a n j)).1
  have hsg : ∀ j, ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)) ≤
      dens A.card (blk W j) (cU (mm a n j)) := fun j =>
    (block_V A N M W hadm (blk W j) (blk_sub W j) (mm a n j) (mm_even a n j)).2
  have hε : ∀ j, 0 ≤ dens A.card (blk W j) (cE (mm a n j)) := fun j =>
    (block_eps A N M W hadm (blk W j) (blk_sub W j) (blk_sum A N M W hadm j) (mm a n j)).1
  have hmt := main_term n (fun j => dens A.card (blk W j) (cU (mm a n j)))
    (fun j => ∏ b ∈ blk W j, (1 - (A.card : ℝ) / (b : ℝ)))
    (fun j => dens A.card (blk W j) (cE (mm a n j))) hV hsg hε
    (eps_sum A N M W hadm n q0 a h0 ha1 ha2)
  have hkey : ∀ j, ∏ i ∈ range n, dens A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i))
      = ∏ i ∈ range n, (if i = j then dens A.card (blk W i) (cE (mm a n i))
          else dens A.card (blk W i) (cU (mm a n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  rw [hWeq, Finset.sum_congr rfl fun j _ => hkey j]
  exact hmt

set_option maxHeartbeats 0 in
lemma rem_part :
  let mass (g : ℝ) (P : Finset ℕ) (c : ℕ → ℝ) : ℝ :=
    ∑ S ∈ P.powerset, |c S.card| * g ^ S.card
  let cU (m : ℕ) (i : ℕ) : ℝ := if i ≤ m then (-1) ^ i else 0
  let cE (m : ℕ) (i : ℕ) : ℝ := if i = m + 1 then 1 else 0
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  let mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  ∀ (A : Finset ℕ) (W : Finset ℕ) (_hc : A.card = 3) (_pr : ∀ p ∈ W, 13 < p ∧ Nat.Prime p) (y n a : ℕ) (_hny : 2 ^ 2 ^ n ≤ y ^ 2),
    ∏ j ∈ range n, mass A.card (blk W j) (cU (mm a n j))
        + ∑ j ∈ range n, ∏ i ∈ range n,
            mass A.card (blk W i) (if i = j then cE (mm a n i) else cU (mm a n i)) ≤
      (y : ℝ) ^ (4 * 1 * (2 * a + 5)) := by
  intro mass cU cE lo hi blk mm A W hc pr y n a hny
  have hg : (0 : ℝ) ≤ (A.card : ℝ) := Nat.cast_nonneg _
  have hkey : ∀ j, ∏ i ∈ range n, mass A.card (blk W i)
      (if i = j then cE (mm a n i) else cU (mm a n i)) =
      ∏ i ∈ range n, (if i = j then mass A.card (blk W i) (cE (mm a n i))
          else mass A.card (blk W i) (cU (mm a n i))) := by
    intro j
    apply Finset.prod_congr rfl
    intro i _
    split_ifs <;> rfl
  simp only [hkey]
  have hP := prod_add_ge n (fun j => mass A.card (blk W j) (cU (mm a n j)))
    (fun j => mass A.card (blk W j) (cE (mm a n j)))
    (fun j => mass_nonneg _ hg _ _) (fun j => mass_nonneg _ hg _ _)
  refine le_trans hP ?_
  have h1 : ∏ j ∈ range n, (mass A.card (blk W j) (cU (mm a n j)) + mass A.card (blk W j) (cE (mm a n j)))
      ≤ ∏ j ∈ range n, (1 + (A.card : ℝ) * ((blk W j).card : ℝ)) ^ (mm a n j + 1) := by
    apply Finset.prod_le_prod
    · intro j _
      exact add_nonneg (mass_nonneg _ hg _ _) (mass_nonneg _ hg _ _)
    · intro j _
      exact mass_le _ hg _ _
  have h2 := rem_bound A.card a n (blk W) (fun j => by rw [hc]; exact blk_card W pr j)
  have h3 : ((2 : ℝ) ^ 2 ^ n) ^ (2 * 1 * (2 * a + 5)) ≤
      (y : ℝ) ^ (4 * 1 * (2 * a + 5)) := by
    have hny' : (2 : ℝ) ^ 2 ^ n ≤ (y : ℝ) ^ 2 := by exact_mod_cast hny
    calc ((2 : ℝ) ^ 2 ^ n) ^ (2 * 1 * (2 * a + 5))
        ≤ ((y : ℝ) ^ 2) ^ (2 * 1 * (2 * a + 5)) :=
          pow_le_pow_left₀ (by positivity) hny' _
      _ = (y : ℝ) ^ (4 * 1 * (2 * a + 5)) := by
          rw [← pow_mul]
          congr 1
          ring
  exact le_trans h1 (le_trans h2 h3)

set_option maxHeartbeats 0 in
lemma core :
  let Adm (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) : Prop :=
    (∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) ∧ ((W : Set ℕ).Pairwise Nat.Coprime ∧ (∀ p ∈ W, 13 < p ∧ Nat.Prime p)) ∧ ∀ b ∈ W, N < b ∧ Nat.Coprime M b
  let lo (j : ℕ) : ℕ := if j = 0 then 0 else 2 ^ 2 ^ j
  let hi (j : ℕ) : ℕ := 2 ^ 2 ^ (j + 1)
  let _blk (W : Finset ℕ) (j : ℕ) : Finset ℕ := W.filter (fun b => lo j < b ∧ b ≤ hi j)
  let _mm (a n j : ℕ) : ℕ := 2 * (a + (n - j))
  let sift (A : Finset ℕ) (M : ℕ) (W : Finset ℕ) (x : ℕ) : Finset ℕ :=
    (Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k)
  ∀ (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (_hadm : Adm A N M W) (_hc : A.card = 3) (y n q0 a : ℕ)
    (_hWy : ∀ b ∈ W, b ≤ y) (_hn : 1 ≤ n) (_hyn : y ≤ 2 ^ 2 ^ n) (_hny : 2 ^ 2 ^ n ≤ y ^ 2)
    (_h0 : 2 * (2 * (A.card : ℝ)) ≤ q0) (_ha1 : q0 ≤ 2 * a + 1)
    (_ha2 : Real.exp (((A.card : ℝ) + 2) * (2 * (A.card : ℝ))) * 2 ^ q0 ≤ 2 ^ (2 * a))
    (x : ℕ),
    1 / 2 * x * ∏ b ∈ W, (1 - (A.card : ℝ) / (b : ℝ))
        - (y : ℝ) ^ (4 * 1 * (2 * a + 5)) ≤
      ((sift A M W x).card : ℝ) := by
  intro Adm lo hi blk mm sift A N M W hadm hc y n q0 a hWy hn hyn hny h0 ha1 ha2 x
  have hn' : ∀ b ∈ W, 1 ≤ b ∧ b ≤ 2 ^ 2 ^ n := fun b hb =>
    ⟨by have := (hadm.2.2 b hb).1; omega, le_trans (hWy b hb) hyn⟩
  have hcov := blk_cover W n hn hn'
  have hS := sieve_lower A N M W hadm (blk W) n (blk_sub W) (blk_disj W) hcov
    (fun j => mm a n j) (fun j => mm_even a n j) x
  have hMP := main_part A N M W hadm n q0 a hn (fun b hb => le_trans (hWy b hb) hyn) h0 ha1 ha2
  have hR := rem_part A W hc hadm.2.1.2 y n a hny
  have hx : (0 : ℝ) ≤ (x : ℝ) := Nat.cast_nonneg x
  have hxM := mul_le_mul_of_nonneg_left hMP hx
  linarith

set_option maxHeartbeats 0 in
set_option maxRecDepth 16000 in
theorem brun (A : Finset ℕ) (N M : ℕ) (W : Finset ℕ) (y x : ℕ)
    (hA : ∃ t : ℕ, A ⊆ Icc (t+1) (t+N)) (hc : A.card = 3)
    (hW : (W : Set ℕ).Pairwise Nat.Coprime) (pr : ∀ p ∈ W, 13 < p ∧ Nat.Prime p)
    (hb : ∀ b ∈ W, N < b ∧ Nat.Coprime M b) (hy : 2 ≤ y) (hyW : ∀ b ∈ W, b ≤ y) :
    1 / 2 * x * ∏ b ∈ W, (1 - 3 / (b : ℝ)) - (y : ℝ)^260 ≤
      (((Icc 1 x).filter (fun k => ∀ b ∈ W, ∀ a ∈ A, ¬ b ∣ a + M * k)).card : ℝ) := by

  obtain ⟨n,hn,hu,hl⟩ := exists_n y hy
  have ha : Real.exp (((A.card : ℝ) + 2) * (2 * (A.card : ℝ))) * 2 ^ 12 ≤ 2 ^ (2 * 30) := by
    rw [hc]
    push_cast
    rw [show ((3:ℝ)+2)*(2*3) = (30:ℕ) * 1 by norm_num,Real.exp_nat_mul]
    have h := pow_le_pow_left₀ (Real.exp_pos 1).le (show Real.exp 1 ≤ 3 by linarith [Real.exp_one_lt_d9]) 30
    apply le_trans (mul_le_mul_of_nonneg_right h (by positivity))
    exact_mod_cast (show (3:ℕ)^30*2^12 ≤ 2^(2*30) by decide +kernel)
  have hh := core A N M W ⟨hA,⟨hW,pr⟩,hb⟩ hc y n 12 30 hyW hn hu hl (by rw [hc]; norm_num)
    (by decide) ha x
  rw [hc] at hh
  push_cast at hh
  apply le_trans _ hh
  exact sub_le_sub_left (pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ y by omega))
    (by decide : 4 * 1 * (2*30+5) ≤ 260)) _

-- Adapted from @sebastianbachmaier's Mertens bound in Erdos1141, Apache 2.0.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/091b27e927cbbb9a88f4441219470243967a4669/proofs/Erdos1141.erdos_1141.variants.mertens_third.lean#L3-L223 (via LTS Wiki)
open Real in
set_option maxHeartbeats 0 in
lemma mertens (m : ℕ) (hm : 64 ≤ m) :
    1 / (3 * Real.log m) ≤ ∏ p ∈ (range (m+1)).filter Nat.Prime, (1 - 1 / (p:ℝ)) := by
  let Sm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, log p / p
  let Lm (n : ℕ) : ℝ := ∑ p ∈ (range (n + 1)).filter Nat.Prime, -log (1 - 1 / (p:ℝ))
  let Qm (n : ℕ) : ℝ := ∏ p ∈ (range (n + 1)).filter Nat.Prime, (1 - 1 / (p:ℝ))
  let cM : ℝ := 2 * log 2 - 1 + 1 / 12
  let Hm (n : ℕ) : ℝ := Lm n - log (log n) + (cM - Sm n) / log n + 1 / n

  have Sm_succ (n : ℕ) : Sm (n+1) = Sm n + if (n+1).Prime then log (n+1) / (n+1) else 0 := by
    unfold Sm; rw [range_add_one, filter_insert]; split_ifs <;> simp [add_comm]

  have Lm_succ (n : ℕ) : Lm (n+1) = Lm n + if (n+1).Prime then -log (1 - 1 / (n+1)) else 0 := by
    unfold Lm; rw [range_add_one, filter_insert]; split_ifs <;> simp [add_comm]

  have Qm_anti (n m : ℕ) (h : n ≤ m) : Qm m ≤ Qm n :=
    prod_anti_set_of_le_one (fun x => by simp [Nat.cast_inv_le_one]) (fun x => by simp)
      (filter_subset_filter _ (range_mono (by omega)))

  have Qm_eq_exp (n : ℕ) : Qm n = exp (-Lm n) := by
    unfold Qm Lm; rw [← sum_neg_distrib, Real.exp_sum]
    refine prod_congr rfl fun p hp => ?_
    have : (1:ℝ) < p := by exact_mod_cast (mem_filter.1 hp).2.one_lt
    rw [neg_neg, exp_log (by rw [sub_pos, div_lt_one] <;> linarith)]

  have log_fact_le (t : ℕ) (ht : 1 ≤ t) :
      log (t.factorial) ≤ ((t:ℝ)+1) * log t - t + 1 := by
    induction t, ht using Nat.le_induction with
    | base => simp
    | succ t ht ih =>
      have htp : (0:ℝ) < t := by exact_mod_cast ht
      rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
      have h1 := Real.one_sub_inv_le_log_of_pos (x := ((t:ℝ)+1)/t) (by positivity)
      rw [Real.log_div (by positivity) (by positivity), inv_div] at h1
      have h2 : 1 - (t:ℝ) / (t+1) = 1 / (t+1) := by field_simp; ring
      rw [h2] at h1
      have h3 : 1 ≤ ((t:ℝ)+1) * (log (t+1) - log t) := by
        rw [div_le_iff₀ (by positivity)] at h1; linarith
      push_cast
      nlinarith

  have sum_div_log_le (t : ℕ) :
      ∑ p ∈ (range (t+1)).filter Nat.Prime, ((t / p : ℕ) : ℝ) * log p ≤ log (t.factorial) := by
    rw [Real.log_nat_eq_sum_factorization, Finsupp.sum]
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (s := (range (t+1)).filter Nat.Prime) ?_ ?_)
    · apply sum_le_sum
      intro p hp
      have hpp := (mem_filter.mp hp).2
      have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
      apply mul_le_mul_of_nonneg_right _ (Real.log_natCast_nonneg p)
      rw [Nat.factorization_factorial hpp (Nat.lt_succ_of_le (Nat.log_le_self p t))]
      have h1 : 1 ∈ Ico 1 (t+1) := by
        simp only [mem_Ico]; have := hpp.two_le; omega
      have := Finset.single_le_sum (f := fun i => t / p ^ i) (fun _ _ => Nat.zero_le _) h1
      simp only [pow_one] at this
      exact_mod_cast this
    · intro p hp
      have hpp := (mem_filter.mp hp).2
      have hpt : p ≤ t := Nat.lt_succ_iff.mp (mem_range.mp (mem_filter.mp hp).1)
      rw [Nat.support_factorization, Nat.mem_primeFactors]
      exact ⟨hpp, Nat.dvd_factorial hpp.pos hpt, Nat.factorial_ne_zero t⟩
    · intro p _ _
      exact mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p)

  have mertens1 (t : ℕ) (ht : 64 ≤ t) : Sm t ≤ log t + cM := by
    have htr : (64:ℝ) ≤ t := by exact_mod_cast ht
    have h1 : (t:ℝ) * Sm t ≤ ∑ p ∈ (range (t+1)).filter Nat.Prime,
        (((t / p : ℕ) : ℝ) * log p + log p) := by
      unfold Sm; rw [mul_sum]
      refine sum_le_sum fun p hp => ?_
      have hpp := (mem_filter.mp hp).2
      have : (t:ℝ) ≤ p * ((t / p : ℕ) + 1) := by exact_mod_cast (Nat.lt_mul_div_succ t hpp.pos).le
      have hp2 : (0:ℝ) < p := by exact_mod_cast hpp.pos
      rw [← mul_div_assoc, div_le_iff₀ hp2]
      nlinarith [Real.log_natCast_nonneg p]
    rw [sum_add_distrib] at h1
    have h2 := sum_div_log_le t
    have h3 := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg t)
    rw [Chebyshev.theta_eq_sum_primesLE_log, Nat.primesLE_eq_filter_range,
      show (4:ℝ) = 2^2 by norm_num, Real.log_pow, Nat.cast_ofNat] at h3
    have h4 := log_fact_le t (by omega)
    have h5 := Real.log_le_sub_one_of_pos (x := t / 64) (by positivity)
    rw [Real.log_div (by positivity) (by norm_num), show (64:ℝ) = 2^6 by norm_num, Real.log_pow,
      Nat.cast_ofNat] at h5
    have := Real.log_two_lt_d9
    have htp : (0:ℝ) < t := by linarith
    have key : (t:ℝ) * Sm t ≤ t * (log t + cM) := by
      unfold cM; nlinarith
    exact le_of_mul_le_mul_left key htp

  have key_ineq (a b u : ℝ) (ha : 0 < a) (hab : a < b) (hu : -a ≤ u) :
      u / b - log b ≤ u / a - log a := by
    have hb : 0 < b := by linarith
    have h1 := Real.one_sub_inv_le_log_of_pos (x := b / a) (by positivity)
    rw [Real.log_div hb.ne' ha.ne', inv_div] at h1
    have e1 : u / b - u / a = -(u * (b - a)) / (a * b) := by field_simp; ring
    have e2 : 1 - a / b = (b - a) / b := by field_simp
    have h2 : -(u * (b - a)) / (a * b) ≤ (b - a) / b := by
      rw [div_le_div_iff₀ (by positivity) hb]
      have : 0 < b - a := by linarith
      have : -u * (b - a) ≤ a * (b - a) := mul_le_mul_of_nonneg_right (by linarith) this.le
      nlinarith
    linarith

  have H_step (m : ℕ) (hm : 64 ≤ m) : Hm (m+1) ≤ Hm m := by
    have hS := mertens1 m hm
    have hmr : (64:ℝ) ≤ m := by exact_mod_cast hm
    have ha : 0 < log m := log_pos (by linarith)
    have hab : log m < log (m+1) := log_lt_log (by linarith) (by linarith)
    have hb : 0 < log (m+1) := by linarith
    have K := key_ineq _ _ (cM - Sm m) ha hab (by linarith)
    have hD : -log (1 - 1 / ((m:ℝ)+1)) ≤ 1 / m := by
      have e : 1 - 1 / ((m:ℝ)+1) = ((m:ℝ)+1)⁻¹ * m := by field_simp; ring
      have := Real.log_le_sub_one_of_pos (x := ((m:ℝ)+1) / m) (by positivity)
      rw [e, Real.log_mul (by positivity) (by positivity), Real.log_inv]
      rw [Real.log_div (by positivity) (by positivity)] at this
      have e2 : ((m:ℝ)+1) / m - 1 = 1 / m := by field_simp; ring
      linarith
    have : 1 / ((m:ℝ)+1) ≤ 1 / m := one_div_le_one_div_of_le (by linarith) (by linarith)
    unfold Hm
    rw [Lm_succ, Sm_succ]
    push_cast
    split_ifs
    · have eb : (cM - (Sm m + log (m+1) / (m+1))) / log (m+1)
          = (cM - Sm m) / log (m+1) - 1 / (m+1) := by
        field_simp; ring
      rw [eb]; linarith
    · simp only [add_zero]; linarith

  have H_le (n : ℕ) (hn : 64 ≤ n) : Hm n ≤ Hm 64 :=
    Nat.le_induction le_rfl (fun n hn ih => (H_step n hn).trans ih) n hn

  have log_ge (p q m : ℕ) (hq : 0 < q) (h : 2 ^ m ≤ p ^ q) :
      (m:ℝ) / q * log 2 ≤ log p := by
    have hq' : (0:ℝ) < q := by exact_mod_cast hq
    have : (m:ℝ) * log 2 ≤ q * log p := by
      rw [← Real.log_pow, ← Real.log_pow]
      apply Real.log_le_log (by positivity)
      exact_mod_cast h
    rw [div_mul_eq_mul_div, div_le_iff₀ hq']
    linarith

  have filt64 : (range 65).filter Nat.Prime =
      {2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61} := by decide

  have Q64 : Qm 64 = 770527199232000/5855632691117327 := by
    unfold Qm; rw [filt64]; norm_num [prod_insert]

  have S64 : (419/100 : ℝ) * log 2 ≤ Sm 64 := by
    have := log_ge 3 2 3 (by decide) (by decide)
    have := log_ge 5 4 9 (by decide) (by decide)
    have := log_ge 7 4 11 (by decide) (by decide)
    have := log_ge 11 3 10 (by decide) (by decide)
    have := log_ge 13 3 11 (by decide) (by decide)
    have := log_ge 17 1 4 (by decide) (by decide)
    have := log_ge 19 1 4 (by decide) (by decide)
    have := log_ge 23 2 9 (by decide) (by decide)
    have := log_ge 29 4 19 (by decide) (by decide)
    have := log_ge 31 4 19 (by decide) (by decide)
    have := log_ge 37 1 5 (by decide) (by decide)
    have := log_ge 41 3 16 (by decide) (by decide)
    have := log_ge 43 3 16 (by decide) (by decide)
    have := log_ge 47 2 11 (by decide) (by decide)
    have := log_ge 53 3 17 (by decide) (by decide)
    have := log_ge 59 4 23 (by decide) (by decide)
    have := log_ge 61 4 23 (by decide) (by decide)
    have := Real.log_two_gt_d9
    unfold Sm; rw [filt64]
    norm_num [sum_insert] at *
    linarith

  have H64 : Hm 64 ≤ log 3 - 1 := by
    have hL : Lm 64 = -log (Qm 64) := by
      rw [Qm_eq_exp, Real.log_exp]; ring
    have hl2 := Real.log_two_gt_d9
    have hl2' := Real.log_two_lt_d9
    have hℓ : log 64 = 6 * log 2 := by
      rw [show (64:ℝ) = 2^6 by norm_num, Real.log_pow]; norm_num
    have hℓpos : 0 < log 64 := by rw [hℓ]; linarith
    have hS := S64
    have hX : (cM - Sm 64) / log 64 ≤ 0.44 - 1 - 1/64 := by
      rw [div_le_iff₀ hℓpos]; unfold cM; rw [hℓ]; linarith
    have hE : exp 0.44 ≤ 3 * log 64 * (770527199232000/5855632691117327) := by
      have e : exp (0.44:ℝ) = exp 0.055 ^ 8 := by rw [← Real.exp_nat_mul]; norm_num
      have h1 : exp 0.055 ≤ 1 / (1 - 0.055) :=
        Real.exp_bound_div_one_sub_of_interval (by norm_num) (by norm_num)
      have h2 : exp 0.055 ^ 8 ≤ (1 / (1 - 0.055)) ^ 8 :=
        pow_le_pow_left₀ (Real.exp_pos _).le h1 8
      rw [e, hℓ]
      norm_num at h2 ⊢
      linarith
    have hlog : (0.44:ℝ) ≤ log 3 + log (log 64) + log (770527199232000/5855632691117327) := by
      have := Real.log_le_log (Real.exp_pos _) hE
      rw [Real.log_exp, Real.log_mul (by positivity) (by norm_num),
        Real.log_mul (by norm_num) hℓpos.ne'] at this
      exact this
    unfold Hm
    rw [hL, Q64]
    simp only [Nat.cast_ofNat]
    linarith

  have big (n : ℕ) (hn : 64 ≤ n) : 1 / (3 * log n) ≤ Qm n := by
    have hH := (H_le n hn).trans H64
    have hS := mertens1 n hn
    have hnr : (64:ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < log n := log_pos (by linarith)
    have : -1 ≤ (cM - Sm n) / log n := by rw [le_div_iff₀ hl]; linarith
    have : 0 ≤ 1 / (n:ℝ) := by positivity
    unfold Hm at hH
    rw [Qm_eq_exp, ← log_le_iff_le_exp (by positivity), one_div, Real.log_inv,
      Real.log_mul (by norm_num) hl.ne']
    linarith
  exact big m hm


lemma prod_compare (m : ℕ) (hm : 13 ≤ m) :
    (∏ p ∈ (range (m+1)).filter Nat.Prime, (1 - 1 / (p:ℝ)))^3 ≤
    (2 - 12 / (m:ℝ)) * ∏ p ∈ (range (m+1)).filter (fun p => 13 < p ∧ p.Prime),
      (1 - 3 / (p:ℝ)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    rw [show (range (13+1)).filter Nat.Prime = {2,3,5,7,11,13} by decide,
        show (range (13+1)).filter (fun p => 13 < p ∧ p.Prime) = ∅ by decide]
    norm_num
  | succ m hm ih =>
    have hr : (13:ℝ) ≤ m := by exact_mod_cast hm
    have hg : (0:ℝ) < m := by linarith
    have pos : 0 ≤ ∏ p ∈ (range (m+1)).filter (fun p => 13 < p ∧ p.Prime),
        (1 - 3 / (p:ℝ)) := by
      apply prod_nonneg
      intro p hp
      have hh : (13:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
      rw [sub_nonneg,div_le_iff₀ (by linarith)]
      linarith
    have s : 13 < m+1 := by omega
    rw [range_add_one,filter_insert,filter_insert]
    by_cases h : (m+1).Prime
    · simp only [s,h, and_self, if_true,prod_insert,mem_filter,mem_range,lt_self_iff_false,
        false_and,not_false_eq_true,mul_pow,Nat.cast_add,Nat.cast_one]
      have h0 : 0 ≤ 1 - 1/((m:ℝ)+1) := by
        rw [sub_nonneg,div_le_iff₀ (by linarith)]; linarith
      have he : (1 - 1/((m:ℝ)+1))^3 * (2-12/(m:ℝ)) ≤
          (2-12/((m:ℝ)+1))*(1-3/((m:ℝ)+1)) := by
        field_simp
        nlinarith [sq_nonneg ((m:ℝ)-13),mul_nonneg hg.le (sq_nonneg (m:ℝ))]
      exact (mul_le_mul_of_nonneg_left ih (pow_nonneg h0 3)).trans (by
        rw [← mul_assoc,← mul_assoc]
        exact mul_le_mul_of_nonneg_right he pos)
    simp only [h, and_false,if_false,Nat.cast_add,Nat.cast_one]
    exact ih.trans (mul_le_mul_of_nonneg_right (sub_le_sub_left
      (div_le_div_of_nonneg_left (by norm_num) hg (by linarith)) _) pos)

lemma volume (r : ℕ) (hr : 6 ≤ r) :
    1 ≤ 54 * (r:ℝ)^3 * ∏ p ∈ (range (2^r+1)).filter (fun p => 13 < p ∧ p.Prime),
      (1 - 3 / (p:ℝ)) := by
  have h64 : 64 ≤ 2^r := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  have h := mertens (2^r) h64
  rw [Nat.cast_pow,Nat.cast_ofNat,Real.log_pow] at h
  have r0 : (0:ℝ) < r := by positivity
  have h' := (one_div_le_one_div_of_le
    (by have := Real.log_two_gt_d9; positivity : (0:ℝ) < 3 * (r * Real.log 2))
    (show (3:ℝ) * (r * Real.log 2) ≤ 3 * r by nlinarith [Real.log_two_lt_d9])).trans h
  have hu := (pow_le_pow_left₀ (by positivity) h' 3).trans (prod_compare (2^r) (by omega))
  let v := ∏ p ∈ (range (2^r+1)).filter (fun p => 13 < p ∧ p.Prime), (1 - 3 / (p:ℝ))
  have hv : 0 ≤ v := by
    apply prod_nonneg
    intro p hp
    have hh : (13:ℝ) < p := by exact_mod_cast (mem_filter.mp hp).2.1
    rw [sub_nonneg,div_le_iff₀ (by linarith)]
    linarith
  have h2 : (1 / (3*(r:ℝ)))^3 ≤ 2*v := hu.trans
    (mul_le_mul_of_nonneg_right (sub_le_self _ (by positivity)) hv)
  rw [div_pow,one_pow,div_le_iff₀ (by positivity)] at h2
  change 1 ≤ 54 * (r:ℝ)^3 * v
  linarith

lemma numerical (r s : ℕ) (hr : 6 ≤ r)
    (V : ℝ) (hv : 1 ≤ 54 * (r:ℝ)^3 * V)
    (h : 1/2 * ((2^(270*r)/60060:ℕ):ℝ) * V - ((2^r:ℕ):ℝ)^260 ≤ (s:ℝ)) :
    2^(270*r) ≤ 100000000*r^3*s := by
  let X : ℕ := 2^(270*r)
  have he : 100000000*r^3*(2^r)^260 ≤ X := by
    calc
      _ ≤ (2:ℕ)^27*(2^r)^3*(2^r)^260 := by
        gcongr
        · norm_num
        · exact (@Nat.lt_two_pow_self r).le
      _ ≤ X := by
        rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
        exact Nat.pow_le_pow_right (by decide) (by omega)
  have hx : 120120 ≤ X := le_trans (show 120120 ≤ (2:ℕ)^17 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hr' : (0:ℝ) < r := by positivity
  have hu : (X:ℝ) ≤ 120120*((X/60060:ℕ):ℝ) := by exact_mod_cast (show X ≤ 120120*(X/60060) by omega)
  have he' : (100000000:ℝ)*r^3*((2^r:ℕ):ℝ)^260 ≤ (X:ℝ) := by exact_mod_cast he
  have h1 := mul_le_mul_of_nonneg_left hv (Nat.cast_nonneg (X/60060) (α:=ℝ))
  have h2 := mul_le_mul_of_nonneg_left h (show 0 ≤ (r:ℝ)^3 by positivity)
  have h3 : (X:ℝ) ≤ 100000000*r^3*s := by
    change (r:ℝ)^3 * (1/2 * ((X/60060:ℕ):ℝ) * V - ((2^r:ℕ):ℝ)^260) ≤ _ at h2
    linarith [show (0:ℝ) ≤ (X:ℝ) by positivity]
  exact_mod_cast h3
lemma avoid (a k r : ℕ) (ha : a % 30030 = 47 ∨ a % 30030 = 53 ∨ a % 30030 = 59)
    (div : ∀ b ∈ (range (2^r+1)).filter (fun b => 13 < b ∧ b.Prime),
      ¬ b ∣ a + 30030*k) : 2^r < (a + 30030*k).minFac := by
  let p := (a + 30030*k).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  have pd : p ∣ a + 30030*k := Nat.minFac_dvd _
  by_contra! h
  have hs : p ≤ 13 := by
    by_contra! he
    exact div p (mem_filter.mpr ⟨mem_range.mpr (by unfold p; omega),he,hp⟩) pd
  have list : p ∈ (range 14).filter Nat.Prime := mem_filter.mpr ⟨mem_range.mpr (by omega),hp⟩
  rw [show (range 14).filter Nat.Prime = {2,3,5,7,11,13} by decide] at list
  simp only [mem_insert,mem_singleton] at list
  rcases list with e | e | e | e | e | e <;> rw [e] at pd <;> omega

lemma interval (X : ℕ) (hX : 120120 ≤ X) :
    ∃ a : ℕ, a % 30030 = 47 ∧ X ≤ a ∧ a ≤ X + 30030 := by
  exact ⟨X - X % 30030 + 30030 + 47 - (if X%30030 ≤ 47 then 30030 else 0),
    by split <;> omega,by split <;> omega,by split <;> omega⟩

lemma dense (r : ℕ) (hr : 6 ≤ r) :
    2^(270*r) ≤ 100000000*r^3*
      ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
        p % 30030 = 47 ∧ 2^r < p.minFac ∧ 2^r < (p+6).minFac ∧ 2^r < (p+12).minFac).card := by
  let X : ℕ := 2^(270*r)
  have hx : 120120 ≤ X := le_trans (show 120120 ≤ (2:ℕ)^17 by decide)
    (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a,ha,hl,hu⟩ := interval X hx
  let A : Finset ℕ := {a,a+6,a+12}
  let W := (range (2^r+1)).filter (fun b => 13 < b ∧ b.Prime)
  have hA : ∃ t, A ⊆ Icc (t+1) (t+13) := by
    refine ⟨a-1,?_⟩
    intro x h
    simp [A] at h
    rw [mem_Icc]
    omega
  have ac : A.card = 3 := by simp [A]
  have hw : (W : Set ℕ).Pairwise Nat.Coprime := by
    intro p hp q hq h
    exact (Nat.coprime_primes (mem_filter.mp hp).2.2 (mem_filter.mp hq).2.2).mpr h
  have hb (b : ℕ) (h : b ∈ W) : 13 < b ∧ Nat.Coprime 30030 b := by
    obtain ⟨_,h13,pr⟩ := mem_filter.mp h
    refine ⟨h13, Nat.Coprime.symm (pr.coprime_iff_not_dvd.mpr ?_)⟩
    intro hd
    rw [show 30030 = 2*3*5*7*11*13 by rfl] at hd
    simp only [pr.dvd_mul,or_assoc] at hd
    rcases hd with h|h|h|h|h|h <;>
      exact (not_le_of_gt (by omega)) (Nat.le_of_dvd (by norm_num) h)
  have dc := brun A 13 30030 W (2^r) (X/60060) hA ac hw (fun p hp => (mem_filter.mp hp).2) hb
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ r by omega))
    (fun b h => Nat.le_of_lt_succ (mem_range.mp (mem_filter.mp h).1))
  refine (numerical r _ hr _ (volume r hr) dc).trans (Nat.mul_le_mul_left _ ?_)
  apply card_le_card_of_injOn (fun k => a+30030*k)
  · intro k hk
    obtain ⟨hi,hdiv⟩ := mem_filter.mp hk
    obtain ⟨h1,h2⟩ := mem_Icc.mp hi
    rw [mem_coe,mem_filter,mem_Ico,pow_succ]
    dsimp only
    change (X ≤ a+30030*k ∧ a+30030*k < X*2) ∧ _
    refine ⟨by omega,by omega,avoid a k r (.inl ha) (fun b h => hdiv b h _ (by simp [A])),?_,?_⟩
    · rw [show a+30030*k+6 = a+6+30030*k by omega]
      exact avoid _ _ _ (by omega) (fun b h => hdiv b h _ (by simp [A]))
    rw [show a+30030*k+12 = a+12+30030*k by omega]
    exact avoid _ _ _ (by omega) (fun b h => hdiv b h _ (by simp [A]))
  intro i _ j _ eq
  dsimp only at eq
  omega

open ArithmeticFunction

lemma pow_min (p : ℕ) (hp : 0 < p) : p.minFac ^ cardFactors p ≤ p := by
  have aux (l : List ℕ) (h : ∀ a ∈ l, p.minFac ≤ a) : p.minFac ^ l.length ≤ l.prod := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.length_cons,List.prod_cons,pow_succ']
      exact Nat.mul_le_mul (h a (by simp)) (ih fun b hb => h b (by simp [hb]))
  rw [cardFactors_apply]
  refine (aux p.primeFactorsList ?_).trans (Nat.prod_primeFactorsList hp.ne').le
  intro b hb
  exact Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactorsList hb).two_le
    (Nat.dvd_of_mem_primeFactorsList hb)

lemma parity (p : ℕ) (hp : 1 < p) (h : p < p.minFac^3) :
    1 - liouville p = if p.Prime then (2:ℤ) else 0 := by
  have h1 := cardFactors_pos_iff_one_lt.mpr hp
  have h2 : cardFactors p ≤ 2 := by
    by_contra! h2
    exact (not_le_of_gt h) ((Nat.pow_le_pow_right (Nat.minFac_pos p) h2).trans
      (pow_min p (by omega)))
  rw [liouville_apply (by omega)]
  by_cases pr : p.Prime
  · rw [if_pos pr,cardFactors_apply_prime pr]; norm_num
  have hm := mt cardFactors_eq_one_iff_prime.mp pr
  rw [if_neg pr,show cardFactors p = 2 by omega]
  norm_num

lemma sign_count (S : Finset ℕ)
    (hs : ∀ p ∈ S, 1 < p ∧ p < p.minFac^3 ∧ p+6 < (p+6).minFac^3 ∧ p+12 < (p+12).minFac^3)
    (one : (∑ p ∈ S, (liouville p + liouville (p+6) + liouville (p+12))) ≤ 0)
    (two : -(S.card:ℤ) ≤ 4 * ∑ p ∈ S, (liouville (p*(p+6)) + liouville (p*(p+12)) +
      liouville ((p+6)*(p+12))))
    (three : 4 * ∑ p ∈ S, liouville (p*(p+6)*(p+12)) ≤ (S.card:ℤ)) :
    S.card ≤ 16 * (S.filter fun p => p.Prime ∧ (p+6).Prime ∧ (p+12).Prime).card := by
  have eq : (∑ p ∈ S, (1 - liouville p) * (1 - liouville (p+6)) * (1 - liouville (p+12))) =
      8 * ((S.filter fun p => p.Prime ∧ (p+6).Prime ∧ (p+12).Prime).card : ℤ) := by
    rw [← nsmul_eq_mul',← sum_const, sum_filter]
    refine sum_congr rfl fun p hp => ?_
    obtain ⟨hl,ha,hb,hc⟩ := hs p hp
    rw [parity p hl ha,parity (p+6) (by omega) hb,parity (p+12) (by omega) hc]
    split_ifs <;> norm_num
    all_goals tauto
  have exp (p : ℕ) : (1 - liouville p) * (1 - liouville (p+6)) * (1 - liouville (p+12)) =
      1 - (liouville p + liouville (p+6) + liouville (p+12)) +
      (liouville (p*(p+6)) + liouville (p*(p+12)) + liouville ((p+6)*(p+12))) -
      liouville (p*(p+6)*(p+12)) := by
    simp only [liouville_apply_mul]; ring
  simp only [exp,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one] at eq
  simp only [sum_add_distrib] at one two
  omega

lemma composite_between (p : ℕ) (h : p % 30030 = 47) (q : ℕ)
    (lo : p < q) (hi : q < p+12) (ne : q ≠ p+6) : q.minFac ≤ 7 ∧ ¬ q.Prime := by
  have hh : 2 ∣ q ∨ 3 ∣ q ∨ 5 ∣ q ∨ 7 ∣ q := by
    have d : q = p+1 ∨ q = p+2 ∨ q = p+3 ∨ q = p+4 ∨ q = p+5 ∨ q = p+7 ∨ q = p+8 ∨ q = p+9 ∨ q = p+10 ∨ q = p+11 := by omega
    rcases d with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · left; exact ⟨15015*(p/30030)+24, by omega⟩
    · right; right; right; exact ⟨4290*(p/30030)+7, by omega⟩
    · left; exact ⟨15015*(p/30030)+25, by omega⟩
    · right; left; exact ⟨10010*(p/30030)+17, by omega⟩
    · left; exact ⟨15015*(p/30030)+26, by omega⟩
    · left; exact ⟨15015*(p/30030)+27, by omega⟩
    · right; right; left; exact ⟨6006*(p/30030)+11, by omega⟩
    · left; exact ⟨15015*(p/30030)+28, by omega⟩
    · right; left; exact ⟨10010*(p/30030)+19, by omega⟩
    · left; exact ⟨15015*(p/30030)+29, by omega⟩
  have le : q.minFac ≤ 7 := by
    rcases hh with a|a|a|a
    · exact (Nat.minFac_le_of_dvd (by decide : 2 ≤ 2) a).trans (by decide)
    · exact (Nat.minFac_le_of_dvd (by decide : 2 ≤ 3) a).trans (by decide)
    · exact (Nat.minFac_le_of_dvd (by decide : 2 ≤ 5) a).trans (by decide)
    exact Nat.minFac_le_of_dvd (by decide : 2 ≤ 7) a
  exact ⟨le,fun hq => by rw [hq.minFac_eq] at le; omega⟩

lemma size270 (r p : ℕ) (hr : 6 ≤ r) (hp : 0 < p) (h : p < 2^(270*r+1)+12)
    (hmin : 2^r < p.minFac) : cardFactors p ≤ 270 := by
  by_contra! hbig
  have h1 : (2:ℕ)^(271*r) ≤ p := by
    rw [mul_comm 271,pow_mul]
    exact (Nat.pow_le_pow_left hmin.le _).trans
      ((Nat.pow_le_pow_right (Nat.minFac_pos p) hbig).trans (pow_min p hp))
  have h2 : (2:ℕ)^(270*r+1)*2 ≤ 2^(271*r) := by
    rw [← pow_succ]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have h3 : 16 ≤ (2:ℕ)^(270*r+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ 270*r+1 by omega)
  omega

theorem almost_triples (r : ℕ) (hr : 6 ≤ r) :
    ∃ S : Finset ℕ, 2^(270*r) ≤ 100000000*r^3*S.card ∧
      ∀ p ∈ S, (2^(270*r) ≤ p ∧ p < 2^(270*r+1)) ∧ p % 30030 = 47 ∧
        (∀ t ∈ ({p,p+6,p+12} : Finset ℕ), 2^r < t.minFac ∧ cardFactors t ≤ 270) ∧
        ∀ q : ℕ, p < q → q < p+12 → q ≠ p+6 → q.minFac ≤ 7 := by
  refine ⟨_,dense r hr,?_⟩
  intro p hp
  obtain ⟨i,ha,hb,hc,hd⟩ := mem_filter.mp hp
  have hu := (mem_Ico.mp i).2
  refine ⟨mem_Ico.mp i,ha,?_,?_⟩
  · intro t ht
    simp only [mem_insert,mem_singleton] at ht
    have hm : 2^r < t.minFac := by rcases ht with rfl|rfl|rfl <;> assumption
    exact ⟨hm,size270 r t hr (by omega) (by omega) hm⟩
  intro q lo hi hne
  exact (composite_between p ha q lo hi hne).1

lemma cube (r p : ℕ) (hr : 6 ≤ r) (h : p < 2^(270*r+1)+12)
    (hmin : 2^(90*r+1) < p.minFac) : p < p.minFac^3 := by
  have h1 := Nat.pow_le_pow_left hmin.le 3
  rw [← pow_mul,show (90*r+1)*3 = (270*r+1)+2 by omega,pow_add] at h1
  have h3 : 16 ≤ (2:ℕ)^(270*r+1) := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 4 ≤ 270*r+1 by omega)
  omega

end BalancedSieve

open BalancedSieve ArithmeticFunction

/-- Sieve loss between two fixed powers. Only an unbounded ratio after
multiplication by r is required, on a subsequence. -/
def H1 : Prop :=
  ∀ B K : ℕ, ∃ r ≥ K, B * ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^r < p.minFac ∧ 2^r < (p+6).minFac ∧ 2^r < (p+12).minFac).card ≤
    r * ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^(90*r+1) < p.minFac ∧ 2^(90*r+1) < (p+6).minFac ∧ 2^(90*r+1) < (p+12).minFac).card

/-- First moment of the three signs on cube-root survivors. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ r ≥ K,
    let S := ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^(90*r+1) < p.minFac ∧ 2^(90*r+1) < (p+6).minFac ∧ 2^(90*r+1) < (p+12).minFac)
    (∑ p ∈ S, (liouville p + liouville (p+6) + liouville (p+12))) ≤ 0

/-- A one-sided bound on the sum of the three pair correlations. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ r ≥ K,
    let S := ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^(90*r+1) < p.minFac ∧ 2^(90*r+1) < (p+6).minFac ∧ 2^(90*r+1) < (p+12).minFac)
    (-(S.card:ℤ)) ≤ 4 * ∑ p ∈ S, (liouville (p*(p+6)) + liouville (p*(p+12)) +
      liouville ((p+6)*(p+12)))

/-- An upper bound on the triple correlation. -/
def H4 : Prop :=
  ∃ K : ℕ, ∀ r ≥ K,
    let S := ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^(90*r+1) < p.minFac ∧ 2^(90*r+1) < (p+6).minFac ∧ 2^(90*r+1) < (p+12).minFac)
    4 * ∑ p ∈ S, liouville (p*(p+6)*(p+12)) ≤ (S.card:ℤ)

theorem main : H1 → H2 → H3 → H4 → OMA.R_BalancedPrimes_balanced_primes_R1.H1 := by
  rintro h1 ⟨k2,h2⟩ ⟨k3,h3⟩ ⟨k4,h4⟩ B K
  obtain ⟨r,hr,hpass⟩ := h1 B (6+K+k2+k3+k4)
  have he : 6 ≤ r := by omega
  let S := ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^(90*r+1) < p.minFac ∧ 2^(90*r+1) < (p+6).minFac ∧ 2^(90*r+1) < (p+12).minFac)
  let U := ((Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
      p % 30030 = 47 ∧ 2^r < p.minFac ∧ 2^r < (p+6).minFac ∧ 2^r < (p+12).minFac)
  let T := (Ico (2^(270*r)) (2^(270*r+1))).filter fun p : ℕ =>
    p.Prime ∧ (p+6).Prime ∧ (p+12).Prime
  have hn : S.card ≤ 16 * T.card := by
    refine (sign_count S ?_ (h2 r (by omega)) (h3 r (by omega)) (h4 r (by omega))).trans
      (Nat.mul_le_mul_left _ (card_le_card ?_))
    · intro p hp
      obtain ⟨i,ha,hb,hc,hd⟩ := mem_filter.mp hp
      have := (mem_Ico.mp i).2
      exact ⟨by omega,cube r _ he (by omega) hb,cube r _ he (by omega) hc,
        cube r _ he (by omega) hd⟩
    intro p hp
    obtain ⟨i,h⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨(mem_filter.mp i).1,h⟩
  refine ⟨270*r,by omega,?_⟩
  calc
    B * 2^(270*r) ≤ B * (100000000*r^3*U.card) := Nat.mul_le_mul_left _ (dense r he)
    _ = 100000000*r^3*(B*U.card) := by ring
    _ ≤ 100000000*r^3*(r*(16*T.card)) :=
      Nat.mul_le_mul_left _ (hpass.trans (Nat.mul_le_mul_left r hn))
    _ = (100000000*16)*r^4*T.card := by ring
    _ ≤ (270*r)^4*T.card := by rw [mul_pow]; gcongr; norm_num

end OMA.R_BalancedPrimes_balanced_primes_R1_H1_R2
