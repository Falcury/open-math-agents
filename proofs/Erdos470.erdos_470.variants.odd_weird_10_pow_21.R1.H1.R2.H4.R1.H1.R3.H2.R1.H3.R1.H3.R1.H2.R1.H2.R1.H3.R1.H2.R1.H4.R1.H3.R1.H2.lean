import OMAReductions.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Step Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.R1.H2
-- Credit: @Falcury

/-! Five tail primes after a positive power of 59.
No tail-prime search. Once coverage restricts the excess to 2, 5 or 6,
only two exponent triples survive the product and gcd bounds. The two
remaining equations force specific tail products. One exceeds the
cap, and the other is divisible by 3. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/aacff9728c3a1c4d4d5d9a2128f1e153b10918be/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H3.R1.H2.R1.H4.R1.H3.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/304936 (shared proof machinery)
-- Credit: @waleed2247
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H1.R3.H2.R1.H3.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H1.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H2.R1.H2.R1.H2.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H4.R1.H2.lean (via LTS Wiki)

namespace Fixed59
open Finset ArithmeticFunction

def Covered (D : Finset ℕ) (a b : ℕ) : Prop :=
  ∀ x, a ≤ x → x ≤ b → ∃ t ⊆ D, ∑ d ∈ t, d = x

lemma subsetSumIntervalInsert {D : Finset ℕ} {v a b : ℕ}
    (hv : v ∉ D) (hcover : Covered D a b) (hstep : a + v ≤ b + 1) :
    Covered (insert v D) a (b + v) := by
  intro x hlo hhi
  by_cases hxb : x ≤ b
  · obtain ⟨t, ht, hs⟩ := hcover x hlo hxb
    exact ⟨t, ht.trans (Finset.subset_insert v D), hs⟩
  · have hxlo : a ≤ x - v := by omega
    have hxhi : x - v ≤ b := by omega
    obtain ⟨t, ht, hs⟩ := hcover (x - v) hxlo hxhi
    have hvt : v ∉ t := fun hmem => hv (ht hmem)
    refine ⟨insert v t, Finset.insert_subset_insert v ht, ?_⟩
    rw [Finset.sum_insert hvt, hs]
    omega

def bitsStep (bits value : ℕ) : ℕ := bits ||| (bits <<< value)

def subsetBits : List ℕ → ℕ
  | [] => 1
  | w :: ws => bitsStep (subsetBits ws) w

lemma testBit_subsetBits {ds : List ℕ} (hnodup : ds.Nodup) {x : ℕ}
    (h : (subsetBits ds).testBit x = true) :
    ∃ t ⊆ ds.toFinset, ∑ d ∈ t, d = x := by
  induction ds generalizing x with
  | nil =>
    have hx : x = 0 := by
      cases x with
      | zero => rfl
      | succ x =>
        change (1 : ℕ).testBit (x + 1) = true at h
        simp [Nat.testBit_succ] at h
    exact ⟨∅, by simp, by simp [hx]⟩
  | cons w ws ih =>
    obtain ⟨hnmem, hnd⟩ := List.nodup_cons.mp hnodup
    simp only [subsetBits, bitsStep, Nat.testBit_or, Nat.testBit_shiftLeft,
      Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rcases h with hl | ⟨hlo, hr⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hl
      exact ⟨t, ht.trans (by simp), hs⟩
    · obtain ⟨t, ht, hs⟩ := ih hnd hr
      have hnot : w ∉ t := fun hmem => hnmem (List.mem_toFinset.mp (ht hmem))
      refine ⟨insert w t, by simpa using Finset.insert_subset_insert w ht, ?_⟩
      rw [Finset.sum_insert hnot, hs]
      omega

def bitIntervalOk (ds : List ℕ) (a b : ℕ) : Bool :=
  let mask := 2 ^ (b + 1 - a) - 1
  decide (((subsetBits ds >>> a) &&& mask) = mask)

lemma cover_of_bitIntervalOk {ds : List ℕ} {a b : ℕ}
    (hnodup : ds.Nodup) (h : bitIntervalOk ds a b = true) :
    Covered ds.toFinset a b := by
  intro x hlo hhi
  simp only [bitIntervalOk, decide_eq_true_eq] at h
  have hb := congrArg (fun k : ℕ => k.testBit (x - a)) h
  have hj : x - a < b + 1 - a := by omega
  simp only [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_two_pow_sub_one,
    decide_eq_true hj, Bool.and_true] at hb
  rw [show a + (x - a) = x by omega] at hb
  exact testBit_subsetBits hnodup hb

def growIntervalOk (a : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | b, w :: ws => decide (a + w ≤ b + 1) && growIntervalOk a (b + w) ws

lemma cover_of_growIntervalOk {ds ws : List ℕ} {a b : ℕ}
    (hnodup : (ds ++ ws).Nodup) (hcover : Covered ds.toFinset a b)
    (h : growIntervalOk a b ws = true) :
    Covered (ds ++ ws).toFinset a (b + ws.sum) := by
  induction ws generalizing ds b with
  | nil => simpa using hcover
  | cons w ws ih =>
    simp only [growIntervalOk, Bool.and_eq_true, decide_eq_true_eq] at h
    have heq : ds ++ w :: ws = (ds ++ [w]) ++ ws := by simp [List.append_assoc]
    rw [heq] at hnodup ⊢
    rw [List.sum_cons, ← Nat.add_assoc]
    apply ih hnodup _ h.2
    have hnot : w ∉ ds.toFinset := by
      intro hw
      have hnd : (ds ++ [w]).Nodup := (List.nodup_append.mp hnodup).1
      exact (List.nodup_append.mp hnd).2.2 _ (List.mem_toFinset.mp hw) _ (by simp) rfl
    have heq' : (ds ++ [w]).toFinset = insert w ds.toFinset := by
      ext d; simp
    rw [heq']
    exact subsetSumIntervalInsert hnot hcover h.1

def GapUpTo (n G : ℕ) : Prop :=
  ∀ d ∈ n.properDivisors, d ≤ G + ∑ x ∈ n.properDivisors.filter (· < d), x

lemma cover_of_fresh_finset_steps {D E : Finset ℕ} {C : ℕ}
    (hcover : Covered D C ((∑ x ∈ D, x) - C))
    (hdis : Disjoint D E)
    (hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1) :
    Covered (D ∪ E) C (((∑ x ∈ D, x) + ∑ x ∈ E, x) - C) := by
  induction E using Finset.strongInduction with
  | H E ih =>
    by_cases hE : E = ∅
    · subst hE
      simpa using hcover
    · obtain ⟨d, hdE, hmax⟩ := Finset.exists_max_image E id (Finset.nonempty_iff_ne_empty.mpr hE)
      let E' := E.erase d
      have hsub : E' ⊂ E := Finset.erase_ssubset hdE
      have hdis' : Disjoint D E' := hdis.mono_right (Finset.erase_subset d E)
      have hfilter_eq : ∀ y ∈ E', E'.filter (· < y) = E.filter (· < y) := by
        intro y hy
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨⟨_, hz⟩, hzy⟩; exact ⟨hz, hzy⟩
        · rintro ⟨hz, hzy⟩
          have hzd : z ≠ d := by
            have hyE : y ∈ E := Finset.mem_of_mem_erase hy
            have := hmax y hyE
            simp at this
            omega
          exact ⟨⟨hzd, hz⟩, hzy⟩
      have hstep' : ∀ y ∈ E', y + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E'.filter (· < y), x) + 1 := by
        intro y hy
        rw [hfilter_eq y hy]
        exact hstep y (Finset.mem_of_mem_erase hy)
      have hcov' := ih E' hsub hdis' hstep'
      have hflt_d : E.filter (· < d) = E' := by
        ext z
        simp only [Finset.mem_filter, Finset.mem_erase, E']
        constructor
        · rintro ⟨hz, hzd⟩; exact ⟨Nat.ne_of_lt hzd, hz⟩
        · rintro ⟨hne, hz⟩
          have := hmax z hz
          simp at this
          exact ⟨hz, lt_of_le_of_ne this hne⟩
      have hsd := hstep d hdE
      rw [hflt_d] at hsd
      have hd_not : d ∉ D ∪ E' := by
        simp only [Finset.mem_union, Finset.mem_erase, not_or, E']
        exact ⟨Finset.disjoint_right.mp hdis hdE, fun h => h.1 rfl⟩
      have hsumE : ∑ x ∈ E, x = d + ∑ x ∈ E', x :=
        (Finset.add_sum_erase E (fun x : ℕ => x) hdE).symm
      have hstep_ins : C + d ≤ ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + 1 := by omega
      have hins := subsetSumIntervalInsert hd_not hcov' hstep_ins
      have hunion : insert d (D ∪ E') = D ∪ E := by
        rw [← Finset.union_insert, Finset.insert_erase hdE]
      rw [hunion] at hins
      rw [hsumE]
      have heq_end : ((∑ x ∈ D, x) + ∑ x ∈ E', x) - C + d =
          ((∑ x ∈ D, x) + (d + ∑ x ∈ E', x)) - C := by omega
      rwa [heq_end] at hins

lemma cover_raise_existing_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound : q * G + 2 * C ≤ (∑ d ∈ (ordCompl[q] n).divisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let u := ordCompl[q] n
  have hu_pos : 0 < u := Nat.pos_of_ne_zero (Nat.ordCompl_pos q hn.ne').ne'
  have hqu : ¬ q ∣ u := Nat.not_dvd_ordCompl hq hn.ne'
  have ha_pos : 0 < n.factorization q := Nat.Prime.factorization_pos_of_dvd hq hn.ne' hqn
  have hnq_eq : u * q ^ n.factorization q = n := by
    rw [mul_comm]
    exact Nat.ordProj_mul_ordCompl_eq_self n q
  let D := n.properDivisors
  let E := (n * q).properDivisors \ D
  have hnlt : n < n * q := by
    simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hq.one_lt hn
  have hDn : D ⊆ (n * q).properDivisors := by
    intro d hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hd
    exact Nat.mem_properDivisors.mpr ⟨hdiv.trans (dvd_mul_right n q), hlt.trans hnlt⟩
  have hDis : Disjoint D E := Finset.sdiff_disjoint.symm
  have hUnion : D ∪ E = (n * q).properDivisors :=
    (Finset.union_comm D E).trans (Finset.sdiff_union_of_subset hDn)
  have hU : u.divisors ⊆ D := by
    have hpow : 1 < q ^ n.factorization q := by
      simpa only [pow_zero] using pow_lt_pow_right₀ hq.one_lt ha_pos
    have hult : u < n := by
      rw [← hnq_eq]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left hpow hu_pos
    intro d hd
    have hdu := Nat.dvd_of_mem_divisors hd
    exact Nat.mem_properDivisors.mpr
      ⟨hdu.trans (hnq_eq ▸ dvd_mul_right u _), (Nat.le_of_dvd hu_pos hdu).trans_lt hult⟩
  have hstep : ∀ d ∈ E, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ E.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨hdnq, hdn⟩ := Finset.mem_sdiff.mp hd
    obtain ⟨hdiv, hlt⟩ := Nat.mem_properDivisors.mp hdnq
    have hqd : q ∣ d := by
      by_contra hnot
      have hcop := (hq.coprime_iff_not_dvd.mpr hnot).symm
      have hdiv' := hcop.dvd_of_dvd_mul_right hdiv
      have hdlt : d < n := lt_of_le_of_ne (Nat.le_of_dvd hn hdiv')
        (fun heq => hnot (heq.symm ▸ hqn))
      exact hdn (Nat.mem_properDivisors.mpr ⟨hdiv', hdlt⟩)
    obtain ⟨w, rfl⟩ := hqd
    have hw : w ∈ D := Nat.mem_properDivisors.mpr
      ⟨(Nat.mul_dvd_mul_iff_left hq.pos).mp (by simpa only [mul_comm n q] using hdiv),
        (Nat.mul_lt_mul_left hq.pos).mp (by simpa only [mul_comm n q] using hlt)⟩
    let I := (D.filter (· < w)).image (q * ·)
    have hscale : I ⊆ D ∪ E.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      obtain ⟨hyd, hyn⟩ := Nat.mem_properDivisors.mp hyD
      by_cases hmem : q * y ∈ D
      · exact Finset.mem_union_left _ hmem
      · have hnew : q * y ∈ (n * q).properDivisors := by
          rw [mul_comm n q]
          exact Nat.mem_properDivisors.mpr
            ⟨mul_dvd_mul_left q hyd, Nat.mul_lt_mul_of_pos_left hyn hq.pos⟩
        exact Finset.mem_union_right _ (Finset.mem_filter.mpr
          ⟨Finset.mem_sdiff.mpr ⟨hnew, hmem⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩)
    have hIU : Disjoint u.divisors I := by
      apply Finset.disjoint_left.mpr
      intro x hx hxI
      obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxI
      exact hqu ((dvd_mul_right q y).trans (Nat.dvd_of_mem_divisors hx))
    have htot := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x)
      (Finset.union_subset (hU.trans Finset.subset_union_left) hscale)
    rw [Finset.sum_union hIU, Finset.sum_union (hDis.mono_right (Finset.filter_subset _ _))] at htot
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    have hIsum : (∑ x ∈ I, x) = q * (∑ x ∈ D.filter (· < w), x) := by
      unfold I
      rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
    rw [← hIsum] at hgw
    change q * G + 2 * C ≤ (∑ x ∈ u.divisors, x) + 1 at hbound
    omega
  have hf := cover_of_fresh_finset_steps hcover hDis hstep
  rw [← Finset.sum_union hDis, hUnion] at hf
  exact hf

lemma cover_mul_fresh_prime {n q C G : ℕ}
    (hn : 0 < n) (hq : q.Prime) (hqn : ¬ q ∣ n)
    (hgap : GapUpTo n G)
    (hcover : Covered n.properDivisors C ((∑ d ∈ n.properDivisors, d) - C))
    (hbound1 : q * G + 2 * C ≤ (∑ d ∈ n.properDivisors, d) + 1)
    (hbound2 : n + 2 * C ≤ (q + 1) * (∑ d ∈ n.properDivisors, d) + 1) :
    Covered (n * q).properDivisors C ((∑ d ∈ (n * q).properDivisors, d) - C) := by
  let D := n.properDivisors
  let M := D.image (q * ·)
  have hDisDM : Disjoint D M := by
    apply Finset.disjoint_left.mpr
    intro x hx hxM
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hxM
    exact hqn ((dvd_mul_right q y).trans (Nat.mem_properDivisors.mp hx).1)
  have hstepM : ∀ d ∈ M, d + 2 * C ≤ (∑ x ∈ D, x) + (∑ x ∈ M.filter (· < d), x) + 1 := by
    intro d hd
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hd
    have hfilt : (D.filter (· < w)).image (q * ·) ⊆ M.filter (· < q * w) := by
      intro x hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨hyD, hyw⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image.mpr ⟨y, hyD, rfl⟩, Nat.mul_lt_mul_of_pos_left hyw hq.pos⟩
    have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) hfilt
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
    have hgw := Nat.mul_le_mul_left q (hgap w hw)
    rw [Nat.mul_add] at hgw
    dsimp only [D] at hle ⊢
    omega
  have hcov1 := cover_of_fresh_finset_steps hcover hDisDM hstepM
  have hsumM : ∑ x ∈ M, x = q * ∑ x ∈ D, x := by
    unfold M
    rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum]
  rw [hsumM] at hcov1
  have hn_not : n ∉ D ∪ M := by
    simp only [Finset.mem_union, not_or]
    refine ⟨fun h => lt_irrefl n (Nat.mem_properDivisors.mp h).2, fun h => ?_⟩
    obtain ⟨y, _, hy⟩ := Finset.mem_image.mp h
    exact hqn ⟨y, hy.symm⟩
  have hstep_n : C + n ≤ ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + 1 := by
    have : (q + 1) * (∑ x ∈ D, x) = (∑ x ∈ D, x) + q * ∑ x ∈ D, x := by ring
    dsimp only [D] at this ⊢
    omega
  have hcov2 := subsetSumIntervalInsert hn_not hcov1 hstep_n
  have hunion : insert n (D ∪ M) = (n * q).properDivisors := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_image, Nat.mem_properDivisors, D, M]
    constructor
    · rintro (hxn | ⟨hd, hlt⟩ | ⟨y, ⟨hy, hylt⟩, rfl⟩)
      · rw [hxn]
        exact ⟨dvd_mul_right n q, by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn⟩
      · exact ⟨hd.trans (dvd_mul_right n q), hlt.trans (by simpa using Nat.mul_lt_mul_of_pos_left hq.one_lt hn)⟩
      · exact ⟨mul_comm n q ▸ mul_dvd_mul_left q hy, mul_comm n q ▸ Nat.mul_lt_mul_of_pos_left hylt hq.pos⟩
    · rintro ⟨hdvd, hlt⟩
      by_cases hqx : q ∣ x
      · obtain ⟨y, rfl⟩ := hqx
        refine Or.inr (Or.inr ⟨y, ⟨?_, ?_⟩, rfl⟩)
        · exact (Nat.mul_dvd_mul_iff_left hq.pos).mp (mul_comm n q ▸ hdvd)
        · exact (Nat.mul_lt_mul_left hq.pos).mp (mul_comm n q ▸ hlt)
      · have hcop := (hq.coprime_iff_not_dvd.mpr hqx).symm
        have hxn : x ∣ n := hcop.dvd_of_dvd_mul_right hdvd
        rcases eq_or_lt_of_le (Nat.le_of_dvd hn hxn) with rfl | hxlt
        · exact Or.inl rfl
        · exact Or.inr (Or.inl ⟨hxn, hxlt⟩)
  have hsum_eq : ∑ d ∈ (n * q).properDivisors, d = (∑ x ∈ D, x) + q * ∑ x ∈ D, x + n := by
    rw [← hunion, Finset.sum_insert hn_not, Finset.sum_union hDisDM, hsumM]
    ring
  rw [hunion] at hcov2
  have heq_hi : ((∑ x ∈ D, x) + q * ∑ x ∈ D, x) - C + n =
      (∑ d ∈ (n * q).properDivisors, d) - C := by
    rw [hsum_eq]
    omega
  rwa [heq_hi] at hcov2

lemma properDivisors_sum_mul_prime_ge {a q : ℕ} (_ha : 0 < a) (hq : q.Prime) :
    q * (∑ d ∈ a.properDivisors, d) ≤ ∑ d ∈ (a * q).properDivisors, d := by
  have himg : a.properDivisors.image (q * ·) ⊆ (a * q).properDivisors := by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := Nat.mem_properDivisors.mp hd
    rw [mul_comm a q]
    exact Nat.mem_properDivisors.mpr
      ⟨mul_dvd_mul_left q hdvd, Nat.mul_lt_mul_of_pos_left hlt hq.pos⟩
  have hle := Finset.sum_le_sum_of_subset (f := fun x : ℕ => x) himg
  rw [Finset.sum_image (fun _ _ _ _ h => mul_left_cancel₀ hq.ne_zero h), ← Finset.mul_sum] at hle
  exact hle

lemma pseudoperfect_of_excess_subset {n : ℕ} {t : Finset ℕ}
    (ha : n.Abundant) (ht : t ⊆ n.properDivisors)
    (hsum : ∑ d ∈ t, d = ∑ d ∈ n.divisors, d - 2 * n) : n.Pseudoperfect := by
  have hsig : 2 * n < ∑ d ∈ n.divisors, d := Nat.abundant_iff_sum_divisors.mp ha
  have hn_pos : 0 < n := by
    by_contra h0
    have hn0 : n = 0 := by omega
    subst hn0
    simp at hsig
  refine ⟨hn_pos, n.properDivisors \ t, Finset.sdiff_subset, ?_⟩
  have hdiff := Finset.sum_sdiff (f := fun d : ℕ => d) ht
  have htot := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  omega

-- Central coverage invariant with threshold 7 from seed 15939 = 3^2 * 7 * 11 * 23.
def Strong (n : ℕ) : Prop :=
  15939 ≤ n ∧ 3 * n ≤ 4 * (∑ d ∈ n.properDivisors, d) ∧
  Covered n.properDivisors 7 ((∑ d ∈ n.properDivisors, d) - 7)

lemma Strong.gap {n : ℕ} (h : Strong n) : GapUpTo n 7 := by
  rintro d hd
  obtain ⟨hl, hm, hc⟩ := h
  obtain ⟨hdv, _⟩ := Nat.mem_properDivisors.mp hd
  have hd2 : 2 * d ≤ n := by
    obtain ⟨a, ha⟩ := hdv
    have hh : 2 ≤ a := by
      by_contra! h
      interval_cases a <;> simp_all
    simpa [ha, mul_comm d a] using Nat.mul_le_mul_right d hh
  by_cases hh : d ≤ 7
  · omega
  obtain ⟨t, ht, he⟩ := hc (d - 1) (by omega) (by omega)
  have hs : t ⊆ n.properDivisors.filter (· < d) := by
    intro x hx
    have hxle := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hx
    exact mem_filter.mpr ⟨ht hx, by omega⟩
  have := sum_le_sum_of_subset (f := fun x : ℕ => x) hs
  omega

lemma Strong.mul {n q : ℕ} (h : Strong n) (hq : q.Prime)
    (budget : ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 16 * q + 40 ≤ u) : Strong (n * q) := by
  obtain ⟨u, hu, hqu, hub⟩ := budget
  have hn := h.1
  have hn0 : 0 < n := by omega
  have hu' := Nat.le_of_dvd hn0 hu
  have hp := hq.two_le
  have ht := h.2.1
  refine ⟨hn.trans (Nat.le_mul_of_pos_right _ hq.pos), ?_, ?_⟩
  · have hs := properDivisors_sum_mul_prime_ge hn0 hq
    nlinarith [Nat.mul_le_mul_left q ht]
  by_cases hd : q ∣ n
  · apply cover_raise_existing_prime hn0 hq hd h.gap h.2.2
    have huq : u ∣ ordCompl[q] n := by
      have hh := (hq.coprime_iff_not_dvd.mpr hqu).symm.pow_right (n.factorization q)
      exact hh.dvd_of_dvd_mul_left (by rw [Nat.ordProj_mul_ordCompl_eq_self]; exact hu)
    have hmem := Nat.mem_divisors.mpr ⟨huq, (Nat.ordCompl_pos q hn0.ne').ne'⟩
    have := single_le_sum (f := fun z : ℕ => z) (fun _ _ => Nat.zero_le _) hmem
    omega
  · apply cover_mul_fresh_prime hn0 hq hd h.gap h.2.2
    · omega
    · nlinarith

lemma Strong.times {n m : ℕ} (h : Strong n) (hm : 0 < m)
    (budget : ∀ q : ℕ, q.Prime → q ∣ m → ∃ u, u ∣ n ∧ ¬ q ∣ u ∧ 16 * q + 40 ≤ u) :
    Strong (n * m) := by
  induction m using induction_on_primes with
  | zero => omega
  | one => simpa
  | prime_mul q k hq ih =>
    have hk := ih (Nat.pos_of_mul_pos_left hm)
      (fun p hp hpk => budget p hp (dvd_mul_of_dvd_right hpk q))
    obtain ⟨u, hu, hqu, hub⟩ := budget q hq (dvd_mul_right q k)
    rw [mul_comm q k, ← mul_assoc]
    exact hk.mul hq ⟨u, dvd_mul_of_dvd_left hu k, hqu, hub⟩

lemma Strong.power {n p e : ℕ} (h : Strong n) (hp : p.Prime)
    (hpn : ¬ p ∣ n) (hb : 16 * p + 40 ≤ n) : Strong (n * p ^ e) := by
  apply h.times (pow_pos hp.pos _)
  intro q hq hqe
  have he := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqe)
  subst q
  exact ⟨n, dvd_refl _, hpn, hb⟩

lemma base_sum : ∑ d ∈ Nat.properDivisors 15939, d = 14013 := by
  have h : sigma 1 15939 = 29952 := by
    rw [show (15939 : ℕ) = 3^2 * (7^1 * (11^1 * 23^1)) by decide]
    rw [isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (3^2) (7^1 * (11^1 * 23^1))),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (7^1) (11^1 * 23^1)),
        isMultiplicative_sigma.map_mul_of_coprime (by decide : Nat.Coprime (11^1) (23^1)),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 3),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 7),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 11),
        sigma_one_apply_prime_pow (by decide : Nat.Prime 23)]
    norm_num [Finset.sum_range_succ]
  rw [sigma_one_apply, Nat.sum_divisors_eq_sum_properDivisors_add_self] at h
  exact Nat.add_right_cancel (h.trans (by decide : (29952 : ℕ) = 14013 + 15939))

def seed : List ℕ := [1, 3, 7, 9, 11, 21, 23]
def extra : List ℕ :=
  [33, 63, 69, 77, 99, 161, 207, 231, 253, 483, 693, 759, 1449, 1771, 2277, 5313]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
lemma base_strong : Strong 15939 := by
  unfold Strong
  rw [base_sum]
  refine ⟨by decide, by decide, ?_⟩
  have hseed : Covered seed.toFinset 7 68 :=
    cover_of_bitIntervalOk (by decide) (by decide +kernel)
  have hc := cover_of_growIntervalOk (ws := extra) (by decide +kernel) hseed (by decide +kernel)
  have sub : (seed ++ extra).toFinset ⊆ Nat.properDivisors 15939 := by
    intro x hx
    apply Nat.mem_properDivisors.mpr
    exact (show ∀ x ∈ seed ++ extra, x ∣ 15939 ∧ x < 15939 by decide +kernel) x
      (List.mem_toFinset.mp hx)
  intro x hl hu
  obtain ⟨t, ht, he⟩ := hc x hl (hu.trans (by decide))
  exact ⟨t, ht.trans sub, he⟩

def holes : List ℕ := [2, 5, 6]

def common (b s : ℕ) : Bool :=
  let g := Nat.gcd (2 * b) s
  !(holes.any fun e => e % g == 0)

def geom (p : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => geom p e * p + 1

def valF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => p ^ e * valF xs

def sumF : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: xs => geom p e * sumF xs

def Valid (xs : List (ℕ × ℕ)) : Prop :=
  (∀ a ∈ xs, a.1.Prime ∧ 0 < a.2) ∧ xs.Pairwise (fun a b => a.1 < b.1)

lemma Valid.tail {a : ℕ × ℕ} {xs : List (ℕ × ℕ)} (h : Valid (a :: xs)) : Valid xs :=
  ⟨fun x hx => h.1 x (List.mem_cons_of_mem _ hx), (List.pairwise_cons.mp h.2).2⟩

lemma Valid.lo {p e : ℕ} {xs : List (ℕ × ℕ)} (h : Valid ((p, e) :: xs)) :
    ∀ x ∈ xs, p + 1 ≤ x.1 := (List.pairwise_cons.mp h.2).1

lemma valF_map (xs : List (ℕ × ℕ)) :
    valF xs = (xs.map fun (p, e) => p ^ e).prod := by
  induction xs with
  | nil => rfl
  | cons a xs ih => cases a; simp [valF, ih]

lemma geom_eq_sum (p e : ℕ) : geom p e = ∑ k ∈ Finset.range (e + 1), p ^ k := by
  induction e with
  | zero => simp [geom]
  | succ e ih => rw [geom_sum_succ, ← ih, geom, Nat.mul_comm p]

lemma geom_step (p i : ℕ) : geom p (i + 1) = geom p i * p + 1 := rfl

lemma geom_lb (p i : ℕ) : p ^ i ≤ geom p i := by
  induction i with
  | zero => simp [geom]
  | succ i ih =>
    rw [geom, pow_succ]
    exact le_trans (Nat.mul_le_mul_right p ih) (Nat.le_succ _)

lemma Valid.sigma {xs : List (ℕ × ℕ)} (h : Valid xs) : sigma 1 (valF xs) = sumF xs := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    have hp : p.Prime := (h.1 _ (.head _)).1
    have hc : p.Coprime (valF xs) := by
      rw [valF_map]
      apply Nat.coprime_list_prod_right_iff.mpr
      intro z hz
      obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp hz
      have hq' : q.Prime := (h.tail.1 _ hq).1
      have hlt : p < q := h.lo _ hq
      exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
        hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd))).pow_right f
    rw [valF, sumF, isMultiplicative_sigma.map_mul_of_coprime (hc.pow_left e),
      sigma_one_apply_prime_pow hp, ← geom_eq_sum, ih h.tail]

lemma sumF_lb (xs : List (ℕ × ℕ)) : valF xs ≤ sumF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    cases a
    rw [valF, sumF]
    exact Nat.mul_le_mul (geom_lb _ _) ih

lemma Valid.min {xs : List (ℕ × ℕ)} (h : Valid xs) :
    (xs.map Prod.fst).prod ≤ valF xs := by
  induction xs with
  | nil => exact le_rfl
  | cons a xs ih =>
    obtain ⟨p, e⟩ := a
    obtain ⟨hp, he⟩ := h.1 (p, e) (.head _)
    have hl : p ^ 1 ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
    rw [pow_one] at hl
    rw [List.map_cons, List.prod_cons, valF]
    exact Nat.mul_le_mul hl (ih h.tail)

lemma Valid.bounds {xs : List (ℕ × ℕ)} (h : Valid xs) {p : ℕ} (hp : 2 ≤ p)
    (lo : ∀ a ∈ xs, p ≤ a.1) :
    p ^ xs.length ≤ valF xs ∧ sumF xs * (p - 1) ^ xs.length ≤ valF xs * p ^ xs.length := by
  induction xs with
  | nil => simp [valF, sumF]
  | cons a xs ih =>
    obtain ⟨q, e⟩ := a
    have hpq : p ≤ q := lo _ (.head _)
    have he : 1 ≤ e := (h.1 _ (.head _)).2
    have hq : 1 ≤ q := by omega
    obtain ⟨hb, hs⟩ := ih h.tail (fun a ha => lo a (.tail _ ha))
    have hg : geom q e * (q - 1) ≤ q ^ e * q := by
      rw [geom_eq_sum, geom_sum_mul_of_one_le hq, pow_succ]
      exact Nat.sub_le _ _
    have hg' : geom q e * (p - 1) ≤ q ^ e * p := by
      have hh := Nat.mul_le_mul_right (q - p) (geom_lb q e)
      rw [Nat.mul_sub_left_distrib, Nat.mul_one] at hg ⊢
      rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
      have h2 := Nat.mul_le_mul_left (geom q e) hpq
      have h3 := Nat.mul_le_mul_left (q ^ e) hpq
      omega
    have hqe : q ≤ q ^ e := by simpa using (Nat.pow_le_pow_right hq he : q ^ 1 ≤ q ^ e)
    simp only [valF, sumF, List.length_cons, pow_succ]
    constructor
    · rw [mul_comm (p ^ xs.length)]
      exact Nat.mul_le_mul (hpq.trans hqe) hb
    · simpa only [mul_assoc, mul_comm, mul_left_comm] using Nat.mul_le_mul hg' hs

structure Live (b s : ℕ) (xs : List (ℕ × ℕ)) : Prop where
  valid : Valid xs
  pos : 0 < b
  cap : b * valF xs < 10^21
  tiny : ∃ e ∈ holes, s * sumF xs = 2 * (b * valF xs) + e

lemma Live.tail {b s p i : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s ((p, i) :: xs)) :
    Live (b * p ^ i) (s * geom p i) xs := by
  have hp : p.Prime := (h.valid.1 _ (.head _)).1
  refine ⟨h.valid.tail, Nat.mul_pos h.pos (pow_pos hp.pos _), ?_, ?_⟩
  · rw [mul_assoc]
    exact h.cap
  · obtain ⟨e, he, eq⟩ := h.tiny
    exact ⟨e, he, by rw [mul_assoc, mul_assoc b]; exact eq⟩

lemma Live.uncommon {b s : ℕ} {xs : List (ℕ × ℕ)} (h : Live b s xs) :
    common b s = false := by
  obtain ⟨e, he, eq⟩ := h.tiny
  have hg := Nat.gcd_dvd_left (2 * b) s
  have hg' := Nat.gcd_dvd_right (2 * b) s
  have hd := dvd_mul_of_dvd_left hg' (sumF xs)
  rw [eq, ← Nat.mul_assoc] at hd
  have he' := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hg (valF xs))).mpr hd
  simp only [common, Bool.not_eq_false', List.any_eq_true, beq_iff_eq]
  exact ⟨e, he, Nat.mod_eq_zero_of_dvd he'⟩

lemma valF_append (xs ys : List (ℕ × ℕ)) :
    valF (xs ++ ys) = valF xs * valF ys := by
  simp only [valF_map, List.map_append, List.prod_append]

lemma Valid.left {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid xs :=
  ⟨fun a ha => h.1 a (List.mem_append_left _ ha), (List.pairwise_append.mp h.2).1⟩

lemma Valid.right {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) : Valid ys :=
  ⟨fun a ha => h.1 a (List.mem_append_right _ ha), (List.pairwise_append.mp h.2).2.1⟩

lemma Valid.fresh {xs ys : List (ℕ × ℕ)} (h : Valid (xs ++ ys)) (a : ℕ × ℕ) (ha : a ∈ ys) :
    ¬ a.1 ∣ valF xs := by
  have hp := (h.right.1 _ ha).1
  apply hp.coprime_iff_not_dvd.mp
  rw [valF_map]
  apply Nat.coprime_list_prod_right_iff.mpr
  intro t ht
  obtain ⟨⟨q, f⟩, hq, rfl⟩ := List.mem_map.mp ht
  have hq' : q.Prime := (h.left.1 _ hq).1
  have hlt : q < a.1 := (List.pairwise_append.mp h.2).2.2 _ hq _ ha
  exact (hp.coprime_iff_not_dvd.mpr (fun hd =>
    hlt.ne ((Nat.prime_dvd_prime_iff_eq hp hq').mp hd).symm)).pow_right f

-- At each step n is the prefix product and k + 1 primes remain.
-- The floor propagates under multiplication by any power of a prime ≥ 59.
lemma room {n p k : ℕ} (hn : 15939 ≤ n) (hp : 59 ≤ p)
    (floor : 600000000000000 ≤ n * 59 ^ (k + 1)) (bound : n * p ^ (k + 1) < 10^21) :
    16 * p + 40 ≤ n := by
  by_cases hk : k < 5
  · interval_cases k
    · norm_num at floor bound
      by_contra! h
      have hn' : 10169491525424 ≤ n := by omega
      have hp' : 635593220337 ≤ p := by omega
      have := Nat.mul_le_mul hn' hp'
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 172364263143 ≤ n := by omega
      have hp' : 10772766444 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 2)
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 2921428189 ≤ n := by omega
      have hp' : 182589260 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 3)
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 49515733 ≤ n := by omega
      have hp' : 3094731 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 4)
      omega
    · norm_num at floor bound
      by_contra! h
      have hn' : 839250 ≤ n := by omega
      have hp' : 52451 ≤ p := by omega
      have := Nat.mul_le_mul hn' (Nat.pow_le_pow_left hp' 5)
      omega
  · have hh := Nat.pow_le_pow_right (by omega : 0 < p) (by omega : 6 ≤ k + 1)
    by_contra! h
    have ht : 994 ≤ p := by omega
    have := Nat.mul_le_mul hn ((Nat.pow_le_pow_left ht 6).trans hh)
    omega

lemma Strong.grow {n : ℕ} {xs : List (ℕ × ℕ)} (h : Strong n)
    (hv : Valid xs) (hl : ∀ a ∈ xs, 59 ≤ a.1)
    (hf : ∀ a ∈ xs, ¬ a.1 ∣ n) (hn : 15939 ≤ n)
    (floor : 600000000000000 ≤ n * 59 ^ xs.length) (bound : n * valF xs < 10^21) :
    Strong (n * valF xs) := by
  induction xs generalizing n with
  | nil => simpa [valF]
  | cons a xs ih =>
    obtain ⟨p, i⟩ := a
    have hp : p.Prime := (hv.1 _ (.head _)).1
    have hi : 1 ≤ i := (hv.1 _ (.head _)).2
    have hp59 : 59 ≤ p := hl _ (.head _)
    have hmin : ∀ a ∈ (p, i) :: xs, p ≤ a.1 := by
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact le_rfl
      · exact Nat.le_of_lt (hv.lo _ hb)
    have hroom := room hn hp59 floor (lt_of_le_of_lt
      (Nat.mul_le_mul_left _ (hv.bounds hp.two_le hmin).1) bound)
    have hpow : 59 ≤ p ^ i := hp59.trans (by simpa using (Nat.pow_le_pow_right hp.pos hi))
    rw [valF, ← mul_assoc] at bound ⊢
    refine ih (h.power hp (hf _ (.head _)) hroom) hv.tail
      (fun a ha => hl a (.tail _ ha)) ?_ (hn.trans (Nat.le_mul_of_pos_right _ (pow_pos hp.pos _))) ?_ bound
    · intro a ha hd
      have ha' := (hv.tail.1 a ha).1
      rcases ha'.dvd_mul.mp hd with hd | hd
      · exact hf a (.tail _ ha) hd
      · have he := (Nat.prime_dvd_prime_iff_eq ha' hp).mp (ha'.dvd_of_dvd_pow hd)
        exact (Nat.ne_of_lt (hv.lo _ ha)) he.symm
    · rw [List.length_cons, pow_succ', ← mul_assoc] at floor
      exact floor.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left n hpow))

lemma small_budget {q : ℕ} (hq : q ∈ [3, 7, 11, 23]) :
    ∃ u, u ∣ (15939 : ℕ) ∧ ¬ q ∣ u ∧ 16 * q + 40 ≤ u := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl | rfl
  · exact ⟨1771, by decide⟩
  · exact ⟨2277, by decide⟩
  · exact ⟨1449, by decide⟩
  · exact ⟨693, by decide⟩

lemma core {a b c d : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    Strong (3 ^ a * (7 ^ b * (11 ^ c * 23 ^ d))) := by
  obtain ⟨a', rfl⟩ : ∃ a', a = a' + 2 := ⟨a - 2, by omega⟩
  obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
  obtain ⟨c', rfl⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨d', rfl⟩ : ∃ d', d = d' + 1 := ⟨d - 1, by omega⟩
  rw [show 3 ^ (a' + 2) * (7 ^ (b' + 1) * (11 ^ (c' + 1) * 23 ^ (d' + 1))) =
    15939 * (3 ^ a' * (7 ^ b' * (11 ^ c' * 23 ^ d'))) by ring]
  apply base_strong.times (by positivity)
  intro q hq hdiv
  apply small_budget
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rw [hq.dvd_mul, hq.dvd_mul, hq.dvd_mul] at hdiv
  rcases hdiv with h | h | h | h
  · exact .inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 3)).mp (hq.dvd_of_dvd_pow h))
  · exact .inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 7)).mp (hq.dvd_of_dvd_pow h)))
  · exact .inr (.inr (.inl ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 11)).mp (hq.dvd_of_dvd_pow h))))
  · exact .inr (.inr (.inr ((Nat.prime_dvd_prime_iff_eq hq (by decide : Nat.Prime 23)).mp (hq.dvd_of_dvd_pow h))))

lemma base_dvd {a b c d : ℕ} (ha : 2 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d) :
    15939 ∣ 3 ^ a * (7 ^ b * (11 ^ c * 23 ^ d)) := by
  rw [show (15939 : ℕ) = 3^2 * (7^1 * (11^1 * 23^1)) by decide]
  exact Nat.mul_dvd_mul (pow_dvd_pow 3 ha)
    (Nat.mul_dvd_mul (pow_dvd_pow 7 hb)
      (Nat.mul_dvd_mul (pow_dvd_pow 11 hc) (pow_dvd_pow 23 hd)))

lemma Strong.small {n : ℕ} (h : Strong n) (hd : 15939 ∣ n) (hw : n.Weird) :
    (sigma 1 n - 2 * n) ∈ holes := by
  rw [sigma_one_apply]
  let e := (∑ d ∈ n.divisors, d) - 2 * n
  have hn := h.1
  have ha := Nat.abundant_iff_sum_divisors.mp hw.1
  have ht := @Nat.sum_divisors_eq_sum_properDivisors_add_self n
  by_cases hh : 7 ≤ e
  · obtain ⟨t, hsub, he⟩ := h.2.2 e hh (by unfold e; omega)
    exact (hw.2 (pseudoperfect_of_excess_subset hw.1 hsub he)).elim
  by_contra hbad
  have hok : (subsetBits seed).testBit e = true := by
    have table : ∀ x : Fin 7, x.val ∉ holes → (subsetBits seed).testBit x.val = true := by
      decide +kernel
    exact table ⟨e, by omega⟩ hbad
  obtain ⟨t, hsub, he⟩ := testBit_subsetBits (by decide : seed.Nodup) hok
  apply hw.2
  apply pseudoperfect_of_excess_subset hw.1 _ he
  intro x hx
  have hx' := List.mem_toFinset.mp (hsub hx)
  obtain ⟨hx1, hx2⟩ := (show ∀ x ∈ seed, x ∣ 15939 ∧ x < 15939 by decide) x hx'
  exact Nat.mem_properDivisors.mpr ⟨hx1.trans hd, hx2.trans_le hn⟩

lemma tail_data {ys : List (ℕ × ℕ)} {lo : ℕ}
    (h : ys.foldr (fun x rest cutoff =>
        cutoff ≤ x.1 ∧ 2 < x.1 ∧ x.1.Prime ∧ Odd x.1 ∧ 0 < x.2 ∧ rest (x.1 + 2))
        (fun _ : ℕ => True) lo) : ∀ a ∈ ys, lo ≤ a.1 ∧ 0 < a.2 := by
  induction ys generalizing lo with
  | nil => simp
  | cons a ys ih =>
    rw [List.foldr_cons] at h
    obtain ⟨hl, -, -, -, he, ht⟩ := h
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hb
    · exact ⟨hl, he⟩
    · obtain ⟨h1, h2⟩ := ih ht _ hb
      exact ⟨by omega, h2⟩

lemma live_of_pre {pre ys : List (ℕ × ℕ)}
    (hstrong0 : Strong (valF pre)) (hdvd0 : 15939 ∣ valF pre)
    (hn0 : 15939 ≤ valF pre) (hfloor : 600000000000000 ≤ valF pre * 59 ^ ys.length)
    (hl : ∀ x ∈ ys, 59 ≤ x.1) (hv : Valid (pre ++ ys))
    (hcap : valF (pre ++ ys) < 10^21) (hw : (valF (pre ++ ys)).Weird) :
    Live 1 1 (pre ++ ys) := by
  have hstrong : Strong (valF (pre ++ ys)) := by
    rw [valF_append] at hcap ⊢
    exact hstrong0.grow hv.right hl hv.fresh hn0 hfloor hcap
  have hsmall : (sigma 1 (valF (pre ++ ys)) - 2 * valF (pre ++ ys)) ∈ holes := by
    apply hstrong.small _ hw
    rw [valF_append]
    exact dvd_mul_of_dvd_left hdvd0 _
  have he : 2 * valF (pre ++ ys) < sigma 1 (valF (pre ++ ys)) := by
    rw [sigma_one_apply]
    exact Nat.abundant_iff_sum_divisors.mp hw.1
  refine ⟨hv, by decide, by simpa using hcap,
    sigma 1 (valF (pre ++ ys)) - 2 * valF (pre ++ ys), hsmall, ?_⟩
  rw [one_mul, one_mul, ← hv.sigma]
  omega

/-- Prefix mass and divisor sum after fixing the power of 59. -/
def mass (c d f : ℕ) := 63 * 11^c * 23^d * 59^f
def total (c d f : ℕ) := 104 * geom 11 c * geom 23 d * geom 59 f

set_option maxHeartbeats 1500000 in
lemma prefix_cases (c d f : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (hf : 1 ≤ f)
    (bound : mass c d f * 63^5 < 10^21)
    (ok : common (mass c d f) (total c d f) = false) :
    (c=1 ∧ d=4 ∧ f=2) ∨ (c=4 ∧ d=1 ∧ f=2) := by
  have check : ∀ a : Fin 7, ∀ b : Fin 6, ∀ z : Fin 5,
      1 ≤ a.val → 1 ≤ b.val → 1 ≤ z.val →
      mass a.val b.val z.val * 63^5 < 10^21 →
      common (mass a.val b.val z.val) (total a.val b.val z.val) = false →
      (a.val=1 ∧ b.val=4 ∧ z.val=2) ∨ (a.val=4 ∧ b.val=1 ∧ z.val=2) := by
    decide +kernel
  have mono {i j k : ℕ} (a : i ≤ c) (b : j ≤ d) (z : k ≤ f) :
      mass i j k * 63^5 < 10^21 := by
    refine lt_of_le_of_lt ?_ bound
    unfold mass
    gcongr <;> decide
  have u : c < 7 := by
    by_contra! h
    exact (by decide : ¬ mass 7 1 1 * 63^5 < 10^21) (mono h hd hf)
  have v : d < 6 := by
    by_contra! h
    exact (by decide : ¬ mass 1 6 1 * 63^5 < 10^21) (mono hc h hf)
  have z : f < 5 := by
    by_contra! h
    exact (by decide : ¬ mass 1 1 5 * 63^5 < 10^21) (mono hc hd h)
  exact check ⟨c,u⟩ ⟨d,v⟩ ⟨f,z⟩ hc hd hf bound ok

/-- At each remaining prefix, the cap lets us compare the two residues
as actual integers. No enumeration of the five tail primes is needed. -/
lemma unique_tail {b s u t w : ℕ} (eq : s*u = 2*(b*t)+6)
    (small : 6*t < s) (rep : 6*w < s) (cert : (2*b*w+6)%s = 0) : t=w := by
  have hm : 2*b*w+6 ≡ 0 [MOD s] := Nat.modEq_zero_iff_dvd.mpr (Nat.dvd_of_mod_eq_zero cert)
  have hn : 2*b*t+6 ≡ 0 [MOD s] :=
    Nat.modEq_zero_iff_dvd.mpr ⟨u, by rw [Nat.mul_assoc]; exact eq.symm⟩
  have h := (hn.mul_left w).trans (by simpa using (hm.mul_right t).symm :
    w*0 ≡ (2*b*w+6)*t [MOD s])
  rw [mul_add, add_mul, show w*(2*b*t)=2*b*w*t by ac_rfl] at h
  have h' := Nat.ModEq.add_left_cancel' _ h
  rw [mul_comm w] at h'
  change (6*w)%s = (6*t)%s at h'
  rw [Nat.mod_eq_of_lt rep, Nat.mod_eq_of_lt small] at h'
  omega

lemma excess {s b t u e : ℕ} (h : s*u = 2*(b*t)+e)
    (he : e=2 ∨ e=5 ∨ e=6) (hs : 6 ∣ s) (hb : 6 ∣ 2*b) : e=6 := by
  have hd : 6 ∣ 2*b*t+e := by rw [mul_assoc, ← h]; exact dvd_mul_of_dvd_left hs _
  have hx : 6 ∣ e := (Nat.dvd_add_iff_right (dvd_mul_of_dvd_left hb t)).mpr hd
  omega

lemma tail_bound {b t s : ℕ} (cap : b*t < 10^21)
    (test : 6*10^21 ≤ b*s) : 6*t < s := by
  by_contra! h
  have hh := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left cap (by decide : 0 < 6)) test
  rw [mul_left_comm] at hh
  exact (not_le_of_gt hh) (Nat.mul_le_mul_left b h)

set_option maxHeartbeats 500000 in
lemma eliminate (c d f : ℕ) (hc : 1 ≤ c) (hd : 1 ≤ d) (hf : 1 ≤ f)
    {ys : List (ℕ × ℕ)} (hlen : ys.length = 5) (lo : ∀ x ∈ ys, 63 ≤ x.1)
    (h : Live (mass c d f) (total c d f) ys) : False := by
  have floor := (h.valid.bounds (by decide : 2 ≤ 63) lo).1
  rw [hlen] at floor
  have bd := lt_of_le_of_lt (Nat.mul_le_mul_left _ floor) h.cap
  have cap := h.cap
  obtain ⟨e, he, eq⟩ := h.tiny
  simp only [holes, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases prefix_cases c d f hc hd hf bd h.uncommon with
    ⟨rfl,rfl,rfl⟩ | ⟨rfl,rfl,rfl⟩
  · clear bd floor
    change 675069679053 * valF ys < 10^21 at cap
    change 1292876209248 * sumF ys = 2*(675069679053 * valF ys)+e at eq
    have e6 := excess eq he (by decide) (by decide)
    rw [e6] at eq
    have t := unique_tail (w:=27772293457) eq (tail_bound cap (by decide)) (by decide) (by decide)
    rw [t] at cap
    exact (by decide : ¬ 675069679053 * 27772293457 < 10^21) cap
  · clear bd floor
    change 73848750129 * valF ys < 10^21 at cap
    change 142341401280 * sumF ys = 2*(73848750129 * valF ys)+e at eq
    have e6 := excess eq he (by decide) (by decide)
    rw [e6] at eq
    have t := unique_tail (w:=9975283053) eq (tail_bound cap (by decide)) (by decide) (by decide)
    have cop : Nat.Coprime 3 (valF ys) := by
      rw [valF_map]
      apply Nat.coprime_list_prod_right_iff.mpr
      intro a ha
      obtain ⟨⟨q,i⟩, hq, rfl⟩ := List.mem_map.mp ha
      have qprime : Nat.Prime q := (h.valid.1 _ hq).1
      have big : 63 ≤ q := lo _ hq
      exact (qprime.coprime_iff_not_dvd.mpr
        (Nat.not_dvd_of_pos_of_lt (by decide : 0 < 3) (lt_of_lt_of_le (by decide : 3 < 63) big))).symm.pow_right i
    rw [t] at cop
    exact (by decide : ¬ Nat.Coprime 3 9975283053) cop

lemma close_tail {c d f : ℕ} (hf : 1 ≤ f) {ys : List (ℕ × ℕ)} (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hlen : ys.length = 5) (ht : ∀ x ∈ ys, 63 ≤ x.1 ∧ 0 < x.2)
    (hpair : (∀ x ∈ [(3, 2), (7, 1), (11, c), (23, d)] ++ ((59,f) :: ys), x.1.Prime) ∧
      ([(3, 2), (7, 1), (11, c), (23, d)] ++ ((59,f) :: ys)).Pairwise (fun (x y : ℕ × ℕ) => x.1 < y.1))
    (hcap : (([(3, 2), (7, 1), (11, c), (23, d)] ++ ((59,f) :: ys)).map
      fun ((p, e) : ℕ × ℕ) => p ^ e).prod < 10 ^ 21)
    (hw : (([(3, 2), (7, 1), (11, c), (23, d)] ++ ((59,f) :: ys)).map
      fun ((p, e) : ℕ × ℕ) => p ^ e).prod.Weird) : False := by
  let pre : List (ℕ × ℕ) := [(3, 2), (7, 1), (11, c), (23, d)]
  have hv : Valid (pre ++ ((59,f) :: ys)) := by
    refine ⟨fun x hx => ⟨hpair.1 x hx, ?_⟩, hpair.2⟩
    simp only [pre, List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    rcases hx with (rfl | rfl | rfl | rfl) | rfl | hx
    · decide
    · decide
    · exact hc
    · exact hd
    · exact hf
    · exact (ht _ hx).2
  have hl : ∀ x ∈ (59,f) :: ys, 59 ≤ x.1 := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact le_rfl
    · exact le_trans (by decide : 59 ≤ 63) (ht x hx).1
  have hstrong : Strong (valF pre) := by
    simp only [pre, valF, mul_one]
    exact core le_rfl le_rfl hc hd
  have hdvd : 15939 ∣ valF pre := by
    simp only [pre, valF, mul_one]
    exact base_dvd le_rfl le_rfl hc hd
  have hn : 15939 ≤ valF pre := hstrong.1
  have hflo : 600000000000000 ≤ valF pre * 59 ^ ((59,f)::ys).length := by
    rw [List.length_cons, hlen]
    exact le_trans (by decide : 600000000000000 ≤ 15939 * 59 ^ 6) (Nat.mul_le_mul_right _ hn)
  rw [← valF_map] at hcap hw
  have live := live_of_pre hstrong hdvd hn hflo hl hv hcap hw
  exact eliminate c d f hc hd hf hlen (fun x hx => (ht x hx).1)
    live.tail.tail.tail.tail.tail

end Fixed59

open Fixed59

theorem OMA.solution : OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2 := by
  dsimp only [OMA.R_Erdos470_erdos_470_variants_odd_weird_10_pow_21_R1_H1_R2_H4_R1_H1_R3_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H3_R1.H2]
  intro xs ys ⟨hslots, hys, hlen⟩ hpair hcap hw _
  rcases xs with _ | ⟨⟨p0, a⟩, _ | ⟨⟨p1, b⟩, _ | ⟨⟨p2, c⟩, _ | ⟨⟨p3, d⟩, _ | ⟨⟨p4, f⟩, _ | ⟨x6, xt⟩⟩⟩⟩⟩⟩ <;> simp at hslots
  obtain ⟨⟨_, rfl, _, rfl⟩, ⟨_, rfl, _, rfl⟩, ⟨_, rfl, hc⟩, ⟨_, rfl, hd⟩, ⟨_, rfl, hf⟩⟩ := hslots
  exact close_tail hf hc hd hlen (tail_data hys) hpair hcap hw

