import OMAReductions.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1
import Mathlib.NumberTheory.LegendreSymbol.Basic
import Mathlib.Data.Nat.Choose.Factorization

/-!
A prime-free two-way criterion for the 3 mod 4 step of Erdos 1072(ii).
See integer_criterion, converse and forced. Neither the conjecture nor its
negation is assumed in the proof of integer_criterion. H1 is the standard
dyadic PNT for this progression. H2 is conjectural and numerics suggest
testing the reverse direction as well.
-/
namespace OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1_H2_R1
open Nat Finset
open scoped Classical

private def mask (n : ℕ) := (n/2)! * ∏ j ∈ range n, (j^2+1)
private def strip (n d : ℕ) := n ! / Nat.gcd (n !) (d^n)
private def facProd (t : ℕ) := ∏ k ∈ range (t+1), (k !+1)
private def hits (p t : ℕ) := ∃ k ≤ t, (k ! : ZMod p) = -1
private def window (n : ℕ) :=
  (range (n+1)).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ n/2 < p)
private noncomputable def missed (n t : ℕ) := (window n).filter (fun p => ¬hits p t)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef220fb6dda53e828969f30f91940cda2f4e1404/reductions/oeis-a377879.R1.lean#L115-L124 (via LTS Wiki)
lemma not_dvd_sq_add_one_of_mod_four_eq_three {p m : ℕ} (hp : p.Prime) (hp4 : p % 4 = 3) :
    ¬ p ∣ m ^ 2 + 1 := by
  intro hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hz : ((m ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff (m ^ 2 + 1) p).mpr hdvd
  have hsq : (m : ZMod p) ^ 2 = -1 := by
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hne : p % 4 ≠ 3 := ZMod.exists_sq_eq_neg_one_iff.mp ⟨(m : ZMod p), by rw [← sq, hsq]⟩
  exact hne hp4

private lemma mask_iff {p n : ℕ} (hp : p.Prime) (hle : p ≤ n) :
    ¬p ∣ mask n ↔ p % 4 = 3 ∧ n/2 < p := by
  let : Fact p.Prime := ⟨hp⟩
  rw [mask, hp.dvd_mul, hp.dvd_factorial, hp.prime.dvd_finsetProd_iff, not_or]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_,by omega⟩
    by_contra h3
    obtain ⟨x,hx⟩ := ZMod.exists_sq_eq_neg_one_iff.mpr h3
    apply h₂
    refine ⟨x.val,mem_range.mpr (lt_of_lt_of_le x.val_lt hle),?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.natCast_zmod_val,sq,← hx,neg_add_cancel]
  · rintro ⟨h₃,h⟩
    exact ⟨by omega, fun ⟨_,_,hd⟩ => not_dvd_sq_add_one_of_mod_four_eq_three hp h₃ hd⟩

private lemma hit_iff {p t : ℕ} (hp : p.Prime) :
    p ∣ facProd t ↔ hits p t := by
  simp only [facProd,hits,hp.prime.dvd_finsetProd_iff,mem_range,Nat.lt_succ_iff]
  apply exists_congr
  intro k
  rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,eq_neg_iff_add_eq_zero]

private lemma strip_pos (n d : ℕ) : 0 < strip n d :=
  Nat.div_pos (Nat.le_of_dvd (factorial_pos n) (Nat.gcd_dvd_left _ _))
    (Nat.gcd_pos_of_pos_left _ (factorial_pos n))

private lemma outside {p n : ℕ} (hp : p.Prime) (hn : 0 < n) (h : n/2 < p) (hle : p ≤ n) :
    (n !).factorization p = 1 := by
  have hp2 := hp.two_le
  have hh : n < p^2 := by nlinarith [show n < 2*p by omega]
  rw [Nat.factorization_factorial hp (Nat.log_lt_of_lt_pow hn.ne' hh),
    show Ico 1 2 = ({1} : Finset ℕ) by decide, sum_singleton, pow_one]
  exact Nat.div_eq_of_lt_le (by simpa using hle) (by omega)

private lemma strip_eq (n d : ℕ) (hn : 0 < n) (hd : d ≠ 0) (hm : mask n ∣ d) :
    strip n d = ∏ p ∈ (window n).filter (fun p => ¬p ∣ d), p := by
  have val (p : ℕ) : (strip n d).factorization p =
      (n !).factorization p - min ((n !).factorization p) (n * d.factorization p) := by
    rw [strip,Nat.factorization_div (Nat.gcd_dvd_left _ _),
      Nat.factorization_gcd (factorial_ne_zero _) (pow_ne_zero _ hd), Nat.factorization_pow]
    simp
  have zero {p : ℕ} (hp : p.Prime) (h : p ∣ d) : (strip n d).factorization p = 0 := by
    have le := (Nat.factorization_factorial_le_div_pred hp n).trans (Nat.div_le_self _ _)
    have h' := Nat.le_mul_of_pos_right n (hp.factorization_pos_of_dvd hd h)
    rw [val,min_eq_left (le.trans h'),tsub_self]
  have info {p : ℕ} (h : p ∈ (strip n d).primeFactors) :
      p ∈ (window n).filter (fun p => ¬p ∣ d) ∧ (strip n d).factorization p = 1 := by
    obtain ⟨hp,hp',_⟩ := Nat.mem_primeFactors.mp h
    have hnd : ¬p ∣ d := fun h =>
      (hp.factorization_pos_of_dvd (strip_pos n d).ne' hp').ne' (zero hp h)
    have hle : p ≤ n := hp.dvd_factorial.mp (dvd_trans hp' (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left (n !) (d^n))))
    have hh := (mask_iff hp hle).mp (fun h => hnd (dvd_trans h hm))
    refine ⟨mem_filter.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hp,hh⟩,hnd⟩,?_⟩
    rw [val,Nat.factorization_eq_zero_of_not_dvd hnd,outside hp hn hh.2 hle]
    simp
  have hsf : Squarefree (strip n d) := by
    rw [Nat.squarefree_iff_factorization_le_one (strip_pos n d).ne']
    intro p
    by_cases h : p ∈ (strip n d).primeFactors
    · exact (info h).2.le
    · simp only [Nat.mem_primeFactors, not_and] at h
      rw [(Nat.factorization_eq_zero_iff _ _).mpr (by tauto)]
      omega
  have he : (strip n d).primeFactors = (window n).filter (fun p => ¬p ∣ d) := by
    ext p
    refine ⟨fun h => (info h).1,fun h => ?_⟩
    simp only [window,mem_filter,mem_range] at h
    obtain ⟨⟨hpn,hp,_,hlt⟩,hnd⟩ := h
    have heq : (strip n d).factorization p = 1 := by
      rw [val,Nat.factorization_eq_zero_of_not_dvd hnd,outside hp hn hlt (by omega)]
      simp
    rw [Nat.mem_primeFactors]
    exact ⟨hp,by by_contra h'; rw [Nat.factorization_eq_zero_of_not_dvd h'] at heq; omega,
      (strip_pos n d).ne'⟩
  rw [←he, Nat.prod_primeFactors_of_squarefree hsf]

private lemma mem_window {n p : ℕ} :
    p ∈ window n ↔ p ≤ n ∧ p.Prime ∧ p % 4 = 3 ∧ n/2 < p := by
  simp [window]
private lemma mask_ne (n : ℕ) : mask n ≠ 0 :=
  mul_ne_zero (factorial_ne_zero _) (prod_ne_zero_iff.mpr (by intros; omega))
private lemma facProd_ne (t : ℕ) : facProd t ≠ 0 :=
  prod_ne_zero_iff.mpr (by intros; omega)

private def remQ (n t : ℕ) := strip n (mask n * facProd t)

private lemma rem_eq (n t : ℕ) (hn : 0 < n) :
    remQ n t = ∏ p ∈ missed n t, p := by
  rw [remQ,strip_eq n _ hn (mul_ne_zero (mask_ne n) (facProd_ne t)) (dvd_mul_right _ _)]
  have he : (window n).filter (fun p => ¬p ∣ mask n * facProd t) = missed n t := by
    ext p
    rw [missed,mem_filter,mem_filter]
    refine and_congr_right (fun h => ?_)
    obtain ⟨hl,hp,h'⟩ := mem_window.mp h
    rw [hp.dvd_mul,not_or,hit_iff hp,and_iff_right ((mask_iff hp hl).mpr h')]
  rw [he]

private lemma rem_bounds (n t : ℕ) (hn : 4 ≤ n) :
    ((missed n t).card : ℝ) * Real.log n ≤ 2 * Real.log (remQ n t) ∧
    Real.log (remQ n t) ≤ ((missed n t).card : ℝ) * Real.log n := by
  have info {p : ℕ} (h : p ∈ missed n t) := mem_window.mp (mem_filter.mp h).1
  rw [rem_eq _ _ (by omega),Nat.cast_prod,Real.log_prod (by
    intro p hp; exact_mod_cast (info hp).2.1.ne_zero),Finset.mul_sum]
  have hsum : ((missed n t).card : ℝ) * Real.log n =
      ∑ _p ∈ missed n t, Real.log n := by simp
  rw [hsum]
  constructor
  · apply sum_le_sum
    intro p hp
    obtain ⟨_,hprime,_,hlt⟩ := info hp
    have h2 := hprime.two_le
    have he := Real.log_pow (p : ℝ) 2
    rw [Nat.cast_ofNat] at he
    rw [← he]
    apply Real.log_le_log (by positivity)
    exact_mod_cast (show n ≤ p^2 by nlinarith [show n < 2*p by omega])
  · apply sum_le_sum
    intro p hp
    have pp := (info hp).2.1.pos
    exact Real.log_le_log (by positivity) (by exact_mod_cast (info hp).1)

private noncomputable def exceptional (K N : ℕ) :=
  (range N).filter (fun p => p.Prime ∧ p % 4 = 3 ∧
    ∀ k : ℕ, K*k ≤ p → (k ! : ZMod p) ≠ -1)

private lemma split_count {K n : ℕ} (hk : 0 < K) :
    (exceptional K n).card ≤ (exceptional K (n/2+1)).card + (missed n (n/(2*K))).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro p h
  simp only [exceptional,missed,mem_union,mem_filter,mem_range,mem_window] at h ⊢
  obtain ⟨hp,hq,hr,hs⟩ := h
  by_cases hlt : p ≤ n/2
  · exact Or.inl ⟨by omega,hq,hr,hs⟩
  refine Or.inr ⟨⟨by omega,hq,hr,by omega⟩,fun ⟨k,hk',he⟩ => ?_⟩
  have le := (Nat.le_div_iff_mul_le (by positivity : 0 < 2*K)).mp hk'
  exact hs k (by nlinarith [show n < 2*p by omega]) he

private lemma reverse_count {K n : ℕ} (hk : 0 < K) :
    (missed n (n/K)).card ≤ (exceptional K (n+1)).card := by
  apply card_le_card
  intro p h
  simp only [exceptional,missed,mem_filter,mem_range,mem_window] at h ⊢
  obtain ⟨⟨hle,hp,h3,_⟩,hm⟩ := h
  exact ⟨by omega,hp,h3,fun k h he => hm ⟨k,(Nat.le_div_iff_mul_le hk).mpr
    (by rw [mul_comm]; exact h.trans hle),he⟩⟩

private lemma scale {n : ℕ} (hn : 64 ≤ n) :
    Real.log n ≤ (3/2 : ℝ) * Real.log (n/2+1 : ℕ) := by
  let u := n/2+1
  have h : n^2 ≤ u^3 := by
    have hu : 4 ≤ u := by unfold u; omega
    calc
      n^2 ≤ (2*u)^2 := Nat.pow_le_pow_left (by unfold u; omega) _
      _ ≤ u^3 := by nlinarith [Nat.mul_le_mul_right (u^2) hu]
  have h' := Real.log_le_log (show (0:ℝ) < (n:ℝ)^2 by positivity)
    (show (n:ℝ)^2 ≤ (u:ℝ)^3 by exact_mod_cast h)
  rw [Real.log_pow,Real.log_pow] at h'
  change Real.log n ≤ (3/2 : ℝ) * Real.log (u:ℝ)
  push_cast at h'
  linarith

private lemma inductive_bound (K M C : ℕ) (hk : 0 < K) (hc : 64 ≤ C)
    (h : ∀ n : ℕ, C ≤ n →
      16 * (M:ℝ) * Real.log (remQ n (n/(2*K))) ≤ n) (n : ℕ) :
    (M:ℝ) * (exceptional K n).card * Real.log n ≤
      n + (M:ℝ) * C * Real.log n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hlog := Real.log_natCast_nonneg n
    by_cases small : n < C
    · have hcard : (exceptional K n).card ≤ C :=
        (card_filter_le _ _).trans (by rw [card_range]; omega)
      exact le_add_of_nonneg_of_le (by positivity)
        (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hcard) (by positivity)) hlog)
    have hn : 64 ≤ n := by omega
    let u := n/2+1
    have hu : u < n := by unfold u; omega
    have hu' : 16*(u:ℝ) ≤ 9*n := by
      exact_mod_cast (show 16*u ≤ 9*n by unfold u; omega)
    have hu0 : 0 < u := by unfold u; omega
    have i := ih u hu
    have hl := scale hn
    let e := (M:ℝ) * (exceptional K u).card - (M:ℝ)*C
    have est : e * Real.log n ≤ 3/2 * (u:ℝ) := by
      by_cases he : 0 ≤ e
      · have tmp : e * Real.log u ≤ u := by unfold e; linarith
        calc
          _ ≤ e * (3/2 * Real.log u) := mul_le_mul_of_nonneg_left hl he
          _ = 3/2 * (e * Real.log u) := by ring
          _ ≤ _ := by linarith
      · exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith) hlog) (by positivity)
    have localB := (rem_bounds n (n/(2*K)) (by omega)).1
    have loc := mul_le_mul_of_nonneg_left localB (show (0:ℝ) ≤ M by positivity)
    have sumB : ((exceptional K n).card : ℝ) ≤
        (exceptional K u).card + ((missed n (n/(2*K))).card : ℝ) := by
      exact_mod_cast (split_count (n:=n) hk)
    have fin := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left sumB
      (show (0:ℝ) ≤ M by positivity)) hlog
    unfold e at est
    linarith only [est,hu',loc,h n (by omega),fin,show (0:ℝ) ≤ n by positivity]

private lemma absorb (a : ℝ) :
    ∃ B : ℕ, ∀ n : ℕ, B ≤ n → a * Real.log n ≤ (n:ℝ) := by
  have h := (Real.isLittleO_log_id_atTop.const_mul_left a).bound (show (0:ℝ) < 1 by norm_num)
  obtain ⟨B,hB⟩ := Filter.eventually_atTop.1 (Filter.Tendsto.eventually
    (tendsto_natCast_atTop_atTop (R := ℝ)) h)
  refine ⟨B,fun n hn => ?_⟩
  have b := hB n hn
  simp only [id_eq,Real.norm_eq_abs,one_mul,abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n)] at b
  exact le_trans (le_abs_self _) b

private theorem log_criterion : OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1.H2 ↔
    ∀ K m : ℕ, 1 ≤ K → 1 ≤ m → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      (m:ℝ) * Real.log (remQ n (n/K)) ≤ n := by
  constructor
  · intro h K m hk hm
    obtain ⟨B,_,hB⟩ := h K (2*m) hk (by omega)
    refine ⟨max 4 B,fun n hn => ?_⟩
    have H := hB (n+1) (by omega)
    change ((2*m : ℕ):ℝ) * (exceptional K (n+1)).card * Real.log (↑(n+1 : ℕ)) ≤
      (↑(n+1 : ℕ) : ℝ) at H
    have h' : (m:ℝ) * Real.log (remQ n (n/K)) ≤
        m * (((exceptional K (n+1)).card:ℝ) * Real.log (↑(n+1:ℕ))) := by
      refine mul_le_mul_of_nonneg_left ((rem_bounds _ _ (by omega : 4 ≤ n)).2.trans ?_) (by positivity)
      exact mul_le_mul (Nat.cast_le.mpr (reverse_count hk))
        (Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.cast_le.mpr (by omega)))
        (Real.log_natCast_nonneg _) (by positivity)
    have h1 : (1:ℝ) ≤ n := by exact_mod_cast (show 1 ≤ n by omega)
    push_cast at H h'
    linarith
  · intro h K m hk hm
    obtain ⟨C,hC⟩ := h (2*K) (16*(2*m)) (by omega) (by omega)
    obtain ⟨B,hB⟩ := absorb (((2*m:ℕ):ℝ) * (max C 64 : ℕ))
    refine ⟨max B 2,by omega,fun n hn => ?_⟩
    have b := hB n (by omega)
    have i := inductive_bound K (2*m) (max C 64) hk (by omega) (by
      intro j hj
      have hh := hC j (by omega)
      push_cast at hh ⊢
      exact hh) n
    change (m:ℝ) * (exceptional K n).card * Real.log n ≤ n
    push_cast at i b
    linarith

/-- An exact integer test, in either direction. A fixed K and m with strict
reverse inequality for arbitrarily large n suffice to refute the step. -/
theorem integer_criterion : OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1.H2 ↔
    ∀ K m : ℕ, 1 ≤ K → 1 ≤ m → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
      let D := (n/2)! * (∏ j ∈ range n, (j^2+1)) *
        (∏ k ∈ range (n/K+1), (k !+1))
      (n ! / Nat.gcd (n !) (D^n))^m ≤ 2^n := by
  rw [log_criterion]
  constructor
  · intro h K m hk hm
    obtain ⟨B,hB⟩ := h K (2*m) hk (by omega)
    refine ⟨B,fun n hn => ?_⟩
    change remQ n (n/K) ^ m ≤ 2^n
    have pos : 0 < remQ n (n/K) := strip_pos _ _
    have hb := hB n hn
    push_cast at hb
    have le : (remQ n (n/K):ℝ)^m ≤ (2:ℝ)^n := by
      rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,Real.log_pow]
      nlinarith [Real.log_two_gt_d9,show (0:ℝ) ≤ n by positivity]
    exact_mod_cast le
  · intro h K m hk hm
    obtain ⟨B,hB⟩ := h K m hk hm
    refine ⟨B,fun n hn => ?_⟩
    have hb : remQ n (n/K)^m ≤ 2^n := hB n hn
    have pos : 0 < remQ n (n/K) := strip_pos _ _
    have le := Real.log_le_log (show (0:ℝ) < (remQ n (n/K):ℝ)^m by positivity)
      (show (remQ n (n/K):ℝ)^m ≤ (2:ℝ)^n by exact_mod_cast hb)
    rw [Real.log_pow,Real.log_pow] at le
    nlinarith [Real.log_two_lt_d9,show (0:ℝ) ≤ n by positivity]

private lemma window_eq (n : ℕ) (hn : 0 < n) :
    strip n (mask n) = ∏ p ∈ window n, p := by
  rw [strip_eq n _ hn (mask_ne n) (dvd_refl _)]
  have he : (window n).filter (fun p => ¬p ∣ mask n) = window n := by
    refine filter_true_of_mem (fun p h => ?_)
    obtain ⟨hl,hp,hm⟩ := mem_window.mp h
    exact (mask_iff hp hl).mpr hm
  rw [he]

private lemma partition (n t : ℕ) (hn : 0 < n) :
    strip n (mask n) = Nat.gcd (strip n (mask n)) (facProd t) * remQ n t := by
  let good := (window n).filter (fun p => hits p t)
  have dvd : (∏ p ∈ good, p) ∣ facProd t := by
    refine Finset.prod_primes_dvd _ (fun p h =>
      (mem_window.mp (mem_filter.mp h).1).2.1.prime) ?_
    intro p h
    obtain ⟨hw,hh⟩ := mem_filter.mp h
    exact (hit_iff (mem_window.mp hw).2.1).mpr hh
  have cop : (remQ n t).Coprime (facProd t) := by
    rw [rem_eq _ _ hn,Nat.coprime_prod_left_iff]
    intro p h
    obtain ⟨hw,hh⟩ := mem_filter.mp h
    have hp := (mem_window.mp hw).2.1
    exact hp.coprime_iff_not_dvd.mpr (fun hd => hh ((hit_iff hp).mp hd))
  have split : strip n (mask n) = (∏ p ∈ good, p) * remQ n t := by
    rw [window_eq n hn,rem_eq _ _ hn]
    exact (prod_filter_mul_prod_filter_not (window n) (fun p => hits p t) (fun p => p)).symm
  rw [split, Nat.Coprime.gcd_mul_right_cancel _ cop, Nat.gcd_eq_left dvd]

private lemma mass (n t : ℕ) (hn : 0 < n) :
    (∑ p ∈ window n, Real.log p) =
      Real.log (Nat.gcd (strip n (mask n)) (facProd t)) + Real.log (remQ n t) := by
  have hp : (Nat.gcd (strip n (mask n)) (facProd t)) ≠ 0 :=
    (Nat.gcd_pos_of_pos_left _ (strip_pos _ _)).ne'
  have hr : remQ n t ≠ 0 := (strip_pos _ _).ne'
  have s := congrArg (fun a : ℕ => Real.log (a:ℝ)) (partition n t hn)
  conv_lhs at s => rw [window_eq n hn]
  rw [Nat.cast_prod, Real.log_prod (by
    intro p h; exact_mod_cast (mem_window.mp h).2.1.ne_zero),Nat.cast_mul,
    Real.log_mul (by exact_mod_cast hp) (by exact_mod_cast hr)] at s
  exact s

/-- The dyadic prime number theorem in the progression 3 mod 4.
Both sides are used to make the reduction reversible. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let S := (range (n+1)).filter (fun p => p.Prime ∧ p % 4 = 3 ∧ n/2 < p)
    (m:ℝ) * |(∑ p ∈ S, Real.log p) - (n:ℝ)/4| ≤ n

/-- Cancellation by a short factorial product. This is the open
arithmetic input. The expression involves only two ordinary gcds. -/
def H2 : Prop :=
  ∀ K m : ℕ, 1 ≤ K → 1 ≤ m → ∃ B : ℕ, ∀ n : ℕ, B ≤ n →
    let D := (n/2)! * (∏ j ∈ range n, (j^2+1))
    let A := n ! / Nat.gcd (n !) (D^n)
    let F := ∏ k ∈ range (n/K+1), (k !+1)
    (m:ℝ) * ((n:ℝ)/4 - Real.log (Nat.gcd A F)) ≤ n


theorem converse (h₁ : H1) (h : OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1.H2) : H2 := by
  intro K m hk hm
  obtain ⟨B,hB⟩ := h₁ (2*m) (by omega)
  obtain ⟨C,hC⟩ := log_criterion.mp h K (2*m) hk (by omega)
  refine ⟨B+C+1, fun n hn => ?_⟩
  have b : ((2*m:ℕ):ℝ) * |(∑ p ∈ window n, Real.log p) - (n:ℝ)/4| ≤ n :=
    hB n (by omega)
  have c := hC n (by omega)
  rw [mass n (n/K) (by omega)] at b
  push_cast at b c
  have t := (mul_le_mul_of_nonneg_left (neg_le_abs _) (by positivity)).trans b
  change (m:ℝ) * ((n:ℝ)/4 -
      Real.log (Nat.gcd (strip n (mask n)) (facProd (n/K)))) ≤ n
  linarith

/-- A necessary condition at *every* fixed scale C. The product only uses
factorials up to x, yet its distinct prime divisors congruent to 3 mod 4 in
(4 C x, 8 C x] must eventually have product at least 2^(C x). -/
theorem forced (h₁ : H1) (h : OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1.H2)
    (C : ℕ) (hc : 1 ≤ C) :
    ∃ B : ℕ, ∀ x : ℕ, B ≤ x →
      let S := (range (8*C*x+1)).filter (fun p =>
        p.Prime ∧ p % 4 = 3 ∧ 4*C*x < p ∧ ∃ k ≤ x, p ∣ k ! + 1)
      2^(C*x) ≤ ∏ p ∈ S, p := by
  obtain ⟨B,hB⟩ := converse h₁ h (8*C) 8 (by omega) (by omega)
  refine ⟨B+1,fun x hx => ?_⟩
  let n := 8*C*x
  have hn : 0 < n := by
    have xpos : 0 < x := by omega
    unfold n
    positivity
  have he : n/(8*C) = x := Nat.mul_div_cancel_left x (by omega)
  have hxn : x ≤ n := Nat.le_mul_of_pos_left _ (by omega)
  have b : ((8:ℕ):ℝ) * ((n:ℝ)/4 -
      Real.log (Nat.gcd (strip n (mask n)) (facProd (n/(8*C))))) ≤ n := hB n (by omega)
  rw [he] at b
  have hg : Nat.gcd (strip n (mask n)) (facProd x) =
      ∏ p ∈ (window n).filter (fun p => hits p x), p := by
    apply Nat.eq_of_mul_eq_mul_right (show 0 < remQ n x from strip_pos _ _)
    rw [← partition n x hn,window_eq n hn,rem_eq _ _ hn]
    exact (prod_filter_mul_prod_filter_not (window n) (fun p => hits p x) (fun p => p)).symm
  have eq : (range (8*C*x+1)).filter (fun p =>
        p.Prime ∧ p % 4 = 3 ∧ 4*C*x < p ∧ ∃ k ≤ x, p ∣ k ! + 1) =
      (window n).filter (fun p => hits p x) := by
    have hh : n/2 = 4*C*x := by
      rw [show n=4*C*x*2 by unfold n; ring,Nat.mul_div_cancel _ (by decide : 0 < 2)]
    ext p
    have eh : (∃ k ≤ x, p ∣ k ! + 1) ↔ hits p x := by
      unfold hits
      apply exists_congr
      intro k
      rw [← ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,eq_neg_iff_add_eq_zero]
    simp only [mem_filter,mem_window,mem_range,Nat.lt_succ_iff,eh,hh]
    unfold n
    tauto
  dsimp only
  rw [eq,←hg]
  have pos := Nat.gcd_pos_of_pos_left (facProd x) (strip_pos n (mask n))
  have le : (2:ℝ)^(C*x) ≤ (Nat.gcd (strip n (mask n)) (facProd x):ℝ) := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    have hn' : (n:ℝ) = 8*(C:ℝ)*x := by unfold n; push_cast; ring
    rw [hn'] at b
    push_cast at b ⊢
    nlinarith [mul_le_mul_of_nonneg_left Real.log_two_lt_d9.le
      (show (0:ℝ) ≤ C*x by positivity)]
  exact_mod_cast le

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1.H2 := by
  intro h₁ h₂
  apply log_criterion.mpr
  intro K m hk hm
  obtain ⟨B,hB⟩ := h₁ (2*m) (by omega)
  obtain ⟨C,hC⟩ := h₂ K (2*m) hk (by omega)
  refine ⟨B+C+1, fun n hn => ?_⟩
  have b : ((2*m:ℕ):ℝ) * |(∑ p ∈ window n, Real.log p) - (n:ℝ)/4| ≤ n :=
    hB n (by omega)
  have c : ((2*m:ℕ):ℝ) * ((n:ℝ)/4 -
      Real.log (Nat.gcd (strip n (mask n)) (facProd (n/K)))) ≤ n := hC n (by omega)
  rw [mass n (n/K) (by omega)] at b
  push_cast at b c
  have t := (mul_le_mul_of_nonneg_left (le_abs_self _) (by positivity)).trans b
  linarith

end OMA.R_Erdos1072_erdos_1072_parts_ii_R2_H2_R1_H2_R1
