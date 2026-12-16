import OMAReductions.R_oeis_a001101_R1_H1_R1
import Mathlib

/-!
Moran numbers with digit sum two modulo three. Evaluate the unrestricted
digit model and remove logarithmic weights from the prime sum. The two
discrepancy estimates are the remaining analytic inputs.
-/

-- Reduction oeis-a001101.R1.H1.R1.H2.R1 of step oeis-a001101.R1.H1.R1.H2
-- Credit: @Falcury
namespace OMA.R_oeis_a001101_R1_H1_R1_H2_R1

namespace DigitWindow
open Filter Finset Topology
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bb8ae25a25aa01fb59fcd8baab2801d671c7ca/reductions/oeis-a001101.R1.H1.R1.lean#L21-L26 (via LTS Wiki)
lemma digits_sum_add_ten_mul {a q : ℕ} (ha : a < 10) :
    (Nat.digits 10 (a + 10 * q)).sum = a + (Nat.digits 10 q).sum := by
  by_cases ha0 : a = 0 ∧ q = 0
  · rcases ha0 with ⟨rfl, rfl⟩; simp
  · have hne : a ≠ 0 ∨ q ≠ 0 := by tauto
    rw [Nat.digits_add 10 (by decide) a q ha hne, List.sum_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bb8ae25a25aa01fb59fcd8baab2801d671c7ca/reductions/oeis-a001101.R1.H1.R1.lean#L97-L106 (via LTS Wiki)
lemma digits_len_tendsto :
    Tendsto (fun x : ℕ => (Nat.digits 10 x).length) atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨10 ^ b, fun x hx => ?_⟩
  have hlt : 10 ^ b < 10 ^ (Nat.digits 10 x).length :=
    lt_of_le_of_lt hx (Nat.lt_base_pow_length_digits (by decide))
  have hlt_b : b < (Nat.digits 10 x).length :=
    (Nat.pow_lt_pow_iff_right (by decide : 1 < 10)).mp hlt
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bb8ae25a25aa01fb59fcd8baab2801d671c7ca/reductions/oeis-a001101.R1.H1.R1.lean#L149-L151 (via LTS Wiki)
lemma ten_pow_digits_len_le {x : ℕ} (hx : 1 ≤ x) :
    (10 : ℝ) ^ (Nat.digits 10 x).length ≤ 10 * (x : ℝ) := by
  exact_mod_cast Nat.base_pow_length_digits_le 10 x (by decide) (by omega)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bb8ae25a25aa01fb59fcd8baab2801d671c7ca/reductions/oeis-a001101.R1.H1.R1.lean#L28-L76 (via LTS Wiki)
/-- Second moment around the decimal digit mean. The block bijection
    follows the exponential moment proof above. -/
lemma moment (d : ℕ) :
    ∑ k ∈ range (10^d), (2 * ((Nat.digits 10 k).sum : ℝ) - 9 * d)^2 =
      33 * d * (10:ℝ)^d := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [pow_succ' 10 d]
    have hbij : ∀ F : ℕ → ℝ, ∑ k ∈ range (10 * 10^d), F k =
        ∑ p ∈ range 10 ×ˢ range (10^d), F (p.1 + 10*p.2) := by
      intro F
      refine (Finset.sum_bij (fun p _ => p.1 + 10 * p.2) ?_ ?_ ?_ ?_).symm
      · intro p hp
        rcases Finset.mem_product.mp hp with ⟨hp1, hp2⟩
        rw [Finset.mem_range] at hp1 hp2 ⊢
        omega
      · intro p1 hp1 p2 hp2 heq
        rcases Finset.mem_product.mp hp1 with ⟨h1a, _⟩
        rcases Finset.mem_product.mp hp2 with ⟨h2a, _⟩
        rw [Finset.mem_range] at h1a h2a
        exact Prod.ext (by omega) (by omega)
      · intro k hk
        rw [Finset.mem_range] at hk
        refine ⟨(k % 10, k / 10), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
        · rw [Finset.mem_range]; omega
        · rw [Finset.mem_range]; omega
        · dsimp only; omega
      · intro _ _; rfl
    rw [hbij, sum_product, sum_comm]
    have block (q : ℕ) :
        ∑ a ∈ range 10, (2 * ((Nat.digits 10 (a+10*q)).sum : ℝ) - 9 * (↑(d+1) : ℝ))^2 =
          10 * (2 * ((Nat.digits 10 q).sum : ℝ) - 9 * d)^2 + 330 := by
      calc
        _ = ∑ a ∈ range 10, (2 * ((a : ℝ) + (Nat.digits 10 q).sum) - 9 * (↑(d+1) : ℝ))^2 := by
          refine sum_congr rfl fun a ha => ?_
          rw [digits_sum_add_ten_mul (mem_range.mp ha), Nat.cast_add]
        _ = _ := by norm_num [sum_range_succ]; ring
    simp_rw [block]
    rw [sum_add_distrib, ← mul_sum, ih, sum_const, card_range, nsmul_eq_mul]
    push_cast
    ring

lemma class_count (x : ℕ) :
    ∑ k ∈ range x, (if (Nat.digits 10 k).sum % 3 = 2 then (1:ℝ) else 0) = ↑(x / 3) := by
  induction x with
  | zero => simp
  | succ x ih =>
    rw [sum_range_succ, ih, ← (show x % 3 = (Nat.digits 10 x).sum % 3 from Nat.modEq_three_digits_sum x)]
    split
    · norm_cast
      omega
    · rw [add_zero, show (x+1)/3 = x/3 by omega]

lemma point (s d : ℕ) (hd : 0 < d) :
    ((if 4*d ≤ s ∧ s ≤ 5*d ∧ s%3 = 2 then (d:ℝ) / s else 0)
      - 2/9 * (if s%3 = 2 then 1 else 0))^2 ≤
        (2 * (s:ℝ) - 9 * d)^2 / (d:ℝ)^2 := by
  have hd' : 0 < (d:ℝ) := by exact_mod_cast hd
  by_cases hr : s%3 = 2
  · rw [if_pos hr, mul_one]
    split
    · rename_i h
      have hl : 4*(d:ℝ) ≤ s := by exact_mod_cast h.1
      have hp : (0:ℝ) < s := by linarith
      rw [show (d:ℝ) / s - 2/9 = -(2*s - 9*(d:ℝ))/(9*s) by field_simp; ring,
        div_pow,neg_sq]
      exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) 2)
    · rename_i h
      rw [le_div_iff₀ (by positivity : 0 < (d:ℝ)^2)]
      by_cases hl : 4*d ≤ s
      · have : 5 * (d:ℝ) < s := by exact_mod_cast (show 5*d < s by omega)
        nlinarith [sq_nonneg (2*(s:ℝ)-10*d)]
      · have : (s:ℝ) < 4*d := by exact_mod_cast (show s < 4*d by omega)
        nlinarith [sq_nonneg (8*(d:ℝ)-2*s)]
  · rw [if_neg hr,if_neg (by tauto : ¬ (4*d ≤ s ∧ s ≤ 5*d ∧ s%3 = 2))]
    simp only [mul_zero, sub_zero,zero_pow (by decide : 2 ≠ 0)]
    positivity

lemma error_bound (x : ℕ) (hx : 1 ≤ x) :
    let d := (Nat.digits 10 x).length
    let W := fun s : ℕ => if 4*d ≤ s ∧ s ≤ 5*d ∧ s%3 = 2 then (d:ℝ)/s else 0
    |(∑ k ∈ range x, W (Nat.digits 10 k).sum) / x - 2/9 * (↑(x/3 : ℕ) / (x:ℝ))| ≤
      Real.sqrt (330 / d) := by
  intro d W
  have hd : 0 < d := by
    unfold d
    rw [Nat.length_digits _ _ (by decide) (by omega)]
    omega
  have hd' : (0:ℝ) < d := by exact_mod_cast hd
  have hx' : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  let G := fun k : ℕ => (2 * ((Nat.digits 10 k).sum : ℝ) - 9 * d)^2
  let E := fun k : ℕ => W (Nat.digits 10 k).sum -
    2/9 * (if (Nat.digits 10 k).sum % 3 = 2 then 1 else 0)
  have hg : (∑ k ∈ range x, G k) ≤ 33*(d:ℝ)*(10*x) := calc
    _ ≤ ∑ k ∈ range (10^d), G k :=
      sum_le_sum_of_subset_of_nonneg
        (range_mono (Nat.lt_base_pow_length_digits (b:=10) (m:=x) (by decide)).le)
        (fun i _ _ => sq_nonneg _)
    _ = _ := moment d
    _ ≤ _ := mul_le_mul_of_nonneg_left (ten_pow_digits_len_le hx) (by positivity)
  have he : (∑ k ∈ range x, E k ^ 2) ≤ 330 * (x:ℝ) / d := calc
    _ ≤ ∑ k ∈ range x, G k / (d:ℝ)^2 := sum_le_sum fun k _ => point _ d hd
    _ = _ := (sum_div _ _ _).symm
    _ ≤ 33*(d:ℝ)*(10*x) / (d:ℝ)^2 := div_le_div_of_nonneg_right hg (by positivity)
    _ = _ := by field_simp; ring
  have cs := sum_mul_sq_le_sq_mul_sq (range x) (fun _ => (1:ℝ)) E
  simp only [one_mul,one_pow,sum_const,card_range,nsmul_eq_mul,mul_one] at cs
  have b : ((∑ k ∈ range x, E k) / x)^2 ≤ 330 / (d:ℝ) := by
    rw [div_pow, div_le_iff₀ (by positivity : 0 < (x:ℝ)^2)]
    refine cs.trans ((mul_le_mul_of_nonneg_left he hx'.le).trans (le_of_eq ?_))
    ring
  have h := Real.sqrt_le_sqrt b
  rw [Real.sqrt_sq_eq_abs] at h
  simp only [E, sum_sub_distrib, ← mul_sum, class_count, sub_div, mul_div_assoc] at h
  exact h

lemma limit_compare (u v w : ℕ → ℝ) (a : ℝ)
    (hv : Tendsto v atTop (𝓝 a)) (hw : Tendsto w atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, |u n - v n| ≤ w n) :
    Tendsto u atTop (𝓝 a) := by
  have he : Tendsto (fun n => u n - v n) atTop (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero, Real.norm_eq_abs]
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hw
      (Eventually.of_forall fun _ => abs_nonneg _) h
  simpa only [zero_add, sub_add_cancel] using he.add hv

lemma third_limit :
    Tendsto (fun x : ℕ => (↑(x/3 : ℕ) / (x:ℝ))) atTop (𝓝 (1/3)) := by
  refine limit_compare _ (fun _ => 1/3) (fun x => (x:ℝ)⁻¹) _ tendsto_const_nhds
    (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hlo : (↑(x/3 : ℕ) : ℝ)*3 ≤ x := by exact_mod_cast (show x/3*3 ≤ x by omega)
  have hhi : (x:ℝ) ≤ (↑(x/3 : ℕ) : ℝ)*3 + 2 := by exact_mod_cast (show x ≤ x/3*3+2 by omega)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

lemma scale_limit :
    Tendsto (fun x : ℕ => Real.log x / (Nat.digits 10 x).length)
      atTop (𝓝 (Real.log 10)) := by
  have hinv : Tendsto (fun x : ℕ => ((Nat.digits 10 x).length : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp digits_len_tendsto)
  refine limit_compare _ (fun _ => Real.log 10)
    (fun x : ℕ => Real.log 10 * ((Nat.digits 10 x).length : ℝ)⁻¹) _
    tendsto_const_nhds (by simpa using hinv.const_mul (Real.log 10)) ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  let d := (Nat.digits 10 x).length
  have hp : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hd : (0:ℝ) < d := by
    have : 0 < d := by unfold d; rw [Nat.length_digits _ _ (by decide) (by omega)]; omega
    exact_mod_cast this
  have hb : (x:ℝ) ≤ 10^d := by exact_mod_cast
    (Nat.lt_base_pow_length_digits (b:=10) (m:=x) (by decide)).le
  have upper := Real.log_le_log hp hb
  have lower := Real.log_le_log (by positivity) (ten_pow_digits_len_le hx)
  rw [Real.log_pow] at upper
  rw [Real.log_pow, Real.log_mul (by norm_num) hp.ne'] at lower
  change |Real.log x / d - Real.log 10| ≤ Real.log 10 * (d:ℝ)⁻¹
  have hl : (d:ℝ) * Real.log 10 ≤ Real.log 10 + Real.log x := lower
  have := Real.log_pos (by norm_num : (1:ℝ) < 10)
  rw [abs_le]
  constructor <;> field_simp <;> linarith

lemma weighted_mean :
    Tendsto (fun x : ℕ =>
      let d := (Nat.digits 10 x).length
      let W := fun s : ℕ => if 4*d ≤ s ∧ s ≤ 5*d ∧ s%3 = 2 then (d:ℝ)/s else 0
      (∑ k ∈ range x, W (Nat.digits 10 k).sum) / x)
    atTop (𝓝 (2/27 : ℝ)) := by
  have hi : Tendsto (fun x : ℕ => ((Nat.digits 10 x).length : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp digits_len_tendsto)
  have hw : Tendsto (fun x : ℕ => Real.sqrt (330 / (Nat.digits 10 x).length)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Real.sqrt_zero] using (hi.const_mul 330).sqrt
  refine limit_compare _ (fun x : ℕ => 2/9 * (↑(x/3 : ℕ)/(x:ℝ))) _ _ ?_ hw ?_
  · convert third_limit.const_mul (2/9 : ℝ) using 2
    norm_num
  · filter_upwards [eventually_ge_atTop 1] with x hx using error_bound x hx

lemma sum_by_digits (x d : ℕ) :
    (d:ℝ) * (∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      (Nat.count (fun k => (Nat.digits 10 k).sum = s) x : ℝ) / s) =
      ∑ k ∈ range x, let s := (Nat.digits 10 k).sum
        if 4*d ≤ s ∧ s ≤ 5*d ∧ s%3 = 2 then (d:ℝ)/s else 0 := by
  let S := (Icc (4*d) (5*d)).filter (fun s => s%3 = 2)
  let g := fun k : ℕ => (Nat.digits 10 k).sum
  rw [mul_sum]
  refine Eq.trans ?_ ((sum_fiberwise_eq_sum_filter (range x) S g
    (fun k => (d:ℝ)/g k)).trans ?_)
  · refine sum_congr rfl fun s _ => ?_
    have eq : ∑ k ∈ (range x).filter (fun k => g k = s), (d:ℝ) / g k =
        ∑ _k ∈ (range x).filter (fun k => g k = s), (d:ℝ)/s := by
      exact sum_congr rfl (fun k hk => by rw [(mem_filter.mp hk).2])
    rw [eq, sum_const, nsmul_eq_mul, Nat.count_eq_card_filter_range]
    dsimp only [g]
    ring
  · rw [sum_filter]
    simp only [S, g, mem_filter,mem_Icc,and_assoc]

theorem model :
    Tendsto (fun x : ℕ =>
      let d := (Nat.digits 10 x).length
      (∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
        (Nat.count (fun k => (Nat.digits 10 k).sum = s) x : ℝ) / s) * Real.log x / x)
      atTop (𝓝 (2*Real.log 10 / 27)) := by
  have h := weighted_mean.mul scale_limit
  rw [show (2:ℝ)/27 * Real.log 10 = 2*Real.log 10/27 by ring] at h
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with x hx
  have hd : (0:ℝ) < (Nat.digits 10 x).length := by
    exact_mod_cast (show 0 < (Nat.digits 10 x).length by
      rw [Nat.length_digits _ _ (by decide) (by omega)]; omega)
  dsimp only
  rw [← sum_by_digits]
  field_simp
/-- Uniform in the set of primes. We only need them to lie between 1 and x. -/
lemma log_row (x d : ℕ) (hx : 1 ≤ x) (hd : 1 ≤ d)
    (F : Finset ℕ) (hF : ∀ p ∈ F, 1 ≤ p ∧ p ≤ x) :
    (∑ p ∈ F, Real.log p) ≤ (F.card : ℝ) * Real.log x ∧
    (F.card : ℝ) * (Real.log x - 5 * Real.log d) ≤
      (∑ p ∈ F, Real.log p) + (x:ℝ) / (d:ℝ)^5 * Real.log x := by
  have hd' : (0:ℝ) < d := by exact_mod_cast (show 0 < d by omega)
  have hx' : (0:ℝ) < x := by exact_mod_cast (show 0 < x by omega)
  have hn := Real.log_nonneg (by exact_mod_cast hx : (1:ℝ) ≤ x)
  constructor
  · rw [← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro p hp
    obtain ⟨hl,hu⟩ := hF p hp
    exact Real.log_le_log (by exact_mod_cast (show 0 < p by omega)) (by exact_mod_cast hu)
  let A := F.filter (fun p => p*d^5 < x)
  have ha : A ⊆ Icc 1 (x/d^5) := by
    intro p hp
    obtain ⟨hp,hl⟩ := mem_filter.mp hp
    exact mem_Icc.mpr ⟨(hF p hp).1, (Nat.le_div_iff_mul_le (by positivity)).mpr hl.le⟩
  have hc : (A.card : ℝ) ≤ (x:ℝ) / (d:ℝ)^5 := by
    have hc := card_le_card ha
    rw [Nat.card_Icc] at hc
    have hs : A.card ≤ x/d^5 := by simpa using hc
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (Nat.le_div_iff_mul_le (by positivity)).mp hs
  calc
    _ = ∑ _p ∈ F, (Real.log x - 5 * Real.log d) := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ F, (Real.log p + if p*d^5 < x then Real.log x else 0) := by
      refine sum_le_sum fun p hp => ?_
      have hl := (hF p hp).1
      have hp' : (1:ℝ) ≤ p := by exact_mod_cast hl
      split
      · linarith [Real.log_nonneg hp', Real.log_nonneg (show (1:ℝ) ≤ d by exact_mod_cast hd)]
      · rename_i h
        have hle : (x:ℝ) ≤ (p:ℝ)*d^5 := by exact_mod_cast (le_of_not_gt h)
        have hlog := Real.log_le_log hx' hle
        rw [Real.log_mul (by linarith) (by positivity), Real.log_pow] at hlog
        norm_num at hlog
        linarith
    _ = (∑ p ∈ F, Real.log p) + (A.card : ℝ)*Real.log x := by
      rw [sum_add_distrib, ← sum_filter,sum_const,nsmul_eq_mul]
    _ ≤ _ := add_le_add_right (mul_le_mul_of_nonneg_right hc hn) _

lemma log_bounds (x d : ℕ) (hx : 1 ≤ x) (hd : 1 ≤ d)
    (S : Finset ℕ) (hs : S.card ≤ 6*d) (F : ℕ → Finset ℕ)
    (hp : ∀ s ∈ S, ∀ p ∈ F s, 1 ≤ p ∧ p ≤ x) :
    let N := (↑(∑ s ∈ S, (F s).card) : ℝ)
    let T := ∑ s ∈ S, ∑ p ∈ F s, Real.log p
    T ≤ N * Real.log x ∧ N * (Real.log x - 5 * Real.log d) ≤
      T + 6 * (d:ℝ) * ((x:ℝ) / (d:ℝ)^5 * Real.log x) := by
  intro N T
  have h := fun s h => log_row x d hx hd (F s) (hp s h)
  constructor
  · unfold N T
    rw [Nat.cast_sum,sum_mul]
    exact sum_le_sum fun s h' => (h s h').1
  · unfold N T
    rw [Nat.cast_sum,sum_mul]
    refine (sum_le_sum (s:=S) (fun s h' => (h s h').2)).trans ?_
    rw [sum_add_distrib,sum_const,nsmul_eq_mul]
    have hn := Real.log_nonneg (show (1:ℝ) ≤ x by exact_mod_cast hx)
    gcongr
    exact_mod_cast hs

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/75bb8ae25a25aa01fb59fcd8baab2801d671c7ca/proofs/oeis-a357539.lean#L213-L220 (via LTS Wiki)
lemma tendsto_log_div_self :
    Tendsto (fun n : ℕ => Real.log (n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have h1 := (isLittleO_log_rpow_rpow_atTop (1 : ℝ) one_pos).tendsto_div_nhds_zero
  have h2 : Tendsto (fun x : ℝ => Real.log x / x) atTop (nhds 0) := by
    refine h1.congr' ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with x _
    simp [Real.rpow_one]
  exact h2.comp tendsto_natCast_atTop_atTop

theorem remove_weight (T N : ℕ → ℝ) (c : ℝ)
    (bound : ∀ᶠ x in atTop, let d := (Nat.digits 10 x).length
      T x ≤ N x * Real.log x ∧ N x * (Real.log x - 5 * Real.log d) ≤
        T x + 6 * (d:ℝ) * ((x:ℝ) / (d:ℝ)^5 * Real.log x))
    (lim : Tendsto (fun x => T x * Real.log x / x) atTop (𝓝 c)) :
    Tendsto (fun x => N x * Real.log x ^ 2 / x) atTop (𝓝 c) := by
  let D := fun x : ℕ => ((Nat.digits 10 x).length : ℝ)
  let A := fun x : ℕ => 1 - 5 * (Real.log (D x) / D x) / (Real.log x / D x)
  let B := fun x : ℕ => 6 * (Real.log x / D x)^2 * (D x)⁻¹ ^ 2
  have hL : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have ha : Tendsto A atTop (𝓝 1) := by
    have hu := ((tendsto_log_div_self.comp digits_len_tendsto).const_mul 5).div scale_limit hL.ne'
    simpa only [Pi.div_apply, Function.comp_def, mul_zero, zero_div, sub_zero, A, D] using
      (tendsto_const_nhds (x:=(1:ℝ))).sub hu
  have hb : Tendsto B atTop (𝓝 0) := by
    have hi : Tendsto (fun x => (D x)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp digits_len_tendsto)
    simpa only [B,D,zero_pow (by decide : 2 ≠ 0),mul_zero] using
      ((scale_limit.pow 2).const_mul 6).mul (hi.pow 2)
  have ht := (lim.add hb).div ha (by norm_num : (1:ℝ) ≠ 0)
  rw [add_zero, div_one] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' lim ht ?_ ?_
  · filter_upwards [bound] with x hx
    dsimp only at hx ⊢
    rw [sq,← mul_assoc]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hx.1
      (Real.log_natCast_nonneg x)) (by positivity)
  · filter_upwards [bound, ha.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ)<1)),
      eventually_ge_atTop 2] with x hx hax hx2
    have hxp : (1:ℝ) < x := by exact_mod_cast (show 1 < x by omega)
    have hx0 : (0:ℝ) < x := by linarith
    have hdx : 0 < D x := by
      unfold D
      exact_mod_cast (show 0 < (Nat.digits 10 x).length by
        rw [Nat.length_digits _ _ (by decide) (by omega)]; omega)
    have hl := Real.log_pos hxp
    have h0 : N x * (Real.log x - 5 * Real.log (D x)) ≤
        T x + 6 * D x * ((x:ℝ) / (D x)^5 * Real.log x) := hx.2
    change N x * Real.log x ^ 2 / x ≤ (T x * Real.log x / x + B x) / A x
    rw [le_div_iff₀ (show 0 < A x from hax)]
    calc
      _ = N x * (Real.log x - 5 * Real.log (D x)) * Real.log x / x := by
        unfold A
        field_simp
      _ ≤ (T x + 6 * D x * ((x:ℝ) / (D x)^5 * Real.log x)) * Real.log x / x :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right h0 hl.le) hx0.le
      _ = _ := by unfold B; field_simp

end DigitWindow
open Filter Finset Topology
/-- Average divisibility discrepancy on the central digit sums. -/
def H1 : Prop :=
  let M := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    (∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      (Nat.count (fun k => (Nat.digits 10 k).sum = s) x : ℝ) / s)
  let D := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      (Nat.count (fun p => (Nat.digits 10 (s*p)).sum = s) ((x-1)/s+1) : ℝ)
  Tendsto (fun x => (D x - M x) * Real.log x / x) atTop (𝓝 0)

/-- Logarithmically weighted primes versus all quotients. The factor 3/2 is
    the prime density correction 9/φ(9) for the forced class 1 modulo 9. -/
def H2 : Prop :=
  let D := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      (Nat.count (fun p => (Nat.digits 10 (s*p)).sum = s) ((x-1)/s+1) : ℝ)
  let T := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      ∑ p ∈ (range ((x-1)/s+1)).filter (fun p => p.Prime ∧ (Nat.digits 10 (s*p)).sum = s),
        Real.log p
  Tendsto (fun x => (T x - 3/2 * D x) * Real.log x / x) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_oeis_a001101_R1_H1_R1.H2 := by
  intro h1 h2
  let M := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    (∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      (Nat.count (fun k => (Nat.digits 10 k).sum = s) x : ℝ) / s)
  let D := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      (Nat.count (fun p => (Nat.digits 10 (s*p)).sum = s) ((x-1)/s+1) : ℝ)
  let T := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    ∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      ∑ p ∈ (range ((x-1)/s+1)).filter (fun p => p.Prime ∧ (Nat.digits 10 (s*p)).sum = s),
        Real.log p
  let N := fun x : ℕ =>
    let d := (Nat.digits 10 x).length
    (↑(∑ s ∈ (Icc (4*d) (5*d)).filter (fun s => s%3 = 2),
      Nat.count (fun p => p.Prime ∧ (Nat.digits 10 (s*p)).sum = s) ((x-1)/s+1)) : ℝ)
  change Tendsto (fun x => (D x - M x) * Real.log x / x) atTop (𝓝 0) at h1
  change Tendsto (fun x => (T x - 3/2 * D x) * Real.log x / x) atTop (𝓝 0) at h2
  have hm : Tendsto (fun x => M x * Real.log x / x) atTop (𝓝 (2*Real.log 10 / 27)) :=
    DigitWindow.model
  have ht : Tendsto (fun x => T x * Real.log x / x) atTop (𝓝 (Real.log 10 / 9)) := by
    have hh := h2.add ((h1.add hm).const_mul (3/2 : ℝ))
    rw [show (0:ℝ) + 3/2 * (0 + 2 * Real.log 10 / 27) = Real.log 10 / 9 by ring] at hh
    refine hh.congr' (Eventually.of_forall fun x => ?_)
    ring
  refine ⟨Real.log 10 / 9, DigitWindow.remove_weight T N _ ?_ ht⟩
  filter_upwards [eventually_ge_atTop 1] with x hx
  let d := (Nat.digits 10 x).length
  let S := (Icc (4*d) (5*d)).filter (fun s => s%3 = 2)
  let F := fun s : ℕ => (range ((x-1)/s+1)).filter
      (fun p => p.Prime ∧ (Nat.digits 10 (s*p)).sum = s)
  have hd : 1 ≤ d := by
    unfold d
    rw [Nat.length_digits _ _ (by decide) (by omega)]
    omega
  have hs : S.card ≤ 6*d := by
    refine (card_le_card (filter_subset _ _)).trans ?_
    rw [Nat.card_Icc]
    omega
  have hf : ∀ s ∈ S, ∀ p ∈ F s, 1 ≤ p ∧ p ≤ x := by
    intro s _ p hp
    obtain ⟨hl,hp,_⟩ := mem_filter.mp hp
    have := mem_range.mp hl
    have := Nat.div_le_self (x-1) s
    exact ⟨hp.pos,by omega⟩
  have h := DigitWindow.log_bounds x d hx hd S hs F hf
  simp only [N, T, Nat.count_eq_card_filter_range]
  exact h

end OMA.R_oeis_a001101_R1_H1_R1_H2_R1
