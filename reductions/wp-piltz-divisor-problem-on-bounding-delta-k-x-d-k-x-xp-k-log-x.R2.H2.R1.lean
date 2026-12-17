import OMAReductions.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2

-- Reduction wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R2.H2.R1 of step wp-piltz-divisor-problem-on-bounding-delta-k-x-d-k-x-xp-k-log-x.R2.H2
-- Credit: @Falcury

/-!
Sample the signed count A(x) = x times the kth forward difference
of the normalized divisor sum at log x. In the shell X ≤ x < eX,
X = exp n, use a grid of spacing X^θ at the conjectured exponent
θ = (k-1)/(2k), arranged in B blocks of B samples each. Thus the
number of samples is O(X^(1-θ)). No polynomial main term is needed.

The two open estimates separate block averages from short increments.
Each block has length on the order of X^((1+θ)/2) in the x variable.
The increment estimate can lose a full factor of X over the size
suggested by the conjecture, independent of the moment order.
The proof chooses a sufficiently large moment for each exponent loss.

The interpolation between grid points is unconditional. Inject ordered
factorizations into k-tuples of divisors, bound the change of Dk across
an interval and propagate that estimate through the difference operator.
-/

namespace OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2_H2_R1

open OMA.S_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x
open Filter Real Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb89ddea735918c342d4cb3ce4ce3f482e61bf1d/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L206-L212 (via LTS Wiki)
private theorem succ_le_geometric (r : ℝ) (hr : 1 < r) (a : ℕ) :
    (a : ℝ) + 1 ≤ (1 + (r - 1)⁻¹) * r ^ a := by
  have h₁ := a.cast_le_pow_div_sub hr
  have h₂ : (1 : ℝ) ≤ r ^ a := one_le_pow₀ hr.le
  calc
    (a : ℝ) + 1 ≤ r ^ a / (r - 1) + r ^ a := add_le_add h₁ h₂
    _ = (1 + (r - 1)⁻¹) * r ^ a := by ring
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/fb89ddea735918c342d4cb3ce4ce3f482e61bf1d/proofs/Erdos338.erdos_338.variants.triangular.R1.H1.R1.H2.lean#L214-L268 (via LTS Wiki)
private theorem divisors_card_le_rpow (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ ε := by
  let r : ℝ := (2 : ℝ) ^ ε
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hε
  let c : ℝ := 1 + (r - 1)⁻¹
  have hc : 1 ≤ c := by
    have hh : 0 ≤ (r - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr hr.le)
    dsimp [c]
    linarith
  have hc0 : 0 < c := lt_of_lt_of_le zero_lt_one hc
  have ht : Tendsto (fun p : ℕ => (p : ℝ) ^ ε) atTop atTop :=
    (tendsto_rpow_atTop hε).comp tendsto_natCast_atTop_atTop
  obtain ⟨N, hN⟩ := eventually_atTop.mp (ht.eventually (eventually_ge_atTop (2 : ℝ)))
  refine ⟨c ^ N, pow_pos hc0 _, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn, Real.zero_rpow hε.ne']
  have hfactor (p : ℕ) (hp : p ∈ n.primeFactors) :
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
    by_cases hsmall : p < N
    · rw [if_pos hsmall]
      exact (succ_le_geometric r hr _).trans (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (Real.rpow_le_rpow (by norm_num) hp2 hε.le) _)
        hc0.le)
    · rw [if_neg hsmall, one_mul]
      have hh : (n.factorization p : ℝ) + 1 ≤ (2 : ℝ) ^ n.factorization p := by
        exact_mod_cast Nat.succ_le_of_lt (Nat.lt_two_pow_self (n := n.factorization p))
      exact hh.trans (pow_le_pow_left₀ (by norm_num) (hN p (Nat.le_of_not_gt hsmall)) _)
  have hconstant : (∏ p ∈ n.primeFactors, if p < N then c else 1) ≤ c ^ N := by
    rw [Finset.prod_ite]
    simp only [Finset.prod_const_one, mul_one, Finset.prod_const]
    apply pow_le_pow_right₀ hc
    exact (Finset.card_le_card (show n.primeFactors.filter (fun p => p < N) ⊆
      Finset.range N from fun p hp => Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)).trans
        (by rw [Finset.card_range])
  have hpowers : (∏ p ∈ n.primeFactors, ((p : ℝ) ^ ε) ^ n.factorization p) =
      (n : ℝ) ^ ε := by
    simp_rw [← Real.rpow_mul_natCast (Nat.cast_nonneg _) ε,
      mul_comm ε, Real.rpow_natCast_mul (Nat.cast_nonneg _) _ ε]
    rw [Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
    congr 1
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hn).symm
  calc
    (n.divisors.card : ℝ) = ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
      rw [Nat.card_divisors hn]
      push_cast
      rfl
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then c else 1) * ((p : ℝ) ^ ε) ^ n.factorization p :=
      Finset.prod_le_prod (fun p _ => by positivity) hfactor
    _ = (∏ p ∈ n.primeFactors, if p < N then c else 1) * (n : ℝ) ^ ε := by
      rw [Finset.prod_mul_distrib, hpowers]
    _ ≤ c ^ N * (n : ℝ) ^ ε := mul_le_mul_of_nonneg_right hconstant (by positivity)

private theorem dk_le (k n : ℕ) (hn : 0 < n) :
    dk k n ≤ n.divisors.card ^ k := by
  let T := {f : Fin k → ℕ // (∀ i, 0 < f i) ∧ ∏ i, f i = n}
  let toDiv : T → Fin k → ↥n.divisors := fun f i =>
    ⟨f.val i,Nat.mem_divisors.mpr ⟨(dvd_prod_of_mem f.val (mem_univ i)).trans
      (dvd_of_eq f.property.2),hn.ne'⟩⟩
  have hi : Function.Injective toDiv := by
    intro f g h
    exact Subtype.ext (funext fun i => congrArg Subtype.val (congrFun h i))
  have h := Nat.card_le_card_of_injective toDiv hi
  rw [Nat.card_eq_fintype_card (α:=Fin k → ↥n.divisors), Fintype.card_fun,
    Fintype.card_fin,Fintype.card_coe] at h
  exact h

theorem ordered_divisor_bound (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → (dk k n : ℝ) ≤ C * (n:ℝ)^δ := by
  obtain ⟨C,hC,h⟩ := divisors_card_le_rpow (δ/k) (by positivity)
  refine ⟨C^k,by positivity,?_⟩
  intro n hn
  calc
    _ ≤ (n.divisors.card : ℝ)^k := by exact_mod_cast dk_le k n hn
    _ ≤ (C * (n:ℝ)^(δ/k:ℝ))^k := by gcongr; exact h n
    _ = _ := by
      rw [mul_pow,← Real.rpow_mul_natCast (Nat.cast_nonneg _) _ _,
        div_mul_cancel₀ _ (by positivity : (k : ℝ) ≠ 0)]

private theorem count_change (k : ℕ) {δ C : ℝ} (hd : 0 < δ) (hC : 0 < C)
    (h : ∀ n : ℕ, 0 < n → (dk k n : ℝ) ≤ C * (n:ℝ)^δ)
    (x y : ℝ) (hx : 0 < x) (hxy : x ≤ y) :
    |Dk k y - Dk k x| ≤ C * (y-x+1) * y^δ := by
  have hf := Nat.floor_mono hxy
  have hs : Icc 1 ⌊x⌋₊ ⊆ Icc 1 ⌊y⌋₊ := Icc_subset_Icc_right hf
  have he : Icc 1 ⌊y⌋₊ \ Icc 1 ⌊x⌋₊ = Ioc ⌊x⌋₊ ⌊y⌋₊ := by
    apply Finset.ext
    intro z
    rw [Finset.mem_sdiff,Finset.mem_Icc,Finset.mem_Icc,Finset.mem_Ioc]
    omega
  have hy := hx.trans_le hxy
  have hb : ((Ioc ⌊x⌋₊ ⌊y⌋₊).card : ℝ) ≤ y-x+1 := by
    rw [Nat.card_Ioc,Nat.cast_sub hf]
    linarith [Nat.floor_le hy.le,Nat.lt_floor_add_one x]
  unfold Dk
  rw [← sum_sdiff_eq_sub hs,he,abs_of_nonneg (by positivity)]
  calc
    _ ≤ ∑ _i ∈ Ioc ⌊x⌋₊ ⌊y⌋₊, C*y^δ := by
      apply sum_le_sum
      intro i hi
      obtain ⟨hl,hu⟩ := mem_Ioc.mp hi
      refine (h i (by omega)).trans ?_
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity)
        ((Nat.cast_le.mpr hu).trans (Nat.floor_le hy.le)) hd.le) hC.le
    _ = ((Ioc ⌊x⌋₊ ⌊y⌋₊).card : ℝ) * (C*y^δ) := by simp
    _ ≤ (y-x+1) * (C*y^δ) := by gcongr
    _ = _ := by ring

-- The prefactor x compensates for the changing denominator. Under one
-- forward difference the resulting function changes by G(e x)/e - G(x).
theorem difference_change (k : ℕ) (hk : 0 < k) (δ : ℝ) (hd : 0 < δ) (r : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x y : ℝ, 0 < x → x ≤ y →
      let f := fun u : ℝ => Dk k (exp u) / exp u
      |y * (fwdDiff 1)^[r] f (log y) - x * (fwdDiff 1)^[r] f (log x)| ≤
        C * (y-x+1) * y^δ := by
  induction r with
  | zero =>
    obtain ⟨C,hC,h⟩ := ordered_divisor_bound k hk δ hd
    refine ⟨C,hC,?_⟩
    intro x y hx hxy
    have hy := hx.trans_le hxy
    simpa [Real.exp_log hx,Real.exp_log hy,mul_div_cancel₀ _ hx.ne',mul_div_cancel₀ _ hy.ne'] using
      count_change k hd hC h x y hx hxy
  | succ r ih =>
    obtain ⟨C,hC,h⟩ := ih
    let E := exp 1
    have e1 : 1 ≤ E := Real.one_le_exp_iff.mpr (by norm_num)
    have ep : 0 < E := exp_pos _
    refine ⟨C*E^δ+C,by positivity,?_⟩
    intro x y hx hxy
    let F := (fwdDiff 1)^[r] (fun u : ℝ => Dk k (exp u) / exp u)
    have hy := hx.trans_le hxy
    have he (z : ℝ) (hz : 0 < z) : log (z*E) = log z + 1 := by
      rw [Real.log_mul hz.ne' ep.ne', Real.log_exp]
    have h₁ : |y * F (log y + 1) - x * F (log x + 1)| ≤ C*E^δ*(y-x+1)*y^δ := by
      have hh := h (x*E) (y*E) (by positivity) (by gcongr)
      change |y*E*F (log (y*E)) - x*E*F (log (x*E))| ≤ _ at hh
      rw [he x hx,he y hy, Real.mul_rpow hy.le ep.le] at hh
      apply le_of_mul_le_mul_right _ ep
      calc
        _ = |y*E*F (log y+1) - x*E*F (log x+1)| := by
          rw [← abs_of_pos ep, ← abs_mul,abs_of_pos ep]
          congr 1
          ring
        _ ≤ _ := hh
        _ ≤ C*(y*E-x*E+E)*(y^δ*E^δ) := by gcongr
        _ = _ := by ring
    have h₂ : |y*F (log y) - x*F (log x)| ≤ C*(y-x+1)*y^δ := h x y hx hxy
    dsimp only
    rw [Function.iterate_succ_apply']
    change |y*(F (log y+1)-F (log y)) - x*(F (log x+1)-F (log x))| ≤ _
    rw [show y*(F (log y+1)-F (log y)) - x*(F (log x+1)-F (log x)) =
      (y * F (log y + 1) - x * F (log x + 1)) - (y*F (log y) - x*F (log x)) by ring]
    exact (abs_sub _ _).trans ((add_le_add h₁ h₂).trans_eq (by ring))

-- A square array of samples reaches the whole log shell [n,n+1].
-- The ambient interval covered by the array is at most ten times exp n.
private theorem grid_bounds (θ : ℝ) (hθ : θ ≤ 1) (n : ℕ) :
    let B := ⌈2 * exp ((1-θ)/2*n)⌉₊
    0 < B ∧ 4 * exp n ≤ (B:ℝ)^2 * exp (θ*n) ∧ (B:ℝ)^2 * exp (θ*n) ≤ 9 * exp n := by
  let W := exp ((1-θ)/2*n)
  have hw : 1 ≤ W := Real.one_le_exp_iff.mpr (by
    have := sub_nonneg.mpr hθ
    positivity)
  have he (c : ℝ) : (c*W)^2 * exp (θ*n) = c^2 * exp n := by
    unfold W
    rw [mul_pow, mul_assoc, sq (exp _), ← exp_add, ← exp_add]
    ring_nf
  let B := ⌈2*W⌉₊
  have h1 : 2*W ≤ (B:ℝ) := Nat.le_ceil _
  have h2 : (B:ℝ) ≤ 3*W := by
    have hh : (B:ℝ) < 2*W+1 := Nat.ceil_lt_add_one (by linarith)
    linarith
  have hb : 0 < (B:ℝ) := by linarith
  refine ⟨by exact_mod_cast hb,?_,?_⟩
  · calc
      _ = (2*W)^2 * exp (θ*n) := by rw [he]; norm_num
      _ ≤ (B:ℝ)^2 * exp (θ*n) := by gcongr
  · calc
      (B:ℝ)^2 * exp (θ*n) ≤ (3*W)^2 * exp (θ*n) := by gcongr
      _ = _ := by rw [he]; norm_num

private theorem grid_cover (θ : ℝ) (hθ : θ ≤ 1) (n : ℕ) (t : ℝ)
    (ht : n ≤ t) (ht' : t < n + 1) :
    let B := ⌈2 * exp ((1-θ)/2*n)⌉₊
    ∃ r < B, ∃ j < B, let x := exp n + ((r*B+j:ℕ):ℝ)*exp (θ*n)
      x ≤ exp t ∧ exp t - x ≤ exp (θ*n) := by
  let B := ⌈2 * exp ((1-θ)/2*n)⌉₊
  let d := exp (θ*n)
  have hd : 0 < d := exp_pos _
  obtain ⟨hb,h₁,_⟩ := grid_bounds θ hθ n
  let q := (exp t - exp n)/d
  have hq : 0 ≤ q := div_nonneg (sub_nonneg.mpr (exp_le_exp.mpr ht)) hd.le
  let i := ⌊q⌋₊
  have hi : (i:ℝ) ≤ q := Nat.floor_le hq
  have hiB : i < B*B := by
    have hu : exp t < 3 * exp n := calc
      _ < exp (n+1) := exp_lt_exp.mpr ht'
      _ = exp 1 * exp n := by rw [exp_add,mul_comm]
      _ ≤ _ := by gcongr; linarith [Real.exp_one_lt_d9]
    have h : (i:ℝ) < (B:ℝ)*(B:ℝ) := by
      refine hi.trans_lt ((div_lt_iff₀ hd).mpr ?_)
      change exp t - exp n < (B:ℝ)*B*exp (θ*n)
      rw [← sq]
      change 4*exp n ≤ (B:ℝ)^2 * exp (θ*n) at h₁
      linarith [Real.exp_pos (n:ℝ)]
    exact_mod_cast h
  refine ⟨i/B,(Nat.div_lt_iff_lt_mul hb).mpr hiB,i%B,Nat.mod_lt _ hb,?_⟩
  dsimp only
  rw [mul_comm (i/B) B,Nat.div_add_mod]
  have hl := (le_div_iff₀ hd).mp hi
  have hu := (div_lt_iff₀ hd).mp (show q < (i:ℝ)+1 from Nat.lt_floor_add_one q)
  unfold d at hl hu
  constructor <;> linarith

theorem signed_identity (k : ℕ) (x : ℝ) (hx : 0 < x) :
    let A := fun x : ℝ => ∑ j ∈ range (k+1),
      (-1:ℝ)^(k-j) * (k.choose j:ℝ) * (Dk k (x*exp j) / exp j)
    A x = x * (fwdDiff 1)^[k] (fun u : ℝ => Dk k (exp u) / exp u) (log x) := by
  dsimp only
  rw [fwdDiff_iter_eq_sum_shift,mul_sum]
  apply sum_congr rfl
  intro j hj
  rw [nsmul_eq_mul,mul_one,exp_add,exp_log hx,zsmul_eq_mul]
  push_cast
  field_simp

-- Block means give the offsets. The pth moment controls all anchored
-- increments when the exponent loss in the count of samples is absorbed.
private theorem block_bound (θ δ : ℝ) (p B n : ℕ) (hp : 0 < p) (hB : 0 < B)
    (hδ : 2-θ ≤ p * δ) (F : ℕ → ℕ → ℝ)
    (hm : ∀ r < B, |∑ j ∈ range B, F r j| ≤ B * exp ((θ+δ)*n))
    (hi : ∑ r ∈ range B, ∑ j ∈ range B, |F r j-F r 0|^p ≤
      exp ((2-θ+p*θ)*n)) (r j : ℕ) (hr : r < B) (hj : j < B) :
    |F r j| ≤ 3 * exp ((θ+δ)*n) := by
  let W := exp ((θ+δ)*n)
  have variation (i : ℕ) (h : i ∈ range B) : |F r i-F r 0| ≤ W := by
    apply le_of_pow_le_pow_left₀ hp.ne' (by unfold W; positivity)
    calc
      _ ≤ ∑ j ∈ range B, |F r j-F r 0|^p := single_le_sum (f:=fun j => |F r j-F r 0|^p)
        (fun _ _ => by positivity) h
      _ ≤ ∑ u ∈ range B, ∑ j ∈ range B, |F u j-F u 0|^p := single_le_sum
        (f:=fun u => ∑ j ∈ range B, |F u j-F u 0|^p) (fun _ _ => by positivity) (mem_range.mpr hr)
      _ ≤ _ := hi
      _ ≤ W^p := by
        unfold W
        rw [← exp_nat_mul,exp_le_exp,← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith) (Nat.cast_nonneg _)
  have hsum : |∑ i ∈ range B, (F r i-F r 0)| ≤ B*W := by
    exact (abs_sum_le_sum_abs _ _).trans ((sum_le_sum variation).trans_eq (by simp))
  rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul] at hsum
  have hoff : |F r 0| ≤ 2*W := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < (B:ℝ))
    rw [← abs_of_pos (by positivity : 0 < (B:ℝ)),← abs_mul,
      abs_of_pos (by positivity : 0 < (B:ℝ))]
    have hmean : |∑ i ∈ range B, F r i| ≤ B*W := hm r hr
    rw [abs_le] at hmean hsum ⊢
    constructor <;> linarith
  calc
    _ ≤ |F r j-F r 0| + |F r 0| := by simpa using abs_add_le (F r j-F r 0) (F r 0)
    _ ≤ W + 2*W := add_le_add (variation j (mem_range.mpr hj)) hoff
    _ = 3*W := by ring

/-- Cancellation of the signed counts after averaging each block. -/
def H1 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop,
    let θ := ((k:ℝ)-1)/(2*k)
    let A := fun x : ℝ => ∑ j ∈ range (k+1),
      (-1:ℝ)^(k-j) * (k.choose j:ℝ) * (Dk k (x*exp j) / exp j)
    let B := ⌈2 * exp ((1-θ)/2*n)⌉₊
    let F := fun r j : ℕ => A (exp n + ((r*B+j:ℕ):ℝ)*exp (θ*n))
    ∀ r < B, |∑ j ∈ range B, F r j| ≤ B * exp ((θ+δ)*n)

/-- High moments of short increments, relative to the left endpoint
of the block. The loss of exp n is fixed independently of p. -/
def H2 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∀ p : ℕ, 0 < p → ∀ᶠ n : ℕ in atTop,
    let θ := ((k:ℝ)-1)/(2*k)
    let A := fun x : ℝ => ∑ j ∈ range (k+1),
      (-1:ℝ)^(k-j) * (k.choose j:ℝ) * (Dk k (x*exp j) / exp j)
    let B := ⌈2 * exp ((1-θ)/2*n)⌉₊
    let F := fun r j : ℕ => A (exp n + ((r*B+j:ℕ):ℝ)*exp (θ*n))
    ∑ r ∈ range B, ∑ j ∈ range B, |F r j-F r 0|^p ≤ exp ((2-θ+p*θ)*n)

theorem main : H1 → H2 → OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2.H2 := by
  intro means moments k hk a ha _
  let θ := ((k:ℝ)-1)/(2*k)
  have hk' : (2:ℝ) ≤ k := by exact_mod_cast hk
  have ht0 : 0 < θ := div_pos (by linarith) (by linarith)
  have ht1 : θ ≤ 1 := (div_le_iff₀ (by linarith : 0 < (2:ℝ)*k)).mpr (by linarith)
  let δ := 1+a-θ
  have hd : 0 < δ := by unfold δ θ; linarith
  obtain ⟨p,hp⟩ := exists_nat_gt ((2-θ)/δ)
  have hp0 : 0 < p := by
    exact_mod_cast ((div_pos (by linarith : 0 < 2-θ) hd).trans hp)
  have hδ := ((div_lt_iff₀ hd).mp hp).le
  obtain ⟨C,hC,hchange⟩ := difference_change k (by omega) δ hd k
  refine ⟨3+2*C,by positivity,?_⟩
  have hf : Tendsto (fun t : ℝ => ⌊t⌋₊) atTop atTop := tendsto_nat_floor_atTop
  filter_upwards [eventually_ge_atTop (0:ℝ), hf.eventually (means k hk δ hd),
    hf.eventually (moments k hk p hp0)] with t ht hm hi
  let n := ⌊t⌋₊
  have hn : (n:ℝ) ≤ t := Nat.floor_le ht
  let A := fun x : ℝ => ∑ j ∈ range (k+1),
      (-1:ℝ)^(k-j) * (k.choose j:ℝ) * (Dk k (x*exp j) / exp j)
  let B := ⌈2 * exp ((1-θ)/2*n)⌉₊
  let F := fun r j : ℕ => A (exp n + ((r*B+j:ℕ):ℝ)*exp (θ*n))
  obtain ⟨r,hr,j,hj,hxt,hgap⟩ := grid_cover θ ht1 n t hn (Nat.lt_floor_add_one t)
  let x := exp n + ((r*B+j:ℕ):ℝ)*exp (θ*n)
  have hx : 0 < x := by unfold x; positivity
  have hb : 0 < B := (grid_bounds θ ht1 n).1
  have hpt : |A x| ≤ 3 * exp ((θ+δ)*n) := block_bound θ δ p B n hp0 hb hδ F hm hi r j hr hj
  let f := (fwdDiff 1)^[k] (fun u : ℝ => Dk k (exp u)/exp u)
  have hex : |x * f (log x)| ≤ 3 * exp ((θ+δ)*t) := by
    rw [← show A x = x*f (log x) from signed_identity k x hx]
    exact hpt.trans (by gcongr)
  have hnear : |exp t * f t - x*f (log x)| ≤ 2*C*exp ((θ+δ)*t) := by
    have hh := hchange x (exp t) hx hxt
    change |exp t * f (log (exp t)) - x*f (log x)| ≤ C * (exp t-x+1) * (exp t)^δ at hh
    rw [log_exp,← exp_mul] at hh
    have h1 : 1 ≤ exp (θ*n) := Real.one_le_exp_iff.mpr (by positivity)
    have h2 : exp (θ*n) ≤ exp (θ*t) := by gcongr
    have h3 : exp t-x+1 ≤ 2 * exp (θ*t) := by
      change exp t-x ≤ exp (θ*n) at hgap
      linarith
    calc
      _ ≤ C*(2*exp (θ*t))*exp (t*δ) := hh.trans (by gcongr)
      _ = _ := by rw [add_mul θ δ,exp_add,mul_comm δ t]; ring
  change |f t| ≤ _
  apply le_of_mul_le_mul_left _ (exp_pos t)
  calc
    _ = |exp t * f t| := by rw [abs_mul,abs_of_pos (exp_pos _)]
    _ ≤ |exp t * f t - x*f (log x)| + |x * f (log x)| := by
      simpa using abs_add_le (exp t * f t - x*f (log x)) (x*f (log x))
    _ ≤ _ := add_le_add hnear hex
    _ = _ := by rw [show (θ+δ)*t = t+a*t by unfold δ; ring,exp_add]; ring

end OMA.R_wp_piltz_divisor_problem_on_bounding_delta_k_x_d_k_x_xp_k_log_x_R2_H2_R1
