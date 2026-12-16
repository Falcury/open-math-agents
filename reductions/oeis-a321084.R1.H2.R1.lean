import OMAReductions.R_oeis_a321084_R1

-- Reduction oeis-a321084.R1.H2.R1 of step oeis-a321084.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a321084_R1_H2_R1

/-!
# An elementary prime race obstruction for A321084

Write χ for the real character modulo 4. The running total of χ on the primes
determines the sequence modulo 5. We prove that it is unbounded in absolute
value and so visits every residue infinitely often.

The finite argument convolves log = 1 * Λ with χ and a triangular weight.
Prime squares force a contribution bounded below by the Chebyshev function.
For odd powers we use summation by parts against the prime race, controlling
the variation of the triangle sum on a logarithmic scale.

The remaining cases come from separating the factors on which 2 to the
half exponent is +1 or -1. The supplementary laws for ±2 constrain both
factors modulo 8.
-/
open Finset Real OMA.S_oeis_a321084


lemma chi_prefix (n : ℕ) :
    (∑ i ∈ Ioc 0 n, (ZMod.χ₄ i : ℝ)) =
      if n % 4 = 1 ∨ n % 4 = 2 then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_Ioc_succ_top (Nat.zero_le _),ih,ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num <;> omega

lemma chi_moment (n : ℕ) :
    |∑ i ∈ Ioc 0 n, (ZMod.χ₄ i : ℝ) * (i : ℝ)| ≤ n := by
  have formula : (∑ i ∈ Ioc 0 n, (ZMod.χ₄ i : ℝ) * (i : ℝ)) =
      (n : ℝ) * (∑ i ∈ Ioc 0 n, (ZMod.χ₄ i : ℝ)) -
      ∑ j ∈ range n, ∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_Ioc_succ_top (Nat.zero_le _),ih,sum_Ioc_succ_top (Nat.zero_le _),sum_range_succ]
      push_cast; ring
  rw [formula]
  have hb (j : ℕ) : (∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
    rw [chi_prefix]; split <;> simp
  have a := sum_nonneg (s:=range n) (fun j _ => (hb j).1)
  have b := sum_le_sum (s:=range n) (fun j _ => (hb j).2)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at b
  rw [abs_le]
  constructor <;> nlinarith [(hb n).1,(hb n).2]

lemma chi_area (n : ℕ) :
    2 * (∑ j ∈ range n, ∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ)) =
    (n : ℝ) + (if n % 4 = 3 then 1 else 0) - (if n % 4 = 1 then 1 else 0) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ,mul_add,ih,chi_prefix]
    push_cast
    split_ifs <;> first | omega | ring

lemma triangle (X d : ℕ) (hd : 0 < d) :
    let F (k : ℕ) := ∑ m ∈ Ioc 0 k, (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
    0 ≤ F (X/d) ∧ F (X/d) ≤ X ∧ (X : ℝ) - 2*d ≤ 2*F (X/d) := by
  intro F
  have eq (k : ℕ) : F k =
      ((X : ℝ)-d*k) * (∑ i ∈ Ioc 0 k, (ZMod.χ₄ i : ℝ)) +
        d * ∑ j ∈ range k, ∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ) := by
    induction k with
    | zero => simp [F]
    | succ k ih =>
      unfold F at ih ⊢
      rw [sum_Ioc_succ_top (Nat.zero_le _),ih,sum_Ioc_succ_top (Nat.zero_le _),sum_range_succ]
      push_cast; ring
  let k := X/d
  have a : (d : ℝ)*k ≤ X := by exact_mod_cast Nat.mul_div_le X d
  have b : (X : ℝ) < d*((k:ℝ)+1) := by
    exact_mod_cast (Nat.div_lt_iff_lt_mul hd).mp (show X/d < k+1 by omega) |>.trans_eq (mul_comm _ _)
  have h := chi_area k
  have area : (k : ℝ)-1 ≤ 2 * (∑ j ∈ range k, ∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ)) ∧
      2 * (∑ j ∈ range k, ∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ)) ≤ k+1 := by
    rw [h]; split_ifs <;> constructor <;> linarith
  have hb (j : ℕ) : (∑ i ∈ Ioc 0 j, (ZMod.χ₄ i : ℝ)) ∈ Set.Icc (0:ℝ) 1 := by
    rw [chi_prefix]; split <;> simp
  have u := sum_le_sum (s:=range k) (fun j _ => (hb j).2)
  simp only [sum_const,card_range,nsmul_eq_mul,mul_one] at u
  rw [eq]
  change 0 ≤ ((X : ℝ)-d*k) * _ + _ ∧ _
  refine ⟨add_nonneg (mul_nonneg (sub_nonneg.mpr a) (hb k).1)
    (mul_nonneg (by positivity) (sum_nonneg (fun j _ => (hb j).1))),?_,?_⟩
  · nlinarith [mul_le_mul_of_nonneg_left (hb k).2 (sub_nonneg.mpr a),
      mul_le_mul_of_nonneg_left u (Nat.cast_nonneg (α:=ℝ) d)]
  nlinarith [mul_nonneg (sub_nonneg.mpr a) (hb k).1,
    mul_le_mul_of_nonneg_left area.1 (Nat.cast_nonneg (α:=ℝ) d)]

lemma truncation (X d M N : ℕ) (mn : M < N) (nd : d*N ≤ X) :
    let F (k : ℕ) := ∑ m ∈ Ioc 0 k, (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
    |F N - F M| ≤ (X : ℝ)-d*((M:ℝ)+1) := by
  intro F
  let T (k : ℕ) := ∑ m ∈ Ioc 0 k, (ZMod.χ₄ m : ℝ)
  have ht (i : ℕ) : 0 ≤ T i ∧ T i ≤ 1 := by unfold T; rw [chi_prefix]; split <;> norm_num
  have eq (k : ℕ) (hk : M ≤ k) :
      F k - F M = ((X:ℝ)-d*k)*T k - ((X:ℝ)-d*M)*T M + d*∑ i ∈ Ico M k, T i := by
    induction k,hk using Nat.le_induction with
    | base => simp
    | succ k le ih =>
      have t : T (k+1) = T k + ZMod.χ₄ (k+1) := by
        unfold T; rw [sum_Ioc_succ_top (Nat.zero_le _)]; push_cast; rfl
      have f : F (k+1) = F k + (ZMod.χ₄ (k+1) : ℝ)*((X:ℝ)-d*((k:ℝ)+1)) := by
        unfold F; rw [sum_Ioc_succ_top (Nat.zero_le _)]; push_cast; rfl
      rw [f,t,sum_Ico_succ_top le]
      push_cast
      linarith
  have a : (d:ℝ)*N ≤ X := by exact_mod_cast nd
  have b : (d:ℝ)*((M:ℝ)+1) ≤ X := by exact_mod_cast (Nat.mul_le_mul_left d mn).trans nd
  have c := sum_le_sum (s:=Ico (M+1) N) (fun j _ => (ht j).2)
  simp only [sum_const,Nat.card_Ico,nsmul_eq_mul,mul_one,Nat.cast_sub mn,Nat.cast_succ] at c
  rw [eq N mn.le,sum_eq_sum_Ico_succ_bot mn,abs_le]
  constructor
  · nlinarith only [mul_nonneg (sub_nonneg.mpr a) (ht N).1,
      mul_le_mul_of_nonneg_left (ht M).2 (sub_nonneg.mpr b),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) d) (sum_nonneg (s:=Ico (M+1) N) (fun j _ => (ht j).1))]
  nlinarith only [mul_nonneg (sub_nonneg.mpr b) (ht M).1,
      mul_le_mul_of_nonneg_left (ht N).2 (sub_nonneg.mpr a),
      mul_le_mul_of_nonneg_left c (Nat.cast_nonneg (α:=ℝ) d)]

set_option maxHeartbeats 900000 in
lemma variation (X d e : ℕ) (dp : 0 < d) (de : d ≤ e) :
    let F (a : ℕ) := ∑ m ∈ Ioc 0 (X/a), (ZMod.χ₄ m : ℝ)*((X : ℝ)-a*m)
    |F e - F d| ≤ 2*X*(log e-log d) := by
  intro F
  let M := X/e
  let N := X/d
  let B := ∑ m ∈ Ioc 0 M, (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
  have ep := dp.trans_le de
  have mn : M ≤ N := Nat.div_le_div_left de dp
  have em : (e:ℝ)*M ≤ X := by exact_mod_cast Nat.mul_div_le X e
  have em' : (X:ℝ) ≤ e*((M:ℝ)+1) := by
    exact_mod_cast (((Nat.div_lt_iff_lt_mul ep).mp (show X/e < M+1 by omega)).trans_eq
      (mul_comm _ _)).le
  have diff : B - F e = ((e:ℝ)-d) * (∑ i ∈ Ioc 0 M, (ZMod.χ₄ i : ℝ) * (i : ℝ)) := by
    unfold B F M
    rw [← sum_sub_distrib,mul_sum]
    exact sum_congr rfl fun i _ => by ring
  have sign : 0 ≤ (e:ℝ)-d := sub_nonneg.mpr (by exact_mod_cast de)
  have main : |B - F e| ≤ ((e:ℝ)-d)*M := by
    rw [diff,abs_mul,abs_of_nonneg sign]
    exact mul_le_mul_of_nonneg_left (chi_moment M) sign
  have er : (0:ℝ) < e := by exact_mod_cast ep
  have dr : (0:ℝ) < d := by exact_mod_cast dp
  have lg : 1 - (d:ℝ)/e ≤ log e-log d := by
    have := Real.log_le_sub_one_of_pos (div_pos dr er)
    rw [Real.log_div dr.ne' er.ne'] at this
    linarith
  rw [abs_sub_comm]
  apply le_trans (abs_sub_le (F d) B (F e))
  have rem : |F d - B| ≤ X*(1 - (d:ℝ)/e) := by
    rcases mn.eq_or_lt with h|h
    · have eq : F d = B := by unfold F B; rw [show X/d = M from h.symm]
      rw [eq,sub_self,abs_zero]
      exact mul_nonneg (by positivity) (sub_nonneg.mpr (div_le_one_of_le₀ (by exact_mod_cast de) er.le))
    apply le_trans (truncation X d M N h (Nat.mul_div_le X d))
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left em' dr.le]
  apply le_trans (add_le_add rem main)
  apply le_trans _ (mul_le_mul_of_nonneg_left lg (by positivity))
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left em sign,
    mul_le_mul_of_nonneg_left em' dr.le]

set_option maxHeartbeats 850000 in
lemma abel_log (a f : ℕ → ℝ) (N : ℕ) {K B : ℝ} (kp : 0 ≤ K)
    (bound : ∀ n ≤ N, |∑ i ∈ Ioc 0 n, a i| ≤ K)
    (step : ∀ i, 0 < i → i < N → |f (i+1)-f i| ≤ B*(log (i+1 : ℝ)-log i)) :
    |∑ i ∈ Ioc 0 N, a i*f i| ≤ K*B*log N + K*|f N| := by
  let T (n : ℕ) := ∑ i ∈ Ioc 0 n, a i
  let V (n : ℕ) := ∑ i ∈ Ioc 0 n, a i*f i
  have est (n : ℕ) (hn : n ≤ N) : |V n - T n*f n| ≤ K*B*log n := by
    induction n with
    | zero => simp [V,T]
    | succ n ih =>
      have e : V (n+1) - T (n+1)*f (n+1) =
          V n - T n*f n - T n*(f (n+1)-f n) := by
        unfold V T
        rw [sum_Ioc_succ_top (Nat.zero_le _),sum_Ioc_succ_top (Nat.zero_le _)]
        ring
      rw [e]
      by_cases h : n = 0
      · simp [h,V,T]
      apply le_trans (abs_sub _ _)
      rw [abs_mul]
      apply le_trans (add_le_add (ih (by omega))
        (mul_le_mul (bound n (by omega)) (step n (by omega) hn) (abs_nonneg _) kp))
      push_cast; exact le_of_eq (by ring)
  have triangle' := abs_sub_le (V N) (T N*f N) 0
  rw [sub_zero,sub_zero,abs_mul] at triangle'
  apply le_trans triangle'
  exact add_le_add (est N le_rfl) (mul_le_mul_of_nonneg_right (bound N le_rfl) (abs_nonneg _))

set_option maxHeartbeats 1300000 in
lemma weight_bound (a g : ℕ → ℝ) (N X k : ℕ) {K : ℝ} (kp : 0 ≤ K) (xp : 0 < X)
    (nx : N ≤ X) (kn : N^k ≤ X)
    (bound : ∀ n ≤ N, |∑ i ∈ Ioc 0 n, a i| ≤ K)
    (small : ∀ i, 0 < i → i ≤ N → |g i| ≤ X)
    (step : ∀ i, 0 < i → i < N →
      |g (i+1)-g i| ≤ 2*X*(log (↑((i+1)^k : ℕ))-log (↑(i^k : ℕ)))) :
    |∑ i ∈ Ioc 0 N, a i*(log i*g i)| ≤ K*X*(2*log X+2)*log X := by
  have lx : 0 ≤ log X := log_nonneg (by exact_mod_cast xp)
  by_cases z : N = 0
  · rw [z]; simp only [Ioc_self,sum_empty,abs_zero]; positivity
  have np := Nat.pos_of_ne_zero z
  have ln := log_nonneg (show (1:ℝ) ≤ N by exact_mod_cast np)
  have nx' := log_le_log (show (0:ℝ) < N by exact_mod_cast np)
    (show (N:ℝ) ≤ X by exact_mod_cast nx)
  let B := (X:ℝ)*(2*log X+1)
  have est (i : ℕ) (ip : 0 < i) (h : i < N) :
      |log (↑(i+1 : ℕ))*g (i+1)-log i*g i| ≤ B*(log (i+1:ℝ)-log i) := by
    have li := log_nonneg (show (1:ℝ) ≤ i by exact_mod_cast ip)
    have df := sub_nonneg.mpr (log_le_log (show (0:ℝ) < i by exact_mod_cast ip)
      (show (i:ℝ) ≤ i+1 by linarith))
    have kl : (k:ℝ)*log i ≤ log X := by
      rw [← log_pow]
      exact log_le_log (by positivity) (by exact_mod_cast (Nat.pow_le_pow_left h.le k).trans kn)
    have s := step i ip h
    push_cast at s ⊢
    rw [log_pow,log_pow] at s
    rw [show log (i+1:ℝ)*g (i+1)-log i*g i =
      (log (i+1:ℝ)-log i)*g (i+1)+log i*(g (i+1)-g i) by ring]
    apply le_trans (abs_add_le _ _)
    rw [abs_mul,abs_mul,abs_of_nonneg df,abs_of_nonneg li]
    apply le_trans (add_le_add (mul_le_mul_of_nonneg_left (small (i+1) (by omega) h) df)
      (mul_le_mul_of_nonneg_left s li))
    unfold B
    nlinarith only [mul_le_mul_of_nonneg_left kl (mul_nonneg (Nat.cast_nonneg (α:=ℝ) X) df)]
  apply le_trans (abel_log a (fun i => log i*g i) N kp bound est)
  rw [abs_mul,abs_of_nonneg ln]
  apply le_trans (add_le_add (mul_le_mul_of_nonneg_left nx' (by unfold B; positivity))
    (mul_le_mul_of_nonneg_left (mul_le_mul nx' (small N np le_rfl) (abs_nonneg _) lx) kp))
  unfold B; exact le_of_eq (by ring)

lemma div_hyperbola (X : ℕ) (f : ℕ → ℕ → ℝ) :
    (∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X/d), f d (d*m)) =
    ∑ n ∈ Ioc 0 X, ∑ d ∈ n.divisors, f d n := by
  rw [sum_sigma',sum_sigma']
  refine sum_bij (fun z _ => ⟨z.1*z.2,z.1⟩) ?_ ?_ ?_ ?_
  · rintro ⟨d,m⟩ h
    obtain ⟨hd,hm⟩ := mem_sigma.mp h
    obtain ⟨dp,_⟩ := mem_Ioc.mp hd
    obtain ⟨mp,ml⟩ := mem_Ioc.mp hm
    have pos := Nat.mul_pos dp mp
    exact mem_sigma.mpr ⟨mem_Ioc.mpr ⟨pos, (mul_comm d m).trans_le ((Nat.le_div_iff_mul_le dp).mp ml)⟩,
      Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,pos.ne'⟩⟩
  · rintro ⟨d,m⟩ hm ⟨e,n⟩ hn eq
    have dp : 0 < d := (mem_Ioc.mp (mem_sigma.mp hm).1).1
    have en : d*m = e*n := congrArg Sigma.fst eq
    have ds : d = e := congrArg (fun z : Σ _ : ℕ, ℕ => z.2) eq
    subst e
    rw [Nat.eq_of_mul_eq_mul_left dp en]
  · rintro ⟨n,d⟩ h
    obtain ⟨hn,hd⟩ := mem_sigma.mp h
    change d ∈ n.divisors at hd
    change n ∈ Ioc 0 X at hn
    obtain ⟨np,nx⟩ := mem_Ioc.mp hn
    obtain ⟨⟨m,rfl⟩,_⟩ := Nat.mem_divisors.mp hd
    have dp : 0 < d := Nat.pos_of_ne_zero (by intro h; simp [h] at np)
    have mp : 0 < m := Nat.pos_of_ne_zero (by intro h; simp [h] at np)
    refine ⟨⟨d,m⟩,mem_sigma.mpr ⟨mem_Ioc.mpr ⟨dp,(Nat.le_mul_of_pos_right d mp).trans nx⟩,
      mem_Ioc.mpr ⟨mp,(Nat.le_div_iff_mul_le dp).mpr ((mul_comm m d).trans_le nx)⟩⟩,rfl⟩
  · intros; rfl

lemma convolution (X : ℕ) :
    let F (d : ℕ) := ∑ m ∈ Ioc 0 (X/d), (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
    (∑ d ∈ Ioc 0 X with IsPrimePow d,
      (ZMod.χ₄ d : ℝ)*(ArithmeticFunction.vonMangoldt d * F d)) =
    ∑ n ∈ Ioc 0 X, (ZMod.χ₄ n : ℝ)*(log n*((X:ℝ)-n)) := by
  intro F
  rw [sum_filter]
  trans ∑ d ∈ Ioc 0 X, ∑ m ∈ Ioc 0 (X/d),
    (ZMod.χ₄ (↑(d*m : ℕ)) : ℝ)*(ArithmeticFunction.vonMangoldt d*((X:ℝ)-↑(d*m : ℕ)))
  · apply sum_congr rfl
    intro d _
    split_ifs with h
    · unfold F
      rw [mul_sum,mul_sum]
      apply sum_congr rfl
      intro m _
      rw [Nat.cast_mul,map_mul,Int.cast_mul,Nat.cast_mul]
      ring
    simp [ArithmeticFunction.vonMangoldt_apply,h]
  rw [div_hyperbola X (fun d n => (ZMod.χ₄ n : ℝ)*(ArithmeticFunction.vonMangoldt d*((X:ℝ)-n)))]
  exact sum_congr rfl fun n _ => by rw [← mul_sum,← sum_mul,ArithmeticFunction.vonMangoldt_sum]

lemma total_upper (X : ℕ) (xp : 0 < X) :
    (∑ n ∈ Ioc 0 X, (ZMod.χ₄ n : ℝ)*(log n*((X:ℝ)-n))) ≤ X*(2*log X+2)*log X := by
  have b := weight_bound (fun n => (ZMod.χ₄ n : ℝ)) (fun n => (X:ℝ)-n) X X 1
    (show (0:ℝ) ≤ 1 by norm_num) xp le_rfl (by simp) (by
      intro n _
      rw [chi_prefix]; split <;> norm_num) (by
      intro i _ h
      rw [abs_of_nonneg (sub_nonneg.mpr (by exact_mod_cast h))]
      simp) (by
      intro i ip h
      have rp : (0:ℝ) < i := by exact_mod_cast ip
      have le : (i:ℝ)+1 ≤ X := by exact_mod_cast h
      have lg := Real.log_le_sub_one_of_pos (div_pos rp (show 0 < (i:ℝ)+1 by positivity))
      rw [log_div rp.ne' (by positivity)] at lg
      have lb : 1 ≤ ((i:ℝ)+1)*(log (i+1:ℝ)-log i) := by
        field_simp at lg
        linarith
      have nn := sub_nonneg.mpr (log_le_log rp (show (i:ℝ) ≤ i+1 by linarith))
      simp only [pow_one,Nat.cast_add,Nat.cast_one]
      rw [show (X:ℝ) - (i+1:ℝ) - (X-i) = -1 by ring,abs_neg,abs_one]
      nlinarith [mul_le_mul_of_nonneg_right le nn])
  rw [one_mul] at b
  exact (le_abs_self _).trans b

lemma root_iff (X p k : ℕ) (hk : 0 < k) :
    p ≤ ⌊(X : ℝ) ^ ((1 : ℝ) / k)⌋₊ ↔ p^k ≤ X := by
  rw [Nat.le_floor_iff (by positivity),one_div,Real.le_rpow_inv_iff_of_pos
    (by positivity) (by positivity) (by positivity),Real.rpow_natCast]
  norm_cast

lemma layer (X k : ℕ) (xp : 0 < X) (hk : 0 < k) {K : ℝ} (kp : 0 ≤ K)
    (bound : ∀ n ≤ X, |∑ i ∈ Ioc 0 n with i.Prime, (ZMod.χ₄ i : ℝ)| ≤ K) :
    let F (d : ℕ) := ∑ m ∈ Ioc 0 (X/d), (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
    (-(K*X*(2*log X+2)*log X)) ≤
      ∑ p ∈ Ioc 0 ⌊(X : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime,
        (ZMod.χ₄ (↑(p^k : ℕ)) : ℝ)*(ArithmeticFunction.vonMangoldt (p^k) * F (p^k)) := by
  intro F
  let N := ⌊(X : ℝ) ^ ((1 : ℝ) / k)⌋₊
  have kn : N^k ≤ X := (root_iff X N k hk).mp le_rfl
  have nx := (Nat.le_self_pow hk.ne' N).trans kn
  have nn (d : ℕ) (hd : 0 < d) : 0 ≤ F d ∧ F d ≤ X := ⟨(triangle X d hd).1,(triangle X d hd).2.1⟩
  rcases Nat.even_or_odd k with even|odd
  · have lx := log_nonneg (show (1:ℝ) ≤ X by exact_mod_cast xp)
    apply le_trans (neg_nonpos.mpr (by positivity))
    apply sum_nonneg
    intro p hp
    have pr := (mem_filter.mp hp).2
    rw [Nat.cast_pow,map_pow,Int.cast_pow]
    exact mul_nonneg (even.pow_nonneg _)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (nn _ (pow_pos pr.pos k)).1)
  have est := weight_bound (fun i => if i.Prime then (ZMod.χ₄ i : ℝ) else 0)
    (fun i => F (i^k)) N X k kp xp nx kn (by
      intro n h
      rw [← sum_filter]
      exact bound n (h.trans nx)) (by
      intro i ip _
      obtain ⟨a,b⟩ := nn (i^k) (pow_pos ip k)
      rwa [abs_of_nonneg a]) (by
      intro i ip _
      exact variation X (i^k) ((i+1)^k) (pow_pos ip _) (Nat.pow_le_pow_left (by omega) _))
  simp only [ite_mul,zero_mul,← sum_filter] at est
  apply le_trans (abs_le.mp est).1
  apply le_of_eq
  apply sum_congr rfl
  intro p hp
  rw [Nat.cast_pow,map_pow,ArithmeticFunction.vonMangoldt_apply_pow hk.ne',
    ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have e : (ZMod.χ₄ p)^k = ZMod.χ₄ p := by
    rw [ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> simp [hk.ne',odd.neg_one_pow]
  rw [e]

set_option maxHeartbeats 850000 in
lemma squares (X t : ℕ) (size : 4*t^2 ≤ X) :
    let F (d : ℕ) := ∑ m ∈ Ioc 0 (X/d), (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
    (Chebyshev.theta t - log 2)*X/4 ≤
      ∑ p ∈ Ioc 0 ⌊(X : ℝ) ^ ((1 : ℝ) / ↑(2 : ℕ))⌋₊ with p.Prime,
        (ZMod.χ₄ (↑(p^2 : ℕ)) : ℝ)*(ArithmeticFunction.vonMangoldt (p^2) * F (p^2)) := by
  intro F
  let T := (Ioc 0 t).filter Nat.Prime
  let R := (Ioc 0 ⌊(X : ℝ) ^ ((1 : ℝ) / ↑(2 : ℕ))⌋₊).filter Nat.Prime
  have sub : T.erase 2 ⊆ R := by
    intro p hp
    obtain ⟨h,pr⟩ := mem_filter.mp (mem_of_mem_erase hp)
    obtain ⟨pp,pt⟩ := mem_Ioc.mp h
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨pp,(root_iff X p 2 (by decide)).mpr
      ((Nat.pow_le_pow_left pt 2).trans (by omega))⟩,pr⟩
  have lose : Chebyshev.theta t - log 2 ≤ ∑ p ∈ T.erase 2, log p := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast]
    by_cases h : 2 ∈ T
    · have a := sum_erase_add _ (fun p : ℕ => log p) h
      norm_num at a
      exact sub_le_iff_le_add.mpr a.symm.le
    rw [erase_eq_of_notMem h]
    exact sub_le_self _ (log_nonneg (by norm_num))
  apply le_trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right lose (Nat.cast_nonneg (α:=ℝ) X)) (show (0:ℝ) ≤ 4 by norm_num))
  rw [sum_mul,sum_div]
  refine le_trans (b := ∑ p ∈ T.erase 2,
      (ZMod.χ₄ (↑(p^2 : ℕ)) : ℝ)*(ArithmeticFunction.vonMangoldt (p^2) * F (p^2)))
    (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg sub ?_)
  · intro p hp
    obtain ⟨ne,hp'⟩ := mem_erase.mp hp
    obtain ⟨h,pr⟩ := mem_filter.mp hp'
    have odd := pr.eq_two_or_odd.resolve_left ne
    have chi : ZMod.χ₄ (↑(p^2 : ℕ)) = 1 := by
      rw [Nat.cast_pow,map_pow,ZMod.χ₄_nat_eq_if_mod_four,if_neg (show p % 2 ≠ 0 by omega)]
      split <;> norm_num
    rw [chi,Int.cast_one,one_mul,ArithmeticFunction.vonMangoldt_apply_pow (by decide),
      ArithmeticFunction.vonMangoldt_apply_prime pr,mul_div_assoc]
    apply mul_le_mul_of_nonneg_left _ (log_nonneg (by exact_mod_cast pr.one_le))
    have s : 4*(↑(p^2 : ℕ):ℝ) ≤ X := by
      exact_mod_cast (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left (mem_Ioc.mp h).2 2)).trans size
    have e : (X:ℝ)-2*↑(p^2 : ℕ) ≤ 2*F (p^2) := (triangle X _ (pow_pos pr.pos 2)).2.2
    linarith
  · intro p hp _
    have pr := (mem_filter.mp hp).2
    rw [Nat.cast_pow,map_pow,Int.cast_pow]
    exact mul_nonneg (sq_nonneg _)
      (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (triangle X _ (pow_pos pr.pos 2)).1)

set_option maxHeartbeats 1500000 in
theorem finite_race (X t N : ℕ) (xp : 0 < X) (size : 4*t^2 ≤ X)
    (n2 : 2 ≤ N) (hn : ⌊log X / log 2⌋₊ ≤ N) {K : ℝ} (kp : 0 ≤ K)
    (bound : ∀ n ≤ X, |∑ i ∈ Ioc 0 n with i.Prime, (ZMod.χ₄ i : ℝ)| ≤ K) :
    Chebyshev.theta t ≤ log 2 + 4*(1+N*K)*(2*log X+2)*log X := by
  let F (d : ℕ) := ∑ m ∈ Ioc 0 (X/d), (ZMod.χ₄ m : ℝ)*((X : ℝ)-d*m)
  let A (d : ℕ) := (ZMod.χ₄ d : ℝ)*(ArithmeticFunction.vonMangoldt d * F d)
  let L (k : ℕ) := ∑ p ∈ Ioc 0 ⌊(X : ℝ) ^ ((1 : ℝ) / k)⌋₊ with p.Prime, A (p^k)
  let B := K*X*(2*log X+2)*log X
  have lg : 0 ≤ log X := log_nonneg (by exact_mod_cast xp)
  have bp : 0 ≤ B := by unfold B; positivity
  have mem : 2 ∈ Icc 1 N := mem_Icc.mpr ⟨by decide,n2⟩
  have low : (Chebyshev.theta t-log 2)*X/4 ≤ L 2 := squares X t size
  have high : (∑ k ∈ Icc 1 N, L k) ≤ X*(2*log X+2)*log X := by
    have e := Chebyshev.sum_PrimePow_eq_sum_sum' A (Nat.cast_nonneg X) hn
    rw [Nat.floor_natCast] at e
    unfold L
    rw [← e]
    exact (convolution X).trans_le (total_upper X xp)
  have lb : L 2 ≤ ∑ k ∈ Icc 1 N, (L k+B) := by
    apply le_trans (le_add_of_nonneg_right bp)
    exact single_le_sum (f:=fun k => L k+B) (fun k hk =>
      neg_le_iff_add_nonneg.mp (show -B ≤ L k from
        layer X k xp (mem_Icc.mp hk).1 kp bound)) mem
  rw [sum_add_distrib,sum_const,Nat.card_Icc,nsmul_eq_mul] at lb
  rw [show N+1-1 = N by omega] at lb
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < X by positivity)
  unfold B at lb
  nlinarith only [low,high,lb]

set_option maxHeartbeats 1500000 in
theorem unbounded_race (K : ℝ) (kp : 0 ≤ K) :
    ∃ n : ℕ, K < |∑ i ∈ Ioc 0 n with i.Prime, (ZMod.χ₄ i : ℝ)| := by
  by_contra! h
  obtain ⟨t,ht⟩ := exists_nat_gt (300000*(1+K))
  have tone : (1:ℝ) ≤ t := by linarith
  have t1 : 1 ≤ t := by exact_mod_cast tone
  have tp : 0 < t := t1
  let X := 4*(t^8)^2
  have xp : 0 < X := by unfold X; positivity
  have l2 : (1:ℝ)/2 ≤ log 2 := by linarith [Real.log_two_gt_d9]
  have lt2 : log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have l4 : log 4 ≤ 2 := by
    rw [show (4:ℝ) = 2^2 by norm_num,log_pow]
    norm_num; linarith
  have lt := log_le_sub_one_of_pos (show (0:ℝ) < t by positivity)
  have lx : log X ≤ 18*t := by
    unfold X
    push_cast
    rw [log_mul (by norm_num) (by positivity),log_pow,log_pow]
    norm_num; linarith
  have logpos : 0 ≤ log X := log_nonneg (by exact_mod_cast xp)
  have hn : ⌊log X / log 2⌋₊ ≤ 36*t := by
    apply Nat.floor_le_of_le
    rw [div_le_iff₀ (by linarith : 0 < log 2)]
    push_cast
    nlinarith
  have top := finite_race X (t^8) (36*t) xp le_rfl (by omega) hn kp (fun n _ => h n)
  have upper : Chebyshev.theta (↑(t^8 : ℕ)) ≤
      1 + 4*(37*(1+K)*t)*(38*t)*(18*t) := by
    apply le_trans top
    push_cast
    gcongr <;> nlinarith
  have lower := Chebyshev.theta_ge (t^8)
  push_cast at lower upper
  have sq : √((t:ℝ)^8) = (t:ℝ)^4 := by
    rw [show (t:ℝ)^8 = ((t:ℝ)^4)^2 by ring,Real.sqrt_sq (by positivity)]
  have l1 : log ((t:ℝ)^8+1) ≤ 9*t := by
    have e : (1:ℝ) ≤ (t:ℝ)^8 := one_le_pow₀ tone
    apply le_trans (log_le_log (by positivity) (show (t:ℝ)^8+1 ≤ 2*t^8 by linarith))
    rw [log_mul (by norm_num) (by positivity),log_pow]
    norm_num; linarith
  rw [sq,log_pow] at lower
  norm_num at lower
  have b : (t:ℝ)^8 / 2 - 9*t - 16*t^5 ≤ Chebyshev.theta ((t:ℝ)^8) := by
    nlinarith only [lower,l1,mul_le_mul_of_nonneg_left l2 (show (0:ℝ) ≤ (t:ℝ)^8 by positivity),
      mul_le_mul_of_nonneg_left (show log t ≤ (t:ℝ) by linarith) (show (0:ℝ) ≤ (t:ℝ)^4 by positivity)]
  have last := mul_lt_mul_of_pos_right ht (show (0:ℝ) < (t:ℝ)^3 by positivity)
  have big : 100*(t:ℝ)^5 ≤ (t:ℝ)^8 := by
    rw [show (t:ℝ)^8 = (t:ℝ)^3 * (t:ℝ)^5 by ring]
    exact mul_le_mul_of_nonneg_right (le_trans (show 100 ≤ (t:ℝ) by linarith) (by simpa using pow_le_pow_right₀ tone (show 1 ≤ 3 by decide))) (by positivity)
  nlinarith only [big,last,b.trans upper,one_le_pow₀ (n:=5) tone,
    pow_le_pow_right₀ tone (show 4 ≤ 5 by decide),pow_le_pow_right₀ tone (show 5 ≤ 8 by decide),
    show (t:ℝ) ≤ (t:ℝ)^5 by simpa using pow_le_pow_right₀ tone (show 1 ≤ 5 by decide)]

lemma race_count (n : ℕ) :
    (∑ i ∈ Ioc 0 n with i.Prime, (ZMod.χ₄ i : ℝ)) =
    ↑(∑ i ∈ range (Nat.count Nat.Prime (n+1)), ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) := by
  induction n with
  | zero => simp [Nat.count_succ,Nat.not_prime_zero]
  | succ n ih =>
    rw [sum_filter,sum_Ioc_succ_top (Nat.zero_le _),← sum_filter,ih,Nat.count_succ _ (n+1)]
    by_cases h : (n+1).Prime
    · rw [if_pos h,if_pos h,sum_range_succ,Nat.nth_count h,Int.cast_add,Nat.cast_succ]
    simp [h]

lemma walk_unbounded (u : ℕ → ℤ)
    (step : ∀ i, |u (i+1)-u i| ≤ 1) (unbd : ∀ K : ℝ, 0 ≤ K → ∃ n, K < |(u n : ℝ)|)
    (b : ℤ) (N : ℕ) : ∃ n ≥ N, (u n + b) % 5 = 0 := by
  by_contra! h
  have locked (n : ℕ) (hn : N ≤ n) : (u n+b)/5 = (u N+b)/5 := by
    induction n,hn using Nat.le_induction with
    | base => rfl
    | succ i hi ih =>
      have := abs_le.mp (step i)
      have := h i hi
      have := h (i+1) (by omega)
      omega
  obtain ⟨K,hK⟩ := (Set.finite_range (fun i : Fin (N+1) => |(u i.val : ℝ)|)).bddAbove
  obtain ⟨n,hn⟩ := unbd (max K (|(u N : ℝ)|+5)) (le_max_of_le_right (by positivity))
  by_cases nN : n ≤ N
  · have l : |(u n : ℝ)| ≤ K := hK ⟨⟨n,by omega⟩,rfl⟩
    exact hn.not_ge (l.trans (le_max_left _ _))
  have eq := locked n (by omega)
  have le : |u n| ≤ |u N| + 5 := by have := abs_le.mp (le_refl |u N|); rw [abs_le]; omega
  have l : |(u n : ℝ)| ≤ |(u N : ℝ)|+5 := by exact_mod_cast le
  exact hn.not_ge (l.trans (le_max_right _ _))

theorem all_residues (b : ℤ) (N : ℕ) :
    ∃ n ≥ N, ((∑ i ∈ range n, ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) + b) % 5 = 0 := by
  apply walk_unbounded (fun n => ∑ i ∈ range n, ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) _ _ b N
  · intro i
    rw [sum_range_succ,add_sub_cancel_left,ZMod.χ₄_nat_eq_if_mod_four]
    split_ifs <;> norm_num
  · intro K kp
    obtain ⟨n,hn⟩ := unbounded_race K kp
    rw [race_count] at hn
    exact ⟨_,hn⟩

lemma next_S (n : ℕ) : S (n+1) = S n + 2^(Nat.nth Nat.Prime n - 1) := by
  unfold S; rw [sum_range_succ]

lemma nth_odd (i : ℕ) (hi : 0 < i) : Nat.nth Nat.Prime i % 2 = 1 :=
  (Nat.prime_nth_prime i).eq_two_or_odd.resolve_left (by have := Nat.add_two_le_nth_prime i; omega)

lemma step_five (p : ℕ) (h : p % 2 = 1) :
    (2:ℤ)^(p-1) % 5 = (ZMod.χ₄ p) % 5 := by
  have pow (m : ℕ) : (2:ℤ)^(4*m) % 5 = 1 := by
    rw [pow_mul]
    have h : (2:ℤ)^4 ≡ 1 [ZMOD 5] := by decide
    have e := h.pow m
    rw [Int.ModEq,one_pow] at e
    exact e
  rw [ZMod.χ₄_nat_eq_if_mod_four,if_neg (by omega)]
  split_ifs with hp
  · rw [show p-1 = 4*(p/4) by omega,pow]; norm_num
  rw [show p-1 = 4*(p/4)+2 by omega,pow_add,Int.mul_emod,pow]; norm_num

lemma race_mod (n : ℕ) (hn : 0 < n) :
    (1+(S n : ℤ)) % 5 =
    ((∑ i ∈ range n, ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) + 3) % 5 := by
  induction n, hn using Nat.le_induction with
  | base =>
    norm_num [S,Nat.nth_prime_zero_eq_two,ZMod.χ₄_nat_eq_if_mod_four]
  | succ n le ih =>
    rw [next_S,sum_range_succ]
    push_cast
    rw [← add_assoc,add_right_comm _ (ZMod.χ₄ _) (3:ℤ),Int.add_emod,ih,step_five _ (nth_odd n le),
      ← Int.add_emod]

lemma exponent_four (n : ℕ) (hn : 0 < n) : S n % 4 = 2 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num [S,Nat.nth_prime_zero_eq_two]
  | succ n le ih =>
    have h := Nat.add_two_le_nth_prime n
    have d : 4 ∣ 2^(Nat.nth Nat.Prime n-1) :=
      pow_dvd_pow 2 (show 2 ≤ Nat.nth Nat.Prime n-1 by omega)
    rw [next_S,Nat.add_mod,ih,Nat.mod_eq_zero_of_dvd d]

lemma avoid_five (n : ℕ) (hn : 0 < n)
    (test : 2 ^ S n ≡ 1 [MOD 1 + S n]) : ¬5 ∣ 1+S n := by
  intro d
  have bad := test.of_dvd d
  rw [Nat.ModEq] at bad
  have h := exponent_four n hn
  rw [show S n = 4*(S n / 4)+2 by omega,pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod] at bad
  norm_num at bad

theorem infinitely_many_failures (N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ 5 ∣ 1 + S n ∧ ¬ 2 ^ S n ≡ 1 [MOD 1 + S n] := by
  obtain ⟨n,hn,e⟩ := all_residues 3 (N+1)
  have np : 0 < n := by omega
  have d : 5 ∣ 1 + S n := by
    have g := Int.dvd_of_emod_eq_zero ((race_mod n np).trans e)
    exact_mod_cast g
  exact ⟨n,by omega,np,d,fun h => avoid_five n np h d⟩

lemma eight (n : ℕ) (hn : 2 ≤ n) : (1 + S n) % 8 = 7 := by
  induction n, hn using Nat.le_induction with
  | base =>
    rw [next_S,next_S]
    norm_num [S,Nat.nth_prime_one_eq_three,Nat.nth_prime_zero_eq_two,Finset.sum_range_succ]
  | succ n le ih =>
    have h := Nat.add_two_le_nth_prime n
    have d : 8 ∣ 2^(Nat.nth Nat.Prime n-1) :=
      pow_dvd_pow 2 (show 3 ≤ Nat.nth Nat.Prime n-1 by omega)
    rw [next_S,← add_assoc,Nat.add_mod,ih,Nat.mod_eq_zero_of_dvd d]

lemma half_split {q m : ℕ} (h : q % 8 = 7) (hm : Odd m)
    (test : 2^(2*m) ≡ 1 [MOD q]) :
    ∃ a b : ℕ, q = a*b ∧ a%8 = 7 ∧ b%8 = 1 ∧ a ∣ 2^m-1 ∧ b ∣ 2^m+1 := by
  have pos : 0 < 2^m := by positivity
  have dvd : q ∣ (2^m-1)*(2^m+1) := by
    have e : (2^m-1)*(2^m+1) = (2^m)^2-1 := by
      rw [mul_comm,← Nat.sq_sub_sq,one_pow]
    rw [e,← pow_mul,mul_comm m]
    exact (Nat.modEq_iff_dvd' (by exact Nat.one_le_pow _ _ (by decide) : 1 ≤ 2^(2*m))).mp test.symm
  obtain ⟨a,b,da,db,eq⟩ := Nat.dvd_mul.mp dvd
  replace eq := eq.symm
  have od : a%2 = 1 ∧ b%2 = 1 := by
    have e : (a*b)%2 = 1 := by rw [← eq]; omega
    rw [Nat.mul_mod] at e
    constructor
    · by_contra! h'; rw [show a%2 = 0 by omega] at e; simp at e
    · by_contra! h'; rw [show b%2 = 0 by omega] at e; simp at e
  have ra : a%8 = 1 ∨ a%8 = 7 := by
    have mod : (2 : ℤ)^m % a = 1 % (a : ℤ) := by
      have hh : (a:ℤ) ∣ (2:ℤ)^m-1 := by
        have g : (a:ℤ) ∣ (↑(2^m-1 : ℕ) : ℤ) := by exact_mod_cast da
        rwa [Nat.cast_sub pos,Nat.cast_pow,Nat.cast_ofNat,Nat.cast_one] at g
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr hh)
    have e := jacobiSym.mod_left' (b:=a) mod
    rw [jacobiSym.one_left,jacobiSym.pow_left,jacobiSym.at_two (Nat.odd_iff.mpr od.1),
      ZMod.χ₈_nat_eq_if_mod_eight,if_neg (by omega)] at e
    by_contra neg
    rw [if_neg neg,hm.neg_one_pow] at e
    omega
  have rb : b%8 = 1 ∨ b%8 = 3 := by
    have mod : (-2 : ℤ)^m % b = 1 % (b : ℤ) := by
      have hh : (b:ℤ) ∣ (2:ℤ)^m+1 := by exact_mod_cast db
      rw [hm.neg_pow]
      exact Int.ModEq.symm (Int.modEq_iff_dvd.mpr (by rw [show -(2:ℤ)^m - 1 = -(2^m+1) by ring]; exact dvd_neg.mpr hh))
    have e := jacobiSym.mod_left' (b:=b) mod
    rw [jacobiSym.one_left,jacobiSym.pow_left,jacobiSym.at_neg_two (Nat.odd_iff.mpr od.2),
      ZMod.χ₈'_nat_eq_if_mod_eight,if_neg (by omega)] at e
    by_contra neg
    rw [if_neg neg,hm.neg_one_pow] at e
    omega
  rw [eq,Nat.mul_mod] at h
  rcases ra with ra|ra <;> rcases rb with rb|rb <;> rw [ra,rb] at h <;>
    first | exact ⟨a,b,eq,ra,rb,da,db⟩ | omega

lemma three_index (n : ℕ) (hn : 0 < n) : (1+S n)%3 = (n+2)%3 := by
  induction n,hn using Nat.le_induction with
  | base => norm_num [S,Nat.nth_prime_zero_eq_two]
  | succ n le ih =>
    have h := nth_odd n le
    have e : 2^(Nat.nth Nat.Prime n-1)%3 = 1 := by
      rw [show Nat.nth Nat.Prime n-1 = 2*(Nat.nth Nat.Prime n/2) by omega,pow_mul,Nat.pow_mod]
      norm_num
    rw [next_S,← add_assoc,Nat.add_mod,ih,e]
    omega

lemma no_three {m : ℕ} (hm : Odd m) : ¬ 3 ∣ 2^m-1 := by
  have e : 2^m % 3 = 2 := by
    obtain ⟨k,rfl⟩ := hm
    rw [pow_add,pow_mul,Nat.mul_mod,Nat.pow_mod]
    norm_num
  intro h
  have pos : 0 < (2:ℕ)^m := by positivity
  have d := Nat.mod_eq_zero_of_dvd h
  omega

theorem hits (r : ℤ) (N : ℕ) :
    ∃ n ≥ N, 0 < n ∧ (1+(S n : ℤ)) % 5 = r % 5 := by
  obtain ⟨n,hn,h⟩ := all_residues (3-r) (N+1)
  have hp : 0 < n := by omega
  refine ⟨n,by omega,hp,?_⟩
  rw [race_mod n hp]
  omega

/-- The factor on the negative side is trivial. The prime race and
the index restriction leave fewer candidates for an odd-order pseudoprime. -/
def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree (1 + S n) →
    ((∑ i ∈ range n, ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) + 3) % 5 ≠ 0 →
    n % 3 ≠ 1 → 1 + S n ∣ 2 ^ (S n/2) - 1 → Nat.Prime (1 + S n)

/-- Rule out mixed signs. The negative factor must contain 3 exactly
when the index is 1 modulo 3. -/
def H2 : Prop :=
  ∀ n : ℕ, 2 ≤ n → Squarefree (1 + S n) →
    ((∑ i ∈ range n, ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) + 3) % 5 ≠ 0 →
    ∀ a b : ℕ, 1 + S n = a*b → a%8 = 7 → b%8 = 1 → 1 < b →
      (3 ∣ b ↔ n%3 = 1) → a ∣ 2 ^ (S n/2) - 1 → b ∣ 2 ^ (S n/2) + 1 → False

theorem main : H1 → H2 → OMA.R_oeis_a321084_R1.H2 := by
  intro h1 h2 n hn sq test
  by_cases small : n = 1
  · subst n
    norm_num [S,Nat.nth_prime_zero_eq_two]
  have h : 2 ≤ n := by omega
  have ok : ((∑ i ∈ range n, ZMod.χ₄ (↑(Nat.nth Nat.Prime i))) + 3) % 5 ≠ 0 := by
    rw [← race_mod n hn]
    intro hz
    have d := Int.dvd_of_emod_eq_zero hz
    apply avoid_five n hn test
    exact_mod_cast d
  let m := S n/2
  have four := exponent_four n hn
  have e : S n = 2*m := by unfold m; omega
  have odd : Odd m := Nat.odd_iff.mpr (by unfold m; omega)
  obtain ⟨a,b,eq,ha,hb,da,db⟩ := half_split (eight n h) odd
    (by rw [← e]; exact test)
  have na : ¬ 3 ∣ a := fun d => no_three odd (dvd_trans d da)
  have idx : 3 ∣ b ↔ n%3 = 1 := by
    have u := three_index n hn
    rw [eq] at u
    have w : 3 ∣ a*b ↔ n%3 = 1 := by omega
    rwa [Nat.prime_three.dvd_mul,or_iff_right na] at w
  by_cases one : b = 1
  · rw [one,mul_one] at eq
    exact h1 n h sq ok (fun he => by have := idx.mpr he; simp [one] at this) (eq.symm ▸ da)
  exact (h2 n h sq ok a b eq ha hb (by omega) idx da db).elim

end OMA.R_oeis_a321084_R1_H2_R1
