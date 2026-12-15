import OMAReductions.R_oeis_a192718_R1

/-!
OEIS A192718, surviving progression. Credit: @Falcury.
The three successive extractions below follow the merged H1 proof with
the odd section and substitutions eliminated. We use the result to pass
to the second Göllnitz–Gordon partition function, then to block variance.
See Cooper and Riasanovsky, arXiv:1409.2909, and the Jacobi triple product.
-/

namespace OMA.R_oeis_a192718_R1_H2_R1

open Finset PowerSeries Filter
open scoped Classical

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L32-L33 (via LTS Wiki)
private lemma zmod2_add_self (a : ZMod 2) : a + a = 0 := by fin_cases a <;> rfl
private lemma zmod2_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L164-L225 (via LTS Wiki)
private lemma coeff_sq (f : PowerSeries (ZMod 2)) (n : ℕ) :
    coeff n (f^2) = if 2 ∣ n then coeff (n/2) f else 0 := by
  rw [sq, PowerSeries.coeff_mul]
  let S := HasAntidiagonal.antidiagonal n
  let Slt := S.filter fun x : ℕ × ℕ => x.1 < x.2
  let Sgt := S.filter fun x : ℕ × ℕ => x.2 < x.1
  let Seq := S.filter fun x : ℕ × ℕ => x.1 = x.2
  have hun : S = Slt ∪ Sgt ∪ Seq := by
    ext x
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter]
    constructor
    · intro hx
      rcases lt_trichotomy x.1 x.2 with h | h | h
      · exact Or.inl (Or.inl ⟨hx, h⟩)
      · exact Or.inr ⟨hx, h⟩
      · exact Or.inl (Or.inr ⟨hx, h⟩)
    · rintro ((⟨hx, _⟩ | ⟨hx, _⟩) | ⟨hx, _⟩) <;> exact hx
  have hd1 : Disjoint Slt Sgt := by
    rw [Finset.disjoint_filter]; intro x _ h1 h2; omega
  have hd2 : Disjoint (Slt ∪ Sgt) Seq := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    simp only [Slt, Sgt, Seq, Finset.mem_union, Finset.mem_filter] at h1 h2
    rcases h1 with ⟨_, hlt⟩ | ⟨_, hgt⟩ <;> omega
  rw [show HasAntidiagonal.antidiagonal n = S from rfl, hun,
    Finset.sum_union hd2, Finset.sum_union hd1]
  have hswap : (∑ x ∈ Sgt, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f) =
      ∑ x ∈ Slt, PowerSeries.coeff x.1 f * PowerSeries.coeff x.2 f := by
    refine Finset.sum_bij (fun x _ => (x.2, x.1)) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [Slt, Sgt, S, Finset.mem_filter] at hx ⊢
      have hsum : x.1 + x.2 = n := by simpa using hx.1
      exact ⟨by simpa using (by omega : x.2 + x.1 = n), hx.2⟩
    · intro x₁ _ x₂ _ h
      exact Prod.ext (congr_arg Prod.snd h) (congr_arg Prod.fst h)
    · intro y hy
      simp only [Slt, Sgt, S, Finset.mem_filter] at hy ⊢
      have hsum : y.1 + y.2 = n := by simpa using hy.1
      exact ⟨(y.2, y.1), ⟨by simpa using (by omega : y.2 + y.1 = n), hy.2⟩, rfl⟩
    · intro x _; ring
  rw [hswap, zmod2_add_self, zero_add]
  by_cases h2 : 2 ∣ n
  · rw [if_pos h2]
    have hseq : Seq = {(n / 2, n / 2)} := by
      ext x
      simp only [Seq, S, Finset.mem_filter, Finset.mem_singleton, Prod.ext_iff]
      constructor
      · rintro ⟨hx, heq⟩
        have hsum : x.1 + x.2 = n := by simpa using hx
        omega
      · rintro ⟨h1, h2'⟩
        refine ⟨by simpa using (by omega : x.1 + x.2 = n), by omega⟩
    rw [hseq, Finset.sum_singleton, zmod2_mul_self]
  · rw [if_neg h2]
    have hseq : Seq = ∅ := by
      ext x
      simp only [Seq, S, Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
      intro hx heq
      have hsum : x.1 + x.2 = n := by simpa using hx
      exact h2 ⟨x.1, by omega⟩
    rw [hseq, Finset.sum_empty]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L235-L260 (via LTS Wiki)
private lemma odd_sq_mul (A B : PowerSeries (ZMod 2)) :
    (PowerSeries.mk fun n => coeff (2*n+1) (A^2*B)) =
      A * (PowerSeries.mk fun n => coeff (2*n+1) B) := by
  ext n
  rw [coeff_mk, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  rw [← Finset.sum_filter_of_ne (p := fun x : ℕ × ℕ => 2 ∣ x.1)]
  · symm
    refine Finset.sum_bij (fun x _ => (2 * x.1, 2 * x.2 + 1)) ?_ ?_ ?_ ?_
    · intro x hx
      have hsum : x.1 + x.2 = n := by simpa using hx
      exact Finset.mem_filter.mpr ⟨by simpa using (by omega : 2 * x.1 + (2 * x.2 + 1) = 2 * n + 1),
        dvd_mul_right 2 x.1⟩
    · intro x₁ _ x₂ _ h
      have h1 : 2 * x₁.1 = 2 * x₂.1 := congr_arg Prod.fst h
      have h2 : 2 * x₁.2 + 1 = 2 * x₂.2 + 1 := congr_arg Prod.snd h
      exact Prod.ext (by omega) (by omega)
    · intro y hy
      rw [Finset.mem_filter] at hy
      have hsum : y.1 + y.2 = 2 * n + 1 := by simpa using hy.1
      obtain ⟨a, ha⟩ := hy.2
      refine ⟨(a, y.2 / 2), by simpa using (by omega : a + y.2 / 2 = n), Prod.ext (by omega) (by omega)⟩
    · intro x _
      simp only [coeff_sq, dvd_mul_right, if_true, Nat.mul_div_cancel_left _ (by omega : 0 < 2),
        coeff_mk]
  · intro x _ hne
    simp only [coeff_sq] at hne
    by_contra h; simp [h] at hne

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L283-L373 (via LTS Wiki)
private lemma odd_sigma_odd_iff_isSquare {u : ℕ} (hu : Odd u) :
    Odd (ArithmeticFunction.sigma 1 u) ↔ IsSquare u := by
  have hu_pos : 0 < u := hu.pos
  rw [ArithmeticFunction.sigma_one_apply]
  have hpair : ∀ s : Finset ℕ, (∀ d ∈ s, d ∣ u ∧ u / d ∈ s ∧ u / d ≠ d) →
      Even (∑ d ∈ s, d) := by
    intro s hs
    have hsplit : s = (s.filter fun d => d < u / d) ∪ (s.filter fun d => u / d < d) := by
      ext d
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hd
        have hne := (hs d hd).2.2
        rcases lt_or_gt_of_ne hne with h | h
        · exact Or.inr ⟨hd, h⟩
        · exact Or.inl ⟨hd, h⟩
      · rintro (⟨hd, _⟩ | ⟨hd, _⟩) <;> exact hd
    have hdisj : Disjoint (s.filter fun d => d < u / d) (s.filter fun d => u / d < d) := by
      rw [Finset.disjoint_filter]; intro d _ h1 h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hbij : ∑ d ∈ s.filter (fun d => u / d < d), d =
        ∑ d ∈ s.filter (fun d => d < u / d), (u / d) := by
      symm
      refine Finset.sum_bij (fun d _ => u / d) ?_ ?_ ?_ ?_
      · intro d hd
        simp only [Finset.mem_filter] at hd ⊢
        have hmul : d * (u / d) = u := Nat.mul_div_cancel' (hs d hd.1).1
        have hq : 0 < u / d := by nlinarith
        have hinv : u / (u / d) = d := by
          calc u / (u / d) = (d * (u / d)) / (u / d) := by rw [hmul]
            _ = d := Nat.mul_div_cancel d hq
        exact ⟨(hs d hd.1).2.1, by omega⟩
      · intro d₁ hd₁ d₂ hd₂ heq
        simp only [Finset.mem_filter] at hd₁ hd₂
        have h1 : d₁ * (u / d₁) = u := Nat.mul_div_cancel' (hs d₁ hd₁.1).1
        have h2 : d₂ * (u / d₂) = u := Nat.mul_div_cancel' (hs d₂ hd₂.1).1
        rw [heq] at h1
        have hq : 0 < u / d₂ := by nlinarith
        exact Nat.eq_of_mul_eq_mul_right hq (h1.trans h2.symm)
      · intro b hb
        simp only [Finset.mem_filter] at hb
        have hmul : b * (u / b) = u := Nat.mul_div_cancel' (hs b hb.1).1
        have hq : 0 < u / b := by nlinarith
        have hinv : u / (u / b) = b := by
          calc u / (u / b) = (b * (u / b)) / (u / b) := by rw [hmul]
            _ = b := Nat.mul_div_cancel b hq
        exact ⟨u / b, Finset.mem_filter.mpr ⟨(hs b hb.1).2.1, by omega⟩, hinv⟩
      · intro _ _; rfl
    rw [hbij, ← Finset.sum_add_distrib]
    have hsum_even : ∀ t : Finset ℕ, (∀ d ∈ t, Even (d + u / d)) → Even (∑ d ∈ t, (d + u / d)) := by
      intro t ht
      induction t using Finset.induction with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.sum_insert ha]
        exact (ht a (Finset.mem_insert_self a t)).add
          (ih fun d hd => ht d (Finset.mem_insert_of_mem hd))
    refine hsum_even _ fun d hd => ?_
    simp only [Finset.mem_filter] at hd
    have hdo : Odd d := hu.of_dvd_nat (hs d hd.1).1
    have hqo : Odd (u / d) := hu.of_dvd_nat (Nat.div_dvd_of_dvd (hs d hd.1).1)
    exact hdo.add_odd hqo
  by_cases hsq : IsSquare u
  · simp only [hsq, iff_true]
    obtain ⟨r, rfl⟩ := hsq
    have hr_odd : Odd r := hu.of_dvd_nat ⟨r, rfl⟩
    have hr_mem : r ∈ (r * r).divisors := Nat.mem_divisors.mpr ⟨⟨r, rfl⟩, by positivity⟩
    rw [← Finset.add_sum_erase _ _ hr_mem]
    have hev : Even (∑ d ∈ (r * r).divisors.erase r, d) := by
      refine hpair _ fun d hd => ?_
      have hd_mem := Finset.mem_of_mem_erase hd
      have hd_ne := Finset.ne_of_mem_erase hd
      have hdvd := Nat.dvd_of_mem_divisors hd_mem
      have hmul : d * (r * r / d) = r * r := Nat.mul_div_cancel' hdvd
      have hq_mem : r * r / d ∈ (r * r).divisors :=
        Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by positivity⟩
      have hq_ne_r : r * r / d ≠ r := by
        intro hqr; rw [hqr] at hmul
        exact hd_ne (Nat.eq_of_mul_eq_mul_right hr_odd.pos hmul)
      have hq_ne_d : r * r / d ≠ d := by
        intro hqd; rw [hqd] at hmul; exact hd_ne (by nlinarith)
      exact ⟨hdvd, Finset.mem_erase.mpr ⟨hq_ne_r, hq_mem⟩, hq_ne_d⟩
    exact hr_odd.add_even hev
  · simp only [hsq, iff_false, Nat.not_odd_iff_even]
    refine hpair _ fun d hd => ?_
    have hdvd := Nat.dvd_of_mem_divisors hd
    have hmul : d * (u / d) = u := Nat.mul_div_cancel' hdvd
    have hq_mem : u / d ∈ u.divisors := Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, by omega⟩
    have hq_ne_d : u / d ≠ d := by
      intro hqd; rw [hqd] at hmul; exact hsq ⟨d, hmul.symm⟩
    exact ⟨hdvd, hq_mem, hq_ne_d⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L375-L415 (via LTS Wiki)
private lemma odd_Sigma (T : PowerSeries (ZMod 2))
    (ht : ∀ n : ℕ, coeff n T = if IsSquare (8*n+1) then 1 else 0) :
    (PowerSeries.mk fun n => coeff (2*n+1) OMA.S_oeis_a192718.Sigma) = T^4 := by
  ext n
  rw [coeff_mk, OMA.S_oeis_a192718.Sigma, coeff_mk, if_neg (by omega),
    show T^4=(T^2)^2 by ring, coeff_sq, coeff_sq, ht]
  have ho : Odd (2*n+1) := ⟨n,rfl⟩
  have h : IsSquare (2*n+1) ↔ 2 ∣ n ∧ 2 ∣ n/2 ∧ IsSquare (8*(n/2/2)+1) := by
    constructor
    · rintro ⟨r, hr⟩
      obtain ⟨j,rfl⟩ := ho.of_dvd_nat (show r ∣ 2*n+1 from ⟨r,hr⟩)
      have := Nat.even_mul_succ_self j
      obtain ⟨b,hb⟩ := this
      have hh : n=4*b := by nlinarith
      rw [show 8*(n/2/2)+1=2*n+1 by omega]
      exact ⟨by omega,by omega,⟨_,hr⟩⟩
    · rintro ⟨h₁,h₂,hs⟩
      rwa [show 2*n+1 = 8*(n/2/2)+1 by omega]
  by_cases hs : IsSquare (2*n+1)
  · have e := (odd_sigma_odd_iff_isSquare ho).mpr hs
    obtain ⟨u,v,w⟩ := h.mp hs
    rw [if_pos u, if_pos v, if_pos w]
    exact e.natCast_zmod_two
  · have e : Even (ArithmeticFunction.sigma 1 (2*n+1)) := by
      rwa [← Nat.not_odd_iff_even,odd_sigma_odd_iff_isSquare ho]
    rw [e.natCast_zmod_two]
    split_ifs <;> first | rfl | exact False.elim (hs (h.mpr ⟨by assumption,by assumption,by assumption⟩))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/69f23a8d045c7f82970a4b55df4c9b165e0e4b76/proofs/oeis-a192718.R1.H1.lean#L418-L442 (via LTS Wiki)
private theorem extract (g T : PowerSeries (ZMod 2))
    (hg : OMA.S_oeis_a192718.Sigma * g = 1)
    (ht : ∀ n : ℕ, coeff n T = if IsSquare (8*n+1) then 1 else 0) (m : ℕ) :
    coeff (8*m+7) g = coeff m (T^7*g) := by
  let S := OMA.S_oeis_a192718.Sigma
  let O := fun f : PowerSeries (ZMod 2) => PowerSeries.mk fun n => coeff (2*n+1) f
  have comm (A B : PowerSeries (ZMod 2)) : O (A^2*B) = A*O B := odd_sq_mul A B
  have eq : S^2*g=S := by rw [sq,mul_assoc,show S*g=1 from hg,mul_one]
  have first : O g = T^4*g := by
    calc O g = (S*O g)*g := by rw [mul_right_comm,show S*g=1 from hg,one_mul]
         _ = T^4*g := by rw [← comm,eq,show O S=T^4 from odd_Sigma T ht]
  have second : O (O g) = (T^3)^2*g := by
    rw [first,show T^4 = (T^2)^2 by ring,comm,first]
    ring
  have third : O (O (O g)) = T^7*g := by
    rw [second,comm,first]
    ring
  rw [← third]
  simp only [O,coeff_mk,show 2*(2*(2*m+1)+1)+1 = 8*m+7 by omega]

private theorem transfer (g T B P : PowerSeries (ZMod 2))
    (hg : OMA.S_oeis_a192718.Sigma * g = 1)
    (ht : ∀ n : ℕ, coeff n T = if IsSquare (8*n+1) then 1 else 0)
    (recurrence : OMA.S_oeis_a192718.Sigma * T = B^2)
    (partition : B*P = T^4) (m : ℕ) :
    coeff (16*m+7) g = coeff m P := by
  have nz : T ≠ 0 := by
    have e := ht 0
    rw [if_pos (show IsSquare (8*0+1 : ℕ) from ⟨1,rfl⟩)] at e
    intro h
    simp [h] at e
  have key : T^7*g=P^2 := by
    apply mul_left_cancel₀ nz
    calc T*(T^7*g) = (T^4)^2*g := by ring
         _ = B^2 * P^2 * g := by rw [← partition,mul_pow]
         _ = (OMA.S_oeis_a192718.Sigma*g)*(T*P^2) := by rw [← recurrence]; ring
         _ = T*P^2 := by rw [hg,one_mul]
  rw [show 16*m+7=8*(2*m)+7 by omega,extract g T hg ht,key,coeff_sq,
    if_pos (dvd_mul_right 2 m),Nat.mul_div_cancel_left _ (by omega)]


private lemma blocks (f : ℕ → ℝ) (N h : ℕ) :
    (∑ i ∈ range (N*h), f i) =
    ∑ i ∈ range N, ∑ j ∈ range h, f (i*h+j) := by
  induction N with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]

private lemma partial_bound (f : ℕ → ℝ) (hf : ∀ i, |f i| ≤ 1) (ε : ℝ)
    (he : 0 < ε) (N h M : ℕ) (hm : N*h ≤ M) (hr : M - N*h < h)
    (big : 2 < ε^2*h) (hs : (h:ℝ) < ε*M)
    (hv : (∑ i ∈ range N, (∑ j ∈ range h, f (i*h+j))^2) ≤ 2*N*h) :
    |∑ i ∈ range M, f i| < 2*ε*M := by
  let F := fun i : ℕ => ∑ j ∈ range h, f (i*h+j)
  have cs : (∑ i ∈ range N, F i)^2 ≤ (N:ℝ) * (∑ i ∈ range N, (F i)^2) := by
    simpa using sum_mul_sq_le_sq_mul_sq (range N) (fun _ => (1:ℝ)) F
  have full : |∑ i ∈ range (N*h), f i| ≤ ε*((N:ℝ)*h) := by
    rw [blocks]
    have b : (∑ i ∈ range N, F i)^2 ≤ (ε*((N:ℝ)*h))^2 := by
      calc _ ≤ (N:ℝ) * (2*N*h) := cs.trans (mul_le_mul_of_nonneg_left hv (by positivity))
           _ = 2*((N:ℝ)^2*h) := by ring
           _ ≤ (ε^2*h)*((N:ℝ)^2*h) := mul_le_mul_of_nonneg_right big.le (by positivity)
           _ = _ := by ring
    exact le_of_sq_le_sq (by rw [sq_abs]; exact b) (by positivity)
  have tail : |∑ i ∈ range (M-N*h), f (N*h+i)| < ε*M := by
    refine lt_of_le_of_lt (abs_sum_le_sum_abs _ _) ?_
    have le := sum_le_sum (s := range (M-N*h)) (fun i _ => hf (N*h+i))
    refine lt_of_le_of_lt le ?_
    simp only [sum_const,card_range,nsmul_eq_mul,mul_one]
    exact lt_trans (by exact_mod_cast hr : ((M-N*h : ℕ):ℝ) < h) hs
  have u : (N:ℝ)*h ≤ M := by exact_mod_cast hm
  have e : (∑ i ∈ range M, f i) = (∑ i ∈ range (N*h), f i) +
      (∑ i ∈ range (M-N*h), f (N*h+i)) := by
    rw [← sum_range_add,Nat.add_sub_of_le hm]
  rw [e]
  apply lt_of_le_of_lt (abs_add_le _ _)
  linarith [mul_le_mul_of_nonneg_left u he.le]

private lemma balanced (q : ℕ → Prop) [DecidablePred q]
    (hv : ∀ L : ℕ, ∃ h : ℕ, L < h ∧ ∀ᶠ N : ℕ in atTop,
      (∑ i ∈ range N, (∑ j ∈ range h, (if q (i*h+j) then (1:ℝ) else -1))^2)
      ≤ 2*(N:ℝ)*h) :
    Tendsto (fun M : ℕ => (Set.ncard {m : ℕ | m < M ∧ q m} : ℝ) / M)
      atTop (nhds (1/2)) := by
  let f := fun i : ℕ => if q i then (1:ℝ) else -1
  have hf (i : ℕ) : |f i| ≤ 1 := by unfold f; split <;> norm_num
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨L,hL⟩ := exists_nat_gt (2 / ε^2)
  obtain ⟨h,hh,v⟩ := hv L
  have hp : 0 < h := by omega
  have big : 2 < ε^2*h := by
    rw [mul_comm]
    exact (div_lt_iff₀ (by positivity : 0 < ε^2)).mp (lt_trans hL (by exact_mod_cast hh))
  obtain ⟨K,hK⟩ := eventually_atTop.1 v
  obtain ⟨J,hJ⟩ := exists_nat_gt (h/ε)
  filter_upwards [eventually_ge_atTop (K*h+J+1)] with M hM
  have small : (h:ℝ) < ε*M := by
    rw [mul_comm]
    exact (div_lt_iff₀ he).mp (lt_trans hJ (by exact_mod_cast (show J < M by omega)))
  have div : K ≤ M/h := (Nat.le_div_iff_mul_le hp).mpr (by omega)
  have size := Nat.div_add_mod M h
  rw [mul_comm h] at size
  have rem := Nat.mod_lt M hp
  have bound := partial_bound f hf ε he (M/h) h M (by omega) (by omega) big small (hK _ div)
  have eq : (∑ i ∈ range M, f i) =
      2 * (Set.ncard {m : ℕ | m < M ∧ q m} : ℝ) - M := by
    have e : {m : ℕ | m < M ∧ q m} = ↑((range M).filter q) := by ext; simp
    have form (i : ℕ) : f i = 2 * (if q i then (1:ℝ) else 0) - 1 := by
      unfold f
      split <;> norm_num
    simp_rw [form]
    rw [sum_sub_distrib,← mul_sum,sum_boole,e,Set.ncard_coe_finset]
    simp
  rw [eq] at bound
  have mp : (0:ℝ) < M := by exact_mod_cast (show 0 < M by omega)
  rw [Real.dist_eq]
  rw [show ∀ x : ℝ, x/M - 1/2 = (2*x-M)/(2*M) by
        intro x; field_simp,abs_div,abs_of_pos (by positivity : 0 < 2*(M:ℝ))]
  rw [div_lt_iff₀ (by positivity)]
  linarith

/-- Classical divisor recurrence on triangular numbers. Equivalently,
the logarithmic derivative of the triangular-number product in characteristic two. -/
def H1 : Prop :=
  let T : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if IsSquare (8*n+1) then 1 else 0
  let B : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if IsSquare (16*n+1) then 1 else 0
  OMA.S_oeis_a192718.Sigma * T = B^2

/-- Jacobi product specialization. B is supported on 4z²+z for z in ℤ.
P counts partitions into parts congruent to 3, 4 or 5 modulo 8. -/
def H2 : Prop :=
  let T : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if IsSquare (8*n+1) then 1 else 0
  let B : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if IsSquare (16*n+1) then 1 else 0
  let P : PowerSeries (ZMod 2) := PowerSeries.mk fun n =>
    (Nat.Partition.restricted n (fun d => 3 ≤ d%8 ∧ d%8 ≤ 5)).card
  B*P=T^4

/-- A second moment estimate at arbitrarily large block lengths.
No bound on how early it takes effect is needed. -/
def H3 : Prop :=
  let p := fun n : ℕ => (Nat.Partition.restricted n (fun d => 3 ≤ d%8 ∧ d%8 ≤ 5)).card
  ∀ L : ℕ, ∃ h : ℕ, L < h ∧ ∀ᶠ N : ℕ in atTop,
    (∑ i ∈ range N, (∑ j ∈ range h, (if Odd (p (i*h+j)) then (1:ℝ) else -1))^2)
      ≤ 2*(N:ℝ)*h

theorem main : H1 → H2 → H3 → OMA.R_oeis_a192718_R1.H2 := by
  intro h₁ h₂ h₃ g hg
  let T : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if IsSquare (8*n+1) then 1 else 0
  let B : PowerSeries (ZMod 2) := PowerSeries.mk fun n => if IsSquare (16*n+1) then 1 else 0
  let p := fun n : ℕ => (Nat.Partition.restricted n (fun d => 3 ≤ d%8 ∧ d%8 ≤ 5)).card
  let P : PowerSeries (ZMod 2) := PowerSeries.mk fun n => p n
  have e (m : ℕ) : coeff (16*m+7) g ≠ 0 ↔ Odd (p m) := by
    rw [transfer g T B P hg (fun n => coeff_mk n _) h₁ h₂ m]
    unfold P
    rw [coeff_mk,ne_eq,ZMod.natCast_eq_zero_iff,← even_iff_two_dvd,Nat.not_even_iff_odd]
  simp_rw [e]
  exact balanced (fun n => Odd (p n)) h₃

end OMA.R_oeis_a192718_R1_H2_R1
