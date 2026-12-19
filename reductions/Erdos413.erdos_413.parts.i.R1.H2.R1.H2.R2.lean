import OMAReductions.R_Erdos413_erdos_413_parts_i_R1_H2_R1

-- Reduction Erdos413.erdos_413.parts.i.R1.H2.R1.H2.R2 of step Erdos413.erdos_413.parts.i.R1.H2.R1.H2
-- Credit: @Falcury

namespace OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1_H2_R2

open Finset Filter
open scoped Nat

/-- Positive discrepancies on small squarefree moduli. -/
def H1 : Prop :=
  ∀ᶠ X : ℕ in atTop,
    let k := 10 * Nat.log 2 (Nat.log 2 X) + 1
    let m := (Nat.factorial k)^2
    let U := m*(2*X)
    let C := (Ico X (2*X)).filter fun t =>
      ∀ e ∈ Icc 1 k, Nat.Prime (m/e*t-1)
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    ∀ d ∈ Ioc k (Nat.log 2 U),
      let density (S : Finset ℕ) :=
        let q := ∏ p ∈ S, p
        let r := Nat.gcd m q
        if r ∣ d then (r : ℚ) / q else 0
      let count (S : Finset ℕ) := (C.filter fun t => (∏ p ∈ S, p) ∣ m*t-d).card
      16 * (∑ S ∈ L.filter (fun S => (∏ p ∈ S, p)^4 ≤ X), (3:ℚ)^S.card * max ((count S : ℚ) - C.card * density S) 0) ≤ 2^k * (C.card : ℚ)

/-- The upper range stops at the square root of the common block bound. -/
def H2 : Prop :=
  ∀ Y : ℕ, ∃ X : ℕ, Y ≤ X ∧
    let k := 10 * Nat.log 2 (Nat.log 2 X) + 1
    let m := (Nat.factorial k)^2
    let U := m*(2*X)
    let C := (Ico X (2*X)).filter fun t =>
      ∀ e ∈ Icc 1 k, Nat.Prime (m/e*t-1)
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    ∀ d ∈ Ioc k (Nat.log 2 U),
      let density (S : Finset ℕ) :=
        let q := ∏ p ∈ S, p
        let r := Nat.gcd m q
        if r ∣ d then (r : ℚ) / q else 0
      let count (S : Finset ℕ) := (C.filter fun t => (∏ p ∈ S, p) ∣ m*t-d).card
      16 * (∑ S ∈ L.filter (fun S => ¬ (∏ p ∈ S, p)^4 ≤ X), (3:ℚ)^S.card * max ((count S : ℚ) - C.card * density S) 0) ≤ 2^k * (C.card : ℚ)

/-- Truncate the third exponential moment at the square root without
paying a factor depending on the number of primes. -/
theorem truncate (A : Finset ℕ) (U : ℕ) (h : ∏ p ∈ A, p ≤ U) :
    3^A.card ≤ 4 * ∑ S ∈ A.powerset.filter (fun S => (∏ p ∈ S, p)^2 ≤ U), 3^S.card := by
  let L := A.powerset.filter (fun S => (∏ p ∈ S, p)^2 ≤ U)
  let c (S : Finset ℕ) := A \ S
  have inv (S : Finset ℕ) (hS : S ⊆ A) : c (c S) = S := by
    unfold c
    exact Finset.sdiff_sdiff_eq_self hS
  have sub (S : Finset ℕ) : c S ∈ A.powerset := mem_powerset.mpr sdiff_subset
  have cover : A.powerset ⊆ L ∪ L.image c := by
    intro S hS
    have sa := mem_powerset.mp hS
    by_cases small : (∏ p ∈ S, p)^2 ≤ U
    · exact mem_union_left _ (mem_filter.mpr ⟨hS,small⟩)
    have cmp : (∏ p ∈ c S, p)*(∏ p ∈ S, p) ≤ U := by
      unfold c
      rwa [prod_sdiff sa]
    have le : (∏ p ∈ c S, p) ≤ ∏ p ∈ S, p := by
      by_contra! e
      exact small (by rw [pow_two]; exact (Nat.mul_le_mul_right _ e.le).trans cmp)
    exact mem_union_right _ (mem_image.mpr ⟨c S,mem_filter.mpr ⟨sub _,by
      rw [pow_two]; exact (Nat.mul_le_mul_left _ le).trans cmp⟩,inv _ sa⟩)
  have size : 2^A.card ≤ 2*L.card := by
    rw [← card_powerset,two_mul]
    exact (card_le_card cover).trans ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  have inL (S : Finset ℕ) (hS : S ∈ L) := mem_powerset.mp (mem_filter.mp hS).1
  have inj : Set.InjOn c ↑L := by
    intro S hS T hT e
    simpa only [inv S (inL S hS),inv T (inL T hT)] using congrArg c e
  have cost : ∑ S ∈ L, 3^(c S).card ≤ 4^A.card := by
    calc
      _ = ∑ T ∈ L.image c, 3^T.card := (sum_image inj).symm
      _ ≤ ∑ T ∈ A.powerset, 3^T.card := by
        apply sum_le_sum_of_subset
        exact image_subset_iff.mpr fun S _ => sub S
      _ = _ := by
        simpa using (prod_one_add (f := fun _ : ℕ => (3 : ℕ)) A).symm
  have cs : (∑ _S ∈ L, 3^A.card)^2 ≤ (∑ S ∈ L, 3^S.card) *
      (∑ S ∈ L, 3^A.card * 3^(c S).card) := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (fun _ _ => Nat.zero_le _) (fun _ _ => Nat.zero_le _)
    intro S hS
    rw [mul_left_comm,← pow_add,show S.card+(c S).card = A.card by
      rw [add_comm]; exact card_sdiff_add_card_eq_card (inL S hS),pow_two]
  rw [sum_const,smul_eq_mul,← mul_sum] at cs
  let T := ∑ S ∈ L, 3^S.card
  have b : (L.card * 3^A.card)^2 ≤ T * (3^A.card * 4^A.card) :=
    cs.trans (Nat.mul_le_mul_left T (Nat.mul_le_mul_left _ cost))
  have low := Nat.pow_le_pow_left (Nat.mul_le_mul_right (3^A.card) size) 2
  rw [mul_pow,← pow_mul,mul_comm A.card 2,pow_mul] at low
  change 4^A.card * (3^A.card)^2 ≤ _ at low
  change 3^A.card ≤ 4*T
  apply le_of_mul_le_mul_right _ (show 0 < 3^A.card * 4^A.card by positivity)
  nlinarith only [low,b]

theorem rankin (n r : ℕ) : n.choose r * 2^r ≤ 3^n := by
  by_cases h : r ≤ n
  · have s := single_le_sum (f := fun k => 2^k * 1^(n-k) * n.choose k)
      (fun _ _ => Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_of_le h))
    have bin := add_pow (2:ℕ) 1 n
    simp only [Nat.cast_id, Nat.succ_eq_add_one] at bin s
    rw [← bin] at s
    simpa [mul_comm] using s
  · simp [Nat.choose_eq_zero_of_lt (by omega : n < r)]

theorem geometric (k N M : ℕ) (f : ℕ → ℕ)
    (h : ∀ d ∈ Ioc k N, 2^(d+1) * f d ≤ M) :
    2^(k+1) * ∑ d ∈ Ioc k N, f d ≤ M := by
  generalize e : N-k = r
  induction r using Nat.strong_induction_on generalizing k with
  | h r ih =>
    by_cases small : N ≤ k
    · simp [Ioc_eq_empty_of_le small]
    have tail := ih (N-(k+1)) (by omega) (k+1) (fun d hd =>
      h d (mem_Ioc.mpr ⟨by have := (mem_Ioc.mp hd).1; omega, (mem_Ioc.mp hd).2⟩)) rfl
    have head := h (k+1) (mem_Ioc.mpr ⟨by omega,by omega⟩)
    rw [pow_succ 2 (k+1)] at tail head
    have split : Ioc k N = insert (k+1) (Ioc (k+1) N) := by
      ext d; simp only [mem_insert,mem_Ioc]; omega
    rw [split,sum_insert (by simp)]
    nlinarith only [tail,head]

theorem budget (L : Finset (Finset ℕ)) (k c : ℕ) (rho : Finset ℕ → ℚ)
    (cnt : Finset ℕ → ℕ)
    (a : 8 * (∑ S ∈ L, (3:ℚ)^S.card * rho S) ≤ 2^k)
    (b : 8 * (∑ S ∈ L, (3:ℚ)^S.card * max ((cnt S : ℚ) - c*rho S) 0) ≤ 2^k * (c:ℚ)) :
    4 * (∑ S ∈ L, 3^S.card * cnt S) ≤ 2^k * c := by
  have cmp : (∑ S ∈ L, (3:ℚ)^S.card * cnt S) ≤
      (∑ S ∈ L, (3:ℚ)^S.card * rho S)*c +
      (∑ S ∈ L, (3:ℚ)^S.card * max ((cnt S : ℚ) - c*rho S) 0) := by
    rw [sum_mul,← sum_add_distrib]
    apply sum_le_sum
    intro S _
    have h := le_max_left ((cnt S : ℚ) - c*rho S) 0
    nlinarith only [mul_le_mul_of_nonneg_left h (show (0:ℚ) ≤ 3^S.card by positivity)]
  have out : 4 * (∑ S ∈ L, (3:ℚ)^S.card * cnt S) ≤ 2^k * (c:ℚ) := by
    linarith only [mul_le_mul_of_nonneg_right a (Nat.cast_nonneg (α := ℚ) c),b,cmp]
  exact_mod_cast out

theorem pointwise (n d U : ℕ) (hn : n ≤ U) (hu : 1 ≤ U) :
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    n.primeFactors.card.choose (d+1) * 2^(d+1) ≤
      4 * ∑ S ∈ L, if (∏ p ∈ S, p) ∣ n then 3^S.card else 0 := by
  intro P L
  have cost : ∏ p ∈ n.primeFactors, p ≤ U := by
    by_cases hz : n = 0
    · simpa [hz] using hu
    exact (Nat.le_of_dvd (by omega : 0 < n) (Nat.prod_primeFactors_dvd n)).trans hn
  have sub : n.primeFactors ⊆ P := by
    intro p hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have := Nat.le_of_mem_primeFactors hp; omega),
      Nat.prime_of_mem_primeFactors hp⟩
  apply (rankin _ _).trans ((truncate _ _ cost).trans (Nat.mul_le_mul_left 4 ?_))
  rw [← sum_filter]
  apply sum_le_sum_of_subset
  intro S hs
  obtain ⟨hS,small⟩ := mem_filter.mp hs
  have h := mem_powerset.mp hS
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (h.trans sub),small⟩,
    (prod_dvd_prod_of_subset _ _ id h).trans (Nat.prod_primeFactors_dvd _)⟩

theorem offset (m d k U : ℕ) (C : Finset ℕ) (hu : 1 ≤ U) (fit : ∀ t ∈ C, m*t ≤ U) :
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    let count (S : Finset ℕ) := (C.filter fun t => (∏ p ∈ S, p) ∣ m*t-d).card
    4 * (∑ S ∈ L, 3^S.card * count S) ≤ 2^k * C.card →
    2^(d+1) * (∑ t ∈ C, (m*t-d).primeFactors.card.choose (d+1)) ≤ 2^k * C.card := by
  intro P L count b
  apply le_trans _ b
  rw [mul_comm (2^_),sum_mul]
  apply le_trans (sum_le_sum (s := C) fun t ht => pointwise (m*t-d) d U
    ((Nat.sub_le _ _).trans (fit t ht)) hu)
  rw [← mul_sum,sum_comm]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro S _
  rw [← sum_filter,sum_const,smul_eq_mul,mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a2bde032207a97bfc0bab23b713b3a253ab54da7/proofs/mo-405241.lean#L4271-L4305 (via LTS Wiki)
lemma harmonic_le_log2 (q : ℕ) :
    ∑ j ∈ Finset.Icc 1 q, (1 / (j : ℚ)) ≤ 1 + (Nat.log 2 q : ℚ) := by
  rcases eq_or_ne q 0 with rfl | hq0
  · simp
  set L := Nat.log 2 q
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun j : ℕ => Nat.log 2 j) (t := Finset.range (L + 1))
    (fun j hj => by
      rw [Finset.mem_Icc] at hj
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hj.2)))]
  calc ∑ i ∈ Finset.range (L + 1),
        ∑ j ∈ (Finset.Icc 1 q).filter (fun j => Nat.log 2 j = i), (1 / (j : ℚ))
      ≤ ∑ i ∈ Finset.range (L + 1), (1 : ℚ) := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        have hfib_sub : (Finset.Icc 1 q).filter (fun j => Nat.log 2 j = i) ⊆
            Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1)) := by
          intro j hj
          rw [Finset.mem_filter, Finset.mem_Icc] at hj
          rw [Finset.mem_Ico, ← hj.2]
          exact ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) j⟩
        calc ∑ j ∈ (Finset.Icc 1 q).filter (fun j => Nat.log 2 j = i), (1 / (j : ℚ))
            ≤ ∑ j ∈ Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / (j : ℚ)) :=
              Finset.sum_le_sum_of_subset_of_nonneg hfib_sub (fun _ _ _ => by positivity)
          _ ≤ ∑ _j ∈ Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1)), (1 / ((2 ^ i : ℕ) : ℚ)) := by
              refine Finset.sum_le_sum (fun j hj => ?_)
              rw [Finset.mem_Ico] at hj
              exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hj.1)
          _ = ((Finset.Ico (2 ^ i : ℕ) (2 ^ (i + 1))).card : ℚ) * (1 / ((2 ^ i : ℕ) : ℚ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ = ((2 ^ (i + 1) - 2 ^ i : ℕ) : ℚ) * (1 / ((2 ^ i : ℕ) : ℚ)) := by rw [Nat.card_Ico]
          _ = 1 := by
              have : 2 ^ (i + 1) - 2 ^ i = 2 ^ i := by rw [pow_succ]; omega
              rw [this]
              have h2i_ne : ((2 ^ i : ℕ) : ℚ) ≠ 0 := by positivity
              field_simp [h2i_ne]
    _ = 1 + (L : ℚ) := by simp [add_comm]

/-- Split a coloured prime set into the new colour and all older colours.
Dropping the disjointness and joint size conditions gives the product bound. -/
theorem colors (L : Finset (Finset ℕ)) (down : ∀ S ∈ L, ∀ T ⊆ S, T ∈ L)
    (a : ℚ) (ha : 0 ≤ a) :
    let w (S : Finset ℕ) := 1 / ((∏ p ∈ S, p : ℕ) : ℚ)
    (∑ S ∈ L, (1+a)^S.card * w S) ≤ (∑ S ∈ L, a^S.card * w S) * ∑ S ∈ L, w S := by
  intro w
  let D := L.sigma (fun S => S.powerset)
  let f (z : Σ _ : Finset ℕ, Finset ℕ) := (z.2,z.1 \ z.2)
  let v (p : Finset ℕ × Finset ℕ) := a^p.1.card * w p.1 * w p.2
  have inv (z : Σ _ : Finset ℕ, Finset ℕ) (hz : z ∈ D) :
      (f z).1 ∪ (f z).2 = z.1 := union_sdiff_of_subset (mem_powerset.mp (mem_sigma.mp hz).2)
  have inj : Set.InjOn f ↑D := by
    rintro ⟨S,T⟩ h ⟨U,V⟩ k e
    have fst := (inv _ h).symm.trans ((congrArg (fun p : Finset ℕ × Finset ℕ => p.1 ∪ p.2) e).trans (inv _ k))
    have snd : T = V := congrArg Prod.fst e
    change S = U at fst
    rw [fst,snd]
  have sub : D.image f ⊆ L ×ˢ L := by
    apply image_subset_iff.mpr
    intro z hz
    obtain ⟨h,k⟩ := mem_sigma.mp hz
    exact mem_product.mpr ⟨down _ h _ (mem_powerset.mp k),down _ h _ sdiff_subset⟩
  calc
    _ = ∑ z ∈ D.image f, v z := by
      rw [sum_image inj]
      unfold D
      rw [sum_sigma]
      apply sum_congr rfl
      intro S h
      rw [show (1+a)^S.card = ∑ T ∈ S.powerset, a^T.card by
        simpa using prod_one_add (f := fun _ : ℕ => a) S, sum_mul]
      apply sum_congr rfl
      intro T hT
      have prod : (∏ p ∈ S, p) = (∏ p ∈ T, p) * ∏ p ∈ S \ T, p := by
        rw [mul_comm,prod_sdiff (mem_powerset.mp hT)]
      change a^T.card * w S = a^T.card * w T * w (S \ T)
      unfold w
      rw [prod,Nat.cast_mul,one_div,one_div,one_div,mul_inv, mul_assoc]
    _ ≤ ∑ z ∈ L ×ˢ L, v z := sum_le_sum_of_subset_of_nonneg sub (by
      intros; unfold v w; positivity)
    _ = _ := by rw [sum_product,sum_mul]; simp only [v,mul_sum]

theorem cube (U : ℕ) :
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    (∑ S ∈ L, (3:ℚ)^S.card * (1 / ((∏ p ∈ S, p : ℕ) : ℚ))) ≤ (1+(Nat.log 2 U:ℚ))^3 := by
  intro P L
  let q (S : Finset ℕ) := ∏ p ∈ S, p
  let w (S : Finset ℕ) := 1 / (q S : ℚ)
  have pr (S : Finset ℕ) (hS : S ∈ L) : ∀ p ∈ S, Nat.Prime p := fun p hp =>
    (mem_filter.mp (mem_powerset.mp (mem_filter.mp hS).1 hp)).2
  have pos (S : Finset ℕ) (hS : S ∈ L) : 0 < q S :=
    prod_pos fun p hp => (pr S hS p hp).pos
  have down : ∀ S ∈ L, ∀ T ⊆ S, T ∈ L := by
    intro S hS T hT
    have le : q T ≤ q S := Nat.le_of_dvd (pos S hS) (prod_dvd_prod_of_subset _ _ id hT)
    exact mem_filter.mpr ⟨mem_powerset.mpr (hT.trans (mem_powerset.mp (mem_filter.mp hS).1)),
      (Nat.pow_le_pow_left le 2).trans (mem_filter.mp hS).2⟩
  have inj : Set.InjOn q ↑L := by
    intro S hS T hT e
    exact (Nat.primeFactors_prod (pr _ hS)).symm.trans
      ((congrArg Nat.primeFactors e).trans (Nat.primeFactors_prod (pr _ hT)))
  have sub : L.image q ⊆ Icc 1 U := by
    apply image_subset_iff.mpr
    intro S h
    exact mem_Icc.mpr ⟨pos _ h,(Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _).trans (mem_filter.mp h).2⟩
  let H := ∑ S ∈ L, w S
  have bound : H ≤ (1+(Nat.log 2 U:ℚ)) := by
    apply le_trans _ (harmonic_le_log2 U)
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg sub (by intros; positivity))
    rw [sum_image inj]
  have h2 : (∑ S ∈ L, (2:ℚ)^S.card * w S) ≤ H*H := by
    simpa [H,w,q,show (1:ℚ)+1 = 2 by norm_num] using colors L down 1 (by norm_num)
  have h0 : 0 ≤ H := sum_nonneg fun S _ => by unfold w; positivity
  calc
    _ ≤ (∑ S ∈ L, (2:ℚ)^S.card * w S)*H := by
      simpa [H,w,q,show (1:ℚ)+2 = 3 by norm_num] using colors L down 2 (by norm_num)
    _ ≤ H*H*H := mul_le_mul_of_nonneg_right h2 h0
    _ = H^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ h0 bound 3

theorem average (m d U : ℕ) (hd : d ≤ Nat.log 2 U) :
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    let density (S : Finset ℕ) :=
      let q := ∏ p ∈ S, p
      let r := Nat.gcd m q
      if r ∣ d then (r : ℚ) / q else 0
    0 < d → (∑ S ∈ L, (3:ℚ)^S.card * density S) ≤ (1+(Nat.log 2 U:ℚ))^4 := by
  intro P L density pos
  let H := 1 + (Nat.log 2 U:ℚ)
  calc
    _ ≤ (∑ S ∈ L, (3:ℚ)^S.card * (1 / ((∏ p ∈ S, p : ℕ) : ℚ))) * H := by
      rw [sum_mul]
      apply sum_le_sum
      intro S _
      rw [mul_assoc]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      unfold density
      dsimp only
      split
      next h =>
        rw [div_mul_eq_mul_div,one_mul]
        apply div_le_div_of_nonneg_right _ (by positivity)
        exact (Nat.cast_le.mpr ((Nat.le_of_dvd pos h).trans hd)).trans (by unfold H; linarith)
      · unfold H
        positivity
    _ ≤ H^3 * H := mul_le_mul_of_nonneg_right (cube U) (by unfold H; positivity)
    _ = _ := (pow_succ H 3).symm

theorem size_bound {X : ℕ} (big : 20 ≤ Nat.log 2 (Nat.log 2 X)) :
    let k := 10 * Nat.log 2 (Nat.log 2 X) + 1
    let U := (Nat.factorial k)^2 * (2*X)
    8 * (1 + Nat.log 2 U)^4 ≤ 2^k := by
  intro k U
  let L := Nat.log 2 X
  let j := Nat.log 2 L
  change 20 ≤ j at big
  have major (i : ℕ) (h : 20 ≤ i) : 2*(10*i+1)^2+1 ≤ 2^i := by
    induction i, h using Nat.le_induction with
    | base => decide
    | succ i hi ih =>
      rw [pow_succ 2 i]
      nlinarith [Nat.mul_le_mul_right i hi]
  have cut : 2*k^2+1 ≤ L := by
    have lj : j ≤ L := Nat.log_le_self _ _
    exact (major j big).trans (Nat.pow_log_le_self 2 (by omega))
  have fac : k.factorial ≤ 2^(k*k) := by
    rw [pow_mul]
    exact (Nat.factorial_le_pow k).trans (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := k)).le k)
  have size : U ≤ 2^(2*(L+1)) := by
    calc
      _ ≤ (2^(k*k))^2 * (2 * 2^(L+1)) :=
        Nat.mul_le_mul (Nat.pow_le_pow_left fac 2)
          (Nat.mul_le_mul_left 2 (Nat.lt_pow_succ_log_self (by decide : 1 < 2) X).le)
      _ = 2^(k*k*2 + (L+1+1)) := by rw [← pow_mul,mul_comm 2 (2^_),← pow_succ,← pow_add]
      _ ≤ _ := pow_le_pow_right₀ (by decide) (by nlinarith)
  have h : Nat.log 2 U ≤ 2*(L+1) := by
    simpa [Nat.log_pow (by decide : 1 < 2)] using Nat.log_mono_right (b := 2) size
  have l : L < 2^(j+1) := Nat.lt_pow_succ_log_self (by decide) _
  have small : 1 + Nat.log 2 U ≤ 2^(j+3) := by
    rw [show j+3 = j+1+2 by omega,pow_add _ (j+1)]
    omega
  calc
    _ ≤ 8 * (2^(j+3))^4 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left small 4)
    _ = 2^(3+(j+3)*4) := by rw [pow_add 2 3, pow_mul 2 (j+3),show (2:ℕ)^3 = 8 by decide]
    _ ≤ _ := pow_le_pow_right₀ (by decide) (by change 3+(j+3)*4 ≤ 10*j+1; omega)

theorem main : H1 → H2 → OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1.H2 := by
  intro short long Y
  obtain ⟨N,hN⟩ := eventually_atTop.mp short
  have high (j : ℕ) : ∃ T : ℕ, ∀ X ≥ T, j ≤ Nat.log 2 (Nat.log 2 X) :=
    ⟨2^(2^j),fun X h => Nat.le_log_of_pow_le (by decide)
      (Nat.le_log_of_pow_le (by decide) h)⟩
  obtain ⟨T,ht⟩ := high 20
  obtain ⟨X,hX,err⟩ := long (max T (max 1 (max N Y)))
  have big := ht X ((le_max_left _ _).trans hX)
  have hx := (le_max_right _ _).trans hX
  clear hX
  have base := hN X (by omega)
  refine ⟨X,by omega,?_⟩
  let k := 10 * Nat.log 2 (Nat.log 2 X) + 1
  let m := (Nat.factorial k)^2
  let U := m*(2*X)
  let C := (Ico X (2*X)).filter fun t =>
    ∀ e ∈ Icc 1 k, Nat.Prime (m/e*t-1)
  let f (d : ℕ) := ∑ t ∈ C, (m*t-d).primeFactors.card.choose (d+1)
  have hu : 1 ≤ U := by
    have xpos : 0 < X := by omega
    have fac := Nat.factorial_pos k
    unfold U m
    exact Nat.succ_le_of_lt (by positivity)
  have fit (t : ℕ) (ht : t ∈ C) : m*t ≤ U :=
    Nat.mul_le_mul_left m (mem_Ico.mp (mem_filter.mp ht).1).2.le
  have one (d : ℕ) (hd : d ∈ Ioc k (Nat.log 2 U)) :
      2^(d+1) * f d ≤ 2^k*C.card := by
    let P := (range (U+1)).filter Nat.Prime
    let L := P.powerset.filter fun S => (∏ p ∈ S, p)^2 ≤ U
    let rho (S : Finset ℕ) :=
      let q := ∏ p ∈ S, p
      let r := Nat.gcd m q
      if r ∣ d then (r : ℚ) / q else 0
    let cnt (S : Finset ℕ) := (C.filter fun t => (∏ p ∈ S, p) ∣ m*t-d).card
    let v (S : Finset ℕ) := (3:ℚ)^S.card * max ((cnt S : ℚ) - C.card*rho S) 0
    let p (S : Finset ℕ) := (∏ i ∈ S, i)^4 ≤ X
    have a : 16 * (∑ S ∈ L.filter p, v S) ≤ 2^k * (C.card : ℚ) := base d hd
    have b : 16 * (∑ S ∈ L.filter (fun S => ¬ p S), v S) ≤ 2^k * (C.card : ℚ) := err d hd
    have comb : 8 * (∑ S ∈ L, v S) ≤ 2^k * (C.card : ℚ) := by
      rw [← sum_filter_add_sum_filter_not L p v]
      linarith only [a,b]
    apply offset m d k U C hu fit
    refine budget L k C.card rho cnt ?_ comb
    have j : 0 < d := by have := (mem_Ioc.mp hd).1; omega
    apply le_trans (mul_le_mul_of_nonneg_left (average m d U (mem_Ioc.mp hd).2 j) (by norm_num : (0:ℚ) ≤ 8))
    have z : 8 * (1 + Nat.log 2 U)^4 ≤ 2^k := size_bound big
    exact_mod_cast z
  have tot := geometric k (Nat.log 2 U) (2^k*C.card) f one
  rw [pow_succ,mul_assoc] at tot
  have bound := le_of_mul_le_mul_left tot (show 0 < (2:ℕ)^k by positivity)
  change 2 * (∑ t ∈ C, ∑ d ∈ Ioc k (Nat.log 2 (m*t)),
    (m*t-d).primeFactors.card.choose (d+1)) ≤ C.card
  apply le_trans _ bound
  unfold f
  rw [sum_comm (s := Ioc k (Nat.log 2 U))]
  apply Nat.mul_le_mul_left
  apply sum_le_sum
  intro t ht
  apply sum_le_sum_of_subset
  exact Ioc_subset_Ioc_right (Nat.log_monotone (fit t ht))

end OMA.R_Erdos413_erdos_413_parts_i_R1_H2_R1_H2_R2
