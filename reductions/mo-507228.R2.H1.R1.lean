import OMAReductions.R_mo_507228_R2
import Mathlib

/-!
MathOverflow 507228, LCM questions. Credit: @Falcury.

Put s = k - π(k). With the maximal prime powers of k! in π(k) positions,
the other s positions can realize every sum from s through k!/π(k)!.
Use the units digit in radix k and scale the remaining positions by k,
then decrease the radix by one. This substantially extends the binary
interval in the earlier reduction R1.

For the unbounded tail we give a finite cyclic covering criterion.
It suffices to cover residues with bounded weights and bounded starts.
The offset bound ensures that a modular representation lifts even at
the bottom of the tail. For example, one can test degrees 8, 9 and 10
with (B,D) = (720,2520), (5040,5040) and (5040,15120).
These particular covers were checked externally, not by this file.
The two remaining hypotheses separate the short cases from the covers.
-/

namespace OMA.R_mo_507228_R2_H1_R1
open Finset OMA.S_mo_507228
open scoped BigOperators

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/mo-507228.R1.lean#L42-L115 (via LTS Wiki)
private lemma sum_cost_le_product {ι : Type*} (s : Finset ι) (f : ι → ℕ)
    (hf : ∀ i ∈ s, 0 < f i) : (∑ i ∈ s, (f i - 1)) + 1 ≤ ∏ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have h := ih (fun i hi => hf i (mem_insert_of_mem hi))
    have hpos := hf a (mem_insert_self _ _)
    rw [sum_insert ha, prod_insert ha]
    obtain ⟨u, hu⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    rw [hu]
    simp only [Nat.succ_sub_one]
    rw [Nat.succ_mul]
    have hmul := Nat.mul_le_mul_left u (show 1 ≤ ∏ i ∈ s, f i by omega)
    simp only [Nat.mul_one] at hmul
    omega

private lemma single_cost (s : Finset ℕ) (x : ℕ)
    (hx : 0 < x) (hp : ∀ p ∈ s, Nat.Prime p) :
    (∑ p ∈ s, (p ^ x.factorization p - 1)) + 1 ≤ x := by
  classical
  apply (sum_cost_le_product s _ (fun p h => pow_pos (hp p h).pos _)).trans
  let t := s ∪ x.primeFactors
  have sub : x.primeFactors ⊆ t := subset_union_right
  have hprod : ∏ p ∈ t, p ^ x.factorization p = x := by
    calc
      _ = ∏ p ∈ x.primeFactors, p ^ x.factorization p := by
        apply (Finset.prod_subset sub _).symm
        intro p _ hout
        have hz : x.factorization p = 0 := Finsupp.notMem_support_iff.mp hout
        simp [hz]
      _ = x := (Nat.prod_primeFactors_pow_factorization hx.ne').symm
  apply Nat.le_of_dvd hx
  exact (Finset.prod_dvd_prod_of_subset s t (fun p => p ^ x.factorization p) subset_union_left).trans hprod.dvd

private lemma prime_cost_lcm {ι : Type*} (s : Finset ι) (x : ι → ℕ)
    (hx : ∀ i, 0 < x i) (p : ℕ) :
    p ^ (s.lcm x).factorization p - 1 ≤ ∑ i ∈ s, (p ^ (x i).factorization p - 1) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, lcm_insert]
    change p ^ ((x i).lcm (s.lcm x)).factorization p - 1 ≤ _
    rw [Nat.factorization_lcm (hx i).ne' (Finset.lcm_ne_zero_iff.mpr (fun j _ => (hx j).ne'))]
    simp only [Finsupp.sup_apply]
    rcases le_total ((x i).factorization p) ((s.lcm x).factorization p) with h | h
    · rw [sup_eq_right.mpr h]
      omega
    · rw [sup_eq_left.mpr h]
      omega

/-- Any feasible sum has to pay for every prime-power factor of k!. -/
theorem lower_bound {k n : ℕ} (h : sumWithLcm k n) :
    k + ∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1) ≤ n := by
  classical
  obtain ⟨r, hr, x, hx, hsum, heq⟩ := h
  have dvdL : k.factorial ∣ univ.lcm x := by
    rw [heq, Fin.prod_univ_eq_prod_range (fun i => r + i), ← Nat.ascFactorial_eq_prod_range]
    exact r.factorial_dvd_ascFactorial k
  have hnz : univ.lcm x ≠ 0 := lcm_ne_zero_iff.mpr (fun i _ => (hx i).ne')
  have h1 : (∑ p ∈ k.factorial.primeFactors, (p ^ k.factorial.factorization p - 1)) ≤
      ∑ i, ∑ p ∈ k.factorial.primeFactors, (p ^ (x i).factorization p - 1) := by
    rw [sum_comm]
    apply sum_le_sum
    intro p hp
    have hpow := Nat.pow_le_pow_right (Nat.prime_of_mem_primeFactors hp).pos
      ((Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mpr dvdL p)
    exact (Nat.sub_le_sub_right hpow 1).trans (prime_cost_lcm univ x hx p)
  have h2 := Finset.sum_le_sum (s := (univ : Finset (Fin k))) (fun i _ =>
    single_cost k.factorial.primeFactors (x i) (hx i) (fun _ h => Nat.prime_of_mem_primeFactors h))
  rw [sum_add_distrib, hsum] at h2
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h2
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/mo-507228.R1.lean#L144-L185 (via LTS Wiki)
private lemma primes_fit (k : ℕ) : k.factorial.primeFactors.card ≤ k := by
  have sub : k.factorial.primeFactors ⊆ Icc 1 k := by
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    exact mem_Icc.mpr ⟨pp.one_le, pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
  simpa [Nat.card_Icc] using card_le_card sub

/-- A construction with k! as the common multiple. Each unused slot may hold any divisor of k!. -/
private lemma assemble (k : ℕ) (u : Fin (k - k.factorial.primeFactors.card) → ℕ)
    (hu : ∀ i, u i ∣ k.factorial) :
    sumWithLcm k ((∑ p ∈ k.factorial.primeFactors, p ^ k.factorial.factorization p) + ∑ i, u i) := by
  classical
  let P := k.factorial.primeFactors
  let I := (↥P) ⊕ Fin (k-P.card)
  let f : I → ℕ := Sum.elim (fun p : ↥P => (p : ℕ) ^ k.factorial.factorization p) u
  have cardI : Fintype.card I = k := by
    simp [I, P, Nat.add_sub_of_le (primes_fit k)]
  let e : Fin k ≃ I := Fintype.equivOfCardEq (by simpa using cardI.symm)
  have hf : ∀ i, f i ∣ k.factorial := by
    intro i
    cases i with
    | inl p => exact Nat.ordProj_dvd _ _
    | inr j => exact hu j
  refine ⟨1, by decide, fun i => f (e i), fun i => Nat.pos_of_dvd_of_pos (hf _) k.factorial_pos, ?_, ?_⟩
  · change (∑ i, f (e i)) = _
    rw [e.sum_comp]
    change (∑ i : (↥P ⊕ Fin (k-P.card)), f i) = _
    rw [Fintype.sum_sum_type]
    simp [f, P]
  · rw [Fin.prod_univ_eq_prod_range (fun i => 1+i), ← Nat.ascFactorial_eq_prod_range, Nat.one_ascFactorial]
    apply Nat.dvd_antisymm (Finset.lcm_dvd (fun i _ => hf (e i)))
    have hnz : (univ.lcm (fun i => f (e i))) ≠ 0 := Finset.lcm_ne_zero_iff.mpr
      (fun i _ => (Nat.pos_of_dvd_of_pos (hf (e i)) k.factorial_pos).ne')
    apply (Nat.factorization_le_iff_dvd k.factorial_ne_zero hnz).mp
    intro p
    by_cases hp : p ∈ P
    · apply ((Nat.prime_of_mem_primeFactors hp).pow_dvd_iff_le_factorization hnz).mp
      let j : I := Sum.inl ⟨p,hp⟩
      have hd := Finset.dvd_lcm (s := (univ : Finset (Fin k))) (f := fun i => f (e i)) (mem_univ (e.symm j))
      simpa [j,f] using hd
    · have hz : k.factorial.factorization p = 0 := Finsupp.notMem_support_iff.mp hp
      simp [hz]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/reductions/mo-507228.R1.lean#L238-L318 (via LTS Wiki)
private lemma odd_le_three_pow (m : ℕ) : 2*m+1 ≤ 3^m := by
  induction m with
  | zero => decide
  | succ m ih =>
    rw [pow_succ]
    omega

private lemma odd_prime_power_bound {p k : ℕ} (pp : p.Prime) (h : p ≠ 2) :
    p ^ k.factorial.factorization p ≤ 3^(k/2) := by
  obtain ⟨u, hu⟩ := pp.odd_of_ne_two h
  let e := k.factorial.factorization p
  have hval := Nat.sub_one_mul_factorization_factorial (n := k) pp
  have h₀ : (p-1)*e ≤ k := by dsimp [e]; omega
  have h₁ : p-1 = 2*u := by omega
  rw [h₁, Nat.mul_assoc] at h₀
  calc
    p ^ e ≤ (3^u)^e := Nat.pow_le_pow_left (by have := odd_le_three_pow u; omega) _
    _ = 3^(u*e) := (pow_mul _ _ _).symm
    _ ≤ 3^(k/2) := Nat.pow_le_pow_right (by decide) (by omega)

private lemma exponential_bound (m : ℕ) (hm : 20 ≤ m) :
    (2*m+4)*3^m ≤ 2^(2*m-1) := by
  induction m, hm using Nat.le_induction with
  | base => decide +kernel
  | succ m hm ih =>
    have ht : 2*(m+1)-1 = (2*m-1)+2 := by omega
    rw [pow_succ (3:ℕ), ht, pow_add]
    have hc : (2*(m+1)+4)*3 ≤ 4*(2*m+4) := by omega
    calc
      _ = ((2*(m+1)+4)*3)*3^m := by ring
      _ ≤ (4*(2*m+4))*3^m := Nat.mul_le_mul_right _ hc
      _ = 4*((2*m+4)*3^m) := by ring
      _ ≤ 4*2^(2*m-1) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-- The least feasible sum never exceeds the proposed exponential threshold. -/
theorem minimum_le_threshold (k : ℕ) (hk : 2 < k) :
    k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1) ≤ 2^k-2 := by
  classical
  by_cases hsmall : k < 40
  · have table : ∀ j : Fin 40, 2 < j.val →
        j.val + ∑ p ∈ j.val.factorial.primeFactors, (p^j.val.factorial.factorization p-1) ≤ 2^j.val-2 := by
      decide +kernel
    exact table ⟨k,hsmall⟩ hk
  let m := k/2
  have hm : 20 ≤ m := by dsimp [m]; omega
  have hkm : 2*m ≤ k ∧ k ≤ 2*m+1 := by dsimp [m]; omega
  have binpos : 0 < ((2:ℕ).digits k).sum := by
    have hn : k ≠ 0 := by omega
    have hn' : (2:ℕ).digits k ≠ [] := Nat.digits_ne_nil_iff_ne_zero.mpr hn
    exact (Nat.pos_of_ne_zero (Nat.getLast_digit_ne_zero 2 hn)).trans_le
      (List.le_sum_of_mem (List.getLast_mem (l := (2:ℕ).digits k) (h := hn')))
  have twoExp := Nat.sub_one_mul_factorization_factorial (n := k) Nat.prime_two
  simp only [Nat.reduceSub, one_mul] at twoExp
  have twoBound := Nat.pow_le_pow_right (by decide : 0 < (2:ℕ))
    (show k.factorial.factorization 2 ≤ k-1 by omega)
  have inP : 2 ∈ k.factorial.primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two,Nat.prime_two.dvd_factorial.mpr (by omega),k.factorial_ne_zero⟩
  let S := k.factorial.primeFactors.erase 2
  have oddSum : (∑ p ∈ S, (p^k.factorial.factorization p-1)) ≤ k * 3^m := by
    calc
      _ ≤ ∑ _p ∈ S, 3^m := by
        apply sum_le_sum
        intro p hp
        have h := odd_prime_power_bound (k := k) (Nat.prime_of_mem_primeFactors (mem_of_mem_erase hp))
          (ne_of_mem_erase hp)
        dsimp only [m]
        omega
      _ = S.card * 3^m := by simp
      _ ≤ _ := Nat.mul_le_mul_right _ ((show S.card ≤ k.factorial.primeFactors.card from card_erase_le).trans (primes_fit k))
  have full := add_sum_erase k.factorial.primeFactors (fun p => p^k.factorial.factorization p-1) inP
  change _ + (∑ p ∈ S, (p^k.factorial.factorization p-1)) = _ at full
  have hm3 := odd_le_three_pow m
  have h₀ : k + 2 ≤ 2*3^m := by omega
  have h₁ := Nat.mul_le_mul_right (3^m) (show k ≤ 2*m+2 by omega)
  have h₂ : k+k*3^m+2 ≤ (2*m+4)*3^m := by nlinarith only [h₀,h₁]
  have h₃ := (h₂.trans (exponential_bound m hm)).trans
    (Nat.pow_le_pow_right (by decide : 0 < (2:ℕ)) (show 2*m-1 ≤ k-1 by omega))
  have endpow : (2:ℕ)^k = 2^(k-1)*2 := by
    conv_lhs => rw [show k=k-1+1 by omega, pow_succ]
  omega

private lemma small_sum (k s n : ℕ) (hk : 0 < k) (lo : s ≤ n) (hi : n ≤ k*s) :
    ∃ u : Fin s → ℕ, (∀ i, u i ∣ k.factorial) ∧ ∑ i, u i = n := by
  induction s generalizing n with
  | zero =>
    simp at hi
    subst n
    exact ⟨fun _ => 1, fun _ => one_dvd _,by simp⟩
  | succ s ih =>
    rw [Nat.mul_succ] at hi
    let a := min k (n-s)
    have ha : 0 < a := by unfold a; omega
    obtain ⟨u,hu,eq⟩ := ih (n-a) (by unfold a; omega)
      (by have := Nat.le_mul_of_pos_left s hk; unfold a; omega)
    refine ⟨Fin.cons a u,?_,?_⟩
    · intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · simpa using Nat.dvd_factorial ha (min_le_left k (n-s))
      · simpa using hu j
    · rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ,eq]
      unfold a
      omega

/-- All totals from s to the falling factorial, using s divisors of k!. -/
theorem mixed_radix (k s n : ℕ) (hs : 0 < s) (sk : s ≤ k)
    (lo : s ≤ n) (hi : n ≤ k.descFactorial s) :
    ∃ u : Fin s → ℕ, (∀ i, u i ∣ k.factorial) ∧ ∑ i, u i = n := by
  induction s generalizing k n with
  | zero => omega
  | succ s ih =>
    by_cases small : n ≤ k*(s+1)
    · exact small_sum k (s+1) n (by omega) lo small
    have pos : 0 < s := by
      by_contra! h
      rw [show s=0 by omega,Nat.descFactorial_one] at hi
      simp [show s=0 by omega] at small
      omega
    cases k with
    | zero => omega
    | succ k =>
      rw [Nat.succ_descFactorial_succ] at hi
      let q := (n-1)/(k+1)
      let a := (n-1)%(k+1)+1
      have al : 0 < a := Nat.succ_pos _
      have ah : a ≤ k+1 := Nat.mod_lt _ (by omega)
      have split : n = a + (k+1)*q := by
        unfold a q
        have := Nat.mod_add_div (n-1) (k+1)
        omega
      have lower : s ≤ q := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < k+1)).mpr
        rw [mul_comm]
        rw [Nat.mul_succ (k+1)] at small
        omega
      have upper : q ≤ k.descFactorial s := by
        apply Nat.le_of_lt_succ
        apply (Nat.div_lt_iff_lt_mul (by omega : 0 < k+1)).mpr
        rw [mul_comm (k.descFactorial s).succ,Nat.mul_succ]
        omega
      obtain ⟨u,hu,eq⟩ := ih k q pos (by omega) lower upper
      let v := fun i : Fin s => (k+1)*u i
      refine ⟨Fin.cons a v,?_,?_⟩
      · intro i
        refine Fin.cases ?_ (fun j => ?_) i
        · simpa using Nat.dvd_factorial al ah
        · rw [Fin.cons_succ,Nat.factorial_succ]
          exact Nat.mul_dvd_mul_left _ (hu j)
      · rw [Fin.sum_univ_succ]
        simp only [Fin.cons_zero,Fin.cons_succ,v,← Finset.mul_sum,eq]
        exact split.symm

theorem long_interval (k n : ℕ) (hk : 2 < k)
    (lo : k + (∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p-1)) ≤ n)
    (hi : n ≤ (∑ p ∈ k.factorial.primeFactors, p^k.factorial.factorization p) +
      k.descFactorial (k-k.factorial.primeFactors.card)) : sumWithLcm k n := by
  let P := k.factorial.primeFactors
  have bound : P.card ≤ k-1 := by
    have sub : P ⊆ Icc 2 k := by
      intro p hp
      have pp := Nat.prime_of_mem_primeFactors hp
      exact mem_Icc.mpr ⟨pp.two_le,pp.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp)⟩
    have := card_le_card sub
    rw [Nat.card_Icc] at this
    omega
  have hpow : (∑ p ∈ P, p^k.factorial.factorization p) =
      (∑ p ∈ P, (p^k.factorial.factorization p - 1)) + P.card := by
    calc
      _ = ∑ p ∈ P, ((p^k.factorial.factorization p - 1)+1) := by
        apply sum_congr rfl
        intro p hp
        have := pow_pos (Nat.prime_of_mem_primeFactors hp).pos (k.factorial.factorization p)
        omega
      _ = _ := by simp [sum_add_distrib]
  let A := ∑ p ∈ P, p^k.factorial.factorization p
  obtain ⟨u,hu,eq⟩ := mixed_radix k (k-P.card) (n-A) (by omega) (by omega)
    (by unfold A; unfold P at *; omega) (by unfold A; unfold P at *; omega)
  have he := assemble k u hu
  rw [eq] at he
  have hA : A ≤ n := by unfold A; unfold P at *; omega
  rwa [show n = A + (n-A) from (Nat.add_sub_of_le hA).symm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/402bb1a3c5c9f6fc61e988e5aa4cf72cecb5eff4/proofs/oeis-a143772.lean#L119-L134 (via LTS Wiki)
private lemma prod_dvd_of_nat_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    (∏ i ∈ s, f i) ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.prod_insert hi]
    have hcop_i : Nat.Coprime (f i) (∏ j ∈ s, f j) :=
      Nat.Coprime.prod_right fun j hj =>
        hcop i (Finset.mem_insert_self i s) j (Finset.mem_insert_of_mem hj) (fun h => hi (h ▸ hj))
    have hdvd_s : (∏ j ∈ s, f j) ∣ n :=
      ih (fun u hu v hv huv => hcop u (Finset.mem_insert_of_mem hu) v (Finset.mem_insert_of_mem hv) huv)
        (fun j hj => hdvd j (Finset.mem_insert_of_mem hj))
    exact hcop_i.mul_dvd_of_dvd_of_dvd (hdvd i (Finset.mem_insert_self i s)) hdvd_s

-- With D divisible by all distances, g_i = gcd(R+i,D) contains all
-- shared factors. The remaining quotients are pairwise coprime.
private lemma capped_lcm {k D R : ℕ} (a : Fin k → ℕ) (ap : ∀ i, 0 < a i)
    (rp : 0 < R) (step : ∀ t : ℕ, 0 < t → t < k → t ∣ D)
    (g : Fin k → ℕ) (ge : ∀ i, g i = (R+i.val).gcd D)
    (base : univ.lcm (fun i => a i*g i) = ∏ i, g i)
    (sat : ∀ i, ∀ p : ℕ, p.Prime → p ∣ (∏ j, g j)/(a i*g i) → p ∣ D/g i) :
    univ.lcm (fun i => a i*(R+i.val)) = ∏ i : Fin k, (R+i.val) := by
  let h := fun i : Fin k => (R+i.val)/g i
  have gp (i) : 0 < g i := by rw [ge]; exact Nat.gcd_pos_of_pos_left _ (by omega)
  have eg (i) : g i*h i = R+i.val := Nat.mul_div_cancel' (by rw [ge]; exact Nat.gcd_dvd_left _ _)
  have cop (i) : (h i).Coprime (D/g i) := by
    unfold h
    rw [ge]
    exact Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left _ (by omega))
  have pair (i j : Fin k) (lt : i < j) : (h i).Coprime (h j) := by
    apply Nat.coprime_of_dvd
    intro p pp hi hj
    let z := (g i).gcd (g j)
    have zp : 0 < z := Nat.gcd_pos_of_pos_left _ (gp i)
    have di : z*p ∣ R+i.val := by rw [← eg]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_left _ _) hi
    have dj : z*p ∣ R+j.val := by rw [← eg]; exact Nat.mul_dvd_mul (Nat.gcd_dvd_right _ _) hj
    have gap : z*p ∣ j.val-i.val := by
      apply (Nat.dvd_add_right di).mp
      rwa [show R+i.val+(j.val-i.val) = R+j.val by omega]
    have div := gap.trans (step _ (by omega) (by omega))
    have den : z*p ∣ z := by
      change z*p ∣ (g i).gcd (g j)
      apply Nat.dvd_gcd
      · rw [ge]; exact Nat.dvd_gcd di div
      · rw [ge]; exact Nat.dvd_gcd dj div
    have hle := Nat.le_of_dvd zp den
    nlinarith [pp.two_le]
  let P := ∏ i, g i
  let x := fun i => a i*g i
  let L := univ.lcm (fun i => x i*h i)
  have old (i) : x i ∣ P := by
    unfold P
    rw [← base]
    exact dvd_lcm (f := x) (mem_univ i)
  have pL : P ∣ L := by
    unfold P
    rw [← base]
    exact lcm_dvd fun i _ => (dvd_mul_right (x i) (h i)).trans
      (dvd_lcm (f := fun j => x j*h j) (mem_univ i))
  have div (i) : h i ∣ L/P := by
    have rel : (h i).Coprime (P/x i) := by
      apply Nat.coprime_of_dvd
      intro p pp hi hp
      exact (Nat.not_coprime_of_dvd_of_dvd pp.one_lt hi (sat i p pp hp)) (cop i)
    apply rel.dvd_of_dvd_mul_left
    apply Nat.dvd_of_mul_dvd_mul_left (Nat.mul_pos (ap i) (gp i))
    change x i*h i ∣ x i*(P/x i*(L/P))
    rw [← mul_assoc,Nat.mul_div_cancel' (old i),Nat.mul_div_cancel' pL]
    exact dvd_lcm (f := fun j => x j*h j) (mem_univ i)
  have prod := prod_dvd_of_nat_coprime univ h (L/P) (fun i _ j _ ne => by
    rcases lt_or_gt_of_ne ne with lt|lt
    · exact pair i j lt
    · exact (pair j i lt).symm) (fun i _ => div i)
  have eq : L = P * ∏ i, h i := by
    apply Nat.dvd_antisymm
    · exact lcm_dvd fun i _ => Nat.mul_dvd_mul (old i) (dvd_prod_of_mem h (mem_univ i))
    · have h' := Nat.mul_dvd_mul_left P prod
      rwa [Nat.mul_div_cancel' pL] at h'
  simp_rw [← eg,← mul_assoc]
  rw [prod_mul_distrib]
  exact eq

-- An offset strictly below n ensures we only have to translate forwards.
private lemma lift_class {k D n r : ℕ} (a : Fin k → ℕ)
    (apos : ∀ i, 0 < a i) (hr : 0 < r) (rd : r ≤ D)
    (step : ∀ t : ℕ, 0 < t → t < k → t ∣ D)
    (base : univ.lcm (fun i => a i*((r+i.val).gcd D)) = ∏ i : Fin k, (r+i.val).gcd D)
    (sat : ∀ i, ∀ p : ℕ, p.Prime →
      p ∣ (∏ j : Fin k, (r+j.val).gcd D)/(a i*((r+i.val).gcd D)) → p ∣ D/((r+i.val).gcd D))
    (above : (∑ i, a i*i.val) < n)
    (cong : n ≡ ∑ i, a i*(r+i.val) [MOD (∑ i, a i)*D]) : sumWithLcm k n := by
  let b := ∑ i, a i*(r+i.val)
  let m := (∑ i, a i)*D
  have bound : b < n + m := by
    calc b ≤ ∑ i, a i * (D + i.val) := by
           apply sum_le_sum
           exact fun i _ => Nat.mul_le_mul_left _ (Nat.add_le_add_right rd _)
         _ = (∑ i, a i*i.val)+m := by
           unfold m
           simp_rw [mul_add,sum_add_distrib,← sum_mul]
           exact add_comm _ _
         _ < n + m := Nat.add_lt_add_right above _
  have le : b ≤ n := by
    by_contra! h
    have d : m ∣ b-n := (Nat.modEq_iff_dvd' h.le).mp cong
    have := Nat.le_of_dvd (show 0 < b-n by omega) d
    omega
  obtain ⟨t,ht⟩ : m ∣ n-b := (Nat.modEq_iff_dvd' le).mp cong.symm
  have e : n = b + m*t := by omega
  rw [e]
  let R := r+D*t
  have pos : 0 < R := by unfold R; omega
  have ge (i : Fin k) : (r+i.val).gcd D = (R+i.val).gcd D := by
    apply Nat.ModEq.gcd_eq
    rw [show R+i.val = r+i.val + D*t by unfold R; ring]
    simp [Nat.ModEq]
  refine ⟨R,pos,fun i => a i*(R+i.val),fun i => Nat.mul_pos (apos i) (by omega),?_,
    capped_lcm a apos pos step (fun i => (r+i.val).gcd D) ge base sat⟩
  have split (i : Fin k) : a i*(R+i.val) = a i*(r+i.val)+a i*(D*t) := by unfold R; ring
  simp_rw [split,sum_add_distrib,← sum_mul]
  unfold b m
  ring

-- Pairing odd primes with their half-index gives enough free positions.
private lemma slots (k : ℕ) :
    (k-1)/2 ≤ k-k.factorial.primeFactors.card := by
  let f := fun p : ℕ => (p-1)/2
  have info (p : ℕ) (hp : p ∈ k.factorial.primeFactors) :
      2 ≤ p ∧ p ≤ k ∧ (p=2 ∨ p%2 = 1) := by
    have pr := Nat.prime_of_mem_primeFactors hp
    exact ⟨pr.two_le,pr.dvd_factorial.mp (Nat.dvd_of_mem_primeFactors hp),
      pr.eq_two_or_odd⟩
  have inj : Set.InjOn f (↑k.factorial.primeFactors) := by
    intro x hx y hy he
    have := info x hx
    have := info y hy
    unfold f at he
    omega
  have sub : k.factorial.primeFactors.image f ⊆ range ((k-1)/2+1) := by
    intro y hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hy
    apply mem_range.mpr
    have := info p hp
    unfold f
    omega
  have b := card_le_card sub
  rw [card_range,card_image_of_injOn inj] at b
  omega

private lemma growth (k : ℕ) (hk : 11 ≤ k) :
    (k-1)*(2^k+2) ≤ k.descFactorial ((k-1)/2) := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    by_cases sm : k ≤ 12
    · interval_cases k <;> decide
    obtain ⟨j,rfl⟩ : ∃ j, k=j+2 := ⟨k-2,by omega⟩
    have old := ih j (by omega) (by omega)
    rw [show (j+2-1)/2=(j-1)/2+1 by omega,Nat.succ_descFactorial_succ]
    refine le_trans ?_ (Nat.mul_le_mul_left _ (old.trans (Nat.descFactorial_le _ (by omega))))
    rw [show j+2-1=j+1 by omega,pow_add]
    have h : (j+2)*(j-1) ≥ (j+1)*4 := by
      have e : j-1+1=j := by omega
      nlinarith [Nat.mul_le_mul_left (j+2) (show 5 ≤ j-1 by omega)]
    nlinarith [Nat.mul_le_mul_right (2^j+2) h]

-- From k = 8 on, the initial interval already runs past the offset bound
-- for every pattern of total weight at most 2^k+2. Heavier patterns
-- require an offset check on the first representative.
theorem bridge (k : ℕ) (hk : 8 ≤ k) :
    (k-1)*(2^k+2) ≤ (∑ p ∈ k.factorial.primeFactors, p^k.factorial.factorization p) +
      k.descFactorial (k-k.factorial.primeFactors.card) := by
  by_cases sm : k ≤ 10
  · interval_cases k <;> decide +kernel
  have monotone (u v : ℕ) (hu : u ≤ v) (hv : v ≤ k) :
      k.descFactorial u ≤ k.descFactorial v := by
    induction v,hu using Nat.le_induction with
    | base => exact le_rfl
    | succ v h ih =>
      rw [Nat.descFactorial_succ]
      exact (ih (by omega)).trans (Nat.le_mul_of_pos_left _ (by omega))
  exact (growth k (by omega)).trans ((monotone _ _ (slots k) (by omega)).trans
    (Nat.le_add_left _ _))

/-- Only the short finite stretch between the mixed-radix construction
and the modular construction in degrees 3 to 7. These cases are also
covered by the individual theorems lcm_3_above through lcm_7_above in R1. -/
def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 7 → ∀ n : ℕ,
    (∑ p ∈ k.factorial.primeFactors, p^k.factorial.factorization p) +
      k.descFactorial (k-k.factorial.primeFactors.card) < n →
    n ≤ (k-1)*(2^k+2) → sumWithLcm k n

/-- A finite cover per k with common modulus B*D. The start period D
clears all distances, and B clears all slopes. The gcds record the
common prime powers. Whenever a position could gain an extra factor
of p it must already carry the full p-part of P. The last condition
prevents an excessive offset on the first required representative. -/
def H2 : Prop :=
  ∀ k : ℕ, 3 ≤ k →
    ∃ B D : ℕ, 0 < B ∧ B ≤ k.factorial^4 ∧ k ≤ D ∧ D ≤ k.factorial^4 ∧
    (∀ t : ℕ, 0 < t → t < k → t ∣ D) ∧
    ∀ b : ℕ, b < B*D →
      ∃ (a : Fin k → ℕ) (r : ℕ), (∀ i, 0 < a i) ∧ (∑ i, a i) ∣ B ∧ 0 < r ∧ r ≤ D ∧
        let g := fun i : Fin k => (r+i.val).gcd D
        let P := ∏ i, g i
        univ.lcm (fun i => a i*g i) = P ∧
        (∀ i, ∀ p : ℕ, p.Prime → p ∣ P/(a i*g i) → p ∣ D/g i) ∧
        (b ≡ ∑ i, a i*(r+i.val) [MOD (∑ i, a i)*D]) ∧
        (b ≤ (k-1)*(2^k+2) ∨
          b ≤ (∑ p ∈ k.factorial.primeFactors, p^k.factorial.factorization p) +
            k.descFactorial (k-k.factorial.primeFactors.card) ∨ (∑ i, a i*i.val) < b)

theorem main : H1 → H2 → OMA.R_mo_507228_R2.H1 := by
  intro small cover k hk
  let L := k + ∑ p ∈ k.factorial.primeFactors, (p^k.factorial.factorization p - 1)
  obtain ⟨B,D,bp,_,kd,_,step,rows⟩ := cover k hk
  have dp : 0 < D := by omega
  have tail : ∀ n : ℕ, L ≤ n → sumWithLcm k n := by
    intro n le
    by_cases init : n ≤ (∑ p ∈ k.factorial.primeFactors, p^k.factorial.factorization p) +
        k.descFactorial (k-k.factorial.primeFactors.card)
    · exact long_interval k n hk le init
    by_cases large : (k-1)*(2^k+2) < n
    · obtain ⟨a,r,apos,weight,hr,rd,eq,sat,mod,first⟩ :=
        rows (n%(B*D)) (Nat.mod_lt n (Nat.mul_pos bp dp))
      have dm := Nat.mul_dvd_mul weight (dvd_refl D)
      have above : (∑ i, a i*i.val) < n := by
        by_cases far : B*D ≤ n
        · calc _ ≤ ∑ i, a i*(k-1) := sum_le_sum fun i _ => Nat.mul_le_mul_left _ (by omega)
               _ = (∑ i, a i)*(k-1) := (sum_mul _ _ _).symm
               _ ≤ B*(k-1) := Nat.mul_le_mul_right _ (Nat.le_of_dvd bp weight)
               _ < B*D := Nat.mul_lt_mul_of_pos_left (by omega) bp
               _ ≤ n := far
        · rw [Nat.mod_eq_of_lt (by omega : n < B*D)] at first
          exact (first.resolve_left (not_le_of_gt large)).resolve_left init
      exact lift_class a apos hr rd step eq sat above
        (((Nat.mod_modEq n (B*D)).symm.of_dvd dm).trans mod)
    · have hk7 : k ≤ 7 := by
        by_contra! h8
        exact init ((le_of_not_gt large).trans (bridge k h8))
      exact small k hk hk7 n (lt_of_not_ge init) (le_of_not_gt large)
  exact ⟨fun n hn => tail n ((minimum_le_threshold k hk).trans hn),
    L,by unfold L; omega,fun n => ⟨lower_bound,tail n⟩⟩

end OMA.R_mo_507228_R2_H1_R1
