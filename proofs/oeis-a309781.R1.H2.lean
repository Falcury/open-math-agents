import OMAReductions.R_oeis_a309781_R1

-- uses note #1935914
/- The parent team note of Dec 8 gave the cofactor-square argument.
We use the mod-three construction from ExtremalPrimeDivisors and prove
the comparison using Chebyshev and Stirling, starting at rank 32. -/
namespace CofactorBound
open OMA.S_oeis_a309781 Finset

def Eligible (n m : ℕ) : Prop :=
  Even m ∧ (oddPF m).card = n ∧ ∀ p ∈ oddPF m, Good m p

theorem good_of_mod {m p d : ℕ} (hd : 1 < d) (hp : d < p) (h : m ≡ p [MOD d]) :
    Good m p := by
  refine ⟨p-d,by omega,by omega,?_⟩
  have hc : (m:ℤ) ≡ p [ZMOD (d:ℤ)] := Int.natCast_modEq_iff.mpr h
  have dv := Int.modEq_iff_dvd.mp hc.symm
  rw [Nat.cast_sub hp.le, show (p:ℤ)-((p:ℤ)-d)=d by ring,
    show (m:ℤ)-((p:ℤ)-d)=((m:ℤ)-p)+d by ring]
  exact dvd_add dv (dvd_refl _)

private theorem residue_set {X n : ℕ} (h : 2*n+2 ≤ X.primeCounting) :
    ∃ r : ℕ, (r=1 ∨ r=2) ∧ ∃ s : Finset ℕ, s.card=n ∧
      ∀ p ∈ s, p.Prime ∧ 3 < p ∧ p ≤ X ∧ p%3=r := by
  let primes := (range (X+1)).filter Nat.Prime
  let pool := (primes.erase 2).erase 3
  have hc : primes.card = X.primeCounting := by
    exact (Nat.count_eq_card_filter_range _ _).symm
  have hpool : 2*n ≤ pool.card := by
    have e1 := Finset.pred_card_le_card_erase (s := primes) (a := 2)
    have e2 := Finset.pred_card_le_card_erase (s := primes.erase 2) (a := 3)
    dsimp [pool]
    omega
  have data {p} (hp : p ∈ pool) : p.Prime ∧ 3 < p ∧ p ≤ X ∧ (p%3=1 ∨ p%3=2) := by
    obtain ⟨h3, h2,hp⟩ := mem_erase.mp hp |>.imp_right mem_erase.mp
    obtain ⟨hr,prime⟩ := mem_filter.mp hp
    have := prime.two_le
    have hn : ¬3 ∣ p := fun d => h3 ((Nat.prime_dvd_prime_iff_eq (by decide) prime).mp d).symm
    have := mem_range.mp hr
    exact ⟨prime,by omega,by omega,by omega⟩
  let left := pool.filter fun p => p%3=1
  let right := pool.filter fun p => p%3≠1
  have split : left.card+right.card = pool.card := by
    exact Finset.card_filter_add_card_filter_not _
  by_cases hl : n ≤ left.card
  · obtain ⟨s,hs,sz⟩ := exists_subset_card_eq hl
    refine ⟨1,Or.inl rfl,s,sz,fun p hp => ?_⟩
    obtain ⟨h0,h1⟩ := mem_filter.mp (hs hp)
    obtain ⟨pr,gt,le,_⟩ := data h0
    exact ⟨pr,gt,le,h1⟩
  · obtain ⟨s,hs,sz⟩ := exists_subset_card_eq (show n ≤ right.card by omega)
    refine ⟨2,Or.inr rfl,s,sz,fun p hp => ?_⟩
    obtain ⟨h0,h1⟩ := mem_filter.mp (hs hp)
    obtain ⟨pr,gt,le,hr⟩ := data h0
    exact ⟨pr,gt,le,hr.resolve_left h1⟩

private def lower : ℕ → ℕ
  | 0 => 1
  | k+1 => max 5 (3*(k+1)+1) * lower k

private lemma lower_factorial (k : ℕ) : 3^k * k.factorial ≤ lower k := by
  induction k with
  | zero => simp [lower]
  | succ k ih =>
    rw [lower,pow_succ,Nat.factorial_succ]
    calc
      _ = 3*(k+1)*(3^k*k.factorial) := by ring
      _ ≤ _ := Nat.mul_le_mul (by omega) ih

private lemma lower_product (s : Finset ℕ)
    (hs : ∀ p ∈ s, p.Prime ∧ 5 ≤ p) : lower s.card ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp [lower]
  | insert p s big ih =>
    have fresh : p ∉ s := fun h => (big p h).false
    have facts {q} (hq : q ∈ insert p s) : 5 ≤ q ∧ ¬ 3 ∣ q ∧ ¬ 2 ∣ q := by
      obtain ⟨prime,ge⟩ := hs q hq
      exact ⟨ge,fun h => by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 3) prime).mp h; omega,
        fun h => by have := (Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 2) prime).mp h; omega⟩
    have inj : Set.InjOn (fun q : ℕ => q/3) (↑(insert p s) : Set ℕ) := by
      intro q hq r hr eq
      obtain ⟨_,hq3,hq2⟩ := facts hq
      obtain ⟨_,hr3,hr2⟩ := facts hr
      change q/3 = r/3 at eq
      omega
    have sub : (insert p s).image (fun q => q/3) ⊆ Icc 1 (p/3) := by
      intro i hi
      obtain ⟨q,hq,rfl⟩ := mem_image.mp hi
      have := (facts hq).1
      have le : q ≤ p := (mem_insert.mp hq).elim (fun e => e.le) (fun h => (big _ h).le)
      exact mem_Icc.mpr ⟨by omega,by omega⟩
    have card := card_le_card sub
    rw [card_image_of_injOn inj,card_insert_of_notMem fresh,Nat.card_Icc] at card
    rw [card_insert_of_notMem fresh,lower,prod_insert fresh]
    obtain ⟨ge,h3,_⟩ := facts (mem_insert_self p s)
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hs q (mem_insert_of_mem hq)))

private def smallSet (n : ℕ) : Finset ℕ :=
  ([5,11,17,23,29,41,47,53,59,71,83,89,101,107,113,131,137,149,167,
    173,179,191,197,227,233,239,251,257,263,269,281].take n).toFinset

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8000 in
private lemma small_check : ∀ i : Fin 32, 3 ≤ i.val →
    (smallSet i.val).card = i.val ∧
    (∀ p ∈ smallSet i.val, p.Prime ∧ 3 < p ∧ p%3=2) ∧
    (∏ p ∈ smallSet i.val, p) < (lower (i.val-1))^2 := by
  decide +kernel


open Real
private lemma log_small {n : ℕ} (hn : 32 ≤ n) : log n ≤ (n:ℝ)/8 := by
  have h : (32:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have b := log_le_sub_one_of_pos (show (0:ℝ) < n / 32 by positivity)
  rw [log_div pos.ne' (by norm_num), show (32:ℝ) = 2^5 by norm_num, log_pow] at b
  norm_num only [Nat.cast_ofNat] at b
  linarith [log_two_lt_d9]

private lemma primes_below_square {n : ℕ} (hn : 32 ≤ n) :
    2*n+2 ≤ (n^2).primeCounting := by
  have h : (32:ℝ) ≤ n := by exact_mod_cast hn
  have hn' : 1 < (n:ℝ) := by linarith
  have hx : 1 < ((n^2:ℕ):ℝ) := by push_cast; nlinarith
  have hx' := log_pos hx
  have hlog : log ((n^2:ℕ):ℝ) ≤ (n:ℝ)/4 := by
    rw [Nat.cast_pow,log_pow]
    norm_num
    linarith [log_small hn]
  have hnext := log_le_log (show (0:ℝ) < ((n^2:ℕ):ℝ)+1 by positivity)
    (show ((n^2:ℕ):ℝ)+1 ≤ 2*((n^2:ℕ):ℝ) by linarith)
  rw [log_mul (by norm_num) (by linarith)] at hnext
  have c := (div_le_iff₀ hx').mp (Chebyshev.pi_ge (n^2))
  have b : (2*(n:ℝ)+2)*log ((n^2:ℕ):ℝ) ≤
      ((n^2:ℕ):ℝ)*log 2 - log (((n^2:ℕ):ℝ)+1) := by
    have low := mul_le_mul_of_nonneg_left (show (2:ℝ)/3 ≤ log 2 by linarith [log_two_gt_d9])
      (show (0:ℝ) ≤ ((n^2:ℕ):ℝ) by positivity)
    have up := mul_le_mul_of_nonneg_left hlog (show (0:ℝ) ≤ 2*n+2 by positivity)
    push_cast at *
    nlinarith [log_two_lt_d9]
  exact_mod_cast le_of_mul_le_mul_right (b.trans c) hx'

private lemma factorial_wins {n : ℕ} (hn : 32 ≤ n) :
    n^n < 3^(n-1) * (n-1).factorial := by
  have h : (32:ℝ) ≤ n := by exact_mod_cast hn
  have pos : (0:ℝ) < n := by linarith
  have st := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  have he : n.factorial = n * (n-1).factorial := by
    conv => lhs; rw [← Nat.sub_add_cancel (by omega : 1 ≤ n),Nat.factorial_succ]
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n)]
  rw [he,Nat.cast_mul,log_mul pos.ne' (by positivity)] at st
  have h3 := mul_le_mul_of_nonneg_left log_three_gt_d9.le
    (show (0:ℝ) ≤ n-1 by linarith)
  have result : ((n:ℝ)^n) < (3:ℝ)^(n-1) * ((n-1).factorial:ℝ) := by
    apply (log_lt_log_iff (by positivity) (by positivity)).mp
    rw [log_mul (by positivity) (by positivity),log_pow,log_pow,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
    linarith [log_small hn,log_nonneg (show 1 ≤ 2*Real.pi by linarith [Real.pi_gt_three])]
  exact_mod_cast result

private lemma cheap_set (n : ℕ) (hn : 3 ≤ n) :
    ∃ r : ℕ, (r=1 ∨ r=2) ∧ ∃ s : Finset ℕ, s.card=n ∧
      (∀ p ∈ s, p.Prime ∧ 3 < p ∧ p%3=r) ∧ (∏ p ∈ s, p) < (lower (n-1))^2 := by
  by_cases small : n < 32
  · exact ⟨2, Or.inr rfl, smallSet n, small_check ⟨n,small⟩ hn⟩
  have large : 32 ≤ n := by omega
  obtain ⟨r,hr,s,sz,data⟩ := residue_set (primes_below_square large)
  refine ⟨r,hr,s,sz,fun p hp => ?_,?_⟩
  · obtain ⟨pr,gt,_,eq⟩ := data p hp
    exact ⟨pr,gt,eq⟩
  · calc
      (∏ p ∈ s, p) ≤ ∏ _p ∈ s, n^2 := prod_le_prod' (fun p hp => (data p hp).2.2.1)
      _ = (n^n)^2 := by rw [prod_const,sz,← pow_mul, mul_comm, pow_mul]
      _ < (lower (n-1))^2 := by
        have lt := lt_of_lt_of_le (factorial_wins large) (lower_factorial (n-1))
        exact Nat.pow_lt_pow_left lt (by decide)

private lemma cheap_candidate (n : ℕ) (hn : 3 ≤ n) :
    ∃ m, Eligible n m ∧ m < (2*lower (n-1))^2 := by
  obtain ⟨r,hr,s,sz,data,cheap⟩ := cheap_set n hn
  let Q := ∏ p ∈ s, p
  have factors : Q.primeFactors = s := Nat.primeFactors_prod (fun p hp => (data p hp).1)
  have Qpos : 0 < Q := Finset.prod_pos (fun p hp => (data p hp).1.pos)
  have nz : ¬3 ∣ Q := by
    intro hd
    have hh := Nat.mem_primeFactors.mpr ⟨(by decide : Nat.Prime 3),hd,Qpos.ne'⟩
    rw [factors] at hh
    exact (data 3 hh).2.1.false
  have multiplier : ∃ t : ℕ, (t=2 ∨ t=4) ∧ (t*Q)%3=r := by
    have hq : Q%3=1 ∨ Q%3=2 := by omega
    rcases hr with rfl | rfl <;> rcases hq with hq | hq
    · exact ⟨4,Or.inr rfl,by rw [Nat.mul_mod,hq]⟩
    · exact ⟨2,Or.inl rfl,by rw [Nat.mul_mod,hq]⟩
    · exact ⟨2,Or.inl rfl,by rw [Nat.mul_mod,hq]⟩
    · exact ⟨4,Or.inr rfl,by rw [Nat.mul_mod,hq]⟩
  obtain ⟨t,ht,mod⟩ := multiplier
  have tpos : 0 < t := by rcases ht with rfl | rfl <;> decide
  have f : t.primeFactors = {2} := by rcases ht with rfl | rfl <;> decide +kernel
  have oddFactors : oddPF (t*Q) = s := by
    unfold oddPF
    rw [Nat.primeFactors_mul tpos.ne' Qpos.ne',f,factors]
    ext p
    have big := fun hp : p ∈ s => (data p hp).2.1
    simp only [mem_filter,mem_union,mem_singleton]
    constructor
    · rintro ⟨h,hn⟩
      exact h.resolve_left hn
    · intro h
      exact ⟨Or.inr h,by have := big h; omega⟩
  refine ⟨t*Q,⟨?_,by rw [oddFactors,sz],?_⟩,?_⟩
  · rcases ht with rfl | rfl <;> exact Even.mul_right (by decide) _
  · intro p hp
    rw [oddFactors] at hp
    exact good_of_mod (by decide : 1 < 3) (data p hp).2.1 (mod.trans (data p hp).2.2.symm)
  · calc
      t*Q ≤ 4*Q := Nat.mul_le_mul_right _ (by rcases ht with rfl | rfl <;> decide)
      _ < 4*(lower (n-1))^2 := Nat.mul_lt_mul_of_pos_left cheap (by decide)
      _ = (2*lower (n-1))^2 := by ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/reductions/oeis-a309781.R1.lean#L130-L141 (via LTS Wiki)
private lemma not_three_dvd_of_even_good {m : ℕ} (hm_pos : 0 < m) (heven : Even m)
    (hgood : ∀ p ∈ OMA.S_oeis_a309781.oddPF m, OMA.S_oeis_a309781.Good m p) :
    ¬ 3 ∣ m := by
  intro h3
  have hmem : 3 ∈ OMA.S_oeis_a309781.oddPF m :=
    mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨by decide,h3,hm_pos.ne'⟩,by decide⟩
  obtain ⟨k, hk0, hk3, hdvd⟩ := hgood 3 hmem
  have hk1 : k = 1 := by omega
  subst hk1
  rcases heven with ⟨r, rfl⟩
  rcases hdvd with ⟨t, ht⟩
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c52913e9ca86b2b5676162851feb4bc34c55d936/reductions/oeis-a309781.R1.lean#L203-L230 (via LTS Wiki)
private lemma minFac_div_sub_one_lt_of_good {m p : ℕ} (hp : p.Prime)
    (hdvd : p ∣ m) (hgood : OMA.S_oeis_a309781.Good m p) (hgt1 : 1 < m / p - 1) :
    Nat.minFac (m / p - 1) < p := by
  obtain ⟨k, hk0, hkp, hzdvd⟩ := hgood
  let d : ℕ := p - k
  have hd2 : 2 ≤ d := by omega
  have hdp : d < p := by omega
  let q : ℕ := m / p
  have hm_eq : m = p * q := (Nat.mul_div_cancel' hdvd).symm
  have hq1 : 1 ≤ q := by omega
  have hdz : (d : ℤ) = (p : ℤ) - (k : ℤ) := by omega
  have hz_eq : (m : ℤ) - (k : ℤ) = (p : ℤ) * ((q - 1 : ℕ) : ℤ) + (d : ℤ) := by
    have hmz : (m : ℤ) = (p : ℤ) * (q : ℤ) := by exact_mod_cast hm_eq
    have hqz : ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 := by omega
    rw [hmz, hdz, hqz]
    ring
  rw [hz_eq, ← hdz] at hzdvd
  have hd_dvd_z : (d : ℤ) ∣ (p : ℤ) * ((q - 1 : ℕ) : ℤ) :=
    (dvd_add_left (dvd_refl (d : ℤ))).mp hzdvd
  have hd_dvd_nat : d ∣ p * (q - 1) := Int.ofNat_dvd.mp hd_dvd_z
  have hcop : Nat.Coprime d p := by
    refine (hp.coprime_iff_not_dvd.mpr ?_).symm
    intro hpd
    have := Nat.le_of_dvd (by omega) hpd
    omega
  have hd_dvd_q1 : d ∣ q - 1 := hcop.dvd_of_dvd_mul_left hd_dvd_nat
  have hmin : (q - 1).minFac ≤ d := Nat.minFac_le_of_dvd hd2 hd_dvd_q1
  exact lt_of_le_of_lt hmin hdp

private lemma quotient_lower {m n p : ℕ} (hm : Eligible n m) (pos : 0 < m)
    (hp : p ∈ oddPF m) : 2*lower (n-1) ≤ m/p := by
  let s := (oddPF m).erase p
  have sz : s.card = n-1 := by unfold s; rw [card_erase_of_mem hp,hm.2.1]
  have no3 := not_three_dvd_of_even_good pos hm.1 hm.2.2
  have bound : lower s.card ≤ ∏ q ∈ s, q := by
    apply lower_product
    intro q hq
    obtain ⟨hmem,ne⟩ := mem_filter.mp (mem_of_mem_erase hq : q ∈ oddPF m)
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hmem
    refine ⟨prime,?_⟩
    have := prime.two_le
    have odd := prime.eq_two_or_odd
    have ne3 : q ≠ 3 := by rintro rfl; exact no3 dvd
    omega
  rw [sz] at bound
  have two : 2 ∈ m.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨by decide,even_iff_two_dvd.mp hm.1,pos.ne'⟩
  have fresh : 2 ∉ oddPF m := by simp [oddPF]
  have sub : insert 2 (oddPF m) ⊆ m.primeFactors :=
    insert_subset two (filter_subset _ _)
  have dvd : (∏ q ∈ insert 2 (oddPF m), q) ∣ m :=
    dvd_trans (prod_dvd_prod_of_subset _ _ id sub) (Nat.prod_primeFactors_dvd m)
  rw [prod_insert fresh,← mul_prod_erase _ _ hp] at dvd
  have pp := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
  apply (Nat.le_div_iff_mul_le pp.pos).mpr
  calc
    2 * lower (n-1) * p ≤ 2 * (∏ q ∈ s, q) * p := by gcongr
    _ = 2 * (p * ∏ q ∈ s, q) := by ring
    _ ≤ m := Nat.le_of_dvd pos dvd

end CofactorBound

open CofactorBound OMA.S_oeis_a309781

theorem OMA.solution : OMA.R_oeis_a309781_R1.H2 := by
  intro n hn p hp h5 hd hq
  obtain ⟨m,hm,hu⟩ := cheap_candidate n hn
  have spec : Eligible n (a n) := Nat.sInf_mem (show {m | Eligible n m}.Nonempty from ⟨m,hm⟩)
  have upper : a n < (2*lower (n-1))^2 :=
    lt_of_le_of_lt (Nat.sInf_le (s := {m | Eligible n m}) hm) hu
  have pos : 0 < a n := by
    by_contra! hz
    have hc := spec.2.1
    rw [show a n=0 by omega] at hc
    simp [oddPF] at hc
    omega
  have mem : p ∈ oddPF (a n) :=
    Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp,hd,pos.ne'⟩,by omega⟩
  have small := minFac_div_sub_one_lt_of_good hp hd (spec.2.2 p mem) hq.one_lt
  rw [hq.minFac_eq] at small
  have low := quotient_lower spec pos mem
  apply (not_le_of_gt upper)
  calc
    (2*lower (n-1))^2 ≤ (a n / p)^2 := by gcongr
    _ ≤ p*(a n / p) := by rw [sq]; exact Nat.mul_le_mul_right _ (by omega)
    _ = a n := Nat.mul_div_cancel' hd
