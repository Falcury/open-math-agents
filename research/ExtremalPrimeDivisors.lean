import OMAStatements.S_oeis_a309781

/-! Growth and squarefree constructions for the extremal problem A309781. -/
namespace ExtremalPrimeDivisors

open OMA.S_oeis_a309781 Finset
open Filter
open scoped Topology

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

private theorem factorial_le_product (s : Finset ℕ) (hpos : ∀ p ∈ s, 0 < p) :
    s.card.factorial ≤ ∏ p ∈ s, p := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert p s big ih =>
    have hp := hpos p (mem_insert_self _ _)
    have fresh : p ∉ s := fun h => (big p h).false
    have hsub : insert p s ⊆ Icc 1 p := by
      intro q hq
      refine mem_Icc.mpr ⟨hpos q hq,?_⟩
      rcases mem_insert.mp hq with rfl | hh
      · exact le_rfl
      · exact (big _ hh).le
    have size := card_le_card hsub
    rw [card_insert_of_notMem fresh, Nat.card_Icc] at size
    rw [card_insert_of_notMem fresh, Nat.factorial_succ, prod_insert fresh]
    exact Nat.mul_le_mul (by omega) (ih (fun q hq => hpos q (mem_insert_of_mem hq)))

private theorem small_candidate {n X : ℕ} (h : 2*n+2 ≤ X.primeCounting) :
    ∃ m, Eligible n m ∧ m ≤ 4*X^n := by
  obtain ⟨r,hr,s,sz,data⟩ := residue_set h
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
    exact good_of_mod (by decide : 1 < 3) (data p hp).2.1 (mod.trans (data p hp).2.2.2.symm)
  · have upper : Q ≤ X^n := by
      rw [← sz, ← Finset.prod_const]
      exact Finset.prod_le_prod' (fun p hp => (data p hp).2.2.1)
    exact Nat.mul_le_mul (by rcases ht with rfl | rfl <;> decide) upper

theorem minimum_bounds {n X : ℕ} (hn : 0 < n) (h : 2*n+2 ≤ X.primeCounting) :
    n.factorial ≤ a n ∧ a n ≤ 4*X^n := by
  obtain ⟨m,hm,hu⟩ := small_candidate h
  have member : Eligible n (a n) := Nat.sInf_mem (show {m | Eligible n m}.Nonempty from ⟨m,hm⟩)
  have pos : 0 < a n := by
    by_contra! h
    have hc := member.2.1
    rw [show a n=0 by omega] at hc
    simp [oddPF] at hc
    omega
  have radicals := Nat.prod_primeFactors_dvd (a n)
  have le : (∏ p ∈ oddPF (a n), p) ≤ a n := by
    apply Nat.le_of_dvd pos
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ id (Finset.filter_subset _ _)) radicals
  have low := factorial_le_product (oddPF (a n)) (fun p hp =>
    (Nat.prime_of_mem_primeFactors ((Finset.mem_filter.mp hp).1)).pos)
  rw [member.2.1] at low
  exact ⟨low.trans le,
    (Nat.sInf_le (s := {m | Eligible n m}) hm).trans hu⟩

open Real in
private theorem enough_primes (n : ℕ) (hn : 128 ≤ n) :
    let X := 128*n*(⌈log (n:ℝ)⌉₊+1)
    2*n+2 ≤ X.primeCounting ∧
      log (X:ℝ) ≤ log n + log (log n) + log 384 := by
  let L := log (n:ℝ)
  let c := ⌈L⌉₊
  let X := 128*n*(c+1)
  change 2*n+2 ≤ X.primeCounting ∧ _
  have nr : (128:ℝ) ≤ n := by exact_mod_cast hn
  have npos : (0:ℝ) < n := by linarith
  have L1 : 1 ≤ L := by
    have := Real.log_le_log (by norm_num : (0:ℝ)<4) (show (4:ℝ)≤n by linarith)
    rw [show (4:ℝ)=2^2 by norm_num,Real.log_pow] at this
    norm_num1 at this
    dsimp [L]; linarith [Real.log_two_gt_d9]
  have Lsmall : L ≤ n-1 := Real.log_le_sub_one_of_pos npos
  have cup : (c:ℝ) < L+1 := Nat.ceil_lt_add_one (by linarith)
  have clo : L ≤ (c:ℝ) := Nat.le_ceil L
  have xr : (X:ℝ)=128*n*((c:ℝ)+1) := by simp [X]
  have xpos : 1 < (X:ℝ) := by rw [xr]; nlinarith [mul_nonneg npos.le (Nat.cast_nonneg c : (0:ℝ)≤c)]
  have lpos := Real.log_pos xpos
  have coarse : (X:ℝ) ≤ (n:ℝ)^4 := calc
    (X:ℝ) = 128*n*((c:ℝ)+1) := xr
    _ ≤ (n:ℝ)*n*(2*n) := by
      gcongr
      linarith
    _ ≤ (n:ℝ)^4 := by nlinarith [mul_nonneg (show (0:ℝ)≤(n:ℝ)^3 by positivity) (show 0≤(n:ℝ)-2 by linarith)]
  have lx : log (X:ℝ) ≤ 4*L := by
    simpa [Real.log_pow,L] using Real.log_le_log (by linarith : 0<(X:ℝ)) coarse
  have lx1 : log ((X:ℝ)+1) ≤ log 2 + 4*L := by
    have := Real.log_le_log (by linarith : 0<(X:ℝ)+1) (show (X:ℝ)+1 ≤ 2*X by linarith)
    rw [Real.log_mul (by norm_num) (by linarith)] at this
    linarith
  have cheb := (div_le_iff₀ lpos).1 (Chebyshev.pi_ge X)
  have sufficient : (2*(n:ℝ)+2)*log X ≤ (X:ℝ)*log 2-log ((X:ℝ)+1) := calc
    _ ≤ (2*(n:ℝ)+2)*(4*L) := by gcongr
    _ ≤ (X:ℝ)/2 - (log 2+4*L) := by
      rw [xr]
      nlinarith [mul_nonneg npos.le (sub_nonneg.mpr clo),mul_nonneg (show 0≤(n:ℝ)-1 by linarith) (show 0≤L-1 by linarith),Real.log_two_lt_d9]
    _ ≤ (X:ℝ)*log 2-log ((X:ℝ)+1) := by
      nlinarith [mul_nonneg (show 0≤(X:ℝ) by positivity) (show 0≤log 2-1/2 by linarith [Real.log_two_gt_d9])]
  constructor
  · exact_mod_cast (le_of_mul_le_mul_right (sufficient.trans cheb) lpos)
  · change log (X:ℝ) ≤ L+log L+log 384
    have hu : (X:ℝ) ≤ 384*(n:ℝ)*L := by
      rw [xr]
      nlinarith [mul_nonneg npos.le (show 0≤3*L-((c:ℝ)+1) by linarith)]
    have hlog := Real.log_le_log (by linarith : 0<(X:ℝ)) hu
    rw [Real.log_mul (by positivity) (by linarith), Real.log_mul (by norm_num) npos.ne'] at hlog
    dsimp [L] at *
    linarith

open Real in
theorem log_bounds (n : ℕ) (hn : 128 ≤ n) :
    (n:ℝ)*log n-n ≤ log (a n) ∧
      log (a n) ≤ (n:ℝ)*log n+n*(log (log n)+log 384+log 4) := by
  obtain ⟨enough, small⟩ := enough_primes n hn
  obtain ⟨lower,upper⟩ := minimum_bounds (by omega : 0 < n) enough
  have az : 0 < a n := (Nat.factorial_pos n).trans_le lower
  have npos : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  have nr : (1:ℝ)≤n := by exact_mod_cast (by omega : 1≤n)
  have fac := Stirling.le_log_factorial_stirling (by omega : n ≠ 0)
  have lf := Real.log_le_log (by positivity : 0<(n.factorial:ℝ)) (show (n.factorial:ℝ)≤a n by exact_mod_cast lower)
  have upper' := Real.log_le_log (by exact_mod_cast az : (0:ℝ)<a n) (show (a n:ℝ)≤(4*(128*n*(⌈log (n:ℝ)⌉₊+1))^n : ℕ) by exact_mod_cast upper)
  constructor
  · linarith [Real.log_nonneg nr,Real.log_nonneg (show 1≤2*Real.pi by linarith [Real.pi_gt_three])]
  · rw [Nat.cast_mul,Nat.cast_ofNat,Nat.cast_pow, Real.log_mul (by norm_num) (by positivity),Real.log_pow] at upper'
    nlinarith [mul_le_mul_of_nonneg_left small npos.le,
      mul_nonneg (sub_nonneg.mpr nr) (Real.log_nonneg (show (1:ℝ)≤4 by norm_num))]

open Real in
theorem growth : Tendsto (fun n : ℕ => log (a n) / ((n:ℝ)*log n)) atTop (𝓝 1) := by
  have L : Tendsto (fun n : ℕ => log (n:ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have invL : Tendsto (fun n : ℕ => (log (n:ℝ))⁻¹) atTop (𝓝 0) := L.inv_tendsto_atTop
  have logL : Tendsto (fun n : ℕ => log (log (n:ℝ))/log n) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp L
  have lo : Tendsto (fun n : ℕ => 1-(log (n:ℝ))⁻¹) atTop (𝓝 1) := by simpa using tendsto_const_nhds.sub invL
  have up : Tendsto (fun n : ℕ => 1+log (log (n:ℝ))/log n+(log 384+log 4)*(log (n:ℝ))⁻¹) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.add logL).add (invL.const_mul (log 384+log 4))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' lo up
  · filter_upwards [eventually_ge_atTop 128] with n hn
    obtain ⟨a,_⟩ := log_bounds n hn
    have n1 : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
    have l := Real.log_pos n1
    rw [le_div_iff₀ (mul_pos (by linarith) l)]
    field_simp [l.ne'] at *
    nlinarith
  · filter_upwards [eventually_ge_atTop 128] with n hn
    obtain ⟨_,a⟩ := log_bounds n hn
    have n1 : (1:ℝ)<n := by exact_mod_cast (by omega : 1<n)
    have l := Real.log_pos n1
    rw [div_le_iff₀ (mul_pos (by linarith) l)]
    field_simp [l.ne'] at *
    nlinarith

/-- For every rank at least two, the full conjectured factor conditions can
hold simultaneously for squarefree candidates with every odd prime divisor
arbitrarily large. The common modulus is 2^n-1. -/
theorem squarefree_candidates (n B : ℕ) (hn : 2 ≤ n) :
    ∃ m > B, Eligible n m ∧ Squarefree m ∧
      ∀ p ∈ oddPF m, B < p ∧ 1 < m/p-1 ∧ ¬(m/p-1).Prime ∧ (m/p-1).minFac < p := by
  let d := 2^n-1
  have twoN : 4 ≤ 2^n := Nat.pow_le_pow_right (by decide : 0 < 2) hn
  have d2 : 2 < d := by dsimp [d]; omega
  have evenPower : 2 ∣ 2^n := dvd_pow_self _ (by omega)
  have cop : Nat.Coprime 2 d := by rw [Nat.prime_two.coprime_iff_not_dvd]; dsimp [d]; omega
  let pool := {p : ℕ | max B d < p ∧ p.Prime ∧ p ≡ 2 [MOD d]}
  have infinite : pool.Infinite := by
    apply Set.infinite_of_forall_exists_gt
    intro k
    obtain ⟨p,hp,pr,cong⟩ := Nat.forall_exists_prime_gt_and_modEq (max k (max B d)) (by omega : d ≠ 0) cop
    exact ⟨p,⟨lt_of_le_of_lt (le_max_right _ _) hp,pr,cong⟩,lt_of_le_of_lt (le_max_left _ _) hp⟩
  obtain ⟨s,hs,sz⟩ := infinite.exists_subset_card_eq n
  have data {p} (hp : p ∈ s) : max B d < p ∧ p.Prime ∧ p ≡ 2 [MOD d] := hs hp
  have fresh : 2 ∉ s := by intro h; have := (data h).1; omega
  let A := insert 2 s
  let m := ∏ p ∈ A, p
  have primes {p} (hp : p ∈ A) : p.Prime := by
    rcases mem_insert.mp hp with rfl | mem
    · exact Nat.prime_two
    · exact (data mem).2.1
  have pos : 0 < m := prod_pos (fun p hp => (primes hp).pos)
  have fac : m.primeFactors=A := Nat.primeFactors_prod (fun p hp => primes hp)
  have odds : oddPF m=s := by
    unfold oddPF
    rw [fac]
    ext p
    change (p ∈ (insert 2 s).filter _ ↔ p ∈ s)
    simp only [mem_filter,mem_insert]
    constructor
    · rintro ⟨h,ne⟩
      exact h.resolve_left ne
    · intro h
      exact ⟨Or.inr h,fun eq => fresh (eq ▸ h)⟩
  have square : Squarefree m := by
    apply Finset.squarefree_prod_of_pairwise_isCoprime
    · intro p hp q hq neq
      exact Nat.coprime_iff_isRelPrime.mp ((Nat.coprime_primes (primes hp) (primes hq)).mpr neq)
    · exact fun p hp => (primes hp).squarefree
  have rep (p : ℕ) (hp : p ∈ s) : m/p ≡ 1 [MOD d] ∧ d < m/p-1 := by
    let R := s.erase p
    let Q := ∏ q ∈ R, q
    have ms : m=p*(2*Q) := by
      change (∏ q ∈ insert 2 s, q) = _
      rw [prod_insert fresh,← Finset.mul_prod_erase s (fun q : ℕ => q) hp]
      change 2*(p*Q)=_
      ring
    have quot : m/p=2*Q := by simp [ms,(data hp).2.1.ne_zero]
    have count : R.card=n-1 := by simp [R,Finset.card_erase_of_mem hp,sz]
    have qp : 0 < Q := prod_pos (fun q hq => (data (mem_of_mem_erase hq)).2.1.pos)
    have nonempty : R.Nonempty := card_pos.mp (by omega)
    obtain ⟨q,hq⟩ := nonempty
    have qle : q ≤ Q := Nat.le_of_dvd qp (Finset.dvd_prod_of_mem id hq)
    have qlarge := (data (mem_of_mem_erase hq)).1
    rw [quot]
    refine ⟨?_,by omega⟩
    have modQ : Q ≡ 2^(n-1) [MOD d] := by
      rw [← ZMod.natCast_eq_natCast_iff]
      change ((∏ q ∈ R,q : ℕ):ZMod d) = _
      push_cast
      calc
        (∏ q ∈ R,(q:ZMod d)) = ∏ _q ∈ R,(2:ZMod d) := by
          apply prod_congr rfl
          intro q hq
          exact_mod_cast (ZMod.natCast_eq_natCast_iff q 2 d).mpr (data (mem_of_mem_erase hq)).2.2
        _ = _ := by simp [count]
    have powid : 2*2^(n-1) = 2^n := by
      rw [← pow_succ',Nat.sub_add_cancel (by omega : 1≤n)]
    exact (modQ.mul_left 2).trans (powid ▸ Nat.modEq_sub (by omega : 1≤2^n))
  have even : Even m := by
    change Even (∏ p ∈ insert 2 s,p)
    rw [prod_insert fresh]; exact Even.mul_right (by decide) _
  obtain ⟨p,hp⟩ := card_pos.mp (show 0<s.card by omega)
  have gt := (data hp).1
  have pm : p ∣ m := Finset.dvd_prod_of_mem id (mem_insert_of_mem hp : p ∈ A)
  refine ⟨m,lt_of_lt_of_le (lt_of_le_of_lt (le_max_left _ _) gt) (Nat.le_of_dvd pos pm),⟨even,by rw [odds,sz],?_⟩,square,?_⟩
  · intro p hp
    rw [odds] at hp
    obtain ⟨mod,_⟩ := rep p hp
    have div : p ∣ m := Finset.dvd_prod_of_mem id (mem_insert_of_mem hp : p ∈ A)
    apply good_of_mod (by omega : 1<d) (lt_of_le_of_lt (le_max_right _ _) (data hp).1)
    simpa [Nat.div_mul_cancel div] using mod.mul_right p
  · intro p hp
    rw [odds] at hp
    obtain ⟨mod,big⟩ := rep p hp
    have hpos : 1 ≤ m / p := by omega
    have divisor := (Nat.modEq_iff_dvd' hpos).mp mod.symm
    have pd := (data hp).1
    refine ⟨lt_of_le_of_lt (le_max_left _ _) pd,by omega,?_,?_⟩
    · intro pr
      rcases pr.eq_one_or_self_of_dvd d divisor with h | h <;> omega
    · exact (Nat.minFac_le_of_dvd (by omega : 2≤d) divisor).trans_lt (lt_of_le_of_lt (le_max_right _ _) pd)

end ExtremalPrimeDivisors
