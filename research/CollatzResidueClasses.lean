import OMAReductions.R_oeis_a242030_R1
import OMAReductions.R_oeis_a242030_R2
import FormalConjectures.Wikipedia.CollatzConjecture

/-!
For A242030, each arithmetic progression with difference 2^k 3^e already
implies the full ordinary Collatz conjecture. We verify the corresponding
ordinary Collatz result directly, a special case of the
sufficiency theorem of Kenneth M. Monks, “The Sufficiency of Arithmetic
Progressions for the 3x+1 Conjecture” (2006), Theorem 1.1
(https://monks.scranton.edu/content/pubs/SufficiencyRev4.pdf). The affine conjugacy
used for A242030 is from the project's reduction R2.
-/

namespace CollatzResidueClasses

open CollatzConjecture OMA.S_oeis_a242030

def Hits (n : ℕ) : Prop := ∃ k : ℕ, collatzStep^[k] n = 1

private theorem hits_step (n : ℕ) : Hits n ↔ Hits (collatzStep n) := by
  constructor
  · rintro ⟨k, hk⟩
    cases k with
    | zero =>
      change n = 1 at hk
      subst n
      exact ⟨2, by decide⟩
    | succ k => exact ⟨k, hk⟩
  · rintro ⟨k, hk⟩
    exact ⟨k + 1, hk⟩

private theorem hits_double (n : ℕ) : Hits (2*n) ↔ Hits n := by
  simpa [collatzStep, Nat.even_iff] using hits_step (2*n)

private theorem hits_scale (k n : ℕ) : Hits (2^k*n) ↔ Hits n := by
  induction k with
  | zero => simp
  | succ k ih => simpa [pow_succ', mul_assoc] using (hits_double (2^k*n)).trans ih

private def profile : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, u, b => (u,b)
  | k+1, u, b =>
    if b % 2 = 0 then profile k u (b/2)
    else profile k (3*u) ((3*b+1)/2)

/-- After the prescribed parity steps the image of an arithmetic progression
is another arithmetic progression, with no restriction on its parameter. -/
private theorem hits_profile (k u b a : ℕ) :
    Hits (2^k*u*a+b) ↔ Hits ((profile k u b).1*a + (profile k u b).2) := by
  induction k generalizing u b with
  | zero => simp [profile]
  | succ k ih =>
    let t := 2^k*u*a
    have heq : 2^(k+1)*u*a+b = 2*t+b := by dsimp [t]; ring
    rw [heq]
    by_cases h : b % 2 = 0
    · simp only [profile, if_pos h]
      have hs : collatzStep (2*t+b) = t+b/2 := by
        simp only [collatzStep, Nat.even_iff]
        split <;> omega
      apply (hits_step _).trans
      rw [hs]
      exact ih u (b/2)
    · simp only [profile, if_neg h]
      have hs : collatzStep (2*t+b) = 2*(2^k*(3*u)*a+(3*b+1)/2) := by
        have ha : 2^k*(3*u)*a = 3*t := by dsimp [t]; ring
        rw [ha]
        simp only [collatzStep, Nat.even_iff]
        split <;> omega
      apply (hits_step _).trans
      rw [hs]
      exact (hits_double _).trans (ih (3*u) ((3*b+1)/2))


private theorem scale_three_power (d x y : ℕ) (hx : x%3 ≠ 0) (hy : y%3 ≠ 0) :
    ∃ k : ℕ, 2^k*x ≡ y [MOD 3^d] := by
  cases d with
  | zero => exact ⟨0, by simp [Nat.ModEq]; omega⟩
  | succ n =>
    have hn : 1 < 3^(n+1) := one_lt_pow₀ (by decide) (by omega)
    have : Fact (1 < 3^(n+1)) := ⟨hn⟩
    let R := ZMod (3^(n+1))
    have cop {a : ℕ} (h : a%3≠0) : a.Coprime (3^(n+1)) := by
      apply Nat.Coprime.pow_right
      exact (Nat.Prime.coprime_iff_not_dvd (by decide : Nat.Prime 3)).mpr (by omega) |>.symm
    let u : Rˣ := ZMod.unitOfCoprime 2 (cop (by decide))
    have hu : (u : R) = 2 := by simp [u, ZMod.coe_unitOfCoprime]
    have hminus : orderOf (-2 : R) = 3^n := by
      simpa only [Int.cast_neg, Int.cast_one, mul_neg, mul_one, Nat.cast_ofNat,
        show (1+( -(3:R))) = -2 by ring] using
        ZMod.orderOf_one_add_mul_prime (p:=3) (by decide) (by decide) (-1) (by decide) n
    have hneg : orderOf (-1 : R) = 2 := by
      have hne : 3^(n+1) ≠ 2 := by rw [pow_succ]; omega
      simp only [orderOf_neg_one, R, ZMod.ringChar_zmod_n, if_neg hne]
    have huord : orderOf u = Nat.card Rˣ := by
      rw [← orderOf_injective _ Units.coeHom_injective u, Units.coeHom_apply, hu]
      rw [show (2:R)=(-2)*(-1) by ring, (Commute.all _ _).orderOf_mul_eq_mul_orderOf_of_coprime]
      · rw [hminus,hneg,Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,
            Nat.totient_prime_pow_succ (by decide : Nat.Prime 3)]
      · rw [hminus, hneg]
        exact Nat.Coprime.pow_left _ (by decide)
    have htop : Subgroup.zpowers u = ⊤ := by
      apply (Subgroup.card_eq_iff_eq_top _).mp
      simpa only [Nat.card_zpowers] using huord
    let ux : Rˣ := ZMod.unitOfCoprime x (cop hx)
    let uy : Rˣ := ZMod.unitOfCoprime y (cop hy)
    have hmem : uy/ux ∈ Subgroup.zpowers u := htop ▸ Subgroup.mem_top _
    obtain ⟨k,hk⟩ := (isOfFinOrder_of_finite u).mem_powers_iff_mem_zpowers.mpr hmem
    change u^k=uy/ux at hk
    have hh : u^k*ux=uy := by rw [hk]; simp
    refine ⟨k, (ZMod.natCast_eq_natCast_iff _ _ _).mp ?_⟩
    simpa [ux,uy, hu, ZMod.coe_unitOfCoprime] using congrArg (fun z : Rˣ => (z:R)) hh

/-- A positive Collatz orbit can always advance to a positive term coprime to 3. -/
private theorem from_units (h : ∀ m : ℕ, m%3 ≠ 0 → Hits m) :
    ∀ n : ℕ, 0 < n → Hits n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases he : n%2 = 0
    · have eqn : 2*(n/2) = n := by omega
      have hn' := (hits_double (n/2)).mpr (ih (n/2) (by omega) (by omega))
      rwa [eqn] at hn'
    · apply (hits_step n).mpr
      apply h
      simp only [collatzStep, Nat.even_iff, if_neg he]
      omega

private theorem profile_slope (k e b : ℕ) :
    ∃ d : ℕ, (profile k (3^e) b).1=3^d := by
  induction k generalizing e b with
  | zero => exact ⟨e, rfl⟩
  | succ k ih =>
    simp only [profile]
    split
    · exact ih e _
    · simpa only [pow_succ'] using ih (e+1) ((3*b+1)/2)

/-- A sufficiently large power-of-two multiple of any unit modulo 3 can
be chosen in any prescribed unit class modulo a power of 3. -/
private theorem meets_unit (e c m : ℕ) (hc : c%3≠0) (hm : m%3≠0) :
    ∃ a : ℕ, Hits (3^e*a+c) ↔ Hits m := by
  let M := 4^c*m
  have res : 4^c ≡ 1 [MOD 3] := by
    simpa using (show 4 ≡ 1 [MOD 3] by decide).pow c
  have hMu : M%3≠0 := by
    have hh := res.mul_right m
    change (4^c*m)%3=(1*m)%3 at hh
    dsimp [M]
    rwa [hh,one_mul]
  obtain ⟨k,hk⟩ := scale_three_power e M c hMu hc
  have hmpos : 0 < m := by omega
  have ht : c < M := lt_of_lt_of_le (Nat.lt_pow_self (by decide : 1<4))
    (Nat.le_mul_of_pos_right _ hmpos)
  have hlo : M ≤ 2^k*M := Nat.le_mul_of_pos_left _ (Nat.two_pow_pos k)
  obtain ⟨a,ha⟩ := (Nat.modEq_iff_dvd' (show c ≤ 2^k*M by omega)).mp hk.symm
  have heq : 2^k*M=3^e*a+c := by omega
  refine ⟨a, ?_⟩
  rw [← heq]
  have hM : M = 2^(2*c)*m := by dsimp [M]; rw [pow_mul]; rfl
  rw [hM]
  exact (hits_scale k _).trans (hits_scale (2*c) m)

/-- Given any ordinary Collatz starting value coprime to 3, every
progression of difference 2^k 3^e contains starts with equivalent
convergence behavior, beyond any prescribed parameter. -/
theorem progression_witness (k e b m L : ℕ) (hm : m%3≠0) :
    ∃ a : ℕ, L ≤ a ∧ (Hits (2^k*3^e*a+b) ↔ Hits m) := by
  let B := 2^k*3^e*L+b
  let p := profile k (3^e) B
  obtain ⟨d,hd⟩ := profile_slope k e B
  change p.1=3^d at hd
  let v := if p.2%2 = 0 then 1 else 0
  let s := 3^d*v+p.2
  have hp : (3^d)%2=1 := Nat.odd_iff.mp ((by decide : Odd 3).pow)
  have hs : s%2≠0 := by
    dsimp [s,v]
    split <;> simp_all; omega
  let c := (3*s+1)/2
  have hc : c%3≠0 := by dsimp [c]; omega
  obtain ⟨a,ha⟩ := meets_unit (d+1) c m hc hm
  refine ⟨2*a+v+L, by omega, ?_⟩
  have hi := hits_profile k (3^e) B (2*a+v)
  change _ ↔ Hits (p.1*(2*a+v)+p.2) at hi
  rw [hd] at hi
  have hj := hits_profile 1 (3^d) s a
  simp only [profile, if_neg hs, pow_one] at hj
  change _ ↔ Hits (3*3^d*a+c) at hj
  rw [pow_succ'] at ha
  have h1 : 2^k*3^e*(2*a+v+L)+b=2^k*3^e*(2*a+v)+B := by dsimp [B]; ring
  have h2 : 3^d*(2*a+v)+p.2=2*3^d*a+s := by dsimp [s]; ring
  rw [h1]
  exact hi.trans (h2 ▸ hj.trans ha)

theorem ordinary_progression_suffices (k e b : ℕ)
    (h : ∀ a : ℕ, 0<a → Hits (2^k*3^e*a+b)) : ∀ n : ℕ, 0<n → Hits n := by
  apply from_units
  intro m hm
  obtain ⟨a,ha,hh⟩ := progression_witness k e b m 1 hm
  exact hh.mp (h a ha)

/-- Each of these progressions also contains arbitrarily large starting
values whose convergence is unconditional. -/
theorem ordinary_progression_has_hits (k e b L : ℕ) :
    ∃ a : ℕ, L ≤ a ∧ Hits (2^k*3^e*a+b) := by
  obtain ⟨a,ha,hh⟩ := progression_witness k e b 1 L (by decide)
  exact ⟨a,ha,hh.mpr ⟨0,rfl⟩⟩

private theorem conjugacy (n : ℕ) : f (3*n+2) = 3*collatzStep n+2 := by
  simp only [f, collatzStep, Nat.even_iff]
  split <;> split <;> omega

private theorem conjugacy_iter (k n : ℕ) : f^[k] (3*n+2) = 3*collatzStep^[k] n+2 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih, conjugacy]

def VariantHits (x : ℕ) : Prop := ∃ k : ℕ, f^[k] x=8

private theorem variant_step (x : ℕ) : VariantHits x ↔ VariantHits (f x) := by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero =>
      change x=8 at hk
      subst x
      exact ⟨2, by decide⟩
    | succ k => exact ⟨k,hk⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+1,hk⟩

private theorem embedded_hits (n : ℕ) : VariantHits (3*n+2) ↔ Hits n := by
  constructor
  · rintro ⟨k,hk⟩
    rw [conjugacy_iter] at hk
    have h2 : collatzStep^[k] n=2 := by omega
    exact ⟨k+1, by rw [Function.iterate_succ_apply',h2]; decide⟩
  · rintro ⟨k,hk⟩
    exact ⟨2+k, by rw [Function.iterate_add_apply,conjugacy_iter,hk]; decide⟩

/-- On a subprogression, repeated even steps followed by one odd step land
in the affine image of an ordinary Collatz progression. -/
private theorem variant_progression_enters (M b : ℕ) (hb : 2<b) :
    ∃ j c : ℕ, ∀ a : ℕ, VariantHits (M*(2^j*a)+b) ↔ Hits (2*M*a+c) := by
  induction b using Nat.strong_induction_on with
  | h b ih =>
    by_cases he : b%2=0
    · obtain ⟨j,c,hj⟩ := ih (b/2+1) (by omega) (by omega)
      refine ⟨j+1,c,fun a => ?_⟩
      have hh : M*(2^(j+1)*a)+b=2*(M*(2^j*a))+b := by ring
      rw [hh]
      apply (variant_step _).trans
      have hf : f (2*(M*(2^j*a))+b)=M*(2^j*a)+(b/2+1) := by
        unfold f
        split <;> omega
      rw [hf]
      exact hj a
    · refine ⟨1,b-1,fun a => ?_⟩
      apply (variant_step _).trans
      have hf : f (M*(2^1*a)+b) = 3*(2*M*a+(b-1))+2 := by
        have h : M*(2^1*a)=2*(M*a) := by ring
        rw [h, show 2*M*a=2*(M*a) by ring]
        unfold f
        split <;> omega
      rw [hf]
      exact embedded_hits _

/-- Every A242030 progression with difference 2^k 3^e contains starts
with the same convergence behavior as any specified ordinary start
coprime to 3, at arbitrarily large parameters. -/
theorem variant_progression_witness (k e b m L : ℕ) (hm : m%3≠0) :
    ∃ a : ℕ, L ≤ a ∧ 2<2^k*3^e*a+b ∧ (VariantHits (2^k*3^e*a+b) ↔ Hits m) := by
  let M := 2^k*3^e
  let B := M*(L+3)+b
  have hM : 0 < M := by dsimp [M]; positivity
  have hB : 2<B := by dsimp [B]; nlinarith
  obtain ⟨j,c,hj⟩ := variant_progression_enters M B hB
  obtain ⟨t,_,ht⟩ := progression_witness (k+1) e c m 0 hm
  have hcoef : 2^(k+1)*3^e=2*M := by dsimp [M]; ring
  rw [hcoef] at ht
  refine ⟨2^j*t+(L+3), by omega, ?_⟩
  have heq : 2^k*3^e*(2^j*t+(L+3))+b = M*(2^j*t)+B := by dsimp [B,M]; ring
  rw [heq]
  exact ⟨by omega, (hj t).trans ht⟩

theorem variant_progression_iff_collatz (k e b : ℕ) :
    (∀ a : ℕ, 2<2^k*3^e*a+b → VariantHits (2^k*3^e*a+b)) ↔
      (∀ n : ℕ, 0<n → Hits n) := by
  constructor
  · intro h
    apply from_units
    intro m hm
    obtain ⟨a,_,ha,hh⟩ := variant_progression_witness k e b m 0 hm
    exact hh.mp (h a ha)
  · intro h a ha
    exact (OMA.R_oeis_a242030_R2.equivalent_to_collatz.mpr h) _ ha

theorem variant_progression_has_hits (k e b L : ℕ) :
    ∃ a : ℕ, L ≤ a ∧ 2<2^k*3^e*a+b ∧ VariantHits (2^k*3^e*a+b) := by
  obtain ⟨a,ha,hx,hh⟩ := variant_progression_witness k e b 1 L (by decide)
  exact ⟨a,ha,hx,hh.mpr ⟨0,rfl⟩⟩

/-- Failure of Collatz would supply arbitrarily large counterexamples in
every one of the indicated progressions of A242030. -/
theorem variant_counterexamples (hf : ¬ (∀ n : ℕ, 0<n → Hits n)) (k e b L : ℕ) :
    ∃ a : ℕ, L ≤ a ∧ 2<2^k*3^e*a+b ∧ ¬ VariantHits (2^k*3^e*a+b) := by
  classical
  have hn : ¬ (∀ m : ℕ, m%3≠0 → Hits m) := fun h => hf (from_units h)
  push Not at hn
  obtain ⟨m,hm,hno⟩ := hn
  obtain ⟨a,ha,hx,hh⟩ := variant_progression_witness k e b m L hm
  exact ⟨a,ha,hx,fun h => hno (hh.mp h)⟩

/-- After eight steps from 16a+15 the trajectory has reached
3(27a+26)+2. None of the preceding eight terms equals 8. -/
private theorem prefix_eight (a : ℕ) :
    f^[8] (16*a+15) = 3*(27*a+26)+2 ∧
    ∀ i : Fin 8, f^[i.val] (16*a+15) ≠ 8 := by
  have E {u v : ℕ} (h : u%2=0) (hh : u/2+1=v) : f u=v := by simp [f,h,hh]
  have O {u v : ℕ} (h : u%2≠0) (hh : 3*u-1=v) : f u=v := by simp [f,h,hh]
  have s1 : f (16*a+15)=48*a+44 := O (by omega) (by omega)
  have s2 : f (48*a+44)=24*a+23 := E (by omega) (by omega)
  have s3 : f (24*a+23)=72*a+68 := O (by omega) (by omega)
  have s4 : f (72*a+68)=36*a+35 := E (by omega) (by omega)
  have s5 : f (36*a+35)=108*a+104 := O (by omega) (by omega)
  have s6 : f (108*a+104)=54*a+53 := E (by omega) (by omega)
  have s7 : f (54*a+53)=162*a+158 := O (by omega) (by omega)
  have s8 : f (162*a+158)=81*a+80 := E (by omega) (by omega)
  constructor
  · change f (f (f (f (f (f (f (f (16*a+15))))))))=_
    rw [s1,s2,s3,s4,s5,s6,s7,s8]
    omega
  · intro i
    fin_cases i <;> simp only [Function.iterate_succ_apply',
      Function.iterate_zero_apply, s1,s2,s3,s4,s5,s6,s7] <;> omega

private theorem powers_halve (k j : ℕ) :
    f^[j] (3*2^(k+j+1)+2)=3*2^(k+1)+2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    have h : f (3*2^(k+(j+1)+1)+2)=3*2^(k+j+1)+2 := by
      rw [show k+(j+1)+1=(k+j+1)+1 by omega, pow_succ]
      simp only [f]
      split <;> omega
    rw [h,ih]

/-- An explicit infinite family in the assigned class. For each t the
start x=(2^(18t+13)-11)/27 first hits 8 after exactly 18t+16 steps. -/
theorem explicit_first_hit (t : ℕ) : ∃ x : ℕ,
    27*x+11=2^(18*t+13) ∧ x%16=15 ∧ f^[18*t+16] x=8 ∧
    ∀ j : ℕ, j<18*t+16 → f^[j] x≠8 := by
  have hex : ∃ a : ℕ, 27*a+26=2^(18*t+9) := by
    induction t with
    | zero => exact ⟨18,by decide⟩
    | succ t ih =>
      obtain ⟨a,ha⟩ := ih
      refine ⟨262144*a+252434, ?_⟩
      rw [show 18*(t+1)+9=(18*t+9)+18 by omega, pow_add, ← ha]
      omega
  obtain ⟨a,ha⟩ := hex
  refine ⟨16*a+15, ?_, by omega, ?_, ?_⟩
  · rw [show 18*t+13=(18*t+9)+4 by omega, pow_add, ← ha]
    omega
  · rw [show 18*t+16=(18*t+8)+8 by omega, Function.iterate_add_apply,
        (prefix_eight a).1,ha]
    simpa using powers_halve 0 (18*t+8)
  · intro j hj
    by_cases h : j<8
    · exact (prefix_eight a).2 ⟨j,h⟩
    · let i := j-8
      let k := 18*t+8-i
      have hsum : k+i+1=18*t+9 := by dsimp [k,i]; omega
      have hk : 1≤k := by dsimp [k,i]; omega
      rw [show j=i+8 by dsimp [i]; omega,Function.iterate_add_apply,(prefix_eight a).1,ha,
        ← hsum,powers_halve]
      have hp : 4 ≤ 2^(k+1) := by
        exact (Nat.pow_le_pow_right (by decide : 0<2) (show 2≤k+1 by omega))
      omega


/-- Every single residue modulo 16 suffices for the ordinary conjecture. -/
theorem class_iff_collatz (r : Fin 16) :
    (∀ x : ℕ, 2 < x → x % 16 = r.val → VariantHits x) ↔
      (∀ n : ℕ, 0 < n → Hits n) := by
  constructor
  · intro h
    apply (variant_progression_iff_collatz 4 0 r.val).mp
    intro a ha
    apply h _ ha
    have := r.isLt
    change (16*a+r.val)%16=r.val
    omega
  · intro h x hx _
    exact (OMA.R_oeis_a242030_R2.equivalent_to_collatz.mpr h) _ hx

theorem h1_iff_collatz : OMA.R_oeis_a242030_R1.H1 ↔ (∀ n : ℕ, 0<n → Hits n) :=
  class_iff_collatz 3

theorem h2_iff_collatz : OMA.R_oeis_a242030_R1.H2 ↔ (∀ n : ℕ, 0<n → Hits n) :=
  class_iff_collatz 7

theorem h3_iff_collatz : OMA.R_oeis_a242030_R1.H3 ↔ (∀ n : ℕ, 0<n → Hits n) :=
  class_iff_collatz 15

end CollatzResidueClasses
