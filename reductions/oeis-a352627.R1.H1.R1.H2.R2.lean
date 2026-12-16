import OMAReductions.R_oeis_a352627_R1_H1_R1

-- Reduction oeis-a352627.R1.H1.R1.H2.R2 of step oeis-a352627.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a352627_R1_H1_R1_H2_R2

open Nat Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/reductions/oeis-a352627.R2.lean#L51-L300 (via LTS Wiki)
set_option maxHeartbeats 0 in
private theorem nat_rep_iff (n : ℕ) : (∃ a b : ℕ, a^2+2*b^2=n) ↔
    ∀ p∈n.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p n) := by
  let Rep (n : ℕ) : Prop := ∃ a b : ℤ, a^2+2*b^2=(n:ℤ)

  have rep_mul {m n : ℕ} (hm : Rep m) (hn : Rep n) : Rep (m*n) := by
    obtain ⟨a,b,ha⟩ := hm
    obtain ⟨c,d,hc⟩ := hn
    refine ⟨a*c-2*b*d,a*d+b*c,?_⟩
    calc
      (a*c-2*b*d)^2+2*(a*d+b*c)^2=(a^2+2*b^2)*(c^2+2*d^2) := by ring
      _ = (↑(m*n):ℤ) := by rw [ha,hc]; push_cast; rfl

  have rep_sq (n : ℕ) : Rep (n^2) := ⟨n,0,by push_cast; ring⟩

  have centered (a : ℤ) (m : ℕ) (hm : 0 < m) :
      ∃ r q : ℤ, a=r+(m:ℤ)*q ∧ -(m:ℤ) ≤ 2*r ∧ 2*r ≤ m := by
    let x := a%(m:ℤ)
    let q := a/(m:ℤ)
    have hm' : 0 < (m:ℤ) := by exact_mod_cast hm
    have hx0 : 0 ≤ x := Int.emod_nonneg _ (by omega)
    have hxm : x < m := Int.emod_lt_of_pos _ hm'
    have he : x+(m:ℤ)*q=a := Int.emod_add_mul_ediv a m
    by_cases h : 2*x ≤ m
    · exact ⟨x,q,he.symm,by omega,h⟩
    · refine ⟨x-(m:ℤ),q+1,?_,by omega,by omega⟩
      linarith

  have prime_rep (p : ℕ) (hp : p.Prime)
      (hgood : p=2 ∨ p%8=1 ∨ p%8=3) : Rep p := by
    classical
    rcases hgood with rfl|hgood
    · exact ⟨0,1,by norm_num⟩
    have hp2 : p≠2 := by intro h; subst h; norm_num at hgood
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    letI : Fact p.Prime := ⟨hp⟩
    obtain ⟨z,hz⟩ := (ZMod.exists_sq_eq_neg_two_iff hp2).mpr hgood
    let r := z.val
    have hrp : r < p := ZMod.val_lt z
    have hrz : (r:ZMod p)=z := ZMod.natCast_zmod_val z
    have hdiv : p∣r^2+2 := by
      apply (ZMod.natCast_eq_zero_iff _ _).mp
      push_cast
      rw [hrz,pow_two,←hz]
      ring
    obtain ⟨v,hv⟩ := hdiv
    have hr0 : 0 < r := by
      by_contra! h
      have he : r=0 := by omega
      rw [he] at hv
      norm_num at hv
      have hle := Nat.le_of_dvd (by decide : 0 < 2) (show p∣2 from ⟨v,hv⟩)
      omega
    have hlt : r^2+2 < p^2 := by
      have h1 := Nat.pow_le_pow_left (show r+1 ≤ p by omega) 2
      nlinarith
    have hvpos : 0 < v := by
      by_contra! hh
      have : v=0 := by omega
      simp [this] at hv
    have hvlt : v < p := by
      by_contra! hh
      have h := Nat.mul_le_mul_left p hh
      nlinarith
    have hex : ∃ m : ℕ, 0 < m ∧ m < p ∧ ∃ a b : ℤ, a^2+2*b^2=(m:ℤ)*p := by
      refine ⟨v,hvpos,hvlt,r,1,?_⟩
      have hh : (r:ℤ)^2+2=(p:ℤ)*v := by exact_mod_cast hv
      nlinarith
    let m := Nat.find hex
    obtain ⟨hm,hm',a,b,hab⟩ := Nat.find_spec hex
    change 0 < m at hm
    change m < p at hm'
    change a^2+2*b^2=(m:ℤ)*p at hab
    by_cases hm1 : m=1
    · exact ⟨a,b,by simpa [hm1] using hab⟩
    have hmz : 0 < (m:ℤ) := by exact_mod_cast hm
    obtain ⟨r,u,har,hra,hrb⟩ := centered a m hm
    obtain ⟨s,v,hbs,hsa,hsb⟩ := centered b m hm
    have hdiff : a^2+2*b^2 = r^2+2*s^2+
        (m:ℤ)*(2*r*u+(m:ℤ)*u^2+4*s*v+2*(m:ℤ)*v^2) := by
      rw [har,hbs]
      ring
    obtain ⟨q,hq⟩ : (m:ℤ)∣r^2+2*s^2 := by
      refine ⟨(p:ℤ)-(2*r*u+(m:ℤ)*u^2+4*s*v+2*(m:ℤ)*v^2),?_⟩
      nlinarith [hdiff,hab]
    have hrs : r≠0 ∨ s≠0 := by
      by_contra! h
      have ha : a=(m:ℤ)*u := by rw [har,h.1]; ring
      have hb : b=(m:ℤ)*v := by rw [hbs,h.2]; ring
      have e : (m:ℤ)*((m:ℤ)*(u^2+2*v^2))=(m:ℤ)*p := by
        calc
          _ = a^2+2*b^2 := by rw [ha,hb]; ring
          _ = _ := hab
      have ee : (m:ℤ)*(u^2+2*v^2)=(p:ℤ) := mul_left_cancel₀ (ne_of_gt hmz) e
      have hd : m∣p := Int.natCast_dvd_natCast.mp ⟨_,ee.symm⟩
      rcases hp.eq_one_or_self_of_dvd m hd with h|h <;> omega
    have hnorm : 0 < r^2+2*s^2 := by
      rcases hrs with h|h
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg s]
      · nlinarith [sq_pos_of_ne_zero h,sq_nonneg r]
    have hqpos : 0 < q := by
      by_contra! h
      have hmul := mul_nonpos_of_nonneg_of_nonpos hmz.le h
      omega
    have hrr : 0 ≤ ((m:ℤ)-2*r)*((m:ℤ)+2*r) :=
      mul_nonneg (by omega) (by omega)
    have hss : 0 ≤ ((m:ℤ)-2*s)*((m:ℤ)+2*s) :=
      mul_nonneg (by omega) (by omega)
    have hlt' : r^2+2*s^2 < (m:ℤ)^2 := by
      nlinarith [sq_pos_of_pos hmz]
    have hq_lt : q < (m:ℤ) := by
      by_contra! h
      have hh := mul_le_mul_of_nonneg_left h hmz.le
      nlinarith
    have hqz : (q.toNat:ℤ)=q := Int.toNat_of_nonneg hqpos.le
    have hr' : r=a-(m:ℤ)*u := by linarith
    have hs' : s=b-(m:ℤ)*v := by linarith
    let A := (p:ℤ)-a*u-2*b*v
    let B := b*u-a*v
    have hx : a*r+2*b*s=(m:ℤ)*A := by
      rw [hr',hs']
      dsimp [A]
      linear_combination hab
    have hy : a*s-b*r=(m:ℤ)*B := by
      rw [hr',hs']
      dsimp [B]
      ring
    have he : (m:ℤ)^2*(A^2+2*B^2)=(m:ℤ)^2*((p:ℤ)*q) := by
      calc
        _ = ((m:ℤ)*A)^2+2*((m:ℤ)*B)^2 := by ring
        _ = (a*r+2*b*s)^2+2*(a*s-b*r)^2 := by rw [←hx,←hy]
        _ = (a^2+2*b^2)*(r^2+2*s^2) := by ring
        _ = _ := by rw [hab,hq]; ring
    have hnew : A^2+2*B^2=(p:ℤ)*q := mul_left_cancel₀ (by positivity) he
    have he' : A^2+2*B^2=(q.toNat:ℤ)*p := by rw [hqz]; linarith
    have hqnat : 0 < q.toNat := by omega
    have hqnatlt : q.toNat < m := by omega
    have hfind := Nat.find_min' hex ⟨hqnat,lt_trans hqnatlt hm',A,B,he'⟩
    change m ≤ q.toNat at hfind
    omega

  have rep_good_factors (n : ℕ)
      (h : ∀ p ∈ n.primeFactors, p=2 ∨ p%8=1 ∨ p%8=3) : Rep n := by
    induction n using Nat.recOnMul with
    | zero => exact ⟨0,0,by norm_num⟩
    | one => exact ⟨1,0,by norm_num⟩
    | prime p hp =>
      exact prime_rep p hp (h p (by simp [hp.primeFactors]))
    | mul a b iha ihb =>
      by_cases hz : a*b=0
      · rw [hz]; exact ⟨0,0,by norm_num⟩
      exact rep_mul (iha fun p hp => h p (Nat.primeFactors_mono (dvd_mul_right a b) hz hp))
        (ihb fun p hp => h p (Nat.primeFactors_mono (dvd_mul_left b a) hz hp))

  have rep_of_even_bad (n : ℕ)
      (h : ∀ p ∈ n.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p n)) : Rep n := by
    rcases Nat.eq_zero_or_pos n with rfl|hn
    · exact ⟨0,0,by norm_num⟩
    obtain ⟨a,b,ha,hb,he,hs⟩ := Nat.sq_mul_squarefree_of_pos hn
    rw [←he]
    apply rep_mul (rep_sq b)
    apply rep_good_factors a
    intro p hp
    have hprime := Nat.prime_of_mem_primeFactors hp
    have hmem : p∈n.primeFactors := Nat.primeFactors_mono ⟨b^2,by rw [←he,mul_comm]⟩ hn.ne' hp
    by_cases hp2 : p=2
    · exact Or.inl hp2
    have hodd := (Nat.Prime.mod_two_eq_one_iff_ne_two hprime).mpr hp2
    by_contra! hg
    have hbad : p%8=5 ∨ p%8=7 := by omega
    have hv := h p hmem hbad
    haveI : Fact p.Prime := ⟨hprime⟩
    have hf : a.factorization p=1 := by
      have hle := hs.natFactorization_le_one p
      have hge := (hprime.dvd_iff_one_le_factorization ha.ne').mp (Nat.dvd_of_mem_primeFactors hp)
      omega
    rw [Nat.factorization_def a hprime] at hf
    rw [←he,padicValNat.mul (by positivity) ha.ne',padicValNat.pow,hf] at hv
    obtain ⟨q,hq⟩ := hv
    omega

  have divisible_coords (p n : ℕ) (hp : p.Prime) (hbad : p%8=5 ∨ p%8=7)
      (a b : ℤ) (he : a^2+2*b^2=(n:ℤ)) (hd : p∣n) :
      (p:ℤ)∣a ∧ (p:ℤ)∣b := by
    letI : Fact p.Prime := ⟨hp⟩
    have hp2 : p≠2 := by intro h; subst h; norm_num at hbad
    have hcast : (n:ZMod p)=0 := (ZMod.natCast_eq_zero_iff _ _).mpr hd
    have eqz := congrArg (fun x : ℤ => (x:ZMod p)) he
    push_cast at eqz
    rw [hcast] at eqz
    have hzB : (b:ZMod p)=0 := by
      by_contra hB
      have hf : ((a:ZMod p)/(b:ZMod p))^2 = -2 := by
        field_simp [hB]
        linear_combination eqz
      have hsq : IsSquare (-2:ZMod p) := ⟨(a:ZMod p)/(b:ZMod p),by simpa [pow_two] using hf.symm⟩
      have hg := (ZMod.exists_sq_eq_neg_two_iff hp2).mp hsq
      omega
    have hzA : (a:ZMod p)=0 := by simpa [hzB] using eqz
    exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzA,
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hzB⟩

  have even_val_of_rep (p : ℕ) (hp : p.Prime) (hbad : p%8=5 ∨ p%8=7)
      (n : ℕ) (hr : Rep n) : Even (padicValNat p n) := by
    haveI : Fact p.Prime := ⟨hp⟩
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases Nat.eq_zero_or_pos n with rfl|hn
      · simp
      by_cases hd : p∣n
      · obtain ⟨a,b,he⟩ := hr
        obtain ⟨hda,hdb⟩ := divisible_coords p n hp hbad a b he hd
        obtain ⟨u,hu⟩ := hda
        obtain ⟨v,hv⟩ := hdb
        let m := (u^2+2*v^2).toNat
        have hmc : (m:ℤ)=u^2+2*v^2 := Int.toNat_of_nonneg (by positivity)
        have eqn : (n:ℤ)=(p:ℤ)^2*(m:ℤ) := by
          rw [←he,hu,hv,hmc]
          ring
        have en : n=p^2*m := by exact_mod_cast eqn
        have hm : 0 < m := by
          by_contra! h
          have hz : m=0 := Nat.le_zero.mp h
          rw [hz,mul_zero] at en
          omega
        have hp2 : 2 ≤ p := hp.two_le
        have hpsq : 2 ≤ p^2 := by nlinarith
        have hmul := Nat.mul_le_mul_right m hpsq
        have hlt : m < n := by omega
        have hev := ih m hlt ⟨u,v,hmc.symm⟩
        rw [en,padicValNat.mul (by positivity) hm.ne',padicValNat.prime_pow]
        exact (by decide : Even 2).add hev
      · rw [padicValNat.eq_zero_of_not_dvd hd]; simp

  have norm_iff (n : ℕ) : Rep n ↔
      ∀ p∈n.primeFactors, p%8=5 ∨ p%8=7 → Even (padicValNat p n) := by
    constructor
    · intro h p hp hb
      exact even_val_of_rep p (Nat.prime_of_mem_primeFactors hp) hb n h
    · exact rep_of_even_bad n
  rw [←norm_iff]
  constructor
  · rintro ⟨a,b,h⟩
    exact ⟨a,b,by exact_mod_cast h⟩
  · rintro ⟨a,b,h⟩
    refine ⟨a.natAbs,b.natAbs,?_⟩
    have ha : (a.natAbs:ℤ)^2=a^2 := (Int.natAbs_eq_iff_sq_eq).mp (Int.natAbs_natCast _)
    have hb : (b.natAbs:ℤ)^2=b^2 := (Int.natAbs_eq_iff_sq_eq).mp (Int.natAbs_natCast _)
    have hh : (a.natAbs:ℤ)^2+2*(b.natAbs:ℤ)^2=(n:ℤ) := by rw [ha,hb,h]
    exact_mod_cast hh

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ddb0321148634374c494f66833d2d20180d58347/reductions/oeis-a352627.R2.lean#L318-L368 (via LTS Wiki)
-- Restrict both quartic variables to 0..9 and test the progression by a geometric bitmask.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem box_nine (n : ℕ) (cls : n%4=1) (hn : n≤1000000) :
    ∃ a b c d : ℕ, c≤9 ∧ d≤9 ∧ a^2+2*b^2+c^4+4*d^4+c^2*d^2=n := by
  let shifts (L : List ℕ) (w : ℕ) : ℕ :=
    L.foldr (fun i s => (w <<< i) ||| s) 0

  have shifts_test (L : List ℕ) (w n : ℕ) :
      (shifts L w).testBit n = true ↔ ∃ i∈L, i≤ n ∧ w.testBit (n-i)=true := by
    induction L with
    | nil => simp [shifts]
    | cons i L ih =>
      simp only [shifts, List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft,
          Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.mem_cons] at *
      aesop

  have verify_bits (A B C : List ℕ)
      (hA : ∀ a∈A, ∃ x : ℕ, x^2=a)
      (hB : ∀ b∈B, ∃ y : ℕ, 2*y^2=b)
      (hC : ∀ q∈C, ∃ c d : ℕ, c≤9 ∧ d≤9 ∧ c^4+4*d^4+c^2*d^2=q)
      (n : ℕ) (h : (shifts C (shifts A (shifts B 1))).testBit n=true) :
      ∃ a b c d : ℕ, c≤9 ∧ d≤9 ∧ a^2+2*b^2+c^4+4*d^4+c^2*d^2=n := by
    obtain ⟨q,hq,hqn,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨a,ha,han,h⟩ := (shifts_test _ _ _).mp h
    obtain ⟨b,hb,hbn,h⟩ := (shifts_test _ _ _).mp h
    have e : n-q-a-b=0 := by simpa [Nat.testBit_two_pow (n:=0), eq_comm] using h
    obtain ⟨x,hx⟩ := hA a ha
    obtain ⟨y,hy⟩ := hB b hb
    obtain ⟨c,d,cc,dd,hcd⟩ := hC q hq
    exact ⟨x,y,c,d,cc,dd,by omega⟩
  let A := (List.range 1001).map (fun a => a^2)
  let B := (List.range 708).map (fun b => 2*b^2)
  let C := ((List.range 10).flatMap (fun c => (List.range 10).map (fun d =>
        c^4+4*d^4+c^2*d^2))).filter (fun q => q≤1000000)
  let V := shifts C (shifts A (shifts B 1))
  have e : (V ||| (13 * (((1 <<< 1000000)-1)/15))) % (1 <<< 1000000) = (1 <<< 1000000)-1 := by decide
  have ht := congrArg (fun x : ℕ => x.testBit n) e
  have hn' : n < 1000000 := by omega
  have mask (k i : ℕ) (ci : i%4=1) (hk : i<4*k) : (13 * ((2^(4*k)-1)/15)).testBit i = false := by
    induction k generalizing i with
    | zero => omega
    | succ k ih =>
      have e : 13 * ((2^(4*(k+1))-1)/15) = 2^4 * (13 * ((2^(4*k)-1)/15)) + 13 := by
        rw [mul_add,mul_one,pow_add]
        have h : 2^(4*k)%15 = 1 := by
          rw [pow_mul,Nat.pow_mod]; norm_num
        omega
      rw [e,Nat.testBit_two_pow_mul_add _ (by decide : 13<2^4)]
      split
      · have : i=1 := by omega
        subst i
        decide
      · exact ih _ (by omega) (by omega)
  have reduce (v w k : ℕ) (hk : n < k) (ms : w.testBit n=false)
      (h : ((v ||| w) % (1 <<< k)).testBit n =
      ((1 <<< k)-1 : ℕ).testBit n) : v.testBit n=true := by
    simp only [Nat.shiftLeft_eq,one_mul] at h
    rw [Nat.testBit_mod_two_pow,Nat.testBit_two_pow_sub_one,Nat.testBit_or,ms] at h
    simpa [hk] using h
  have ms := mask 250000 n cls (by omega)
  rw [show (4:ℕ)*250000=1000000 by decide] at ms
  have sh : (1:ℕ) <<< 1000000 = 2^1000000 := by rw [Nat.shiftLeft_eq, one_mul]
  rw [← sh] at ms
  apply verify_bits A B C _ _ _ n (reduce V _ _ hn' ms ht)
  · intro a ha
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp ha
    exact ⟨x,rfl⟩
  · intro b hb
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp hb
    exact ⟨y,rfl⟩
  · intro q hq
    obtain ⟨c,hc0,hc⟩ := List.mem_flatMap.mp (List.mem_filter.mp hq).1
    obtain ⟨d,hd0,hd⟩ := List.mem_map.mp hc
    exact ⟨c,d,Nat.le_of_lt_succ (List.mem_range.mp hc0),Nat.le_of_lt_succ (List.mem_range.mp hd0),hd⟩

/-- A norm remains a norm after dividing out any available factor of two. -/
theorem norm_halve (m i : ℕ) (d : 2^i ∣ m) (h : ∃ a b : ℕ, a^2+2*b^2=m) :
    ∃ a b : ℕ, a^2+2*b^2=m/2^i := by
  induction i generalizing m with
  | zero => simpa
  | succ i ih =>
    rw [Nat.pow_succ'] at d
    obtain ⟨a,b,rfl⟩ := h
    obtain ⟨x,hx⟩ := d
    rw [mul_assoc] at hx
    have e : 2 ∣ a^2 := by omega
    obtain ⟨y,rfl⟩ := Nat.prime_two.dvd_of_dvd_pow e
    have f : (2*y)^2+2*b^2=2*(b^2+2*y^2) := by ring
    rw [f,show (2:ℕ)^(i+1)=2*2^i from Nat.pow_succ',← Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by decide : 0<2)]
    apply ih _ _ ⟨b,y,rfl⟩
    rw [f] at hx
    exact ⟨x,by omega⟩

set_option maxHeartbeats 0 in
theorem obstruction (m : ℕ) (ps : List ℕ)
    (pr : ∀ p ∈ ps, Nat.Prime p ∧ (p%8=5 ∨ p%8=7))
    (h : (∃ i : ℕ, 2^i ∣ m ∧ (m/2^i%8=5 ∨ m/2^i%8=7)) ∨
         ∃ p ∈ ps, (p ∣ m ∧ ¬ p^2 ∣ m) ∨ (p^3 ∣ m ∧ ¬ p^4 ∣ m) ∨ (p^5 ∣ m ∧ ¬ p^6 ∣ m)) :
    ¬ ∃ a b : ℕ, a^2+2*b^2=m := by
  intro rep
  rcases h with ⟨i,d,bad⟩|⟨p,hp,e⟩
  · obtain ⟨a,b,eq⟩ := norm_halve m i d rep
    have tab : ∀ x y : Fin 8, ¬ ((x.val^2+2*y.val^2)%8=5 ∨ (x.val^2+2*y.val^2)%8=7) := by decide
    apply tab ⟨a%8,by omega⟩ ⟨b%8,by omega⟩
    have red (w : ℕ) : w ≡ w%8 [MOD 8] := (Nat.mod_mod w 8).symm
    have congr := ((red a).pow 2).add (((red b).pow 2).mul_left 2)
    rw [eq] at congr
    exact bad.imp (fun h => Eq.trans (Eq.symm congr) h) (fun h => Eq.trans (Eq.symm congr) h)
  · obtain ⟨pp,bad⟩ := pr p hp
    have nz : m ≠ 0 := by intro e0; simp [e0] at e
    have d : p ∣ m := e.elim (fun h => h.1) (fun h => h.elim (fun h => dvd_trans (dvd_pow_self _ (by decide : 3 ≠ 0)) h.1) (fun h => dvd_trans (dvd_pow_self _ (by decide : 5 ≠ 0)) h.1))
    haveI : Fact p.Prime := ⟨pp⟩
    obtain ⟨t,ht⟩ := (nat_rep_iff m).mp rep p (Nat.mem_primeFactors.mpr ⟨pp,d,nz⟩) bad
    have v := (padicValNat_dvd_iff_le (p:=p) (n:=1) nz).mp (by simpa using d)
    rw [padicValNat_dvd_iff_le nz,padicValNat_dvd_iff_le nz,padicValNat_dvd_iff_le nz,padicValNat_dvd_iff_le nz,padicValNat_dvd_iff_le nz] at e
    omega

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem sharp_examples :
    (∀ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=384229 → 9 ≤ max c d) ∧
    ∀ n ∈ ([272814509,445231141,776065701,932018909,956500229] : List ℕ),
      (∀ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n → 13 ≤ max c d) ∧
      ∃ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n ∧ max c d=13 := by
  let ps : List ℕ := [5,7,13,23,29,31,37,47,53,61,71,101,103,109,127,149,151,167,181,
    197,199,239,349,383,541,557,607,743,1031,1069,1621,1759,1789,2087,2677,3469,3517,
    3863,4261,5101,5413,5639,5693,5981,6221,6287,7213,8191,9437]
  have pc : ps.all (fun p => decide (2≤p ∧ p<10000 ∧ (p%8=5 ∨ p%8=7)) &&
      (List.range 100).all (fun k => decide (k<2 ∨ p≤k ∨ ¬k∣p))) = true := by decide
  have pr : ∀ p ∈ ps, Nat.Prime p ∧ (p%8=5 ∨ p%8=7) := by
    intro p hp
    have pc' := List.all_eq_true.mp pc p hp
    simp only [Bool.and_eq_true] at pc'
    obtain ⟨hl,hd⟩ := pc'
    obtain ⟨p2,pu,hb⟩ := of_decide_eq_true hl
    refine ⟨Nat.prime_def_le_sqrt.mpr ⟨p2,?_⟩,hb⟩
    intro k hk hk'
    have low := Nat.sqrt_lt_self p2
    have up : Nat.sqrt p < 100 := Nat.sqrt_lt.mpr pu
    exact (of_decide_eq_true (List.all_eq_true.mp hd k (List.mem_range.mpr (by omega)))).resolve_left
      (by omega) |>.resolve_left (by omega)
  let cert (n T : ℕ) := (List.range T).all fun c => (List.range T).all fun d =>
    let m := n-(c^4+4*d^4+c^2*d^2)
    ((List.range 30).any fun i => decide (2^i ∣ m ∧ (m/2^i%8=5 ∨ m/2^i%8=7))) ||
      ps.any (fun p => decide ((p ∣ m ∧ ¬ p^2 ∣ m) ∨ (p^3 ∣ m ∧ ¬ p^4 ∣ m) ∨ (p^5 ∣ m ∧ ¬ p^6 ∣ m)))
  have sound (n T : ℕ) (h : cert n T = true) :
      ∀ a b c d : ℕ, a^2+2*b^2+c^4+4*d^4+c^2*d^2=n → T ≤ max c d := by
    intro a b c d e
    by_contra! hlt
    have hv := List.all_eq_true.mp (List.all_eq_true.mp h c (List.mem_range.mpr (by omega)))
      d (List.mem_range.mpr (by omega))
    refine obstruction (n-(c^4+4*d^4+c^2*d^2)) ps pr ?_ ⟨a,b,by omega⟩
    simp only [Bool.or_eq_true] at hv
    rcases hv with u|u
    · obtain ⟨i,_,hi⟩ := List.any_eq_true.mp u
      exact .inl ⟨i,of_decide_eq_true hi⟩
    · obtain ⟨p,hp,hp'⟩ := List.any_eq_true.mp u
      exact .inr ⟨p,hp,of_decide_eq_true hp'⟩
  refine ⟨sound _ _ (by decide),?_⟩
  intro n hn
  have all : ([272814509,445231141,776065701,932018909,956500229] : List ℕ).all
      (fun x => cert x 13) = true := by decide
  refine ⟨sound _ _ (List.all_eq_true.mp all n hn),?_⟩
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hn
  rcases hn with rfl|rfl|rfl|rfl|rfl
  · exact ⟨15829,3324,12,13,by decide⟩
  · exact ⟨21093,318,0,13,by decide⟩
  · exact ⟨27612,2608,13,6,by decide⟩
  · exact ⟨28126,8394,13,0,by decide⟩
  · exact ⟨24444,13396,13,10,by decide⟩

/-- A single reduced class forces a run of non-norms just after every member. -/
theorem norm_gap_class (r : ℕ) (hr : r = 1 ∨ r = 3) (L : ℕ) :
    ∃ M u : ℕ, 0 < M ∧ u.Coprime M ∧ ∀ x : ℕ, x ≡ u [MOD M] →
      x % 8 = r ∧ ∀ k : ℕ, 0 < k → k ≤ L → ¬ ∃ a b : ℕ, a^2 + 2*b^2 = x+k := by
  induction L with
  | zero =>
    refine ⟨8,r,by decide,by rcases hr with rfl|rfl <;> decide,?_⟩
    intro x h
    exact ⟨Eq.trans h (Nat.mod_eq_of_lt (by omega : r < 8)),fun k h1 h2 => by omega⟩
  | succ L ih =>
    obtain ⟨M,u,mp,unit,prev⟩ := ih
    obtain ⟨q,hq,pq,eq⟩ := Nat.forall_exists_prime_gt_and_modEq (M+L+1)
      (by decide : (8:ℕ) ≠ 0) (by decide : Nat.Coprime 5 8)
    have large : L+1 < q := by omega
    have co : M.Coprime (q^2) := (Nat.coprime_of_lt_prime mp.ne' (by omega) pq).symm.pow_right 2
    obtain ⟨v,hv,hw⟩ := Nat.chineseRemainder co u (q-(L+1))
    have uq := (Nat.coprime_of_lt_prime (show q-(L+1) ≠ 0 by omega) (by omega) pq).symm.pow_right 2
    refine ⟨M*q^2,v,Nat.mul_pos mp (pow_pos pq.pos 2), Nat.Coprime.mul_right ?_ ?_,?_⟩
    · exact hv.gcd_eq.trans unit
    · exact hw.gcd_eq.trans uq
    intro x hx
    obtain ⟨e,g⟩ := prev x ((hx.of_dvd (dvd_mul_right _ _)).trans hv)
    refine ⟨e,?_⟩
    intro k hk hl
    by_cases small : k ≤ L
    · exact g k hk small
    have ek : k = L+1 := by omega
    subst k
    have hxq := ((hx.of_dvd (dvd_mul_left _ _)).trans hw).add_right (L+1)
    rw [Nat.sub_add_cancel large.le] at hxq
    have dv : q ∣ x+(L+1) := (hxq.dvd_iff (dvd_pow_self _ (by decide : 2 ≠ 0))).mpr dvd_rfl
    have pos : x+(L+1) ≠ 0 := by omega
    intro rep
    haveI : Fact q.Prime := ⟨pq⟩
    have bad : q%8 = 5 := eq
    obtain ⟨t,ht⟩ := (nat_rep_iff _).mp rep q (Nat.mem_primeFactors.mpr ⟨pq,dv,pos⟩) (.inl bad)
    have val := (padicValNat_dvd_iff_le (p:=q) (n:=1) pos).mp (by simpa using dv)
    have dv2 : q^2 ∣ x+(L+1) := (padicValNat_dvd_iff_le pos).mpr (by omega)
    have := Nat.le_of_dvd pq.pos ((hxq.dvd_iff dvd_rfl).mp dv2)
    nlinarith [pq.one_lt]

/-- Every box size occurs as the exact least one, infinitely often.
    Within that box the only possible quartic pair is its far corner. -/
theorem forced_corner (T B : ℕ) :
    ∃ n : ℕ, B < n ∧ n % 4 = 1 ∧
      (∃ a b : ℕ, a^2 + 2*b^2 + T^4 + 4*T^4 + T^2*T^2 = n) ∧
      ∀ a b c d : ℕ, a^2 + 2*b^2 + c^4 + 4*d^4 + c^2*d^2 = n →
        6*T^4 ≤ c^4 + 4*d^4 + c^2*d^2 ∧ (c ≤ T → d ≤ T → c = T ∧ d = T) := by
  let r := if T % 2 = 0 then 1 else 3
  have hr : r = 1 ∨ r = 3 := by unfold r; split <;> simp
  obtain ⟨M,u,mp,unit,g⟩ := norm_gap_class r hr (6*T^4)
  obtain ⟨p,hp,pq,eq⟩ := Nat.forall_exists_prime_gt_and_modEq B mp.ne' unit
  obtain ⟨e,gap⟩ := g p eq
  have repr : ∃ a b : ℕ, a^2 + 2*b^2 = p := by
    apply (nat_rep_iff _).mpr
    intro q hq h
    rw [pq.primeFactors,Finset.mem_singleton] at hq
    subst q
    omega
  refine ⟨p+6*T^4,by omega,?_,?_,?_⟩
  · have et : T^4 % 2 = T%2 := by rw [Nat.pow_mod]; rcases Nat.mod_two_eq_zero_or_one T with h|h <;> rw [h]
    unfold r at e
    split at e <;> omega
  · obtain ⟨a,b,h⟩ := repr
    exact ⟨a,b,by rw [h]; ring⟩
  intro a b c d h
  have le : 6*T^4 ≤ c^4 + 4*d^4 + c^2*d^2 := by
    by_contra! hlt
    exact gap (6*T^4-(c^4+4*d^4+c^2*d^2)) (by omega) (by omega) ⟨a,b,by omega⟩
  refine ⟨le,?_⟩
  intro hc hd
  have cross := Nat.mul_le_mul (Nat.pow_le_pow_left hc 2) (Nat.pow_le_pow_left hd 2)
  rw [← pow_add, show (2:ℕ)+2=4 from rfl] at cross
  have hc' := Nat.pow_le_pow_left hc 4
  have hd' := Nat.pow_le_pow_left hd 4
  constructor
  · by_contra hne
    have := Nat.pow_lt_pow_left (lt_of_le_of_ne hc hne) (by decide : 4 ≠ 0)
    omega
  · by_contra hne
    have := Nat.pow_lt_pow_left (lt_of_le_of_ne hd hne) (by decide : 4 ≠ 0)
    omega

/-- An odd number in a split residue class with at most one distinct
    inert prime divisor is a norm, even if it is not squarefree. -/
theorem one_inert {m : ℕ} (hm : m%8 = 1 ∨ m%8 = 3)
    (few : (m.primeFactors.filter (fun p => p%8=5 ∨ p%8=7)).card ≤ 1) :
    ∃ a b : ℕ, a^2+2*b^2=m := by
  have nz : m ≠ 0 := by omega
  apply (nat_rep_iff m).mpr
  intro p hp hbad
  have pp := Nat.prime_of_mem_primeFactors hp
  have rep : ∃ a b : ℕ, a^2+2*b^2=ordCompl[p] m := by
    apply (nat_rep_iff _).mpr
    intro q hq hqbad
    have d := Nat.dvd_of_mem_primeFactors hq
    have qmem := Nat.mem_primeFactors.mpr
      ⟨Nat.prime_of_mem_primeFactors hq,dvd_trans d (Nat.ordCompl_dvd m p),nz⟩
    have eq := Finset.card_le_one.mp few p (mem_filter.mpr ⟨hp,hbad⟩)
        q (mem_filter.mpr ⟨qmem,hqbad⟩)
    exact (Nat.not_dvd_ordCompl pp nz (eq.symm ▸ d)).elim
  rw [← Nat.factorization_def m pp]
  by_contra he
  obtain ⟨t,ht⟩ := Nat.not_even_iff_odd.mp he
  obtain ⟨a,b,hab⟩ := rep
  have fact : p ^ (m.factorization p) * ordCompl[p] m = m :=
    Nat.ordProj_mul_ordCompl_eq_self m p
  have fac : m = p * ((p^t*a)^2 + 2*(p^t*b)^2) := by
    rw [← hab,ht,mul_comm 2 t,pow_succ,pow_mul] at fact
    rw [← fact]
    ring
  have aux : ∀ q x y : Fin 8, (q.val=5 ∨ q.val=7) →
      ¬ ((q.val*(x.val^2+2*y.val^2))%8=1 ∨ (q.val*(x.val^2+2*y.val^2))%8=3) := by
    decide
  apply aux ⟨p%8,by omega⟩ ⟨(p^t*a)%8,by omega⟩ ⟨(p^t*b)%8,by omega⟩ hbad
  have eq : p * ((p^t*a)^2 + 2*(p^t*b)^2) ≡
      p%8 * (((p^t*a)%8)^2 + 2*((p^t*b)%8)^2) [MOD 8] := by
    have red (w : ℕ) : w ≡ w%8 [MOD 8] := (Nat.mod_mod w 8).symm
    exact (red p).mul (((red _).pow 2).add (((red _).pow 2).mul_left 2))
  rw [← fac] at eq
  exact hm.imp (fun h => Eq.trans (Eq.symm eq) h) (fun h => Eq.trans (Eq.symm eq) h)

/-- For any finite family of quartic pairs, a first moment over distinct
    inert divisors gives a lower bound for successful pairs. -/
theorem first_moment (n : ℕ) (S : Finset (ℕ × ℕ))
    (h : ∀ x ∈ S, let m := n-(x.1^4+4*x.2^4+x.1^2*x.2^2)
                  m%8=1 ∨ m%8=3)
    (bound : 8 * (∑ x ∈ S, ((n-(x.1^4+4*x.2^4+x.1^2*x.2^2)).primeFactors.filter
        (fun p => p%8=5 ∨ p%8=7)).card) ≤ 15*S.card) :
    ∃ G : Finset (ℕ × ℕ), G ⊆ S ∧ S.card ≤ 16*G.card ∧
      ∀ x ∈ G, ∃ a b : ℕ, a^2+2*b^2+x.1^4+4*x.2^4+x.1^2*x.2^2=n := by
  let f (x : ℕ × ℕ) := ((n-(x.1^4+4*x.2^4+x.1^2*x.2^2)).primeFactors.filter
        (fun p => p%8=5 ∨ p%8=7)).card
  let G := S.filter (fun x => f x ≤ 1)
  have gs : G ⊆ S := filter_subset _ _
  refine ⟨G,gs,?_,?_⟩
  · have le : 2 * (S \ G).card ≤ ∑ x ∈ S, f x := by
      calc
        _ = ∑ _x ∈ S \ G, 2 := by simp [mul_comm]
        _ ≤ ∑ x ∈ S \ G, f x := by
          refine Finset.sum_le_sum fun x hx => ?_
          obtain ⟨hs,hg⟩ := Finset.mem_sdiff.mp hx
          by_contra! hlt
          exact hg (mem_filter.mpr ⟨hs,by omega⟩)
        _ ≤ _ := Finset.sum_le_sum_of_subset Finset.sdiff_subset
    rw [Finset.card_sdiff_of_subset gs] at le
    change 8 * (∑ x ∈ S, f x) ≤ 15*S.card at bound
    omega
  · intro x hx
    obtain ⟨hs,hf⟩ := mem_filter.mp hx
    have cls := h x hs
    obtain ⟨a,b,e⟩ := one_inert cls hf
    exact ⟨a,b,by dsimp only at cls; omega⟩

/-- Lower sieve estimate for pairs avoiding small inert primes. -/
def H1 : Prop := ∀ n : ℕ, n%4=1 → 1000000<n →
  ∃ z : ℕ, z^6 ≤ n ∧ n < (z+1)^6 ∧
  let S := (((Finset.range (2*z+1)) ×ˢ (Finset.range (2*z+1))).filter
    (fun x => let m := n-(x.1^4+4*x.2^4+x.1^2*x.2^2)
              (m%8=1 ∨ m%8=3) ∧ ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → z < p))
  z^2 ≤ S.card * Nat.log 2 n

/-- Upper sieve estimate for incidences with the remaining inert primes. -/
def H2 : Prop := ∀ n z : ℕ, n%4=1 → 1000000<n → z^6 ≤ n → n < (z+1)^6 →
  let S := (((Finset.range (2*z+1)) ×ˢ (Finset.range (2*z+1))).filter
    (fun x => let m := n-(x.1^4+4*x.2^4+x.1^2*x.2^2)
              (m%8=1 ∨ m%8=3) ∧ ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → z < p))
  8 * (∑ x ∈ S, ((n-(x.1^4+4*x.2^4+x.1^2*x.2^2)).primeFactors.filter
      (fun p => p%8=5 ∨ p%8=7)).card) ≤ 15*S.card

/-- Conditional quantitative result, counting pairs rather than distinct shifts. -/
theorem many_pairs (h1 : H1) (h2 : H2) (n : ℕ) (hn : n%4=1) (big : 1000000<n) :
    ∃ z : ℕ, z^6 ≤ n ∧ n < (z+1)^6 ∧
      ∃ G : Finset (ℕ × ℕ), z^2 ≤ 16*G.card*Nat.log 2 n ∧
        ∀ x ∈ G, x.1 ≤ 2*z ∧ x.2 ≤ 2*z ∧
          ∃ a b : ℕ, a^2+2*b^2+x.1^4+4*x.2^4+x.1^2*x.2^2=n := by
  obtain ⟨z,hz,hz',low⟩ := h1 n hn big
  let S := (((Finset.range (2*z+1)) ×ˢ (Finset.range (2*z+1))).filter
    (fun x => let m := n-(x.1^4+4*x.2^4+x.1^2*x.2^2)
              (m%8=1 ∨ m%8=3) ∧ ∀ p ∈ m.primeFactors, p%8=5 ∨ p%8=7 → z < p))
  have hi := h2 n z hn big hz hz'
  obtain ⟨G,sub,le,good⟩ := first_moment n S
    (fun x hx => (Finset.mem_filter.mp hx).2.1) hi
  refine ⟨z,hz,hz',G,le_trans low (Nat.mul_le_mul_right _ le),?_⟩
  intro x hx
  obtain ⟨a,b⟩ := Finset.mem_product.mp (Finset.mem_filter.mp (sub hx)).1
  exact ⟨Nat.le_of_lt_succ (mem_range.mp a),Nat.le_of_lt_succ (mem_range.mp b),good x hx⟩

theorem main : H1 → H2 → OMA.R_oeis_a352627_R1_H1_R1.H2 := by
  intro h1 h2 n hn gt
  by_cases small : n ≤ 1000000
  · obtain ⟨a,b,c,d,_,_,e⟩ := box_nine n hn small
    exact ⟨a,b,c,d,e⟩
  obtain ⟨z,_,hz,G,low,good⟩ := many_pairs h1 h2 n hn (by omega)
  have pos : 0 < G.card := by
    by_contra! no
    rw [Nat.eq_zero_of_le_zero no] at low
    have hz0 : z ≠ 0 := by intro e; rw [e] at hz; norm_num at hz; omega
    simpa using (not_le_of_gt (pow_pos (Nat.pos_of_ne_zero hz0) 2)) (by simpa using low)
  obtain ⟨x,hx⟩ := Finset.card_pos.mp pos
  obtain ⟨_,_,a,b,h⟩ := good x hx
  exact ⟨a,b,x.1,x.2,h⟩

end OMA.R_oeis_a352627_R1_H1_R1_H2_R2
