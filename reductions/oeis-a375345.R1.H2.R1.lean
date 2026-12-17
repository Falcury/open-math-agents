import OMAReductions.R_oeis_a375345_R1

-- Reduction oeis-a375345.R1.H2.R1 of step oeis-a375345.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a375345_R1_H2_R1
open OMA.S_oeis_a375345

/- At a jump let x be the total entering a block of unit steps, t the
   previous jump index (initially n), r the new jump index, g its gcd.
   The cost is 6(t-r) - 7(g-1). We pay for it by decreasing a potential
   on (x mod 3, (x-2t) mod 5). Only 3 ≤ g ≤ 15 and g-(t-r) ≤ 2
   require a table. -/
set_option maxHeartbeats 1500000 in
theorem charges :
    ∃ V : ℕ → ℕ → ℕ,
    (∀ x t, V x t ≤ 10) ∧ (∀ x t, x%3 = 2 → V x t ≤ 6) ∧
    ∀ x t r g : ℕ, r < t → 1 < g → Odd g → g ∣ x → g ∣ r →
      t ≤ r+g → (3 ∣ x → t ≤ r+3) →
      6*t + V (x+g-1) r + 7 ≤ 6*r + 7*g + V x t := by
  let f (i j : ℕ) :=
    if i = 0 then (if j = 2 then 10 else 4)
    else if i = 1 then (if j = 0 ∨ j = 3 then 2 else 0)
    else if j = 0 then 6 else 0
  let V (x t : ℕ) := f (x%3) ((x+3*t)%5)
  have bd (x t : ℕ) : V x t ≤ 10 := by unfold V f; split_ifs <;> decide
  refine ⟨V, bd, ?_, ?_⟩
  · intro x t h
    unfold V
    rw [h]
    unfold f
    norm_num
    split <;> decide
  intro x t r g hrt hg go gx gr dt dt3
  by_cases big : 17 ≤ g ∨ t+3 ≤ r+g
  · have := bd (x+g-1) r
    omega
  have tab : ∀ i : Fin 3, ∀ j : Fin 5, ∀ a : Fin 7, ∀ b : Fin 3,
      let m := 2*a.val+3
      let d := m-b.val
      (m%3 = 0 → i.val = 0) → (i.val = 0 → d ≤ 3) →
      (m = 5 → (j.val+2*d)%5 = 0) →
      6*d + f ((i.val+m-1)%3) ((j.val+m-1+2*d)%5) + 7 ≤ 7*m + f i.val j.val := by
    decide +kernel
  obtain ⟨u,hu⟩ := go
  have hh := tab ⟨x%3,by omega⟩ ⟨(x+3*t)%5,by omega⟩
    ⟨u-1,by omega⟩ ⟨r+g-t,by omega⟩
  dsimp only at hh
  rw [show 2*(u-1)+3 = g by omega, show g-(r+g-t) = t-r by omega] at hh
  have hx : g%3 = 0 → x%3 = 0 :=
    fun h => Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans gx)
  have ht : x%3 = 0 → t-r ≤ 3 := fun h => by
    have := dt3 (Nat.dvd_of_mod_eq_zero h)
    omega
  have hz : g = 5 → ((x+3*t)%5+2*(t-r))%5 = 0 := by
    intro he
    rw [he] at gx gr
    rw [Nat.mod_add_mod, show x+3*t+2*(t-r) = x+3*r+5*(t-r) by omega]
    exact Nat.mod_eq_zero_of_dvd (dvd_add (dvd_add gx (dvd_mul_of_dvd_right gr _)) (dvd_mul_right _ _))
  specialize hh hx ht hz
  have flip : (x%3+g-1)%3 = (x+g-1)%3 := by omega
  have stay : ((x+3*t)%5+g-1+2*(t-r))%5 = (x+g-1+3*r)%5 := by omega
  rw [flip, stay] at hh
  unfold V
  omega

theorem short_multiple {g k : ℕ} (dv : g ∣ k) (odd : Odd k) (lt : k < 3*g) : k = g := by
  obtain ⟨a,rfl⟩ := dv
  have ha := (Nat.odd_mul.mp odd).2
  have : a < 3 := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    rw [mul_comm 3] at lt
    omega
  rw [show a = 1 by obtain ⟨s,hs⟩ := ha; omega, mul_one]

/-- At initialization x-2t is -1. The exceptional values 5 and 19
    are the only two states needing a smaller initial allowance. -/
theorem potential :
    ∃ P : ℕ → ℕ → ℕ, (∀ n, 2 ≤ n → P (2*n-1) n = 0) ∧
    ∀ x t r g : ℕ, 2*t ≤ x+1 → r < t → 1 < g → Odd g → g ∣ x → g ∣ r →
      t ≤ r+g → (3 ∣ x → t ≤ r+3) →
      6*t + P (x+g-1) r + 7 ≤ 6*r + 7*g + P x t := by
  obtain ⟨V,bd,bd2,pay⟩ := charges
  let P (x t : ℕ) :=
    if x+1 = 2*t then 0
    else if x = 2*t+5 ∧ x%3 = 2 then min (V x t) 2
    else if x = 2*t+19 ∧ x%3 = 0 then 0
    else V x t
  refine ⟨P, fun n hn => if_pos (by omega), ?_⟩
  intro x t r g hxt hrt hg go gx gr dt dt3
  have hv : P (x+g-1) r ≤ V (x+g-1) r := by
    unfold P
    split_ifs <;> omega
  have hb := bd (x+g-1) r
  have gg : 3 ≤ g := by obtain ⟨k,hk⟩ := go; omega
  have dv : g ∣ x - 2*r := Nat.dvd_sub gx (dvd_mul_of_dvd_right gr _)
  have pay' := pay x t r g hrt hg go gx gr dt dt3
  by_cases first : x+1 = 2*t
  · have eq := short_multiple dv ⟨t-r-1,by omega⟩ (by omega)
    by_cases three : g = 3
    · subst three
      have hm := Nat.mod_eq_zero_of_dvd gx
      have h : P (x+3-1) r ≤ 2 := by
        unfold P
        rw [if_neg (by omega), if_pos (by constructor <;> omega)]
        exact min_le_right _ _
      omega
    · obtain ⟨k,hk⟩ := go
      omega
  by_cases five : x = 2*t+5 ∧ x%3 = 2
  · by_cases eq : g = 5
    · subst g
      have e : 5 ∣ x - 2*r := dv
      have h : P (x+5-1) r = 0 := by
        unfold P
        rw [if_neg (by omega), if_neg (by omega), if_pos (by constructor <;> omega)]
      have hp : P x t = min (V x t) 2 := by unfold P; rw [if_neg first, if_pos five]
      omega
    · have h7 : 7 ≤ g := by
        have hn : g ≠ 3 := by
          intro h
          subst g
          have := Nat.mod_eq_zero_of_dvd gx
          omega
        obtain ⟨k,hk⟩ := go
        omega
      have he := short_multiple dv ⟨t-r+2,by omega⟩ (by omega)
      omega
  by_cases nineteen : x = 2*t+19 ∧ x%3 = 0
  · have h := dt3 (Nat.dvd_of_mod_eq_zero nineteen.2)
    by_cases eq : g = 3
    · subst g
      have := bd2 (x+3-1) r (by omega)
      omega
    · obtain ⟨k,hk⟩ := go
      omega
  have hp : P x t = V x t := by unfold P; rw [if_neg first, if_neg five, if_neg nineteen]
  omega

/-- The factor 7/6 bounds elapsed time divided by total growth
    at every nonunit step, including jumps by the whole index. -/
theorem elapsed (n m r : ℕ) (hn : 2 ≤ n) (he : m+r+1 = n)
    (hr : 0 < r) (hj : 1 < Nat.gcd (b n m) r) :
    6*(n-r) + 7*(2*n-1) ≤ 7*(b n m + Nat.gcd (b n m) r + (r-1)) := by
  obtain ⟨P,init,pay⟩ := potential
  have inv (l s : ℕ) (hs : l+s+1=n) :
      let x := b n l + s
      Odd x ∧ ∃ t, s < t ∧ 2*t ≤ x+1 ∧
        6*n + 7*(2*n-1) + P x t ≤ 6*t + 7*x ∧
        ∀ j, s < j → j < t → Nat.gcd x j = 1 := by
    induction l generalizing s with
    | zero =>
      have eq : b n 0 + s = 2*n-1 := by rw [b]; omega
      dsimp only
      rw [eq]
      exact ⟨⟨n-1,by omega⟩, n, by omega, by omega, by rw [init n hn]; omega, by intros; omega⟩
    | succ l ih =>
      let x := b n l + (s+1)
      let g := Nat.gcd x (s+1)
      have gg : g = Nat.gcd (b n l) (s+1) := Nat.gcd_add_self_left _ _
      have hx : b n (l+1) + s = x+g-1 := by
        rw [b, show n-(l+1) = s+1 by omega, ← gg]
        unfold x
        omega
      obtain ⟨ho,t,ht,hh,hc,hflat⟩ := ih (s+1) (by omega)
      have gx : g ∣ x := Nat.gcd_dvd_left _ _
      have gr : g ∣ s+1 := Nat.gcd_dvd_right _ _
      have go : Odd g := ho.of_dvd_nat gx
      dsimp only
      rw [hx]
      by_cases hg : g = 1
      · rw [hg, Nat.add_sub_cancel]
        refine ⟨ho,t,by omega,hh,hc,?_⟩
        intro j hj ht'
        by_cases je : j = s+1
        · subst j; exact hg
        exact hflat j (by omega) ht'
      have gap (d : ℕ) (hd : 1 < d) (dx : d ∣ x) : t ≤ s+1+d := by
        have lo := Nat.lt_mul_div_succ (s+1) (by omega : 0 < d)
        have hi := Nat.mul_div_le (s+1) d
        by_contra! h
        have hq := hflat _ lo (by rw [mul_add,mul_one]; omega)
        have dv := Nat.dvd_gcd dx (dvd_mul_right d ((s+1)/d+1))
        rw [hq] at dv
        exact (by omega : d ≠ 1) (Nat.eq_one_of_dvd_one dv)
      have hgg : 1 < g := by obtain ⟨a,ha⟩ := go; omega
      have hpay := pay x t (s+1) g hh ht hgg go gx gr (gap g hgg gx) (gap 3 (by decide))
      refine ⟨?_,s+1,by omega,by omega,?_,by intros; omega⟩
      · obtain ⟨a,ha⟩ := ho
        obtain ⟨b,hb⟩ := go
        exact ⟨a+b,by unfold x at *; omega⟩
      · unfold x at *
        omega
  obtain ⟨ho,t,ht,hh,hc,hflat⟩ := inv m r he
  let x := b n m + r
  let g := Nat.gcd (b n m) r
  have gx : g ∣ x := dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have gr : g ∣ r := Nat.gcd_dvd_right _ _
  have gap (d : ℕ) (hd : 1 < d) (dx : d ∣ x) : t ≤ r+d := by
    have lo := Nat.lt_mul_div_succ r (by omega : 0 < d)
    have hi := Nat.mul_div_le r d
    by_contra! h
    have hq := hflat _ lo (by rw [mul_add,mul_one]; omega)
    have dv := Nat.dvd_gcd dx (dvd_mul_right d (r/d+1))
    rw [hq] at dv
    exact (by omega : d ≠ 1) (Nat.eq_one_of_dvd_one dv)
  have hpay := pay x t r g hh ht hj (ho.of_dvd_nat gx) gx gr (gap g hj gx) (gap 3 (by decide))
  unfold x g at hpay
  omega

theorem sharp : b 47 6 + Nat.gcd (b 47 6) 40 + (40-1) = 99 ∧
    Nat.gcd (b 47 6) 40 = 5 ∧ 6*(47-40) = 7*(99-(2*47-1)) := by decide +kernel

/-- If the post-jump total has no available divisor, the rest of the
    countdown keeps the total fixed. -/
theorem frozen (n m r : ℕ) (he : m+r+1 = n) (hr : 0 < r)
    (none : ¬∃ d, 2 ≤ d ∧ d < r ∧ d ∣ b n m + Nat.gcd (b n m) r + (r-1)) :
    b n (n-1) = b n m + Nat.gcd (b n m) r + (r-1) := by
  let v := b n m + Nat.gcd (b n m) r + (r-1)
  have aux (i : ℕ) (hi : m+1 ≤ i) (hl : i ≤ n-1) : b n i + (n-1-i) = v := by
    induction i, hi using Nat.le_induction with
    | base =>
      rw [b, show n-(m+1) = r by omega, show n-1-(m+1) = r-1 by omega]
    | succ i hi ih =>
      have h := ih (by omega)
      have hd : Nat.gcd (b n i) (n-1-i) ∣ v := by
        rw [← h]
        exact dvd_add (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
      have le := Nat.le_of_dvd (by omega : 0 < n-1-i) (Nat.gcd_dvd_right (b n i) (n-1-i))
      have hpos := Nat.gcd_pos_of_pos_right (b n i) (by omega : 0 < n-1-i)
      have unit : Nat.gcd (b n i) (n-1-i) = 1 := by
        by_contra ht
        exact none ⟨_,by omega,by omega,hd⟩
      rw [b,show n-(i+1) = n-1-i by omega,unit]
      omega
  simpa using aux (n-1) (by omega) le_rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de760345fe4dd364eee0e177249efe051a223baa/reductions/oeis-a375345.R2.lean#L28-L31 (via LTS Wiki)
private theorem positive {n : ℕ} (hn : 0 < n) (m : ℕ) : 0 < b n m := by
  induction m with
  | zero => simpa [b] using hn
  | succ m ih => rw [b]; omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/de760345fe4dd364eee0e177249efe051a223baa/reductions/oeis-a375345.R2.lean#L34-L63 (via LTS Wiki)
theorem prime_tail {n m : ℕ} (hn : 2 ≤ n) (hm : m ≤ n-1)
    (hp : (b n m + (n-1-m)).Prime) : (b n (n-1)).Prime := by
  set P := b n m + (n-1-m) with hP
  have steps : ∀ j : ℕ, m ≤ j → j ≤ n-1 → b n j + (n-1-j) = P := by
    intro j
    induction j with
    | zero =>
      intro he _
      have hz : m=0 := by omega
      exact hz ▸ hP.symm
    | succ j ih =>
      intro hl hu
      by_cases he : m=j+1
      · subst m; rfl
      have hj := ih (by omega) (by omega)
      let r := n-(j+1)
      have hsum : b n j + r=P := by dsimp [r]; omega
      have d := Nat.dvd_add (Nat.gcd_dvd_left (b n j) r) (Nat.gcd_dvd_right (b n j) r)
      rw [hsum] at d
      obtain h | h := (Nat.dvd_prime hp).mp d
      · rw [b]
        change b n j + Nat.gcd (b n j) r + _ = _
        omega
      · have hr : 0 < r := by dsimp [r]; omega
        have dp := Nat.le_of_dvd hr (Nat.gcd_dvd_right (b n j) r)
        have := positive (by omega : 0<n) j
        omega
  have hlast := steps (n-1) hm le_rfl
  simp only [Nat.sub_self, Nat.add_zero] at hlast
  rwa [hlast]

/- Byte i gives a time at which the total in row i+2 has become prime.
    The kernel checks each time and the primality claim directly. -/
set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem small : ∀ i : Fin 1022, (b (i.val+2) (i.val+1)).Prime := by
  let cert : ℕ := 0xc16070002031e1d00000204161500130600100f19000200000200090800060e0400020300020604030c13120e100f0000020312110507060000021a06030c0b0a0900020c00020600020e0608240002030403000002000002000608000908070c0b3600020a040306080e0012111000020e14130b00021d06080006051e1d1c000002001b1a002221041b1a191e1d001b1a002a2900044a001b1a1900021642410000020906033a0002033635000002000a09040719150f0e0d0c0b000002002827002524070a090818171600023a04030008060000020300020000020400020006071306051f0002000f0e060002000608040002030002000403001211160f1e000c0b0a00021213123100020e060310000203000200000200000204060800070605111000100f00000200061406000203000200000200040307040e090002030f0e000908043f3e0e3c3b0039382e0002140002280002250608220a09080c0b3209082f1413001110000002031b1a0500020000020006030000020300020000020a100f070d081700020304030012110d0c0b00180b00000203000210000200040309060e000c0b0a00020f00020c0002060608000605100002130f0e000002180608151312110908000f0e0029280026201f0002030002050002000002000d030c0706051211000e0d000002040608000002030403000c0b000002070608000002030002000e0d090b0a00180e000f0e0d00020a00021c00020006081006051000020a0002130002000621040002031b1a0018171600020006081a1514130a09100002000002000603070908070002000002001211040f061c00020304030000020000020e0908000002030f0e0d00020c040300080e0d0a09080002001211040002000408000605100002000f0e0018170013120400020324230021201000022806080007060500020f0002000908130f0e000002030002060002000002040608001211100f0e0000020012110021070000020300020a000206040300080e000002030002070002110a09000714001211070f0e1211100000020b0608160002030002000403090002000608090002030c0b050002000002000603060002030002000b0a0000020404080000020304030009080c00020006080b0002030002000706001211000f1a0a0002030002000002040f0e001c1b0019181615141300020000020006080407060500020d04030000020006170000020300020500020600020e0603000002030002000002000706041110000e0d0c070600000200000206061a00000203000207000200040300080e00000203100f00000204000200060806060508000200000200000200040804000203000200040300000200060b000002030002050002000002000603000002030002000002000002000000
  have test : ∀ i : Fin 1022,
      let m := (cert >>> (8*i.val)) % 256
      let p := b (i.val+2) m + (i.val+1-m)
      m ≤ i.val+1 ∧ 2 ≤ p ∧ p < 48^2 ∧
        (if p ≤ 47 then p.Prime else Nat.gcd p (Nat.factorial 47) = 1) := by
    decide +kernel
  intro i
  apply prime_tail (n := i.val+2) (by omega) (test i).1
  have check (p : ℕ) (h : 2 ≤ p ∧ p < 48^2 ∧
        (if p ≤ 47 then p.Prime else Nat.gcd p (Nat.factorial 47) = 1)) : p.Prime := by
    obtain ⟨hl,hu,ht⟩ := h
    split at ht
    · exact ht
    by_contra hp
    have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hp
    have hl' := (Nat.minFac_prime (by omega : p ≠ 1)).two_le
    have hd := Nat.dvd_factorial (by omega : 0 < p.minFac)
      (by by_contra! h; have := Nat.pow_le_pow_left (by omega : 48 ≤ p.minFac) 2; omega : p.minFac ≤ 47)
    have dvd := Nat.dvd_gcd (Nat.minFac_dvd p) hd
    rw [ht] at dvd
    have := Nat.eq_one_of_dvd_one dvd
    omega
  exact check _ (test i).2


open Finset

/-- Decompose the total increase into a capped part and the excess. -/
theorem budget (n : ℕ) (hn : 2 ≤ n) :
    let a := fun i => Nat.gcd (b n i) (n-(i+1)) - 1
    let s := range (n-1)
    b n (n-1) ≤ 2*n-1 + (s.filter fun i => 0 < a i).card * n.sqrt +
      ∑ i ∈ s, (a i - n.sqrt) := by
  intro a s
  have aux (k : ℕ) (hk : k ≤ n-1) :
      b n k = n + k + ∑ i ∈ range k, a i := by
    induction k with
    | zero => simp [b]
    | succ k ih =>
      have hh := ih (by omega)
      have := Nat.gcd_pos_of_pos_right (b n k) (by omega : 0 < n-(k+1))
      rw [b, sum_range_succ]
      simp only [a] at *
      omega
  have h : ∑ i ∈ s, a i ≤ ∑ i ∈ s, ((if 0 < a i then n.sqrt else 0) + (a i - n.sqrt)) := by
    apply sum_le_sum
    intro i _
    split <;> omega
  rw [sum_add_distrib, ← sum_filter, sum_const, smul_eq_mul] at h
  have he := aux (n-1) le_rfl
  change b n (n-1) = n + (n-1) + ∑ i ∈ s, a i at he
  omega

/-- A composite final value would need nearly 20n/7. In particular
    11n/4 suffices as an upper bound to exclude all late jumps. -/
theorem no_late (n m r : ℕ) (hn : 1024 ≤ n) (he : m+r+1 = n) (hr : 0 < r)
    (hj : 1 < Nat.gcd (b n m) r)
    (hu : 4 * b n (n-1) ≤ 11*n) :
    b n m + Nat.gcd (b n m) r + (r-1) < r^2 := by
  have mono (l k : ℕ) (hl : l ≤ k) (hk : k ≤ n-1) : b n l + (k-l) ≤ b n k := by
    induction k, hl using Nat.le_induction with
      | base => simp
      | succ k _ ih =>
        have := Nat.gcd_pos_of_pos_right (b n k) (by omega : 0 < n-(k+1))
        have := ih (by omega)
        rw [b]; omega
  have h := mono (m+1) (n-1) (by omega) le_rfl
  rw [b, show n-(m+1)=r by omega] at h
  have hw := elapsed n m r (by omega) he hr hj
  by_contra! hs
  have : 100 ≤ r := by omega
  have h1 : 3*n ≤ 24*r+28 := by omega
  have h2 : 4*r^2 ≤ 11*n := by omega
  nlinarith

/-- Count nonunit gcds, irrespective of how large they are. -/
def H1 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    2 * ((range (n-1)).filter fun i => 0 < Nat.gcd (b n i) (n-(i+1)) - 1).card ≤ n.sqrt

/-- Only steps with gain above the square-root cutoff are charged here. -/
def H2 : Prop :=
  ∀ n : ℕ, 1024 ≤ n →
    4 * (∑ i ∈ range (n-1), (Nat.gcd (b n i) (n-(i+1)) - 1 - n.sqrt)) ≤ n

theorem main : H1 → H2 → OMA.R_oeis_a375345_R1.H2 := by
  intro count excess n m r hn he g v hg hgr late comp
  by_cases lo : n < 1024
  · by_contra none
    have h := small ⟨n-2, by omega⟩
    dsimp only at h
    rw [show n-2+2 = n by omega, show n-2+1 = n-1 by omega, frozen n m r he (by omega) none] at h
    exact comp h
  have large : 1024 ≤ n := by omega
  have hcnt := Nat.mul_le_mul_right n.sqrt (count n large)
  rw [mul_assoc] at hcnt
  have hexc := excess n large
  have hb := budget n hn
  dsimp only at hb
  have hs := Nat.sqrt_le n
  have hi := no_late n m r large he (by omega) hg (by omega)
  exact (not_lt_of_ge late hi).elim

end OMA.R_oeis_a375345_R1_H2_R1
