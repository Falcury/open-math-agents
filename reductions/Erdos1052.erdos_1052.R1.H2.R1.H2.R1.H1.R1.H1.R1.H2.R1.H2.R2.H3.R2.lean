import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2

/-!
# A uniform bound on the number of repeated odd prime factors

Charge simple primes outside a fixed table to the prime divisors of their
successors. The table covers all possible leaves up to 200 million whose
successors have no repeated prime of n as a divisor. The remaining mass
forces a positive lower bound on the sum of reciprocals of repeated primes.
-/

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H3.R2 of step Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R2.H3
-- Credit: @Falcury

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H3_R2

open Finset
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1 (facts S_abund K_pos two_mul_le)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1.Erdos1052C7
  (setup7 smooth_recip one_sub_sum_mul_prod_le)


lemma closeOdd (A L : List ℕ) (one : 1 ∈ L)
    (step : ∀ d ∈ L, ∀ q ∈ A, ¬q ∣ d → q*d ≤ 200000001 → q*d ∈ L)
    {t : ℕ} (ht : 0 < t) (ub : t ≤ 200000001)
    (fac : ∀ q : ℕ, q.Prime → q ∣ t → q ∈ A ∧ ¬q*q ∣ t) : t ∈ L := by
  induction t using Nat.strong_induction_on with
  | h t ih =>
    by_cases h : t = 1
    · exact h.symm ▸ one
    obtain ⟨q,hq,dv⟩ := Nat.exists_prime_and_dvd h
    obtain ⟨d,rfl⟩ := dv
    have hh := fac q hq (dvd_mul_right _ _)
    have hd : 0 < d := pos_of_mul_pos_right ht (Nat.zero_le _)
    have lt : d < q*d := by nlinarith [hq.two_le]
    have hsub : ∀ r : ℕ, r.Prime → r ∣ d → r ∈ A ∧ ¬r*r ∣ d := by
      intro r pr dr
      have vv := fac r pr (dvd_mul_of_dvd_right dr q)
      exact ⟨vv.1,fun v => vv.2 (dvd_mul_of_dvd_right v _)⟩
    exact step d (ih d lt hd (by omega) hsub) q hh.1
      (fun e => hh.2 (mul_dvd_mul_left q e)) ub

set_option maxHeartbeats 3200000 in
lemma window {p : ℕ} (pr : p.Prime) (lo : 5057 ≤ p) (hi : p ≤ 200000000)
    (no : p ≠ 8191) (res : p%3 = 1)
    (fac : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ p+1 →
      q ∈ [223,607,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] ∧ ¬q*q ∣ p+1) :
    p ∈ [3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] := by
  let L : List ℕ := [1,223,607,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961,135361,1769059,4331329,14152249,29228833,34650409,116916001,4815331,11789761,38522041,79560097,94317481,154082659]
  let A : List ℕ := [223,607,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961]
  let W : List ℕ := [3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961]
  let Z : List ℕ := [2,5,7,11,13,17,19,23,29,31,43,47,53,59,71,89,97,229,271,373,509,919,991,2693,5821]
  have tab : L.all (fun d => A.all (fun q =>
      decide (¬q ∣ d → q*d ≤ 200000001 → q*d ∈ L))) = true := by
    decide +kernel
  have check : L.all (fun d => (List.range 28).all (fun k =>
      let v := 2^k*d-1
      decide (5057 ≤ v → v ≤ 200000000 → v ≠ 8191 → v%3 = 1 →
        v ∈ W ∨ Z.any (fun r => decide (1 < r ∧ r < v ∧ r ∣ v)) = true))) = true := by
    decide +kernel
  obtain ⟨k,d,od,eq⟩ := Nat.exists_eq_two_pow_mul_odd (Nat.succ_ne_zero p)
  change p+1 = 2^k*d at eq
  have dp : 0 < d := by have := Nat.odd_iff.mp od; omega
  have dd : d ∣ p+1 := eq.symm ▸ dvd_mul_left d (2^k)
  have dm : d ∈ L := by
    apply closeOdd A L (by decide) _ dp ((Nat.le_of_dvd (by omega) dd).trans (by omega))
    · intro q hq qd
      have q2 : q ≠ 2 := by rintro rfl; have := Nat.odd_iff.mp od; omega
      obtain ⟨mem,sq⟩ := fac q hq q2 (qd.trans dd)
      exact ⟨mem,fun v => sq (v.trans dd)⟩
    · exact fun a ha q hq =>
        of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp tab a ha) q hq)
  have hk : k < 28 := by
    by_contra! h
    have hu := Nat.pow_le_pow_right (by decide : 0 < 2) h
    have hu' := Nat.le_mul_of_pos_right (2^k) dp
    omega
  have ok := List.all_eq_true.mp (List.all_eq_true.mp check _ dm) k (List.mem_range.mpr hk)
  dsimp only at ok
  rw [← eq, Nat.add_sub_cancel] at ok
  rcases of_decide_eq_true ok lo hi no res with good|bad
  · exact good
  obtain ⟨r,_,e⟩ := List.any_eq_true.mp bad
  obtain ⟨h1,h2,h3⟩ := of_decide_eq_true e
  exact False.elim (h2.ne ((Nat.dvd_prime_two_le pr h1).mp h3))


set_option maxHeartbeats 2600000 in
lemma tableBound (P : Finset ℕ) (known : ([3,5,7,19,31,223,607,3967,7933] : List ℕ).toFinset ⊆ P)
    (ab : ∀ A ⊆ P, (∏ p ∈ A, (p+1)) < 2 * ∏ p ∈ A, p)
    (uniq : ∀ p ∈ P, ∀ q ∈ P, 7933 ∣ p+1 → 7933 ∣ q+1 → p=q) :
    ∏ p ∈ P ∩ ([3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] : List ℕ).toFinset, (1+1/(p:ℚ)) ≤
      2 * (1-7/10000000) := by
  let W := ([3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] : List ℕ).toFinset
  have up (A : Finset ℕ) (ha : P ∩ W ⊆ A)
      (b : (∏ p ∈ A, (1+1/(p:ℚ))) ≤ 2*(1-7/10000000)) :
      (∏ p ∈ P ∩ W, (1+1/(p:ℚ))) ≤ 2*(1-7/10000000) :=
    (prod_le_prod_of_subset_of_one_le ha (fun _ _ => by positivity)
      (fun p _ _ => le_add_of_nonneg_right (by positivity))).trans b
  by_cases a : 19423 ∈ P
  case neg =>
    apply up (W.erase 19423)
    · intro p hp
      exact mem_erase.mpr ⟨fun h => a (h ▸ (mem_inter.mp hp).1),(mem_inter.mp hp).2⟩
    · decide +kernel
  by_cases b : 63463 ∈ P
  case neg =>
    apply up (W.erase 63463)
    · intro p hp
      exact mem_erase.mpr ⟨fun h => b (h ▸ (mem_inter.mp hp).1),(mem_inter.mp hp).2⟩
    · decide +kernel
  have exc {q : ℕ} (h : q = 131071 ∨ q = 155383) : q ∉ P := by
    intro hq
    have hu := ab (insert q (insert 19423 (insert 63463
      ([3,5,7,19,31,223,607,3967,7933] : List ℕ).toFinset))) (insert_subset hq (insert_subset a (insert_subset b known)))
    rcases h with rfl|rfl <;> revert hu <;> decide +kernel
  have ex : 1015423 ∉ P := by
    intro hq
    have := uniq _ b _ hq (by decide) (by decide)
    omega
  apply up (W \ {131071,155383,1015423})
  · intro p hp
    obtain ⟨hp,hw⟩ := mem_inter.mp hp
    refine mem_sdiff.mpr ⟨hw,?_⟩
    simp only [mem_insert,mem_singleton]
    rintro (rfl|rfl|rfl)
    · exact exc (Or.inl rfl) hp
    · exact exc (Or.inr rfl) hp
    · exact ex hp
  · decide +kernel


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.lean#L466-L559 (via LTS Wiki)
/-- The supplier-forest estimate of @computerfreak97 (note 201774). -/
theorem forestLeafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
    (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
    (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,2/((p:ℚ)+1)≤b) (small : b<1) :
    (∏p∈P,((p:ℚ)+1)/p)*(1-b)≤1 := by
  let wt (p : ℕ) : ℚ := ((p:ℚ)+1)/p
  let pot (p : ℕ) : ℚ := (p:ℚ)/((p:ℚ)-1)
  let cap (p : ℕ) : ℚ := ((p:ℚ)+1)/((p:ℚ)-1)
  let charge (p : ℕ) : ℚ := 2/((p:ℚ)+1)

  have wtPot {p : ℕ} (hp : 2 ≤ p) : wt p*pot p=cap p := by
    have pos : (0:ℚ)<p := by exact_mod_cast (show 0<p by omega)
    simp only [wt,pot,cap]
    field_simp
  have supplierStep {c p : ℕ} (hc : 2 ≤ c) (sup : 2*c≤p+1) : cap p≤pot c := by
    have hh : 2 ≤ p := by omega
    have pc : (1:ℚ)<c := by exact_mod_cast (show 1<c by omega)
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    have h : 2*(c:ℚ)≤(p:ℚ)+1 := by exact_mod_cast sup
    apply (div_le_div_iff₀ (by linarith : 0<(p:ℚ)-1) (by linarith : 0<(c:ℚ)-1)).mpr
    nlinarith
  have oneLePot {p : ℕ} (hp : 2≤p) : 1≤pot p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    exact (le_div_iff₀ (by linarith : 0<(p:ℚ)-1)).mpr (by linarith)
  have capNonnegative {p : ℕ} (hp : 2≤p) : 0≤cap p := by
    have pp : (1:ℚ)<p := by exact_mod_cast (show 1<p by omega)
    unfold cap
    exact div_nonneg (by positivity) (by linarith)
  have forestBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) :
      ∏p∈P,wt p ≤ ∏p∈P\I,cap p := by
    classical
    have eq : ∏p∈P,wt p*pot p = (∏p∈P,wt p)*(∏p∈P,pot p) := Finset.prod_mul_distrib
    have subProd : ∏p∈I,pot (g p) ≤ ∏p∈P,pot p := by
      rw [←Finset.prod_image inj]
      apply Finset.prod_le_prod_of_subset_of_one_le
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact child p hp
      · intro x hx
        obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp hx
        exact (oneLePot (members _ (child p hp))).trans' zero_le_one
      · intro p hp _
        exact oneLePot (members p hp)
    have up : ∏p∈I,cap p ≤ ∏p∈I,pot (g p) := Finset.prod_le_prod
      (fun p hp=>capNonnegative (members p (sub hp))) (fun p hp=>supplierStep (members _ (child p hp)) (twice p hp))
    have tpos : 0<∏p∈P,pot p := Finset.prod_pos (fun p hp=>zero_lt_one.trans_le (oneLePot (members p hp)))
    have lpos : 0≤∏p∈P\I,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (members _ (Finset.mem_sdiff.mp hp).1))
    apply (mul_le_mul_iff_left₀ tpos).mp
    calc
      _ = ∏p∈P,cap p := by rw [←eq];exact Finset.prod_congr rfl (fun p hp=>wtPot (members p hp))
      _ = (∏p∈P\I,cap p)*(∏p∈I,cap p) := (Finset.prod_sdiff sub).symm
      _ ≤ _ := mul_le_mul_of_nonneg_left (up.trans subProd) lpos

  have complementProduct (T : Finset ℕ) (v : ℕ→ℚ)
      (nn : ∀x∈T,0≤v x) (ub : ∀x∈T,v x≤1) :
      1-∑x∈T,v x≤∏x∈T,(1-v x) := by
    classical
    induction T using Finset.induction_on with
    | empty => simp
    | @insert x T hx ih =>
      have cond := ih (fun i hi=>nn i (Finset.mem_insert_of_mem hi)) (fun i hi=>ub i (Finset.mem_insert_of_mem hi))
      have u := ub x (Finset.mem_insert_self ..)
      have n := nn x (Finset.mem_insert_self ..)
      have sum := Finset.sum_nonneg (s:=T) (fun i hi=>nn i (Finset.mem_insert_of_mem hi))
      have bound := mul_le_mul_of_nonneg_left cond (sub_nonneg.mpr u)
      rw [Finset.sum_insert hx,Finset.prod_insert hx]
      nlinarith [mul_nonneg n sum]

  have leafBound (P I : Finset ℕ) (sub : I⊆P) (g : ℕ→ℕ)
      (members : ∀p∈P,2≤p) (child : ∀p∈I,g p∈P) (inj : Set.InjOn g I)
      (twice : ∀p∈I,2*g p≤p+1) {b : ℚ} (mass : ∑p∈P\I,charge p≤b) (small : b<1) :
      (∏p∈P,wt p)*(1-b)≤1 := by
    let T:=P\I
    have hin {p} (hp : p∈T) : 2≤p := members p (Finset.mem_sdiff.mp hp).1
    have low (p) (hp:p∈T) : 0≤charge p := by unfold charge;positivity
    have high (p) (hp:p∈T) : charge p≤1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      exact (div_le_one (by positivity : 0<(p:ℚ)+1)).mpr (by linarith)
    have inv (p) (hp:p∈T) : cap p*(1-charge p)=1 := by
      have pp : (2:ℚ)≤p := by exact_mod_cast hin hp
      unfold cap charge
      field_simp [show (p:ℚ)-1≠0 by linarith,show (p:ℚ)+1≠0 by linarith]
      ring
    have denom := complementProduct T charge low high
    have hleft : 1-b≤∏p∈T,(1-charge p) := by change (∑p∈T,charge p)≤b at mass;linarith
    have cp : 0≤∏p∈T,cap p := Finset.prod_nonneg (fun p hp=>capNonnegative (hin hp))
    calc
      _ ≤ (∏p∈T,cap p)*(1-b) := mul_le_mul_of_nonneg_right (forestBound P I sub g members child inj twice) (by linarith)
      _ ≤ (∏p∈T,cap p)*(∏p∈T,(1-charge p)) := mul_le_mul_of_nonneg_left hleft cp
      _ = 1 := by rw [←Finset.prod_mul_distrib];exact Finset.prod_eq_one inv

  exact leafBound P I sub g members child inj twice mass small


lemma smoothTail (J S : Finset ℕ) (odd : ∀ p ∈ J, p%2 = 1)
    (support : ∀ p ∈ J, ∀ q : ℕ, q.Prime → q ∣ p+1 → q ∈ insert 2 S)
    (high : ∀ p ∈ J, (∀ q : ℕ, q.Prime → q ∣ p+1 → q = 2) → 200000000 < p)
    (sp : ∀ z ∈ S, z.Prime ∧ z ≠ 2) (mass : ∑ z ∈ S, 1/(z:ℚ) < 1/10000000) :
    ∑ p ∈ J, 2/((p:ℚ)+1) ≤ 22/100000000 := by
  let u := fun p : ℕ => (p+1)/2
  let U := J.image u
  let V := (range 27).image (fun i => (2:ℕ)^i)
  have he (p : ℕ) (hp : p ∈ J) : 2*u p = p+1 := by
    have := odd p hp
    unfold u
    omega
  have inj : Set.InjOn u J := by
    intro x hx y hy h
    have := he x hx
    have := he y hy
    omega
  have dis : Disjoint U V := by
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨p,hp,rfl⟩ := mem_image.mp hx
    obtain ⟨i,hi,eq⟩ := mem_image.mp hy
    have hh := he p hp
    rw [← eq,← pow_succ'] at hh
    have hhi := high p hp fun q pr dv => by
      rw [← hh] at dv
      exact (Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv)
    have hpow : 2^(i+1) ≤ (2:ℕ)^27 :=
      Nat.pow_le_pow_right (by decide) (mem_range.mp hi)
    omega
  have hs : ∀ t ∈ U ∪ V, t ≠ 0 ∧ ∀ q : ℕ, q.Prime → q ∣ t → q ∈ insert 2 S := by
    intro t ht
    rcases mem_union.mp ht with h|h
    · obtain ⟨p,hp,rfl⟩ := mem_image.mp h
      have hh := he p hp
      refine ⟨by omega, fun q pr dv => support p hp q pr ?_⟩
      rw [← hh]
      exact dvd_mul_of_dvd_right dv _
    · obtain ⟨i,_,rfl⟩ := mem_image.mp h
      exact ⟨by positivity,fun q pr dv => mem_insert.mpr
        (.inl ((Nat.prime_dvd_prime_iff_eq pr Nat.prime_two).mp (pr.dvd_of_dvd_pow dv)))⟩
  have hh := smooth_recip (insert 2 S) (by
    intro r hr
    rcases mem_insert.mp hr with rfl|hs'
    · exact Nat.prime_two
    · exact (sp r hs').1) _ hs
  have h2 : 2 ∉ S := fun h => (sp _ h).2 rfl
  rw [sum_union dis,prod_insert h2] at hh
  have v : ∑ t ∈ V, 1/(t:ℚ) = 2-1/67108864 := by
    unfold V
    decide +kernel
  have uu : ∑ t ∈ U, 1/(t:ℚ) = ∑ p ∈ J, 2/((p:ℚ)+1) := by
    rw [show U = J.image u from rfl,sum_image inj]
    refine sum_congr rfl fun p hp => ?_
    have he' : 2*(u p:ℚ) = p+1 := by exact_mod_cast he p hp
    rw [← he']
    ring
  have comp : (1 - ∑ z ∈ S, 1/(z:ℚ)) ≤ ∏ z ∈ S, (1-1/(z:ℚ)) := by
    clear * - sp
    induction S using Finset.induction_on with
    | empty => simp
    | @insert a T ha ih =>
      have ih' := ih (fun z hz => sp _ (mem_insert_of_mem hz))
      have ht : 0 ≤ ∑ z ∈ T, 1/(z:ℚ) := sum_nonneg fun _ _ => by positivity
      have ha' : (1:ℚ) ≤ a := by exact_mod_cast (sp a (mem_insert_self ..)).1.one_le
      have hx : 0 ≤ 1-1/(a:ℚ) := by
        have hp : (0:ℚ) < a := by linarith
        field_simp
        linarith
      rw [sum_insert ha,prod_insert ha]
      nlinarith only [mul_le_mul_of_nonneg_left ih' hx,
        mul_nonneg (by positivity : 0 ≤ 1/(a:ℚ)) ht]
  have ip : (∏ z ∈ S, (1-1/(z:ℚ))) * (∏ z ∈ S, (z:ℚ)/(z-1)) = 1 := by
    rw [← prod_mul_distrib]
    apply prod_eq_one
    intro z hz
    have h1 : (1:ℚ) < z := by exact_mod_cast (sp z hz).1.one_lt
    field_simp [show (z:ℚ)-1 ≠ 0 by linarith,show (z:ℚ) ≠ 0 by linarith]
  have hb : (∏ z ∈ S, (z:ℚ)/(z-1)) ≤ 10000000/9999999 := by
    have hp : 0 < ∏ z ∈ S, (z:ℚ)/(z-1) := by
      apply prod_pos
      intro z hz
      have h1 : (1:ℚ) < z := by exact_mod_cast (sp z hz).1.one_lt
      exact div_pos (by linarith) (by linarith)
    linarith only [ip,mul_le_mul_of_nonneg_right
      (show 9999999/10000000 ≤ ∏ z ∈ S, (1-1/(z:ℚ)) by linarith) hp.le]
  rw [uu,v] at hh
  norm_num only [Nat.cast_ofNat,show (2:ℚ)/(2-1) = 2 by norm_num] at hh
  linarith only [hh,hb]


-- Adapted from the finite-forest accounting of the two-variable case.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H3.R1.lean#L125-L235 (via LTS Wiki)
lemma charge (P F S : Finset ℕ)
    (data : ∀p∈P, p.Prime ∧ p≠2) (fcard : F.card ≤ 31)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈S ∨ r∈P∪F)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P∪F, r∣p+1 → r∣q+1 → p=q)
    (leaf : ∀p∈P,(∀r∈P, ¬r∣p+1) → p ≤ 200000000 →
      (∃ z∈S,z∣p+1) ∧ (∀ r∈F, ¬r∣p+1))
    (sp : ∀ z ∈ S, z.Prime ∧ z ≠ 2) (mass : ∑ z ∈ S, 1/(z:ℚ) < 1/10000000) :
    (∏p∈P, (1+1/(p:ℚ)))*(1-53/100000000)≤1 := by
  let B : ℕ := 200000000
  let count : ℕ := 31
  let b : ℚ := 53/100000000
  have small : b < 1 := by norm_num [b]
  classical
  let child (A : Finset ℕ) (p : ℕ) : Prop := ∃r∈A, r∣p+1
  let pick (A : Finset ℕ) (p : ℕ) := if h : child A p then h.choose else 0
  have spec {A : Finset ℕ} {p : ℕ} (h : child A p) : pick A p∈A ∧ pick A p∣p+1 := by
    dsimp only [pick]; rw [dif_pos h]; exact h.choose_spec
  have inject {A T : Finset ℕ} (hA : A⊆P∪F) (hT : T⊆P) (hc : ∀p∈T,child A p) :
      Set.InjOn (pick A) T := by
    intro p hp q hq he
    have cp := spec (hc p hp)
    have cq := spec (hc q hq)
    exact unique p (hT hp) q (hT hq) _ (hA cp.1) cp.2 (he ▸ cq.2)
  let I := P.filter (child P)
  let L := P \ I
  let K := L.filter (child F)
  let H := L \ K
  have sI : I⊆P := Finset.filter_subset _ _
  have sL : L⊆P := Finset.sdiff_subset
  have sK : K⊆L := Finset.filter_subset _ _
  have sH : H⊆L := Finset.sdiff_subset
  have noChild {p : ℕ} (hp : p∈L) : ∀r∈P, ¬r∣p+1 := by
    intro r hr dv
    obtain ⟨hpP,nI⟩ := Finset.mem_sdiff.mp hp
    exact nI (Finset.mem_filter.mpr ⟨hpP,r,hr,dv⟩)
  have high {p : ℕ} (hp : p∈K) : B<p := by
    by_contra! h
    obtain ⟨r,hr,dv⟩ := (mem_filter.mp hp).2
    exact (leaf p (sL (sK hp)) (noChild (sK hp)) h).2 r hr dv
  have ic (p : ℕ) (hp : p∈I) : child P p := (Finset.mem_filter.mp hp).2
  have kc (p : ℕ) (hp : p∈K) : child F p := (Finset.mem_filter.mp hp).2
  have kcard := (Finset.card_le_card_of_injOn (pick F) (fun p hp => (spec (kc p hp)).1)
    (inject Finset.subset_union_right (sK.trans sL) kc)).trans fcard
  have kcharge : (∑p∈K,2/((p:ℚ)+1)) ≤ 2*(count:ℚ)/(B+1) := by
    have per (p : ℕ) (hp : p∈K) : (2:ℚ)/(p+1) ≤ 2/(B+1) := by
      have h : (B:ℚ) < p := by exact_mod_cast high hp
      exact (div_le_div_iff₀ (by positivity) (by positivity)).mpr (by linarith)
    calc
      _ ≤ ∑ _p∈K, (2:ℚ)/(B+1) := Finset.sum_le_sum per
      _ = (K.card:ℚ)*(2/(B+1)) := by simp
      _ ≤ (count:ℚ)*(2/(B+1)) := mul_le_mul_of_nonneg_right (by exact_mod_cast kcard) (by positivity)
      _ = _ := by ring
  have hcharge : ∑ p ∈ H, 2/((p:ℚ)+1) ≤ 22/100000000 := by
    refine smoothTail H S ?_ ?_ ?_ sp mass
    · intro p hp
      have hh := data p (sL (sH hp))
      exact hh.1.eq_two_or_odd.resolve_left hh.2
    · intro p hp q pr dv
      by_cases h2 : q=2
      · exact mem_insert.mpr (.inl h2)
      rcases cover _ (sL (sH hp)) q pr h2 dv with h|h
      · exact mem_insert_of_mem h
      rcases mem_union.mp h with h|h
      · exact (noChild (sH hp) q h dv).elim
      · exact ((mem_sdiff.mp hp).2 (mem_filter.mpr ⟨sH hp,q,h,dv⟩)).elim
    · intro p hp h
      by_contra! hle
      obtain ⟨z,hz,dv⟩ := (leaf p (sL (sH hp)) (noChild (sH hp)) hle).1
      exact (sp z hz).2 (h z (sp z hz).1 dv)
  have total : (∑p∈L,2/((p:ℚ)+1)) ≤ b := by
    have hk : (∑p∈H,2/((p:ℚ)+1))+(∑p∈K,2/((p:ℚ)+1))=∑p∈L,2/((p:ℚ)+1) :=
      Finset.sum_sdiff sK
    norm_num [B,count] at kcharge
    unfold b
    linarith only [hk,kcharge,hcharge]
  have forest := forestLeafBound P I sI (pick P) (fun p hp => (data p hp).1.two_le)
    (fun p hp => (spec (ic p hp)).1) (inject Finset.subset_union_left sI ic)
    (fun p hp =>
      let ch := spec (ic p hp)
      OMA.R_Erdos1052_erdos_1052_R1_H2_R1.two_mul_le (data _ ch.1).1 (data _ ch.1).2
        (data p (sI hp)).1 (data p (sI hp)).2 ch.2) total small
  have weq : (∏p∈P,(1+1/(p:ℚ))) = ∏p∈P,((p:ℚ)+1)/p := by
    apply Finset.prod_congr rfl
    intro p hp
    have nz : (p:ℚ)≠0 := by exact_mod_cast (data p hp).1.ne_zero
    field_simp
  rwa [weq]


lemma largeLeaf (P S : Finset ℕ)
    (data : ∀p∈P,p.Prime ∧ p≠2) (sp : ∀ z ∈ S, z.Prime ∧ z ≠ 2)
    (dis : ∀ p∈P,p ∉ S) (known : ([3,5,7,19,31,223,607,3967,7933] : List ℕ).toFinset ⊆ P)
    (gap : ∀ p∈P,p ∉ ([3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] : List ℕ).toFinset → 5057 ≤ p ∧ p ≠ 8191)
    (cover : ∀p∈P, ∀ r : ℕ, r.Prime → r≠2 → r∣p+1 → r∈S ∨ r∈P)
    (unique : ∀p∈P, ∀q∈P, ∀r∈P, r∣p+1 → r∣q+1 → p=q)
    (sq : ∀p∈P,∀q∈P,¬q*q ∣ p+1)
    (mass : ∑ z ∈ S, 1/(z:ℚ) < 1/10000000) :
    let W := ([3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] : List ℕ).toFinset
    ∀ p ∈ P \ W, (∀r∈P \ W, ¬r∣p+1) → p ≤ 200000000 →
      (∃ z∈S,z∣p+1) ∧ (∀ r∈P ∩ W, ¬r∣p+1) := by
  let W := ([3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] : List ℕ).toFinset
  let A : List ℕ := [223,607,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961]
  let G := ([3,5,7,19,31,223,607,3967,7933] : List ℕ).toFinset
  intro W' p hp term hi
  obtain ⟨hm,hw⟩ := mem_sdiff.mp hp
  obtain ⟨hl,hn⟩ := gap p hm hw
  have blocked (q : ℕ) (hq : q ∈ P) (hqW : q ∈ W) (dv : q ∣ p+1) : q ∈ A := by
    have tab : ∀ q ∈ W, q ∉ A → ∃ t ∈ G, q ∣ t+1 := by decide +kernel
    by_contra h
    obtain ⟨t,ht,hd⟩ := tab q hqW h
    have ht' : G ⊆ W := by decide +kernel
    exact hw ((unique p hm _ (known ht) _ hq dv hd).symm ▸ ht' ht)
  have no3 : ¬ 3 ∣ p+1 := by
    intro dv
    have h3 : 3 ∈ P := known (by decide)
    exact (by decide : 3 ∉ A) (blocked 3 h3 (by decide) dv)
  have res : p%3=1 := by
    have := (Nat.dvd_prime_two_le (data _ hm).1 (by decide : 2 ≤ 3)).mp
    omega
  have ex : ∃ z ∈ S, z ∣ p+1 := by
    by_contra! h
    apply hw
    apply List.mem_toFinset.mpr
    apply window (data p hm).1 hl hi hn res
    intro q pr ne dv
    have qP := (cover p hm q pr ne dv).resolve_left (fun hq => h q hq dv)
    have qW : q ∈ W := by
      by_contra bad
      exact term q (mem_sdiff.mpr ⟨qP,bad⟩) dv
    exact ⟨blocked q qP qW dv, sq _ hm _ qP⟩
  refine ⟨ex,?_⟩
  intro r hr dv
  obtain ⟨rP,rW⟩ := mem_inter.mp hr
  have low : 223 ≤ r := (show ∀ q ∈ A, 223 ≤ q by decide +kernel) r (blocked r rP rW dv)
  obtain ⟨z,hz,zd⟩ := ex
  have zpos := (sp z hz).1.pos
  have zu : 1/(z:ℚ) < 1/10000000 :=
    (single_le_sum (f:=fun i:ℕ => 1/(i:ℚ)) (fun _ _ => by positivity) hz).trans_lt mass
  have zl : 10000000 < z := by
    have zq : 0 < (z:ℚ) := by positivity
    have eq := (div_lt_div_iff₀ zq (by norm_num : (0:ℚ) < 10000000)).mp zu
    exact_mod_cast (show (10000000:ℚ) < z by linarith)
  have cp := (Nat.coprime_primes (data _ rP).1 (sp _ hz).1).mpr
    (show r ≠ z from fun e => dis r rP (e.symm ▸ hz))
  have small := Nat.le_of_dvd (by omega : 0 < p+1) (cp.mul_dvd_of_dvd_of_dvd dv zd)
  nlinarith


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.lean#L951-L969 (via LTS Wiki)
lemma balance {m K K' : ℕ} {P : Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p) :
    (1+1/(2:ℚ)^m)*((K':ℚ)/K)*(∏ p ∈ P,(1+1/(p:ℚ))) = 2 := by
  have hKq : (0 : ℚ) < K := by exact_mod_cast hK0
  have hEq : (1 + 1 / (2 : ℚ) ^ m) * ((K' : ℚ) / K) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
    have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) :=
      Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
    have hcast : ((2 : ℚ) ^ m + 1) * K' * ∏ p ∈ P, ((p : ℚ) + 1) =
        2 ^ (m + 1) * K * ∏ p ∈ P, (p : ℚ) := by
      have h := congrArg (Nat.cast : ℕ → ℚ) E
      push_cast at h
      exact h
    have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
      rw [← Finset.prod_div_distrib]
      refine Finset.prod_congr rfl fun p hp => ?_
      have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
      field_simp
    have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
    rw [e]
    field_simp
    rw [pow_succ] at hcast
    linarith
  exact hEq

lemma impossibleSmall {m K K' : ℕ} {P S F : Finset ℕ}
    (hpos : ∀ p ∈ P, 0 < p) (hK0 : 0 < K)
    (E : (2 ^ m + 1) * K' * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * K * ∏ p ∈ P, p)
    (hm : 128 ≤ m) (sp : ∀ z ∈ S, z.Prime ∧ z ≠ 2)
    (mass : ∑ z ∈ S, 1/(z:ℚ) < 1/10000000)
    (ratio : (K':ℚ)/K ≤ ∏ z ∈ S, (1+1/(z:ℚ)^2))
    (hf : F ⊆ P) (hfin : (∏ p ∈ F, (1+1/(p:ℚ))) ≤ 2*(1-7/10000000))
    (ht : (∏ p ∈ P \ F, (1+1/(p:ℚ)))*(1-53/100000000) ≤ 1) : False := by
  have he := balance hpos hK0 E
  have hm' : 1+1/(2:ℚ)^m ≤ 1+1/1000000000 := by
    refine add_le_add_right (one_div_le_one_div_of_le (by norm_num) ?_) _
    exact le_trans (by norm_num : (1000000000:ℚ) ≤ 2^30)
      (pow_le_pow_right₀ (by norm_num) (by omega))
  have hs : ∑ z ∈ S, 1/(z:ℚ)^2 ≤ 1/10000000 := by
    refine le_trans (sum_le_sum ?_) mass.le
    intro z hz
    have hz' : (1:ℚ) ≤ z := by exact_mod_cast (sp z hz).1.one_le
    exact one_div_le_one_div_of_le (by linarith) (by nlinarith)
  have hk : (K':ℚ)/K ≤ 10000000/9999999 := by
    refine ratio.trans ?_
    have hb := one_sub_sum_mul_prod_le S (fun z => 1/(z:ℚ)^2) (fun _ _ => by positivity)
    have hnn : 0 ≤ ∏ z ∈ S, (1+1/(z:ℚ)^2) := prod_nonneg fun _ _ => by positivity
    linarith only [hb,mul_le_mul_of_nonneg_right hs hnn]
  have hpt : (∏ p ∈ P \ F, (1+1/(p:ℚ))) ≤ 100000000/99999947 := by linarith only [ht]
  have hp0 : 0 ≤ ∏ p ∈ F, (1+1/(p:ℚ)) := prod_nonneg fun _ _ => by positivity
  have hh : (2:ℚ) < 2 := by
    calc
      _ = _ := he.symm
      _ ≤ (1+1/1000000000)*(10000000/9999999)*(100000000/99999947*(2*(1-7/10000000))) := by
        rw [← prod_sdiff (f:=fun p : ℕ => 1+1/(p:ℚ)) hf]
        exact mul_le_mul (mul_le_mul hm' hk (by positivity) (by norm_num))
          (mul_le_mul hpt hfin hp0 (by norm_num))
          (mul_nonneg (prod_nonneg fun _ _ => by positivity) hp0) (by norm_num)
      _ < _ := by norm_num
  exact lt_irrefl _ hh


set_option maxHeartbeats 1400000 in
/-- The extra contribution cannot come entirely from the simple odd primes. -/
theorem repeated_mass {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (S : Finset ℕ) (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p^2 ∣ n)
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card+3 ≤ z)
    (hm : ∀ z ∈ S, 25000 ≤ z)
    (hF : ∀ p ∈ ([3,5,7,19,31,223,607,3967,7933] : List ℕ), p ∣ n)
    (ha : 128 ≤ padicValNat 2 n) (no : ¬8191 ∣ n)
    (low : ∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) :
    (1:ℚ)/10000000 ≤ ∑ z ∈ S, 1/(z:ℚ) := by
  by_contra! mass
  have two : 2 ∣ n := dvd_of_one_le_padicValNat (le_trans (by decide) ha)
  obtain ⟨K,K',P,data,supp,le,ratio,E,mem⟩ := setup7 h hS two
  obtain ⟨src,_,un,_,_,ns,_,_⟩ := facts data supp E
  let W := ([3,5,7,19,31,223,607,3967,7933,19423,63463,131071,155383,524287,1015423,1048573,4194271,8123383,8662657,9630661,16777183,17325313,17326207,33554167,67108351,69304831,77044081,94318087,116916223,154090591,188634961] : List ℕ).toFinset
  let G := ([3,5,7,19,31,223,607,3967,7933] : List ℕ).toFinset
  have sp : ∀ z ∈ S, z.Prime ∧ z ≠ 2 := fun z hz => ⟨((hS _).mp hz).1,((hS _).mp hz).2.1⟩
  have kp := K_pos (fun z hz => ⟨(sp z hz).1,size z hz⟩) supp
  have known : G ⊆ P := by
    intro p hp
    obtain ⟨pr,ne,lt⟩ := (show ∀ z ∈ G, Nat.Prime z ∧ z ≠ 2 ∧ z < 25000 by
      intro z hz
      simp only [G, List.mem_toFinset, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> norm_num) p hp
    exact (mem p).mpr ⟨pr,ne,hF p (List.mem_toFinset.mp hp),fun hz => lt.not_ge (hm _ hz)⟩
  have dis (p : ℕ) (hp : p ∈ P) := ((mem p).mp hp).2.2.2
  have uniq (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) (r : ℕ) (hr : r ∈ P) :=
    un r (data r hr).1 (data r hr).2 (dis r hr) p hp q hq
  have sq (p : ℕ) (hp : p ∈ P) (q : ℕ) (hq : q ∈ P) :=
    ns q (data q hq).1 (data q hq).2 (dis q hq) p hp
  have cover (p : ℕ) (hp : p ∈ P) (r : ℕ) (pr : r.Prime) (ne : r ≠ 2) (dv : r ∣ p+1) :
      r ∈ S ∨ r ∈ P := or_iff_not_imp_left.mpr fun hs => src r pr ne hs p hp dv
  have gap (p : ℕ) (hp : p ∈ P) (hw : p ∉ W) : 5057 ≤ p ∧ p ≠ 8191 := by
    have dv := ((mem p).mp hp).2.2.1
    refine ⟨?_,fun eq => no (eq ▸ dv)⟩
    by_contra! he
    have ne := (data _ hp).2
    have hsmall := (low p (data _ hp).1 dv he).resolve_left ne
    apply hw
    rcases hsmall with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  have leaf := largeLeaf P S data sp dis known gap cover uniq sq mass
  have tab := tableBound P known (fun _ sub => S_abund data kp le E sub)
    (fun p hp q hq => uniq p hp q hq 7933 (known (by decide)))
  have hc : (P ∩ W).card ≤ 31 := (card_le_card inter_subset_right).trans
    (by decide +kernel : W.card ≤ 31)
  have heq : P \ W ∪ P ∩ W = P := by ext; simp; tauto
  have htail := charge (P \ W) (P ∩ W) S (fun p hp => data p (mem_sdiff.mp hp).1)
    hc (by rw [heq]; exact fun p hp => cover p (mem_sdiff.mp hp).1)
    (by rw [heq]; exact fun p hp q hq => uniq p (mem_sdiff.mp hp).1 q (mem_sdiff.mp hq).1)
    leaf sp mass
  exact impossibleSmall (fun p hp => (data p hp).1.pos) kp E ha sp mass ratio
    (show P ∩ W ⊆ P from inter_subset_left) tab (by rwa [sdiff_inter_self_left])


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean#L41-L94 (via LTS Wiki)
theorem one_add_sum_le_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (a : ι → ℚ)
    (ha : ∀ x ∈ s, 0 ≤ a x) :
    1 + ∑ x ∈ s, a x ≤ ∏ x ∈ s, (1 + a x) := by
  induction s using Finset.induction with
  | empty => simp
  | insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    have hx : 0 ≤ a x := ha x (Finset.mem_insert_self x t)
    have ht : 0 ≤ ∑ y ∈ t, a y := Finset.sum_nonneg fun y hy => ha y (Finset.mem_insert_of_mem hy)
    have iht := ih (fun y hy => ha y (Finset.mem_insert_of_mem hy))
    nlinarith

theorem sum_inv_le_of_adm {N : Finset ℕ}
    (hadm1 : ∀ z ∈ N, 128 ≤ z ∧ N.card + 3 ≤ z)
    (hadm2 : ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097) :
    ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) ≤ 4 / 2097 := by
  have hle : ∏ z ∈ N, (1 + ((N.card : ℚ) + 3) / (z : ℚ)) ≤
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) := by
    refine Finset.prod_le_prod (fun z _ => by positivity) fun z hz => ?_
    have hz1 : (128 : ℚ) ≤ z := by exact_mod_cast (hadm1 z hz).1
    have hzk : (N.card : ℚ) + 3 ≤ z := by exact_mod_cast (hadm1 z hz).2
    have hk0 : (0 : ℚ) ≤ (N.card : ℚ) := Nat.cast_nonneg _
    have hden : (0 : ℚ) < (z : ℚ) - 2 - (N.card : ℚ) := by linarith
    have hzpos : (0 : ℚ) < z := by linarith
    rw [show 1 + ((N.card : ℚ) + 3) / (z : ℚ) = ((z : ℚ) + (N.card : ℚ) + 3) / (z : ℚ) by
      field_simp; ring]
    rw [div_le_div_iff₀ hzpos hden]
    nlinarith
  have h1 := one_add_sum_le_prod N (fun z => ((N.card : ℚ) + 3) / (z : ℚ))
    (fun z _ => by positivity)
  have h2 : ∑ z ∈ N, (((N.card : ℚ) + 3) / (z : ℚ)) =
      ((N.card : ℚ) + 3) * ∑ z ∈ N, (1 / (z : ℚ)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => by ring
  linarith

/-- In particular, even two very large specified divisors cannot exhaust S. -/
theorem small_support {S : Finset ℕ}
    (size : ∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z)
    (thin : ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097)
    (mass : (1:ℚ)/10000000 ≤ ∑ z ∈ S, 1/(z:ℚ)) :
    S.card ≤ 19071 ∧ ∃ y ∈ S, y ≤ 190710000000 := by
  have up := sum_inv_le_of_adm size thin
  have hc : S.card ≤ 19071 := by
    have hc' : (S.card:ℚ) < 19072 := by
      linarith only [up,mul_le_mul_of_nonneg_left mass (by positivity : 0 ≤ (S.card:ℚ)+3)]
    have : S.card < 19072 := by exact_mod_cast hc'
    omega
  refine ⟨hc,?_⟩
  by_contra! h
  have hl : ∑ z ∈ S, 1/(z:ℚ) ≤ ∑ _z ∈ S, (1:ℚ)/190710000001 := by
    refine sum_le_sum fun z hz => one_div_le_one_div_of_le (by norm_num) ?_
    exact_mod_cast Nat.succ_le_of_lt (h z hz)
  rw [sum_const, nsmul_eq_mul] at hl
  have hcq : (S.card:ℚ) ≤ 19071 := by exact_mod_cast hc
  linarith only [hl,hcq,mass]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H1.R1.H3.R1.lean#L166-L587 (via LTS Wiki)
-- Selected C22 lemmas for the second factor only. Lucas certificates adapted
-- there from @jaredsaintaubin (PR #39881) and @adammcarter.
open OMA.R_Erdos1052_erdos_1052_R1 (sum_udiv_of_isUnitaryPerfect sum_udiv_eq_prod)
lemma odd_multiple_factor {b d m : ℕ} (hd : m % (2 * d) = d) :
    b ^ d + 1 ∣ b ^ m + 1 := by
  have he : m = d * (2 * (m / (2 * d)) + 1) := by
    have hr := Nat.div_add_mod m (2 * d)
    rw [hd] at hr
    linarith
  have hf := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 (show Odd (2 * (m / (2 * d)) + 1) from ⟨_, rfl⟩)
  rwa [one_pow, ← pow_mul, ← he] at hf

lemma component_divisor {n p d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hd : d.Coprime 2)
    (h : d ∣ p ^ n.factorization p + 1) : d ∣ n := by
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  apply hd.dvd_of_dvd_mul_left
  rw [← hs]
  exact (show d ∣ 1 + p ^ n.factorization p by simpa [add_comm] using h).trans
    (Finset.dvd_prod_of_mem _ (Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩))

lemma required_divisor {n p d q : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (he : n.factorization p % (2 * d) = d) : q ∣ n :=
  component_divisor hn hp hpn hq (hqd.trans (odd_multiple_factor he))

lemma excluded_residue {n p q d : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hq : q.Coprime 2)
    (hqd : q ∣ p ^ d + 1) (hqn : ¬ q ∣ n) : n.factorization p % (2 * d) ≠ d :=
  fun he => hqn (required_divisor hn hp hpn hq hqd he)

-- Exclude a residue when q | p^d + 1 and q | r + 1 for a simple prime r < 2626 dividing n (q < 2626).
lemma excluded_residue_pair {n p r q d : ℕ} {S : Finset ℕ}
    (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ x, x ∈ S ↔ x.Prime ∧ x ≠ 2 ∧ x ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (hp : p.Prime) (hpn : p ∣ n)
    (hr : r.Prime) (hr2 : r ≠ 2) (hrn : r ∣ n) (hrlt : r < 2626) (hpr : p ≠ r)
    (hq : q.Prime) (hq2 : q ≠ 2) (hqlt : q < 2626)
    (hqr : q ∣ r + 1) (hqp : q ∣ p ^ d + 1) :
    n.factorization p % (2 * d) ≠ d := by
  intro he
  obtain ⟨hpos, hs⟩ := sum_udiv_of_isUnitaryPerfect hn
  rw [sum_udiv_eq_prod hpos.ne'] at hs
  have hpM : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpn, hpos.ne'⟩
  have hrM : r ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨hr, hrn, hpos.ne'⟩
  have hrnsq : ¬ r ^ 2 ∣ n := fun hsq => by
    have := hge r ((hS r).mpr ⟨hr, hr2, hsq⟩)
    omega
  have hrfac : n.factorization r = 1 := by
    have h1 : 1 ≤ n.factorization r := hr.factorization_pos_of_dvd hpos.ne' hrn
    have hlt2 : n.factorization r < 2 := by
      by_contra hge2
      exact hrnsq ((Nat.pow_dvd_pow r (by omega)).trans (Nat.ordProj_dvd n r))
    omega
  have hsub : ({p, r} : Finset ℕ) ⊆ n.primeFactors := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact hpM
    · exact hrM
  have hprod_dvd : (1 + p ^ n.factorization p) * (1 + r ^ n.factorization r) ∣ 2 * n := by
    have h1 := Finset.prod_dvd_prod_of_subset ({p, r} : Finset ℕ) n.primeFactors
      (fun x => 1 + x ^ n.factorization x) hsub
    rw [Finset.prod_pair hpr, hs] at h1
    exact h1
  have hdp : q ∣ 1 + p ^ n.factorization p := by
    rw [add_comm]
    exact hqp.trans (odd_multiple_factor he)
  have hdr : q ∣ 1 + r ^ n.factorization r := by
    rw [hrfac, pow_one, add_comm]
    exact hqr
  have hq2dvd : q ^ 2 ∣ 2 * n := by
    rw [sq]
    exact (mul_dvd_mul hdp hdr).trans hprod_dvd
  have hcop : (q ^ 2).Coprime 2 :=
    (hq.coprime_iff_not_dvd.mpr fun hd =>
      hq2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hd)).pow_left 2
  have hqn2 : q ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left hq2dvd
  have := hge q ((hS q).mpr ⟨hq, hq2, hqn2⟩)
  omega

lemma lift_power_of_two {e d : ℕ} (hd : 0 < d) (h : d ∣ e) (hhalf : e % (2 * d) ≠ d) :
    2 * d ∣ e := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd u with ⟨v, hv⟩ | ⟨v, hv⟩
  · exact ⟨v, by rw [hu, hv]; ring⟩
  · exfalso
    apply hhalf
    have he : e = d + 2 * d * v := by rw [hu, hv]; ring
    rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

lemma power_divides {n p k : ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hp : p.Prime) (hpn : p ∣ n) (hk : k ∣ n.factorization p) : p ^ k ∣ n :=
  Nat.pow_dvd_of_le_of_pow_dvd
    (Nat.le_of_dvd (hp.factorization_pos_of_dvd (sum_udiv_of_isUnitaryPerfect hn).1.ne' hpn) hk)
    (Nat.ordProj_dvd n p)

lemma dvd_pow_add_one_of_eq {q b k : ℕ} (hq : 1 ≤ q)
    (h : (b : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma dvd_pow_add_one_mod {q b r k : ℕ} (hq : 1 ≤ q) (hr : b % q = r)
    (h : (r : ZMod q) ^ k = ((q - 1 : ℕ) : ZMod q)) : q ∣ b ^ k + 1 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  rw [← ZMod.natCast_mod b q, hr, h]
  have e : (((q - 1 : ℕ) : ZMod q) + 1) = (((q - 1 + 1 : ℕ) : ZMod q)) := by push_cast; rfl
  rw [e, Nat.sub_add_cancel hq, ZMod.natCast_self]

lemma natCast_ne_one_zmod {P R : ℕ} (hR1 : 1 < R) (hRP : R < P) :
    ((R : ℕ) : ZMod P) ≠ 1 := by
  intro h
  have h1 : R % P = 1 % P := (ZMod.natCast_eq_natCast_iff' R 1 P).mp (by simpa using h)
  rw [Nat.mod_eq_of_lt hRP, Nat.mod_eq_of_lt (by omega)] at h1
  omega

-- Lucas primality certificates for the Fermat factors of F_7 and F_8.

theorem prime_6939437 : Nat.Prime 6939437 := by
  refine lucas_primality 6939437 (2 : ZMod 6939437) ?_ (fun q hq hd => ?_)
  · rw [show 6939437 - 1 = 6939436 from by norm_num]; reduce_mod_char
  · have e : 6939437 - 1 = [2 ^ 2, 7 ^ 1, 139 ^ 1, 1783 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 2 = 3469718 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3469718 = ((6939436 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 7 = 991348 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 991348 = ((4173844 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 139 = 49924 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 49924 = ((4771566 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (6939437 - 1) / 1783 = 3892 from by norm_num]
      have h2 : (2 : ZMod 6939437) ^ 3892 = ((1814079 : ℕ) : ZMod 6939437) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_55515497 : Nat.Prime 55515497 := by
  refine lucas_primality 55515497 (3 : ZMod 55515497) ?_ (fun q hq hd => ?_)
  · rw [show 55515497 - 1 = 55515496 from by norm_num]; reduce_mod_char
  · have e : 55515497 - 1 = [2 ^ 3, 6939437 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 2 = 27757748 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 27757748 = ((55515496 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_6939437).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (55515497 - 1) / 6939437 = 8 from by norm_num]
      have h2 : (3 : ZMod 55515497) ^ 8 = ((6561 : ℕ) : ZMod 55515497) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_733803839347 : Nat.Prime 733803839347 := by
  refine lucas_primality 733803839347 (2 : ZMod 733803839347) ?_ (fun q hq hd => ?_)
  · rw [show 733803839347 - 1 = 733803839346 from by norm_num]; reduce_mod_char
  · have e : 733803839347 - 1 = [2 ^ 1, 3 ^ 1, 2203 ^ 1, 55515497 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2 = 366901919673 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 366901919673 = ((733803839346 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 3 = 244601279782 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 244601279782 = ((401179229705 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 2203 = 333092982 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 333092982 = ((589562106673 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_55515497).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (733803839347 - 1) / 55515497 = 13218 from by norm_num]
      have h2 : (2 : ZMod 733803839347) ^ 13218 = ((232562832822 : ℕ) : ZMod 733803839347) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem prime_F7_2 : Nat.Prime 5704689200685129054721 := by
  refine lucas_primality 5704689200685129054721 (21 : ZMod 5704689200685129054721) ?_ (fun q hq hd => ?_)
  · rw [show 5704689200685129054721 - 1 = 5704689200685129054720 from by norm_num]; reduce_mod_char
  · have e : 5704689200685129054721 - 1 = [2 ^ 9, 3 ^ 5, 5 ^ 1, 12497 ^ 1, 733803839347 ^ 1].prod := by norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 2 = 2852344600342564527360 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 2852344600342564527360 = ((5704689200685129054720 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 3 = 1901563066895043018240 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1901563066895043018240 = ((2079877874432748107725 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 5 = 1140937840137025810944 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 1140937840137025810944 = ((10029027896913374990 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 12497 = 456484692380981760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 456484692380981760 = ((1509085296944985134886 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq prime_733803839347).mp (hq.dvd_of_dvd_pow hqx)
      subst h1; rw [show (5704689200685129054721 - 1) / 733803839347 = 7774133760 from by norm_num]
      have h2 : (21 : ZMod 5704689200685129054721) ^ 7774133760 = ((5188443542004454288865 : ℕ) : ZMod 5704689200685129054721) := by push_cast; reduce_mod_char
      rw [h2]; exact natCast_ne_one_zmod (by norm_num) (by norm_num)

theorem fermat7_powers {n : ℕ} {S : Finset ℕ} (hn : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n)
    (hge : ∀ z ∈ S, 2626 ≤ z)
    (h2 : 2 ∣ n) (h223 : 223 ∣ n) (ha : padicValNat 2 n % 256 = 128)
    (hforb : ∀ q : ℕ, q.Prime → q < 2100 →
      q ∉ ([2, 3, 5, 7, 19, 31, 223, 607] : List ℕ) → ¬ q ∣ n) :
    8 ∣ n.factorization 5704689200685129054721 ∧
    5704689200685129054721 ^ 8 ∣ n ∧ n.factorization 5704689200685129054721 % 128 ≠ 64 := by
  have he : n.factorization 2 % (2 * 128) = 128 := by rwa [Nat.factorization_def _ Nat.prime_two]
  have hF2_dvd : 5704689200685129054721 ∣ 2 ^ 128 + 1 :=
    dvd_pow_add_one_of_eq (by norm_num) (by push_cast; reduce_mod_char)
  have hF2n : 5704689200685129054721 ∣ n :=
    required_divisor hn Nat.prime_two h2 (by norm_num) hF2_dvd he
  have h2_7 : n.factorization 5704689200685129054721 % (2 * 1) ≠ 1 :=
    excluded_residue_pair hn hS hge prime_F7_2 hF2n
      (r := 223) (q := 7) (by norm_num) (by norm_num) h223 (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (dvd_pow_add_one_mod (r := 6) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
  have h2_277 : n.factorization 5704689200685129054721 % (2 * 2) ≠ 2 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 217) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 277 (by norm_num) (by norm_num) (by decide))
  have h2_17 : n.factorization 5704689200685129054721 % (2 * 4) ≠ 4 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 8) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 17 (by norm_num) (by norm_num) (by decide))
  have h2_769 : n.factorization 5704689200685129054721 % (2 * 64) ≠ 64 :=
    excluded_residue hn prime_F7_2 hF2n (by norm_num)
      (dvd_pow_add_one_mod (r := 751) (by norm_num) (by norm_num) (by push_cast; reduce_mod_char))
      (hforb 769 (by norm_num) (by norm_num) (by decide))
  have hx2_2 := lift_power_of_two (by decide) (one_dvd _) h2_7
  have hx2_4 := lift_power_of_two (by decide) hx2_2 h2_277
  have hx2_8 := lift_power_of_two (by decide) hx2_4 h2_17
  exact ⟨hx2_8,power_divides hn prime_F7_2 hF2n hx2_8,h2_769⟩

-- Adapted from the sharedExponentSquare and splitSupport arguments.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.H2.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R4.lean#L604-L649 (via LTS Wiki)
/-- Each shared prime power gains at least one exponent in the odd component. -/
theorem shared_gain {a p t : ℕ} (pr : p.Prime) (od : Odd p) (pa : p^t ∣ a)
    (pd : p ∣ 2^a+1) : p^(t+1) ∣ 2^a+1 := by
  let _ : Fact p.Prime := ⟨pr⟩
  obtain ⟨b,hb⟩ := pa
  let x := (2:ℕ)^b
  have eq : (2:ℕ)^a=x^(p^t) := by rw [hb,Nat.mul_comm (p^t), pow_mul]
  have px : p ∣ x^(p^t)+1 := by simpa only [eq] using pd
  have base : p ∣ x+1 := by
    rw [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one,Nat.cast_pow,ZMod.pow_card_pow] at px
    simpa only [←ZMod.natCast_eq_zero_iff,Nat.cast_add,Nat.cast_one] using px
  have nx : ¬p ∣ x := fun dv => pr.not_dvd_one ((Nat.dvd_add_right dv).mp base)
  have lte := padicValNat.pow_add_pow od base nx (od.pow (n:=t))
  rw [one_pow,padicValNat.prime_pow] at lte
  have pos := pr.factorization_pos_of_dvd (Nat.succ_ne_zero x) base
  rw [Nat.factorization_def _ pr] at pos
  change 0<padicValNat p (x+1) at pos
  rw [eq]
  apply (pr.pow_dvd_iff_le_factorization (Nat.succ_ne_zero _)).mpr
  rw [Nat.factorization_def _ pr]
  change t+1≤padicValNat p (x^(p^t)+1)
  omega

/-- Decompose the exponent into one coprime block and at most |S| prime powers.
Each prime power in the second block divides n even after multiplying by its base. -/
theorem blocks {n a : ℕ} {S : Finset ℕ}
    (a0 : 0 < a) (root : 2^a+1 ∣ n)
    (hS : ∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) :
    ∃ (b : ℕ) (T : Finset ℕ), a = b * ∏ p ∈ T, p^a.factorization p ∧
      b.Coprime (2^a+1) ∧ T ⊆ S ∧
      ∀ p ∈ T, p ∣ 2^a+1 ∧ 0 < a.factorization p ∧ p^(a.factorization p + 1) ∣ n := by
  let P := a.primeFactors
  let T := P.filter (fun p=>p∣2^a+1)
  let B := P.filter (fun p=>¬p∣2^a+1)
  let b := ∏p∈B,p^a.factorization p
  have both : (∏p∈T,p^a.factorization p)*b=a :=
    (prod_filter_mul_prod_filter_not P (fun p=>p∣2^a+1) (fun p=>p^a.factorization p)).trans
      (Nat.prod_primeFactors_pow_factorization a0.ne').symm
  have info (p : ℕ) (hp : p ∈ T) :
      p ∈ S ∧ p ∣ 2^a+1 ∧ 0 < a.factorization p ∧ p^(a.factorization p + 1) ∣ n := by
    obtain ⟨mem,dv⟩ := mem_filter.mp hp
    obtain ⟨pr,pa,_⟩ := Nat.mem_primeFactors.mp mem
    have pos := pr.factorization_pos_of_dvd a0.ne' pa
    have ne : p ≠ 2 := fun e => ((even_two.pow_of_ne_zero a0.ne').add_one).not_two_dvd_nat (e ▸ dv)
    have od := Nat.odd_iff.mpr (pr.eq_two_or_odd.resolve_left ne)
    have gain := (shared_gain (t:=a.factorization p) pr od (Nat.ordProj_dvd a p) dv).trans root
    exact ⟨(hS _).mpr ⟨pr,ne,(Nat.pow_dvd_pow p (by omega : 2 ≤ a.factorization p+1)).trans gain⟩,
      dv,pos,gain⟩
  refine ⟨b,T,both.symm.trans (Nat.mul_comm _ b),?_,fun p hp => (info p hp).1,
    fun p hp => (info p hp).2⟩
  apply Nat.coprime_of_dvd
  intro p pp pb pc
  obtain ⟨v,vm,pv⟩ := (pp.prime.dvd_finsetProd_iff (fun v : ℕ=>v^a.factorization v)).mp pb
  have vp := (Nat.mem_primeFactors.mp (mem_filter.mp vm).1).1
  have same := (Nat.prime_dvd_prime_iff_eq pp vp).mp (pp.dvd_of_dvd_pow pv)
  exact (mem_filter.mp vm).2 (same ▸ pc)

/-- A square bound for the outside block plus sublinear bounds for individual
shared prime powers imply an absolute bound, with no control of their bases. -/
theorem recombine {a b k C : ℕ} (T : Finset ℕ) (u : ℕ → ℕ)
    (apos : 0 < a) (cpos : 0 < C) (eq : a = b * ∏ p ∈ T, u p)
    (card : T.card ≤ k) (bb : b^2 ≤ C*a)
    (uu : ∀ p ∈ T, (u p)^(2*(k+1)) ≤ C*a) :
    a ≤ C^(2*k+1) := by
  have prod : (∏ p ∈ T, u p)^(2*(k+1)) ≤ (C*a)^k := by
    rw [← prod_pow]
    calc
      _ ≤ ∏ _p ∈ T, (C*a) := prod_le_prod' uu
      _ = (C*a)^T.card := prod_const _
      _ ≤ _ := Nat.pow_le_pow_right (Nat.mul_pos cpos apos) card
  have bound : a^(2*(k+1)) ≤ (C*a)^(2*k+1) := by
    calc
      _ = (b^2)^(k+1) * (∏ p ∈ T, u p)^(2*(k+1)) := by
        rw [← pow_mul, ← mul_pow, ← eq]
      _ ≤ (C*a)^(k+1) * (C*a)^k := Nat.mul_le_mul (Nat.pow_le_pow_left bb _) prod
      _ = _ := by rw [←pow_add,show k+1+k = 2*k+1 by omega]
  rw [show 2*(k+1) = 2*k+1+1 by omega,pow_succ,mul_pow, mul_comm (C^(2*k+1))] at bound
  exact Nat.le_of_mul_le_mul_left bound (pow_pos apos _)

/-- Square-root growth for divisors outside the odd component. -/
def H1 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 128 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n → a % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    (1:ℚ)/10000000 ≤ ∑ z ∈ S, 1/(z:ℚ) → S.card ≤ 19071 →
    (∃ y ∈ S, y ≤ 190710000000) →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    n.factorization 5704689200685129054721 % 128 ≠ 64 →
    ∀ d : ℕ, d ∣ a → d.Coprime (2^a+1) → d^2 ≤ C*a

/-- A power saving for each shared prime power separately. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ n : ℕ, let a := padicValNat 2 n
    Erdos1052.IsUnitaryPerfect n → ¬ Squarefree (n / 2 ^ a) →
    ∀ S : Finset ℕ, (∀ p, p ∈ S ↔ p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n) →
    (∀ z ∈ S, 128 ≤ z ∧ S.card + 3 ≤ z) →
    ∏ z ∈ S, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (S.card : ℚ))) ≤ 2101 / 2097 →
    4 ∣ a → 3 ∣ n → 5 ∣ n → 7 ∣ n → 19 ∣ n →
    (∀ N : Finset ℕ, S ⊆ N → (∀ z ∈ N, z.Prime ∧ 128 ≤ z ∧ N.card + 3 ≤ z) →
      ∏ z ∈ N, (((z : ℚ) + 1) / ((z : ℚ) - 2 - (N.card : ℚ))) ≤ 2101 / 2097 →
      (∃ z ∈ N, z ∣ 2 ^ a + 1 ∧ z % 3 = 2) ∧
      ∀ z ∈ N, z % 3 = 2 → Even (n.factorization z)) →
    16 ∣ a → a % 64 ≠ 32 → 31 ∣ n →
    (∀ q : ℕ, q.Prime → q ∣ n → q < 5057 →
      q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 19 ∨ q = 31 ∨ q = 223 ∨ q = 607 ∨ q = 3967) →
    223 ∣ n → 607 ∣ n → 3967 ∣ n → 128 ≤ a →
    ∏ z ∈ S, (1 + 5 / (z : ℚ)) ≤ 5001 / 5000 → (∀ z ∈ S, 25000 ≤ z) →
    ¬ 8191 ∣ n → 7933 ∣ n → ¬ 7933 ^ 2 ∣ n → a % 256 = 128 →
    59649589127497217 ∈ S → 16 ∣ n.factorization 59649589127497217 →
    n.factorization 59649589127497217 % 128 ≠ 64 →
    n.factorization 59649589127497217 % 256 ≠ 128 →
    (1:ℚ)/10000000 ≤ ∑ z ∈ S, 1/(z:ℚ) → S.card ≤ 19071 →
    (∃ y ∈ S, y ≤ 190710000000) →
    5704689200685129054721 ∈ S → 8 ∣ n.factorization 5704689200685129054721 →
    n.factorization 5704689200685129054721 % 128 ≠ 64 →
    ∀ p ∈ S, p ∣ 2^a+1 → ∀ t : ℕ, 0 < t → p^t ∣ a → p^(t+1) ∣ n →
      (p^t)^(2*(19071+1)) ≤ C*a

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2.H3 := by
  rintro ⟨C₁,h₁⟩ ⟨C₂,h₂⟩
  let C := C₁ + C₂ + 1
  have up₁ : C₁ ≤ C := (Nat.le_add_right _ _).trans (Nat.le_succ _)
  have up₂ : C₂ ≤ C := (Nat.le_add_left _ _).trans (Nat.le_succ _)
  refine ⟨C^(2*19071+1),?_⟩
  intro n h ns S hS size thin four d3 d5 d7 d19 extn
    sixteen m64 d31 low d223 d607 d3967 ha slim hm no d7933 simple residue P pv px py
  let a := padicValNat 2 n
  have pos : 0 < a := lt_of_lt_of_le (by decide : 0 < 128) ha
  have two : 2 ∣ n := dvd_of_one_le_padicValNat pos
  have known : ∀ p ∈ ([3,5,7,19,31,223,607,3967,7933] : List ℕ), p ∣ n := by
    intro p hp
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact d3
    · exact d5
    · exact d7
    · exact d19
    · exact d31
    · exact d223
    · exact d607
    · exact d3967
    · exact d7933
  have mass := repeated_mass h S hS size hm known ha no low
  obtain ⟨card,small⟩ := small_support size thin mass
  obtain ⟨qe,qd,qr⟩ := fermat7_powers h hS
      (fun z hz => le_trans (by decide) (hm z hz)) two d223 residue (by
        intro q pr lt out dv
        rcases low q pr dv (lt_trans lt (by decide)) with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
        all_goals first | exact out (by decide) | exact (by decide : ¬3967 < 2100) lt)
  have Q : 5704689200685129054721 ∈ S := (hS _).mpr
    ⟨prime_F7_2,by decide,(Nat.pow_dvd_pow _ (by decide : 2 ≤ 8)).trans qd⟩
  have outside := h₁ n h ns S hS size thin four d3 d5 d7 d19 extn
    sixteen m64 d31 low d223 d607 d3967 ha slim hm no d7933 simple residue P pv px py mass card small Q qe qr
  have inside := h₂ n h ns S hS size thin four d3 d5 d7 d19 extn
    sixteen m64 d31 low d223 d607 d3967 ha slim hm no d7933 simple residue P pv px py mass card small Q qe qr
  have root : 2^a+1 ∣ n := by
    apply component_divisor h Nat.prime_two two (Nat.coprime_two_right.mpr
      (even_two.pow_of_ne_zero pos.ne').add_one)
    simp only [Nat.factorization_def _ Nat.prime_two, a, dvd_refl]
  obtain ⟨b,T,eq,bc,sub,info⟩ := blocks pos root hS
  have bd : b ∣ a := ⟨_,eq⟩
  refine recombine (C:=C) (k:=19071) T (fun p => p^a.factorization p) pos
    (Nat.succ_pos _) eq ((card_le_card sub).trans card) ?_ ?_
  · exact (outside b bd bc).trans (Nat.mul_le_mul_right _ up₁)
  intro p hp
  obtain ⟨pd,pt,pn⟩ := info p hp
  exact (inside p (sub hp) pd _ pt (Nat.ordProj_dvd a p) pn).trans
    (Nat.mul_le_mul_right _ up₂)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R2_H3_R2
