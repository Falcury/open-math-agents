import OMAReductions.R_oeis_a092356_R1

/-!
# Even UO-sigma multipliers

Credit: @Falcury. For k=4 we certify a 163-digit example with
2-adic valuation 66. The search balanced prime exponents of products
of divisor sums. Only the explicit factorization is used in the proof.

For arbitrary k write n = 2^a m with m odd. Separate the primes
occurring exactly once in m. Given a and the remaining part r, these
primes are forced in descending order. In state (r,D,T), the ratio
still to be supplied by the singletons is T/D. Take the largest prime
in its reduced denominator, update, and stop if no legal move remains.
Only t with 2^t dividing k*2^a need be tested. The equivalence
completion_iff proves both necessity and sufficiency of this test.
The two remaining questions ask for seeds, separating powers of two
from even multipliers with a nontrivial odd part.
-/

namespace OMA.R_oeis_a092356_R1_H1_R1
open ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2284bb8dec40de4bd9dbedced6f1f3ae121463a3/proofs/Erdos470.erdos_470.variants.odd_weird_10_pow_21.R1.H1.R2.H3.R1.H4.R2.H4.R1.H1.R1.H4.R1.H3.R1.H2.R1.H2.R1.H3.lean#L32-L48 (via LTS Wiki)
private theorem sigma_list (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    sigma 1 ((l.map fun x => x.1 ^ x.2).prod) = (l.map fun x => sigma 1 (x.1 ^ x.2)).prod := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, List.map_cons, List.prod_cons]
    have hcop : (a.1 ^ a.2).Coprime (l.map fun x => x.1 ^ x.2).prod := by
      rw [Nat.coprime_list_prod_right_iff]
      intro x hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
      have hab := (List.pairwise_cons.mp hs).1 b hb
      have hcop' : a.1.Coprime b.1 :=
        (Nat.coprime_primes (hp a (by simp)) (hp b (by simp [hb]))).mpr hab.ne
      exact (hcop'.pow_left _).pow_right _
    rw [isMultiplicative_sigma.map_mul_of_coprime hcop,
      ih (fun x hx => hp x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hs).2]

private lemma sigma_value (l : List (ℕ × ℕ)) (hp : ∀ x ∈ l, x.1.Prime)
    (hs : l.Pairwise (fun x y => x.1 < y.1)) :
    (∑ d ∈ (l.map fun x : ℕ × ℕ => x.1 ^ x.2).prod.divisors, d) =
      (l.map fun x => (∑ i ∈ Finset.range (x.2+1), x.1^i)).prod := by
  rw [← sigma_one_apply, sigma_list l hp hs]
  apply congrArg List.prod
  apply List.map_congr_left
  intro x hx
  exact sigma_one_apply_prime_pow (hp x hx)

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 30000 in
theorem four :
    ∃ a m : ℕ, 1 ≤ a ∧ 1 ≤ m ∧ m % 2 = 1 ∧
      (2 ^ a + 1) * (∑ d ∈ m.divisors, d) = 4 * 2 ^ a * m := by
  let l : List (ℕ × ℕ) := [
    (3, 19), (5, 14), (7, 8), (11, 6), (13, 5), (17, 3),
    (19, 4), (23, 1), (29, 1), (31, 1), (37, 1), (41, 1),
    (43, 1), (61, 2), (67, 1), (71, 1), (79, 1), (97, 1),
    (103, 1), (137, 1), (151, 2), (157, 1), (163, 1), (181, 1),
    (197, 1), (199, 1), (397, 1), (547, 1), (577, 1), (911, 1),
    (1063, 1), (1093, 1), (1181, 1), (1303, 1), (1741, 1), (2113, 1),
    (31271, 1), (45319, 1), (312709, 1), (432749, 1), (4327489, 1)]
  let m := (l.map fun x => x.1 ^ x.2).prod
  refine ⟨66,m,by decide,?_,?_,?_⟩
  · unfold m l
    decide +kernel
  · unfold m l
    decide +kernel
  have hp : ∀ x ∈ l, x.1.Prime := by
    simp only [l, List.forall_mem_cons, List.not_mem_nil, false_implies, forall_const, and_true]
    norm_num
  have hs : l.Pairwise (fun x y => x.1 < y.1) := by
    unfold l
    decide +kernel
  unfold m
  rw [sigma_value l hp hs]
  unfold l
  decide +kernel

open Finset

/-- If odd primes P complete the balance D/T, the largest prime in
P must be the largest prime factor of D after cancellation. -/
theorem forced_max (D T : ℕ) (pos : 0 < D) (P : Finset ℕ) (ne : P.Nonempty)
    (pr : ∀ p ∈ P, p.Prime ∧ Odd p)
    (balance : D * (∏ p ∈ P, (p+1)) = T * (∏ p ∈ P, p)) :
    (D / D.gcd T).primeFactors.sup id = P.max' ne := by
  let g := D.gcd T
  have gp : 0 < g := Nat.gcd_pos_of_pos_left T pos
  have rel : D/g * (∏ p ∈ P, (p+1)) = T/g * (∏ p ∈ P, p) := by
    apply Nat.eq_of_mul_eq_mul_left gp
    rw [← mul_assoc,← mul_assoc,Nat.mul_div_cancel' (Nat.gcd_dvd_left D T),
      Nat.mul_div_cancel' (Nat.gcd_dvd_right D T)]
    exact balance
  have co : (D/g).Coprime (T/g) := Nat.coprime_div_gcd_div_gcd gp
  have dvd : D/g ∣ ∏ p ∈ P, p := by
    apply co.dvd_of_dvd_mul_left
    rw [← rel]
    exact dvd_mul_right _ _
  let q := P.max' ne
  have qin : q ∈ P := P.max'_mem ne
  obtain ⟨pq,oq⟩ := pr _ qin
  apply le_antisymm
  · apply Finset.sup_le
    intro p hp
    have pp := Nat.prime_of_mem_primeFactors hp
    have pd := (Nat.dvd_of_mem_primeFactors hp).trans dvd
    obtain ⟨r,hr,h⟩ := (pp.prime.dvd_finsetProd_iff id).mp pd
    exact (Nat.le_of_dvd (pr r hr).1.pos h).trans (P.le_max' r hr)
  · have no : ¬ q ∣ ∏ p ∈ P, (p+1) := by
      intro h
      obtain ⟨p,hp,hdiv⟩ := (pq.prime.dvd_finsetProd_iff (fun x => x+1)).mp h
      have lo := Nat.le_of_dvd (Nat.succ_pos p) hdiv
      have hi : p ≤ q := P.le_max' p hp
      have oddp := Nat.odd_iff.mp (pr p hp).2
      have oddq := Nat.odd_iff.mp oq
      have eq : p = q := by omega
      subst p
      have h1 := (Nat.dvd_add_right (dvd_refl q)).mp hdiv
      exact pq.not_dvd_one h1
    have qd : q ∣ D/g := by
      have h : q ∣ D/g * (∏ p ∈ P, (p+1)) := by
        rw [rel]
        exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id qin) _
      exact (pq.dvd_mul.mp h).resolve_right no
    have dp : 0 < D/g := Nat.div_pos (Nat.le_of_dvd pos (Nat.gcd_dvd_left D T)) gp
    exact Finset.le_sup (f:=id) ((Nat.mem_primeFactors_of_ne_zero dp.ne').mpr ⟨pq,qd⟩)

/-- Starting with the repeated factors, greedily adjoining the largest
uncancelled prime reconstructs any valid squarefree completion. -/
theorem rebuild (next : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (rule : next = fun s : ℕ × ℕ × ℕ =>
      let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
      if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s)
    (P : Finset ℕ) (m D T : ℕ) (pos : 0 < D)
    (pr : ∀ p ∈ P, p.Prime ∧ Odd p ∧ ¬ p ∣ m)
    (balance : D * (∏ p ∈ P, (p+1)) = T * (∏ p ∈ P, p)) :
    next^[P.card] (m,D,T) =
      (m * (∏ p ∈ P, p), D * (∏ p ∈ P, (p+1)), T * (∏ p ∈ P, p)) := by
  induction P using Finset.strongInductionOn generalizing m D T with
  | _ P ih =>
    rcases P.eq_empty_or_nonempty with emp | ne
    · simp [emp]
    let q := P.max' ne
    have qin : q ∈ P := P.max'_mem ne
    obtain ⟨pq,oq,nq⟩ := pr _ qin
    have gt : 2 < q := by
      have := pq.two_le
      have := Nat.odd_iff.mp oq
      omega
    have hx : next (m,D,T) = (m*q,D*(q+1),T*q) := by
      have h := forced_max D T pos P ne (fun p hp => ⟨(pr p hp).1,(pr p hp).2.1⟩) balance
      rw [rule]
      dsimp only
      rw [h, if_pos ⟨gt,nq⟩]
    have rest (p : ℕ) (hp : p ∈ P.erase q) : p.Prime ∧ Odd p ∧ ¬ p ∣ m*q := by
      obtain ⟨nep,hp⟩ := Finset.mem_erase.mp hp
      obtain ⟨pp,op,np⟩ := pr p hp
      exact ⟨pp,op,fun hd => nep ((Nat.prime_dvd_prime_iff_eq pp pq).mp
        ((pp.dvd_mul.mp hd).resolve_left np))⟩
    have A := Finset.mul_prod_erase P (fun p => p+1) qin
    have B := Finset.mul_prod_erase P (fun p => p) qin
    have small : D*(q+1)*(∏ p ∈ P.erase q, (p+1)) = T*q*(∏ p ∈ P.erase q, p) := by
      rwa [mul_assoc,mul_assoc,A,B]
    have recH := ih (P.erase q) (Finset.erase_ssubset qin) (m*q) (D*(q+1)) (T*q)
      (by positivity) rest small
    rw [← Finset.card_erase_add_one qin, Function.iterate_succ_apply, hx, recH,
        mul_assoc, mul_assoc, mul_assoc, A, B]

theorem preserve (next : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (rule : next = fun s : ℕ × ℕ × ℕ =>
      let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
      if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s)
    (A B m : ℕ) (hm : Odd m) (t : ℕ) :
    let s := next^[t] (m,A*sigma 1 m,B*m)
    Odd s.1 ∧ s.2.1 = A*sigma 1 s.1 ∧ s.2.2 = B*s.1 := by
  induction t with
  | zero => exact ⟨hm,rfl,rfl⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    generalize next^[i] (m,A*sigma 1 m,B*m) = u at ih ⊢
    obtain ⟨r,d,b⟩ := u
    obtain ⟨ho,hd,hb⟩ := ih
    rw [rule]
    dsimp only at *
    split
    · rename_i h
      let p := (d / d.gcd b).primeFactors.sup id
      have h2 : 2 < p := h.1
      have ne : (d / d.gcd b).primeFactors.Nonempty := by
        by_contra! e
        simp [p,e] at h2
      have hmem : p ∈ (d / d.gcd b).primeFactors := by
        simpa [p] using (Finset.sup_mem_of_nonempty (f:=id) ne)
      have hp := Nat.prime_of_mem_primeFactors hmem
      have hc := (hp.coprime_iff_not_dvd.mpr h.2).symm
      have hs : sigma 1 p = p+1 := by
        simpa [Finset.sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
      refine ⟨ho.mul (hp.odd_of_ne_two h2.ne'),?_,?_⟩
      · change d*(p+1) = A*sigma 1 (r*p)
        rw [hd,isMultiplicative_sigma.map_mul_of_coprime hc,hs,mul_assoc]
      · change b*p = B*(r*p)
        rw [hb,mul_assoc]
    · exact ⟨ho,hd,hb⟩

/-- Separate exactly the primes occurring to the first power. -/
theorem split_odd (m : ℕ) (hm : Odd m) :
    ∃ r : ℕ, ∃ P : Finset ℕ,
      Odd r ∧ (∀ p : ℕ, p.Prime → p ∣ r → p^2 ∣ r) ∧
      (∀ p ∈ P, p.Prime ∧ Odd p ∧ ¬ p ∣ r) ∧
      m = r * (∏ p ∈ P, p) ∧ sigma 1 m = sigma 1 r * ∏ p ∈ P, (p+1) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    by_cases h : ∀ p : ℕ, p.Prime → p ∣ m → p^2 ∣ m
    · exact ⟨m,∅,hm,h,by simp⟩
    push Not at h
    obtain ⟨p,hp,hd,h2⟩ := h
    obtain ⟨x,rfl⟩ := hd
    have ⟨op,ox⟩ := Nat.odd_mul.mp hm
    have hnx : ¬ p ∣ x := by
      intro hx
      exact h2 (by rw [sq]; exact mul_dvd_mul_left p hx)
    have lt : x < p*x := by simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ox.pos
    obtain ⟨r,P,hr,rep,pr,xe,se⟩ := ih x lt ox
    have hnr : ¬ p ∣ r := by
      intro hd
      exact hnx (by rw [xe]; exact dvd_mul_of_dvd_left hd _)
    have hP : p ∉ P := by
      intro hpP
      apply hnx
      rw [xe]
      exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem id hpP) _
    refine ⟨r,insert p P,hr,rep,?_,?_,?_⟩
    · intro q hq
      rcases Finset.mem_insert.mp hq with rfl|hq
      · exact ⟨hp,op,hnr⟩
      exact pr _ hq
    · rw [prod_insert hP,xe]
      ring
    · have hsp : sigma 1 p = p+1 := by
        simpa [sum_range_succ,add_comm] using sigma_one_apply_prime_pow (i:=1) hp
      rw [isMultiplicative_sigma.map_mul_of_coprime (hp.coprime_iff_not_dvd.mpr hnx),
        prod_insert hP,se,hsp]
      ring

/-- Each new prime consumes at least one factor of two. -/
theorem fuel (B r D : ℕ) (P : Finset ℕ)
    (odd : Odd (r * ∏ p ∈ P, p)) (pr : ∀ p ∈ P, Odd p)
    (bal : D * (∏ p ∈ P, (p+1)) = B*r * (∏ p ∈ P, p)) :
    2^P.card ∣ B := by
  have dv : 2^P.card ∣ ∏ p ∈ P, (p+1) := by
    rw [← Finset.prod_const]
    apply Finset.prod_dvd_prod_of_dvd
    intro p hp
    obtain ⟨a,ha⟩ := pr p hp
    exact ⟨a+1,by omega⟩
  have cop := (Nat.coprime_two_left.mpr odd).pow_left P.card
  apply cop.dvd_of_dvd_mul_right
  rw [← mul_assoc,← bal]
  exact dvd_mul_of_dvd_right dv _

/-- For any positive A,B the odd abundancy equation has an exact test
over seeds without singleton factors. For each fixed seed only the
exponents t with 2^t dividing B need ever be tried. -/
theorem completion_iff (A B : ℕ) (ha : 0 < A)
    (next : ℕ × ℕ × ℕ → ℕ × ℕ × ℕ)
    (rule : next = fun s : ℕ × ℕ × ℕ =>
      let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
      if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s) :
    (∃ m, Odd m ∧ A * sigma 1 m = B*m) ↔
    ∃ r t : ℕ, Odd r ∧ (∀ p : ℕ, p.Prime → p ∣ r → p^2 ∣ r) ∧ 2^t ∣ B ∧
      let s := next^[t] (r,A*sigma 1 r,B*r)
      s.2.1 = s.2.2 := by
  constructor
  · rintro ⟨m,hm,eq⟩
    obtain ⟨r,P,hr,rep,pr,me,se⟩ := split_odd m hm
    have bal : A*sigma 1 r*(∏ p ∈ P, (p+1)) = B*r*(∏ p ∈ P, p) := by
      rwa [mul_assoc, ← se, mul_assoc B, ← me]
    have pow := fuel B r (A*sigma 1 r) P (me ▸ hm) (fun p h => (pr p h).2.1) bal
    refine ⟨r,P.card,hr,rep,pow,?_⟩
    have pos := Nat.mul_pos ha (sigma_pos_iff.mpr hr.pos : 0 < sigma 1 r)
    dsimp only
    rw [rebuild next rule P r _ _ pos pr bal]
    exact bal
  · rintro ⟨r,t,hr,_,_,eq⟩
    obtain ⟨o,h1,h2⟩ := preserve next rule A B r hr t
    exact ⟨_,o,h1.symm.trans (eq.trans h2)⟩

/-- Find a seed whose forced completion balances, for powers of two from 8 on. -/
def H1 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k % 2 = 0 → (∃ b : ℕ, k = 2^b) →
    ∃ a r t : ℕ, Odd r ∧ (∀ p : ℕ, p.Prime → p ∣ r → p^2 ∣ r) ∧
      2^t ∣ k * 2^a ∧
      let A := if a = 0 then 1 else 2^a + 1
      let next := fun s : ℕ × ℕ × ℕ =>
        let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
        if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s
      let s := next^[t] (r, A*sigma 1 r, k*2^a*r)
      s.2.1 = s.2.2

/-- The remaining even multipliers with a nontrivial odd part. -/
def H2 : Prop :=
  ∀ k : ℕ, 6 ≤ k → k % 2 = 0 → (∀ b : ℕ, k ≠ 2^b) →
    ∃ a r t : ℕ, Odd r ∧ (∀ p : ℕ, p.Prime → p ∣ r → p^2 ∣ r) ∧
      2^t ∣ k * 2^a ∧
      let A := if a = 0 then 1 else 2^a + 1
      let next := fun s : ℕ × ℕ × ℕ =>
        let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
        if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s
      let s := next^[t] (r, A*sigma 1 r, k*2^a*r)
      s.2.1 = s.2.2

theorem main : H1 → H2 → OMA.R_oeis_a092356_R1.H1 := by
  intro binary mixed k hk even
  by_cases small : k < 6
  · rcases (show k = 2 ∨ k = 4 by omega) with rfl|rfl
    · right
      exact ⟨1,3,by decide +kernel⟩
    · exact Or.inr four
  have large : 6 ≤ k := by omega
  have test :
    ∃ a r t : ℕ, Odd r ∧ (∀ p : ℕ, p.Prime → p ∣ r → p^2 ∣ r) ∧
      2^t ∣ k * 2^a ∧
      let A := if a = 0 then 1 else 2^a + 1
      let next := fun s : ℕ × ℕ × ℕ =>
        let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
        if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s
      let s := next^[t] (r, A*sigma 1 r, k*2^a*r)
      s.2.1 = s.2.2 := by
    by_cases h : ∃ b : ℕ, k = 2^b
    · exact binary k large even h
    · exact mixed k large even (not_exists.mp h)
  obtain ⟨a,r,t,hr,rep,pow,h⟩ := test
  let next := fun s : ℕ × ℕ × ℕ =>
      let p := (s.2.1 / s.2.1.gcd s.2.2).primeFactors.sup id
      if 2 < p ∧ ¬ p ∣ s.1 then (s.1*p, s.2.1*(p+1), s.2.2*p) else s
  let A : ℕ := if a = 0 then 1 else 2^a+1
  have pos : 0 < A := by unfold A; split <;> positivity
  obtain ⟨m,hm,eq⟩ := (completion_iff A (k * 2^a) pos next rfl).mpr
    ⟨r,t,hr,rep,pow,h⟩
  rw [sigma_one_apply] at eq
  by_cases ha : a = 0
  · exact Or.inl ⟨m,hm.pos,Nat.odd_iff.mp hm,by simpa [A,ha] using eq⟩
  · exact Or.inr ⟨a,m,by omega,hm.pos,Nat.odd_iff.mp hm,by simpa [A,ha] using eq⟩

end OMA.R_oeis_a092356_R1_H1_R1
