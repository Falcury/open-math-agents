import OMAReductions.R_oeis_a100571_R1

/-!
OEIS A100571, odd tail. Credit: @Falcury.

For q = m³ minus a block of m-1 primes below m², write
M(r) = ∑_{d|r, d≤m} μ(d) and w(p) = floor(log₂ p).
We prove the exact prime detector
  M(q) ∑_{p|q, p>m} w(p) − ∑_{pr=q, p>m, r>m} w(p) M(r)
  = [q prime] w(q)
where p runs over distinct prime factors. In particular prime powers
have no residual contribution. In the correction both factors are
strictly between m and m². The two mean estimates below remain open.
-/

namespace OMA.R_oeis_a100571_R1_H2_R1
open Finset ArithmeticFunction

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2760658754b6348277942cfb8aff03c7f792c6/proofs/mo-194124.lean#L55-L59 (via LTS Wiki)
private lemma mu_sum (k : ℕ) :
    ∑ d ∈ k.divisors, moebius d = if k = 1 then 1 else 0 := by
  have he := congrArg (fun f : ArithmeticFunction ℤ => f k) moebius_mul_coe_zeta
  simpa only [coe_mul_zeta_apply, one_apply] using he

-- Every small divisor survives the removal of one large prime.
private lemma remove_large (q m p : ℕ) (h : p ∈ q.primeFactors) (hp : m < p) :
    (q.divisors.filter (· ≤ m)) = ((q/p).divisors.filter (· ≤ m)) := by
  obtain ⟨pr,dvd,ne⟩ := Nat.mem_primeFactors.mp h
  have eq := Nat.mul_div_cancel' dvd
  have pos : q/p ≠ 0 := by intro e; rw [e,mul_zero] at eq; exact ne eq.symm
  ext d
  simp only [mem_filter,Nat.mem_divisors,ne,pos,ne_eq,not_false_eq_true,and_true]
  constructor
  · rintro ⟨hd,le⟩
    have nd : ¬ p ∣ d := by
      intro pd
      have := Nat.le_of_dvd (Nat.pos_of_dvd_of_pos hd (by omega)) pd
      omega
    exact ⟨(pr.coprime_iff_not_dvd.mpr nd).symm.dvd_of_dvd_mul_left
      (show d ∣ p*(q/p) by rwa [eq]),le⟩
  · rintro ⟨hd,le⟩
    exact ⟨dvd_trans hd (Nat.div_dvd_of_dvd dvd),le⟩

private lemma detect (m q : ℕ) (hm : 1 ≤ m) (hq : m < q) :
    let M := fun r : ℕ => ∑ d ∈ r.divisors.filter (· ≤ m), moebius d
    let P := q.primeFactors.filter (m < ·)
    M q * (∑ p ∈ P, (Nat.log 2 p : ℤ)) -
      (∑ p ∈ P.filter (fun p => m < q/p), (Nat.log 2 p : ℤ) * M (q/p)) =
      if q.Prime then (Nat.log 2 q : ℤ) else 0 := by
  intro M P
  have point (p : ℕ) (h : p ∈ P) :
      M q * (Nat.log 2 p : ℤ) -
        (if m < q/p then (Nat.log 2 p : ℤ) * M (q/p) else 0) =
        if q = p then (Nat.log 2 p : ℤ) else 0 := by
    obtain ⟨mem,hp⟩ := mem_filter.mp h
    obtain ⟨pr,dvd,ne⟩ := Nat.mem_primeFactors.mp mem
    have e : M q = M (q/p) := by unfold M; rw [remove_large q m p mem hp]
    have eq := Nat.mul_div_cancel' dvd
    have one : q/p = 1 ↔ q = p := by
      constructor
      · intro t; rw [t,mul_one] at eq; exact eq.symm
      · rintro rfl; exact Nat.div_self pr.pos
    rw [e]
    by_cases hlt : m < q/p
    · by_cases qp : q = p
      · have : q/p = 1 := one.mpr qp
        omega
      · rw [if_pos hlt,if_neg qp,mul_comm,sub_self]
    · have all : (q/p).divisors.filter (· ≤ m) = (q/p).divisors :=
        filter_eq_self.mpr fun d hd => (Nat.divisor_le hd).trans (by omega)
      rw [if_neg hlt,sub_zero]
      unfold M
      simp only [all,mu_sum,one]
      split <;> simp
  rw [mul_sum,sum_filter (s := P) (p := fun p => m < q/p),← sum_sub_distrib,sum_congr rfl point]
  rw [sum_ite_eq]
  simp [P,Nat.mem_primeFactors,hq,show q ≠ 0 by omega]

private lemma block_bound (m i : ℕ) (hm : 25 ≤ m)
    (last : Nat.nth Nat.Prime (i+m-2) < m^2) :
    let s := ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
    s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ m^2 < m^3-s := by
  intro s
  have sm : s < (m-1)*m^2 := by
    calc s < ∑ _j ∈ range (m-1), m^2 := by
           apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
           intro j hj
           have hj' := mem_range.mp hj
           exact (Nat.nth_monotone Nat.infinite_setOfPred_prime
             (show i+j ≤ i+m-2 by omega)).trans_lt last
         _ = _ := by simp
  have e : (m-1)*m^2+m^2 = m^3 := by
    rw [← Nat.succ_mul,show (m-1).succ = m by omega,show m^3=m*m^2 by ring]
  omega

private lemma bilinear_range (q p m : ℕ) (h : q ≤ m^3) (mem : p ∈ q.primeFactors)
    (hp : m < p) (hr : m < q/p) : p < m^2 ∧ q/p < m^2 := by
  have eq := Nat.mul_div_cancel' (Nat.mem_primeFactors.mp mem).2.1
  constructor
  · by_contra! hle
    have := Nat.mul_lt_mul_of_pos_left hr (show 0 < p by omega)
    have h' := Nat.mul_le_mul_right m hle
    rw [pow_succ] at h
    omega
  · by_contra! hle
    have := Nat.mul_lt_mul_of_pos_right hp (show 0 < q/p by omega)
    have h' := Nat.mul_le_mul_left m hle
    rw [pow_succ'] at h
    omega

/-- Quantitative version: more than one successful block per
2 log₂(m³) starts, even restricting to primes below m² in the block. -/
private lemma many (m : ℕ) (hm : 51 ≤ m)
    (low :
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  let M := fun r : ℕ => ∑ d ∈ r.divisors.filter (· ≤ m), moebius d
  let P := fun i : ℕ => (Q i).primeFactors.filter (m < ·)
  3 * (E.card : ℤ) < 2 * ∑ i ∈ E, M (Q i) * ∑ p ∈ P i, (Nat.log 2 p : ℤ))
    (high :
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  let M := fun r : ℕ => ∑ d ∈ r.divisors.filter (· ≤ m), moebius d
  let P := fun i : ℕ => (Q i).primeFactors.filter (m < ·)
  (∑ i ∈ E, ∑ p ∈ (P i).filter (fun p =>
      p < m^2 ∧ m < Q i/p ∧ Q i/p < m^2), (Nat.log 2 p : ℤ) * M (Q i/p)) ≤
    (E.card : ℤ)) :
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  E.card < 2 * (E.filter fun i => (Q i).Prime).card * Nat.log 2 (m^3) := by
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  let M := fun r : ℕ => ∑ d ∈ r.divisors.filter (· ≤ m), moebius d
  let P := fun i : ℕ => (Q i).primeFactors.filter (m < ·)
  let U := fun i : ℕ => M (Q i) * ∑ p ∈ P i, (Nat.log 2 p : ℤ)
  let V := fun i : ℕ => ∑ p ∈ (P i).filter (fun p =>
      p < m^2 ∧ m < Q i/p ∧ Q i/p < m^2), (Nat.log 2 p : ℤ) * M (Q i/p)
  change 3 * (E.card : ℤ) < 2 * ∑ i ∈ E, U i at low
  change (∑ i ∈ E, V i) ≤ (E.card : ℤ) at high
  have point (i : ℕ) (hi : i ∈ E) :
      U i - V i = if (Q i).Prime then (Nat.log 2 (Q i) : ℤ) else 0 := by
    have bound : m^2 < Q i := (block_bound m i (by omega) (mem_filter.mp hi).2.2).2
    have all : (P i).filter (fun p => p < m^2 ∧ m < Q i/p ∧ Q i/p < m^2) =
        (P i).filter (fun p => m < Q i/p) := by
      ext p
      simp only [mem_filter]
      refine ⟨fun h => ⟨h.1,h.2.2.1⟩,?_⟩
      rintro ⟨mem,hr⟩
      obtain ⟨hp,hpm⟩ := mem_filter.mp mem
      obtain ⟨a,b⟩ := bilinear_range (Q i) p m (Nat.sub_le _ _) hp hpm hr
      exact ⟨mem,a,hr,b⟩
    unfold V
    rw [all]
    exact detect m (Q i) (by omega) (by nlinarith)
  let F := E.filter fun i => (Q i).Prime
  have eq : (∑ i ∈ E, U i) - (∑ i ∈ E, V i) = ∑ i ∈ F, (Nat.log 2 (Q i) : ℤ) := by
    rw [← sum_sub_distrib,sum_congr rfl point,← sum_filter]
  have upper : (∑ i ∈ F, (Nat.log 2 (Q i) : ℤ)) ≤ (F.card : ℤ) * Nat.log 2 (m^3) := by
    calc _ ≤ ∑ _i ∈ F, (Nat.log 2 (m^3) : ℤ) := by
           apply sum_le_sum
           intro i _
           exact_mod_cast Nat.log_mono_right (b := 2) (show Q i ≤ m^3 from Nat.sub_le _ _)
         _ = _ := by simp
  have lt : (E.card : ℤ) < 2 * F.card * Nat.log 2 (m^3) := by linarith
  exact_mod_cast lt

-- Explicit witnesses for the 13 odd m from 25 through 49.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/8a2760658754b6348277942cfb8aff03c7f792c6/reductions/oeis-a100571.R1.lean#L9-L69 (via LTS Wiki)
set_option maxRecDepth 10000 in
set_option maxHeartbeats 2400000 in
private lemma small (m : ℕ) (hm : 25 ≤ m) (odd : m % 2 = 1) (lt : m < 51) :
    ∃ i : ℕ, let s := ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
             s + Nat.nth Nat.Prime (i+m-2) < m^3 ∧ (m^3-s).Prime := by
  let p := fun j : ℕ => ([2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277] : List ℕ).getD j 0
  let start := fun j : ℕ => ([0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 5, 0, 19, 0, 3, 0, 10, 0, 9, 0, 5, 0, 2, 0, 2, 0, 1, 0, 6, 0, 11, 0, 13, 0, 5, 0] : List ℕ).getD j 0
  have indices : ∀ j : Fin 59, (p j).Prime ∧ Nat.count Nat.Prime (p j) = j.val := by decide +kernel
  have lookup (j : ℕ) (hj : j < 59) : Nat.nth Nat.Prime j = p j := by
    obtain ⟨hp,hc⟩ := indices ⟨j,hj⟩
    calc
      Nat.nth Nat.Prime j = Nat.nth Nat.Prime (Nat.count Nat.Prime (p j)) := congrArg _ hc.symm
      _ = p j := Nat.nth_count hp
  have block (i k : ℕ) (hk : i+k ≤ 59) :
      (∑ j ∈ Finset.range k, Nat.nth Nat.Prime (i+j)) = ∑ j ∈ Finset.range k, p (i+j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact lookup _ (by have := Finset.mem_range.mp hj; omega)
  let qs : List ℕ := [14173, 16223, 22679, 26833, 32771, 39989, 47911, 56237, 65657, 74887, 84947, 96643, 111847]
  have certified (x : ℕ) (hx : x ∈ qs) : x.Prime := by
    simp only [qs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> norm_num
  have check : ∀ n : Fin 51, 25 ≤ n.val → n.val % 2 = 1 →
      let i := start n
      let s := ∑ j ∈ range (n.val-1), p (i+j)
      i+n.val ≤ 60 ∧ s + p (i+n.val-2) < n.val^3 ∧ (n.val^3-s) ∈ qs := by
    decide +kernel
  obtain ⟨le,hlt,hp⟩ := check ⟨m,lt⟩ hm odd
  change start m + m ≤ 60 at le
  refine ⟨start m,?_⟩
  dsimp only
  rw [block _ _ (by omega),lookup _ (by omega)]
  exact ⟨hlt,certified _ hp⟩

/-- Lower bound for a truncated Möbius divisor sum times the
additive function counting large distinct prime factors with binary weights. -/
def H1 : Prop :=
  ∀ m : ℕ, 51 ≤ m → m % 2 = 1 →
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  let M := fun r : ℕ => ∑ d ∈ r.divisors.filter (· ≤ m), moebius d
  let P := fun i : ℕ => (Q i).primeFactors.filter (m < ·)
  3 * (E.card : ℤ) < 2 * ∑ i ∈ E, M (Q i) * ∑ p ∈ P i, (Nat.log 2 p : ℤ)

/-- Upper bound for the bilinear correction restricted to the middle range. -/
def H2 : Prop :=
  ∀ m : ℕ, 51 ≤ m → m % 2 = 1 →
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  let M := fun r : ℕ => ∑ d ∈ r.divisors.filter (· ≤ m), moebius d
  let P := fun i : ℕ => (Q i).primeFactors.filter (m < ·)
  (∑ i ∈ E, ∑ p ∈ (P i).filter (fun p =>
      p < m^2 ∧ m < Q i/p ∧ Q i/p < m^2), (Nat.log 2 p : ℤ) * M (Q i/p)) ≤
    (E.card : ℤ)

theorem main : H1 → H2 → OMA.R_oeis_a100571_R1.H2 := by
  intro h1 h2 m hm odd
  by_cases lt : m < 51
  · exact small m hm odd lt
  let E := (range (m^2)).filter fun i => 0 < i ∧ Nat.nth Nat.Prime (i+m-2) < m^2
  let Q := fun i : ℕ => m^3 - ∑ j ∈ range (m-1), Nat.nth Nat.Prime (i+j)
  have lt : E.card < 2 * (E.filter fun i => (Q i).Prime).card * Nat.log 2 (m^3) :=
    many m (by omega) (h1 m (by omega) odd) (h2 m (by omega) odd)
  have ne : (E.filter fun i => (Q i).Prime).Nonempty := by
    apply card_pos.mp
    by_contra! h
    rw [show (E.filter fun i => (Q i).Prime).card = 0 by omega] at lt
    simp at lt
  obtain ⟨i,hi⟩ := ne
  obtain ⟨mem,pr⟩ := mem_filter.mp hi
  exact ⟨i,(block_bound m i hm (mem_filter.mp mem).2.2).1,pr⟩

end OMA.R_oeis_a100571_R1_H2_R1
