import OMAReductions.R_oeis_a304721_R1

/-!
Squarefree shifts for OEIS A304721. The finite prefix is a separate step.
For the infinite part only consider m for which many shifts have large
prime-square divisors. The double count in rare_cover bounds the size
of this set in each geometric interval. The density-zero result for
A304721 is unconditional.
Credit: @Falcury. The finite cutoff includes the list in the b-file of
Zhi-Wei Sun. See also @para1lel's direct cutoff approach in PR #247210.
-/

namespace OMA.R_oeis_a304721_R1_H2_R2

open Finset OMA.S_oeis_a304721

private lemma exp_period {n a b : ℕ} (h : Nat.Coprime 4 n)
    (e : a ≡ b [MOD n.totient]) : 4^a ≡ 4^b [MOD n] := by
  have aux (k : ℕ) : 4^k ≡ 4^(k % n.totient) [MOD n] := by
    have H := ((Nat.ModEq.pow_totient h).pow (k / n.totient)).mul_left (4^(k % n.totient))
    rwa [one_pow, mul_one, ← pow_mul, ← pow_add, Nat.mod_add_div] at H
  exact (aux a).trans ((congrArg (fun x => 4^x) (show a % n.totient = b % n.totient from e)) ▸
    (aux b).symm)

/-- In each class modulo p-1 the bad indices occupy at most one class
modulo p²(p-1). Lift the exponent first modulo p, then modulo p². -/
theorem collision {m p i j : ℕ} (hp : p.Prime) (hi : 0 < i) (hj : 0 < j)
    (a : 4^i ≡ m+i [MOD p^2]) (b : 4^j ≡ m+j [MOD p^2])
    (e : i ≡ j [MOD p-1]) : i ≡ j [MOD p^2 * (p-1)] := by
  have hcp : p.Coprime (p-1) := (Nat.coprime_self_sub_right hp.one_lt.le).2 (by simp)
  apply (Nat.modEq_and_modEq_iff_modEq_mul (hcp.pow_left 2)).mp
  refine ⟨?_, e⟩
  apply Nat.ModEq.add_left_cancel' m
  refine a.symm.trans (Nat.ModEq.trans ?_ b)
  by_cases ht : p = 2
  · subst p
    have u (k : ℕ) (hk : 0 < k) : 4^k ≡ 0 [MOD 2^2] :=
      Nat.modEq_zero_iff_dvd.mpr (dvd_pow_self 4 hk.ne')
    exact (u _ hi).trans (u _ hj).symm
  have h4 : Nat.Coprime 4 p := by
    have h2 : p.Coprime 2 := hp.coprime_iff_not_dvd.mpr fun h =>
      ht (le_antisymm (Nat.le_of_dvd (by decide) h) hp.two_le)
    exact h2.symm.pow_left 2
  have hmod : 4^i ≡ 4^j [MOD p] := exp_period h4 (by rwa [Nat.totient_prime hp])
  have hd : p ∣ p^2 := dvd_pow_self p (by decide)
  have he : i ≡ j [MOD p] := Nat.ModEq.add_left_cancel' m
    ((a.of_dvd hd).symm.trans (hmod.trans (b.of_dvd hd)))
  apply exp_period (h4.pow_right 2)
  rw [Nat.totient_prime_pow hp (by decide), show 2-1 = 1 from rfl, pow_one]
  exact (Nat.modEq_and_modEq_iff_modEq_mul hcp).mp ⟨he, e⟩

theorem single_prime (m K p : ℕ) (hp : p.Prime) :
    #((Ioc 0 K).filter (fun k => 4^k ≡ m+k [MOD p^2])) ≤ K / p^2 + (p-1) := by
  let D := p^2 * (p-1)
  have h := hp.two_le
  have hD : 0 < D := Nat.mul_pos (by positivity) (by omega)
  calc
    _ ≤ #((range (K/D+1)) ×ˢ (range (p-1))) := by
      apply card_le_card_of_injOn (fun k => (k/D, k%(p-1)))
      · intro i hi
        have hi' := mem_Ioc.mp (mem_filter.mp hi).1
        exact mem_product.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hi'.2)),
          mem_range.mpr (Nat.mod_lt i (by omega))⟩
      · intro i hi j hj heq
        have hi' := mem_filter.mp hi
        have hj' := mem_filter.mp hj
        exact Nat.ext_div_modEq (congrArg Prod.fst heq : i / D = j / D)
          (collision hp (mem_Ioc.mp hi'.1).1 (mem_Ioc.mp hj'.1).1 hi'.2 hj'.2
            (congrArg Prod.snd heq : i%(p-1) = j%(p-1)))
    _ ≤ _ := by
      rw [card_product, card_range, card_range, Nat.add_mul, one_mul]
      exact Nat.add_le_add_right (by
        dsimp [D]
        rw [← Nat.div_div_eq_div_mul]
        exact Nat.div_mul_le_self _ _) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b3f5e503c4e11184a5a13ad896c02e368dafa93/reductions/Erdos978.erdos_978.variants.sub_two.R1.H2.R1.lean#L80-L88 (via LTS Wiki)
lemma div_square_step (X t : ℕ) (ht : 0 < t) :
    X / (t + 1) ^ 2 + X / (t + 1) ≤ X / t := by
  have hstep : (X / (t + 1) ^ 2) * (t + 1) ≤ X / (t + 1) := by
    apply (Nat.le_div_iff_mul_le (Nat.succ_pos t)).mpr
    rw [Nat.mul_assoc, ← pow_two]
    exact Nat.div_mul_le_self X _
  apply (Nat.le_div_iff_mul_le ht).mpr
  have hdiv := Nat.div_mul_le_self X (t + 1)
  nlinarith only [hstep, hdiv, Nat.zero_le (X / (t + 1) ^ 2)]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b3f5e503c4e11184a5a13ad896c02e368dafa93/reductions/Erdos978.erdos_978.variants.sub_two.R1.H2.R1.lean#L91-L106 (via LTS Wiki)
lemma sum_div_square (X Y B : ℕ) (hY : 0 < Y) :
    (∑ p ∈ Finset.Ioc Y B, X / p ^ 2) ≤ X / Y := by
  by_cases hb : Y ≤ B
  · suffices h : (∑ p ∈ Finset.Ioc Y B, X / p ^ 2) + X / B ≤ X / Y by
      exact (Nat.le_add_right _ _).trans h
    induction B, hb using Nat.le_induction with
    | base => simp
    | succ b hb ih =>
      have hI : Finset.Ioc Y (b + 1) = insert (b + 1) (Finset.Ioc Y b) := by
        ext p
        simp only [Finset.mem_Ioc, Finset.mem_insert]
        omega
      rw [hI, Finset.sum_insert (by simp)]
      have hstep := div_square_step X b (by omega)
      omega
  · simp [Finset.Ioc_eq_empty (by omega : ¬ Y < B)]


theorem small_squares (m K y : ℕ) :
    4 * #((Ioc 0 K).filter (fun k => ∃ p ∈ Ioc 1 y, Nat.Prime p ∧ 4^k ≡ m+k [MOD p^2]))
      ≤ 3*K + 4*y^2 := by
  let primes := (Ioc 1 y).filter Nat.Prime
  let bad (p : ℕ) := (Ioc 0 K).filter (fun k => 4^k ≡ m+k [MOD p^2])
  have hsum : ∑ p ∈ primes, K / p^2 ≤ K/4 + K/2 := by
    calc
      _ ≤ ∑ p ∈ insert 2 (Ioc 2 y), K / p^2 := by
        apply sum_le_sum_of_subset
        intro p hp
        obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hp).1
        simp only [mem_insert, mem_Ioc]
        omega
      _ ≤ _ := by
        rw [sum_insert (by simp)]
        exact Nat.add_le_add_left (sum_div_square K 2 y (by decide)) _
  have hrem : ∑ p ∈ primes, (p-1) ≤ y^2 := by
    calc
      _ ≤ ∑ _p ∈ primes, y := by
        apply sum_le_sum
        intro p hp
        exact (Nat.sub_le ..).trans (mem_Ioc.mp (mem_filter.mp hp).1).2
      _ ≤ _ := by
        rw [sum_const, smul_eq_mul, pow_two]
        apply Nat.mul_le_mul_right
        exact (card_filter_le _ _).trans (by rw [Nat.card_Ioc]; omega)
  calc
    _ ≤ 4 * #(primes.biUnion bad) := by
      apply Nat.mul_le_mul_left
      apply card_le_card
      intro k hk
      obtain ⟨hk, p, hp, hpr, hb⟩ := mem_filter.mp hk
      exact mem_biUnion.mpr ⟨p, mem_filter.mpr ⟨hp,hpr⟩, mem_filter.mpr ⟨hk,hb⟩⟩
    _ ≤ 4 * ∑ p ∈ primes, (K / p^2 + (p-1)) := by
      apply Nat.mul_le_mul_left
      exact card_biUnion_le.trans (sum_le_sum fun p hp => single_prime m K p (mem_filter.mp hp).2)
    _ ≤ _ := by rw [sum_add_distrib]; omega


-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b3f5e503c4e11184a5a13ad896c02e368dafa93/proofs/Erdos848.erdos_848.R1.H2.R1.H2.R1.H1.lean#L452-L461 (via LTS Wiki)
lemma prime_square_exists {n : ℕ} (hn : ¬ Squarefree n) :
    ∃ p : ℕ, Nat.Prime p ∧ p ^ 2 ∣ n := by
  classical
  have hnot : ¬ ∀ p : ℕ, Nat.Prime p → ¬ p * p ∣ n := by
    intro hall
    exact hn ((Nat.squarefree_iff_prime_squarefree).2 hall)
  push Not at hnot
  rcases hnot with ⟨p, hp, hpp⟩
  refine ⟨p, hp, ?_⟩
  simpa [pow_two] using hpp

/-- If there are few representations, many indices must be hit by large prime squares. -/
theorem obstruction (m K y N : ℕ) (hm : 4^K < m) (hmN : m ≤ N)
    (hy : 8*y^2 ≤ K) (hs : 16*A m ≤ K ∨ (A m ≤ 1 ∧ 8 < K)) :
    K ≤ 16 * #((Ioc 0 K).filter (fun k => ∃ p ∈ Ioc y N, Nat.Prime p ∧ p^2 ∣ m-(4^k-k))) := by
  let G := (range m).filter (fun k => 4^k-k < m ∧ Squarefree (m-(4^k-k)))
  let B := (Ioc 0 K).filter (fun k => ∃ p ∈ Ioc 1 y, Nat.Prime p ∧ 4^k ≡ m+k [MOD p^2])
  let L := (Ioc 0 K).filter (fun k => ∃ p ∈ Ioc y N, Nat.Prime p ∧ p^2 ∣ m-(4^k-k))
  have cov : Ioc 0 K ⊆ G ∪ B ∪ L := by
    intro k hk
    have low : k < 4^k := Nat.lt_two_pow_self.trans_le (Nat.pow_le_pow_left (by decide) _)
    have high : 4^k < m := (Nat.pow_le_pow_right (by decide : 0 < 4) (mem_Ioc.mp hk).2).trans_lt hm
    simp only [mem_union]
    by_cases hf : Squarefree (m-(4^k-k))
    · exact .inl (.inl (mem_filter.mpr ⟨mem_range.mpr (by omega), by omega, hf⟩))
    obtain ⟨p,hp,hd⟩ := prime_square_exists hf
    by_cases h : p ≤ y
    · have eq : 4^k ≡ m+k [MOD p^2] := (Nat.modEq_iff_dvd' (by omega)).2
        (by rwa [show m+k-4^k = m-(4^k-k) by omega])
      exact .inl (.inr (mem_filter.mpr ⟨hk,p,mem_Ioc.mpr ⟨hp.one_lt,h⟩,hp,eq⟩))
    have hu : p^2 ≤ m-(4^k-k) := Nat.le_of_dvd (by omega) hd
    have hu' := Nat.le_self_pow (by decide : 2 ≠ 0) p
    exact .inr (mem_filter.mpr ⟨hk,p,mem_Ioc.mpr ⟨by omega,by omega⟩,hp,hd⟩)
  have hc := (card_le_card cov).trans (card_union_le _ _)
  rw [Nat.card_Ioc] at hc
  have hc' := card_union_le G B
  have hb : 4 * #B ≤ 3*K + 4*y^2 := small_squares m K y
  change 16 * #G ≤ K ∨ (#G ≤ 1 ∧ 8 < K) at hs
  change K ≤ 16 * #L
  by_cases hL : #L = 0 <;> omega


/-- For a fixed shift the large-square count has no additive sieve error. -/
theorem one_shift (S : Finset ℕ) (d y N : ℕ) (hy : 0 < y)
    (hS : ∀ m ∈ S, d < m ∧ m ≤ N) :
    #(S.filter (fun m => ∃ p ∈ Ioc y N, Nat.Prime p ∧ p^2 ∣ m-d)) ≤ N/y := by
  let T (p : ℕ) := S.filter (fun m => p^2 ∣ m-d)
  calc
    _ ≤ #((Ioc y N).biUnion T) := by
      apply card_le_card
      intro m hm
      obtain ⟨hm,p,hp,_,hd⟩ := mem_filter.mp hm
      exact mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨hm,hd⟩⟩
    _ ≤ ∑ p ∈ Ioc y N, N / p^2 := by
      apply card_biUnion_le.trans
      apply sum_le_sum
      intro p hp
      have hp0 : 0 < p := hy.trans (mem_Ioc.mp hp).1
      have he (m : ℕ) (hm : m ∈ T p) :
          d < m ∧ m ≤ N ∧ (m-d)/p^2 * p^2 = m-d :=
        ⟨(hS m (mem_filter.mp hm).1).1, (hS m (mem_filter.mp hm).1).2,
          Nat.div_mul_cancel (mem_filter.mp hm).2⟩
      suffices #(T p) ≤ #(Ioc 0 (N/p^2)) by simpa using this
      apply card_le_card_of_injOn (fun m => (m-d)/p^2)
      · intro m hm
        obtain ⟨hl,hu,eq⟩ := he m hm
        apply mem_Ioc.mpr
        exact ⟨Nat.div_pos (Nat.le_of_dvd (by omega) (mem_filter.mp hm).2) (by positivity),
          Nat.div_le_div_right (by omega)⟩
      · intro a ha b hb heq
        obtain ⟨ha',_,ea⟩ := he a ha
        obtain ⟨hb',_,eb⟩ := he b hb
        change (a-d)/p^2 = (b-d)/p^2 at heq
        rw [heq,eb] at ea
        omega
    _ ≤ _ := sum_div_square N y N hy


/-- Explicit density estimate. Outside a prefix of length 4^K, at most
16 floor(N/y) integers through N have K/16 or more large-square hits. -/
theorem rare_cover (N K y : ℕ) (hy : 0 < y) (hk : 8*y^2 ≤ K) :
    #((Ioc (4^K) N).filter (fun m => K ≤ 16 * #((Ioc 0 K).filter (fun k => ∃ p ∈ Ioc y N, Nat.Prime p ∧ p^2 ∣ m-(4^k-k))))) ≤ 16 * (N/y) := by
  let S := (Ioc (4^K) N).filter (fun m => K ≤ 16 * #((Ioc 0 K).filter (fun k => ∃ p ∈ Ioc y N, Nat.Prime p ∧ p^2 ∣ m-(4^k-k))))
  let r (m k : ℕ) := ∃ p ∈ Ioc y N, Nat.Prime p ∧ p^2 ∣ m-(4^k-k)
  have hk0 : 0 < K := lt_of_lt_of_le (by positivity) hk
  apply Nat.le_of_mul_le_mul_right _ hk0
  calc
    #S * K = ∑ _m ∈ S, K := by simp
    _ ≤ ∑ m ∈ S, 16 * #(bipartiteAbove r (Ioc 0 K) m) := by
      apply sum_le_sum
      intro m hm
      exact (mem_filter.mp hm).2
    _ = 16 * ∑ k ∈ Ioc 0 K, #(bipartiteBelow r S k) := by
      rw [← mul_sum, sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow]
    _ ≤ 16 * ∑ _k ∈ Ioc 0 K, N/y := by
      apply Nat.mul_le_mul_left
      apply sum_le_sum
      intro k hk'
      apply one_shift S (4^k-k) y N hy
      intro m hm
      obtain ⟨hl,hu⟩ := mem_Ioc.mp (mem_filter.mp hm).1
      have := Nat.pow_le_pow_right (by decide : 0 < 4) (mem_Ioc.mp hk').2
      exact ⟨(Nat.sub_le _ _).trans_lt (this.trans_lt hl), hu⟩
    _ = 16 * (N/y) * K := by rw [sum_const,Nat.card_Ioc,smul_eq_mul,Nat.sub_zero]; ring


theorem rare (N K y : ℕ) (hy : 0 < y) (hk : 8*y^2 ≤ K) :
    #((Ioc (4^K) N).filter (fun m => 16*A m ≤ K)) ≤ 16 * (N/y) := by
  apply le_trans _ (rare_cover N K y hy hk)
  apply card_le_card
  intro m hm
  obtain ⟨h,ha⟩ := mem_filter.mp hm
  obtain ⟨hl,hu⟩ := mem_Ioc.mp h
  exact mem_filter.mpr ⟨h,obstruction m K y N hl hu hk (.inl ha)⟩


/-- A304721 has natural density zero. The same bound holds for zero representations. -/
theorem prefix_bound (N y : ℕ) (hy : 0 < y) :
    #((Ioc 0 N).filter P) ≤ 4^(16*y^2) + 16*(N/y) := by
  let K := 16*y^2
  have hk : 16 ≤ K := Nat.le_mul_of_pos_right _ (by positivity)
  have hi : 8*y^2 ≤ K := Nat.mul_le_mul_right _ (by decide)
  have h : (Ioc 0 N).filter P ⊆ Ioc 0 (4^K) ∪ (Ioc (4^K) N).filter (fun m => 16*A m ≤ K) := by
    intro m hm
    obtain ⟨h,_,ha⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp h
    simp only [mem_union,mem_filter,mem_Ioc,ha]
    omega
  apply (card_le_card h).trans
  apply (card_union_le _ _).trans
  exact Nat.add_le_add (by rw [Nat.card_Ioc,Nat.sub_zero]) (rare N K y hy hi)

theorem density_zero (t : ℕ) :
    ∀ᶠ N in Filter.atTop, t * #((Ioc 0 N).filter P) ≤ N := by
  let y := 32*t + 1
  let B := 4^(16*y^2)
  filter_upwards [Filter.eventually_ge_atTop (2*t*B)] with N hN
  have h := Nat.mul_le_mul_left t (prefix_bound N y (by dsimp [y]; omega))
  change _ ≤ t*(B + 16*(N/y)) at h
  have hd : 32*t*(N/y) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ (32*t))).trans (Nat.mul_div_le N y)
  apply h.trans
  rw [Nat.mul_add]
  nlinarith only [hN,hd]


/-- For almost every m, the number of representations exceeds
floor(log base 4 of m) / 17. We can afford to drop 2*t shifts at
the top to make the lower prefix negligible. -/
theorem logarithmic (t : ℕ) :
    ∀ᶠ N in Filter.atTop, t * #((Ioc 0 N).filter (fun m => 17*A m ≤ Nat.log 4 m)) ≤ N := by
  let y := 32*t + 1
  have hy : 0 < y := Nat.succ_pos _
  filter_upwards [Filter.eventually_ge_atTop (4^(8*y^2 + 34*t))] with N hN
  let L := Nat.log 4 N
  let K := L - 2*t
  have hL : 8*y^2 + 34*t ≤ L := Nat.le_log_of_pow_le (by decide : 1 < 4) hN
  have hk : 8*y^2 ≤ K := by dsimp [K]; omega
  have hlow : 2*t * 4^K ≤ N := by
    have hc : 2*t ≤ 4^(2*t) := (Nat.lt_two_pow_self (n := 2*t)).le.trans
      (Nat.pow_le_pow_left (by decide) _)
    apply (Nat.mul_le_mul_right _ hc).trans
    rw [← pow_add, show 2*t+K = L by dsimp [K]; omega]
    exact Nat.pow_log_le_self _ (ne_of_gt (lt_of_lt_of_le (by positivity) hN))
  have sub : (Ioc 0 N).filter (fun m => 17*A m ≤ Nat.log 4 m) ⊆
      Ioc 0 (4^K) ∪ (Ioc (4^K) N).filter (fun m => 16*A m ≤ K) := by
    intro m hm
    obtain ⟨hm,ha⟩ := mem_filter.mp hm
    obtain ⟨hl,hu⟩ := mem_Ioc.mp hm
    have he : Nat.log 4 m ≤ L := Nat.log_monotone hu
    simp only [mem_union,mem_filter,mem_Ioc]
    by_cases h : m ≤ 4^K
    · exact .inl ⟨hl,h⟩
    · exact .inr ⟨⟨by omega,hu⟩,by dsimp [K]; omega⟩
  have hc := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ioc, Nat.sub_zero] at hc
  have hcard := hc.trans (Nat.add_le_add_left (rare N K y hy hk) _)
  have hd : 32*t*(N/y) ≤ N :=
    (Nat.mul_le_mul_right _ (Nat.le_succ (32*t))).trans (Nat.mul_div_le N y)
  apply (Nat.mul_le_mul_left t hcard).trans
  nlinarith only [hlow,hd]

/-- Finite computation including the last term of the published list. -/
def H1 : Prop := ((Ico 1 268435456).filter P).card = 112

/-- Two representations on the exceptional part of each geometric interval.
The large hits use only k from 1 to K. Rescue indices may include 0 or K+1. -/
def H2 : Prop :=
  ∀ K m : ℕ, 13 ≤ K → 268435456 ≤ m → 4^K < m → m ≤ 4^(K+1) →
    K ≤ 16 * #((Ioc 0 K).filter (fun k =>
      ∃ p ∈ Ioc (Nat.sqrt (K/8)) (4^(K+1)), Nat.Prime p ∧ p^2 ∣ m-(4^k-k))) →
    ∃ i j : ℕ, i < j ∧ 4^i-i < m ∧ 4^j-j < m ∧
      Squarefree (m-(4^i-i)) ∧ Squarefree (m-(4^j-j))

theorem main : H1 → H2 → OMA.R_oeis_a304721_R1.H2 := by
  intro hfin hrare
  have bound (m : ℕ) (hm : P m) : m < 268435456 := by
    by_contra! h
    let K := Nat.log 4 (m-1)
    have hne : m-1 ≠ 0 := by omega
    have hK : 13 ≤ K := (Nat.le_log_iff_pow_le (by decide : 1 < 4) hne).mpr (by norm_num; omega)
    have lo : 4^K < m := (Nat.pow_log_le_self 4 hne).trans_lt (by omega)
    have hi : m ≤ 4^(K+1) := by
      have ht : m-1 < 4^(K+1) := Nat.lt_pow_succ_log_self (by decide) (m-1)
      omega
    have hs : 8 * (Nat.sqrt (K/8))^2 ≤ K := by
      rw [pow_two]
      exact (Nat.mul_le_mul_left 8 (Nat.sqrt_le _)).trans (Nat.mul_div_le _ _)
    have hc := obstruction m K _ _ lo hi hs (.inr ⟨hm.2.le, by omega⟩)
    obtain ⟨i,j,hij,hi',hj',si,sj⟩ := hrare K m hK h lo hi hc
    let G := (range m).filter (fun k => 4^k-k < m ∧ Squarefree (m-(4^k-k)))
    have uniq : #G ≤ 1 := hm.2.le
    have bnd (k : ℕ) (hk : 4^k-k < m) : k < m := by
      have hb : 2*k ≤ 4^k := by
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ]
          have := Nat.one_le_pow k 4 (by decide)
          omega
      omega
    exact hij.ne (card_le_one.mp uniq i (mem_filter.mpr ⟨mem_range.mpr (bnd i hi'),hi',si⟩)
      j (mem_filter.mpr ⟨mem_range.mpr (bnd j hj'),hj',sj⟩))
  have he : {m : ℕ | P m} = (↑((Ico 1 268435456).filter P) : Set ℕ) := by
    ext m
    simp only [Set.mem_ofPred_eq, mem_coe, mem_filter, mem_Ico]
    exact ⟨fun h => ⟨⟨h.1,bound m h⟩,h⟩, And.right⟩
  change {m : ℕ | P m}.ncard = 112
  rw [he, Set.ncard_coe_finset]
  exact hfin

end OMA.R_oeis_a304721_R1_H2_R2
