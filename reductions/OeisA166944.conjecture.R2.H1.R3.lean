import OMAReductions.R_OeisA166944_conjecture_R2

-- Reduction OeisA166944.conjecture.R2.H1.R3 of step OeisA166944.conjecture.R2.H1
-- Credit: @Falcury

/-! The half-offset (a n - n)/2 moves by 1, 2 or 3 for jumps of 3, 5 or 7.
On the 105 residues, put weight one on edges from even-index jumps, zero
on the others. Our potential is the maximum path weight starting at each
vertex. Only jumps of at least nine can create new credit. Their cost is
bounded by three unless they land in a specified set of residues. -/

namespace OMA.R_OeisA166944_conjecture_R2_H1_R3

-- Credit: @marksbuild
-- Credit: @ordinarybob
-- The recurrence, induction pattern and verified prefix are adapted from @marksbuild.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3559e7014db31665cf0983fcdc13c8a8759e9b9c/reductions/OeisA166944.conjecture.R2.H1.R2.lean (via LTS Wiki)
-- The recurrence lemmas and summation argument are adapted from @ordinarybob.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb5f3760eaf1349bb63179bec87c5005ee63ccef/reductions/OeisA166944.conjecture.R2.H1.R1.lean (via LTS Wiki)

open OeisA166944

/-- On an even index the increment is the gcd of the index and the preceding
sequence value. This is the recurrence used in the parent reduction. -/
private theorem increment {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

private theorem increment_gcd {n : ℕ} (hn : 2 ≤ n) :
    d n = (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  unfold d
  rw [increment hn, Nat.add_sub_cancel_left]

/-- Every jump larger than B spends at least B units beyond the unit
increments. This gives an upper bound involving only the two endpoint values. -/
theorem large_jumps_spend_excess {b N B : ℕ} (hb : 2 ≤ b) (h : b ≤ N) :
    B * ((Finset.Ioc b N).filter (fun n => B < d n)).card + (N - b) + a b ≤ a N := by
  induction N, h using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    have hg := increment (n := t + 1) (by omega)
    have hd := increment_gcd (n := t + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hg hd
    have ha : a (t + 1) = a t + d (t + 1) := by rw [hd, hg]
    have hpos : 0 < d (t + 1) := by
      rw [hd]
      apply Nat.gcd_pos_of_pos_left
      split <;> omega
    have extend : Finset.Ioc b (t + 1) = insert (t + 1) (Finset.Ioc b t) := by
      ext j
      simp only [Finset.mem_Ioc, Finset.mem_insert]
      omega
    have absent : t + 1 ∉ (Finset.Ioc b t).filter (fun n => B < d n) := by simp
    rw [extend, Finset.filter_insert, ha]
    by_cases jump : B < d (t + 1)
    · rw [if_pos jump, Finset.card_insert_of_notMem absent, Nat.mul_add, Nat.mul_one]
      omega
    · rw [if_neg jump]
      omega

private theorem affine_diff {n c : ℕ} (hn : 2 ≤ n) (hc : 1 ≤ c)
    (h : a (n - 1) = n - 1 + c) :
    d n = if n % 2 = 0 then n.gcd (c - 1) else (n - 2).gcd (c + 1) := by
  unfold d
  rw [increment hn, Nat.add_sub_cancel_left, h]
  split
  · rw [show n - 1 + c = (c - 1) + n by omega, Nat.gcd_add_self_right]
  · rw [show n - 1 + c = (c + 1) + (n - 2) by omega, Nat.gcd_add_self_right]

-- The parity and slope-three estimates are from the parent reduction.
private theorem parity {n : ℕ} (hn : 2 ≤ n) : a n % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep := increment (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have ho : (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) % 2 = 1 := by
      by_contra h
      have he : 2 ∣ (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) := Nat.dvd_of_mod_eq_zero (by omega)
      have h₁ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_left ..))
      have h₂ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_right ..))
      split at h₁ <;> omega
    omega

private theorem transition {t : ℕ} (ht : 2 ≤ t) :
    let c := a t - t
    let j := d (t+1)
    1 ≤ c ∧ c%2=0 ∧ j%2=1 ∧
    j ∣ (if decide ((t+1)%2=0) then c-1 else c+1) ∧
    a (t+1)-(t+1) = c+(j-1) := by
  let j := d (t+1)
  let c := a t-t
  have lower := large_jumps_spend_excess (b:=2) (N:=t) (B:=0) (by decide) (by omega)
  rw [a_2] at lower
  have hc : 1 ≤ c := by dsimp [c]; omega
  have value : a t = t+c := by dsimp [c]; omega
  have affine := affine_diff (n:=t+1) (c:=c) (by omega) hc (by simpa using value)
  have dv : j ∣ (if decide ((t+1)%2=0) then c-1 else c+1) := by
    dsimp only [j]
    rw [affine]
    by_cases par : (t+1)%2=0 <;> simp [par,Nat.gcd_dvd_right]
  have src := increment (n:=t+1) (by omega)
  have df := increment_gcd (n:=t+1) (by omega)
  simp only [Nat.add_sub_cancel] at src df
  have eq : a (t+1)=a t+j := by dsimp [j]; omega
  have p := parity (n:=t) (by omega)
  have q := parity (n:=t+1) (by omega)
  have odd : j%2=1 := by omega
  have update : a (t+1)-(t+1) = c+(j-1) := by omega
  exact ⟨hc, by omega, odd, dv, update⟩

/-- A multiple of j, or any of the next floor(j/2)-1 half-offsets,
cannot be crossed by a j-jump. This applies to every odd j > 1, even
when j is composite. -/
theorem barrier {x j T : ℕ} (b : Bool) (hx : 1 ≤ x) (even : x % 2 = 0)
    (dv : j ∣ (if b then x - 1 else x + 1))
    (start : x ≤ 2*T) (wall : T % j < j / 2) :
    x + (j-1) ≤ 2*T := by
  obtain ⟨k, hk⟩ := dv
  have div := Nat.mod_add_div T j
  by_cases lo : k < 2*(T/j)
  · have h := Nat.mul_le_mul_left j (show k+1 ≤ 2*(T/j) by omega)
    rw [Nat.mul_add, Nat.mul_one, mul_left_comm j 2] at h
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hk <;> omega
  by_cases hi : 2*(T/j) < k
  · have h := Nat.mul_le_mul_left j (show 2*(T/j)+1 ≤ k by omega)
    rw [Nat.mul_add, Nat.mul_one, mul_left_comm j 2] at h
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hk <;> omega
  rw [show k = 2*(T/j) by omega, mul_left_comm j 2] at hk
  cases b <;> simp only [Bool.false_eq_true, if_false, if_true] at hk <;> omega

/-- A common barrier traps the offset throughout an interval. For jumps
below nine one can take the next multiple of 105 for T. -/
theorem trapped {b N T : ℕ} (hb : 2 ≤ b) (le : b ≤ N) (initial : a b - b ≤ 2*T)
    (wall : ∀ n ∈ Finset.Ioc b N, 1 < d n → T % d n < d n / 2) :
    a N - N ≤ 2*T := by
  induction N, le using Nat.le_induction with
  | base => exact initial
  | succ t ht ih =>
    have prev := ih (fun n hn => wall n (by
      simp only [Finset.mem_Ioc] at hn ⊢
      omega))
    let j := d (t+1)
    let c := a t-t
    obtain ⟨hc, he, odd, dv, update⟩ := transition (t:=t) (by omega)
    rw [update]
    by_cases small : j ≤ 1
    · dsimp [j] at small; omega
    exact barrier (decide ((t+1)%2=0)) hc he dv prev
      (wall (t+1) (by simp only [Finset.mem_Ioc]; omega) (by exact Nat.lt_of_not_ge small))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
private theorem certificate :
    ∃ V : ℕ → ℕ, (∀ c, c % 2 = 0 → V c ≤ 8) ∧
    ∀ (c j : ℕ) (b : Bool), 1 ≤ c → c % 2 = 0 → j % 2 = 1 →
      j ∣ (if b then c-1 else c+1) →
      (if b ∧ 1 < j then 1 else 0) + V (c + (j-1)) ≤
        (if 9 ≤ j then 3 else 0) +
        (if 9 ≤ j ∧ (c + (j-1)) % 210 / 2 ∈
          [1,2,4,7,8,16,17,22,23,31,32,37,38,39,40,41,42,43,44,46,47,52,53,55,56,57,58,59,60,61,62,67,68,70,71,72,73,74,76,77,78,79,80,82,83,88,91,92,93,94,95,97,98] then 6 else 0) + V c := by
  -- One hexadecimal digit per half-offset residue, low digit first.
  let V (c : ℕ) := ((0x111220330445660171220331334550666770880112333444550660112332333444550112330111221330112330111220330142440 : ℕ) >>> (4 * (c % 210 / 2))) % 16
  have bounds : ∀ i : Fin 210, i.val % 2 = 0 →
      V i.val ≤ 8 ∧ (3 ≤ V i.val → i.val / 2 ∈
        [1,2,4,7,8,16,17,22,23,31,32,37,38,39,40,41,42,43,44,46,47,52,53,55,56,57,58,59,60,61,62,67,68,70,71,72,73,74,76,77,78,79,80,82,83,88,91,92,93,94,95,97,98]) := by
    dsimp only [V]
    decide +kernel
  have bound (c : ℕ) (h : c % 2 = 0) := bounds ⟨c % 210, by omega⟩ (by dsimp; omega)
  refine ⟨V, fun c h => ?_, ?_⟩
  · simpa only [V, Nat.mod_mod] using (bound c h).1
  intro c j b hc he odd dv
  by_cases large : 9 ≤ j
  · have H := bound (c+(j-1)) (by omega)
    simp only [V, Nat.mod_mod] at H
    rw [if_pos large]
    dsimp only [V]
    by_cases deep : 3 ≤ V (c+(j-1))
    · rw [if_pos (And.intro large (H.2 deep))]
      split <;> omega
    · dsimp only [V] at deep
      split_ifs <;> omega
  simp only [large, false_and, if_false]
  have table :
      ∀ (i : Fin 210) (m : Fin 4) (b : Bool),
        let j := 2 * m.val + 1
        i.val % 2 = 0 → (if b then i.val + 209 else i.val + 1) % j = 0 →
        (if b ∧ 1 < j then 1 else 0) + V (i.val + (j-1)) ≤ V i.val := by
    dsimp only [V]
    decide +kernel
  have t := table ⟨c % 210, by omega⟩ ⟨j/2, by omega⟩ b
  dsimp only at t
  rw [show 2 * (j / 2) + 1 = j by omega] at t
  have h₂ : j ∣ 210 := by
    rcases (show j=1 ∨ j=3 ∨ j=5 ∨ j=7 by omega) with rfl|rfl|rfl|rfl <;> decide
  have h : (if b then c % 210 + 209 else c % 210 + 1) % j = 0 := by
    cases b
    · simp only [Bool.false_eq_true, if_false] at dv ⊢
      rw [Nat.add_mod, Nat.mod_mod_of_dvd c h₂, ← Nat.add_mod]
      exact Nat.mod_eq_zero_of_dvd dv
    · simp only [if_true] at dv ⊢
      rw [Nat.add_mod, Nat.mod_mod_of_dvd c h₂, ← Nat.add_mod,
        show c + 209 = c-1+210 by omega]
      exact Nat.mod_eq_zero_of_dvd (Nat.dvd_add dv h₂)
  simpa only [V, Nat.mod_add_mod, Nat.mod_mod, zero_add] using t (by omega) h

private theorem extend_card (b t w : ℕ) (ht : b ≤ t) (P : ℕ → Prop) [DecidablePred P] :
    w * ((Finset.Ioc b (t+1)).filter P).card =
      (if P (t+1) then w else 0) + w * ((Finset.Ioc b t).filter P).card := by
  have extend : Finset.Ioc b (t+1) = insert (t+1) (Finset.Ioc b t) := by
    ext i; simp only [Finset.mem_Ioc,Finset.mem_insert]; omega
  have fresh : t+1 ∉ ((Finset.Ioc b t).filter P) := by simp
  rw [extend, Finset.filter_insert]
  split <;> simp [Finset.card_insert_of_notMem fresh, Nat.mul_add, add_comm]

private theorem telescope {E U D v w s e u d : ℕ}
    (prev : E + v ≤ U + D + s) (next : e + w ≤ u + d + v) :
    e + E + w ≤ u + U + (d + D) + s := by omega

/-- Every interval with no jump of at least nine has at most eight even
non-unit jumps. More generally, each large jump pays for a new run,
with a discount for landing outside the high-potential residues. -/
theorem even_runs {b N : ℕ} (hb : 2 ≤ b) (le : b ≤ N) :
    (((Finset.Ioc b N).filter (fun n => 1 < d n)).filter
      (fun n => n % 2 = 0)).card ≤
        3 * ((Finset.Ioc b N).filter (fun n => 9 ≤ d n)).card +
        6 * ((Finset.Ioc b N).filter (fun n => 9 ≤ d n ∧ (a n - n) % 210 / 2 ∈
          [1,2,4,7,8,16,17,22,23,31,32,37,38,39,40,41,42,43,44,46,47,52,53,55,56,57,58,59,60,61,62,67,68,70,71,72,73,74,76,77,78,79,80,82,83,88,91,92,93,94,95,97,98])).card + 8 := by
  obtain ⟨V, bound, step⟩ := certificate
  have eq : (((Finset.Ioc b N).filter (fun n => 1 < d n)).filter
      (fun n => n % 2 = 0)) = (Finset.Ioc b N).filter (fun n => n % 2 = 0 ∧ 1 < d n) := by
    ext n
    simp only [Finset.mem_filter]
    exact ⟨fun h => ⟨h.1.1, h.2, h.1.2⟩, fun h => ⟨⟨h.1, h.2.2⟩, h.2.1⟩⟩
  rw [eq]
  clear eq
  suffices 1*((Finset.Ioc b N).filter (fun n => n%2=0 ∧ 1<d n)).card +
      V (a N-N) ≤
        3 * ((Finset.Ioc b N).filter (fun n => 9 ≤ d n)).card +
        6 * ((Finset.Ioc b N).filter (fun n => 9 ≤ d n ∧ (a n - n) % 210 / 2 ∈
          [1,2,4,7,8,16,17,22,23,31,32,37,38,39,40,41,42,43,44,46,47,52,53,55,56,57,58,59,60,61,62,67,68,70,71,72,73,74,76,77,78,79,80,82,83,88,91,92,93,94,95,97,98])).card + V (a b-b) by
    have p := parity hb
    have := bound (a b-b) (by omega)
    omega
  induction N, le using Nat.le_induction with
  | base => simp
  | succ t ht ih =>
    let j := d (t+1)
    let c := a t-t
    obtain ⟨hc, he, odd, dv, update⟩ := transition (t:=t) (by omega)
    have charge := step c j (decide ((t+1)%2=0)) hc he odd dv
    rw [extend_card b t 1 ht, extend_card b t 3 ht, extend_card b t 6 ht]
    dsimp only [j, c] at charge
    rw [← update] at charge
    simp only [decide_eq_true_eq] at charge
    exact telescope ih charge

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb5f3760eaf1349bb63179bec87c5005ee63ccef/reductions/OeisA166944.conjecture.R2.H1.R1.lean (via LTS Wiki)
private theorem gcd_hit {x y : ℕ} (hx : 0 < x) :
    1 < x.gcd y ↔ ∃ p : ℕ, p.Prime ∧ p ∣ x ∧ p ∣ y := by
  constructor
  · intro hg
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := x.gcd y) (by omega)
    exact ⟨p, hp, hd.trans (Nat.gcd_dvd_left ..), hd.trans (Nat.gcd_dvd_right ..)⟩
  · rintro ⟨p, hp, hx', hy'⟩
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd (Nat.gcd_pos_of_pos_left y hx)
      (Nat.dvd_gcd hx' hy'))

theorem event_test {n c : ℕ} (hn : 3 ≤ n) (hc : 1 ≤ c)
    (h : a (n - 1) = n - 1 + c) : 1 < d n ↔ (if n % 2 = 0 then ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ c - 1
  else ∃ p : ℕ, p.Prime ∧ p ∣ n - 2 ∧ p ∣ c + 1) := by
  rw [affine_diff (by omega) hc h]
  split <;> exact gcd_hit (by omega)

/-- These are exactly the arithmetic progressions used by the sparse scan.
The even candidate is 0 mod 2p and the odd candidate is p+2 mod 2p. -/
theorem hits_progression {n c : ℕ} (hn : 3 ≤ n) (hc : 2 ≤ c) (even : c % 2 = 0) :
    (if n % 2 = 0 then ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ c - 1
  else ∃ p : ℕ, p.Prime ∧ p ∣ n - 2 ∧ p ∣ c + 1) ↔
    (∃ p k : ℕ, p.Prime ∧ p ∣ c-1 ∧ n = 2*p*k) ∨
    (∃ p k : ℕ, p.Prime ∧ p ∣ c+1 ∧ n = 2*p*k + (p+2)) := by
  have factor_odd {p v : ℕ} (hv : v % 2 = 1) (h : p ∣ v) : p % 2 = 1 := by
    by_contra hne
    have htwo : 2 ∣ p := Nat.dvd_of_mod_eq_zero (by omega)
    have := Nat.mod_eq_zero_of_dvd (htwo.trans h)
    omega
  constructor
  · intro hit
    split at hit <;> rename_i par
    · obtain ⟨p, hp, ⟨m, hm⟩, hc'⟩ := hit
      have hpodd := factor_odd (by omega : (c-1) % 2 = 1) hc'
      have hmod : m % 2 = 0 := by simpa [hm, Nat.mul_mod, hpodd] using par
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
      refine Or.inl ⟨p, k, hp, hc', ?_⟩
      rw [hm, hk]
      ring
    · obtain ⟨p, hp, ⟨m, hm⟩, hc'⟩ := hit
      have hpodd := factor_odd (by omega : (c+1) % 2 = 1) hc'
      have hmod : m % 2 = 1 := by
        have hnm : (n-2) % 2 = 1 := by omega
        simpa [hm, Nat.mul_mod, hpodd] using hnm
      have hk : m = 2*(m/2) + 1 := by omega
      refine Or.inr ⟨p, m/2, hp, hc', ?_⟩
      calc
        n = p*m + 2 := by omega
        _ = p*(2*(m/2)+1) + 2 := congrArg (fun z => p*z+2) hk
        _ = 2*p*(m/2) + (p+2) := by ring
  · rintro (⟨p,k,hp,hc',rfl⟩ | ⟨p,k,hp,hc',rfl⟩)
    · have hpar : (2*p*k) % 2 = 0 := by simp [Nat.mul_assoc]
      rw [if_pos hpar]
      exact ⟨p, hp, ⟨2*k, by ring⟩, hc'⟩
    · have hpodd := factor_odd (by omega : (c+1) % 2 = 1) hc'
      have base : (2*p*k) % 2 = 0 := by simp [Nat.mul_assoc]
      have hpar : (2*p*k+(p+2)) % 2 ≠ 0 := by omega
      rw [if_neg hpar]
      refine ⟨p, hp, ⟨2*k+1, ?_⟩, hc'⟩
      rw [show 2*p*k+(p+2)-2 = 2*p*k+p by omega]
      ring


private theorem no_multiple {l u k m : ℕ} (hm : 0 < m) (same : l/m = u/m)
    (lower : l < m*k) (upper : m*k ≤ u) : False := by
  have hk : k ≤ u/m := (Nat.le_div_iff_mul_le hm).mpr (by simpa [Nat.mul_comm] using upper)
  have hl : l/m < k := (Nat.div_lt_iff_lt_mul hm).mpr (by simpa [Nat.mul_comm] using lower)
  omega

private theorem skips {b t c : ℕ} (hb : 2 ≤ b) (hc : 2 ≤ c) (par : c%2=0)
    (gap : ((∀ p ∈ (c-1).primeFactors, b/(2*p) = (t-1)/(2*p)) ∧
      (∀ p ∈ (c+1).primeFactors, (b+(p-2))/(2*p) = (t-1+(p-2))/(2*p)))) {n : ℕ} (hn : b < n) (hnt : n < t) : ¬ (if n % 2 = 0 then ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ c - 1
  else ∃ p : ℕ, p.Prime ∧ p ∣ n - 2 ∧ p ∣ c + 1) := by
  intro hit
  rcases (hits_progression (by omega) hc par).mp hit with ⟨p,k,hp,hdiv,eq⟩ | ⟨p,k,hp,hdiv,eq⟩
  · have same := gap.1 p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩)
    exact no_multiple (k := k) (by have := hp.two_le; omega) same (by omega) (by omega)
  · have same := gap.2 p (Nat.mem_primeFactors.mpr ⟨hp,hdiv,by omega⟩)
    have hp' := hp.two_le
    have eq' : n + (p-2) = 2*p*(k+1) := by rw [Nat.mul_add, Nat.mul_one]; omega
    exact no_multiple (k := k+1) (by omega) same (by omega) (by omega)

private theorem fold_certificate {A B : Type*} (P : A → Prop) (f : A → B → Option A)
    (advance : ∀ s b v, P s → f s b = some v → P v) (xs : List B) {s u : A}
    (hs : P s) (h : xs.foldlM f s = some u) : P u := by
  induction xs generalizing s with
  | nil =>
    change some s = some u at h
    exact Option.some.inj h ▸ hs
  | cons t xs ih =>
    cases hnext : f s t with
    | none => simp [List.foldlM,hnext] at h
    | some v => exact ih (advance s t v hs hnext) (by simpa [List.foldlM,hnext] using h)

set_option maxRecDepth 16000 in
set_option maxHeartbeats 6000000 in
/-- Every recorded index in this finite range satisfies the parent's strict
bound. Equal quotients at the endpoints certify entire gaps between events. -/
theorem canonical_even_prefix (r : ℕ) (lo : 661 ≤ r) (hi : r ≤ 4194304)
    (record : d (r+2) = r) :
    (((Finset.Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n%2=0)).card < 2*((r-2)/(2*(4*r+1).sqrt))/3 := by
  let St := ℕ × ℕ × List ℕ × List ℕ
  let clear (b t c : ℕ) := ((∀ p ∈ (c-1).primeFactors, b/(2*p) = (t-1)/(2*p)) ∧
      (∀ p ∈ (c+1).primeFactors, (b+(p-2))/(2*p) = (t-1+(p-2))/(2*p)))
  let advance (s : St) (t : ℕ) : Option St :=
    if 2 ≤ s.1 ∧ 2 ≤ s.2.1 ∧ s.2.1%2=0 ∧ s.1 < t ∧ clear s.1 t s.2.1 then
      let g := if t%2=0 then t.gcd (s.2.1-1) else (t-2).gcd (s.2.1+1)
      some ⟨t,s.2.1+g-1,if t%2=0 ∧ 1<g then t::s.2.2.1 else s.2.2.1,
              if 661≤t-2 ∧ g=t-2 then t::s.2.2.2 else s.2.2.2⟩
    else none
  let Sound (s : St) : Prop := a s.1 = s.1 + s.2.1 ∧
    (∀ n, 2 < n → n ≤ s.1 → n%2=0 → 1 < d n → n ∈ s.2.2.1) ∧
    (∀ n, 2 < n → n ≤ s.1 → 661 ≤ n-2 → d n=n-2 → n ∈ s.2.2.2)
  have advance_sound {s u : St} (hs : Sound s) {t : ℕ}
      (had : advance s t = some u) : Sound u := by
    dsimp only [advance] at had
    split at had
    · rename_i guard
      obtain ⟨hb,hc,hpar,hbt,hgap⟩ := guard
      have step (n : ℕ) (hn : 3 ≤ n) : 1 ≤ d n ∧ a n = a (n-1)+d n := by
        have hrec := increment (n:=n) (by omega)
        have pos : 0 < (if n%2=0 then n else n-2).gcd (a (n-1)) := by
          apply Nat.gcd_pos_of_pos_left
          split <;> omega
        unfold d; omega
      have run : ∀ j, s.1 ≤ j → j < t → a j = j + s.2.1 := by
        intro j hj
        induction j, hj using Nat.le_induction with
        | base => exact fun _ => hs.1
        | succ j hj ih =>
          intro hlt
          have hprev := ih (by omega)
          have htest := event_test (n:=j+1) (c:=s.2.1) (by omega) (by omega) (by simpa using hprev)
          have no := skips hb hc hpar hgap (n:=j+1) (by omega) hlt
          have le : d (j+1) ≤ 1 := by by_contra! bad; exact no (htest.mp bad)
          have add := step (j+1) (by omega)
          simp only [Nat.add_sub_cancel] at add
          omega
      have unit (n : ℕ) (low : s.1<n) (high : n<t) : d n=1 := by
        have test := event_test (n:=n) (c:=s.2.1) (by omega) (by omega) (run (n-1) (by omega) (by omega))
        have no := skips hb hc hpar hgap low high
        have le : d n ≤ 1 := by by_contra! bad; exact no (test.mp bad)
        have add := step n (by omega)
        omega
      have last := run (t-1) (by omega) (by omega)
      have g := affine_diff (n:=t) (c:=s.2.1) (by omega) (by omega) last
      simp only [Option.some.injEq] at had
      subst u
      dsimp only [Sound]
      rw [← g]
      refine ⟨?_,?_,?_⟩
      · have add := step t (by omega)
        omega
      · intro n hn hnt he hj
        by_cases atEnd : n = t
        · subst n; simp [he,hj]
        · have older : n ≤ s.1 := by by_contra! newer; have := unit n newer (by omega); omega
          have keep := hs.2.1 n hn older he hj
          split <;> first | exact List.mem_cons_of_mem _ keep | exact keep
      · intro n hn hnt hr hj
        by_cases atEnd : n = t
        · subst n; simp [hr,hj]
        · have older : n ≤ s.1 := by by_contra! newer; have := unit n newer (by omega); omega
          have keep := hs.2.2 n hn older hr hj
          split <;> first | exact List.mem_cons_of_mem _ keep | exact keep
    · contradiction
  let start : St := ⟨2,2,[],[]⟩
  let finish : St := ⟨2097152,2860770,[1431006,1430940,1430934,1430930,1430928,1430892,1430890,1430880,1430876,1430862,1430858,1430856,1430854,1429578,1429554,1429552,1429536,1429530,1429518,1429512,1429482,1429314,1428750,1428684,1428680,1428678,1428672,1428144,1428140,1428138,1428132,1428130,1428120,1428112,1428102,1428096,1428090,1427964,1427960,1427952,1427950,1427946,1427944,1427934,1427776,1427766,1427760,713888,713874,713870,713868,713862,713850,713838,357042,357038,357016,357006,357004,356934,356930,356922,356918,356902,356892,356890,356874,356862,356646,356640,356628,356624,356268,356250,356048,356044,356028,356024,355964,355950,355948,355914,355910,355902,355894,355866,355818,355812,355810,355800,355796,355728,177876,177870,89076,89052,89050,88878,88868,88854,88830,88826,88818,88812,88810,88808,44400,44396,44394,44390,44388,22386,22362,22326,22308,22302,22294,22068,22066,22050,10992,10990,10914,10910,10908,10904,5496,5474,5466,5460,5436,5430,2712,2710,2706,2682,2680,2676,2674,1326,348,342,340,318,156,150,66,60,48,24,20,18,6],[1427751,713835,355725,177843,88803,44385,22041,10893,5421,2661,1323,663]⟩
  let stops : List ℕ := [5,6,9,15,17,18,20,24,45,47,48,51,60,66,79,141,150,156,315,317,318,340,342,343,348,663,1323,1326,1339,2661,2667,2674,2675,2676,2680,2682,2705,2706,2710,2711,2712,5421,5430,5436,5441,5455,5460,5466,5474,5491,5496,10893,10904,10908,10910,10914,10983,10990,10991,10992,11007,11013,11041,22041,22050,22066,22068,22294,22297,22302,22307,22308,22321,22326,22357,22362,22386,44385,44387,44388,44390,44394,44396,44400,44403,88803,88808,88810,88811,88812,88817,88818,88826,88830,88849,88854,88868,88877,88878,89050,89052,89076,177843,177861,177870,177876,355725,355727,355728,355747,355796,355800,355807,355810,355811,355812,355817,355818,355861,355866,355887,355894,355897,355902,355903,355910,355913,355914,355948,355950,355964,356024,356028,356044,356048,356241,356250,356267,356268,356624,356628,356631,356640,356646,356857,356862,356873,356874,356883,356890,356892,356902,356918,356922,356930,356934,357004,357006,357007,357011,357016,357021,357038,357042,713835,713837,713838,713841,713849,713850,713857,713862,713868,713870,713874,713888,1427751,1427760,1427766,1427769,1427776,1427934,1427944,1427945,1427946,1427950,1427952,1427960,1427964,1427967,1428085,1428090,1428096,1428097,1428102,1428112,1428117,1428120,1428130,1428131,1428132,1428135,1428137,1428138,1428140,1428144,1428672,1428677,1428678,1428680,1428684,1428699,1428709,1428745,1428750,1429314,1429473,1429481,1429482,1429512,1429517,1429518,1429521,1429530,1429536,1429549,1429552,1429553,1429554,1429573,1429578,1430854,1430856,1430857,1430858,1430862,1430876,1430877,1430879,1430880,1430890,1430892,1430928,1430930,1430934,1430940,1430983,1431003,1431006,2097152]
  have initial : Sound start := by
    refine ⟨a_2, ?_, ?_⟩ <;> intro n hn htop <;> change n ≤ 2 at htop <;> omega
  have evaluated : stops.foldlM advance start = some finish := by
    dsimp only [stops, advance, start, finish, clear, St]
    decide +kernel
  let finishNext : St := ⟨8388608,11461140,[5732916,5732914,5732910,5732898,5732796,5732790,5732784,5732782,5731812,5731810,5731800,5731794,5731776,5731774,5731584,5731580,5731578,5731572,5731434,5731430,5731422,5731418,5731410,5731404,5731386,5731380,5731362,5731360,5731356,5731352,5731334,5731320,5731316,5731284,5731280,5731272,5731266,5731262,5731184,5731076,5731068,5731062,5731044,5731040,5730972,5730970,5730966,5730960,5730952,5728764,5728728,5728722,5728720,5728718,5727570,5727378,5727376,5725650,5725620,5725590,5725576,5725530,5725524,5725520,5725510,5725500,5725496,5725482,5725470,5725464,5725460,5725458,2863750,2863746,2863742,2863698,2863692,2863686,2863614,2863602,2863578,2862730,2862678,2862672,2862636,2862630,2862624,2862622,2862618,2862612,2862610,2861166,2861160,2861152,2861142,2861140,2861136,2861134,2861124,2861120,2861110,2861100,2861088,2861082,2861080,2861078,2861076,2861046,2861004,2860998,2860994,2860962,2860950,2860946,2860944,2860940,2860932,2860930,2860926,2860920,2860914,2860866,2860854,2860850,2860848,2860844,2860840,2860830,2860818,2860814,2860794,2860790] ++ finish.2.2.1,
    [5725455,2860773] ++ finish.2.2.2⟩
  let nextStops : List ℕ := [2860773,2860783,2860790,2860794,2860814,2860818,2860827,2860830,2860840,2860844,2860848,2860850,2860854,2860866,2860903,2860907,2860913,2860914,2860920,2860926,2860927,2860930,2860932,2860940,2860944,2860946,2860950,2860957,2860962,2860994,2860998,2861003,2861004,2861007,2861041,2861046,2861075,2861076,2861078,2861080,2861081,2861082,2861087,2861088,2861091,2861100,2861110,2861120,2861124,2861133,2861134,2861136,2861140,2861142,2861152,2861155,2861160,2861166,2862610,2862612,2862618,2862622,2862624,2862630,2862631,2862636,2862672,2862678,2862693,2862730,2863565,2863567,2863578,2863599,2863602,2863614,2863686,2863692,2863695,2863697,2863698,2863707,2863742,2863746,2863750,2863751,5725455,5725457,5725458,5725460,5725464,5725469,5725470,5725477,5725481,5725482,5725496,5725497,5725500,5725510,5725520,5725524,5725529,5725530,5725576,5725590,5725619,5725620,5725641,5725650,5727376,5727378,5727570,5728718,5728720,5728721,5728722,5728727,5728728,5728764,5730952,5730960,5730966,5730970,5730972,5731025,5731035,5731040,5731044,5731057,5731062,5731067,5731068,5731076,5731184,5731262,5731266,5731267,5731272,5731280,5731284,5731316,5731317,5731319,5731320,5731334,5731352,5731356,5731360,5731362,5731371,5731380,5731386,5731404,5731409,5731410,5731417,5731418,5731422,5731430,5731434,5731437,5731567,5731572,5731577,5731578,5731580,5731584,5731774,5731776,5731793,5731794,5731797,5731800,5731805,5731810,5731812,5732763,5732782,5732784,5732790,5732796,5732897,5732898,5732907,5732910,5732914,5732916,5732929,8388608]
  have nextEvaluated : nextStops.foldlM advance finish = some finishNext := by
    dsimp only [nextStops, advance, finish, finishNext, clear, St]
    decide +kernel
  have counted : ∀ j ∈ finishNext.2.2.2.toFinset, j-2 ≤ 4194304 →
      (finishNext.2.2.1.toFinset.filter (fun n => j<n ∧ n≤2*(j-2))).card <
        2*((j-2-2)/(2*(4*(j-2)+1).sqrt))/3 := by
    dsimp only [finishNext, finish, St]
    decide +kernel
  have intermediate := fold_certificate Sound advance (fun _ _ _ hs h => advance_sound hs h)
    stops initial evaluated
  have sound := fold_certificate Sound advance (fun _ _ _ hs h => advance_sound hs h)
    nextStops intermediate nextEvaluated
  have hr := sound.2.2 (r+2) (by omega) (by change r+2≤8388608; omega) (by omega)
    (by simpa using record)
  have hbound := counted (r+2) (by simpa using hr) (by omega)
  simp only [Nat.add_sub_cancel] at hbound
  refine lt_of_le_of_lt (Finset.card_le_card ?_) hbound
  intro n h
  obtain ⟨h',he⟩ := Finset.mem_filter.mp h
  obtain ⟨range,hj⟩ := Finset.mem_filter.mp h'
  obtain ⟨left,right⟩ := Finset.mem_Ioc.mp range
  exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (sound.2.1 n (by omega)
    (by change n≤8388608; omega) he hj), left, right⟩

/-- A bound for the number of large jumps of either parity. -/
def H1 : Prop := ∀ r : ℕ, 4194305 ≤ r → d (r + 2) = r →
  let limit := 2 * ((r - 2) / (2 * (4 * r + 1).sqrt)) / 3
  5 * ((Finset.Ioc (r+2) (2*r)).filter (fun n => 9 ≤ d n)).card + 14 < limit

/-- Only large jumps landing on vertices with at least three units of
potential enter the second estimate. -/
def H2 : Prop := ∀ r : ℕ, 4194305 ≤ r → d (r + 2) = r →
  let limit := 2 * ((r - 2) / (2 * (4 * r + 1).sqrt)) / 3
  15 * ((Finset.Ioc (r+2) (2*r)).filter (fun n => 9 ≤ d n ∧ (a n - n) % 210 / 2 ∈
    [1,2,4,7,8,16,17,22,23,31,32,37,38,39,40,41,42,43,44,46,47,52,53,55,56,57,58,59,60,61,62,67,68,70,71,72,73,74,76,77,78,79,80,82,83,88,91,92,93,94,95,97,98])).card ≤ limit

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R2.H1 := by
  intro freq high r hr h
  by_cases pre : r ≤ 4194304
  · exact canonical_even_prefix r hr pre h
  have hf := freq r (by omega) h
  have hh := high r (by omega) h
  have run := even_runs (b:=r+2) (N:=2*r) (by omega) (by omega)
  dsimp only at hf hh run ⊢
  omega

end OMA.R_OeisA166944_conjecture_R2_H1_R3
