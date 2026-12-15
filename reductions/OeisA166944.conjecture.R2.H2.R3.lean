import OMAReductions.R_OeisA166944_conjecture_R2

/-!
A166944, odd jumps. Credit: @Falcury.
We couple the original orbit to a family of arithmetic processes, one
for every odd seed s. At time i the state is the defect from slope 3.
Only the gcd input depends directly on the seed. A dyadic fourth moment
would suffice, with no restriction to records in the average.

For the finite input H1, see the 51-stage certificate of @William7743
(RowCertified.finite_H2 in research/a166944/RowExactAudit.lean at
William7743/open-math-agents commit f1d7114b2338a85410db377459ef00c2c2628666).
Its stated upper endpoint 1577311321124677111 exceeds 2^60.
H1 remains explicit here. No certificate code is assumed by the kernel.

The basic recurrence lemmas are from @MrSeizy's R2, cited individually.
-/

namespace OMA.R_OeisA166944_conjecture_R2_H2_R3
open OeisA166944 Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f28850487f9594aed73dff2f57caafb8cc776e76/reductions/OeisA166944.conjecture.R2.lean#L16-L20 (via LTS Wiki)
private theorem step {n : ℕ} (hn : 2 ≤ n) :
    a n = a (n - 1) + (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [a, Nat.add_sub_cancel]
  split <;> rfl

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f28850487f9594aed73dff2f57caafb8cc776e76/reductions/OeisA166944.conjecture.R2.lean#L22-L24 (via LTS Wiki)
private theorem diff {n : ℕ} (hn : 2 ≤ n) : d n = (if n % 2 = 0 then n else n - 2).gcd (a (n - 1)) := by
  unfold d
  rw [step hn, Nat.add_sub_cancel_left]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f28850487f9594aed73dff2f57caafb8cc776e76/reductions/OeisA166944.conjecture.R2.lean#L26-L32 (via LTS Wiki)
private theorem growth {n : ℕ} (hn : 2 ≤ n) : a (n - 1) + 1 ≤ a n := by
  by_cases h : n = 2
  · subst n; decide
  have hi : 0 < (if n % 2 = 0 then n else n - 2) := by split <;> omega
  rw [step hn]
  have := Nat.gcd_pos_of_pos_left (a (n - 1)) hi
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f28850487f9594aed73dff2f57caafb8cc776e76/reductions/OeisA166944.conjecture.R2.lean#L43-L55 (via LTS Wiki)
private theorem parity {n : ℕ} (hn : 2 ≤ n) : a n % 2 = n % 2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ n hn ih =>
    have hstep := step (n := n + 1) (by omega)
    simp only [Nat.add_sub_cancel] at hstep
    have ho : (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) % 2 = 1 := by
      by_contra h
      have he : 2 ∣ (if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2).gcd (a n) := Nat.dvd_of_mod_eq_zero (by omega)
      have h₁ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_left ..))
      have h₂ := Nat.mod_eq_zero_of_dvd (he.trans (Nat.gcd_dvd_right ..))
      split at h₁ <;> omega
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f28850487f9594aed73dff2f57caafb8cc776e76/reductions/OeisA166944.conjecture.R2.lean#L59-L81 (via LTS Wiki)
private theorem upper (n : ℕ) : a n ≤ 3 * n := by
  induction n with
  | zero => decide
  | succ n ih =>
    by_cases hs : n < 3
    · interval_cases n <;> decide
    let i := if (n + 1) % 2 = 0 then n + 1 else n + 1 - 2
    let g := i.gcd (a n)
    have hstep : a (n + 1) = a n + g := by simpa [g, i] using step (n := n + 1) (by omega)
    have hx : g ∣ 3 * i := dvd_mul_of_dvd_right (Nat.gcd_dvd_left ..) 3
    have ha : g ∣ a n := Nat.gcd_dvd_right ..
    by_cases h : a n < 3 * i
    · have := Nat.le_of_dvd (by omega : 0 < 3 * i - a n) (Nat.dvd_sub hx ha)
      have hi : i ≤ n + 1 := by dsimp [i]; split <;> omega
      omega
    · have par := parity (n := n) (by omega)
      dsimp only [i] at hx h
      split at h <;> rename_i e
      · omega
      · rw [if_neg e] at hx
        have odd : 3 * (n + 1 - 2) < a n := by omega
        have := Nat.le_of_dvd (by omega : 0 < a n - 3 * (n + 1 - 2)) (Nat.dvd_sub ha hx)
        omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/f28850487f9594aed73dff2f57caafb8cc776e76/reductions/OeisA166944.conjecture.R2.lean#L91-L94 (via LTS Wiki)
private theorem add_diff {n : ℕ} (hn : 2 ≤ n) : a n = a (n - 1) + d n := by
  have := growth hn
  unfold d
  omega

private lemma aligned (r : ℕ) (hr : 661 ≤ r) (hd : d (r+2) = r) :
    r%2=1 ∧ a (r+2) = 3*r := by
  have g := diff (n := r+2) (by omega)
  rw [hd, show r+2-1=r+1 by omega] at g
  have dvd : r ∣ a (r+1) := by
    exact dvd_trans (dvd_of_eq g) (Nat.gcd_dvd_right _ _)
  have par := parity (n := r+1) (by omega)
  have odd : r%2=1 := by
    by_contra h
    have := Nat.mod_eq_zero_of_dvd ((show 2 ∣ r by omega).trans dvd)
    omega
  have h := add_diff (n := r+2) (by omega)
  rw [hd,show r+2-1=r+1 by omega] at h
  have lo := growth (n := r+1) (by omega)
  have hi := upper (r+2)
  obtain ⟨j,hj⟩ := dvd
  have jl : 2 ≤ j := by
    by_contra! h
    interval_cases j <;> simp at hj <;> omega
  have ju : j ≤ 2 := by
    by_contra! h
    have := Nat.mul_le_mul_left r (show 3 ≤ j by omega)
    omega
  rw [show j=2 by omega] at hj
  omega

private lemma dist_three (x y : ℕ) :
    x.gcd (3*x-y+(y-3*x)) = x.gcd y := by
  apply Nat.dvd_antisymm
  · have a := Nat.gcd_dvd_left x (3*x-y+(y-3*x))
    have b := Nat.gcd_dvd_right x (3*x-y+(y-3*x))
    have c := dvd_mul_of_dvd_right a 3
    apply Nat.dvd_gcd a
    rcases le_total y (3*x) with h|h
    · convert Nat.dvd_sub c b using 1
      omega
    · have z := dvd_add c b
      rwa [show 3*x+(3*x-y+(y-3*x))=y by omega] at z
  · have a := Nat.gcd_dvd_left x y
    have b := Nat.gcd_dvd_right x y
    have c := dvd_mul_of_dvd_right a 3
    exact Nat.dvd_gcd a (dvd_add (Nat.dvd_sub c b) (Nat.dvd_sub b c))

private lemma quota (r s : ℕ) (hr : 661 ≤ r) (hs : 65536*s^4 ≤ r^2) :
    let b := (r-2)/(2*(4*r+1).sqrt)
    s ≤ b - 2*b/3 := by
  have sm : 256*s^2 ≤ r := by
    by_contra! h
    have : r^2 < (256*s^2)^2 := Nat.pow_lt_pow_left h (by decide)
    nlinarith
  let t := (4*r+1).sqrt
  have ht : t^2 ≤ 4*r+1 := Nat.sqrt_le' _
  have htp : 0 < t := Nat.sqrt_pos.mpr (by omega)
  have q : 3*s*(2*t) ≤ r-2 := by
    have p := Nat.mul_le_mul sm ht
    have sq : (3*s*(2*t))^2 ≤ (r-2)^2 := by
      have u : r = r-2+2 := by omega
      nlinarith [congrArg (fun z : ℕ => z^2) u, Nat.mul_le_mul_left r hr]
    by_contra! h
    exact (Nat.not_lt.mpr sq) (Nat.pow_lt_pow_left h (by decide))
  have := (Nat.le_div_iff_mul_le (by omega : 0 < 2*t)).mpr q
  change s ≤ (r-2)/(2*t) - 2*((r-2)/(2*t))/3
  omega

private lemma scale (k : ℕ) (hk : 60 ≤ k) : 4096*k^8 ≤ 2^k := by
  induction k, hk using Nat.le_induction with
  | base => decide +kernel
  | succ k hk ih =>
    have step : 60*(k+1) ≤ 61*k := by omega
    have h := Nat.pow_le_pow_left step 8
    rw [mul_pow,mul_pow] at h
    have u : (k+1)^8 ≤ 2*k^8 := by omega
    rw [pow_succ 2 k]
    omega

private lemma couple (r : ℕ) (odd : r%2=1) (start : a (r+2)=3*r)
    (J : ℕ → ℕ → ℕ) (L : ℕ → ℕ)
    (formula : ∀ i t, J i t =
      if i%2 = 0 then Nat.gcd (r+3+i) (t+3)
      else Nat.gcd (r+1+i) (t-3+(3-t)))
    (init : L 0 = 6) (update : ∀ i, L (i+1)=L i+3-J i (L i)) :
    ∀ i, J i (L i) = d (r+3+i) := by
  have one (i : ℕ) (e : L i+a (r+2+i) = 3*(r+2+i)) : J i (L i) = d (r+3+i) := by
    rw [formula, diff (by omega),show r+3+i-1=r+2+i by omega]
    split <;> rename_i h
    · rw [if_pos (show (r+3+i)%2=0 by omega),
        ← dist_three (r+3+i) (a (r+2+i))]
      congr 1
      omega
    · rw [if_neg (show (r+3+i)%2≠0 by omega),show r+3+i-2=r+1+i by omega,
        ← dist_three (r+1+i) (a (r+2+i))]
      congr 1
      omega
  have inv (i : ℕ) : L i+a (r+2+i) = 3*(r+2+i) := by
    induction i with
    | zero => simp only [Nat.add_zero,init,start]; omega
    | succ i ih =>
      have u := upper (r+3+i)
      have v := add_diff (n:=r+3+i) (by omega)
      rw [show r+3+i-1=r+2+i by omega] at v
      rw [show r+2+i.succ=r+3+i by omega,update,one i ih]
      omega
  exact fun i => one i (inv i)

private lemma translate (r : ℕ) (odd : r%2=1)
    (j : ℕ → ℕ) (eq : ∀ i, j i = d (r+3+i)) :
    (((Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n%2 ≠ 0)).card =
    ((range (r-2)).filter fun i => i%2 ≠ 0 ∧ 1 < j i).card := by
  symm
  refine card_bij (fun i _ => r+3+i) ?_ ?_ ?_
  · intro i hi
    simp only [mem_filter,mem_range,mem_Ioc,eq] at hi ⊢
    omega
  · intro i _ k _ e
    omega
  · intro n hn
    simp only [mem_filter,mem_Ioc] at hn
    refine ⟨n-(r+3),?_,by omega⟩
    simp only [mem_filter,mem_range,eq,show r+3+(n-(r+3))=n by omega]
    omega

/-- Finite initial segment, including equality at the tight seed 2659. -/
def H1 : Prop :=
  ∀ r : ℕ, 661 ≤ r → r < 2^60 → d (r+2)=r →
    let b := (r-2)/(2*(4*r+1).sqrt)
    (((Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n%2 ≠ 0)).card ≤ b-2*b/3

/-- A fourth-moment problem for all odd seeds. Time starts at zero,
so odd times correspond to odd indices in the original recurrence.
There is no record hypothesis or original sequence in this estimate. -/
def H2 : Prop :=
  let J := fun s i t : ℕ =>
    if i%2 = 0 then Nat.gcd (s+3+i) (t+3)
    else Nat.gcd (s+1+i) (t-3+(3-t))
  let L := fun s : ℕ => Nat.rec (motive := fun _ => ℕ) 6
    (fun i t => t+3-J s i t)
  let hits := fun s : ℕ =>
    ((range (s-2)).filter fun i => i%2 ≠ 0 ∧ 1 < J s i (L s i)).card
  ∀ k : ℕ, 60 ≤ k →
    16 * (∑ s ∈ (Ico (2^k) (2^(k+1))).filter (fun s : ℕ => s%2=1), hits s ^ 4)
      ≤ 2^k*k^8

theorem main : H1 → H2 → OMA.R_OeisA166944_conjecture_R2.H2 := by
  intro small moment r hr hd
  rcases lt_or_ge r (2^60) with lo|hi
  · exact small r hr lo hd
  obtain ⟨odd,start⟩ := aligned r hr hd
  let J := fun s i t : ℕ =>
    if i%2 = 0 then Nat.gcd (s+3+i) (t+3)
    else Nat.gcd (s+1+i) (t-3+(3-t))
  let L := fun s : ℕ => Nat.rec (motive := fun _ => ℕ) 6
    (fun i t => t+3-J s i t)
  let hits := fun s : ℕ =>
    ((range (s-2)).filter fun i => i%2 ≠ 0 ∧ 1 < J s i (L s i)).card
  let k := Nat.log 2 r
  have large : 60 ≤ k := Nat.le_log_of_pow_le (by decide) hi
  have kr : 2^k ≤ r := Nat.pow_log_le_self _ (by omega)
  have mem : r ∈ (Ico (2^k) (2^(k+1))).filter (fun s : ℕ => s%2=1) :=
    mem_filter.mpr ⟨mem_Ico.mpr ⟨kr,Nat.lt_pow_succ_log_self (by decide) r⟩,odd⟩
  have avg : 16 * hits r ^ 4 ≤ 2^k*k^8 :=
    (Nat.mul_le_mul_left 16 (single_le_sum (f:=fun s => hits s ^ 4) (fun _ _ => Nat.zero_le _) mem)).trans
      (moment k large)
  have size : 65536 * hits r ^ 4 ≤ r^2 := by
    calc _ = 4096*(16 * hits r ^ 4) := by ring
         _ ≤ 4096*(2^k*k^8) := Nat.mul_le_mul_left _ avg
         _ = 2^k*(4096*k^8) := by ring
         _ ≤ r*r := Nat.mul_le_mul kr ((scale k large).trans kr)
         _ = r^2 := by ring
  have tr := couple r odd start (J r) (L r) (fun _ _ => rfl) rfl (fun _ => rfl)
  have counts := translate r odd (fun i => J r i (L r i)) tr
  change (((Ioc (r+2) (2*r)).filter (fun n => 1 < d n)).filter
      (fun n => n%2 ≠ 0)).card ≤ _
  rw [counts]
  exact quota r (hits r) hr size

end OMA.R_OeisA166944_conjecture_R2_H2_R3
