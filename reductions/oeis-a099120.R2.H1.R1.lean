import OMAReductions.R_oeis_a099120_R2
import Mathlib

-- Reduction oeis-a099120.R2.H1.R1 of step oeis-a099120.R2.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a099120_R2_H1_R1

-- If v divides N and Bv is ±1 modulo A, the complementary divisor
-- N/v must be ±BN modulo A. Only the smaller of the two needs testing.
lemma negative_residue {A r d : ℕ} (hr : r ≤ A) (h : d + r ≡ 0 [MOD A]) :
    d ≡ A - r [MOD A] := by
  apply Nat.ModEq.add_right_cancel' r
  rw [Nat.sub_add_cancel hr]
  exact h.trans Nat.modulus_modEq_zero.symm

lemma row_test (A B N r L : ℕ) (ha : 0 < A) (hr : r ≤ A)
    (inv : B*r ≡ 1 [MOD A]) (lim : N < (A*L)*(A*L))
    (ok : (List.range L).all (fun i =>
       [r,A-r,(B*N)%A,A-(B*N)%A].all (fun t => N % (t%A + A*i) != 0)) = true)
    (d : ℕ) (hd : d ∣ N) (hs : d*d ≤ N) :
    ¬ (B*d ≡ 1 [MOD A] ∨ B*d + 1 ≡ 0 [MOD A] ∨
       d ≡ B*N [MOD A] ∨ d+B*N ≡ 0 [MOD A]) := by
  have bound : d / A < L := by
    rw [Nat.div_lt_iff_lt_mul ha, mul_comm L]
    by_contra! h
    exact (not_le_of_gt lim) ((Nat.mul_le_mul h h).trans hs)
  have miss (t : ℕ) (ht : t ∈ [r,A-r,(B*N)%A,A-(B*N)%A]) (e : d ≡ t [MOD A]) : False := by
    have ne := List.all_eq_true.mp (List.all_eq_true.mp ok _ (List.mem_range.mpr bound)) _ ht
    have ee : t%A + A*(d/A) = d := by rw [← show d%A = t%A from e, Nat.mod_add_div]
    simp [ee, Nat.mod_eq_zero_of_dvd hd] at ne
  have left : B*r*d ≡ d [MOD A] := by simpa using inv.mul_right d
  have ss : B*N ≡ (B*N)%A [MOD A] := by simp [Nat.ModEq]
  rintro (h|h|h|h)
  · apply miss r (by simp)
    exact left.symm.trans (by simpa [mul_assoc, mul_comm, mul_left_comm] using h.mul_left r)
  · apply miss (A-r) (by simp)
    apply negative_residue hr
    apply (left.symm.add_right r).trans
    simpa [mul_add,mul_assoc,mul_comm,mul_left_comm] using h.mul_left r
  · exact miss _ (by simp) (h.trans ss)
  · exact miss (A-(B*N)%A) (by simp)
      (negative_residue (Nat.mod_lt _ ha).le ((ss.symm.add_left d).trans h))

lemma power_value {m p : ℕ} (hp : p.Prime) (e : ℕ)
    (he : p^e ∣ m.factorial ∧ ¬ p^(e+1) ∣ m.factorial) :
    p^(m.factorial.factorization p + 1) = p^(e+1) := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at he
  rw [show m.factorial.factorization p = e by omega]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 20000 in
lemma finite_layers (m q : ℕ) (hm : 1 < m) (hm' : m ≤ 36) (he : 2 ∣ m)
    (hq : q.Prime) (hne : q ≠ 2) (hd : q ∣ m) :
    let A := 2 ^ ((m-1).factorial.factorization 2 + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    ∀ d : ℕ, d ∣ N → d*d ≤ N →
      ¬ (B*d ≡ 1 [MOD A] ∨ B*d + 1 ≡ 0 [MOD A] ∨
        d ≡ B*N [MOD A] ∨ d+B*N ≡ 0 [MOD A]) := by
  have pairs : ∀ i j : Fin 37, 1 < i.val → 2 ∣ i.val → j.val ∣ i.val → j.val ≠ 2 →
      j.val.Prime → (i.val,j.val) ∈ [(6, 3), (10, 5), (12, 3), (14, 7), (18, 3), (20, 5), (22, 11), (24, 3), (26, 13), (28, 7), (30, 3), (30, 5), (34, 17), (36, 3)] := by
    decide +kernel
  have h := pairs ⟨m,by omega⟩ ⟨q,by have := Nat.le_of_dvd (by omega : 0 < m) hd; omega⟩ hm he hd hne hq
  change (m,q) ∈ [(6, 3), (10, 5), (12, 3), (14, 7), (18, 3), (20, 5), (22, 11), (24, 3), (26, 13), (28, 7), (30, 3), (30, 5), (34, 17), (36, 3)] at h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · dsimp only
    rw [power_value (m := 6-1) Nat.prime_two 3 (by decide +kernel),
        power_value (m := 6-1) hq 1 (by decide +kernel)]
    exact row_test _ _ _ 9 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 10-1) Nat.prime_two 7 (by decide +kernel),
        power_value (m := 10-1) hq 1 (by decide +kernel)]
    exact row_test _ _ _ 41 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 12-1) Nat.prime_two 8 (by decide +kernel),
        power_value (m := 12-1) hq 4 (by decide +kernel)]
    exact row_test _ _ _ 59 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 14-1) Nat.prime_two 10 (by decide +kernel),
        power_value (m := 14-1) hq 1 (by decide +kernel)]
    exact row_test _ _ _ 209 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 18-1) Nat.prime_two 15 (by decide +kernel),
        power_value (m := 18-1) hq 6 (by decide +kernel)]
    exact row_test _ _ _ 7971 1 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 20-1) Nat.prime_two 16 (by decide +kernel),
        power_value (m := 20-1) hq 3 (by decide +kernel)]
    exact row_test _ _ _ 97937 2 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 22-1) Nat.prime_two 18 (by decide +kernel),
        power_value (m := 22-1) hq 1 (by decide +kernel)]
    exact row_test _ _ _ 420297 9 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 24-1) Nat.prime_two 19 (by decide +kernel),
        power_value (m := 24-1) hq 9 (by decide +kernel)]
    exact row_test _ _ _ 859545 4 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 26-1) Nat.prime_two 22 (by decide +kernel),
        power_value (m := 26-1) hq 1 (by decide +kernel)]
    exact row_test _ _ _ 7644057 64 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 28-1) Nat.prime_two 23 (by decide +kernel),
        power_value (m := 28-1) hq 3 (by decide +kernel)]
    exact row_test _ _ _ 7232161 164 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 30-1) Nat.prime_two 25 (by decide +kernel),
        power_value (m := 30-1) hq 13 (by decide +kernel)]
    exact row_test _ _ _ 34963145 14 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 30-1) Nat.prime_two 25 (by decide +kernel),
        power_value (m := 30-1) hq 6 (by decide +kernel)]
    exact row_test _ _ _ 42813093 106 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 34-1) Nat.prime_two 31 (by decide +kernel),
        power_value (m := 34-1) hq 1 (by decide +kernel)]
    exact row_test _ _ _ 2258944737 3591 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)
  · dsimp only
    rw [power_value (m := 36-1) Nat.prime_two 32 (by decide +kernel),
        power_value (m := 36-1) hq 15 (by decide +kernel)]
    exact row_test _ _ _ 257407169 117 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- No short divisor in either of the two direct residue classes. -/
def H1 : Prop :=
  ∀ m q : ℕ, 36 < m → 2 ∣ m → q.Prime → q ≠ 2 → q ∣ m →
    let A := 2 ^ ((m-1).factorial.factorization 2 + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    ∀ d : ℕ, d ∣ N → d*d ≤ N → ¬ (B*d ≡ 1 [MOD A] ∨ B*d + 1 ≡ 0 [MOD A])

/-- No short divisor in either complementary residue class. -/
def H2 : Prop :=
  ∀ m q : ℕ, 36 < m → 2 ∣ m → q.Prime → q ≠ 2 → q ∣ m →
    let A := 2 ^ ((m-1).factorial.factorization 2 + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    ∀ d : ℕ, d ∣ N → d*d ≤ N → ¬ (d ≡ B*N [MOD A] ∨ d+B*N ≡ 0 [MOD A])

lemma oriented (h₁ : H1) (h₂ : H2) (m q v : ℕ) (hm : 1 < m)
    (he : 2 ∣ m) (hq : q.Prime) (hne : q ≠ 2) (hd : q ∣ m) :
    let A := 2 ^ ((m-1).factorial.factorization 2 + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    v ∣ N → (B*v ≡ 1 [MOD A] ∨ B*v + 1 ≡ 0 [MOD A]) → False := by
  intro A B N hv h
  have avoid (d : ℕ) (dd : d ∣ N) (ds : d*d ≤ N) :
      ¬ (B*d ≡ 1 [MOD A] ∨ B*d + 1 ≡ 0 [MOD A] ∨
         d ≡ B*N [MOD A] ∨ d+B*N ≡ 0 [MOD A]) := by
    by_cases small : m ≤ 36
    · exact finite_layers m q hm small he hq hne hd d dd ds
    have low := h₁ m q (by omega) he hq hne hd d dd ds
    have high := h₂ m q (by omega) he hq hne hd d dd ds
    exact fun e => e.elim (fun a => low (.inl a)) (fun e' => e'.elim (fun b => low (.inr b)) high)
  obtain ⟨c,ec⟩ := hv
  rcases le_total v c with hvc|hcv
  · apply avoid v ⟨c,ec⟩ (by rw [ec]; exact Nat.mul_le_mul_left v hvc)
    exact h.elim Or.inl (fun b => .inr (.inl b))
  · apply avoid c ⟨v,by rw [ec,mul_comm]⟩ (by rw [ec]; exact Nat.mul_le_mul_right c hcv)
    right; right
    rw [ec, ← mul_assoc]
    rcases h with a|b
    · left
      simpa using (a.mul_right c).symm
    · right
      simpa [add_mul,add_comm] using b.mul_right c

theorem main : H1 → H2 → OMA.R_oeis_a099120_R2.H1 := by
  intro h₁ h₂ m p q x y hm hp hq hne hpm hqm htwo _ _ A B e dv
  rcases htwo with rfl|rfl
  · apply oriented h₁ h₂ m q y hm hpm hq hne.symm hqm
    · exact (dvd_mul_left y x).trans dv
    · left
      change B*y ≡ 1 [MOD A]
      rw [← e]
      exact Nat.ModEq.modulus_mul_add
  · apply oriented h₁ h₂ m p x hm hqm hp hne hpm
    · change x ∣ m.factorial / (B*A)
      rw [mul_comm B A]
      exact (dvd_mul_right x y).trans dv
    · right
      change A*x+1 ≡ 0 [MOD B]
      rw [e]
      exact (dvd_mul_right B y).modEq_zero_nat

end OMA.R_oeis_a099120_R2_H1_R1
