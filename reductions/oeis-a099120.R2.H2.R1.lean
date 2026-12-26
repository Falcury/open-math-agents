import OMAReductions.R_oeis_a099120_R2
import Mathlib

-- Reduction oeis-a099120.R2.H2.R1 of step oeis-a099120.R2.H2
-- Credit: @Falcury

-- Related computational work on progressions: @pRizz, LTS note 1325835.
-- New below: a kernel certificate and a cube-root split by the residual quotient.

namespace OMA.R_oeis_a099120_R2_H2_R1

lemma progression (A B N r L : ℕ) (hb : 0 < B) (hr : r < B)
    (cop : Nat.gcd B A = 1) (res : A*r + 1 ≡ 0 [MOD B])
    (lim : B*N < A*(B*L)*(B*L))
    (ok : (List.range L).all (fun i =>
       let x := r+B*i
       N % (x*((A*x+1)/B)) != 0) = true)
    (x y : ℕ) (eq : A*x+1 = B*y) (dv : x*y ∣ N) (hn : 0 < N) : False := by
  have he : A*x + 1 ≡ 0 [MOD B] := by rw [eq]; exact (dvd_mul_right _ _).modEq_zero_nat
  have e : x ≡ r [MOD B] := Nat.ModEq.cancel_left_of_coprime cop
    (Nat.ModEq.add_right_cancel' 1 (he.trans res.symm))
  have b : x / B < L := by
    rw [Nat.div_lt_iff_lt_mul hb, mul_comm L]
    by_contra! h
    apply (not_le_of_gt lim)
    calc
      _ ≤ A*x*x := Nat.mul_le_mul (Nat.mul_le_mul_left A h) h
      _ ≤ (A*x+1)*x := Nat.mul_le_mul_right x (Nat.le_succ _)
      _ = B*(x*y) := by rw [eq]; ring
      _ ≤ _ := Nat.mul_le_mul_left B (Nat.le_of_dvd hn dv)
  have ex : r+B*(x/B) = x := by
    have er : x%B = r := (show x%B = r%B from e).trans (Nat.mod_eq_of_lt hr)
    exact er ▸ Nat.mod_add_div x B
  have ey : (A*x+1)/B = y := by rw [eq, Nat.mul_div_cancel_left _ hb]
  have no := List.all_eq_true.mp ok _ (List.mem_range.mpr b)
  dsimp only at no
  simp [ex,ey,Nat.mod_eq_zero_of_dvd dv] at no

lemma power_value {m p : ℕ} (hp : p.Prime) (e : ℕ)
    (he : p^e ∣ m.factorial ∧ ¬ p^(e+1) ∣ m.factorial) :
    p^(m.factorial.factorization p + 1) = p^(e+1) := by
  rw [hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _),
    hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero _)] at he
  rw [show m.factorial.factorization p = e by omega]

set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 9000 in
lemma finite_layers (m p q : ℕ) (hm : 1 < m) (hm' : m ≤ 29)
    (hp : p.Prime) (hq : q.Prime) (hne : p ≠ q) (hpm : p ∣ m) (hqm : q ∣ m)
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) :
    let A := p ^ ((m-1).factorial.factorization p + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    ∀ x y : ℕ, A*x+1 = B*y → x*y ∣ N → False := by
  have pairs : ∀ i : Fin 30, 1 < i.val → ∀ j : Fin 30,
      j.val ∣ i.val → j.val ≠ 2 → j.val.Prime → ∀ k : Fin 30,
      k.val ∣ i.val → k.val ≠ 2 → j.val ≠ k.val → k.val.Prime →
      (i.val,j.val,k.val) ∈ [(15,3,5), (15,5,3), (21,3,7), (21,7,3)] := by decide +kernel
  have h := pairs ⟨m,by omega⟩ hm ⟨p,by have := Nat.le_of_dvd (by omega : 0 < m) hpm; omega⟩
    hpm hp2 hp ⟨q,by have := Nat.le_of_dvd (by omega : 0 < m) hqm; omega⟩ hqm hq2 hne hq
  change (m,p,q) ∈ [(15,3,5), (15,5,3), (21,3,7), (21,7,3)] at h
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
  rcases h with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · dsimp only
    rw [power_value (m := 15-1) hp 5 (by decide +kernel),
        power_value (m := 15-1) hq 2 (by decide +kernel)]
    intro x y he hd
    exact progression _ _ _ 6 13 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x y he hd (by decide +kernel)
  · dsimp only
    rw [power_value (m := 15-1) hp 2 (by decide +kernel),
        power_value (m := 15-1) hq 5 (by decide +kernel)]
    intro x y he hd
    exact progression _ _ _ 694 13 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x y he hd (by decide +kernel)
  · dsimp only
    rw [power_value (m := 21-1) hp 8 (by decide +kernel),
        power_value (m := 21-1) hq 2 (by decide +kernel)]
    intro x y he hd
    exact progression _ _ _ 330 1059 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x y he hd (by decide +kernel)
  · dsimp only
    rw [power_value (m := 21-1) hp 2 (by decide +kernel),
        power_value (m := 21-1) hq 8 (by decide +kernel)]
    intro x y he hd
    exact progression _ _ _ 746 1059 (by decide +kernel) (by decide +kernel)
      (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
      x y he hd (by decide +kernel)

/-- Test the two short progressions. Recover the other multiplier by division. -/
def H1 : Prop :=
  ∀ m p q : ℕ, 29 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m → p ≠ 2 → q ≠ 2 →
    let A := p ^ ((m-1).factorial.factorization p + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    ∀ d : ℕ, 0 < d → d ∣ N → d^3 ≤ N →
      (B ∣ A*d+1 → ¬ d*((A*d+1)/B) ∣ N) ∧
      (A ∣ B*d-1 → ¬ ((B*d-1)/A)*d ∣ N)

/-- If both multipliers are large, only a short list of residual divisors
can remain. The discriminant must be square with a prescribed signed root. -/
def H2 : Prop :=
  ∀ m p q : ℕ, 29 < m → p.Prime → q.Prime → p ≠ q → p ∣ m → q ∣ m → p ≠ 2 → q ≠ 2 →
    let A := p ^ ((m-1).factorial.factorization p + 1)
    let B := q ^ ((m-1).factorial.factorization q + 1)
    let N := m.factorial / (A*B)
    ∀ t : ℕ, t ∣ N → t^3 ≤ N →
      ∀ w : ℕ, 2*A ∣ w-1 → 2*B ∣ w+1 →
        t*w^2 ≠ t + 4*A*B*N

lemma short_triple (x y t : ℕ) :
    x^3 ≤ x*y*t ∨ y^3 ≤ x*y*t ∨ t^3 ≤ x*y*t := by
  rcases le_total x y with h|h
  · rcases le_total x t with h'|h'
    · left; rw [show x^3 = x*x*x by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_left x h) h'
    · right; right; rw [show t^3 = t*t*t by ring]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul h' (h'.trans h))
  · rcases le_total y t with h'|h'
    · right; left; rw [show y^3 = y*y*y by ring]
      exact Nat.mul_le_mul (Nat.mul_le_mul_right y h) h'
    · right; right; rw [show t^3 = t*t*t by ring]
      exact Nat.mul_le_mul_right t (Nat.mul_le_mul (h'.trans h) h')

theorem main : H1 → H2 → OMA.R_oeis_a099120_R2.H2 := by
  intro h₁ h₂ m p q x y hm hp hq ne pm qm p2 q2 hx hy A B e dv
  by_cases small : m ≤ 29
  · exact finite_layers m p q hm small hp hq ne pm qm p2 q2 x y e dv
  have low := h₁ m p q (by omega) hp hq ne pm qm p2 q2
  have high := h₂ m p q (by omega) hp hq ne pm qm p2 q2
  let N := m.factorial / (A*B)
  obtain ⟨t,ht⟩ := dv
  have sizes : x^3 ≤ N ∨ y^3 ≤ N ∨ t^3 ≤ N := by
    change x^3 ≤ m.factorial / (A*B) ∨ y^3 ≤ m.factorial / (A*B) ∨ t^3 ≤ m.factorial / (A*B)
    rw [ht]
    exact short_triple x y t
  rcases sizes with sx|sy|st
  · have hb : 0 < B := pow_pos hq.pos _
    have h := (low x hx ⟨y*t,by rw [ht, mul_assoc]⟩ sx).1
    have div : B ∣ A*x+1 := ⟨y,e⟩
    have val : (A*x+1)/B = y := by rw [e,Nat.mul_div_cancel_left _ hb]
    apply h div
    change x*((A*x+1)/B) ∣ N
    rw [val]
    exact ⟨t,ht⟩
  · have ha : 0 < A := pow_pos hp.pos _
    have h := (low y hy ⟨x*t,by rw [ht]; ring⟩ sy).2
    have sub : B*y-1 = A*x := by omega
    have val : (B*y-1)/A = x := by rw [sub,Nat.mul_div_cancel_left _ ha]
    apply h ⟨x,sub⟩
    change ((B*y-1)/A)*y ∣ N
    rw [val]
    exact ⟨t,ht⟩
  · apply high t ⟨x*y,by rw [ht,mul_comm]⟩ st (2*(A*x)+1)
    · exact ⟨x,by rw [Nat.add_sub_cancel, mul_assoc]⟩
    · exact ⟨y,by rw [mul_assoc, ← e]; ring⟩
    · change t*(2*(A*x)+1)^2 = t + 4*A*B*(m.factorial/(A*B))
      rw [ht]
      linear_combination 4*t*(A*x)*e

end OMA.R_oeis_a099120_R2_H2_R1
