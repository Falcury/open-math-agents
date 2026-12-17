import OMAReductions.R_mse_3897185_R2_H1_R1

-- Reduction mse-3897185.R2.H1.R1.H2.R1 of step mse-3897185.R2.H1.R1.H2
-- Credit: @Falcury
-- Eric Snyder, https://math.stackexchange.com/questions/3897185
-- Besides the finite bound and reciprocity reduction, we address the
-- observations on square divisors in the follow-up answer.

namespace OMA.R_mse_3897185_R2_H1_R1_H2_R1

open Finset

-- The derivative here holds the exponent fixed. Nevertheless it is
-- exactly the derivative needed on the progressions below.
theorem simple_root {n p : ℕ} (hn : 4 ≤ n) (hr : n%3 ≠ 2) (hp : p.Prime)
    (hd : p ∣ (n-1)^n+n) :
    (n-1).Coprime p ∧ ¬ p ∣ n*(n-1)^(n-1)+1 := by
  let : Fact p.Prime := ⟨hp⟩
  let a := ((n-1 : ℕ) : ZMod p)
  have he : a^n + n = 0 := by
    simpa [a] using (ZMod.natCast_eq_zero_iff _ _).mpr hd
  have ha : a+1 = n := by
    unfold a
    rw [Nat.cast_sub (by omega : 1 ≤ n)]
    push_cast
    ring
  have hne : a ≠ 0 := by
    intro h
    rw [h,zero_pow (by omega : n ≠ 0),← ha,h] at he
    simp at he
  refine ⟨(hp.coprime_iff_not_dvd.mpr (fun h => hne
    ((ZMod.natCast_eq_zero_iff _ _).mpr h))).symm,?_⟩
  intro hd'
  have hder : (n:ZMod p)*a^(n-1)+1 = 0 := by
    simpa [a] using (ZMod.natCast_eq_zero_iff _ _).mpr hd'
  have hs : a^(n-1)*a = a^n := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)]
  have hs' : (n:ZMod p)*a^n + a = 0 := by
    rw [← hs]
    linear_combination a*hder
  have hx : a^2 + a + 1 = 0 := by
    rw [← ha] at hs' he
    linear_combination (a+1)*he - hs'
  have hc : a^3 = 1 := by linear_combination (a-1)*hx
  have red : a^n = a^(n%3) := by
    calc
      _ = a^(n%3+3*(n/3)) := by rw [Nat.mod_add_div]
      _ = _ := by rw [pow_add,pow_mul,hc,one_pow,mul_one]
  have h2 : a^(n%3) = a^2 := by rw [← red]; linear_combination he-hx+ha
  have hone : a = 1 := by
    rcases (by omega : n%3 = 0 ∨ n%3 = 1) with h|h
    · rw [h,pow_zero] at h2
      linear_combination a*h2+hc
    · rw [h,pow_one] at h2
      exact mul_left_cancel₀ hne (show a*a = a*1 by linear_combination -h2)
  have hp3 : p ∣ 3 := by
    apply (ZMod.natCast_eq_zero_iff _ _).mp
    rw [hone] at hx
    push_cast
    linear_combination hx
  have hp' := (Nat.dvd_prime Nat.prime_three).mp hp3
  have heq : p = 3 := hp'.resolve_left hp.ne_one
  have hcong : n ≡ 2 [MOD p] := by
    rw [← ZMod.natCast_eq_natCast_iff,← ha,hone]
    norm_num
  rw [heq] at hcong
  exact hr hcong

lemma linearize {R : Type} [CommRing R] (a h : R) (hh : h^2=0) (n : ℕ) :
    (a+h)^n = a^n + n*a^(n-1)*h := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    cases n with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one, pow_succ]
      linear_combination ((↑(n.succ) : R)*a^n)*hh

lemma step_linear {n p j : ℕ} (hn : 4 ≤ n) (hp : p.Prime) (hj : 1 ≤ j)
    (hcop : (n-1).Coprime p) (t : ℕ) :
    let d := p^j*(p-1)*t
    ((n+d)-1)^(n+d)+(n+d) ≡ ((n-1)^n+n)+d*(n*(n-1)^(n-1)+1) [MOD p^(j+1)] := by
  intro d
  have hd : p ∣ d := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
    (dvd_pow_self _ (by omega : j ≠ 0)) _) _
  have hx : (n-1+d).Coprime p := by
    apply Nat.Coprime.symm
    rw [hp.coprime_iff_not_dvd,Nat.dvd_add_left hd]
    exact hp.coprime_iff_not_dvd.mp hcop.symm
  have eu := Nat.ModEq.pow_totient (hx.pow_right (j+1))
  rw [Nat.totient_prime_pow_succ hp] at eu
  have et : (n-1+d)^d ≡ 1 [MOD p^(j+1)] := by
    simpa only [one_pow, ← pow_mul] using eu.pow t
  rw [show n+d-1=n-1+d by omega,pow_add (n-1+d) n d]
  refine ((et.mul_left _).add_right _).trans ?_
  rw [mul_one, ← ZMod.natCast_eq_natCast_iff]
  have hh : (d : ZMod (p^(j+1)))^2 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact (pow_dvd_pow p (by omega : j+1 ≤ j*2)).trans (by
      rw [pow_mul]
      exact pow_dvd_pow_of_dvd (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  push_cast
  rw [linearize _ _ hh]
  ring

theorem lift_digit {n p j : ℕ} (hn : 4 ≤ n) (hr : n%3 ≠ 2) (hp : p.Prime)
    (hj : 1 ≤ j) (h : p^j ∣ (n-1)^n+n) :
    ∃ c : ZMod p, ∀ t : ℕ, let N := n+p^j*(p-1)*t
      p^(j+1) ∣ (N-1)^N+N ↔ (t : ZMod p) = c := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨hc, hD⟩ := simple_root hn hr hp
    ((dvd_pow_self _ (by omega : j ≠ 0)).trans h)
  let D := n*(n-1)^(n-1)+1
  have hnz : (D : ZMod p) ≠ 0 := fun h0 => hD ((ZMod.natCast_eq_zero_iff _ _).mp h0)
  obtain ⟨q,hq⟩ := h
  refine ⟨(q:ZMod p)/D, fun t => ?_⟩
  have hh := (step_linear hn hp hj hc t).dvd_iff (dvd_refl _)
  rw [hq, show p^j*q+p^j*(p-1)*t*(n*(n-1)^(n-1)+1) =
    p^j*(q+(p-1)*t*D) by unfold D; ring] at hh
  refine hh.trans ?_
  rw [pow_succ, Nat.mul_dvd_mul_iff_left (pow_pos hp.pos _),
    ← ZMod.natCast_eq_zero_iff, eq_div_iff hnz]
  rw [Nat.cast_add,Nat.cast_mul,Nat.cast_mul,Nat.cast_sub hp.one_le,ZMod.natCast_self,
    Nat.cast_one,zero_sub,neg_one_mul,neg_mul,← sub_eq_add_neg,sub_eq_zero,eq_comm]

lemma seed_prime : Nat.Prime 271 := by norm_num

lemma seed_residue {n j : ℕ} (hj : 1 ≤ j) (h : n % (271*270*196) = 7) (t : ℕ) :
    (n+271^j*270*(196*t)) % (271*270*196) = 7 := by
  have hd : 271*270*196 ∣ 271^j*270*(196*t) := by
    rw [← mul_assoc]
    exact dvd_mul_of_dvd_left (mul_dvd_mul (mul_dvd_mul (dvd_pow_self _ (by omega : j ≠ 0)) (dvd_refl _)) (dvd_refl _)) _
  exact ((Nat.modEq_zero_iff_dvd.mpr hd).add_left n).trans (show n+0 ≡ 7 [MOD 271*270*196] from h)

lemma seed_lift {j : ℕ} (hj : 1 ≤ j) :
    ∃ n : ℕ, n % (271*270*196) = 7 ∧ 271^j ∣ (n-1)^n+n := by
  let : Fact (Nat.Prime 271) := ⟨seed_prime⟩
  induction j, hj using Nat.le_induction with
  | base => exact ⟨7,by decide,by decide⟩
  | succ j hj ih =>
    obtain ⟨n,h,hj'⟩ := ih
    obtain ⟨c,hc⟩ := lift_digit (by omega : 4 ≤ n) (by omega) seed_prime hj hj'
    let t := (c / 196).val
    refine ⟨_,seed_residue hj h t,(hc (196*t)).mpr ?_⟩
    unfold t
    rw [Nat.cast_mul,ZMod.natCast_zmod_val]
    norm_num
    exact mul_div_cancel₀ _ (by decide : (196 : ZMod 271) ≠ 0)

lemma prime_in_seed {n j : ℕ} (h : n % (271*270*196) = 7) (B : ℕ) :
    ∃ u : ℕ, let N := n+271^j*270*(196*u)
      B < N ∧ (2*N-1).Prime := by
  have hn : 4 ≤ n := by omega
  have hg : (2*n-1).Coprime (271*270*196) := by
    rw [Nat.coprime_iff_gcd_eq_one, (show 2*n-1 ≡ 13 [MOD 271*270*196] by
      unfold Nat.ModEq; omega).gcd_eq]
    decide
  rw [Nat.coprime_mul_iff_right,Nat.coprime_mul_iff_right] at hg
  have h2 : (2*n-1).Coprime 2 := by
    rw [Nat.coprime_iff_gcd_eq_one, (show 2*n-1 ≡ 1 [MOD 2] by
      unfold Nat.ModEq; omega).gcd_eq]
    decide
  have hh : (2*n-1).Coprime (2*(271^j*270*196)) :=
    h2.mul_right (((hg.1.1.pow_right j).mul_right hg.1.2).mul_right hg.2)
  obtain ⟨p,hp,hpr,hpm⟩ := Nat.forall_exists_prime_gt_and_modEq (2*B+2*n) (by positivity) hh
  obtain ⟨u,hu⟩ := (Nat.modEq_iff_dvd' (by omega : 2*n-1 ≤ p)).mp hpm.symm
  have he : 2*(n+271^j*270*(196*u))-1 = p := by
    rw [show 2*(n+271^j*270*(196*u))=2*n+2*(271^j*270*196)*u by ring]
    omega
  exact ⟨u,by omega,he.symm ▸ hpr⟩

theorem prescribed_valuation {j : ℕ} (hj : 1 ≤ j) (B : ℕ) :
    ∃ N : ℕ, B < N ∧ N % 4 = 3 ∧ N % 3 = 1 ∧ (2*N-1).Prime ∧
      (∀ b d : ℕ, 2 ≤ d → N ≠ b^d) ∧
      271^j ∣ (N-1)^N+N ∧ ¬ 271^(j+1) ∣ (N-1)^N+N := by
  let : Fact (Nat.Prime 271) := ⟨seed_prime⟩
  obtain ⟨n,h,hd⟩ := seed_lift hj
  have hn : 4 ≤ n := by omega
  obtain ⟨c,hc⟩ := lift_digit hn (by omega) seed_prime hj hd
  let t : ℕ := if c = 0 then 1 else 0
  have ht : (↑(196*t) : ZMod 271) ≠ c := by
    unfold t
    split
    · subst c
      decide
    · rename_i hh
      simpa only [mul_zero, Nat.cast_zero] using Ne.symm hh
  obtain ⟨u,hB,hp⟩ := prime_in_seed (j := j+1) (seed_residue hj h t) B
  let v := t+271*u
  let N := n+271^j*270*(196*v)
  have he : n+271^j*270*(196*t)+271^(j+1)*270*(196*u) = N := by
    unfold N v
    ring
  rw [he] at hp hB
  have hN : N % (271*270*196) = 7 := seed_residue hj h v
  refine ⟨N,hB,by omega,by omega,hp,?_,?_,?_⟩
  · intro b d hd' hb
    have h7 : 7 ∣ b^d := hb ▸ (show 7 ∣ N by omega)
    have h49 : 49 ∣ N := by
      rw [hb]
      exact (pow_dvd_pow_of_dvd ((by norm_num : Nat.Prime 7).dvd_of_dvd_pow h7) 2).trans
        (pow_dvd_pow b hd')
    omega
  · have hj' := dvd_pow_self 271 (by omega : j ≠ 0)
    have hs := step_linear hn seed_prime hj
      (simple_root hn (by omega) seed_prime (hj'.trans hd)).1 (196*v)
    apply (hs.dvd_iff (pow_dvd_pow _ (Nat.le_succ j))).mpr
    exact dvd_add hd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _) _)
  · intro hh
    apply ht
    simpa only [v,Nat.cast_mul,Nat.cast_add,ZMod.natCast_self,zero_mul,add_zero] using (hc (196*v)).mp hh

-- Twice the binomial expansion permits integral coefficients throughout.
lemma cubic_error (t : ℤ) (k : ℕ) :
    ∃ z : ℤ, 2*(1+t)^k = 2+2*k*t+k*(k-1 : ℤ)*t^2+t^3*z := by
  induction k with
  | zero => exact ⟨0, by simp⟩
  | succ k ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨k*(k-1 : ℤ)+(1+t)*z,?_⟩
    rw [pow_succ,← mul_assoc,hz]
    push_cast
    ring

-- Refine the original square divisibility of Eric Snyder, proved by @Venkat-RJ.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/reductions/mse-3897185.R2.lean#L39-L51 (via LTS Wiki)
lemma hex_expansion (k : ℕ) :
    let m : ℤ := 3*(k:ℤ)^2+3*k+1
    let a : ℤ := 3*k+1
    ∃ z : ℤ, 2*(a^(3*k+2)+(3*(k:ℤ)+2)) = 3*m^2*(m*z-(6*k+1)) := by
  intro m a
  have hc : a ^ 3 = 1+9*k*m := by unfold a m; ring
  obtain ⟨z,hz⟩ := cubic_error (9*k*m) k
  refine ⟨81*(k:ℤ)^4-108*k^3+36*k^2-9*k+3+243*k^3*a^2*z,?_⟩
  rw [pow_add,pow_mul,hc,mul_add 2 _ (3*(k:ℤ)+2),← mul_assoc,hz]
  unfold a m
  ring

theorem hex_gcd (k : ℕ) :
    let m := 3*k^2+3*k+1
    ∃ q : ℕ, (3*k+1)^(3*k+2)+(3*k+2) = 3*m^2*q ∧
      m.gcd q = if k%7 = 1 then 7 else 1 := by
  intro m
  obtain ⟨q,hq⟩ := OMA.R_mse_3897185_R2.hexagonal_square k
  refine ⟨q,hq,?_⟩
  obtain ⟨z,hz⟩ := hex_expansion k
  have he : 2*(q:ℤ)+(6*k+1) = m*z := by
    have hh : (3*(k:ℤ)+1)^(3*k+2)+(3*k+2) = 3*(m:ℤ)^2*q := by
      unfold m
      exact_mod_cast hq
    have hm : (m:ℤ) = 3*(k:ℤ)^2+3*k+1 := by unfold m; push_cast; rfl
    rw [hh,← hm] at hz
    have hm0 : 0 < m := by unfold m; positivity
    apply mul_left_cancel₀ (by positivity : 3*(m:ℤ)^2 ≠ 0)
    linear_combination hz
  let d := m.gcd q
  have hdm : d ∣ m := Nat.gcd_dvd_left _ _
  have hdq : d ∣ q := Nat.gcd_dvd_right _ _
  have hs : d ∣ 6*k+1 := by
    have hid : (d:ℤ) ∣ (m:ℤ)*z := dvd_mul_of_dvd_left (by exact_mod_cast hdm) _
    rw [← he] at hid
    have hq' : (d:ℤ) ∣ 2*(q:ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast hdq) _
    exact_mod_cast (dvd_add_right hq').mp hid
  have hd7 : d ∣ 7 := by
    have ht := dvd_mul_of_dvd_right hdm 12
    rw [show 12*m=(6*k+1)*(6*k+5)+7 by unfold m; ring] at ht
    exact (Nat.dvd_add_right (dvd_mul_of_dvd_left hs _)).mp ht
  change d = _
  split
  · rename_i h
    have hm : 7 ∣ m := by
      unfold m
      rw [← Nat.modEq_zero_iff_dvd]
      have hk : k ≡ 1 [MOD 7] := h
      exact ((((hk.pow 2).mul_left 3).add (hk.mul_left 3)).add_right 1).trans (by decide)
    have hq7 : 7 ∣ q := by
      have ht : (7:ℤ) ∣ (m:ℤ)*z := dvd_mul_of_dvd_left (by exact_mod_cast hm) _
      rw [← he] at ht
      have hu : 7 ∣ 2*q+(6*k+1) := by exact_mod_cast ht
      omega
    exact Nat.dvd_antisymm hd7 (Nat.dvd_gcd hm hq7)
  · rcases (Nat.dvd_prime (by norm_num : Nat.Prime 7)).mp hd7 with ht|ht
    · exact ht
    · rw [ht] at hs
      omega

lemma iter_mod (a m M i : ℕ) (ha : a < M) :
    (fun z : ℕ => z^m % M)^[i] a = a^(m^i) % M := by
  induction i with
  | zero => simp [Nat.mod_eq_of_lt ha]
  | succ i ih =>
    rw [Function.iterate_succ_apply', ih, pow_succ m, pow_mul]
    exact (Nat.pow_mod _ _ _).symm

set_option maxRecDepth 8192 in
set_option maxHeartbeats 9000000 in
theorem fermat_test :
    ∀ n : Fin 321, 4 ≤ n.val →
      let X := (n.val-1)^n.val+n.val
      ((fun z : ℕ => z^(n.val-1) % X)^[n.val] 2 * 2^n.val) % X ≠ 2 := by
  decide +kernel

theorem small_composite {n : ℕ} (hn : 4 ≤ n) (hb : n < 321)
    : ¬ Nat.Prime ((n-1)^n+n) := by
  intro hp
  let X := (n-1)^n+n
  let : Fact X.Prime := ⟨hp⟩
  have hx : 2 < X := by unfold X; omega
  have hf : 2^X ≡ 2 [MOD X] := by
    rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_pow]
    exact ZMod.pow_card _
  have ht := fermat_test ⟨n,hb⟩ hn
  apply ht
  change ((fun z : ℕ => z^(n-1) % X)^[n] 2 * 2^n) % X = 2
  rw [iter_mod _ _ _ _ hx,Nat.mod_mul_mod,← pow_add]
  exact Eq.trans hf (Nat.mod_eq_of_lt hx)

-- Adapted from @Venkat-RJ's calculation with -2, to compute the other residue.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0258d94ebd387297fa7f686ce01c0d6be4f87ac6/reductions/mse-3897185.R2.lean#L84-L110 (via LTS Wiki)
lemma companion {n : ℕ} (hn : 4 ≤ n) (hp : (2*n-1).Prime) (h4 : n%4 = 3) :
    ((n-1)^n+n) ≡ 1 [MOD 2*n-1] := by
  let p := 2*n-1
  let : Fact p.Prime := ⟨hp⟩
  have h2 : p ≠ 2 := by unfold p; omega
  have hodd : p % 2 ≠ 0 := by unfold p; omega
  have hhalf : p / 2 = n-1 := by unfold p; omega
  have h8 : ¬ (p%8 = 1 ∨ p%8 = 3) := by unfold p; omega
  have euler := legendreSym.eq_pow p (-2)
  rw [hhalf, legendreSym.at_neg_two h2, ZMod.χ₈'_nat_eq_if_mod_eight, if_neg hodd,
    if_neg h8] at euler
  push_cast at euler
  have hz : ((2*n-1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
  rw [Nat.cast_sub (by omega : 1 ≤ 2*n)] at hz
  push_cast at hz
  let a := (n : ZMod p) - 1
  have ha : a*(-2) = 1 := by unfold a; linear_combination -hz
  have hs : a^(n-1)*(-2)^(n-1) = 1 := by rw [← mul_pow,ha,one_pow]
  rw [← euler] at hs
  have he : a^(n-1) = -1 := by linear_combination -hs
  rw [← ZMod.natCast_eq_natCast_iff,Nat.cast_add,Nat.cast_pow,
    Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one]
  change a^n+n = 1
  rw [show a^n = a^(n-1)*a by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1 ≤ n)],he]
  unfold a
  ring

lemma reciprocity_test {p X : ℕ} (hp : p.Prime) (hp4 : p%4 = 1) (hx : X.Prime)
    (hx2 : 2 < X) (hr : X ≡ 1 [MOD p]) :
    ((p:ZMod X)^(X/2/p))^p = 1 := by
  let : Fact p.Prime := ⟨hp⟩
  let : Fact X.Prime := ⟨hx⟩
  have hodd := hx.eq_two_or_odd.resolve_left (by omega)
  have he : 2*(X/2) = X-1 := by omega
  have hd : p ∣ 2*(X/2) := he.symm ▸ (Nat.modEq_iff_dvd' (by omega : 1 ≤ X)).mp hr.symm
  have hd' := (hp.dvd_mul.mp hd).resolve_left (by
    intro ht
    rcases (Nat.dvd_prime Nat.prime_two).mp ht with h|h
    · exact hp.ne_one h
    · omega)
  have hleg : legendreSym p X = 1 := by
    have hc : ((X : ℤ) : ZMod p) = 1 := by
      simpa using (ZMod.natCast_eq_natCast_iff X 1 p).mpr hr
    exact (legendreSym.eq_one_iff p (by rw [hc]; exact one_ne_zero)).mpr (by rw [hc]; exact ⟨1,by simp⟩)
  have eu := legendreSym.eq_pow X (p : ℤ)
  rw [legendreSym.quadratic_reciprocity_one_mod_four hp4 (by omega : X ≠ 2), hleg] at eu
  rw [← pow_mul,Nat.div_mul_cancel hd']
  simpa using eu.symm

-- The two factors of the reciprocity test can be studied separately.
-- Both nonvanishing assertions are conjectural. They suffice even though
-- the test could in principle accept a composite pseudoprime.
def H1 : Prop :=
  ∀ n : ℕ, 321 ≤ n → n % 3 ≠ 2 → (2*n-1).Prime → n % 4 = 3 →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    (∀ q : ℕ, q.Prime → q ∣ n+1 → ¬ orderOf (-2 : ZMod q) ∣ n) →
    let X := (n-1)^n+n
    let P := 2*n-1
    let y := (P : ZMod X)^(X/2/P)
    y ≠ 1

def H2 : Prop :=
  ∀ n : ℕ, 321 ≤ n → n % 3 ≠ 2 → (2*n-1).Prime → n % 4 = 3 →
    (∀ b d : ℕ, 3 ≤ d → Odd d → d ∣ n → n ≠ b ^ d) →
    (∀ q : ℕ, q.Prime → q ∣ n+1 → ¬ orderOf (-2 : ZMod q) ∣ n) →
    let X := (n-1)^n+n
    let P := 2*n-1
    let y := (P : ZMod X)^(X/2/P)
    (∑ i ∈ range P, y^i) ≠ 0

theorem main : H1 → H2 → OMA.R_mse_3897185_R2_H1_R1.H2 := by
  intro h1 h2 n hn hr hp h4 ho hd hX
  by_cases hb : n < 321
  · exact small_composite hn hb hX
  have hn' : 321 ≤ n := by omega
  let X := (n-1)^n+n
  let P := 2*n-1
  let y := (P : ZMod X)^(X/2/P)
  let : Fact X.Prime := ⟨hX⟩
  have hy : y^P = 1 := reciprocity_test hp (by omega) hX (by omega) (companion hn hp h4)
  have hz : (∑ i ∈ range P, y^i)*(y-1) = 0 := by rw [geom_sum_mul,hy,sub_self]
  exact mul_ne_zero (h2 n hn' hr hp h4 ho hd)
    (sub_ne_zero.mpr (h1 n hn' hr hp h4 ho hd)) hz

end OMA.R_mse_3897185_R2_H1_R1_H2_R1
