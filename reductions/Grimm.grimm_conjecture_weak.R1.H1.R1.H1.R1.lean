import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1
import Mathlib

/-! Extreme-quality abc triples forced by the close pair of prime powers. -/

-- Reduction Grimm.grimm_conjecture_weak.R1.H1.R1.H1.R1 of step Grimm.grimm_conjecture_weak.R1.H1.R1.H1
-- Credit: @Falcury

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R1

open UniqueFactorizationMonoid

-- Keep the additive error of Chebyshev.pi_ge before dividing the prime count by two.
-- Writing M = floor(log₂ k)+1 gives k ≤ M (π(k)+1) ≤ 2 M (floor(π(k)/2)+1).
-- Since floor(π(k)/2) ≥ 2 M² in this range, the following rounded bound suffices.
def H1 : Prop :=
  ∀ k : ℕ, 2^38 ≤ k →
    k * (Nat.log 2 k + 1) ≤ (2 * (Nat.log 2 k + 1)^2 + 1) * (Nat.primeCounting k / 2)

-- A restricted explicit abc inequality. Only neighbours of enormous height,
-- with an exceptionally short gap and two individually small radicals, are tested.
-- An asymptotic abc estimate with unspecified constant would not suffice.
def H2 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c →
    2^36000 < c → a^950 < c →
    radical b ^ 12 < c → radical c ^ 12 < c →
    c ≤ radical (a*b*c) ^ 6

lemma cofactor (count : H1) (k B : ℕ) (hk : 2^38 ≤ k)
    (h : B^(Nat.primeCounting k/2) ≤ (k-1).factorial) :
    B ≤ 2^(2*(Nat.log 2 k+1)^2+1) := by
  let M := Nat.log 2 k + 1
  let q := Nat.primeCounting k / 2
  have p := count k hk
  have kpos : 0 < k := by omega
  have qpos : 0 < q := Nat.pos_of_mul_pos_left
    (lt_of_lt_of_le (Nat.mul_pos kpos (Nat.succ_pos _)) p)
  apply le_of_not_gt
  intro gt
  have bound : B ^ q ≤ (2^(2*M^2+1)) ^ q := by
    calc
      B ^ q ≤ (k-1).factorial := h
      _ ≤ k.factorial := Nat.factorial_le (by omega)
      _ ≤ k^k := Nat.factorial_le_pow k
      _ ≤ (2^M)^k := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide) k).le _
      _ = 2^(k*M) := by rw [Nat.mul_comm k, pow_mul]
      _ ≤ 2^((2*M^2+1)*q) := Nat.pow_le_pow_right (by decide) p
      _ = _ := pow_mul _ _ _
  exact (Nat.pow_lt_pow_left gt qpos.ne').not_ge bound

-- Adapted from the parent's binary-log induction, with the larger coefficient
-- 24 and the extra linear term needed to pay for the gap and both primes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a2c7f1f7994a1b2dbb4fb782adf8c69d589e510e/reductions/Grimm.grimm_conjecture_weak.R1.H1.R1.lean#L79-L104 (via LTS Wiki)
lemma bit_threshold (m : ℕ) (hm : 38 ≤ m) :
    (24*(m+1)*(m+2))^5 < 2^(2*m) := by
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have step : 9*(24*(m+2)*(m+3)) ≤ 10*(24*(m+1)*(m+2)) := by nlinarith
    have h := Nat.pow_le_pow_left step 5
    rw [mul_pow 9, mul_pow 10] at h
    have scale : (24*(m+2)*(m+3))^5 ≤ 4*(24*(m+1)*(m+2))^5 := by
      apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 9^5)
      rw [← mul_assoc (9^5) 4]
      exact h.trans (Nat.mul_le_mul_right _ (by decide : 10^5 ≤ 9^5*4))
    rw [show 2*(m+1) = 2*m+2 by omega, pow_add, mul_comm (2^(2*m))]
    exact scale.trans_lt (Nat.mul_lt_mul_of_pos_left ih (by decide))

lemma height_bound (n k : ℕ) (hk : 2^38 ≤ k) (h : k^2 ≤ (Nat.log 2 n)^5) :
    2^(24*(Nat.log 2 k+1)*(Nat.log 2 k+2)) < n := by
  have kp : 0 < k := by omega
  have np : 0 < n := by
    by_contra! hz
    have := Nat.eq_zero_of_le_zero hz
    subst n
    simp at h
    omega
  have pow := bit_threshold _ (Nat.le_log_of_pow_le (by decide) hk)
  rw [mul_comm 2 (Nat.log 2 k), pow_mul] at pow
  have lt := pow.trans_le ((Nat.pow_le_pow_left (Nat.pow_log_le_self 2 kp.ne') 2).trans h)
  have ex := lt_of_not_ge (fun ge => lt.not_ge (Nat.pow_le_pow_left ge 5))
  exact (Nat.pow_lt_pow_right (by decide : 1 < 2) ex).trans_le (Nat.pow_log_le_self _ np.ne')

lemma small_rad {p e B k M w : ℕ} (hp : 0 < p) (hpk : p ≤ k)
    (hB : 0 < B) (small : B ≤ 2^(2*M^2+1)) (h : w ∣ p^e * B) :
    radical w ≤ k * 2^(2*M^2+1) := by
  have hd : radical w ∣ p * B := by
    apply (radical_dvd_radical h (by positivity)).trans
    exact radical_mul_dvd.trans
      (Nat.mul_dvd_mul (radical_pow_dvd.trans radical_dvd_self) radical_dvd_self)
  exact (Nat.le_of_dvd (by positivity) hd).trans (Nat.mul_le_mul hpk small)

-- The three estimates below pay for one gcd, a gap of size at most k,
-- and the two separate prime-power cofactors.
lemma budget {k n M : ℕ} (hm : 39 ≤ M) (hk : k ≤ 2^M)
    (hn : 2^(24*M*(M+1)) < n) :
    k^951 < n ∧ k * (k * 2^(2*M^2+1))^12 < n ∧
    (k * (k * 2^(2*M^2+1)) * (k * 2^(2*M^2+1)))^6 < n := by
  constructor
  · apply lt_of_le_of_lt (Nat.pow_le_pow_left hk 951)
    rw [← pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by nlinarith : M*951 ≤ 24*M*(M+1))) hn
  have hs := Nat.mul_le_mul_right (2^(2*M^2+1)) hk
  constructor
  · apply lt_of_le_of_lt (Nat.mul_le_mul hk (Nat.pow_le_pow_left hs 12))
    rw [← pow_add, ← pow_mul, ← pow_add]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith :
      M+(M+(2*M^2+1))*12 ≤ 24*M*(M+1))) hn
  · apply lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul (Nat.mul_le_mul hk hs) hs) 6)
    rw [← pow_add, ← pow_add, ← pow_add, ← pow_mul]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2) (by nlinarith :
      (M+(M+(2*M^2+1))+(M+(2*M^2+1)))*6 ≤ 24*M*(M+1))) hn

lemma exclude_pair (abc : H2) {k n M x y : ℕ} (hk : 2^38 ≤ k)
    (h1 : k^951 < n) (h2 : k * (k * 2^(2*M^2+1))^12 < n)
    (h3 : (k * (k * 2^(2*M^2+1)) * (k * 2^(2*M^2+1)))^6 < n)
    (hx : n ≤ x) (hxy : x < y) (hy : y < n+k)
    (rx : ∀ w, w ∣ x → radical w ≤ k * 2^(2*M^2+1))
    (ry : ∀ w, w ∣ y → radical w ≤ k * 2^(2*M^2+1)) : False := by
  obtain ⟨g,a,b,hg,cop,ha,hb⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left x (show 0 < y-x by omega))
  have ap : 0 < a := Nat.pos_of_mul_pos_right (ha ▸ (show 0 < y-x by omega) : 0 < a*g)
  have bp : 0 < b := Nat.pos_of_mul_pos_right (hb ▸ (show 0 < x by omega) : 0 < b*g)
  have gk : g ≤ k := by
    have := Nat.mul_le_mul_right g (show 1 ≤ a from ap)
    rw [one_mul] at this
    omega
  have ak : a ≤ k := by
    have := Nat.mul_le_mul_left a (show 1 ≤ g from hg)
    rw [mul_one] at this
    omega
  let c := a+b
  have eq : y = c*g := by unfold c; rw [add_mul, ← ha, ← hb]; omega
  have cy : n < c*g := by omega
  have kc : k^950 < c := by
    by_contra! h
    have := Nat.mul_le_mul h gk
    rw [← pow_succ] at this
    exact h1.not_ge (cy.le.trans this)
  have height : 2^36000 < c := by
    apply lt_of_le_of_lt _ kc
    exact le_trans (Nat.pow_le_pow_right (by decide : 0 < 2)
      (by decide : 36000 ≤ 38*950)) (by rw [pow_mul]; exact Nat.pow_le_pow_left hk _)
  let R := k * 2^(2*M^2+1)
  have rb : radical b ≤ R := rx b ⟨g,hb⟩
  have rc : radical c ≤ R := ry c ⟨g,eq⟩
  have tiny : R^12 < c := by
    by_contra! h
    have := Nat.mul_le_mul gk h
    rw [mul_comm g] at this
    exact h2.not_ge (cy.le.trans this)
  have rad : radical (a*b*c) ≤ a*R*R := by
    refine le_trans ?_ (Nat.mul_le_mul (Nat.mul_le_mul_left a rb) rc)
    apply Nat.le_of_dvd
    · exact Nat.mul_pos (Nat.mul_pos ap (Nat.pos_of_ne_zero (radical_ne_zero)))
        (Nat.pos_of_ne_zero (radical_ne_zero))
    · exact radical_mul_dvd.trans
        (Nat.mul_dvd_mul (radical_mul_dvd.trans (Nat.mul_dvd_mul radical_dvd_self dvd_rfl)) dvd_rfl)
  have abc6 := abc a b c ap bp cop rfl height ((Nat.pow_le_pow_left ak 950).trans_lt kc)
    ((Nat.pow_le_pow_left rb 12).trans_lt tiny) ((Nat.pow_le_pow_left rc 12).trans_lt tiny)
  have all : c*g ≤ (k*R*R)^6 := by
    calc
      c*g ≤ (a*R*R)^6 * g := Nat.mul_le_mul_right g (abc6.trans (Nat.pow_le_pow_left rad 6))
      _ ≤ (a*R*R)^6 * g^6 := Nat.mul_le_mul_left _ (Nat.le_self_pow (by decide) g)
      _ = ((a*g)*R*R)^6 := by rw [← mul_pow]; ring
      _ ≤ _ := Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
        (show a*g ≤ k by omega))) _
  exact h3.not_ge (cy.le.trans all)

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1.H1 := by
  intro count abc n k hk _ h
  rintro ⟨p,q,e,f,A,B,hp,hq,_,hpk,hqk,_,_,ha,hb,_,_,ca,cb,_,lo,hi,lo',hi',ne⟩
  let M := Nat.log 2 k + 1
  have hm : 39 ≤ M := Nat.succ_le_succ (Nat.le_log_of_pow_le (by decide) hk)
  have bin : k ≤ 2^M := (Nat.lt_pow_succ_log_self (by decide) k).le
  obtain ⟨g,u,v⟩ := budget hm bin (height_bound n k hk h)
  have hx := fun w => @small_rad p e A k M w hp.pos hpk ha (cofactor count k A hk ca)
  have hy := fun w => @small_rad q f B k M w hq.pos hqk hb (cofactor count k B hk cb)
  rcases lt_or_gt_of_ne ne with lt|lt
  · exact exclude_pair abc hk g u v lo lt hi' hx hy
  · exact exclude_pair abc hk g u v lo' lt hi hy hx

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H1_R1
