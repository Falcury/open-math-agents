import OMAReductions.R_oeis_a257275_R1
import Mathlib

-- Reduction oeis-a257275.R1.H1.R1 of step oeis-a257275.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a257275_R1_H1_R1

/-!
After the smoothness reduction, treat the low and high powers of five separately.
For b in [2^r,2^(r+1)), r ≥ 4, only r+3 low digits are needed to recover b
from the part s of n prime to five. In fact b must be the first exponent
j ≥ r+3 for which s * 5^j has odd digits in those positions. Thus in H2
one tests at most one candidate per dyadic interval of exponents for each s.

This uses the divisibility relaxation described by @Tister, not equality
with any specific ordered prefix of the digits.
-/

private lemma suffix {k n m : ℕ} (h : n ≡ m [MOD 5^k])
    (hn : ∀ i < k, Odd (n / 10^i)) (hm : ∀ i < k, Odd (m / 10^i)) :
    n ≡ m [MOD 2^k] := by
  induction k generalizing n m with
  | zero => simp [Nat.ModEq, Nat.mod_one]
  | succ k ih =>
    have h5 : n ≡ m [MOD 5] := h.of_dvd (by rw [pow_succ]; exact dvd_mul_left _ _)
    have h1 := hn 0 (by omega)
    have h2 := hm 0 (by omega)
    simp only [pow_zero, Nat.div_one, Nat.odd_iff] at h1 h2
    change n%5 = m%5 at h5
    have he : n%10 = m%10 := by omega
    have hu : 10*(n/10)+n%10 ≡ 10*(m/10)+m%10 [MOD 5^(k+1)] := by
      rwa [Nat.div_add_mod, Nat.div_add_mod]
    rw [he] at hu
    have hv := Nat.ModEq.add_right_cancel' _ hu
    rw [pow_succ', show 10 = 5 * 2 by decide, mul_assoc, mul_assoc] at hv
    have hw : 2 * (n/10) ≡ 2 * (m/10) [MOD 5^k] := Nat.ModEq.mul_left_cancel' (by decide) hv
    have hd : n/10 ≡ m/10 [MOD 5^k] :=
      Nat.ModEq.cancel_left_of_coprime (show Nat.Coprime (5^k) 2 from
        Nat.Coprime.pow_left _ (by decide : Nat.Coprime 5 2)) hw
    have hi : n/10 ≡ m/10 [MOD 2^k] := by
      apply ih hd
      · intro i hi
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hn _ (by omega)
      · intro i hi
        rw [Nat.div_div_eq_div_mul, ← pow_succ']
        exact hm _ (by omega)
    have ht := ((hi.mul_left 5).mul_left' 2).add_right (n%10)
    rw [← mul_assoc, ← mul_assoc, show 2*5=10 by decide, Nat.div_add_mod, he,
      Nat.div_add_mod, ← pow_succ'] at ht
    exact ht

private lemma spacing (k d : ℕ) (hd : 0 < d) (he : 5^d ≡ 1 [MOD 2^(k+2)]) :
    2^k ≤ d := by
  have hn : 1 < 5^d := one_lt_pow₀ (by decide) hd.ne'
  have he' : 2^(k+2) ∣ 5^d - 1 := he.symm.dvd'
  have ho : Odd (5^d : ℕ) := (show Odd (5:ℕ) by decide).pow
  have hv : 2 ∣ 5^d+1 := by rw [Nat.odd_iff] at ho; omega
  have hdiv : 2^(k+2+1) ∣ 5^(2*d) - 1 := by
    rw [pow_succ, Nat.mul_comm 2 d, pow_mul,
      show (5^d)^2-1 = (5^d-1)*(5^d+1) by
        apply Nat.sub_eq_of_eq_add
        nlinarith [congrArg (fun z : ℕ => z * (5^d+1)) (Nat.sub_add_cancel hn.le)]]
    exact Nat.mul_dvd_mul he' hv
  have hval := (padicValNat_dvd_iff_le (by
    exact Nat.sub_ne_zero_of_lt (one_lt_pow₀ (by decide : 1 < (5:ℕ)) (by omega : 2*d ≠ 0)))).mp hdiv
  have hh := padicValNat.pow_two_sub_one (by decide : 1 < 5) (by decide) (by omega : 2*d ≠ 0)
    (even_two_mul d)
  rw [padicValNat.mul (by decide : (2:ℕ) ≠ 0) hd.ne'] at hh
  have calcVal (a k : ℕ) (ha : a ≠ 0) (lo : 2^k ∣ a) (hi : ¬2^(k+1) ∣ a) :
      padicValNat 2 a = k := by
    rw [padicValNat_dvd_iff_le ha] at lo hi
    omega
  have h6 : padicValNat 2 (5+1) = 1 := calcVal _ _ (by decide) (by decide) (by decide)
  have h4 : padicValNat 2 (5-1) = 2 := calcVal _ _ (by decide) (by decide) (by decide)
  have h2 : padicValNat 2 2 = 1 := calcVal _ _ (by decide) (by decide) (by decide)
  exact Nat.le_of_dvd hd ((padicValNat_dvd_iff_le hd.ne').mpr (by omega))

private lemma first_exponent (s k b : ℕ) (hs : Odd s) (hk : k+2 ≤ b) (hb : b < 2^k)
    (ho : ∀ i < k+2, Odd (s*5^b / 10^i)) :
    sInf {j : ℕ | k+2 ≤ j ∧ ∀ i < k+2, Odd (s*5^j / 10^i)} = b := by
  let S := {j : ℕ | k+2 ≤ j ∧ ∀ i < k+2, Odd (s*5^j / 10^i)}
  have hm : b ∈ S := ⟨hk, ho⟩
  let a := sInf S
  have ha : a ∈ S := Nat.sInf_mem ⟨b,hm⟩
  have hab : a ≤ b := Nat.sInf_le hm
  change a = b
  by_contra he
  have hd : 0 < b-a := by omega
  have da : 5^(k+2) ∣ s * 5^a := dvd_mul_of_dvd_right (pow_dvd_pow _ ha.1) _
  have db : 5^(k+2) ∣ s * 5^b := dvd_mul_of_dvd_right (pow_dvd_pow _ hk) _
  have h := suffix (db.modEq_zero_nat.trans da.zero_modEq_nat) ho ha.2
  have hc : Nat.Coprime (2^(k+2)) (s*5^a) :=
    Nat.Coprime.pow_left _ (Nat.coprime_two_left.mpr
      (hs.mul (show Odd (5:ℕ) by decide).pow))
  have he' : 5^(b-a) ≡ 1 [MOD 2^(k+2)] := by
    apply Nat.ModEq.cancel_left_of_coprime hc
    rwa [mul_one, mul_assoc, ← pow_add, Nat.add_sub_of_le hab]
  have := spacing k _ hd he'
  omega

private lemma odd_positions (n i : ℕ) (hn : 10^i ≤ n)
    (hp : ¬2 ∣ (Nat.digits 10 n).prod) : Odd (n / 10^i) := by
  induction i generalizing n with
  | zero =>
    rw [pow_zero, Nat.div_one]
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) (by simp at hn; omega : n ≠ 0),
      List.prod_cons] at hp
    have hu : ¬2 ∣ n%10 := fun h => hp (dvd_mul_of_dvd_left h _)
    rw [Nat.odd_iff]
    omega
  | succ i ih =>
    have hn0 : n ≠ 0 := (lt_of_lt_of_le (by positivity) hn).ne'
    rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hn0, List.prod_cons] at hp
    rw [pow_succ', ← Nat.div_div_eq_div_mul]
    exact ih _ ((Nat.le_div_iff_mul_le (by decide : 0 < 10)).mpr (by rwa [← pow_succ]))
      (fun h => hp (dvd_mul_of_dvd_right h _))

private lemma split_five (n : ℕ) (hn0 : n ≠ 0) (hv : 5^16 ∣ n) :
    ∃ s b : ℕ, 16 ≤ b ∧ s * 5^b = n ∧ ¬5 ∣ s := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let b := padicValNat 5 n
  let s := n / 5^b
  have hd : 5^b ∣ n := (padicValNat_dvd_iff_le hn0).mpr le_rfl
  have he : s * 5^b = n := Nat.div_mul_cancel hd
  refine ⟨s,b,(padicValNat_dvd_iff_le hn0).mp hv,he,?_⟩
  intro h
  have hbad : 5^(b+1) ∣ n := calc
    5^(b+1) = 5 * 5^b := pow_succ' _ _
    _ ∣ s * 5^b := mul_dvd_mul_right h _
    _ = n := he
  exact pow_succ_padicValNat_not_dvd (p := 5) hn0 hbad

private lemma block_bound (b : ℕ) (hb : 16 ≤ b) :
    ∃ r : ℕ, 4 ≤ r ∧ 2^r ≤ b ∧ b < 2^(r+1) ∧ 2*(r+3) ≤ b := by
  have aux : ∀ j : ℕ, 4 ≤ j → 2*(j+3) ≤ 2^j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => decide
    | succ j hj ih => rw [pow_succ]; omega
  have hr : 4 ≤ Nat.log 2 b :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) (show 2^4 ≤ b from hb)
  have hl := Nat.pow_log_le_self 2 (show b ≠ 0 by omega)
  exact ⟨_,hr,hl,Nat.lt_pow_succ_log_self (by decide : 1 < 2) b,(aux _ hr).trans hl⟩

/-- Bounded five-adic valuation, including the case without digit 5. -/
def H1 : Prop := Set.Finite {n : ℕ | Odd n ∧ ¬ 5^16 ∣ n ∧
    ∃ e : ℕ, 0 < e ∧ (Nat.digits 10 n).prod^e ∣ n ∧ n ∣ (Nat.digits 10 n).prod^(e+1)}

/-- Large valuation, reconstructed from a short suffix of the candidate. -/
def H2 : Prop := Set.Finite {n : ℕ | ∃ s r : ℕ, Odd s ∧ ¬ 5 ∣ s ∧ 4 ≤ r ∧
    let b := sInf {j : ℕ | r+3 ≤ j ∧ ∀ i < r+3, Odd (s*5^j / 10^i)}
    2^r ≤ b ∧ b < 2^(r+1) ∧ n = s*5^b ∧
    ∃ e : ℕ, 0 < e ∧ (Nat.digits 10 n).prod^e ∣ n ∧ n ∣ (Nat.digits 10 n).prod^(e+1)}

theorem main : H1 → H2 → OMA.R_oeis_a257275_R1.H1 := by
  intro hlo hhi
  unfold H1 at hlo
  unfold H2 at hhi
  refine (hlo.union hhi).subset ?_
  rintro n ⟨hs,hbal⟩
  have hn : ¬2 ∣ n := fun h => by simpa using hs 2 (by decide) h
  have ho : Odd n := by rw [Nat.odd_iff]; omega
  by_cases hv : 5^16 ∣ n
  · right
    have hn0 : n ≠ 0 := fun h => hn (h.symm ▸ dvd_zero 2)
    obtain ⟨s,b,hb,he,h5⟩ := split_five n hn0 hv
    clear hv
    obtain ⟨r,hr,hl,hu,hlarge⟩ := block_bound b hb
    have hd : 5^b ∣ n := he ▸ dvd_mul_left _ _
    have hodd : Odd s := by
      have h : ¬ 2 ∣ s := fun h => hn (he ▸ dvd_mul_of_dvd_left h (5^b))
      clear * - h
      rw [Nat.odd_iff]
      omega
    have hp : ¬ 2 ∣ (Nat.digits 10 n).prod := by
      obtain ⟨e,he',h,_⟩ := hbal
      exact fun ha => hn ((dvd_pow ha he'.ne').trans h)
    have htest : ∀ i < r+3, Odd (s*5^b / 10^i) := by
      intro i hi
      rw [he]
      refine odd_positions _ _ ?_ hp
      calc
        10^i ≤ (5^2)^i := Nat.pow_le_pow_left (by decide) _
        _ = 5^(2*i) := (pow_mul ..).symm
        _ ≤ 5^b := Nat.pow_le_pow_right (by decide) (by clear * - hi hlarge; omega)
        _ ≤ n := Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd
    have hrb := first_exponent s (r+1) b hodd (by clear * - hlarge; omega) hu htest
    refine ⟨s,r,hodd,h5,hr,?_⟩
    change sInf {j : ℕ | r+3 ≤ j ∧ ∀ i < r+3, Odd (s*5^j / 10^i)} = b at hrb
    dsimp only
    rw [hrb]
    exact ⟨hl,hu,he.symm,hbal⟩
  · exact Or.inl ⟨ho,hv,hbal⟩

end OMA.R_oeis_a257275_R1_H1_R1
