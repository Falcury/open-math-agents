import OMAReductions.R_oeis_a116020_R1_H1_R1

/-!
OEIS A116020, Firoozbakht's conjecture (I), the class n = 2 mod 12.
Through n = 9998 the table of divisors leaves 49 cases. Iterate the
tenth power map from 16 for a Fermat test in each case. At n = 242
the test is applied to Q, since P is a known prime (OEIS A056806).
In the tail 5^n is already larger than sqrt P, so one full-order
certificate suffices. Separate the fixed base and the search for
an alternative certificate when that base loses 5-part.
Credit: @Falcury. Uses @Value-DD's pmod and np in the ancestor.
-/

namespace OMA.R_oeis_a116020_R1_H1_R1_H2_R1
open OMA.R_oeis_a116020_R1

/-- Start at 16 and apply the tenth power map modulo M. -/
theorem iterate_ten (M n : ℕ) :
    ((fun x : ℕ => x^10 % M)^[n]) 16 ≡ 2^(4*10^n) [MOD M] := by
  induction n with
  | zero => exact Nat.ModEq.refl 16
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ 10 n,← Nat.mul_assoc, pow_mul 2]
    exact (Nat.mod_modEq _ M).trans (ih.pow 10)

theorem left_test (n : ℕ) (hp : (4*10^n+1).Prime) (hn : 1 ≤ n) :
    ((fun x : ℕ => x^10 % (4*10^n+1))^[n]) 16 = 1 := by
  let P := 4*10^n+1
  have hbig : 16 < P := by
    have := Nat.pow_le_pow_right (by decide : 0 < 10) hn
    dsimp [P]; omega
  have hc : Nat.Coprime 2 P := (hp.coprime_iff_not_dvd.mpr
    (fun h => (by omega : ¬ P ≤ 2) (Nat.le_of_dvd (by decide) h))).symm
  have h := (iterate_ten P n).trans (Nat.ModEq.pow_card_sub_one_eq_one hp hc)
  apply h.eq_of_lt_of_lt _ (by omega)
  cases n with
  | zero => omega
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact Nat.mod_lt _ (by omega)

/-- For Q, use 4*10^n = 9Q + 13. Fermat reduces the exponent to 22. -/
theorem right_test (n : ℕ) (hq : ((4*10^n-13)/9).Prime) (hn : 8 ≤ n) :
    ((fun x : ℕ => x^10 % ((4*10^n-13)/9))^[n]) 16 = 2^22 := by
  let Q := (4*10^n-13)/9
  let : Fact Q.Prime := ⟨hq⟩
  have hbig : 100000000 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have h9 : 10^n ≡ 1 [MOD 9] := by
    simpa only [one_pow] using (show 10 ≡ 1 [MOD 9] by decide).pow n
  have he : 4*10^n = Q*9 + 13 := by
    change 10^n%9 = 1 at h9
    unfold Q
    omega
  have hu : 2^22 < Q := by unfold Q; omega
  have hf : 2^Q ≡ 2 [MOD Q] := by
    apply (ZMod.natCast_eq_natCast_iff _ _ _).mp
    push_cast
    exact ZMod.pow_card _
  have hm : 2^(4*10^n) ≡ 2^22 [MOD Q] := by
    rw [he,pow_add,pow_mul]
    exact (hf.pow 9).mul_right (2^13)
  apply ((iterate_ten Q n).trans hm).eq_of_lt_of_lt _ hu
  cases n with
  | zero => omega
  | succ n =>
    rw [Function.iterate_succ_apply']
    exact Nat.mod_lt _ (by omega)

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 30000 in
theorem small_sieve {n : ℕ} (h4 : 4 ≤ n) (hr : n%12 = 2) (hu : n < 10010)
    (hp : (4*10^n+1).Prime) (hq : ((4*10^n-13)/9).Prime) :
    n ∈ ([
      242, 278, 362, 650, 794, 890, 1130, 1442, 1742, 1838, 1922, 2114, 2630, 2714, 2822,
      2954, 3050, 3170, 3302, 3878, 3914, 4142, 4274, 4490, 4718, 4982, 5030, 5138, 5162, 5174,
      5354, 6014, 6434, 6482, 6518, 6878, 6950, 7070, 7538, 7622, 7862, 8450, 8462, 8558, 8594,
      8858, 8954, 9722, 9974] : List ℕ) := by
  let ds : List ℕ := [
      2833, 41, 89, 40639, 23, 157, 41, 53, 2797, 1693, 373, 41, 131, 43, 60527,
      23, 41, 1049, 157, 0, 43, 41, 0, 113, 89, 373, 23, 43, 682943, 0,
      233, 41, 998839, 53, 43, 89, 41, 23, 877, 1381, 49921, 41, 4253, 367, 157,
      8081, 41, 81689, 23, 313, 257, 41, 2207, 0, 199, 43, 41, 89, 7127, 23,
      1823, 41, 43, 27437, 107, 0, 41, 733, 89, 43, 23, 41, 53, 0, 293,
      313, 41, 131, 653, 89, 1049, 23, 1388693, 43, 797, 53, 41, 199, 233, 263,
      43, 41, 23, 0, 4013, 2357, 41, 43, 53, 401, 2609, 41, 751, 23, 43,
      1453, 41, 113, 1597, 157, 1227833, 41, 89, 121291, 23, 718433, 41, 107, 43, 0,
      199, 41, 157, 89, 53, 23, 41, 313, 443, 1493, 10789, 41, 43, 68489, 89,
      113, 23, 53, 317, 43, 1013, 41, 131, 2729, 0, 89, 41, 23, 157, 373,
      53, 41, 0, 43, 1381, 997, 41, 18797, 23, 0, 43, 41, 4013, 53, 647,
      367, 41, 43, 971, 23, 107, 41, 1569101, 857, 43, 0, 41, 3797, 89, 313,
      23, 41, 56813, 4177, 173, 929, 41, 157, 43, 53, 173, 23, 2027, 491, 2237,
      43, 41, 439, 38453, 401, 89, 41, 23, 1609, 233, 313, 41, 131, 2297, 43,
      17929, 41, 19081, 23, 643373, 53, 41, 317, 0, 113, 263, 41, 89, 43, 23,
      0, 41, 173, 53, 389, 43, 41, 1187, 89, 0, 23, 41, 43, 997, 157,
      207997, 41, 257, 4993, 43, 0, 23, 113, 6343, 401, 179, 41, 157, 0, 53,
      89, 41, 23, 43, 507757, 48779, 41, 233, 0, 4013, 43, 41, 53, 23, 1381,
      173, 41, 43, 373, 0, 113, 41, 89, 157, 23, 53, 41, 225689, 313, 18797,
      199, 41, 367, 89, 373, 23, 41, 9721, 43, 4657, 56477, 41, 3019, 701, 89,
      43, 23, 463693, 113, 157, 15233, 41, 43, 1973, 313, 89, 41, 23, 173, 43,
      4013, 41, 157, 199, 53, 233, 41, 0, 23, 52009, 0, 41, 8117, 43, 107,
      157, 41, 53, 599, 23, 43, 41, 131, 108109, 179, 12277, 41, 43, 89, 0,
      23, 41, 1453, 367, 43, 1126441, 41, 751, 19477, 89, 0, 23, 871477, 53, 113,
      653, 41, 173, 43, 17573, 89, 41, 23, 6317, 157, 43, 41, 733, 0, 1597,
      317, 41, 43, 23, 311, 9883, 41, 107, 4013, 43, 37013, 41, 89, 1997, 23,
      557, 41, 0, 1013, 24413, 157, 41, 53, 43, 173, 23, 41, 131, 877, 653,
      43, 41, 2549, 157, 89, 53, 23, 43, 313, 0, 113, 41, 199, 0, 43,
      89, 41, 23, 53, 2237, 1014641, 41, 0, 179, 0, 0, 41, 1693, 23, 157,
      107, 41, 343769, 491, 293, 43, 41, 89, 113, 23, 0, 41, 43, 173, 53,
      199, 41, 6803, 89, 43, 23, 41, 82013, 3529, 373, 157, 41, 53, 887, 89,
      313, 23, 131, 43, 470521, 367, 41, 1091, 157, 1877, 43, 41, 23, 238339, 607,
      1598801, 41, 43, 199, 2293, 173, 41, 647, 23, 43, 373, 41, 5333, 879089, 233,
      130253, 41, 89, 257, 23, 0, 41, 1493, 43, 1301, 14281, 41, 1597, 89, 6449,
      23, 41, 157, 494251, 53, 347, 41, 43, 809, 89, 389, 23, 4969, 653, 43,
      157, 41, 53, 173, 557, 89, 41, 23, 317, 173, 0, 41, 373, 43, 0,
      53, 41, 0, 23, 402601, 43, 41, 24133, 3253, 199, 2693, 41, 43, 53, 23,
      113, 41, 8753, 18217, 43, 727, 41, 257, 89, 157, 23, 41, 653, 373, 313,
      443, 41, 0, 43, 89, 659, 23, 157, 0, 53, 43, 41, 199, 113, 12347,
      89, 41, 23, 0, 1453, 157, 41, 53, 29837, 43, 313, 41, 131, 23, 373,
      17449, 41, 751, 157, 1049, 53, 41, 89, 43, 23, 233, 41, 317, 263, 173,
      43, 41, 389, 53, 809, 23, 41, 43, 420481, 677, 1481, 41, 0, 946961, 43,
      373, 23, 599, 12973, 0, 439, 41, 4933, 1303, 113, 89, 41, 23, 43, 53,
      373, 41, 107, 199, 401, 43, 41, 15349, 23, 0, 157, 41, 43, 293, 4993,
      2141, 41, 89, 173, 23, 14221, 41, 113, 157, 31333, 53, 41, 467, 89, 12197,
      23, 41, 733, 43, 82493, 8933, 41, 4657, 53, 89, 43, 23, 202661, 347, 311,
      257, 41, 43, 2729, 157, 89, 41, 23, 2551, 43, 107, 41, 6173, 0, 0,
      2437, 41, 157, 23, 53, 1453, 41, 0, 43, 199, 0, 41, 89, 28201, 23,
      43, 41, 53, 113, 35437, 313, 41, 43, 89, 1381, 23, 41, 214009, 157, 43,
      53, 41, 0, 373, 89, 4013, 23, 19081, 173, 263, 0, 41, 199, 43, 173,
      89, 41, 23, 107, 257, 43, 41, 4013, 65777, 157, 1109, 41, 43, 23, 6113,
      929, 41, 785353, 877, 43, 317, 41, 89, 1597, 23, 367, 41, 313, 563, 113,
      199, 41, 607, 43, 179, 23, 41, 53, 3533, 953, 43, 41, 131, 677, 89,
      362293, 23, 43, 157, 401, 53, 41, 727, 313, 43, 89, 41, 23, 1733, 0,
      647, 41, 437677, 53, 419, 857, 41, 1667, 23, 997, 105437, 41, 12569, 701, 157,
      43, 41, 89, 3929, 23, 0, 41, 43]
  let rest : List ℕ := [
      242, 278, 362, 650, 794, 890, 1130, 1442, 1742, 1838, 1922, 2114, 2630, 2714, 2822,
      2954, 3050, 3170, 3302, 3878, 3914, 4142, 4274, 4490, 4718, 4982, 5030, 5138, 5162, 5174,
      5354, 6014, 6434, 6482, 6518, 6878, 6950, 7070, 7538, 7622, 7862, 8450, 8462, 8558, 8594,
      8858, 8954, 9722, 9974]
  have tab : (List.range 833).all (fun k =>
      let i := 12*k+14
      let p := 4*10^i+1
      let q := (4*10^i-13)/9
      let d := ds.getD k 0
      decide (i ∈ rest ∨ (1 < d ∧ d < p ∧ d < q ∧ (p%d=0 ∨ q%d=0)))) = true := by
    decide +kernel
  let k := n/12-1
  have ht := of_decide_eq_true (List.all_eq_true.mp tab k (List.mem_range.mpr (by unfold k; omega)))
  let d := ds.getD k 0
  change 12*k+14 ∈ rest ∨ (1 < d ∧ d < 4*10^(12*k+14)+1 ∧ d < (4*10^(12*k+14)-13)/9 ∧
    ((4*10^(12*k+14)+1)%d = 0 ∨ ((4*10^(12*k+14)-13)/9)%d = 0)) at ht
  rw [show 12*k+14=n by unfold k; omega] at ht
  rcases ht with h|⟨h,hp',hq',hd|hd⟩
  · exact h
  · exact False.elim ((hp.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd)).elim
      h.ne' hp'.ne)
  · exact False.elim ((hq.eq_one_or_self_of_dvd d (Nat.dvd_of_mod_eq_zero hd)).elim
      h.ne' hq'.ne)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t242 : ((fun x : ℕ => x^10 % ((4*10^242-13)/9))^[242]) 16 ≠ 2^22 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t278 : ((fun x : ℕ => x^10 % (4*10^278+1))^[278]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t362 : ((fun x : ℕ => x^10 % (4*10^362+1))^[362]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t650 : ((fun x : ℕ => x^10 % (4*10^650+1))^[650]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t794 : ((fun x : ℕ => x^10 % (4*10^794+1))^[794]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t890 : ((fun x : ℕ => x^10 % (4*10^890+1))^[890]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t1130 : ((fun x : ℕ => x^10 % (4*10^1130+1))^[1130]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t1442 : ((fun x : ℕ => x^10 % (4*10^1442+1))^[1442]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t1742 : ((fun x : ℕ => x^10 % (4*10^1742+1))^[1742]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t1838 : ((fun x : ℕ => x^10 % (4*10^1838+1))^[1838]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t1922 : ((fun x : ℕ => x^10 % (4*10^1922+1))^[1922]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t2114 : ((fun x : ℕ => x^10 % (4*10^2114+1))^[2114]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t2630 : ((fun x : ℕ => x^10 % (4*10^2630+1))^[2630]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t2714 : ((fun x : ℕ => x^10 % (4*10^2714+1))^[2714]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t2822 : ((fun x : ℕ => x^10 % (4*10^2822+1))^[2822]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t2954 : ((fun x : ℕ => x^10 % (4*10^2954+1))^[2954]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t3050 : ((fun x : ℕ => x^10 % (4*10^3050+1))^[3050]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t3170 : ((fun x : ℕ => x^10 % (4*10^3170+1))^[3170]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t3302 : ((fun x : ℕ => x^10 % (4*10^3302+1))^[3302]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t3878 : ((fun x : ℕ => x^10 % (4*10^3878+1))^[3878]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t3914 : ((fun x : ℕ => x^10 % (4*10^3914+1))^[3914]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t4142 : ((fun x : ℕ => x^10 % (4*10^4142+1))^[4142]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t4274 : ((fun x : ℕ => x^10 % (4*10^4274+1))^[4274]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t4490 : ((fun x : ℕ => x^10 % (4*10^4490+1))^[4490]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t4718 : ((fun x : ℕ => x^10 % (4*10^4718+1))^[4718]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t4982 : ((fun x : ℕ => x^10 % (4*10^4982+1))^[4982]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t5030 : ((fun x : ℕ => x^10 % (4*10^5030+1))^[5030]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t5138 : ((fun x : ℕ => x^10 % (4*10^5138+1))^[5138]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t5162 : ((fun x : ℕ => x^10 % (4*10^5162+1))^[5162]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t5174 : ((fun x : ℕ => x^10 % (4*10^5174+1))^[5174]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t5354 : ((fun x : ℕ => x^10 % (4*10^5354+1))^[5354]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t6014 : ((fun x : ℕ => x^10 % (4*10^6014+1))^[6014]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t6434 : ((fun x : ℕ => x^10 % (4*10^6434+1))^[6434]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t6482 : ((fun x : ℕ => x^10 % (4*10^6482+1))^[6482]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t6518 : ((fun x : ℕ => x^10 % (4*10^6518+1))^[6518]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t6878 : ((fun x : ℕ => x^10 % (4*10^6878+1))^[6878]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t6950 : ((fun x : ℕ => x^10 % (4*10^6950+1))^[6950]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t7070 : ((fun x : ℕ => x^10 % (4*10^7070+1))^[7070]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t7538 : ((fun x : ℕ => x^10 % (4*10^7538+1))^[7538]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t7622 : ((fun x : ℕ => x^10 % (4*10^7622+1))^[7622]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t7862 : ((fun x : ℕ => x^10 % (4*10^7862+1))^[7862]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t8450 : ((fun x : ℕ => x^10 % (4*10^8450+1))^[8450]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t8462 : ((fun x : ℕ => x^10 % (4*10^8462+1))^[8462]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t8558 : ((fun x : ℕ => x^10 % (4*10^8558+1))^[8558]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t8594 : ((fun x : ℕ => x^10 % (4*10^8594+1))^[8594]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t8858 : ((fun x : ℕ => x^10 % (4*10^8858+1))^[8858]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t8954 : ((fun x : ℕ => x^10 % (4*10^8954+1))^[8954]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t9722 : ((fun x : ℕ => x^10 % (4*10^9722+1))^[9722]) 16 ≠ 1 := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 6000000 in
private theorem t9974 : ((fun x : ℕ => x^10 % (4*10^9974+1))^[9974]) 16 ≠ 1 := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in
theorem finite_result (n : ℕ) (h4 : 4 ≤ n) (hr : n%12 = 2)
    (hp : (4*10^n+1).Prime) (hq : ((4*10^n-13)/9).Prime) : 10010 ≤ n := by
  by_contra! h
  have hlist := small_sieve h4 hr h hp hq
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hlist
  rcases hlist with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact t242 (right_test 242 hq (by decide))
  · exact t278 (left_test 278 hp (by decide))
  · exact t362 (left_test 362 hp (by decide))
  · exact t650 (left_test 650 hp (by decide))
  · exact t794 (left_test 794 hp (by decide))
  · exact t890 (left_test 890 hp (by decide))
  · exact t1130 (left_test 1130 hp (by decide))
  · exact t1442 (left_test 1442 hp (by decide))
  · exact t1742 (left_test 1742 hp (by decide))
  · exact t1838 (left_test 1838 hp (by decide))
  · exact t1922 (left_test 1922 hp (by decide))
  · exact t2114 (left_test 2114 hp (by decide))
  · exact t2630 (left_test 2630 hp (by decide))
  · exact t2714 (left_test 2714 hp (by decide))
  · exact t2822 (left_test 2822 hp (by decide))
  · exact t2954 (left_test 2954 hp (by decide))
  · exact t3050 (left_test 3050 hp (by decide))
  · exact t3170 (left_test 3170 hp (by decide))
  · exact t3302 (left_test 3302 hp (by decide))
  · exact t3878 (left_test 3878 hp (by decide))
  · exact t3914 (left_test 3914 hp (by decide))
  · exact t4142 (left_test 4142 hp (by decide))
  · exact t4274 (left_test 4274 hp (by decide))
  · exact t4490 (left_test 4490 hp (by decide))
  · exact t4718 (left_test 4718 hp (by decide))
  · exact t4982 (left_test 4982 hp (by decide))
  · exact t5030 (left_test 5030 hp (by decide))
  · exact t5138 (left_test 5138 hp (by decide))
  · exact t5162 (left_test 5162 hp (by decide))
  · exact t5174 (left_test 5174 hp (by decide))
  · exact t5354 (left_test 5354 hp (by decide))
  · exact t6014 (left_test 6014 hp (by decide))
  · exact t6434 (left_test 6434 hp (by decide))
  · exact t6482 (left_test 6482 hp (by decide))
  · exact t6518 (left_test 6518 hp (by decide))
  · exact t6878 (left_test 6878 hp (by decide))
  · exact t6950 (left_test 6950 hp (by decide))
  · exact t7070 (left_test 7070 hp (by decide))
  · exact t7538 (left_test 7538 hp (by decide))
  · exact t7622 (left_test 7622 hp (by decide))
  · exact t7862 (left_test 7862 hp (by decide))
  · exact t8450 (left_test 8450 hp (by decide))
  · exact t8462 (left_test 8462 hp (by decide))
  · exact t8558 (left_test 8558 hp (by decide))
  · exact t8594 (left_test 8594 hp (by decide))
  · exact t8858 (left_test 8858 hp (by decide))
  · exact t8954 (left_test 8954 hp (by decide))
  · exact t9722 (left_test 9722 hp (by decide))
  · exact t9974 (left_test 9974 hp (by decide))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2c15a6e8d4d6d721825a886cfe289d7eba71a773/proofs/oeis-a380902.lean#L32-L66 (via LTS Wiki)
theorem prime_of_order_certificate (n F : ℕ) (a : ZMod n)
    (hn : 2 ≤ n) (hF : n < F ^ 2) (ha : a ^ F = 1)
    (hd : ∀ q : ℕ, q.Prime → q ∣ F → IsUnit (a ^ (F / q) - 1)) : n.Prime := by
  have hFpos : 0 < F := by
    by_contra h
    have h0 : F = 0 := Nat.eq_zero_of_not_pos h
    simp [h0] at hF
  have hFsqrt : Nat.sqrt n < F := Nat.sqrt_lt'.mpr hF
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨hn, ?_⟩
  intro m hm hms hmn
  have hmpos : 0 < m := by omega
  let : NeZero m := ⟨Nat.ne_of_gt hmpos⟩
  let : Fact (1 < m) := ⟨hm⟩
  let φ : ZMod n →+* ZMod m := ZMod.castHom hmn (ZMod m)
  let b : ZMod m := φ a
  have hb : b ^ F = 1 := by
    simpa only [b, map_pow, map_one] using congrArg φ ha
  have hbd : ∀ q : ℕ, q.Prime → q ∣ F → b ^ (F / q) ≠ 1 := by
    intro q hq hqF heq
    have hu := (hd q hq hqF).map φ
    have hu' : IsUnit (b ^ (F / q) - 1) := by
      simpa only [b, map_sub, map_pow, map_one] using hu
    exact hu'.ne_zero (sub_eq_zero.mpr heq)
  have hord : orderOf b = F :=
    orderOf_eq_of_pow_and_pow_div_prime hFpos hb hbd
  let u : (ZMod m)ˣ := Units.mkOfMulEqOne b (b ^ (F - 1)) (by
    rw [← pow_succ', Nat.sub_add_cancel hFpos]
    exact hb)
  have hbound : F ≤ Fintype.card (ZMod m)ˣ := calc
    F = orderOf b := hord.symm
    _ = orderOf u := orderOf_injective (Units.coeHom _) Units.val_injective u
    _ ≤ Fintype.card (ZMod m)ˣ := orderOf_le_card_univ
  have hcard := Nat.card_units_zmod_lt_sub_one (show 1 < m by omega)
  omega

private theorem five_large (n : ℕ) (hn : 2 ≤ n) : 4*10^n+1 < (5^n)^2 := by
  induction n, hn using Nat.le_induction with
  | base => decide
  | succ k hk ih =>
    rw [pow_succ 10, pow_succ 5, mul_pow]
    omega

/-- A one-base, one-prime-factor test. Only the full 5-power part
of P−1 is needed, even for the sufficient direction. -/
theorem criterion (n : ℕ) (hn : 2 ≤ n) :
    (4*10^n+1).Prime ↔ ∃ z : ZMod (4*10^n+1),
      z^(5^n) = 1 ∧ IsUnit (z^(5^n/5)-1) := by
  let P := 4*10^n+1
  have hp0 : 1 < P := by
    dsimp [P]
    have : 0 < (10:ℕ)^n := by positivity
    omega
  have hdiv : 5^n ∣ P-1 := by
    dsimp [P]
    rw [show (10:ℕ)=2*5 from rfl, mul_pow]
    exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  constructor
  · intro hp
    let : Fact P.Prime := ⟨hp⟩
    obtain ⟨u,hu⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := (ZMod P)ˣ)
    have hcard : Nat.card (ZMod P)ˣ = P-1 := by
      rw [Nat.card_eq_fintype_card,ZMod.card_units_eq_totient,Nat.totient_prime hp]
    have horder : orderOf (u : ZMod P) = P-1 := by
      exact (orderOf_injective (Units.coeHom _) Units.val_injective u).trans (hu.trans hcard)
    let z := (u : ZMod P)^((P-1)/(5^n))
    have hz : orderOf z = 5^n := by
      have ht := orderOf_pow_orderOf_div (x := (u : ZMod P)) (n := 5^n) (by omega)
        (by rwa [horder])
      rwa [horder] at ht
    refine ⟨z,orderOf_dvd_iff_pow_eq_one.mp (dvd_of_eq hz),?_⟩
    change IsUnit (z^(5^n/5)-1)
    apply isUnit_iff_ne_zero.mpr
    intro he
    have hd := orderOf_dvd_iff_pow_eq_one.mpr (sub_eq_zero.mp he)
    rw [hz] at hd
    have h5 : 5 ≤ 5^n := Nat.le_self_pow (by omega : n ≠ 0) 5
    have := Nat.le_of_dvd (by omega) hd
    omega
  · rintro ⟨z,hz,hu⟩
    apply prime_of_order_certificate _ _ z (by omega) (five_large n hn) hz
    intro r hr hr5
    have he := (Nat.prime_dvd_prime_iff_eq hr (by decide : Nat.Prime 5)).mp (hr.dvd_of_dvd_pow hr5)
    rwa [he]

/-- At the specific base 16^2^n, a prime P either admits this certificate
or the order has smaller 5-part. -/
theorem fixed_base (n : ℕ) (hn : 1 ≤ n) (hp : (4*10^n+1).Prime) :
    let z := (16 : ZMod (4*10^n+1))^(2^n)
    z^(5^n) = 1 ∧ (IsUnit (z^(5^n/5)-1) ∨ z^(5^n/5) = 1) := by
  let P := 4*10^n+1
  let : Fact P.Prime := ⟨hp⟩
  let z := (16 : ZMod P)^(2^n)
  have he : z^(5^n) = 1 := by
    have h := (iterate_ten P n).symm
    rw [left_test n hp hn] at h
    have hf := (ZMod.natCast_eq_natCast_iff _ _ _).mpr h
    push_cast at hf
    dsimp [z]
    rw [← pow_mul, ← mul_pow, show (2:ℕ)*5=10 from rfl, show (16:ZMod P)=(2:ZMod P)^4 by norm_num,
        ← pow_mul]
    exact hf
  refine ⟨he,?_⟩
  change IsUnit (z^(5^n/5)-1) ∨ z^(5^n/5)=1
  rw [isUnit_iff_ne_zero, sub_ne_zero]
  exact ne_or_eq _ _

-- The period 34 also handles n=3182, 103958 and 1038890 from A056806.
theorem further (n : ℕ) (hn : 8 ≤ n) (hq : ((4*10^n-13)/9).Prime) :
    n%34 ≠ 20 ∧ n%17578 ≠ 5632 := by
  have hbig : 100000000 ≤ 10^n := Nat.pow_le_pow_right (by decide : 0 < 10) hn
  have ha := pmod n 34 (9*4013) (by decide +kernel)
  have hb := pmod n 17578 (9*17579) (by decide +kernel)
  generalize 10^n = T at ha hb hbig hq
  constructor
  · intro h
    rw [h,show 10^20%(9*4013) = 27091 by decide +kernel] at ha
    exact np hq (r:=4013) (by omega) (by decide) (by omega)
  · intro h
    rw [h,show 10^5632%(9*17579) = 39556 by decide +kernel] at hb
    exact np hq (r:=17579) (by omega) (by decide) (by omega)

/-- If the fixed base certifies P, exclude primality of Q. -/
def H1 : Prop :=
  ∀ n : ℕ,
    let P := 4*10^n+1
    let Q := (4*10^n-13)/9
    let F := 5^n
    let z := (16 : ZMod P)^(2^n)
    10010 ≤ n → n % 12 = 2 → n % 5 ≠ 1 → n % 13 ≠ 7 → n % 21 ≠ 2 →
    n % 22 ≠ 18 → n % 60 ≠ 46 → n % 44 ≠ 38 → n % 78 ≠ 74 → n % 98 ≠ 86 →
    n % 99 ≠ 54 → n % 34 ≠ 20 → n % 17578 ≠ 5632 →
    ((fun x : ℕ => x^10 % Q)^[n]) 16 = 2^22 →
    z^F = 1 → IsUnit (z^(F/5)-1) → ¬ Q.Prime

/-- If the fixed base loses a factor of 5 in its order and Q is prime,
exclude every possible alternative 5-power certificate for P. -/
def H2 : Prop :=
  ∀ n : ℕ,
    let P := 4*10^n+1
    let Q := (4*10^n-13)/9
    let F := 5^n
    let z := (16 : ZMod P)^(2^n)
    10010 ≤ n → n % 12 = 2 → n % 5 ≠ 1 → n % 13 ≠ 7 → n % 21 ≠ 2 →
    n % 22 ≠ 18 → n % 60 ≠ 46 → n % 44 ≠ 38 → n % 78 ≠ 74 → n % 98 ≠ 86 →
    n % 99 ≠ 54 → n % 34 ≠ 20 → n % 17578 ≠ 5632 →
    ((fun x : ℕ => x^10 % Q)^[n]) 16 = 2^22 →
    z^(F/5) = 1 → Q.Prime →
    ∀ w : ZMod P, w^F = 1 → ¬ IsUnit (w^(F/5)-1)

theorem main : H1 → H2 → OMA.R_oeis_a116020_R1_H1_R1.H2 := by
  intro full drop n hn hr h5 h13 h21 h22 h60 h44 h78 h98 h99 hpair
  obtain ⟨hp,hq⟩ := hpair
  have hlo := finite_result n hn hr hp hq
  obtain ⟨h34,h17578⟩ := further n (by omega) hq
  have ht := right_test n hq (by omega)
  obtain ⟨hf,hu|hz⟩ := fixed_base n (by omega) hp
  · exact full n hlo hr h5 h13 h21 h22 h60 h44 h78 h98 h99 h34 h17578 ht hf hu hq
  · obtain ⟨w,hw,hw'⟩ := (criterion n (by omega)).mp hp
    exact drop n hlo hr h5 h13 h21 h22 h60 h44 h78 h98 h99 h34 h17578 ht hz hq w hw hw'

end OMA.R_oeis_a116020_R1_H1_R1_H2_R1
