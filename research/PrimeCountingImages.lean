import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Prime values of `n + π(n)`

Golomb's sales tax theorem identifies the missed values as `p_j + j - 1`, with
one-based prime indices. For a missed prime the index must be odd. This bounds
the number of exceptions up to every cutoff and gives arbitrarily large
instances of the `k = 1` case of Zhi-Wei Sun's OEIS A237712 conjecture.
A local count and Chebyshev's estimates also give a witness in every sufficiently
large interval `(N,16N]`. The analytic estimate uses Mathlib’s formalized Chebyshev bounds.

S. W. Golomb, The Sales Tax Theorem, Mathematics Magazine 49 (1976), 187–189.
-/
namespace PrimeCountingImages

open Finset

def value (n : ℕ) := n + n.primeCounting

def represented (p : ℕ) : Prop := ∃ n, value n = p

private theorem missed {p : ℕ} (hm : ¬ represented p) :
    ∃ q, q.Prime ∧ p = q + q.primeCounting' := by
  have hex : ∃ t, p < value t := ⟨p+1, by unfold value; omega⟩
  let t := Nat.find hex
  have high : p < value t := Nat.find_spec hex
  have ht : t ≠ 0 := by intro he; simp [he, value] at high
  obtain ⟨r, hr⟩ := Nat.exists_eq_succ_of_ne_zero ht
  have low : value r < p := by
    have hl : ¬ p < value r := Nat.find_min hex (show r < t by omega)
    have he : value r ≠ p := fun h => hm ⟨r,h⟩
    omega
  rw [hr] at high
  have hs : (r+1).primeCounting = r.primeCounting + (if (r+1).Prime then 1 else 0) :=
    Nat.count_succ Nat.Prime (r+1)
  change p < (r+1) + (r+1).primeCounting at high
  change r + r.primeCounting < p at low
  by_cases hp : (r+1).Prime
  · rw [if_pos hp] at hs
    exact ⟨r+1, hp, by change p = (r+1) + r.primeCounting; omega⟩
  · rw [if_neg hp] at hs
    omega

private theorem missed_prime_index {p X : ℕ} (hp : p.Prime) (hle : p ≤ X) (hm : ¬ represented p) :
    ∃ i < (X.primeCounting+1)/2, Nat.nth Nat.Prime (2*i) + 2*i = p := by
  obtain ⟨q,hq,he⟩ := missed hm
  let j := q.primeCounting'
  have he' : p = q+j := he
  have heven : j % 2 = 0 := by
    rcases hq.eq_two_or_odd with hq2 | hqo
    · have hzero := Nat.primeCounting'_eq_zero_iff.mpr (show q ≤ 2 by omega)
      change q.primeCounting' % 2 = 0
      simp [hzero]
    · have hqmin := hq.two_le
      rcases hp.eq_two_or_odd with h2 | ho <;> omega
  have hcount : q.primeCounting = j+1 := by
    change Nat.count Nat.Prime (q+1) = Nat.count Nat.Prime q + 1
    rw [Nat.count_succ, if_pos hq]
  have hbound := Nat.monotone_primeCounting (show q ≤ X by omega)
  have htw : 2*(j/2) = j := by omega
  refine ⟨j/2, by omega, ?_⟩
  rw [htw]
  have hn : Nat.nth Nat.Prime j = q := Nat.nth_count hq
  rw [hn, ← he']

noncomputable def representedPrimes (X : ℕ) : Finset ℕ := by
  classical exact X.primesLE.filter represented

theorem represented_lower_bound (X : ℕ) : X.primeCounting / 2 ≤ (representedPrimes X).card := by
  classical
  let bad := X.primesLE.filter (fun p => ¬ represented p)
  let indices := Finset.range ((X.primeCounting+1)/2)
  let skip := fun i => Nat.nth Nat.Prime (2*i) + 2*i
  have incl : bad ⊆ indices.image skip := by
    intro p hp
    obtain ⟨hmem,hm⟩ := Finset.mem_filter.mp hp
    obtain ⟨hle,hp'⟩ := Nat.mem_primesLE.mp hmem
    obtain ⟨i,hi,he⟩ := missed_prime_index hp' hle hm
    exact Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi,he⟩
  have hc : bad.card ≤ (X.primeCounting+1)/2 := calc
    bad.card ≤ (indices.image skip).card := Finset.card_le_card incl
    _ ≤ indices.card := Finset.card_image_le
    _ = _ := Finset.card_range _
  have hh : (representedPrimes X).card + bad.card = X.primeCounting := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    exact Finset.card_filter_add_card_filter_not _
  omega

theorem arbitrarily_large_single_witness (N : ℕ) : ∃ n, N < n ∧ (n + n.primeCounting).Prime := by
  classical
  by_contra absent
  obtain ⟨X,hX⟩ := Nat.surjective_primeCounting (2*(N+2))
  have bound := represented_lower_bound X
  have incl : representedPrimes X ⊆ (Finset.range (N+1)).image value := by
    intro p hp
    obtain ⟨hmem,n,hn⟩ := Finset.mem_filter.mp hp
    have hprime := Nat.prime_of_mem_primesLE hmem
    have hn' : n ≤ N := by
      by_contra! hgt
      rw [← hn] at hprime
      exact absent ⟨n,hgt,hprime⟩
    exact Finset.mem_image.mpr ⟨n,Finset.mem_range.mpr (by omega),hn⟩
  have hc := (Finset.card_le_card incl).trans Finset.card_image_le
  rw [Finset.card_range] at hc
  omega

/-- Number of successful inputs `n ≤ X` for the witness `k = 1`. -/
def goodCount (X : ℕ) := Nat.count (fun n => (value n).Prime) (X+1)

private theorem pi_succ (n : ℕ) :
    (n+1).primeCounting = n.primeCounting + if (n+1).Prime then 1 else 0 :=
  Nat.count_succ Nat.Prime (n+1)

private theorem interval_step (n : ℕ) :
    (value (n+1)).primeCounting + goodCount n + (n.primeCounting+1)/2 ≤
    (value n).primeCounting + goodCount (n+1) + ((n+1).primeCounting+1)/2 := by
  have hg : goodCount (n+1) = goodCount n + if (value (n+1)).Prime then 1 else 0 :=
    Nat.count_succ _ (n+1)
  have hpi := pi_succ n
  by_cases hn : (n+1).Prime
  · rw [if_pos hn] at hpi
    have hv : value (n+1) = value n + 2 := by unfold value; omega
    have ha := pi_succ (value n)
    have hb := pi_succ (value n+1)
    have hskip : (value n+1).Prime → n.primeCounting % 2 = 0 := by
      intro hp
      rcases hn.eq_two_or_odd with h2 | ho
      · have : n = 1 := by omega
        simp [this]
      · have hmin := hn.two_le
        rcases hp.eq_two_or_odd with he | ho'
        · change n+n.primeCounting+1 = 2 at he
          omega
        · change (n+n.primeCounting+1)%2 = 1 at ho'
          omega
    rw [hv] at hg ⊢
    change (value n+2).primeCounting = (value n+1).primeCounting + (if (value n+2).Prime then 1 else 0) at hb
    rw [hg, hpi, hb, ha]
    by_cases h : (value n+1).Prime
    · have hpar := hskip h
      rw [if_pos h]
      omega
    · rw [if_neg h]
      omega
  · rw [if_neg hn, Nat.add_zero] at hpi
    have hv : value (n+1) = value n+1 := by unfold value; omega
    rw [hv] at hg ⊢
    have ha := pi_succ (value n)
    omega

/-- On every input interval `(a,b]`, at most the indicated number of prime outputs can
be lost at jumps. The count on the right is explicit in the endpoint prime counts. -/
theorem interval_lower_bound {a b : ℕ} (hab : a ≤ b) :
    (value b).primeCounting + goodCount a + (a.primeCounting+1)/2 ≤
    (value a).primeCounting + goodCount b + (b.primeCounting+1)/2 := by
  induction b, hab using Nat.le_induction with
  | base => exact le_rfl
  | succ b _ ih => have h := interval_step b; omega

/-- A surplus of primes in the output interval forces an actual input there. -/
theorem interval_witness {a b : ℕ} (hab : a ≤ b)
    (h : (value a).primeCounting + (b.primeCounting+1)/2 <
      (value b).primeCounting + (a.primeCounting+1)/2) :
    ∃ n, a < n ∧ n ≤ b ∧ (value n).Prime := by
  by_contra absent
  have hc : goodCount b = goodCount a := by
    clear h
    induction b, hab using Nat.le_induction with
    | base => rfl
    | succ b hab ih =>
      have hn : ¬ (value (b+1)).Prime := fun hp => absent ⟨b+1, by omega, le_rfl, hp⟩
      have hr : goodCount b = goodCount a := ih (fun ⟨n,hna,hnb,hp⟩ => absent ⟨n,hna,by omega,hp⟩)
      change Nat.count _ ((b+1)+1) = _
      rw [Nat.count_succ, if_neg hn, Nat.add_zero]
      exact hr
  have hi := interval_lower_bound hab
  omega

open Filter Real

private theorem eventually_pi_dilate : ∀ᶠ n : ℕ in atTop,
    2*(2*n).primeCounting+1 < (16*n).primeCounting := by
  have h4 : log (4:ℝ) = 2*log 2 := by rw [show (4:ℝ) = 2^2 by norm_num, log_pow]; norm_num
  have eps : 0 < (3:ℝ)/2-log 4 := by rw [h4]; linarith [log_two_lt_d9]
  have typ : Tendsto (fun n : ℕ => ((2*n : ℕ) : ℝ)) atTop atTop := by
    apply tendsto_natCast_atTop_atTop.comp
    apply Filter.tendsto_atTop.2
    intro b
    filter_upwards [eventually_ge_atTop b] with n hn
    omega
  filter_upwards [typ.eventually (Chebyshev.eventually_primeCounting_le eps),
    eventually_ge_atTop (2048:ℕ)] with n upper hn
  change ((⌊((2*n:ℕ):ℝ)⌋₊).primeCounting:ℝ) ≤ _ at upper
  rw [Nat.floor_natCast] at upper
  push_cast at upper
  have hnR : (2048:ℝ) ≤ n := by exact_mod_cast hn
  have pos : 0 < (n:ℝ) := by linarith
  have h2 : 0 < log (2*(n:ℝ)) := log_pos (by linarith)
  have h16 : 0 < log (16*(n:ℝ)) := log_pos (by linarith)
  have h12 := log_le_log (by positivity : 0 < (2:ℝ)^12) (show (2:ℝ)^12 ≤ 2*n by norm_num; linarith)
  rw [log_pow] at h12
  have hh : log (16*(n:ℝ)) ≤ 5/4*log (2*n) := by
    rw [show (16:ℝ)*n = 2^3*(2*n) by ring, log_mul (by positivity) (by positivity), log_pow]
    push_cast at *
    linarith
  have hsmall : log (2*(n:ℝ)) < n := by
    rw [log_mul (by norm_num) (ne_of_gt pos)]
    linarith [log_le_sub_one_of_pos pos, log_two_lt_d9]
  have hsq : 16*(n:ℝ)+1 ≤ (n:ℝ)^2 := by nlinarith [mul_nonneg (show 0 ≤ (n:ℝ)-17 by linarith) pos.le]
  have hsub := log_le_log (by positivity) hsq
  rw [log_pow] at hsub
  have hl := Chebyshev.pi_ge (16*n)
  push_cast at hl
  have lower := (div_le_iff₀ h16).mp hl
  have upper' := (le_div_iff₀ h2).mp upper
  have lo : 9*(n:ℝ) < ((16*n).primeCounting : ℝ) * log (16*n) := by
    have hl2 : (11:ℝ)/16 < log 2 := by linarith [log_two_gt_d9]
    have m : 11*(n:ℝ) < 16*n*log 2 := calc
      11*(n:ℝ) = 16*((11/16)*n) := by ring
      _ < 16*(log 2*n) := mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_right hl2 pos) (by norm_num)
      _ = _ := by ring
    have hs2 : log (16*(n:ℝ)+1) ≤ 2*n := calc
      _ ≤ 2*log n := by exact_mod_cast hsub
      _ ≤ _ := by linarith [log_le_sub_one_of_pos pos]
    linarith only [m,hs2,lower]
  have up : (2*((2*n).primeCounting:ℝ)+1) * log (2*n) < 7*n := by nlinarith only [upper',hsmall]
  by_contra! hbad
  have hbad' : ((16*n).primeCounting : ℝ) ≤ 2*((2*n).primeCounting : ℝ)+1 := by exact_mod_cast hbad
  have hc := mul_le_mul hbad' hh h16.le (by positivity)
  nlinarith only [lo,up,hc,pos]

/-- Every sufficiently large multiplicative interval `(N,16N]` contains an input for
which the single witness `k = 1` works. -/
theorem eventually_witness_in_interval : ∀ᶠ N : ℕ in atTop,
    ∃ n, N < n ∧ n ≤ 16*N ∧ (n+n.primeCounting).Prime := by
  filter_upwards [eventually_pi_dilate] with N hN
  have bound (x : ℕ) : x.primeCounting ≤ x := by
    induction x with
    | zero => simp
    | succ x ih => rw [pi_succ]; split <;> omega
  have ha := Nat.monotone_primeCounting (show value N ≤ 2*N by unfold value; have := bound N; omega)
  have hb := Nat.monotone_primeCounting (show 16*N ≤ value (16*N) by unfold value; omega)
  exact interval_witness (by omega : N ≤ 16*N) (by omega)

end PrimeCountingImages
