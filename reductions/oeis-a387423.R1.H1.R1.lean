import OMAReductions.R_oeis_a387423_R1

-- Reduction oeis-a387423.R1.H1.R1 of step oeis-a387423.R1.H1
-- Credit: @Falcury

namespace OMA.R_oeis_a387423_R1_H1_R1

/-!
Strip the largest prime power p^a, leaving an even m. Write s = σ(m),
K = 2^k and D = Km − s. A positive remainder r < K forces 0 < D and
Km < 2s, so K is the next dyadic above s/m. For a = 1 the possible
primes lie in a short interval. For a ≥ 2 even p and a are determined by
m alone: dividing Km by D recovers p and T, and the next power of p
above s/T recovers p^a. Neither exclusion is assumed for arbitrary n.
-/

open ArithmeticFunction Finset

private lemma next_power {b a x y : ℕ} (_hb : 1 < b) (ha : 1 ≤ a) (hy : 0 < y)
    (lo : x < b^a * y) (hi : b^a * y < b*x) :
    Nat.log b (x / y) + 1 = a := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show a ≠ 0 by omega)
  rw [pow_succ', mul_assoc] at hi
  have hh := Nat.lt_of_mul_lt_mul_left hi
  have eq : Nat.log b (x / y) = j :=
    Nat.log_eq_of_pow_le_of_lt_pow ((Nat.le_div_iff_mul_le hy).mpr hh.le)
      ((Nat.div_lt_iff_lt_mul hy).mpr lo)
  omega

private lemma split {p a m K s r g : ℕ} (hp : 2 ≤ p) (hm : 1 ≤ m) (_hK : 2 ≤ K)
    (hr : 0 < r) (hrK : r < K) (hg : 1 ≤ g)
    (geom : p^a + g = p*g + 1) (eq : (p^a+g)*s = K*(p^a*m)+r) :
    s < K*m ∧ K*m < 2*s := by
  have hpos : 0 < p^a := by positivity
  have glt : g < p^a := by nlinarith
  constructor
  · by_contra! h
    have := Nat.mul_le_mul_left (p^a+g) h
    nlinarith [Nat.mul_le_mul_left (K*m) hg, Nat.mul_le_mul_left K hm]
  · by_contra! h
    have := Nat.mul_le_mul_left (p^a) h
    nlinarith [Nat.mul_le_mul_right s glt.le]

private lemma recover {p a m K s r g D : ℕ} (hp : 2 ≤ p) (hm : 2 ≤ m)
    (ha : 2 ≤ a) (hr : 0 < r) (hrK : r < K) (hg : p+1 ≤ g)
    (geom : p^a + g = p*g + 1) (eq : (p^a+g)*s = K*(p^a*m)+r)
    (hd : s + D = K*m) (hdp : 0 < D) (hs : K ≤ s) :
    K*m / D = p ∧
    let T := K*m % D
    0 < T ∧ Nat.log p (s/T) + 1 = a ∧
    s < p^a*T ∧ p^a*T < s + (p-1)*K := by
  have e : g * (K*m) = g * (p*D) + D + r := by
    nlinarith only [eq, congrArg (fun z => g*z) hd,
      congrArg (fun z => p^a*z) hd, congrArg (fun z => z*D) geom]
  have lt : p*D < K*m := by
    by_contra! h
    have := Nat.mul_le_mul_left g h
    omega
  let T := K*m - p*D
  have et : K*m = p*D + T := by unfold T; omega
  have ht : 0 < T := by unfold T; omega
  have gt : g*T = D+r := by nlinarith only [e, congrArg (fun z => g*z) et]
  have td : T < D := by
    by_contra! h
    have pd : p*D ≤ r := by nlinarith [Nat.mul_le_mul hg h]
    have tk : T < K := by
      by_contra! z
      nlinarith [Nat.mul_le_mul hg z, Nat.le_mul_of_pos_left D (by omega : 0 < p)]
    nlinarith [Nat.mul_le_mul_left K hm]
  have quotient : K*m/D = p := by
    rw [et, mul_comm p D, Nat.mul_add_div hdp, Nat.div_eq_of_lt td, add_zero]
  have rem : K*m%D = T := by
    have := Nat.mod_add_div (K*m) D
    rw [quotient, mul_comm D] at this
    omega
  have power : p^a*T = s + (p-1)*r := by
    nlinarith only [hd, et, gt, congrArg (fun z => z*T) geom,
      congrArg (fun z => p*z) gt, congrArg (fun z => z*r) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  have lo : s < p^a*T := by rw [power]; exact Nat.lt_add_of_pos_right (Nat.mul_pos (by omega) hr)
  have hi : p^a*T < s + (p-1)*K := by
    rw [power]
    exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_left hrK (by omega)) _
  have top : p^a*T < p*s := by
    nlinarith [Nat.mul_le_mul_left (p-1) hs,
      congrArg (fun z => z*s) (Nat.sub_add_cancel (show 1 ≤ p by omega))]
  refine ⟨quotient, ?_⟩
  dsimp only
  rw [rem]
  exact ⟨ht, next_power (by omega) (by omega) ht lo top, lo, hi⟩

/-- The interval for a largest prime occurring once. -/
def H1 : Prop := ∀ m : ℕ, 2 ≤ m → Even m →
  let s := sigma 1 m
  let K := 2 ^ (Nat.log 2 (s / m) + 1)
  let D := K*m - s
  0 < D → ∀ p : ℕ, p.Prime → (∀ q ∈ m.primeFactors, q < p) →
    p*D < s → p*D + K ≤ s

/-- A single next-power test, with no free prime, exponent or remainder. -/
def H2 : Prop := ∀ m : ℕ, 2 ≤ m → Even m →
  let s := sigma 1 m
  let K := 2 ^ (Nat.log 2 (s / m) + 1)
  let D := K*m - s
  let p := K*m / D
  let T := K*m % D
  let a := Nat.log p (s/T) + 1
  0 < D → p.Prime → (∀ q ∈ m.primeFactors, q < p) → 0 < T → 2 ≤ a →
    s < p^a*T → s + (p-1)*K ≤ p^a*T

theorem main : H1 → H2 → OMA.R_oeis_a387423_R1.H1 := by
  intro single repeated n hn he k r hk hr eq
  by_cases rz : r = 0
  · exact ⟨k, by simpa [rz] using eq⟩
  exfalso
  have hn0 : n ≠ 0 := by omega
  have h2 : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, even_iff_two_dvd.mp he, hn0⟩
  let p := n.primeFactors.max' ⟨2,h2⟩
  have hmax : ∀ q ∈ n.primeFactors, q ≤ p := fun q hq => Finset.le_max' _ q hq
  have hpm : p ∈ n.primeFactors := Finset.max'_mem _ _
  obtain ⟨hp,hpn,_⟩ := Nat.mem_primeFactors.mp hpm
  let a := n.factorization p
  let m := n / p^a
  let K := 2^k
  let s := sigma 1 m
  let g := ∑ i ∈ range a, p^i
  have ha : 1 ≤ a := (hp.dvd_iff_one_le_factorization hn0).mp hpn
  have hm : 1 ≤ m := Nat.ordCompl_pos p hn0
  have cop : p.Coprime m := Nat.coprime_ordCompl hp hn0
  have fac : p^a * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have geom : p^a + g = p*g + 1 := geom_sum_succ'.symm.trans geom_sum_succ
  have hg : 1 ≤ g := by
    have := single_le_sum (f := fun i => p^i) (fun _ _ => Nat.zero_le _)
      (mem_range.mpr (show 0 < a by omega))
    simpa [g] using this
  have hK : 2 ≤ K := Nat.le_self_pow (by omega) _
  have E : (p^a+g)*s = K*(p^a*m)+r := by
    rw [← fac, isMultiplicative_sigma.map_mul_of_coprime (cop.pow_left a),
      sigma_one_apply_prime_pow hp, geom_sum_succ'] at eq
    exact eq
  obtain ⟨low,high⟩ := split hp.two_le hm hK (Nat.pos_of_ne_zero rz) hr hg geom E
  have hm2 : 2 ≤ m := by
    by_contra! h
    have hs : s = 1 := by simp [s, show m = 1 by omega]
    rw [show m = 1 by omega, mul_one] at high
    omega
  have larger : ∀ q ∈ m.primeFactors, q < p := by
    intro q hq
    obtain ⟨prime,dvd,_⟩ := Nat.mem_primeFactors.mp hq
    have dm : m ∣ n := ⟨p^a, by rw [mul_comm,fac]⟩
    refine lt_of_le_of_ne (hmax q (Nat.mem_primeFactors.mpr ⟨prime,dvd.trans dm,hn0⟩)) ?_
    rintro rfl
    exact (hp.coprime_iff_not_dvd.mp cop) dvd
  have oddp : p ≠ 2 := by
    obtain ⟨q,hq,dvd⟩ := Nat.exists_prime_and_dvd (show m ≠ 1 by omega)
    have := larger q (Nat.mem_primeFactors.mpr ⟨hq,dvd,by omega⟩)
    have := hq.two_le
    omega
  have em : Even m := by
    rw [← fac, Nat.even_mul] at he
    exact he.resolve_left (by simp [Nat.even_pow, hp.even_iff, oddp])
  have logk : Nat.log 2 (s/m) + 1 = k :=
    next_power (by decide) hk hm low high
  let D := K*m - s
  have hd : s+D = K*m := by unfold D; omega
  have dpos : 0 < D := by unfold D; omega
  by_cases one : a = 1
  · have gg : g = 1 := by simp [g, one]
    rw [one, pow_one, gg] at E
    have identity : s = p*D+r := by nlinarith only [E, congrArg (fun z => p*z) hd]
    have rule := single m hm2 em
    dsimp only at rule
    rw [show Nat.log 2 (sigma 1 m / m) + 1 = k from logk] at rule
    have := rule dpos p hp larger (by change p*D < s; omega)
    change p*D + K ≤ s at this
    change r < K at hr
    omega
  have ha2 : 2 ≤ a := by omega
  have hg2 : p+1 ≤ g := by
    have hsub : range 2 ⊆ range a := range_mono ha2
    have := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => p^i) hsub
      (fun i _ _ => Nat.zero_le _)
    simpa [g, sum_range_succ, add_comm] using this
  have hs : K ≤ s := by nlinarith [Nat.mul_le_mul_left K hm2]
  obtain ⟨quot, ht, logarithm, lo, hi⟩ :=
    recover hp.two_le hm2 ha2 (Nat.pos_of_ne_zero rz) hr hg2 geom E hd dpos hs
  have rule := repeated m hm2 em
  dsimp only at rule
  rw [show Nat.log 2 (sigma 1 m / m) + 1 = k from logk] at rule
  change 0 < D → (K*m/D).Prime → (∀ q ∈ m.primeFactors, q < K*m/D) →
    0 < K*m%D → 2 ≤ Nat.log (K*m/D) (s/(K*m%D)) + 1 → _ at rule
  change Nat.log p (s/(K*m%D)) + 1 = a at logarithm
  rw [quot, logarithm] at rule
  exact hi.not_ge (rule dpos hp larger ht ha2 lo)

end OMA.R_oeis_a387423_R1_H1_R1
