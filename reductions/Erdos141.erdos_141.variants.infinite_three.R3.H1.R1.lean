import OMAReductions.R_Erdos141_erdos_141_variants_infinite_three_R3

/-!
# A second-moment sieve for very narrow three-term prime progressions

At scale X = R³, sieve each of the three entries by the primes up to R.
The number of divisors between R+1 and the square root is then zero
or one, even for squares. A quadratic minorant turns counts with one
and two marked divisors into a lower bound with no marked divisor.
The hypotheses are estimates on the sifted set, still open.
-/

-- Credit: @Falcury
namespace OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R1

open Finset

/-- In a sifted number up to the cube, the complementary factor of a
nontrivial divisor is prime. -/
lemma cofactor {n R d q : ℕ} (hR : 1 ≤ R) (hn : n ≤ R^3)
    (hs : R < n.minFac) (hd : R < d) (hq : R < q) (e : n = d*q) :
    q.Prime := by
  by_contra np
  have pm := Nat.minFac_prime (show q ≠ 1 by omega)
  have he : q.minFac ∣ n := by
    rw [e]
    exact dvd_mul_of_dvd_right (Nat.minFac_dvd q) d
  have hp := hs.trans_le (Nat.minFac_le_of_dvd pm.two_le he)
  have sq := Nat.minFac_sq_le_self (by omega : 0 < q) np
  have gt : R^3 < n := by
    rw [e, pow_succ, mul_comm (R^2)]
    exact Nat.mul_lt_mul_of_lt_of_lt hd ((Nat.pow_lt_pow_left hp (by decide : 2 ≠ 0)).trans_le sq)
  omega

lemma divisor_count {n R : ℕ} (hR : 1 ≤ R) (hn : R < n) (hu : n ≤ R^3)
    (hs : R < n.minFac) :
    ((Icc (R+1) n.sqrt).filter fun d => d ∣ n).card =
      if n.Prime then 0 else 1 := by
  have point (d : ℕ) (hd : d ∈ (Icc (R+1) n.sqrt).filter fun a => a ∣ n) :
      d = n.minFac ∧ ¬ n.Prime := by
    obtain ⟨hl,hdv⟩ := mem_filter.mp hd
    obtain ⟨lo,hi⟩ := mem_Icc.mp hl
    obtain ⟨q,e⟩ := hdv
    have mul := Nat.le_sqrt.mp hi
    rw [e] at mul
    have dq : d ≤ q := le_of_mul_le_mul_left mul (by omega : 0 < d)
    have pq := cofactor hR hu hs lo (lo.trans dq) e
    have pd := cofactor hR hu hs (lo.trans dq) lo (e.trans (Nat.mul_comm _ _))
    have pp := Nat.minFac_prime (show n ≠ 1 by omega)
    have div : n.minFac ∣ d*q := e ▸ Nat.minFac_dvd n
    have dl := Nat.minFac_le_of_dvd pd.two_le (show d ∣ n by rw [e]; exact dvd_mul_right _ _)
    have eq : d = n.minFac := by
      rcases pp.dvd_mul.mp div with h|h
      · exact ((Nat.dvd_prime pd).mp h |>.resolve_left pp.ne_one).symm
      · have := (Nat.dvd_prime pq).mp h |>.resolve_left pp.ne_one
        omega
    refine ⟨eq,fun pn => ?_⟩
    have := (Nat.dvd_prime pn).mp (show d ∣ n by rw [e]; exact dvd_mul_right _ _)
    have lt : d < n := by
      rw [e]
      simpa only [mul_one] using Nat.mul_lt_mul_of_pos_left pq.one_lt (by omega : 0 < d)
    omega
  split_ifs with pn
  · apply card_eq_zero.mpr
    exact eq_empty_iff_forall_notMem.mpr fun d hd => (point d hd).2 pn
  · apply card_eq_one.mpr
    refine ⟨n.minFac,?_⟩
    ext d
    rw [mem_singleton]
    refine ⟨fun hd => (point d hd).1,?_⟩
    rintro rfl
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hs,Nat.le_sqrt.mpr (by
      simpa only [sq] using Nat.minFac_sq_le_self (by omega : 0 < n) pn)⟩,
      Nat.minFac_dvd _⟩

/-- The factor 24 comes from minimizing a quadratic on [0,5/4].
No independence assumption is needed in this finite inequality. -/
lemma quadratic (S M P G : ℕ) (h1 : 4*M ≤ 5*S)
    (h2 : 4*M^2 ≤ 12*S*P + S^2) (h3 : 3*S + 2*P ≤ 3*G + 3*M) :
    S ≤ 24*G := by
  by_cases zero : S = 0
  · omega
  have prod : 0 ≤ (5*(S:ℤ)-4*M)*(13*S-4*M) := by
    exact mul_nonneg (by omega) (by omega)
  have he : S*S ≤ 24*G*S := by
    have e1 : (4:ℤ)*M^2 ≤ 12*S*P+S^2 := by exact_mod_cast h2
    have e2 : (3:ℤ)*S+2*P ≤ 3*G+3*M := by exact_mod_cast h3
    have ee : (S:ℤ)*S ≤ 24*G*S := by
      linarith only [prod,e1,mul_le_mul_of_nonneg_right e2 (Int.natCast_nonneg S)]
    exact_mod_cast ee
  exact le_of_mul_le_mul_right he (by omega : 0 < S)

/-- Count the surviving unmarked rows with the polynomial
(k-1)(k-3)/3, nonpositive at k = 1,2,3. -/
lemma survivors {α : Type} (s : Finset α) (k : α → ℕ)
    (bound : ∀ a ∈ s, k a ≤ 3)
    (h1 : 4*(∑ a ∈ s, k a) ≤ 5*s.card)
    (h2 : 4*(∑ a ∈ s, k a)^2 ≤
      12*s.card*(∑ a ∈ s, (k a).choose 2) + s.card^2) :
    s.card ≤ 24*(s.filter fun a => k a = 0).card := by
  apply quadratic _ _ _ _ h1 h2
  have point (a : α) (ha : a ∈ s) :
      3 * 1 + 2 * (k a).choose 2 ≤ 3 * (if k a = 0 then 1 else 0) + 3 * k a := by
    generalize h : k a = i
    have : i ≤ 3 := h ▸ bound a ha
    interval_cases i <;> decide
  have t := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,← mul_sum,
    ← sum_filter] at t
  simpa only [sum_const,smul_eq_mul,mul_one] using t

/-- Embed the unmarked pairs (j,n) in the original rectangle by
(j,n) ↦ (6j,n). -/
lemma embed (R m N : ℕ) (hR : 1 ≤ R) (hN : N ≤ R) :
    let S := ((Icc 1 m) ×ˢ (Icc (R+1) (R^3-12*m))).filter fun a =>
      R < a.2.minFac ∧ R < (a.2+6*a.1).minFac ∧ R < (a.2+12*a.1).minFac
    let D := fun n : ℕ => ((Icc (R+1) n.sqrt).filter fun d => d ∣ n).card
    let k := fun a : ℕ × ℕ => D a.2 + D (a.2+6*a.1) + D (a.2+12*a.1)
    (∀ a ∈ S, k a ≤ 3) ∧
    (S.filter fun a => k a = 0).card ≤
      ∑ d ∈ Icc 1 (6*m), ((Icc N (R^3)).filter fun n =>
        n.Prime ∧ (n+d).Prime ∧ (n+2*d).Prime).card := by
  intro S D k
  have info (a : ℕ × ℕ) (ha : a ∈ S) :
      1 ≤ 6*a.1 ∧ 6*a.1 ≤ 6*m ∧ N ≤ a.2 ∧ a.2 ≤ R^3 ∧
      k a ≤ 3 ∧ (k a = 0 → a.2.Prime ∧ (a.2+6*a.1).Prime ∧ (a.2+2*(6*a.1)).Prime) := by
    obtain ⟨hm,h0,h1,h2⟩ := mem_filter.mp ha
    obtain ⟨hj,hn⟩ := mem_product.mp hm
    rw [mem_Icc] at hj hn
    have d0 := divisor_count hR (n := a.2) (by omega) (by omega) h0
    have d1 := divisor_count hR (n := a.2+6*a.1) (by omega) (by omega) h1
    have d2 := divisor_count hR (n := a.2+12*a.1) (by omega) (by omega) h2
    refine ⟨by omega,by omega,by omega,by omega,?_⟩
    change (D a.2 + D (a.2+6*a.1) + D (a.2+12*a.1) ≤ 3) ∧
      (D a.2 + D (a.2+6*a.1) + D (a.2+12*a.1) = 0 → _)
    change D _ = _ at d0 d1 d2
    rw [d0,d1,d2,← mul_assoc]
    norm_num only [Nat.reduceMul]
    split_ifs <;> simp [*]
  refine ⟨fun a ha => (info a ha).2.2.2.2.1,?_⟩
  let T := ((Icc 1 (6*m)) ×ˢ (Icc N (R^3))).filter fun b =>
    b.2.Prime ∧ (b.2+b.1).Prime ∧ (b.2+2*b.1).Prime
  have size : T.card = ∑ d ∈ Icc 1 (6*m), ((Icc N (R^3)).filter fun n =>
      n.Prime ∧ (n+d).Prime ∧ (n+2*d).Prime).card := by
    unfold T
    simp only [card_filter, sum_product]
  rw [← size]
  apply card_le_card_of_injOn (fun a : ℕ × ℕ => (6*a.1,a.2))
  · intro a ha
    obtain ⟨ha,hk⟩ := mem_filter.mp ha
    obtain ⟨l,u,v,w,_,z⟩ := info a ha
    exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨l,u⟩,mem_Icc.mpr ⟨v,w⟩⟩,z hk⟩
  · intro a _ b _ hab
    simp only [Prod.mk.injEq] at hab
    exact Prod.ext (by omega) hab.2

lemma scale (C : ℝ) (m R A : ℕ) (hm0 : 0 < m) (hr : 1 ≤ R)
    (hc : 864*C < (m:ℝ)) (hR : R = 2^(m^2))
    (hn : R^3 ≤ m^5*(24*A)) :
    C * ((R^3:ℕ):ℝ) * ((6*m:ℕ):ℝ)^2 < (Real.log ((R^3:ℕ):ℝ))^4 * (A:ℝ) := by
  have ht : ((R^3:ℕ):ℝ) ≤ (m:ℝ)^5*(24*(A:ℝ)) := by exact_mod_cast hn
  have hl : (m:ℝ)^2 ≤ Real.log ((R^3 : ℕ) : ℝ) := by
    rw [hR]
    push_cast
    rw [Real.log_pow,Real.log_pow]
    push_cast
    nlinarith [mul_le_mul_of_nonneg_left (le_of_lt Real.log_two_gt_d9) (sq_nonneg (m:ℝ))]
  calc
    C * ((R^3 : ℕ):ℝ) * ((6*m:ℕ):ℝ)^2 <
        ((m:ℝ)^3/24) * ((R^3:ℕ):ℝ) := by
          push_cast
          linarith only [mul_lt_mul_of_pos_right hc
            (show 0 < (m:ℝ)^2*(R:ℝ)^3 by positivity)]
    _ ≤ ((m:ℝ)^3/24) * ((m:ℝ)^5*(24*(A:ℝ))) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = ((m:ℝ)^2)^4 * (A:ℝ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hl 4) (by positivity)

/-- Lower bound along an unbounded subsequence for the sifted mass. -/
def H1 : Prop :=
  ∀ K : ℕ, ∃ m : ℕ, K ≤ m ∧
    let R : ℕ := 2^(m^2)
    let S := ((Icc 1 m) ×ˢ (Icc (R+1) (R^3-12*m))).filter fun a =>
      R < a.2.minFac ∧ R < (a.2+6*a.1).minFac ∧ R < (a.2+12*a.1).minFac
    R^3 ≤ m^5*S.card

/-- At most 5/4 marked divisors per row on average. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    let R : ℕ := 2^(m^2)
    let S := ((Icc 1 m) ×ˢ (Icc (R+1) (R^3-12*m))).filter fun a =>
      R < a.2.minFac ∧ R < (a.2+6*a.1).minFac ∧ R < (a.2+12*a.1).minFac
    let D := fun n : ℕ => ((Icc (R+1) n.sqrt).filter fun d => d ∣ n).card
    let k := fun a : ℕ × ℕ => D a.2 + D (a.2+6*a.1) + D (a.2+12*a.1)
    4*(∑ a ∈ S, k a) ≤ 5*S.card

/-- The second factorial moment is not too far below the independent
equal-marginal benchmark. This only counts pairs of marked divisors. -/
def H3 : Prop :=
  ∃ K : ℕ, ∀ m : ℕ, K ≤ m →
    let R : ℕ := 2^(m^2)
    let S := ((Icc 1 m) ×ˢ (Icc (R+1) (R^3-12*m))).filter fun a =>
      R < a.2.minFac ∧ R < (a.2+6*a.1).minFac ∧ R < (a.2+12*a.1).minFac
    let D := fun n : ℕ => ((Icc (R+1) n.sqrt).filter fun d => d ∣ n).card
    let k := fun a : ℕ × ℕ => D a.2 + D (a.2+6*a.1) + D (a.2+12*a.1)
    4*(∑ a ∈ S, k a)^2 ≤ 12*S.card*(∑ a ∈ S, (k a).choose 2) + S.card^2

theorem main : H1 → H2 → H3 → OMA.R_Erdos141_erdos_141_variants_infinite_three_R3.H1 := by
  intro mass first second C hC N
  obtain ⟨K1,h1⟩ := first
  obtain ⟨K2,h2⟩ := second
  obtain ⟨B,hB⟩ := exists_nat_gt (864*C)
  obtain ⟨m,hm,hmass⟩ := mass (K1+K2+B+N+1)
  have hc : 864*C < (m:ℝ) := hB.trans_le (by exact_mod_cast (show B ≤ m by omega))
  have hm0 : 0 < m := by omega
  let R : ℕ := 2^(m^2)
  let S := ((Icc 1 m) ×ˢ (Icc (R+1) (R^3-12*m))).filter fun a =>
    R < a.2.minFac ∧ R < (a.2+6*a.1).minFac ∧ R < (a.2+12*a.1).minFac
  let D := fun n : ℕ => ((Icc (R+1) n.sqrt).filter fun d => d ∣ n).card
  let k := fun a : ℕ × ℕ => D a.2 + D (a.2+6*a.1) + D (a.2+12*a.1)
  have hmR : m < R :=
    lt_of_le_of_lt (by nlinarith : m ≤ m^2) Nat.lt_two_pow_self
  have hr : 1 ≤ R := by omega
  have hN : N ≤ R := by omega
  obtain ⟨bound,le⟩ := embed R m N hr hN
  have hg := survivors S k bound (h1 m (by omega)) (h2 m (by omega))
  let A (d : ℕ) := ((Icc N (R^3)).filter fun n =>
        n.Prime ∧ (n+d).Prime ∧ (n+2*d).Prime).card
  have hn : R^3 ≤ m^5*(24*∑ d ∈ Icc 1 (6*m), A d) :=
    hmass.trans (Nat.mul_le_mul_left _ (hg.trans (Nat.mul_le_mul_left 24 le)))
  refine ⟨R^3,6*m,hN.trans (Nat.le_self_pow (by decide : 3 ≠ 0) R),by omega,?_⟩
  have conclusion := scale C m R _ hm0 hr hc rfl hn
  rw [Nat.cast_sum] at conclusion
  exact conclusion

end OMA.R_Erdos141_erdos_141_variants_infinite_three_R3_H1_R1
