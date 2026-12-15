import OMAReductions.R_oeis_a227899_R1

-- Reduction oeis-a227899.R1.H2.R2 of step oeis-a227899.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a227899_R1_H2_R2

open scoped Classical

/-- Sieve the two linear forms to their square-root thresholds and the
quadratic form only up to its cube root. -/
def H1 : Prop := ∀ n : ℕ, 754 < n →
  let S := (Finset.Ico 3 n).filter fun p =>
    let N := n^2 + (n-p)^2
    n.Coprime (n-p) ∧ N % 2 = 1 ∧
    (∀ d : ℕ, 2 ≤ d → d^2 ≤ 3*p-4 → ¬ d ∣ p*(3*p-4)) ∧
    (∀ d : ℕ, 2 ≤ d → d^3 ≤ N → ¬ d ∣ N)
  n ≤ (Nat.log 2 n)^3 * S.card

/-- Average number of additional lattice points in the sector x > y ≥ 0.
The known point is (n,n-p). The axis y=0 must be included. -/
def H2 : Prop := ∀ n : ℕ, 754 < n →
  let S := (Finset.Ico 3 n).filter fun p =>
    let N := n^2 + (n-p)^2
    n.Coprime (n-p) ∧ N % 2 = 1 ∧
    (∀ d : ℕ, 2 ≤ d → d^2 ≤ 3*p-4 → ¬ d ∣ p*(3*p-4)) ∧
    (∀ d : ℕ, 2 ≤ d → d^3 ≤ N → ¬ d ∣ N)
  10 * (∑ p ∈ S, ((Finset.range (2*n+1)).filter fun x =>
    x ≠ n ∧ ∃ y : ℕ, y < x ∧ x^2+y^2 = n^2+(n-p)^2).card) ≤ 9 * S.card

lemma product_rep (a b c d : ℕ) :
    ∃ z : ℕ, (a*c + b*d)^2 + z^2 = (a^2+b^2)*(c^2+d^2) := by
  refine ⟨((a:ℤ)*d - (b:ℤ)*c).natAbs,?_⟩
  zify
  simp only [sq_abs]
  ring

lemma one_factor (a b c d : ℕ) (g : Nat.Coprime (a*c+b*d) (a*d+b*c))
    (h : a*b = 0) : a^2+b^2 ≤ 1 := by
  have one (k : ℕ) (l : k ∣ a*c+b*d) (r : k ∣ a*d+b*c) : k = 1 :=
    Nat.eq_one_of_dvd_one (g ▸ Nat.dvd_gcd l r)
  rcases Nat.mul_eq_zero.mp h with rfl | rfl
  · have := one b (by simp) (by simp)
    simp [this]
  · have := one a (by simp) (by simp)
    simp [this]

/-- For an odd primitive sum of squares, a unique representation up to
order forces primality. Apply both product identities to a factorization.
The two plus coordinates are distinct by oddness. If they give precisely
the original pair, the cross term vanishes, contradicting primitivity. -/
lemma unique_prime (n m : ℕ) (big : 1 < n^2+m^2) (cop : n.Coprime m)
    (odd : (n^2+m^2)%2 = 1)
    (unique : ∀ x y : ℕ, x^2+y^2 = n^2+m^2 → x = n ∨ x = m) :
    Nat.Prime (n^2+m^2) := by
  by_contra hn
  obtain ⟨u,⟨v,eq⟩,hu,lt⟩ := (Nat.not_prime_iff_exists_dvd_lt big).mp hn
  have hv : 1 < v := by
    by_contra! h
    have := Nat.mul_le_mul_left u h
    omega
  have sq := ZMod.isSquare_neg_one_of_eq_sq_add_sq_of_coprime rfl cop
  obtain ⟨a,b,e⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd (show u ∣ n^2+m^2 by rw [eq]; exact dvd_mul_right _ _) sq)
  obtain ⟨c,d,f⟩ := Nat.eq_sq_add_sq_of_isSquare_mod_neg_one
    (ZMod.isSquare_neg_one_of_dvd (show v ∣ n^2+m^2 by rw [eq]; exact dvd_mul_left _ _) sq)
  have ab : a ≠ b := by
    intro he
    rw [eq,e,he,Nat.add_mul] at odd
    omega
  have cd : c ≠ d := by
    intro he
    rw [eq,f,he,Nat.mul_add] at odd
    omega
  have ne : a*c+b*d ≠ a*d+b*c := by
    intro same
    zify at same ab cd
    have z : ((a:ℤ)-b)*(c-d) = 0 := by linear_combination same
    exact (mul_ne_zero (sub_ne_zero.mpr ab) (sub_ne_zero.mpr cd)) z
  obtain ⟨x,hx⟩ := product_rep a b c d
  obtain ⟨y,hy⟩ := product_rep a b d c
  rw [← e,← f,← eq] at hx
  rw [add_comm (d^2) (c^2),← e,← f,← eq] at hy
  have pair : ((a*c+b*d)^2+(a*d+b*c)^2 = n^2+m^2) ∧
      Nat.Coprime (a*c+b*d) (a*d+b*c) := by
    rcases unique _ _ hx with h | h <;> rcases unique _ _ hy with k | k
    · exact (ne (h.trans k.symm)).elim
    · rw [h,k]; exact ⟨rfl,cop⟩
    · rw [h,k]; exact ⟨Nat.add_comm _ _,cop.symm⟩
    · exact (ne (h.trans k.symm)).elim
  have id : (a*c+b*d)^2+(a*d+b*c)^2 =
      (a^2+b^2)*(c^2+d^2) + 4*((a*b)*(c*d)) := by ring
  rw [← e,← f,← eq,pair.1] at id
  rcases Nat.mul_eq_zero.mp (show (a*b)*(c*d)=0 by omega) with hz | hz
  · have := one_factor a b c d pair.2 hz
    omega
  · have g : Nat.Coprime (c*a+d*b) (c*b+d*a) := by
      simpa only [Nat.mul_comm c a,Nat.mul_comm d b,Nat.mul_comm c b,Nat.mul_comm d a,
        Nat.add_comm (b*c) (a*d)] using pair.2
    have := one_factor c d a b g hz
    omega

lemma sector_unique (n m : ℕ) (lt : m < n) (odd : (n^2+m^2)%2 = 1)
    (empty : ((Finset.range (2*n+1)).filter fun x =>
      x ≠ n ∧ ∃ y : ℕ, y < x ∧ x^2+y^2 = n^2+m^2).card = 0)
    (x y : ℕ) (eq : x^2+y^2 = n^2+m^2) : x = n ∨ x = m := by
  have large (a b : ℕ) (h : b < a) (e : a^2+b^2 = n^2+m^2) : a = n := by
    by_contra hn
    have ub : a < 2*n+1 := by nlinarith
    have pos := Finset.card_pos.mpr
      (show ((Finset.range (2*n+1)).filter fun z =>
        z ≠ n ∧ ∃ w : ℕ, w < z ∧ z^2+w^2 = n^2+m^2).Nonempty from
        ⟨a,Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ub,hn,b,h,e⟩⟩)
    exact (Nat.ne_of_gt pos) empty
  rcases lt_trichotomy y x with h | h | h
  · exact Or.inl (large x y h eq)
  · rw [← eq,h] at odd
    omega
  · have := large y x h (by rwa [Nat.add_comm (y^2)])
    right
    rw [this] at eq
    nlinarith

theorem main : H1 → H2 → OMA.R_oeis_a227899_R1.H2 := by
  intro density points n _ hn
  let S := (Finset.Ico 3 n).filter fun p =>
    let N := n^2 + (n-p)^2
    n.Coprime (n-p) ∧ N % 2 = 1 ∧
    (∀ d : ℕ, 2 ≤ d → d^2 ≤ 3*p-4 → ¬ d ∣ p*(3*p-4)) ∧
    (∀ d : ℕ, 2 ≤ d → d^3 ≤ N → ¬ d ∣ N)
  let count (p : ℕ) := ((Finset.range (2*n+1)).filter fun x =>
    x ≠ n ∧ ∃ y : ℕ, y < x ∧ x^2+y^2 = n^2+(n-p)^2).card
  have vol : n ≤ (Nat.log 2 n)^3 * S.card := density n hn
  have avg : 10 * (∑ p ∈ S, count p) ≤ 9 * S.card := points n hn
  have someZero : ∃ p ∈ S, count p = 0 := by
    by_contra! h
    have high : S.card ≤ ∑ p ∈ S, count p := by
      simpa using Finset.sum_le_sum
        (show ∀ p ∈ S, 1 ≤ count p from fun p hp => Nat.pos_of_ne_zero (h p hp))
    have z : S.card = 0 := by omega
    rw [z,mul_zero] at vol
    omega
  obtain ⟨p,hp,zero⟩ := someZero
  obtain ⟨mem,cop,odd,sieve,_⟩ := Finset.mem_filter.mp hp
  obtain ⟨low,lt⟩ := Finset.mem_Ico.mp mem
  have bound : p ≤ 3*p-4 := by omega
  refine ⟨p,?_,lt,?_,?_⟩
  · refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro d hd le dv
    have ds : d^2 ≤ p := by simpa only [sq] using Nat.le_sqrt.mp le
    exact sieve d hd (ds.trans bound) (dvd_mul_of_dvd_left dv _)
  · refine Nat.prime_def_le_sqrt.mpr ⟨by omega,?_⟩
    intro d hd le dv
    have ds : d^2 ≤ 3*p-4 := by simpa only [sq] using Nat.le_sqrt.mp le
    exact sieve d hd ds (dvd_mul_of_dvd_right dv _)
  · exact unique_prime n (n-p) (by nlinarith) cop odd
      (sector_unique n (n-p) (by omega) odd zero)

end OMA.R_oeis_a227899_R1_H2_R2
