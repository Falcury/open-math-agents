import OMAReductions.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1
import Mathlib

-- Reduction oeis-a320574.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4.R1 of step oeis-a320574.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H4
-- Credit: @Falcury

namespace OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1

/- Adapted from @para1lel, #297575, lines 28–707, including the prime-leg
argument, based on work by @mathceo and @tanaeem-moosa (#296973, #297326).
https://github.com/para1lel/open-math-agents/blob/b3fd1c268f42c6cc6c79a87c60cff0c08a460558/proofs/oeis-a320574.R1.H2.R1.H2.R1.H2.R1.H2.R1.H4.R1.H3.lean#L28-L707
Here we give a uniform arithmetic progression of long legs, with separate
tests for count and one-sided discrepancy, and allow arbitrary gain K+1. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b3f5e503c4e11184a5a13ad896c02e368dafa93/proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.lean#L296-L322 (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/1b3f5e503c4e11184a5a13ad896c02e368dafa93/proofs/oeis-a320574.R1.H2.R1.H2.R1.H1.R1.H1.R1.H3.lean#L842-L858 (via LTS Wiki)
open Finset

namespace H2PrimeLegs

private theorem split_prime {p : ℕ} (hp : Nat.Prime p) {u v : ℤ}
    (h : (p : ℤ) ∣ u*v) : (p : ℤ) ∣ u ∨ (p : ℤ) ∣ v := by
  simpa only [Int.natCast_dvd, Int.natAbs_mul, hp.dvd_mul] using h

private theorem squares_zero {x y : ℤ} (h : x^2+y^2=0) : x=0 ∧ y=0 := by
  have hx : x^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  have hy : y^2=0 := by nlinarith only [h,sq_nonneg x,sq_nonneg y]
  simpa using And.intro hx hy

private theorem positive_reps {a b c d m : ℤ}
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=m) (C : c^2+d^2=m)
    (divisor : m ∣ a*d-b*c ∨ m ∣ a*d+b*c) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have ad := mul_pos ha hd
  have bc := mul_pos hb hc
  have dot_le : a*d+b*c ≤ m := by nlinarith only [A,C,sq_nonneg (a-d),sq_nonneg (b-c)]
  have hm : 0< m := by omega
  rcases divisor with hu | hv
  · have zero := Int.eq_zero_of_abs_lt_dvd hu (abs_lt.mpr (by constructor <;> omega))
    have det : (a*c+b*d)^2 + (a*d-b*c)^2 = m*m := by
      calc _ = (a^2+b^2)*(c^2+d^2) := by ring
           _ = _ := by rw [A,C]
    rw [zero] at det
    have prod : (a*c+b*d-m)*(a*c+b*d+m)=0 := by nlinarith only [det]
    have dot : a*c+b*d=m := by
      rcases mul_eq_zero.mp prod with h | h
      · omega
      · have := mul_pos ha hc
        have := mul_pos hb hd
        omega
    have z := squares_zero (x := a-c) (y := b-d) (by nlinarith only [A,C,dot])
    exact Or.inl (by omega)
  · have dot : a*d+b*c=m := by
      by_contra ne
      have zero := Int.eq_zero_of_dvd_of_nonneg_of_lt (by omega) (lt_of_le_of_ne dot_le ne) hv
      omega
    have z := squares_zero (x := a-d) (y := b-c) (by nlinarith only [A,C,dot])
    exact Or.inr (by omega)

private theorem product_identity {a b c d m : ℤ} (A : a^2+b^2=m) (C : c^2+d^2=m) :
    (a*d-b*c)*(a*d+b*c)=m*(d^2-b^2) := by
  calc _ = (a^2+b^2)*d^2 - b^2*(c^2+d^2) := by ring
       _ = _ := by rw [A,C]; ring

/-- A prime norm has at most one unordered pair of positive legs. -/
theorem prime {a b c d p : ℕ} (hp : Nat.Prime p)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=p) (C : c^2+d^2=p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=p := by exact_mod_cast C
  have split := split_prime hp ⟨_,product_identity A' C'⟩
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C' split
  exact_mod_cast eq

private theorem even_factors {a b c d m : ℤ} (A : a^2+b^2=2*m) (C : c^2+d^2=2*m) :
    (a*d-b*c)%2=0 ∧ (a*d+b*c)%2=0 := by
  have square (x : ℤ) : x^2%2 = x%2 := by
    rw [pow_two,Int.mul_emod]
    rcases Int.emod_two_eq_zero_or_one x with h | h <;> simp [h]
  have eqA : (a%2+b%2)%2=0 := by
    rw [← square a,← square b,← Int.add_emod,A]; omega
  have eqC : (c%2+d%2)%2=0 := by
    rw [← square c,← square d,← Int.add_emod,C]; omega
  rw [Int.sub_emod, Int.add_emod (a*d), Int.mul_emod a, Int.mul_emod b]
  have bb : b%2 = a%2 := by omega
  have dd : d%2 = c%2 := by omega
  rw [bb, dd]
  rcases Int.emod_two_eq_zero_or_one a with aa | aa <;>
    rcases Int.emod_two_eq_zero_or_one c with cc | cc <;> simp [aa,cc]

private theorem double_divides {p : ℕ} (odd : p%2=1) {x : ℤ}
    (hx : x%2=0) (div : (p:ℤ) ∣ x) : 2*(p:ℤ) ∣ x := by
  obtain ⟨k,rfl⟩ := div
  have odd' : (p:ℤ)%2=1 := by exact_mod_cast odd
  rw [Int.mul_emod,odd',one_mul,Int.emod_emod] at hx
  obtain ⟨l,hl⟩ := Int.dvd_of_emod_eq_zero hx
  exact ⟨l,by rw [hl]; ring⟩

/-- The odd prime factor in a twice-prime norm also forces uniqueness.
The determinant and the companion sum are even, so divisibility by p
lifts to divisibility by the complete norm. -/
theorem twice_prime {a b c d p : ℕ} (hp : Nat.Prime p) (odd : p%2=1)
    (ha : 0< a) (hb : 0< b) (hc : 0< c) (hd : 0< d)
    (A : a^2+b^2=2*p) (C : c^2+d^2=2*p) :
    (a=c ∧ b=d) ∨ (a=d ∧ b=c) := by
  have A' : (a:ℤ)^2+(b:ℤ)^2=2*p := by exact_mod_cast A
  have C' : (c:ℤ)^2+(d:ℤ)^2=2*p := by exact_mod_cast C
  have prod := product_identity A' C'
  have split := split_prime hp (u := (a:ℤ)*d-b*c) (v := (a:ℤ)*d+b*c)
    ⟨2*((d:ℤ)^2-b^2),by rw [prod]; ring⟩
  have even := even_factors A' C'
  have eq := positive_reps (by exact_mod_cast ha) (by exact_mod_cast hb)
    (by exact_mod_cast hc) (by exact_mod_cast hd) A' C'
    (split.imp (double_divides odd even.1) (double_divides odd even.2))
  exact_mod_cast eq


private theorem mod_four_cases (z : ℕ) : z%4=0 ∨ z%4=1 ∨ z%4=2 ∨ z%4=3 := by omega

/-- Certificate obligation for a surviving entry of the odd-divisor sieve.
Excluding odd prime factors up to sqrt(2*g^2) suffices; no primality test
on the norm itself is assumed. -/
theorem sieve {g b a c : ℕ} (oddleg : g%2=1 ∨ b%2=1) (bp : 0< b) (bg : b< g)
    (survives : ∀ q : ℕ, Nat.Prime q → q≠2 → q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
    (ap : 0< a) (cp : 0< c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  let m := g^2+b^2
  have gp : 0< g := by omega
  have gm : 2 ≤ g := by omega
  have big : 4< m := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self gm, Nat.mul_self_le_mul_self bp]
  have lim : m ≤ 2*g^2 := by
    unfold m
    nlinarith [Nat.mul_self_le_mul_self bg.le]
  have primeCore (u : ℕ) (hu : 1< u) (odd : u%2=1) (dv : u∣m) (ub : u≤ m) :
      Nat.Prime u := by
    by_contra composite
    have qp := Nat.minFac_prime (by omega : u≠1)
    have qd := Nat.minFac_dvd u
    have ne : u.minFac ≠ 2 := by
      intro two
      rw [two] at qd
      have := Nat.mod_eq_zero_of_dvd qd
      omega
    exact survives u.minFac qp ne ((Nat.minFac_sq_le_self (by omega) composite).trans
      (ub.trans lim)) (dvd_trans qd dv)
  by_cases even : m%2=0
  · have residues (x : ℕ) : x^2%4=0 ∧ x%2=0 ∨ x^2%4=1 ∧ x%2=1 := by
      rw [pow_two,Nat.mul_mod]
      rcases mod_four_cases x with h | h | h | h <;> simp [h] <;> omega
    have g4 := residues g
    have b4 := residues b
    have m4 : m%4=2 := by
      have e : m%4=(g^2%4+b^2%4)%4 := Nat.add_mod _ _ _
      omega
    have half : m=2*(m/2) := by omega
    have odd : (m/2)%2=1 := by omega
    have hp := primeCore (m/2) (by omega) odd ⟨2,by omega⟩ (by omega)
    exact twice_prime hp odd ap cp gp bp (eq.trans half) half
  · have hp := primeCore m (by omega) (by omega) (dvd_refl _) (le_refl _)
    exact prime hp ap cp gp bp eq rfl

/-- Descend any common factor of two, since every representation of a multiple
of four must have both coordinates even. The odd-prime test is inherited. -/
theorem unique {g b a c : ℕ} (bp : 0 < b) (bg : b < g)
    (alive : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
    (ap : 0 < a) (cp : 0 < c) (eq : a^2+c^2=g^2+b^2) :
    (a=g ∧ c=b) ∨ (a=b ∧ c=g) := by
  induction g using Nat.strong_induction_on generalizing b a c with
  | h g ih =>
    by_cases h : g%2=1 ∨ b%2=1
    · exact sieve h bp bg alive ap cp eq
    let G := g/2
    let B := b/2
    have eg : g = 2*G := by unfold G; omega
    have eb : b = 2*B := by unfold B; omega
    have p4 : (a^2+c^2)%4=0 := by
      rw [eq,eg,eb]
      exact Nat.mod_eq_zero_of_dvd ⟨G^2+B^2,by ring⟩
    rw [Nat.add_mod,pow_two,pow_two,Nat.mul_mod,Nat.mul_mod c] at p4
    have ac : a=2*(a/2) ∧ c=2*(c/2) := by
      rcases mod_four_cases a with ha|ha|ha|ha <;>
        rcases mod_four_cases c with hc|hc|hc|hc <;> simp [ha,hc] at p4 <;> omega
    have newEq : (a/2)^2+(c/2)^2=G^2+B^2 := by
      rw [ac.1,ac.2,eg,eb] at eq
      nlinarith only [eq]
    have newLive : ∀ q : ℕ, Nat.Prime q → q ≠ 2 → q^2 ≤ 2*G^2 → ¬ q ∣ G^2+B^2 := by
      intro q qp qo qsq hd
      apply alive q qp qo (qsq.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)))
      rw [eg,eb,show (2*G)^2+(2*B)^2=4*(G^2+B^2) by ring]
      exact dvd_mul_of_dvd_right hd _
    have := ih G (by omega) (b:=B) (by omega) (by omega) newLive (by omega) (by omega) newEq
    omega


end H2PrimeLegs

/-- Distinct large legs in one trial give distinct certified fresh colors.
The bound across anchors therefore sums into the exact OMA sum over swaps. -/
theorem sum_gains {G J C : Type*} [DecidableEq G] [DecidableEq J] [DecidableEq C]
    (gaps : Finset G) (trials : Finset J) (good : G → Finset J)
    (fresh : J → Finset C) (color : J → G → C)
    (allowed : ∀ g ∈ gaps, good g ⊆ trials)
    (seen : ∀ g ∈ gaps, ∀ j ∈ good g, color j g ∈ fresh j)
    (distinct : ∀ j ∈ trials, ∀ g ∈ gaps, ∀ k ∈ gaps,
      j ∈ good g → j ∈ good k → color j g = color j k → g = k) :
    (∑ g ∈ gaps, (good g).card) ≤ ∑ j ∈ trials, (fresh j).card := by
  classical
  have each (g : G) (hg : g ∈ gaps) :
      (good g).card = ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := by
    rw [← Finset.sum_filter]
    have eq : trials.filter (fun j => j ∈ good g) = good g := by
      ext j
      simp only [mem_filter, and_iff_right_iff_imp]
      exact fun hj => allowed g hg hj
    simp [eq]
  calc
    _ = ∑ g ∈ gaps, ∑ j ∈ trials, (if j ∈ good g then 1 else 0 : ℕ) := sum_congr rfl each
    _ = ∑ j ∈ trials, ∑ g ∈ gaps, (if j ∈ good g then 1 else 0 : ℕ) := sum_comm
    _ ≤ _ := by
      apply sum_le_sum
      intro j hj
      rw [← sum_filter]
      simp only [sum_const, smul_eq_mul, mul_one]
      apply card_le_card_of_injOn (color j)
      · intro g hg
        exact seen g (mem_filter.mp hg).1 j (mem_filter.mp hg).2
      · intro g hg k hk eq
        exact distinct j hj g (mem_filter.mp hg).1 k (mem_filter.mp hk).1
          (mem_filter.mp hg).2 (mem_filter.mp hk).2 eq

private theorem after_removing (B O : Finset ℕ) (P : ℕ → Prop) [DecidablePred P] :
    (B.filter P).card-O.card ≤ ((B\O).filter P).card := by
  have eq : (B\O).filter P = B.filter P \ O := by ext b; simp [and_assoc,and_comm]
  rw [eq]
  have a := card_sdiff_add_card_inter (B.filter P) O
  have b : ((B.filter P) ∩ O).card ≤ O.card := card_le_card inter_subset_right
  omega

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8192 in
theorem sweep {N K : ℕ} (size : 3 < N)
    (S : Finset ℕ) (T : ℕ → Finset ℕ) (f : ℕ → ℕ)
    (small : ∀ g ∈ S, g < N)
    (shortLegs : ∀ g ∈ S, ∀ b ∈ T g, 0 < b ∧ b < g)
    (avoid : ∀ g ∈ S, ∀ b ∈ T g, ∀ q : ℕ, Nat.Prime q → q ≠ 2 →
      q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
    (cost : ∀ g ∈ S, ∀ k < N, f g ≤
      (((T g).filter (fun b => b ≤ k)).card - 2*((N-g+1)/2)
       + (((T g).filter (fun b => b ≤ N-1-k)).card - 2*((N-g+1)/2))) - 3)
    (budget : K*N < ∑ g ∈ S, f g)
    (σ : Equiv.Perm (Fin N)) (sym : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ x y : Fin N, x ≠ y ∧
      (∀ i : Fin N, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      let D := fun τ : Equiv.Perm (Fin N) =>
        (Finset.univ.filter (fun p : Fin N × Fin N => p.1 < p.2)).image
          (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
      K + 1 ≤ (D (σ * Equiv.swap x y) \ D σ).card := by
  classical
  let Edge (n : ℕ) := Fin n × Fin n

  let edges (n : ℕ) : Finset (Edge n) := univ.filter fun e => e.1 < e.2

  let gap {n : ℕ} (i j : Fin n) : ℕ := (i.val-j.val) + (j.val-i.val)

  let label {n : ℕ} (p : Equiv.Perm (Fin n)) (e : Edge n) : ℤ :=
    ((e.1 : ℤ) - e.2)^2 + ((p e.1 : ℤ) - p e.2)^2

  let colors {n : ℕ} (p : Equiv.Perm (Fin n)) := (edges n).image (label p)

  have label_eq {n : ℕ} (p : Equiv.Perm (Fin n)) (i j : Fin n) :
      label p (i,j) = ((gap i j ^ 2 + gap (p i) (p j) ^ 2 : ℕ) : ℤ) := by
    have sq (a b : Fin n) : ((a : ℤ) - b)^2 = (gap a b : ℤ)^2 := by
      by_cases ab : a.val ≤ b.val
      · have e : (gap a b : ℤ) = (b : ℤ) - a := by unfold gap; omega
        rw [e]; ring
      · have e : (gap a b : ℤ) = (a : ℤ) - b := by unfold gap; omega
        rw [e]
    simp only [label, Nat.cast_add, Nat.cast_pow, sq]

  let colLeg {n : ℕ} (p : Fin n → Fin n) (g : ℕ) (i : Fin (n-g)) : ℕ :=
    gap (p ⟨i.val, by have := i.isLt; omega⟩)
        (p ⟨i.val+g, by have := i.isLt; omega⟩)

  have in_row_image {n g : ℕ} (p : Fin n → Fin n) (r s : Fin n)
      (hg : gap r s = g) :
      gap (p r) (p s) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
    have sorted (u v : Fin n) (hu : u.val ≤ v.val) (h : gap u v = g) :
        gap (p u) (p v) ∈ (univ : Finset (Fin (n-g))).image (colLeg p g) := by
      have eq : u.val + g = v.val := by unfold gap at h; omega
      let i : Fin (n-g) := ⟨u.val, by have := v.isLt; omega⟩
      refine mem_image.mpr ⟨i, mem_univ _, ?_⟩
      unfold colLeg
      congr 2
      exact Fin.ext eq
    by_cases order : r.val ≤ s.val
    · exact sorted r s order hg
    · simpa only [gap, Nat.add_comm] using
        sorted s r (by omega) (by simpa only [gap, Nat.add_comm] using hg)

  /- A half-turn identifies the row pair starting at i with the one
  starting at n-g-1-i. This also applies to columns of the inverse board. -/
  have halfturn_row_capacity {n g : ℕ} (p : Fin n → Fin n)
      (turn : ∀ u v : Fin n, u.val + v.val + 1 = n →
        (p u).val + (p v).val + 1 = n) :
      ((univ : Finset (Fin (n-g))).image (colLeg p g)).card ≤ (n-g+1)/2 := by
    classical
    let m := (n-g+1)/2
    let first (i : Fin m) : Fin (n-g) := ⟨i.val, by have := i.isLt; dsimp [m] at *; omega⟩
    have sub : (univ : Finset (Fin (n-g))).image (colLeg p g) ⊆
        (univ : Finset (Fin m)).image (fun i => colLeg p g (first i)) := by
      intro b hb
      obtain ⟨i, _, rfl⟩ := mem_image.mp hb
      by_cases h : i.val < m
      · exact mem_image.mpr ⟨⟨i.val,h⟩,mem_univ _,rfl⟩
      · have hi := i.isLt
        let j : Fin m := ⟨n-g-1-i.val, by dsimp [m] at *; omega⟩
        refine mem_image.mpr ⟨j,mem_univ _,?_⟩
        have hj : (first j).val + i.val + g + 1 = n := by dsimp [first,j]; omega
        let u : Fin n := ⟨i.val, by omega⟩
        let v : Fin n := ⟨i.val+g, by omega⟩
        let x : Fin n := ⟨(first j).val, by omega⟩
        let y : Fin n := ⟨(first j).val+g, by omega⟩
        have ux := turn u y (by dsimp [u,y]; omega)
        have vx := turn v x (by dsimp [v,x]; omega)
        change gap (p x) (p y) = gap (p u) (p v)
        unfold gap
        omega
    simpa [m] using (card_le_card sub).trans card_image_le

  have commutes {n : ℕ} {p : Equiv.Perm (Fin n)}
      (h : Fin.revPerm * p * Fin.revPerm = p) (i : Fin n) : p i.rev = (p i).rev := by
    have eq := DFunLike.congr_fun h i.rev
    change (p i.rev.rev).rev = p i.rev at eq
    simpa only [Fin.rev_rev] using eq.symm

  have turns {n : ℕ} (p : Fin n → Fin n) (h : ∀ i, p i.rev = (p i).rev)
      (i j : Fin n) (eq : i.val + j.val + 1 = n) : (p i).val + (p j).val + 1 = n := by
    have hi := i.isLt
    have same : j = i.rev := by apply Fin.ext; rw [Fin.val_rev]; omega
    rw [same,h,Fin.val_rev]
    have := (p i).isLt
    omega

  /- Each orientation uses at most ceil((n-g)/2) old protected lengths. -/
  have old_lengths {n g : ℕ} (p : Equiv.Perm (Fin n))
      (turn : Fin.revPerm * p * Fin.revPerm = p) (B : Finset ℕ)
      (unique : ∀ b ∈ B, ∀ i j : Fin n, i < j →
        gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 →
        (gap i j = g ∧ gap (p i) (p j) = b) ∨
        (gap i j = b ∧ gap (p i) (p j) = g)) :
      (B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p)).card ≤ 2*((n-g+1)/2) := by
    let rows (f : Fin n → Fin n) := (univ : Finset (Fin (n-g))).image (colLeg f g)
    have reverse (i : Fin n) : p.symm i.rev = (p.symm i).rev := by
      apply p.injective
      rw [p.apply_symm_apply, commutes turn, p.apply_symm_apply]
    have rowbound := halfturn_row_capacity (g := g) p (turns p (commutes turn))
    have colbound := halfturn_row_capacity (g := g) p.symm (turns p.symm reverse)
    have sub : B.filter (fun b => ((g^2+b^2 : ℕ) : ℤ) ∈ colors p) ⊆ rows p ∪ rows p.symm := by
      intro b hb
      obtain ⟨inB,old⟩ := mem_filter.mp hb
      obtain ⟨⟨i,j⟩,he,eq⟩ := mem_image.mp old
      rw [label_eq] at eq
      have e : gap i j ^ 2 + gap (p i) (p j) ^ 2 = g^2+b^2 := by exact_mod_cast eq
      rcases unique b inB i j (mem_filter.mp he).2 e with ⟨x,y⟩ | ⟨x,y⟩
      · apply mem_union_left
        rw [← y]
        exact in_row_image p i j x
      · apply mem_union_right
        rw [← x]
        have found := in_row_image p.symm (p i) (p j) y
        change gap i j ∈ (univ : Finset (Fin (n-g))).image
          (colLeg p.symm g)
        simpa only [Equiv.symm_apply_apply] using found
    have le := (card_le_card sub).trans (card_union_le _ _)
    change (rows p).card ≤ _ at rowbound
    change (rows p.symm).card ≤ _ at colbound
    omega

  let legal {n : ℕ} (x y : Fin n) : Prop :=
    x ≠ y ∧ ∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)

  have legal_of_exclusions {n : ℕ} {x y : Fin n}
      (hx : x.rev ≠ x) (hy : y.rev ≠ y) (xy : x ≠ y) (apart : y ≠ x.rev) :
      legal x y := by
    refine ⟨xy,?_⟩
    rintro i (rfl | rfl)
    · exact fun h => h.elim hx (Ne.symm apart)
    · rintro (eq | eq)
      · apply apart
        simpa only [Fin.rev_rev] using congrArg Fin.rev eq
      · exact hy eq

  let view {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n) : ℤ :=
    ((x : ℤ)-i)^2 + ((p y : ℤ)-p i)^2

  /- The visible value from the rook moved into row x to an unchanged anchor i
  really belongs to the OMA color set of the exchanged board. -/
  have visible {n : ℕ} (p : Equiv.Perm (Fin n)) (x y i : Fin n)
      (ix : i ≠ x) (iy : i ≠ y) : view p x y i ∈ colors (p * Equiv.swap x y) := by
    let q := p * Equiv.swap x y
    have hit : label q (x,i) = view p x y i := by
      simp [label,view,q,Equiv.Perm.mul_apply,Equiv.swap_apply_left,
        Equiv.swap_apply_of_ne_of_ne ix iy]
    rcases lt_or_gt_of_ne ix with lt | gt
    · refine mem_image.mpr ⟨(i,x), mem_filter.mpr ⟨mem_univ _,lt⟩, ?_⟩
      have swap : label q (i,x) = label q (x,i) := by simp only [label]; ring
      exact swap.trans hit
    · exact mem_image.mpr ⟨(x,i), mem_filter.mpr ⟨mem_univ _,gt⟩, hit⟩

  /- Interface for long-row interval certificates. Each incidence consists of
  one surviving anchor and an absent squared length. Distinctness is needed
  only among the anchors counted for the same trial. The conclusion is the
  average-gain hypothesis in the submitted second half-turn reduction. -/
  have interval_trials {n : ℕ} (p : Equiv.Perm (Fin n)) (x : Fin n)
      (anchors trials : Finset (Fin n)) (good : Fin n → Finset (Fin n))
      (allowed : ∀ i ∈ anchors, good i ⊆ trials)
      (ok : ∀ y ∈ trials, legal x y)
      (survive : ∀ i ∈ anchors, ∀ y ∈ good i, i ≠ x ∧ i ≠ y ∧ view p x y i ∉ colors p)
      (separate : ∀ y ∈ trials, ∀ i ∈ anchors, ∀ j ∈ anchors,
        y ∈ good i → y ∈ good j → view p x y i = view p x y j → i = j)
      (surplus : K*trials.card < ∑ i ∈ anchors, (good i).card) :
      ∃ z : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal z y) ∧
        K*s.card < ∑ y ∈ s, (colors (p * Equiv.swap z y) \ colors p).card := by
    refine ⟨x,trials,ok,surplus.trans_le ?_⟩
    apply sum_gains anchors trials good _ (fun y i => view p x y i) allowed _ separate
    intro i hi y hy
    obtain ⟨ix,iy,absent⟩ := survive i hi y hy
    exact mem_sdiff.mpr ⟨visible p x y i ix iy, absent⟩

  let cols {n : ℕ} (c : Fin n) (B : Finset ℕ) :=
    univ.filter (fun j : Fin n => gap j c ∈ B)

  let leftCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => b ≤ c.val)).card
  let rightCount {n : ℕ} (c : Fin n) (B : Finset ℕ) := (B.filter (fun b => c.val+b < n)).card

  have count_columns {n : ℕ} (c : Fin n) (B : Finset ℕ) (pos : ∀ b ∈ B, 0 < b) :
      leftCount c B + rightCount c B ≤ (cols c B).card := by
    let L := (cols c B).filter (fun j => j < c)
    let R := (cols c B).filter (fun j => c < j)
    have left : leftCount c B ≤ L.card := by
      let f (b : ℕ) : Fin n := ⟨c.val-b, by have := c.isLt; omega⟩
      apply card_le_card_of_injOn f
      · intro b hb
        obtain ⟨inB,bc⟩ := mem_filter.mp hb
        have hp := pos b inB
        have e : gap (f b) c = b := by unfold gap f; simp only; omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
          (show (f b).val < c.val by dsimp [f]; omega)⟩
      · intro a ha b hb e
        have := (mem_filter.mp ha).2
        have := (mem_filter.mp hb).2
        have eq := congrArg Fin.val e
        dsimp [f] at eq
        omega
    have right : rightCount c B ≤ R.card := by
      let f (b : ℕ) : Fin n := if h : c.val+b< n then ⟨c.val+b,h⟩ else c
      apply card_le_card_of_injOn f
      · intro b hb
        obtain ⟨inB,bc⟩ := mem_filter.mp hb
        have hp := pos b inB
        have e : gap (f b) c = b := by simp only [f,dif_pos bc,gap]; omega
        exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_univ _,by rw [e]; exact inB⟩,
          (show c.val < (f b).val by simp only [f,dif_pos bc]; omega)⟩
      · intro a ha b hb e
        have eq := congrArg Fin.val e
        simp only [f,dif_pos (mem_filter.mp ha).2,dif_pos (mem_filter.mp hb).2] at eq
        omega
    have dis : Disjoint L R := by
      rw [disjoint_left]
      intro j l r
      exact (mem_filter.mp l).2.not_gt (mem_filter.mp r).2
    have sub : L ∪ R ⊆ cols c B := union_subset (filter_subset _ _) (filter_subset _ _)
    have u := card_le_card sub
    rw [card_union_of_disjoint dis] at u
    omega

  have view_zero {n : ℕ} [NeZero n] (p : Equiv.Perm (Fin n)) (y g : Fin n) :
      view p 0 y g = ((g.val^2 + gap (p y) (p g)^2 : ℕ) : ℤ) := by
    have sq (a b : Fin n) : ((a : ℤ)-b)^2 = (gap a b : ℤ)^2 := by
      by_cases ab : a.val ≤ b.val
      · have e : (gap a b : ℤ) = (b : ℤ)-a := by unfold gap; omega
        rw [e]; ring
      · have e : (gap a b : ℤ) = (a : ℤ)-b := by unfold gap; omega
        rw [e]
    simp only [view,Fin.val_zero,Nat.cast_zero,zero_sub,even_two.neg_pow,sq,
      Nat.cast_add,Nat.cast_pow]

  let Protected {n : ℕ} (g : Fin n) (B : Finset ℕ) :=
    ∀ b ∈ B, ∀ a c : ℕ, 0 < a → a < n → 0 < c → c < n →
      a^2+c^2 = g.val^2+b^2 → (a=g.val ∧ c=b) ∨ (a=b ∧ c=g.val)

  /- Every input apart from the quantified board is finite arithmetic independent
  of the permutation. Hence one certificate at a size applies to all half-turn
  placements of that size. -/
  have certified {n : ℕ} [NeZero n] (hn : 3 < n)
      (G : Finset (Fin n)) (B : Fin n → Finset ℕ) (floor : Fin n → ℕ)
      (short : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g.val)
      (unique : ∀ g ∈ G, Protected g (B g))
      (lower : ∀ g ∈ G, ∀ c : Fin n, floor g ≤
        ((leftCount c (B g) - 2*((n-g.val+1)/2)) + (rightCount c (B g) - 2*((n-g.val+1)/2))) - 3)
      (surplus : K*n < ∑ g ∈ G, floor g)
      (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
      ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
        K*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
    classical
    let middle : Fin n := ⟨(n-1)/2,by omega⟩
    let bad : Finset (Fin n) := {0,(0 : Fin n).rev,middle}
    let trials := (univ : Finset (Fin n)) \ bad
    let old (g : Fin n) := (B g).filter (fun b => ((g.val^2+b^2 : ℕ) : ℤ) ∈ colors p)
    let F (g : Fin n) := B g \ old g
    let good (g : Fin n) := ((cols (p g) (F g)).image p.symm) \ bad
    have boundGap (a b : Fin n) (ne : a ≠ b) : 0 < gap a b ∧ gap a b < n := by
      have va := a.isLt
      have vb := b.isLt
      have ev : a.val ≠ b.val := fun e => ne (Fin.ext e)
      unfold gap; omega
    have cap (g : Fin n) (hg : g ∈ G) : (old g).card ≤ 2*((n-g.val+1)/2) := by
      apply old_lengths p turn
      intro b hb i j ij e
      have u := boundGap i j ij.ne
      have v := boundGap (p i) (p j) (p.injective.ne ij.ne)
      exact unique g hg b hb _ _ u.1 u.2 v.1 v.2 e
    have legalTrials (y : Fin n) (hy : y ∈ trials) : legal 0 y := by
      have h := (mem_sdiff.mp hy).2
      simp only [bad,mem_insert,mem_singleton,not_or] at h
      apply legal_of_exclusions _ _ (Ne.symm h.1) h.2.1
      · intro eq
        have e := congrArg Fin.val eq
        simp only [Fin.val_rev,Fin.val_zero] at e; omega
      · intro eq
        apply h.2.2
        apply Fin.ext
        have e := congrArg Fin.val eq
        simp only [Fin.val_rev] at e
        have := y.isLt
        dsimp [middle]; omega
    have facts (g y : Fin n) (hy : y ∈ good g) :
        gap (p y) (p g) ∈ F g := by
      obtain ⟨j,hj,e⟩ := mem_image.mp (mem_sdiff.mp hy).1
      subst y
      simpa only [Equiv.apply_symm_apply] using (mem_filter.mp hj).2
    have counts (g : Fin n) (hg : g ∈ G) : floor g ≤ (good g).card := by
      have L := after_removing (B g) (old g) (fun b => b ≤ (p g).val)
      have R := after_removing (B g) (old g) (fun b => (p g).val+b < n)
      change leftCount (p g) (B g) - (old g).card ≤ leftCount (p g) (F g) at L
      change rightCount (p g) (B g) - (old g).card ≤ rightCount (p g) (F g) at R
      have C := count_columns (p g) (F g) (fun b hb => (short g hg b (mem_sdiff.mp hb).1).1)
      have imageSize := card_image_of_injective (cols (p g) (F g)) p.symm.injective
      have d := card_sdiff_add_card_inter ((cols (p g) (F g)).image p.symm) bad
      have inter : (((cols (p g) (F g)).image p.symm) ∩ bad).card ≤ bad.card :=
        card_le_card inter_subset_right
      have bsize : bad.card ≤ 3 :=
        (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
      have f := lower g hg (p g)
      have o := cap g hg
      change floor g ≤ (((cols (p g) (F g)).image p.symm) \ bad).card
      omega
    apply interval_trials p 0 G trials good
    · intro g _ y hy
      exact mem_sdiff.mpr ⟨mem_univ _,(mem_sdiff.mp hy).2⟩
    · exact legalTrials
    · intro g hg y hy
      obtain ⟨hb,absent⟩ := mem_sdiff.mp (facts g y hy)
      have small := short g hg _ hb
      refine ⟨?_,?_,?_⟩
      · intro eq; subst g; simp at small
      · intro eq; subst y; simp [gap] at small
      · rw [view_zero]
        exact fun present => absent (mem_filter.mpr ⟨hb,present⟩)
    · intro y _ g hg t ht gy ty e
      have gb := (mem_sdiff.mp (facts g y gy)).1
      have tb := (mem_sdiff.mp (facts t y ty)).1
      have gs := short g hg _ gb
      have ts := short t ht _ tb
      rw [view_zero,view_zero] at e
      have eq : t.val^2 + gap (p y) (p t)^2 = g.val^2 + gap (p y) (p g)^2 := by
        exact_mod_cast e.symm
      rcases unique g hg _ gb t.val _ (by omega) t.isLt ts.1 (by have := t.isLt; omega) eq with h | h
      · exact Fin.ext h.1.symm
      · omega
    · have tc : trials.card ≤ n := (card_le_card (subset_univ trials)).trans (by simp)
      exact (Nat.mul_le_mul_left K tc).trans_lt (surplus.trans_le (sum_le_sum counts))


  /- A single table works across an interval. Unique representations are
  checked only in the box below Y. The two prefix counts use an X-column
  subinterval containing the anchor, and the budget uses the upper endpoint. -/
  have interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
      (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
      (gsmall : ∀ g ∈ G, g < X)
      (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
      (unique : ∀ g ∈ G, ∀ b ∈ B g, ∀ a c : ℕ, 0 < a → a < Y → 0 < c → c < Y →
        a^2+c^2=g^2+b^2 → (a=g ∧ c=b) ∨ (a=b ∧ c=g))
      (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
        (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
         + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
      (surplus : K*Y < ∑ g ∈ G, floor g)
      (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
      ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
        K*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
    let S := univ.filter (fun g : Fin n => g.val ∈ G)
    have total : (∑ g ∈ S, floor g.val) = ∑ g ∈ G, floor g := by
      apply sum_bij (fun g _ => g.val)
      · exact fun _ hg => (mem_filter.mp hg).2
      · exact fun _ _ _ _ eq => Fin.ext eq
      · intro b hb
        let g : Fin n := ⟨b,lt_of_lt_of_le (gsmall b hb) lo⟩
        exact ⟨g,mem_filter.mpr ⟨mem_univ _,hb⟩,rfl⟩
      · intro _ _; rfl
    apply certified (lt_of_lt_of_le start lo) S (fun g => B g.val) (fun g => floor g.val)
        (fun g hg => legs g.val (mem_filter.mp hg).2) _ _ _ p turn
    · intro g hg b hb a c ap an cp cn eq
      exact unique g.val (mem_filter.mp hg).2 b hb a c ap (an.trans_le hi) cp (cn.trans_le hi) eq
    · intro g hg c
      let k := min c.val (X-1)
      have hx : k < X := by dsimp [k]; omega
      have L : ((B g.val).filter (fun b => b ≤ k)).card ≤ leftCount c (B g.val) := by
        apply card_le_card
        intro b hb
        exact mem_filter.mpr ⟨(mem_filter.mp hb).1, (mem_filter.mp hb).2.trans (min_le_left _ _)⟩
      have R : ((B g.val).filter (fun b => b ≤ X-1-k)).card ≤ rightCount c (B g.val) := by
        apply card_le_card
        intro b hb
        obtain ⟨inB,bt⟩ := mem_filter.mp hb
        refine mem_filter.mpr ⟨inB,?_⟩
        have := c.isLt
        dsimp [k] at bt; omega
      have floorBound := lower g.val (mem_filter.mp hg).2 k hx
      omega
    · rw [total]
      exact (Nat.mul_le_mul_left K hi).trans_lt surplus


  /- Odd-divisor sieving certifies the uniqueness premise independently of the
  upper coordinate bound. The remaining interval inputs are integer counts. -/
  have sieved_interval {X Y n : ℕ} [NeZero n] (start : 3 < X) (lo : X ≤ n) (hi : n ≤ Y)
      (G : Finset ℕ) (B : ℕ → Finset ℕ) (floor : ℕ → ℕ)
      (gsmall : ∀ g ∈ G, g < X)
      (legs : ∀ g ∈ G, ∀ b ∈ B g, 0 < b ∧ b < g)
      (sieved : ∀ g ∈ G, ∀ b ∈ B g, ∀ q : ℕ, Nat.Prime q → q≠2 →
        q^2 ≤ 2*g^2 → ¬q ∣ g^2+b^2)
      (lower : ∀ g ∈ G, ∀ k < X, floor g ≤
        (((B g).filter (fun b => b ≤ k)).card - 2*((Y-g+1)/2)
         + (((B g).filter (fun b => b ≤ X-1-k)).card - 2*((Y-g+1)/2))) - 3)
      (surplus : K*Y < ∑ g ∈ G, floor g)
      (p : Equiv.Perm (Fin n)) (turn : Fin.revPerm * p * Fin.revPerm = p) :
      ∃ x : Fin n, ∃ s : Finset (Fin n), (∀ y ∈ s, legal x y) ∧
        K*s.card < ∑ y ∈ s, (colors (p * Equiv.swap x y) \ colors p).card := by
    apply interval start lo hi G B floor gsmall legs _ lower surplus p turn
    intro g hg b hb a c ap _ cp _ eq
    obtain ⟨bp,bg⟩ := legs g hg b hb
    exact H2PrimeLegs.unique bp bg (sieved g hg b hb) ap cp eq
  let : NeZero N := ⟨by omega⟩
  obtain ⟨x, ys, ok, gain⟩ :=
    sieved_interval size le_rfl le_rfl S T f small shortLegs avoid cost budget σ sym
  by_contra no
  apply gain.not_ge
  calc
    _ ≤ ∑ _y ∈ ys, K := by
      refine sum_le_sum ?_
      intro y hy
      exact Nat.le_of_not_gt (fun many => no ⟨x,y,(ok y hy).1,(ok y hy).2,many⟩)
    _ = _ := by simp [Nat.mul_comm]

/- Six new distances suffice, and this bound needs no parity restriction. -/
set_option maxHeartbeats 1500000 in
theorem six (abundance :
    ∀ s j : ℕ, (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) → 2010 ≤ j → j < 4200 →
      let g := (30*j+5)*s
      g < 790000 →
      let B := (Ico 1 g).filter (fun b =>
        ∀ q ∈ range (2*g+1), Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
      105*g ≤ 1000*B.card)
    (balance :
    ∀ s j : ℕ, (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) → 2010 ≤ j → j < 4200 →
      let g := (30*j+5)*s
      g < 790000 →
      let B := (Ico 1 g).filter (fun b =>
        ∀ q ∈ range (2*g+1), Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
      ∀ k ≤ g, 1000*(B.filter (fun b => g-k < b)).card ≤
        1000*(B.filter (fun b => b ≤ k)).card + 2*g)
    (n : ℕ) (lo : 63814 ≤ n) (hi : n ≤ 790000)
    (σ : Equiv.Perm (Fin n)) (turn : Fin.revPerm * σ * Fin.revPerm = σ) :
    ∃ x y : Fin n, x ≠ y ∧
      (∀ i : Fin n, (i = x ∨ i = y) → ¬ (i.rev = x ∨ i.rev = y)) ∧
      let D := fun τ : Equiv.Perm (Fin n) =>
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
          (fun p => ((p.1 : ℤ) - p.2)^2 + ((τ p.1 : ℤ) - τ p.2)^2)
      6 ≤ (D (σ * Equiv.swap x y) \ D σ).card := by
  obtain ⟨s,hs,hmin,hmax⟩ : ∃ s : ℕ, (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) ∧
      63000*s ≤ n ∧ n ≤ 126000*s := by
    by_cases h : n ≤ 126000
    · exact ⟨1,by omega⟩
    by_cases h' : n ≤ 252000
    · exact ⟨2,by omega⟩
    by_cases h'' : n ≤ 504000
    · exact ⟨4,by omega⟩
    exact ⟨8,by omega⟩
  let a := (n-1-5*s)/(30*s)
  let row (i : ℕ) := (30*(a-i)+5)*s
  have sp : 0 < s := by omega
  have top : (30*a+5)*s < n ∧ n ≤ (30*a+5)*s + 30*s := by
    have d := Nat.div_add_mod (n-1-5*s) (30*s)
    have r := Nat.mod_lt (n-1-5*s) (show 0 < 30*s by omega)
    rw [show (30*a+5)*s = (30*s)*a + 5*s by ring]
    unfold a
    omega
  have ab : 2099 ≤ a ∧ a < 4200 := by
    constructor
    · by_contra! h
      have m := Nat.mul_le_mul_right s (show 30*a+5 ≤ 62945 by omega)
      omega
    · by_contra! h
      have m := Nat.mul_le_mul_right s (show 126000 ≤ 30*a+5 by omega)
      omega
  have roweq (i : ℕ) (hi' : i < 90) : row i + 30*s*i = (30*a+5)*s := by
    have e : a-i+i=a := by omega
    unfold row
    linear_combination 30*s*e
  have uniq : Set.InjOn row (↑(range 90) : Set ℕ) := by
    intro i hi' j hj e
    have l := roweq i (mem_range.mp hi')
    have r := roweq j (mem_range.mp hj)
    exact Nat.eq_of_mul_eq_mul_left (show 0 < 30*s by omega)
      (show 30*s*i = 30*s*j by omega)
  let G := (range 90).image row
  let T (g : ℕ) := (Ico 1 g).filter (fun b =>
      ∀ q ∈ range (2*g+1), Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
  let f (g : ℕ) := 103*g/1000 - 2*(n-g) - 5
  have small (g : ℕ) (hg : g ∈ G) : g < n := by
    obtain ⟨i,m,rfl⟩ := mem_image.mp hg
    have e := roweq i (mem_range.mp m)
    omega
  apply sweep (K := 5) (by omega) G T f small _ _ _ _ σ turn
  · intro g _ b hb
    exact mem_Ico.mp (mem_filter.mp hb).1
  · intro g _ b hb q prime odd bound
    have qle : q ≤ 2*g := by nlinarith
    exact (mem_filter.mp hb).2 q (mem_range.mpr (by omega)) prime odd bound
  · intro g hg k hk
    have gn := small g hg
    have gu : g < 790000 := by omega
    have idx : ∃ j, 2010 ≤ j ∧ j < 4200 ∧ g = (30*j+5)*s := by
      obtain ⟨i,m,rfl⟩ := mem_image.mp hg
      have := mem_range.mp m
      exact ⟨a-i,by omega,by omega,rfl⟩
    obtain ⟨j,hj,hj',ge⟩ := idx
    let x := min k g
    have many : 105*g ≤ 1000*(T g).card := by
      rw [ge] at gu ⊢
      exact abundance s j hs hj hj' gu
    have bal : 1000*((T g).filter (fun b => g-x < b)).card ≤
        1000*((T g).filter (fun b => b ≤ x)).card + 2*g := by
      have hx : x ≤ g := min_le_right _ _
      rw [ge] at gu hx ⊢
      exact balance s j hs hj hj' gu x hx
    have split : ((T g).filter (fun b => b ≤ g-x)).card +
        ((T g).filter (fun b => g-x < b)).card = (T g).card := by
      simpa only [not_le] using card_filter_add_card_filter_not
        (s := T g) (fun b => b ≤ g-x)
    have L : ((T g).filter (fun b => b ≤ x)).card ≤
        ((T g).filter (fun b => b ≤ k)).card := by
      apply card_le_card
      exact fun _ h => mem_filter.mpr ⟨(mem_filter.mp h).1,
        (mem_filter.mp h).2.trans (min_le_left _ _)⟩
    have R : ((T g).filter (fun b => b ≤ g-x)).card ≤
        ((T g).filter (fun b => b ≤ n-1-k)).card := by
      apply card_le_card
      intro b h
      obtain ⟨m,e⟩ := mem_filter.mp h
      exact mem_filter.mpr ⟨m,by unfold x at e; omega⟩
    unfold f
    omega
  · change 5*n < ∑ g ∈ (range 90).image row, f g
    rw [sum_image uniq]
    have bound : ∑ _i ∈ range 90, 103*n ≤
        ∑ i ∈ range 90, (1000*f (row i) + 63090*s*(i+1) + 6000) := by
      apply sum_le_sum
      intro i m
      have eq := roweq i (mem_range.mp m)
      rw [show 63090*s*(i+1) = 2103*(30*s*i)+63090*s by ring]
      unfold f
      omega
    have ids : ∑ i ∈ range 90, (i+1) = 4095 := by
      rw [sum_add_distrib, Finset.sum_range_id, sum_const, card_range]
      decide
    rw [sum_const, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ids,
      sum_const, card_range, smul_eq_mul, smul_eq_mul] at bound
    omega

/-- At least 10.5 percent of the short legs survive. -/
def H1 : Prop :=
  ∀ s j : ℕ, (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) → 2010 ≤ j → j < 4200 →
    let g := (30*j+5)*s
    g < 790000 →
    let B := (Ico 1 g).filter (fun b =>
      ∀ q ∈ range (2*g+1), Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
    105*g ≤ 1000*B.card

/-- A terminal segment has at most 0.2 percent of g more survivors
than the initial segment of the same length. -/
def H2 : Prop :=
  ∀ s j : ℕ, (s = 1 ∨ s = 2 ∨ s = 4 ∨ s = 8) → 2010 ≤ j → j < 4200 →
    let g := (30*j+5)*s
    g < 790000 →
    let B := (Ico 1 g).filter (fun b =>
      ∀ q ∈ range (2*g+1), Nat.Prime q → q ≠ 2 → q^2 ≤ 2*g^2 → ¬ q ∣ g^2+b^2)
    ∀ k ≤ g, 1000*(B.filter (fun b => g-k < b)).card ≤
      1000*(B.filter (fun b => b ≤ k)).card + 2*g

theorem main : H1 → H2 → OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1.H4 := by
  intro many bal n _ hn hn' σ turn
  obtain ⟨x,y,ne,ok,gain⟩ := six many bal n hn hn' σ turn
  exact ⟨x,y,ne,ok,le_trans (by decide : 4 ≤ 6) gain⟩

end OMA.R_oeis_a320574_R1_H2_R1_H2_R1_H2_R1_H2_R1_H4_R1_H4_R1
