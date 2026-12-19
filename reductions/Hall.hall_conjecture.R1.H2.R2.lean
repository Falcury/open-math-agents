import OMAReductions.R_Hall_hall_conjecture_R1

-- Reduction Hall.hall_conjecture.R1.H2.R2 of step Hall.hall_conjecture.R1.H2
-- Credit: @Falcury

namespace OMA.R_Hall_hall_conjecture_R1_H2_R2

/- Write x = a²+b using the nearest square, and c = 2y−2a³−3ab.
   For a small nonzero gap, c is forced by rounding 3b²/(4a).
   Modulo four the obstruction 3b²−4ac is either 0 or 3. This gives
   different exclusion zones on the two sides of the square. -/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/691bc30d77ca1c749fffe7d0c127daec6f23e8a6/reductions/wp-marshall-hall-s-conjecture.R1.H2.R2.lean#L15-L18 (via LTS Wiki)
lemma cubic_gap_expansion (k a t : ℤ) :
    2 * ((2 * k ^ 3 + 3 * k * a + t) ^ 2 - 4 * (k ^ 2 + a) ^ 3) =
      (2 * k ^ 2 + 3 * a) * (4 * k * t - 3 * a ^ 2) + a ^ 3 + 2 * t ^ 2 := by
  ring

lemma nearest (x : ℕ) :
    ∃ a b : ℤ, 0 ≤ a ∧ -a ≤ b ∧ b ≤ a ∧ (x : ℤ) = a^2 + b := by
  let r := (x.sqrt : ℤ)
  have hlo : r^2 ≤ (x : ℤ) := by unfold r; exact_mod_cast Nat.sqrt_le' x
  have hhi : (x : ℤ) < (r+1)^2 := by unfold r; exact_mod_cast Nat.lt_succ_sqrt' x
  have hr : 0 ≤ r := by unfold r; positivity
  by_cases h : (x : ℤ) ≤ r^2 + r
  · exact ⟨r,x-r^2,hr,by omega,by omega,by ring⟩
  · refine ⟨r+1,x-(r+1)^2,by omega,?_,by omega,by ring⟩
    linarith

lemma correction (a b y : ℤ) (ha : 16 ≤ a) (hb : -a ≤ b) (hb' : b ≤ a)
    (hy : 0 < y) (hne : y^2 ≠ (a^2+b)^3) (hk : |8 * (y^2 - (a^2+b)^3)| < a) :
    let c := 2*y - 2*a^3 - 3*a*b
    1 ≤ c ∧ c ≤ a ∧ a ≤ b^2 := by
  intro c
  let T := 2*a^3 + 3*a*b
  let L := 3*a^2 + 4*b
  have ha0 : 0 < a := by omega
  have blo : 2*a^3 - 3*a^2 ≤ T := by
    unfold T
    nlinarith
  have a3 : 16*a^2 ≤ a^3 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  have a2 : 16*a ≤ a^2 := by nlinarith
  have hlo : a ≤ L := by unfold L; linarith
  have hhi : L ≤ 3*a^2 + 4*a := by unfold L; linarith
  have hs : b^2 ≤ a^2 := by nlinarith
  have hT : T + c = 2*y := by unfold T c; ring
  have h : |2 * (c * (T + 2*y) - b^2 * L)| < a := by
    convert! hk using 2
    unfold T L c
    ring
  rw [abs_lt] at h
  have hpos : 1 ≤ c := by
    by_contra! hneg
    have hc : c ≤ 0 := by omega
    by_cases hz : b = 0
    · have hcn : c ≠ 0 := by
        intro he
        apply hne
        have : y = a^3 := by unfold c at he; rw [hz] at he; linarith
        rw [this, hz]; ring
      rw [hz] at h
      nlinarith [mul_le_mul_of_nonneg_right (show c ≤ -1 by omega)
        (show 0 ≤ T + 2*y by linarith)]
    have hb2 : 1 ≤ b^2 := by nlinarith [sq_pos_of_ne_zero hz]
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hc (show 0 ≤ T + 2*y by linarith),
      mul_le_mul_of_nonneg_right hb2 (show 0 ≤ L by linarith)]
  have hstep : a*(T + 2*y) > a^2 * L + a := by
    have hdiff : 3 ≤ T + 2*y - a*L := by
      linarith [mul_le_mul_of_nonneg_left hhi ha0.le]
    nlinarith [mul_le_mul_of_nonneg_left hdiff ha0.le]
  refine ⟨hpos, ?_, ?_⟩
  · by_contra! hbig
    linarith [mul_le_mul_of_nonneg_right hbig.le (show 0 ≤ T + 2*y by linarith),
      mul_le_mul_of_nonneg_right hs (show 0 ≤ L by linarith)]
  · by_contra! hsmall
    linarith [mul_le_mul_of_nonneg_right hpos (show 0 ≤ T + 2*y by linarith),
      mul_le_mul_of_nonneg_right hsmall.le (show 0 ≤ L by linarith),
      mul_le_mul_of_nonneg_left hhi ha0.le]

lemma obstruction (a b c : ℤ) (ha : 16 ≤ a) (hb : -a ≤ b) (hb' : b ≤ a)
    (hc : 1 ≤ c) (hc' : c ≤ a) (hs : a ≤ b^2) :
    let s := 3*b^2 - 4*a*c
    |b^3 + 2*c^2 - (2*a^2 + 3*b)*s| < a →
    c = (3*b^2 + 2*a) / (4*a) ∧
      ((0 < b ∧ 6*a^2 - 4*a ≤ b^3) ∨ (b < 0 ∧ 2*a^2 - 4*a ≤ (-b)^3)) := by
  intro s h
  rw [abs_lt] at h
  have ha0 : 0 < a := by omega
  have ha2 : 16*a ≤ a^2 := by nlinarith
  have ha3 : 16*a^2 ≤ a^3 := by nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg a)]
  have hb2 : b^2 ≤ a^2 := by nlinarith
  have hc2 : c^2 ≤ a^2 := by nlinarith
  have hp : 0 < 2*a^2+3*b := by linarith
  have hr : -a ≤ s ∧ s ≤ a := by
    constructor
    · by_contra! hbad
      linarith [mul_le_mul_of_nonneg_left hbad.le hp.le,
        mul_le_mul_of_nonneg_right hb (sq_nonneg b), mul_le_mul_of_nonneg_left hb2 ha0.le,
        mul_le_mul_of_nonneg_left hb ha0.le, sq_nonneg c]
    · by_contra! hbad
      linarith [mul_le_mul_of_nonneg_left hbad.le hp.le,
        mul_le_mul_of_nonneg_right hb' (sq_nonneg b), mul_le_mul_of_nonneg_left hb2 ha0.le,
        mul_le_mul_of_nonneg_left hb ha0.le]
  constructor
  · symm
    rw [Int.ediv_eq_iff_of_pos (by positivity)]
    unfold s at hr
    constructor <;> linarith
  have hac : a*c ≤ b^2 := by unfold s at hr; linarith
  rcases le_or_gt 0 b with hsign|hsign
  · left
    have hpos : 0 < b := by nlinarith
    have hs0 : 0 < s := by
      by_contra! hn
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hp.le hn, mul_le_mul_of_nonneg_left hs hsign]
    have hs3 : 3 ≤ s := by
      rcases Int.even_or_odd b with ⟨t,ht⟩|⟨t,ht⟩
      · have : s = 4*(3*t^2 - a*c) := by unfold s; rw [ht]; ring
        omega
      · have : s = 4*(3*t^2 + 3*t - a*c)+3 := by unfold s; rw [ht]; ring
        omega
    refine ⟨hpos, ?_⟩
    by_contra! hn
    have hsmall : c^2 ≤ 6*b := by
      have hh := mul_le_mul_of_nonneg_right (show b^3 ≤ 6*a^2 by linarith) hsign
      have he := mul_self_le_mul_self (show 0 ≤ a*c by positivity) hac
      apply le_of_mul_le_mul_left _ (show 0 < a^2 by positivity)
      linarith
    linarith [mul_le_mul_of_nonneg_left hs3 hp.le]
  · right
    have hb4 : 4 ≤ -b := by nlinarith
    have hac2 : c ≤ -b := by
      apply le_of_mul_le_mul_left _ ha0
      nlinarith
    have hsn : s ≤ -1 := by
      by_contra! hn
      have hz := mul_nonneg hp.le (show 0 ≤ s by omega)
      nlinarith [mul_le_mul_of_nonneg_right hb4 (sq_nonneg b)]
    exact ⟨hsign, by linarith [mul_le_mul_of_nonneg_left hsn hp.le, sq_nonneg c]⟩

-- The residual estimate above the nearest square.
def H1 : Prop :=
  ∃ C : ℤ, 1 ≤ C ∧ ∀ a b : ℤ, 16 ≤ a → 0 < b → b ≤ a → 6*a^2 - 4*a ≤ b^3 →
    let c := (3*b^2 + 2*a) / (4*a)
    let r := b^3 + 2*c^2 - (2*a^2 + 3*b)*(3*b^2 - 4*a*c)
    2 ∣ 2*a^3 + 3*a*b + c → r ≠ 0 → a < C * |r|

-- The residual estimate below the nearest square.
def H2 : Prop :=
  ∃ C : ℤ, 1 ≤ C ∧ ∀ a b : ℤ, 16 ≤ a → -a ≤ b → b < 0 → 2*a^2 - 4*a ≤ (-b)^3 →
    let c := (3*b^2 + 2*a) / (4*a)
    let r := b^3 + 2*c^2 - (2*a^2 + 3*b)*(3*b^2 - 4*a*c)
    2 ∣ 2*a^3 + 3*a*b + c → r ≠ 0 → a < C * |r|

theorem main : H1 → H2 → OMA.R_Hall_hall_conjecture_R1.H2 := by
  rintro ⟨C,hC,above⟩ ⟨D,hD,below⟩
  let M := (8 * (C + D + 2)).toNat
  have hM : (M : ℤ) = 8 * (C + D + 2) := by unfold M; omega
  refine ⟨M, by omega, ?_⟩
  intro x y _ hy hne _
  obtain ⟨a,b,ha,hb,hb',hx⟩ := nearest x
  rw [hx] at hne ⊢
  let K := (y : ℤ)^2 - (a^2+b)^3
  have hk : K ≠ 0 := sub_ne_zero.mpr hne
  have hk1 : 1 ≤ |K| := by have := abs_pos.mpr hk; omega
  have hk8 : |8 * K| = 8 * |K| := by rw [abs_mul, abs_of_pos (by decide : (0 : ℤ) < 8)]
  have he : a < (M : ℤ) * |K| := by
    have hlo := mul_le_mul_of_nonneg_left hk1 (show (0 : ℤ) ≤ M by omega)
    rw [hM] at hlo ⊢
    by_cases h : a < 16
    · linarith
    by_cases ht : a ≤ |8 * K|
    · rw [hk8] at ht
      nlinarith
    let c := 2*(y : ℤ) - 2*a^3 - 3*a*b
    have ha16 : 16 ≤ a := by omega
    obtain ⟨hc,hc',hs⟩ := correction a b y ha16 hb hb' (by omega) hne (lt_of_not_ge ht)
    have hsum : 2*a^3 + 3*a*b + c = 2*(y : ℤ) := by unfold c; ring
    let R := fun t : ℤ => b^3 + 2*t^2 - (2*a^2 + 3*b)*(3*b^2 - 4*a*t)
    have hr : R c = 8*K := by
      have hh := cubic_gap_expansion a b c
      rw [hsum] at hh
      unfold R K
      linarith
    have hsmall : |R c| < a := by rw [hr]; omega
    obtain ⟨hcval, sides⟩ := obstruction a b c ha16 hb hb' hc hc' hs hsmall
    have hpar : 2 ∣ 2*a^3 + 3*a*b + c := ⟨y, hsum⟩
    have hn : R c ≠ 0 := hr.symm ▸ mul_ne_zero (by decide : (8 : ℤ) ≠ 0) hk
    have split : a < C * |R c| ∨ a < D * |R c| := by
      rw [hcval] at hpar hn ⊢
      rcases sides with ⟨hp,hw⟩ | ⟨hm,hw⟩
      · exact Or.inl (above a b ha16 hp hb' hw hpar hn)
      · exact Or.inr (below a b ha16 hb hm hw hpar hn)
    rw [hr, hk8] at split
    rcases split with h | h <;> nlinarith
  have he' : a+1 ≤ (M : ℤ) * |K| := by omega
  have hs := pow_le_pow_left₀ (show 0 ≤ a+1 by omega) he' 2
  rw [mul_pow, sq_abs] at hs
  change a^2+b < (M : ℤ)^2*K^2
  linarith

end OMA.R_Hall_hall_conjecture_R1_H2_R2
