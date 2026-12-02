import Mathlib

/-!
# Local obstructions for the four prime patterns in OEIS A341658

For each of the four parameterizations used in A341658.lean, count the residue classes for
which at least one of its three factors vanishes modulo a prime. The count proves that the
systems are admissible, a necessary condition for infinitely many simultaneous primes.
-/

namespace PrimePatterns

/-- Products of the three affine forms in each residue class, in order 11, 5, 7, 1 modulo 12. -/
def tripleProduct {R : Type*} [CommRing R] (i : Fin 4) (x : R) : R :=
  ![x*(6*x-1)*(12*x-1), (3*x+1)*(2*x+1)*(12*x+5),
    (2*x+1)*(3*x+2)*(12*x+7), x*(6*x+1)*(12*x+1)] i

def center {R : Type*} [CommRing R] (i : Fin 4) : R := ![-1,5,7,1] i

theorem cubic_identity {R : Type*} [CommRing R] (i : Fin 4) (x : R) :
    24 * tripleProduct i x =
      (12*x+center i)*((12*x+center i)-1)*((12*x+center i)+1) := by
  fin_cases i <;> simp [tripleProduct, center] <;> ring

def badResidues (q : ℕ) [NeZero q] (i : Fin 4) : Finset (ZMod q) :=
  Finset.univ.filter (fun x => tripleProduct i x = 0)

theorem large_moduli {q : ℕ} (hq : q.Prime) (hl : 3 < q) (i : Fin 4) :
    (@badResidues q ⟨hq.ne_zero⟩ i).card = 3 := by
  let : Fact q.Prime := ⟨hq⟩
  have h2 : (2 : ZMod q) ≠ 0 := by
    intro he
    have := (ZMod.natCast_eq_zero_iff 2 q).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 2) this
    omega
  have h3 : (3 : ZMod q) ≠ 0 := by
    intro he
    have := (ZMod.natCast_eq_zero_iff 3 q).mp (by simpa using he)
    have := Nat.le_of_dvd (by decide : 0 < 3) this
    omega
  have h12 : (12 : ZMod q) ≠ 0 := by
    rw [show (12 : ZMod q) = 2*2*3 by norm_num]; exact mul_ne_zero (mul_ne_zero h2 h2) h3
  have h24 : (24 : ZMod q) ≠ 0 := by
    rw [show (24 : ZMod q) = 2*12 by norm_num]; exact mul_ne_zero h2 h12
  let c : ZMod q := center i
  let roots : Finset (ZMod q) := {0,1,-1}
  let f (z : ZMod q) := (z-c)/12
  have hf : Function.Injective f := by
    intro x y he
    have he' : (x-c)/12 = (y-c)/12 := he
    field_simp [h12] at he'
    linear_combination he'
  have eqRoots : badResidues q i = roots.image f := by
    ext x
    simp only [badResidues, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    have h := cubic_identity i x
    change 24 * tripleProduct i x = (12*x+c)*((12*x+c)-1)*((12*x+c)+1) at h
    constructor
    · intro he
      refine ⟨12*x+c, ?_, ?_⟩
      · rw [he,mul_zero] at h
        rcases mul_eq_zero.mp h.symm with hab | hneg
        · rcases mul_eq_zero.mp hab with h0 | h1
          · simp [roots,h0]
          · simp [roots,sub_eq_zero.mp h1]
        · have hn : 12*x+c = -1 := eq_neg_of_add_eq_zero_left hneg
          simp [roots,hn]
      · dsimp [f]; field_simp [h12]; ring
    · rintro ⟨z,hz,rfl⟩
      have es : 12*f z + c = z := by dsimp [f]; field_simp [h12]; ring
      rw [es] at h
      have hz' : z = 0 ∨ z = 1 ∨ z = -1 := by simpa [roots] using hz
      rcases hz' with rfl | rfl | rfl <;> simpa [h24] using h
  rw [eqRoots, Finset.card_image_of_injective _ hf]
  have hne : (1 : ZMod q) ≠ -1 := by intro he; apply h2; linear_combination he
  simp [roots, hne]

theorem local_count {q : ℕ} (hq : q.Prime) (i : Fin 4) :
    (@badResidues q ⟨hq.ne_zero⟩ i).card = if q ≤ 3 then 1 else 3 := by
  by_cases h : q ≤ 3
  · rw [if_pos h]
    have hc : q = 2 ∨ q = 3 := by have := hq.two_le; omega
    rcases hc with rfl | rfl
    · exact (by decide : ∀ j : Fin 4, (badResidues 2 j).card = 1) i
    · exact (by decide : ∀ j : Fin 4, (badResidues 3 j).card = 1) i
  · rw [if_neg h]; exact large_moduli hq (by omega) i

/-- Each of the four triples has a surviving parameter modulo every prime. -/
theorem admissible {q : ℕ} (hq : q.Prime) (i : Fin 4) :
    ∃ x : ZMod q, tripleProduct i x ≠ 0 := by
  let : NeZero q := ⟨hq.ne_zero⟩
  by_contra! h
  have hall : badResidues q i = Finset.univ := by
    ext x; simp [badResidues, h x]
  have hc := local_count hq i
  rw [hall, Finset.card_univ, ZMod.card] at hc
  have := hq.two_le
  split_ifs at hc <;> omega


/-- Shift the parameter of the 11 mod 12 family by one to avoid subtraction in ℕ. -/
def offset (i : Fin 4) : ℕ := ![11, 5, 7, 1] i

def shift (i : Fin 4) : ℕ := if i = 0 then 1 else 0

private theorem last_ne_zero (i : Fin 4) {q : ℕ} (x : ZMod q)
    (h : tripleProduct i (x + (shift i : ℕ)) ≠ 0) :
    12*x + (offset i : ℕ) ≠ 0 := by
  intro he
  apply h
  fin_cases i <;> simp [offset] at he <;> simp [tripleProduct, shift]
  all_goals first | rw [he]; simp | rw [show 12*(x+1)-1 = 12*x+11 by ring, he]; simp

/-- For every finite set of sieving primes there are arbitrarily large prime
values of the last form for which both other forms avoid every sieving prime.
The two remaining values can still be composite. -/
theorem prime_after_finite_sieve (i : Fin 4) (S : Finset ℕ) (hS : ∀ q ∈ S, q.Prime)
    (B : ℕ) : ∃ t > B, (12*t + offset i).Prime ∧
        ∀ q ∈ S, tripleProduct i ((t : ZMod q) + (shift i : ℕ)) ≠ 0 := by
  classical
  have pick (q : ℕ) (hq : q ∈ S) : ∃ a : ℕ,
      tripleProduct i ((a : ZMod q) + (shift i : ℕ)) ≠ 0 := by
    let : NeZero q := ⟨(hS q hq).ne_zero⟩
    obtain ⟨x, hx⟩ := admissible (hS q hq) i
    exact ⟨(x - (shift i : ℕ)).val, by simpa using hx⟩
  let a (q : ℕ) := if h : q ∈ S then (pick q h).choose else 0
  have ha (q : ℕ) (hq : q ∈ S) :
      tripleProduct i ((a q : ZMod q) + (shift i : ℕ)) ≠ 0 := by
    simpa [a, hq] using (pick q hq).choose_spec
  let M := ∏ q ∈ S, q
  have hn : M ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hS q hq).ne_zero)
  obtain ⟨b, hb⟩ := Nat.chineseRemainderOfFinset a id S
    (fun q hq => (hS q hq).ne_zero) (fun q hq r hr hne =>
      (Nat.coprime_primes (hS q hq) (hS r hr)).mpr hne)
  have good (q : ℕ) (hq : q ∈ S) :
      tripleProduct i ((b : ZMod q) + (shift i : ℕ)) ≠ 0 := by
    rw [(ZMod.natCast_eq_natCast_iff b (a q) q).mpr (hb q hq)]
    exact ha q hq
  let c := offset i
  have hc : c.Coprime 12 := by fin_cases i <;> decide
  have hunit : (12*b+c).Coprime (12*M) := by
    apply Nat.Coprime.mul_right
    · simpa only [add_comm (12*b) c, Nat.coprime_add_mul_left_left] using hc
    · apply Nat.Coprime.prod_right
      intro q hq
      apply Nat.Coprime.symm
      rw [(hS q hq).coprime_iff_not_dvd]
      intro hd
      apply last_ne_zero i (b : ZMod q) (good q hq)
      simpa [c] using (ZMod.natCast_eq_zero_iff (12*b+c) q).mpr hd
  obtain ⟨p,hp,hprime,hclass⟩ := Nat.forall_exists_prime_gt_and_modEq
    (12*(B+b)+c) (mul_ne_zero (by decide : (12:ℕ) ≠ 0) hn) hunit
  obtain ⟨j,hj⟩ := (Nat.modEq_iff_dvd' (show 12*b+c ≤ p by omega)).mp hclass.symm
  let t := b+M*j
  have he : p = 12*t+c := by
    dsimp [t]
    rw [show 12*(b+M*j)+c = (12*M)*j + (12*b+c) by ring, ← hj]
    omega
  refine ⟨t, by omega, he ▸ hprime, ?_⟩
  intro q hq
  have hd : q ∣ M := Finset.dvd_prod_of_mem id hq
  have hx : (M : ZMod q) = 0 := (ZMod.natCast_eq_zero_iff M q).mpr hd
  simpa [t, hx] using good q hq


/-- The exact number of parameter classes surviving a squarefree sieve period. -/
theorem squarefree_sieve_count {ι : Type*} [Fintype ι] (q : ι → ℕ)
    (prime : ∀ j, (q j).Prime) (distinct : Function.Injective q) (i : Fin 4) :
    Nat.card {x : ZMod (∏ j, q j) // IsUnit (tripleProduct i x)} =
      ∏ j, (q j - if q j ≤ 3 then 1 else 3) := by
  classical
  let (j : ι) : Fact (q j).Prime := ⟨prime j⟩
  let : NeZero (∏ j, q j) := ⟨Finset.prod_ne_zero_iff.mpr (fun j _ => (prime j).ne_zero)⟩
  let e := ZMod.prodEquivPi q (fun a b hab =>
    (Nat.coprime_primes (prime a) (prime b)).mpr (distinct.ne hab))
  have mapped (x : ZMod (∏ j, q j)) (j : ι) :
      e (tripleProduct i x) j = tripleProduct i (e x j) := by
    let f := (Pi.evalRingHom (fun j => ZMod (q j)) j).comp e.toRingHom
    change f (tripleProduct i x) = tripleProduct i (f x)
    fin_cases i <;> simp [tripleProduct, map_ofNat]
  have pred (x : ZMod (∏ j, q j)) :
      IsUnit (tripleProduct i x) ↔ ∀ j, tripleProduct i (e x j) ≠ 0 := by
    rw [← isUnit_map_iff e (tripleProduct i x), Pi.isUnit_iff]
    exact forall_congr' (fun j => by rw [mapped, isUnit_iff_ne_zero])
  let equiv : {x : ZMod (∏ j, q j) // IsUnit (tripleProduct i x)} ≃
      (∀ j, {x : ZMod (q j) // tripleProduct i x ≠ 0}) :=
    (Equiv.subtypeEquiv e.toEquiv pred).trans Equiv.subtypePiEquivPi
  rw [Nat.card_congr equiv, Nat.card_eq_fintype_card, Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro j _
  rw [Fintype.card_subtype_compl (fun x : ZMod (q j) => tripleProduct i x = 0), ZMod.card]
  have hc : Fintype.card {x : ZMod (q j) // tripleProduct i x = 0} =
      (badResidues (q j) i).card := Fintype.card_of_subtype _ (fun x => by simp [badResidues])
  rw [hc, local_count (prime j)]


/-- The factor indexed by the odd candidate 2(k+2)+1. Composite indices contribute one. -/
noncomputable def oddSieveFactor (k : ℕ) : ℝ :=
  let p := 2*(k+2)+1
  let x := (p : ℝ)
  if p.Prime then x^2*(x-3)/(x-1)^3 else 1

/-- Normalize the surviving residue fraction by the fraction for three independent forms. -/
noncomputable def normalizedLocal (q : ℕ) [NeZero q] (i : Fin 4) : ℝ :=
  (1 - ((badResidues q i).card : ℝ) / q) / (1 - 1 / (q : ℝ))^3

theorem small_normalization (i : Fin 4) :
    normalizedLocal 2 i * normalizedLocal 3 i = 9 := by
  norm_num [normalizedLocal, local_count Nat.prime_two i, local_count Nat.prime_three i]

theorem odd_normalization (k : ℕ) (hp : (2*(k+2)+1).Prime) (i : Fin 4) :
    @normalizedLocal (2*(k+2)+1) ⟨hp.ne_zero⟩ i = oddSieveFactor k := by
  have hc := local_count hp i
  rw [if_neg (by omega)] at hc
  unfold normalizedLocal oddSieveFactor
  dsimp only
  rw [hc, if_pos hp]
  push_cast
  have hpos : 0 < (2*((k:ℝ)+2)+1) := by positivity
  have hone : 2*((k:ℝ)+2)+1-1 ≠ 0 := by
    have hk : 0 ≤ (k:ℝ) := by positivity
    linarith
  field_simp

private noncomputable def lowerFactor (k : ℕ) : ℝ :=
  ((k:ℝ)+1)*((k:ℝ)+3)/((k:ℝ)+2)^2

private theorem factor_bounds (k : ℕ) :
    0 ≤ lowerFactor k ∧ lowerFactor k ≤ oddSieveFactor k ∧ oddSieveFactor k ≤ 1 := by
  have hk : 0 ≤ (k:ℝ) := by positivity
  have hpos : 0 < (k:ℝ)+2 := by positivity
  refine ⟨by unfold lowerFactor; positivity, ?_⟩
  unfold oddSieveFactor lowerFactor
  dsimp only
  split_ifs
  · push_cast
    constructor
    · apply (div_le_div_iff₀ (by positivity) (pow_pos (by linarith) 3)).2
      nlinarith only [sq_nonneg (k:ℝ), hk, mul_nonneg (sq_nonneg (k:ℝ)) hk]
    · apply (div_le_iff₀ (pow_pos (by linarith) 3)).2
      nlinarith
  · constructor
    · apply (div_le_iff₀ (sq_pos_of_pos hpos)).2
      nlinarith
    · rfl

/-- The initial factor nine is the product of the normalized factors at 2 and 3. -/
noncomputable def singularPartial (N : ℕ) : ℝ :=
  9 * ∏ k ∈ Finset.range N, oddSieveFactor k

private theorem partial_nonneg (N : ℕ) : 0 ≤ singularPartial N := by
  apply mul_nonneg (by norm_num : (0:ℝ) ≤ 9)
  exact Finset.prod_nonneg (fun k _ => (factor_bounds k).1.trans (factor_bounds k).2.1)

private theorem partial_succ (n : ℕ) :
    singularPartial (n+1) = singularPartial n * oddSieveFactor n := by
  simp [singularPartial, Finset.prod_range_succ, mul_assoc]

private noncomputable def lowerPartial (N : ℕ) : ℝ :=
  singularPartial N * (((N:ℝ)+1)/((N:ℝ)+2))

private theorem lower_le_partial (N : ℕ) : lowerPartial N ≤ singularPartial N := by
  apply mul_le_of_le_one_right (partial_nonneg N)
  apply (div_le_iff₀ (by positivity)).2
  linarith

private theorem lower_mono : Monotone lowerPartial := by
  apply monotone_nat_of_le_succ
  intro n
  unfold lowerPartial
  rw [partial_succ]
  push_cast
  calc
    _ = singularPartial n * lowerFactor n * (((n:ℝ)+1+1)/((n:ℝ)+1+2)) := by
      unfold lowerFactor
      field_simp
      ring
    _ ≤ _ := by
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (factor_bounds n).2.1 (partial_nonneg n)) (by positivity)

/-- Each finite truncation gives a certified interval for the common normalized product. -/
theorem singular_truncations : ∃ C : ℝ,
    Filter.Tendsto singularPartial Filter.atTop (nhds C) ∧
    ∀ n : ℕ, C ∈ Set.Icc (singularPartial n * (((n:ℝ)+1)/((n:ℝ)+2))) (singularPartial n) := by
  have anti : Antitone singularPartial := antitone_nat_of_succ_le fun n => by
    rw [partial_succ]
    exact mul_le_of_le_one_right (partial_nonneg n) (factor_bounds n).2.2
  have hb : BddBelow (Set.range singularPartial) :=
    ⟨0, by rintro x ⟨n,rfl⟩; exact partial_nonneg n⟩
  refine ⟨_, tendsto_atTop_ciInf anti hb, fun n => ⟨le_ciInf ?_, ciInf_le hb n⟩⟩
  intro m
  rcases le_total m n with h|h
  · exact (lower_le_partial n).trans (anti h)
  · exact (lower_mono h).trans (lower_le_partial m)

/-- All four systems have the same normalized local product. Its limit is positive. -/
theorem singular_limit : ∃ C ∈ Set.Icc (9/2 : ℝ) 9,
    Filter.Tendsto singularPartial Filter.atTop (nhds C) := by
  obtain ⟨C,hC,h⟩ := singular_truncations
  exact ⟨C, by convert h 0 using 1; norm_num [singularPartial], hC⟩


private def weightNum (k : ℕ) : ℕ :=
  let p := 2*(k+2)+1
  if p.Prime then p^2*(2*k+2) else 1

private def weightDen (k : ℕ) : ℕ :=
  let p := 2*(k+2)+1
  if p.Prime then (2*(k+2))^3 else 1

private theorem factor_ratio (k : ℕ) :
    oddSieveFactor k = (weightNum k : ℝ) / (weightDen k : ℝ) := by
  unfold oddSieveFactor weightNum weightDen
  dsimp only
  split_ifs
  · push_cast
    congr 1 <;> ring
  · norm_num

private theorem den_pos (k : ℕ) : 0 < weightDen k := by
  unfold weightDen
  dsimp only
  split_ifs
  · exact pow_pos (by omega) _
  · decide

/-- Round down at each multiplication, keeping all intermediate integers small. -/
private def scaledPartial : ℕ → ℕ
  | 0 => 9000000000
  | n+1 => scaledPartial n * weightNum n / weightDen n

private theorem scaled_step (n : ℕ) :
    (scaledPartial (n+1) : ℝ) ≤ scaledPartial n * oddSieveFactor n ∧
    scaledPartial n * oddSieveFactor n < (scaledPartial (n+1) : ℝ) + 1 := by
  rw [factor_ratio, ← mul_div_assoc]
  have hd : (0 : ℝ) < weightDen n := by exact_mod_cast den_pos n
  let a := scaledPartial n * weightNum n
  have he := Nat.div_add_mod a (weightDen n)
  have hr := Nat.mod_lt a (den_pos n)
  have ha : scaledPartial (n+1) * weightDen n ≤ a := Nat.div_mul_le_self _ _
  have hb : a < (scaledPartial (n+1) + 1) * weightDen n := by
    change a < (a / weightDen n + 1) * weightDen n
    rw [add_mul, one_mul, Nat.mul_comm (a / _) _]
    omega
  exact ⟨(le_div_iff₀ hd).2 (by exact_mod_cast ha), (div_lt_iff₀ hd).2 (by exact_mod_cast hb)⟩

private theorem scaled_bounds (n : ℕ) :
    (scaledPartial n : ℝ) ≤ 1000000000 * singularPartial n ∧
    1000000000 * singularPartial n ≤ scaledPartial n + (n:ℝ) := by
  induction n with
  | zero => norm_num [scaledPartial, singularPartial]
  | succ n ih =>
    rw [partial_succ, ← mul_assoc]
    have hn := (factor_bounds n).1.trans (factor_bounds n).2.1
    have hs := scaled_step n
    refine ⟨hs.1.trans (mul_le_mul_of_nonneg_right ih.1 hn), ?_⟩
    have hmul := mul_le_mul_of_nonneg_right ih.2 hn
    have ht := mul_le_of_le_one_right (show (0:ℝ) ≤ n by positivity) (factor_bounds n).2.2
    rw [add_mul] at hmul
    push_cast
    linarith [hs.2]

private def row0 : Array ℕ := #[9000000000, 7031250000, 6380208333, 6380208333, 6176041666, 6040225934, 6040225934, 5966492707, 5909201281, 5909201281, 5871464082, 5871464082, 5871464082, 5848461808, 5828533715, 5828533715, 5828533715, 5814791887, 5814791887, 5803707439, 5793680517, 5793680517, 5785347369, 5785347369, 5785347369]
private def row1 : Array ℕ := #[5778846423, 5778846423, 5778846423, 5773633637, 5768768816, 5768768816, 5768768816, 5764755703, 5764755703, 5761192646, 5757827751, 5757827751, 5757827751, 5754964319, 5754964319, 5752375791, 5752375791, 5752375791, 5750130457, 5750130457, 5750130457, 5750130457, 5748245671, 5748245671, 5746509700]
private def row2 : Array ℕ := #[5744841860, 5744841860, 5743298346, 5741812041, 5741812041, 5740430665, 5740430665, 5740430665, 5740430665, 5740430665, 5740430665, 5740430665, 5739340188, 5739340188, 5738316145, 5738316145, 5738316145, 5737380843, 5736472667, 5736472667, 5736472667, 5736472667, 5736472667, 5735683453, 5734915296]
private def row3 : Array ℕ := #[5734915296, 5734915296, 5734205307, 5734205307, 5734205307, 5733547121, 5733547121, 5732920407, 5732920407, 5732920407, 5732336800, 5732336800, 5732336800, 5731792000, 5731259312, 5731259312, 5731259312, 5731259312, 5731259312, 5730781358, 5730313366, 5730313366, 5729864349, 5729424407, 5729424407]
private def row4 : Array ℕ := #[5729424407, 5729424407, 5729424407, 5729424407, 5729033412, 5729033412, 5729033412, 5729033412, 5729033412, 5729033412, 5728683628, 5728683628, 5728346155, 5728014605, 5728014605, 5727694423, 5727694423, 5727694423, 5727390221, 5727091090, 5727091090, 5727091090, 5727091090, 5727091090, 5726815456]
private def row5 : Array ℕ := #[5726815456, 5726815456, 5726552620, 5726552620, 5726552620, 5726301711, 5726301711, 5726301711, 5726061935, 5725825712, 5725825712, 5725825712, 5725599670, 5725599670, 5725380056, 5725163558, 5725163558, 5725163558, 5725163558, 5725163558, 5724961659, 5724961659, 5724961659, 5724961659, 5724961659]
private def row6 : Array ℕ := #[5724961659, 5724961659, 5724777837, 5724777837, 5724598739, 5724421938, 5724421938, 5724249594, 5724249594, 5724249594, 5724249594, 5724249594, 5724249594, 5724249594, 5724091582, 5724091582, 5724091582, 5723939173, 5723939173, 5723939173, 5723939173, 5723939173, 5723795458, 5723653395, 5723653395]
private def row7 : Array ℕ := #[5723514549, 5723514549, 5723514549, 5723380326, 5723380326, 5723380326, 5723380326, 5723251915, 5723251915, 5723251915, 5723127619, 5723127619, 5723127619, 5723007243, 5723007243, 5722889380, 5722889380, 5722889380, 5722775139, 5722775139, 5722775139, 5722775139, 5722665473, 5722665473, 5722557994]
private def row8 : Array ℕ := #[5722557994, 5722557994, 5722557994, 5722454694, 5722454694, 5722454694, 5722454694, 5722454694, 5722356283, 5722258809, 5722258809, 5722258809, 5722258809, 5722258809, 5722165821, 5722073694, 5722073694, 5722073694, 5721984077, 5721984077, 5721896077, 5721896077, 5721896077, 5721810422, 5721810422]
private def row9 : Array ℕ := #[5721810422, 5721810422, 5721727749, 5721727749, 5721646510, 5721565975, 5721565975, 5721486818, 5721486818, 5721486818, 5721486818, 5721486818, 5721486818, 5721411589, 5721411589, 5721411589, 5721411589, 5721338819, 5721338819, 5721267234, 5721267234, 5721267234, 5721267234, 5721197933, 5721197933]
private def row10 : Array ℕ := #[5721129734, 5721129734, 5721129734, 5721063138, 5721063138, 5721063138, 5721063138, 5721063138, 5721063138, 5720999583, 5720936515, 5720936515, 5720936515, 5720936515, 5720936515, 5720936515, 5720936515, 5720936515, 5720936515, 5720877584, 5720877584, 5720877584, 5720819943, 5720819943, 5720819943]
private def row11 : Array ℕ := #[5720819943, 5720819943, 5720764358, 5720764358, 5720764358, 5720709955, 5720709955, 5720709955, 5720656697, 5720603812, 5720603812, 5720603812, 5720552025, 5720552025, 5720552025, 5720552025, 5720552025, 5720501991, 5720501991, 5720501991, 5720452967, 5720452967, 5720452967, 5720404923, 5720357199]
private def row12 : Array ℕ := #[5720357199, 5720357199, 5720310417, 5720310417, 5720310417, 5720264548, 5720264548, 5720219274, 5720174293, 5720174293, 5720174293, 5720174293, 5720174293, 5720174293, 5720131010, 5720131010, 5720131010, 5720131010, 5720131010, 5720089070, 5720047392, 5720047392, 5720006229, 5720006229, 5720006229]
private def row13 : Array ℕ := #[5719965821, 5719965821, 5719965821, 5719926147, 5719886713, 5719886713, 5719886713, 5719886713, 5719886713, 5719886713, 5719848676, 5719848676, 5719811088, 5719811088, 5719811088, 5719774159, 5719774159, 5719774159, 5719774159, 5719738082, 5719738082, 5719738082, 5719738082, 5719738082, 5719703029]
private def row14 : Array ℕ := #[5719703029, 5719703029, 5719703029, 5719668765, 5719668765, 5719668765, 5719668765, 5719668765, 5719635449, 5719635449, 5719635449, 5719635449, 5719602864, 5719602864, 5719602864, 5719570811, 5719570811, 5719570811, 5719539278, 5719539278, 5719508084, 5719508084, 5719508084, 5719508084, 5719477552]
private def row15 : Array ℕ := #[5719477552, 5719477552, 5719447503, 5719447503, 5719417770, 5719417770, 5719417770, 5719417770, 5719388654, 5719388654, 5719359839, 5719359839, 5719359839, 5719359839, 5719359839, 5719359839, 5719359839, 5719332042, 5719332042, 5719332042, 5719332042, 5719332042, 5719304939, 5719304939, 5719304939]
private def row16 : Array ℕ := #[5719304939, 5719304939, 5719304939, 5719278636, 5719252463, 5719252463, 5719252463, 5719252463, 5719252463, 5719226925, 5719201511, 5719201511, 5719176343, 5719151296, 5719151296, 5719151296, 5719151296, 5719151296, 5719126844, 5719126844, 5719126844, 5719126844, 5719126844, 5719126844, 5719126844]
private def row17 : Array ℕ := #[5719103189, 5719103189, 5719079755, 5719056430, 5719056430, 5719033321, 5719033321, 5719033321, 5719033321, 5719033321, 5719033321, 5719033321, 5719010945, 5719010945, 5718988772, 5718966700, 5718966700, 5718944827, 5718944827, 5718944827, 5718944827, 5718944827, 5718944827, 5718944827, 5718944827]
private def row18 : Array ℕ := #[5718944827, 5718944827, 5718923909, 5718923909, 5718903175, 5718903175, 5718903175, 5718903175, 5718882801, 5718882801, 5718882801, 5718882801, 5718882801, 5718862864, 5718862864, 5718862864, 5718862864, 5718843267, 5718843267, 5718823836, 5718823836, 5718823836, 5718804651, 5718804651, 5718804651]
private def row19 : Array ℕ := #[5718785707, 5718785707, 5718785707, 5718785707, 5718785707, 5718785707, 5718785707, 5718767309, 5718767309, 5718749062, 5718749062, 5718749062, 5718731039, 5718731039, 5718731039, 5718713236, 5718713236, 5718713236, 5718713236, 5718695719, 5718695719, 5718695719, 5718678413, 5718678413, 5718678413]
private def row20 : Array ℕ := #[5718678413, 5718678413, 5718678413, 5718661517, 5718661517, 5718644754, 5718644754, 5718644754, 5718628188, 5718611687, 5718611687, 5718611687, 5718611687, 5718611687, 5718595505, 5718579386, 5718579386, 5718579386, 5718563453, 5718563453, 5718563453, 5718563453, 5718563453, 5718547822, 5718532251]
private def row21 : Array ℕ := #[5718532251, 5718532251, 5718532251, 5718532251, 5718516972, 5718501751, 5718501751, 5718501751, 5718486701, 5718486701, 5718486701, 5718486701, 5718486701, 5718486701, 5718486701, 5718486701, 5718486701, 5718472146, 5718472146, 5718457697, 5718443301, 5718443301, 5718429010, 5718429010, 5718429010]
private def row22 : Array ℕ := #[5718414874, 5718414874, 5718414874, 5718400891, 5718400891, 5718400891, 5718400891, 5718387108, 5718387108, 5718387108, 5718373472, 5718373472, 5718373472, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718359981, 5718347001]
private def row23 : Array ℕ := #[5718334066, 5718334066, 5718334066, 5718334066, 5718334066, 5718321353, 5718321353, 5718321353, 5718321353, 5718308813, 5718308813, 5718308813, 5718308813, 5718308813, 5718296485, 5718296485, 5718296485, 5718284282, 5718284282, 5718284282, 5718272201, 5718272201, 5718272201, 5718272201, 5718260281]
private def row24 : Array ℕ := #[5718260281, 5718260281, 5718260281, 5718260281, 5718260281, 5718248596, 5718248596, 5718236988, 5718236988, 5718236988, 5718225493, 5718225493, 5718225493, 5718214110, 5718202764, 5718202764, 5718202764, 5718191528, 5718191528, 5718191528, 5718191528, 5718191528, 5718191528, 5718180507, 5718180507]
private def row25 : Array ℕ := #[5718180507, 5718180507, 5718180507, 5718169661, 5718169661, 5718169661, 5718169661, 5718169661, 5718169661, 5718169661, 5718169661, 5718169661, 5718159119, 5718148610, 5718148610, 5718138166, 5718138166, 5718138166, 5718127820, 5718117506, 5718117506, 5718117506, 5718107287, 5718107287, 5718097131]
private def row26 : Array ℕ := #[5718087006, 5718087006, 5718076943, 5718076943, 5718076943, 5718076943, 5718076943, 5718076943, 5718067062, 5718057211, 5718057211, 5718057211, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449, 5718047449]
private def row27 : Array ℕ := #[5718047449, 5718047449, 5718047449, 5718047449, 5718038169, 5718038169, 5718038169, 5718028971, 5718028971, 5718028971, 5718019853, 5718019853, 5718019853, 5718019853, 5718010841, 5718010841, 5718010841, 5718010841, 5718010841, 5718010841, 5718010841, 5718010841, 5718010841, 5718002059, 5718002059]
private def row28 : Array ℕ := #[5718002059, 5718002059, 5718002059, 5717993402, 5717993402, 5717993402, 5717993402, 5717993402, 5717993402, 5717993402, 5717984914, 5717984914, 5717976474, 5717968057, 5717968057, 5717959687, 5717959687, 5717959687, 5717951387, 5717951387, 5717951387, 5717951387, 5717943179, 5717943179, 5717935016]
private def row29 : Array ℕ := #[5717926875, 5717926875, 5717926875, 5717918801, 5717918801, 5717918801, 5717918801, 5717918801, 5717918801, 5717910859, 5717910859, 5717910859, 5717910859, 5717910859, 5717903024, 5717895210, 5717895210, 5717887438, 5717879687, 5717879687, 5717871977, 5717871977, 5717871977, 5717864329, 5717864329]
private def row30 : Array ℕ := #[5717864329, 5717864329, 5717864329, 5717864329, 5717856802, 5717856802, 5717856802, 5717856802, 5717856802, 5717856802, 5717849393, 5717849393, 5717849393, 5717849393, 5717842062, 5717842062, 5717842062, 5717842062, 5717842062, 5717842062, 5717834844, 5717834844, 5717834844, 5717827682, 5717827682]
private def row31 : Array ℕ := #[5717820557, 5717820557, 5717820557, 5717813487, 5717813487, 5717813487, 5717813487, 5717806489, 5717806489, 5717799526, 5717799526, 5717799526, 5717799526, 5717792634, 5717792634, 5717785777, 5717785777, 5717785777, 5717785777, 5717785777, 5717785777, 5717785777, 5717779040, 5717779040, 5717772336]
private def row32 : Array ℕ := #[5717772336, 5717772336, 5717765682, 5717759045, 5717759045, 5717752441, 5717752441, 5717752441, 5717745886, 5717739347, 5717739347, 5717739347, 5717732856, 5717732856, 5717732856, 5717732856, 5717732856, 5717726444, 5717726444, 5717726444, 5717726444, 5717726444, 5717726444, 5717726444, 5717726444]
private def row33 : Array ℕ := #[5717726444, 5717726444, 5717720186, 5717720186, 5717720186, 5717713973, 5717713973, 5717707790, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717701622, 5717695628, 5717695628, 5717689662, 5717683710, 5717683710]
private def row34 : Array ℕ := #[5717683710, 5717683710, 5717683710, 5717677827, 5717677827, 5717677827, 5717677827, 5717677827, 5717677827, 5717672026, 5717666239, 5717666239, 5717666239, 5717666239, 5717666239, 5717660518, 5717660518, 5717660518, 5717660518, 5717654850, 5717654850, 5717654850, 5717649221, 5717649221, 5717649221]
private def row35 : Array ℕ := #[5717643630, 5717643630, 5717643630, 5717638077, 5717638077, 5717638077, 5717638077, 5717638077, 5717638077, 5717638077, 5717638077, 5717638077, 5717632636, 5717632636, 5717632636, 5717627232, 5717627232, 5717621852, 5717616484, 5717616484, 5717616484, 5717616484, 5717616484, 5717616484, 5717611187]
private def row36 : Array ℕ := #[5717611187, 5717611187, 5717611187, 5717611187, 5717605949, 5717605949, 5717605949, 5717605949, 5717605949, 5717605949, 5717600780, 5717600780, 5717600780, 5717600780, 5717595656, 5717595656, 5717595656, 5717595656, 5717595656, 5717595656, 5717595656, 5717595656, 5717590620, 5717590620, 5717590620]
private def row37 : Array ℕ := #[5717590620, 5717590620, 5717590620, 5717590620, 5717585660, 5717585660, 5717585660, 5717580732, 5717580732, 5717575825, 5717570928, 5717570928, 5717566052, 5717561186, 5717561186, 5717561186, 5717561186, 5717561186, 5717556372, 5717556372, 5717556372, 5717556372, 5717556372, 5717556372, 5717551618]
private def row38 : Array ℕ := #[5717551618, 5717551618, 5717546894, 5717546894, 5717546894, 5717542200, 5717542200, 5717542200, 5717542200, 5717542200, 5717542200, 5717542200, 5717542200, 5717542200, 5717537593, 5717532996, 5717532996, 5717532996, 5717532996, 5717532996, 5717532996, 5717532996, 5717532996, 5717528474, 5717523961]
private def row39 : Array ℕ := #[5717523961, 5717523961, 5717523961, 5717523961, 5717523961, 5717523961, 5717523961, 5717523961, 5717523961, 5717523961, 5717519548, 5717519548, 5717519548, 5717515162, 5717515162, 5717515162, 5717515162, 5717510811, 5717510811, 5717510811, 5717506486, 5717506486, 5717502179, 5717497880, 5717497880]
private def row40 : Array ℕ := #[5717493599]

private def selectRow : ℕ → Array ℕ
  | 0 => row0
  | 1 => row1
  | 2 => row2
  | 3 => row3
  | 4 => row4
  | 5 => row5
  | 6 => row6
  | 7 => row7
  | 8 => row8
  | 9 => row9
  | 10 => row10
  | 11 => row11
  | 12 => row12
  | 13 => row13
  | 14 => row14
  | 15 => row15
  | 16 => row16
  | 17 => row17
  | 18 => row18
  | 19 => row19
  | 20 => row20
  | 21 => row21
  | 22 => row22
  | 23 => row23
  | 24 => row24
  | 25 => row25
  | 26 => row26
  | 27 => row27
  | 28 => row28
  | 29 => row29
  | 30 => row30
  | 31 => row31
  | 32 => row32
  | 33 => row33
  | 34 => row34
  | 35 => row35
  | 36 => row36
  | 37 => row37
  | 38 => row38
  | 39 => row39
  | 40 => row40
  | _ => #[]

private def checkpoint (k : ℕ) : ℕ := ((selectRow (k/25))[k%25]?).getD 0

private def checkGroup (s : ℕ) : ℕ → Bool
  | 0 => true
  | j+1 => (checkpoint (s+j+1) == checkpoint (s+j) * weightNum (s+j) / weightDen (s+j)) &&
      checkGroup s j

private theorem group_sound (s m : ℕ) (h : checkGroup s m = true) :
    ∀ j < m, checkpoint (s+j+1) = checkpoint (s+j) * weightNum (s+j) / weightDen (s+j) := by
  induction m with
  | zero => omega
  | succ m ih =>
    obtain ⟨hl,ht⟩ := Bool.and_eq_true_iff.mp h
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hj'|rfl
    · exact ih ht j hj'
    · exact eq_of_beq hl

private theorem localCheck0 : checkGroup 0 25 = true := by decide +kernel
private theorem localCheck1 : checkGroup 25 25 = true := by decide +kernel
private theorem localCheck2 : checkGroup 50 25 = true := by decide +kernel
private theorem localCheck3 : checkGroup 75 25 = true := by decide +kernel
private theorem localCheck4 : checkGroup 100 25 = true := by decide +kernel
private theorem localCheck5 : checkGroup 125 25 = true := by decide +kernel
private theorem localCheck6 : checkGroup 150 25 = true := by decide +kernel
private theorem localCheck7 : checkGroup 175 25 = true := by decide +kernel
private theorem localCheck8 : checkGroup 200 25 = true := by decide +kernel
private theorem localCheck9 : checkGroup 225 25 = true := by decide +kernel
private theorem localCheck10 : checkGroup 250 25 = true := by decide +kernel
private theorem localCheck11 : checkGroup 275 25 = true := by decide +kernel
private theorem localCheck12 : checkGroup 300 25 = true := by decide +kernel
private theorem localCheck13 : checkGroup 325 25 = true := by decide +kernel
private theorem localCheck14 : checkGroup 350 25 = true := by decide +kernel
private theorem localCheck15 : checkGroup 375 25 = true := by decide +kernel
private theorem localCheck16 : checkGroup 400 25 = true := by decide +kernel
private theorem localCheck17 : checkGroup 425 25 = true := by decide +kernel
private theorem localCheck18 : checkGroup 450 25 = true := by decide +kernel
private theorem localCheck19 : checkGroup 475 25 = true := by decide +kernel
private theorem localCheck20 : checkGroup 500 25 = true := by decide +kernel
private theorem localCheck21 : checkGroup 525 25 = true := by decide +kernel
private theorem localCheck22 : checkGroup 550 25 = true := by decide +kernel
private theorem localCheck23 : checkGroup 575 25 = true := by decide +kernel
private theorem localCheck24 : checkGroup 600 25 = true := by decide +kernel
private theorem localCheck25 : checkGroup 625 25 = true := by decide +kernel
private theorem localCheck26 : checkGroup 650 25 = true := by decide +kernel
private theorem localCheck27 : checkGroup 675 25 = true := by decide +kernel
private theorem localCheck28 : checkGroup 700 25 = true := by decide +kernel
private theorem localCheck29 : checkGroup 725 25 = true := by decide +kernel
private theorem localCheck30 : checkGroup 750 25 = true := by decide +kernel
private theorem localCheck31 : checkGroup 775 25 = true := by decide +kernel
private theorem localCheck32 : checkGroup 800 25 = true := by decide +kernel
private theorem localCheck33 : checkGroup 825 25 = true := by decide +kernel
private theorem localCheck34 : checkGroup 850 25 = true := by decide +kernel
private theorem localCheck35 : checkGroup 875 25 = true := by decide +kernel
private theorem localCheck36 : checkGroup 900 25 = true := by decide +kernel
private theorem localCheck37 : checkGroup 925 25 = true := by decide +kernel
private theorem localCheck38 : checkGroup 950 25 = true := by decide +kernel
private theorem localCheck39 : checkGroup 975 25 = true := by decide +kernel

private theorem checks (u : Fin 40) : checkGroup (25*u.val) 25 = true := by
  fin_cases u
  · exact localCheck0
  · exact localCheck1
  · exact localCheck2
  · exact localCheck3
  · exact localCheck4
  · exact localCheck5
  · exact localCheck6
  · exact localCheck7
  · exact localCheck8
  · exact localCheck9
  · exact localCheck10
  · exact localCheck11
  · exact localCheck12
  · exact localCheck13
  · exact localCheck14
  · exact localCheck15
  · exact localCheck16
  · exact localCheck17
  · exact localCheck18
  · exact localCheck19
  · exact localCheck20
  · exact localCheck21
  · exact localCheck22
  · exact localCheck23
  · exact localCheck24
  · exact localCheck25
  · exact localCheck26
  · exact localCheck27
  · exact localCheck28
  · exact localCheck29
  · exact localCheck30
  · exact localCheck31
  · exact localCheck32
  · exact localCheck33
  · exact localCheck34
  · exact localCheck35
  · exact localCheck36
  · exact localCheck37
  · exact localCheck38
  · exact localCheck39

private theorem scaled_value : scaledPartial 1000 = 5717493599 := by
  have step (k : ℕ) (hk : k < 1000) :
      checkpoint (k+1) = checkpoint k * weightNum k / weightDen k := by
    have hc := checks ⟨k/25, by omega⟩
    change checkGroup (25*(k/25)) 25 = true at hc
    have hs := group_sound _ _ hc (k%25) (by omega)
    rw [show 25*(k/25)+k%25=k by omega] at hs
    exact hs
  have init : scaledPartial 0 = checkpoint 0 := by decide +kernel
  have allv (k : ℕ) (hk : k ≤ 1000) : scaledPartial k = checkpoint k := by
    induction k with
    | zero => exact init
    | succ k ih =>
      change scaledPartial k * weightNum k / weightDen k = checkpoint (k+1)
      rw [ih (by omega), step k (by omega)]
  exact (allv 1000 le_rfl).trans (by decide +kernel : checkpoint 1000 = 5717493599)

/-- The common normalized product is between 5.711 and 5.718. -/
theorem singular_numerical_interval : ∃ C ∈ Set.Icc (5711/1000 : ℝ) (5718/1000),
    Filter.Tendsto singularPartial Filter.atTop (nhds C) := by
  obtain ⟨C,hC,h⟩ := singular_truncations
  obtain ⟨lo,hi⟩ := h 1000
  obtain ⟨l,u⟩ := scaled_bounds 1000
  rw [scaled_value] at l u
  norm_num at lo l u
  exact ⟨C, ⟨by linarith, by linarith⟩, hC⟩

end PrimePatterns
#print axioms PrimePatterns.local_count
#print axioms PrimePatterns.admissible
#print axioms PrimePatterns.prime_after_finite_sieve
#print axioms PrimePatterns.squarefree_sieve_count
#print axioms PrimePatterns.small_normalization
#print axioms PrimePatterns.odd_normalization
#print axioms PrimePatterns.singular_limit
#print axioms PrimePatterns.singular_truncations

#print axioms PrimePatterns.singular_numerical_interval
