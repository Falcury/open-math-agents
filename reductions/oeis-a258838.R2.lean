import OMAStatements.S_oeis_a258838

-- Reduction oeis-a258838.R2 of A258838
-- Credit: @Falcury

/-
A four-form lower bound and a five-form upper bound suffice for all ratios.
Write d = 6·2^(n³), X = dn. Count m ≤ X with all four neighbors of adm and
bdm prime. If a prime p > d divides m, write m = tp. Then t ≤ n, so the
exceptions are covered by n five-form counts, one per t. The exponents in
the two bounds are chosen with room for this union bound: log X has order
n³, and the five-form estimate only asks for n^14 rather than n^15.
Both estimates are open hypotheses here. No practical-number condition is
imposed in either one.

Every remaining m has all prime factors at most d. Representing quotient
and remainder separately gives a short, unconditional proof that this
makes both centers practical once d dominates a and b.
-/

namespace OMA.R_oeis_a258838_R2
open Finset OMA.S_oeis_a258838

lemma digits {d : ℕ} (h : IsPractical d) {x : ℕ} (hx : x ≤ d) :
    ∃ S : Finset ℕ, S ⊆ d.divisors ∧ ∑ i ∈ S, i = x := by
  by_cases e : x = 0
  · exact ⟨∅,empty_subset _,by simp [e]⟩
  exact h.2 x (by omega) hx

lemma extend {d m : ℕ} (h : IsPractical d) (hm : 0 < m) (hmd : m ≤ d+1) :
    IsPractical (d*m) := by
  have pos := Nat.mul_pos h.1 hm
  refine ⟨pos, ?_⟩
  intro x _ hx
  have hr := Nat.mod_lt x hm
  obtain ⟨U,hU,hu⟩ := digits h (show x%m ≤ d by omega)
  obtain ⟨V,hV,hv⟩ := digits h (show x/m ≤ d from Nat.div_le_of_le_mul (by rw [mul_comm]; exact hx))
  let f : ℕ → ℕ := fun i => m*i
  have inj : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_left hm e
  have dis : Disjoint U (V.image f) := by
    refine disjoint_left.mpr ?_
    intro z hz hVf
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hVf
    have hip := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (hV hi)).1 h.1
    have hle : f i ≤ ∑ j ∈ U, j := single_le_sum (f := id) (by intros; omega) hz
    exact (Nat.le_mul_of_pos_right m hip).not_gt (show f i < m by omega)
  refine ⟨U ∪ V.image f, ?_, ?_⟩
  · intro z hz
    rcases mem_union.mp hz with hzu | hzv
    · exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp (hU hzu)).1 _,pos.ne'⟩
    · obtain ⟨i,hi,rfl⟩ := mem_image.mp hzv
      exact Nat.mem_divisors.mpr ⟨by
        rw [mul_comm d m]
        exact Nat.mul_dvd_mul_left _ (Nat.mem_divisors.mp (hV hi)).1, pos.ne'⟩
  · rw [sum_union dis,sum_image inj.injOn,hu]
    change x % m + ∑ j ∈ V, m*j = x
    rw [← mul_sum,hv,Nat.mod_add_div]

lemma smooth (d m : ℕ) (hd : IsPractical d) (hm : 0 < m)
    (hs : ∀ p : ℕ, p.Prime → p ∣ m → p ≤ d) : IsPractical (d*m) := by
  induction m using Nat.recOnMul generalizing d with
  | zero => omega
  | one => simpa using hd
  | prime p hp => exact extend hd hm ((hs p hp dvd_rfl).trans (Nat.le_succ d))
  | mul u v iu iv =>
    have hu : 0 < u := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    have hv : 0 < v := Nat.pos_of_ne_zero (fun h => by simp [h] at hm)
    rw [← mul_assoc]
    exact iv _ (iu d hd hu fun p hp h => hs p hp (dvd_mul_of_dvd_left h _)) hv fun p hp h =>
      (hs p hp (dvd_mul_of_dvd_right h _)).trans (Nat.le_mul_of_pos_right _ hu)

lemma base_practical (e : ℕ) : IsPractical (6*2^e) := by
  have one : IsPractical 1 := by
    refine ⟨by decide, fun k hl hu => ⟨{1},by decide,?_⟩⟩
    simp; omega
  have six : IsPractical 6 := extend (extend one (m := 2) (by decide) (by decide))
    (m := 3) (by decide) (by decide)
  induction e with
  | zero => simpa using six
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact extend ih (by decide) (by have := ih.1; omega)

set_option maxHeartbeats 800000 in
/-- A counting lemma independent of the four prime forms. -/
lemma smooth_survivor (R : ℕ → Prop) [DecidablePred R] (n d A B : ℕ)
    (hd : 0 < d) (hn : A*B < n)
    (lower : d*n ≤ A*n^12 * ((Icc 1 (d*n)).filter R).card)
    (upper : ∀ t ∈ Icc 1 n, n^14 *
      ((Ioc d (d*n)).filter fun p => p.Prime ∧ R (t*p)).card ≤ B*(d*n)) :
    ∃ m : ℕ, 0 < m ∧ R m ∧ ∀ p : ℕ, p.Prime → p ∣ m → p ≤ d := by
  let S := (Icc 1 (d*n)).filter R
  let T (t : ℕ) := (Ioc d (d*n)).filter fun p => p.Prime ∧ R (t*p)
  let Y (t : ℕ) := (T t).image fun p => t*p
  have hn0 : 0 < n := by omega
  by_contra! h
  have sub : S ⊆ (Icc 1 n).biUnion Y := by
    intro m hm
    obtain ⟨hb,hR⟩ := mem_filter.mp hm
    obtain ⟨hm0,hmn⟩ := mem_Icc.mp hb
    obtain ⟨p,hp,hpm,hpd⟩ := h m hm0 hR
    have hpX := (Nat.le_of_dvd hm0 hpm).trans hmn
    obtain ⟨t,ht⟩ := hpm
    rw [mul_comm] at ht
    have ht0 : 1 ≤ t := Nat.pos_of_ne_zero (fun e => by simp [e] at ht; omega)
    have htn : t ≤ n := Nat.le_of_mul_le_mul_right (by
      calc
        t*d ≤ t*p := Nat.mul_le_mul_left _ hpd.le
        _ = m := ht.symm
        _ ≤ d*n := hmn
        _ = n*d := mul_comm _ _) hd
    refine mem_biUnion.mpr ⟨t,mem_Icc.mpr ⟨ht0,htn⟩,mem_image.mpr ⟨p,?_,ht.symm⟩⟩
    exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hpd,hpX⟩,hp,ht ▸ hR⟩
  have hcount : n^14*S.card ≤ n*(B*(d*n)) := calc
    _ ≤ n^14 * ∑ t ∈ Icc 1 n, (Y t).card :=
      Nat.mul_le_mul_left _ ((card_le_card sub).trans card_biUnion_le)
    _ = ∑ t ∈ Icc 1 n, n^14 * (Y t).card := mul_sum _ _ _
    _ ≤ ∑ _t ∈ Icc 1 n, B*(d*n) := sum_le_sum fun t ht =>
      (Nat.mul_le_mul_left _ (card_image_le (s := T t) (f := fun p => t*p))).trans (upper t ht)
    _ = _ := by simp
  have hx : 0 < n^13*(d*n) := by positivity
  have big : n^14*(d*n) ≤ n^13*(d*n)*(A*B) := calc
    _ ≤ n^14*(A*n^12*S.card) := Nat.mul_le_mul_left _ lower
    _ = A*n^12*(n^14*S.card) := by ring
    _ ≤ A*n^12*(n*(B*(d*n))) := Nat.mul_le_mul_left _ hcount
    _ = _ := by ring
  exact big.not_gt (by
    calc
      _ < n^13*(d*n)*n := Nat.mul_lt_mul_of_pos_left hn hx
      _ = _ := by ring)

/-- Lower bound along an unbounded sequence of scales, for four prime values. -/
def H1 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → ∃ A : ℕ, ∀ N : ℕ, ∃ n ≥ N,
    let d := 6*2^(n^3)
    d*n ≤ A*n^12 * ((Icc 1 (d*n)).filter fun m =>
      (a*(d*m)-1).Prime ∧ (a*(d*m)+1).Prime ∧
      (b*(d*m)-1).Prime ∧ (b*(d*m)+1).Prime).card

/-- Uniform upper bound for five prime values, allowing t to vary up to n. -/
def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → 0 < b → a ≠ b → ∃ B : ℕ, ∀ n : ℕ, 0 < n →
    let d := 6*2^(n^3)
    ∀ t ∈ Icc 1 n, n^14 * ((Ioc d (d*n)).filter fun p =>
      p.Prime ∧ (a*(d*(t*p))-1).Prime ∧ (a*(d*(t*p))+1).Prime ∧
      (b*(d*(t*p))-1).Prime ∧ (b*(d*(t*p))+1).Prime).card ≤ B*(d*n)

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a258838.main := by
  intro h₁ h₂ a b ha hb
  by_cases hab : a = b
  · have hs : IsSandwichOfSecondKind 6 := ⟨by simpa using base_practical 0, by decide, by decide⟩
    exact ⟨6,6,hs,hs,by rw [hab]⟩
  obtain ⟨A,hA⟩ := h₁ a b ha hb hab
  obtain ⟨B,hB⟩ := h₂ a b ha hb hab
  obtain ⟨n,hn,hl⟩ := hA (A*B + a + b + 1)
  have hn0 : 0 < n := by omega
  let d := 6*2^(n^3)
  have hd : IsPractical d := base_practical _
  have hnd : n ≤ d := by
    have h1 : n ≤ n^3 := Nat.le_self_pow (by decide) _
    have h2 := (n^3).lt_two_pow_self
    unfold d
    omega
  let R : ℕ → Prop := fun m => (a*(d*m)-1).Prime ∧ (a*(d*m)+1).Prime ∧
    (b*(d*m)-1).Prime ∧ (b*(d*m)+1).Prime
  letI : DecidablePred R := fun m => by unfold R; infer_instance
  obtain ⟨m,hm,⟨hal,har,hbl,hbr⟩,hs⟩ :=
    smooth_survivor R n d A B hd.1 (by omega) hl (hB n hn0)
  have hdm := smooth d m hd hm hs
  have hh : ∀ c : ℕ, 0 < c → c ≤ n → IsPractical (c*(d*m)) := by
    intro c hc hcn
    rw [mul_comm c]
    exact extend hdm hc (le_trans (hcn.trans (hnd.trans (Nat.le_mul_of_pos_right _ hm))) (Nat.le_succ _))
  exact ⟨b*(d*m),a*(d*m),⟨hh b hb (by omega),hbl,hbr⟩,⟨hh a ha (by omega),hal,har⟩,by ring⟩

end OMA.R_oeis_a258838_R2
