import OMAReductions.R_oeis_a210452_R1_H2_R1

-- Reduction oeis-a210452.R1.H2.R1.H2.R2 of step oeis-a210452.R1.H2.R1.H2
-- Credit: @Falcury
-- uses note #537650

/-
A simultaneous roughness criterion for Sun's A210452.
At scale d = 48·2^e, all multiples dm with 1 ≤ m ≤ 2d are practical and
have divisor sum at least 2dm. Thus a twin centre anywhere in (p/2,p)
suffices, and we can sieve in a single progression with modulus near √p.
For n = ⌊(p−1)/d⌋ keep m in (n/2,n] for which the least prime factors of
both neighbours exceed (dm+1)^(9/19). The open estimates ask separately
for each sign to be prime on more than half of the survivors.
-/

namespace OMA.R_oeis_a210452_R1_H2_R1_H2_R2

open Finset OMA.S_oeis_a210452

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3877fe20d3/proofs/oeis-a210452.R1.H2.R1.H1.lean (via LTS Wiki)
private lemma cover (s : Finset ℕ)
    (h : ∀ d ∈ s, d ≤ (∑ x ∈ s.filter (· < d), x) + 1) :
    ∀ t ≤ ∑ x ∈ s, x, ∃ u : Finset ℕ, u ⊆ s ∧ ∑ x ∈ u, x = t := by
  induction s using Finset.induction_on_max with
  | empty => simp
  | insert a s ha ih =>
    have hn : a ∉ s := fun h => lt_irrefl a (ha a h)
    have eq : (insert a s).filter (· < a) = s := by
      rw [filter_insert, if_neg (lt_irrefl a), filter_true_of_mem ha]
    have bound := h a (mem_insert_self _ _)
    rw [eq] at bound
    have prev := ih (by
      intro d hd
      have step := h d (mem_insert_of_mem hd)
      rw [filter_insert, if_neg (not_lt.mpr (ha d hd).le)] at step
      exact step)
    intro t ht
    rw [sum_insert hn] at ht
    by_cases small : t ≤ ∑ x ∈ s, x
    · obtain ⟨u, hu, rfl⟩ := prev t small
      exact ⟨u, hu.trans (subset_insert _ _), rfl⟩
    · obtain ⟨u, hu, he⟩ := prev (t-a) (by omega)
      refine ⟨insert a u, insert_subset_insert a hu, ?_⟩
      rw [sum_insert (fun hx => hn (hu hx)), he]
      omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3877fe20d3/proofs/oeis-a210452.R1.H2.R1.H1.lean (via LTS Wiki)
private lemma below {k : ℕ} (hk : Practical k) (d : ℕ)
    (hd : d ≤ (∑ x ∈ k.divisors, x) + 1) :
    d ≤ (∑ x ∈ k.divisors.filter (· < d), x) + 1 := by
  obtain ⟨u, hu, he⟩ := hk.2 (d-1) (by omega)
  by_cases h : d = 0
  · omega
  have sub : u ⊆ k.divisors.filter (· < d) := by
    intro x hx
    have l : x ≤ ∑ y ∈ u, y := single_le_sum (f := id) (by intros; omega) hx
    exact mem_filter.mpr ⟨hu hx, by omega⟩
  have l : ∑ x ∈ u, x ≤ ∑ x ∈ k.divisors.filter (· < d), x :=
    sum_le_sum_of_subset sub
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3877fe20d3/proofs/oeis-a210452.R1.H2.R1.H1.lean (via LTS Wiki)
private lemma extendPrime {k p : ℕ} (hk : Practical k) (hp : p.Prime)
    (hb : p ≤ (∑ x ∈ k.divisors, x) + 1) : Practical (k*p) := by
  have pos := Nat.mul_pos hk.1 hp.pos
  refine ⟨pos, cover _ ?_⟩
  intro d hd
  have dv := (Nat.mem_divisors.mp hd).1
  have lift : k.divisors ⊆ (k*p).divisors := by
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx).1 _, pos.ne'⟩
  have bound : ∀ e ∈ k.divisors, e ≤ (∑ x ∈ k.divisors.filter (· < e), x) + 1 := by
    intro e he
    apply below hk
    have l : e ≤ ∑ x ∈ k.divisors, x := single_le_sum (f := id) (by intros; omega) he
    omega
  by_cases h : p ∣ d
  · obtain ⟨e, rfl⟩ := h
    rw [mul_comm p e] at dv ⊢
    have he := (Nat.mul_dvd_mul_iff_right hp.pos).mp dv
    have em := Nat.mem_divisors.mpr ⟨he, hk.1.ne'⟩
    have ep := Nat.pos_of_dvd_of_pos he hk.1
    let A := k.divisors.filter (· < p)
    let B := k.divisors.filter (· < e)
    let C := B.image (· * p)
    have dis : Disjoint A C := by
      refine disjoint_left.mpr ?_
      intro x hx hC
      obtain ⟨y, hy, rfl⟩ := mem_image.mp hC
      have yp := Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp hy).1).1 hk.1
      exact (not_lt.mpr (Nat.le_mul_of_pos_left p yp)) (mem_filter.mp hx).2
    have sub : A ∪ C ⊆ (k*p).divisors.filter (· < e*p) := by
      intro x hx
      rcases mem_union.mp hx with ha | hc
      · obtain ⟨hm, hl⟩ := mem_filter.mp ha
        exact mem_filter.mpr ⟨lift hm, hl.trans_le (Nat.le_mul_of_pos_left p ep)⟩
      · obtain ⟨y, hy, rfl⟩ := mem_image.mp hc
        obtain ⟨hm, hl⟩ := mem_filter.mp hy
        exact mem_filter.mpr ⟨Nat.mem_divisors.mpr
          ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hm).1 p, pos.ne'⟩,
          Nat.mul_lt_mul_of_pos_right hl hp.pos⟩
    have l : ∑ x ∈ A ∪ C, x ≤ ∑ x ∈ (k*p).divisors.filter (· < e*p), x :=
      sum_le_sum_of_subset sub
    have eq : ∑ x ∈ C, x = (∑ y ∈ B, y) * p := by
      unfold C
      rw [sum_image (by intro a _ b _ h; exact Nat.eq_of_mul_eq_mul_right hp.pos h), sum_mul]
    rw [sum_union dis, eq] at l
    have u : p ≤ (∑ x ∈ A, x) + 1 := below hk p hb
    have v : e*p ≤ ((∑ x ∈ B, x) + 1)*p := Nat.mul_le_mul_right p (bound e em)
    rw [add_mul, one_mul] at v
    omega
  · have he := (hp.coprime_iff_not_dvd.mpr h).symm.dvd_of_dvd_mul_right dv
    exact (bound d (Nat.mem_divisors.mpr ⟨he, hk.1.ne'⟩)).trans
      (Nat.add_le_add_right (sum_le_sum_of_subset (filter_subset_filter _ lift)) _)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d3877fe20d3/proofs/oeis-a210452.R1.H2.R1.H1.lean (via LTS Wiki)
lemma extend_all : OMA.R_oeis_a210452_R1_H2_R1.H1 := by
  intro k n
  induction n using Nat.recOnMul generalizing k with
  | zero => simp
  | one => intro hk _ _; simpa using hk
  | prime p hp => exact fun hk _ h => extendPrime hk hp (h p hp dvd_rfl)
  | mul a b ia ib =>
    intro hk hn h
    have ha : 0 < a := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    have hb : 0 < b := Nat.pos_of_ne_zero (fun h => by simp [h] at hn)
    rw [← mul_assoc]
    apply ib (k*a) (ia k hk ha (fun p hp hd => h p hp (dvd_mul_of_dvd_left hd _))) hb
    intro p hp hd
    apply (h p hp (dvd_mul_of_dvd_right hd _)).trans
    apply Nat.add_le_add_right
    apply sum_le_sum_of_subset
    intro x hx
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left (Nat.mem_divisors.mp hx).1 _,
      (Nat.mul_pos hk.1 ha).ne'⟩

/-- The divisors u, 2u, 3u, 6u alone reach twice the number. -/
lemma abundance {k : ℕ} (hk : 0 < k) (h6 : 6 ∣ k) : 2*k ≤ ∑ i ∈ k.divisors, i := by
  obtain ⟨u,rfl⟩ := h6
  have hu : 0 < u := by omega
  let f : ℕ → ℕ := fun x => x*u
  have hf : Function.Injective f := fun _ _ e => Nat.eq_of_mul_eq_mul_right hu e
  have sub : (Nat.divisors 6).image f ⊆ (6*u).divisors := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    exact Nat.mem_divisors.mpr ⟨Nat.mul_dvd_mul_right (Nat.mem_divisors.mp hi).1 u,hk.ne'⟩
  have h : (∑ i ∈ Nat.divisors 6, i) = 12 := by decide
  refine le_trans ?_ (sum_le_sum_of_subset sub)
  rw [sum_image hf.injOn]
  change 2*(6*u) ≤ ∑ i ∈ Nat.divisors 6, i*u
  rw [← sum_mul,h]
  omega

lemma scale_practical (e : ℕ) : Practical (6 * 2^e) := by
  have six : Practical 6 := ⟨by decide,cover _ (by decide)⟩
  induction e with
  | zero => simpa using six
  | succ e ih =>
    rw [pow_succ,← mul_assoc]
    exact extendPrime ih Nat.prime_two (by
      have := abundance ih.1 (dvd_mul_right 6 (2^e))
      have := ih.1
      omega)

lemma full_window {e m : ℕ} (hm : 0 < m) (hm' : m ≤ 2*(48*2^e)) :
    Practical (48*2^e*m) ∧ 2*(48*2^e*m) ≤ ∑ i ∈ (48*2^e*m).divisors, i := by
  have hp : Practical (48*2^e) := by
    rw [show 48*2^e = 6*2^(3+e) by rw [pow_add]; ring]
    exact scale_practical _
  have hd : 6 ∣ 48*2^e := dvd_mul_of_dvd_left (by decide : 6 ∣ 48) _
  refine ⟨extend_all _ _ hp hm ?_, abundance (Nat.mul_pos hp.1 hm) (dvd_mul_of_dvd_left hd _)⟩
  intro q _ hq
  exact le_trans ((Nat.le_of_dvd hm hq).trans (hm'.trans (abundance hp.1 hd))) (Nat.le_succ _)

lemma choose_scale (p : ℕ) (hp : 1345 < p) :
    ∃ e : ℕ, let d := 48*2^e; d*d < 2*p ∧ p ≤ 2*(d*d) := by
  have hex : ∃ e : ℕ, p ≤ 2*((48*2^e)*(48*2^e)) := by
    refine ⟨p, ?_⟩
    have := p.lt_two_pow_self
    nlinarith
  let e := Nat.find hex
  refine ⟨e, ?_, Nat.find_spec hex⟩
  cases h : e with
  | zero => norm_num; omega
  | succ i =>
    have hi : ¬ p ≤ 2*((48*2^i)*(48*2^i)) := Nat.find_min hex (show i < e by omega)
    rw [pow_succ]
    nlinarith

lemma window_arithmetic {d p : ℕ} (hd : 0 < d) (hp : 0 < p)
    (hl : d*d < 2*p) (hu : p ≤ 2*(d*d)) :
    let n := (p-1)/d
    d ≤ 2*n + 1 ∧ n < 2*d ∧ ∀ m ∈ Ioc (n/2) n, d*m < p ∧ p ≤ 2*(d*m) := by
  let n := (p-1)/d
  have ha : d*n ≤ p-1 := Nat.mul_div_le _ _
  have hb : p ≤ d*(n+1) := by
    have hc : ¬ d*(n+1) ≤ p-1 := by
      rw [mul_comm,← Nat.le_div_iff_mul_le hd]
      exact Nat.not_succ_le_self n
    omega
  have hap : d*n < p := by omega
  refine ⟨?_,?_,?_⟩
  · have := (Nat.mul_lt_mul_left hd).mp (show d*d < d*(2*n+2) by nlinarith only [hl,hb])
    omega
  · exact (Nat.mul_lt_mul_left hd).mp (show d*n < d*(2*d) by nlinarith only [hap,hu])
  · intro m hm
    obtain ⟨h1,h2⟩ := mem_Ioc.mp hm
    have h3 := Nat.mul_le_mul_left d (show n+1 ≤ 2*m by omega)
    have h4 := Nat.mul_le_mul_left d h2
    exact ⟨lt_of_le_of_lt h4 hap, by nlinarith only [h3,hb]⟩

lemma both (S : Finset ℕ) (d : ℕ)
    (l : S.card < 2 * (S.filter fun m => (d*m-1).Prime).card)
    (r : S.card < 2 * (S.filter fun m => (d*m+1).Prime).card) :
    ∃ m ∈ S, (d*m-1).Prime ∧ (d*m+1).Prime := by
  let L := S.filter fun m => (d*m-1).Prime
  let R := S.filter fun m => (d*m+1).Prime
  change S.card < 2 * L.card at l
  change S.card < 2 * R.card at r
  have hc := card_union_add_card_inter L R
  have hu : (L ∪ R).card ≤ S.card :=
    card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))
  obtain ⟨m,hm⟩ := card_pos.mp (show 0 < (L ∩ R).card by omega)
  obtain ⟨hl,hr⟩ := mem_inter.mp hm
  exact ⟨m,(mem_filter.mp hl).1,(mem_filter.mp hl).2,(mem_filter.mp hr).2⟩

/-- Lower neighbors are prime for a strict majority of rough pairs. -/
def H1 : Prop :=
  ∀ e n : ℕ,
    let d := 48 * 2^e
    d ≤ 2*n → n < 2*d →
    let S := (Ioc (n/2) n).filter fun m =>
      (d*m+1)^9 < (d*m-1).minFac^19 ∧ (d*m+1)^9 < (d*m+1).minFac^19
    S.card < 2 * (S.filter fun m => (d*m-1).Prime).card

/-- Upper neighbors are prime for a strict majority of rough pairs. -/
def H2 : Prop :=
  ∀ e n : ℕ,
    let d := 48 * 2^e
    d ≤ 2*n → n < 2*d →
    let S := (Ioc (n/2) n).filter fun m =>
      (d*m+1)^9 < (d*m-1).minFac^19 ∧ (d*m+1)^9 < (d*m+1).minFac^19
    S.card < 2 * (S.filter fun m => (d*m+1).Prime).card

theorem main : H1 → H2 → OMA.R_oeis_a210452_R1_H2_R1.H2 := by
  intro h₁ h₂ p _ hp
  obtain ⟨e,hl,hu⟩ := choose_scale p hp
  let d := 48 * 2^e
  let n := (p-1)/d
  have hd : 0 < d := by unfold d; positivity
  obtain ⟨hlo,hhi,hw⟩ := window_arithmetic hd (show 0 < p by omega) hl hu
  have hdn : d ≤ 2*n := by
    change d ≤ 2*n+1 at hlo
    unfold d at hlo ⊢
    omega
  let S := (Ioc (n/2) n).filter fun m =>
    (d*m+1)^9 < (d*m-1).minFac^19 ∧ (d*m+1)^9 < (d*m+1).minFac^19
  obtain ⟨m,hm,hlp,hrp⟩ := both S d (h₁ e n hdn hhi) (h₂ e n hdn hhi)
  have hi : m ∈ Ioc (n/2) n := (mem_filter.mp hm).1
  obtain ⟨hk,hp'⟩ := hw m hi
  obtain ⟨h1,h2⟩ := mem_Ioc.mp hi
  have hb : m ≤ 2*d := h2.trans hhi.le
  obtain ⟨hpra,hsig⟩ := full_window (e := e) (m := m) (by omega) hb
  exact ⟨d*m,hk,hlp,hrp,hpra,(hp'.trans hsig).trans (Nat.le_succ _)⟩

end OMA.R_oeis_a210452_R1_H2_R1_H2_R2
