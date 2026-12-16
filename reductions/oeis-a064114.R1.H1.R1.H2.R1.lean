import OMAReductions.R_oeis_a064114_R1_H1_R1

-- Reduction oeis-a064114.R1.H1.R1.H2.R1 of step oeis-a064114.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a064114_R1_H1_R1_H2_R1

/-!
# Odd primitive unitary abundant numbers through seven prime factors

Write the full prime powers in increasing order. With six or seven blocks
the first four lie in short lists. For their product b we certify intervals
of subset sums by an integer bit mask, then propagate them through the
remaining factors. The abundance ratios and intermediate deficits control
the lengths needed. A few residual triples use direct finite witnesses.
All checks use kernel reduction. The unbounded branches remain open.
-/
open OMA.S_oeis_a064114 Finset

/-- Combine two independently chosen sums and optionally include the entire old product.
This also works for composite coprime blocks. -/
theorem join_sums {b q a v : ℕ} (hb : 1 < b) (hq : 1 < q) (cop : b.Coprime q)
    (ha : ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = a)
    (hv : ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = v)
    (j : ℕ) (hj : j = 0 ∨ j = b) :
    ∃ S ⊆ (unitaryDivisors (b*q)).filter (· < b*q), ∑ d ∈ S, d = a + q*v + j := by
  obtain ⟨S,hs,es⟩ := ha
  obtain ⟨T,ht,et⟩ := hv
  have bp : 0 < b := by omega
  have qp : 0 < q := by omega
  have hlt : b < b*q := by nlinarith
  let U := S ∪ T.image (fun d => q*d)
  have ex (x) (hx : x ∈ T.image (fun d => q*d)) : q ∣ x :=
    by obtain ⟨d,_,rfl⟩ := mem_image.mp hx; exact dvd_mul_right _ _
  have imp (x) (hx : x ∣ b) (hy : q ∣ x) : False :=
    hq.ne' ((Nat.coprime_self q).mp (cop.coprime_dvd_left (hy.trans hx)))
  have dis : Disjoint S (T.image (fun d => q*d)) := by
    apply disjoint_left.mpr
    intro x h g
    exact imp x (Nat.dvd_of_mem_divisors (mem_filter.mp (mem_filter.mp (hs h)).1).1) (ex x g)
  have he : ∑ d ∈ U, d = a + q*v := by
    rw [sum_union dis, sum_image (fun _ _ _ _ e => Nat.mul_left_cancel qp e), ← mul_sum, es, et]
  have sub : U ⊆ (unitaryDivisors (b*q)).filter (· < b*q) := by
    intro x hx
    rcases mem_union.mp hx with g|g
    · obtain ⟨h,h'⟩ := mem_filter.mp (hs g)
      obtain ⟨m,c⟩ := mem_filter.mp h
      have dv := Nat.dvd_of_mem_divisors m
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨dvd_mul_of_dvd_left dv q,by positivity⟩,?_⟩,h'.trans hlt⟩
      rw [mul_comm b q, Nat.mul_div_assoc q dv]
      exact (cop.coprime_dvd_left dv).mul_right c
    · obtain ⟨d,gd,rfl⟩ := mem_image.mp g
      obtain ⟨h,h'⟩ := mem_filter.mp (ht gd)
      obtain ⟨m,c⟩ := mem_filter.mp h
      have dv := Nat.dvd_of_mem_divisors m
      rw [mul_comm q d]
      refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
        ⟨mul_dvd_mul_right dv q,by positivity⟩,?_⟩,Nat.mul_lt_mul_of_pos_right h' qp⟩
      rw [Nat.mul_div_mul_right _ _ qp]
      exact c.mul_left (cop.symm.coprime_dvd_right (Nat.div_dvd_of_dvd dv))
  rcases hj with rfl|hj
  · exact ⟨U,sub,by omega⟩
  subst j
  have hbn : b ∉ U := by
    intro h
    rcases mem_union.mp h with e|e
    · exact lt_irrefl _ (mem_filter.mp (hs e)).2
    exact imp b dvd_rfl (ex b e)
  refine ⟨insert b U, insert_subset ?_ sub, by rw [sum_insert hbn,he,add_comm]⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨dvd_mul_right _ _,by positivity⟩,?_⟩,hlt⟩
  rw [Nat.mul_div_cancel_left _ bp]; exact cop

/-- A bit set in the elementary subset sum recurrence produces a subset. -/
theorem sum_bits (ds : List ℕ) (nd : ds.Nodup) (t : ℕ)
    (ht : (ds.foldr (fun d s : ℕ => s ||| (s <<< d)) 1).testBit t = true) :
    ∃ S ⊆ ds.toFinset, ∑ d ∈ S, d = t := by
  induction ds generalizing t with
  | nil =>
    change Nat.testBit 1 t = true at ht
    have aux : Nat.testBit (2^0) t = true := ht
    rw [Nat.testBit_two_pow, decide_eq_true_eq] at aux
    have h : 0 = t := aux
    exact ⟨∅,empty_subset _,by simpa using h⟩
  | cons d ds ih =>
    rw [List.foldr_cons, Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true] at ht
    obtain ⟨hd,hnd⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons]
    rcases ht with h|h
    · obtain ⟨S,hs,e⟩ := ih hnd t h
      exact ⟨S, hs.trans (subset_insert _ _), e⟩
    rw [Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨S,hs,e⟩ := ih hnd (t-d) h.2
    have hn : d ∉ S := fun he => hd (List.mem_toFinset.mp (hs he))
    exact ⟨insert d S,insert_subset_insert d hs, by rw [sum_insert hn, e]; omega⟩

theorem certificate {b L U : ℕ} (ds : List ℕ) (hb : 0 < b)
    (hds : ds.all (fun d => decide (d < b ∧ b % d = 0 ∧ d.Coprime (b/d))) = true)
    (nd : ds.Nodup)
    (mask : ((ds.foldr (fun d s : ℕ => s ||| (s <<< d)) 1 >>> L) &&& (2^(U+1-L)-1)) =
        2^(U+1-L)-1)
    (t : ℕ) (hl : L ≤ t) (hu : t ≤ U) :
    ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t := by
  have he := congrArg (fun m : ℕ => m.testBit (t-L)) mask
  rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.add_sub_of_le hl,
    Nat.testBit_two_pow_sub_one, decide_eq_true (show t-L < U+1-L by omega),
    Bool.and_true] at he
  obtain ⟨S,hs,e⟩ := sum_bits ds nd t he
  refine ⟨S,?_,e⟩
  intro d hd
  have h := of_decide_eq_true (List.all_eq_true.mp hds d (List.mem_toFinset.mp (hs hd)))
  exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
    ⟨Nat.dvd_of_mod_eq_zero h.2.1,hb.ne'⟩,h.2.2⟩,h.1⟩

set_option maxHeartbeats 900000 in
theorem extend_band {b q L U : ℕ} (hb : 1 < b) (hq : 1 < q) (cop : b.Coprime q)
    (len : q + L ≤ U + 1)
    (bridge : q*L + L ≤ U + q + 1 ∨
      (b + L ≤ U + q + 1 ∧ q*L + L ≤ b + U + q + 1))
    (cover : ∀ t : ℕ, L ≤ t → t ≤ U →
      ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t)
    (t : ℕ) (hl : L ≤ t) (hu : t ≤ U*(q+1)) :
    ∃ S ⊆ (unitaryDivisors (b*q)).filter (· < b*q), ∑ d ∈ S, d = t := by
  have zero : ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = 0 :=
    ⟨∅,empty_subset _,sum_empty⟩
  have one : ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = 1 :=
    ⟨{1},singleton_subset_iff.mpr (mem_filter.mpr ⟨mem_filter.mpr
      ⟨Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩, by simp⟩,hb⟩),by simp⟩
  have use (v j : ℕ) (hj : j = 0 ∨ j = b)
      (hv : ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = v)
      (lo : L + q*v + j ≤ t) (hi : t ≤ U + q*v + j) :
      ∃ S ⊆ (unitaryDivisors (b*q)).filter (· < b*q), ∑ d ∈ S, d = t := by
    obtain ⟨S,hs,e⟩ := join_sums hb hq cop (cover (t-q*v-j) (by omega) (by omega)) hv j hj
    exact ⟨S,hs,by omega⟩
  by_cases a : t ≤ U
  · exact use 0 0 (Or.inl rfl) zero (by simpa using hl) (by simpa using a)
  by_cases c : t ≤ U+q
  · exact use 1 0 (Or.inl rfl) one (by simp; omega) (by simpa using c)
  by_cases e : t < L + q*L
  · by_cases f : t ≤ b+U
    · exact use 0 b (Or.inr rfl) zero (by simp; omega) (by simp; omega)
    exact use 1 b (Or.inr rfl) one (by simp; omega) (by simp; omega)
  have qp : 0 < q := by omega
  by_cases h : L + q*U ≤ t
  · apply use U 0 (Or.inl rfl) (cover U (by omega) le_rfl) (by omega)
    nlinarith
  let v := (t-L)/q
  have vl : L ≤ v := (Nat.le_div_iff_mul_le qp).mpr (by rw [mul_comm];omega)
  have eq : q * v + (t-L)%q = t-L := Nat.div_add_mod _ _
  have vu : v ≤ U := by
    by_contra! h'
    have := Nat.mul_le_mul_left q h'.le
    omega
  apply use v 0 (Or.inl rfl) (cover v vl vu) (by omega)
  have := Nat.mod_lt (t-L) qp
  omega

lemma carry {b q t : ℕ} (hb : 1 < b) (hq : 1 < q) (cop : b.Coprime q)
    (ht : ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t) :
    ∃ S ⊆ (unitaryDivisors (b*q)).filter (· < b*q), ∑ d ∈ S, d = t := by
  simpa only [mul_zero,add_zero] using join_sums (v := 0) hb hq cop ht
    ⟨∅,empty_subset _,sum_empty⟩ 0 (Or.inl rfl)

theorem twice {b q f L U : ℕ}
    (hb : 1 < b) (hq : 1 < q) (hf : 1 < f) (cop : b.Coprime q) (cof : (b*q).Coprime f)
    (len : q + L ≤ U + 1)
    (bridge : q*L + L ≤ U + q + 1 ∨
      (b + L ≤ U + q + 1 ∧ q*L + L ≤ b + U + q + 1))
    (big : f + L ≤ U*(q+1)+1 ∧ f*L + L ≤ U*(q+1) + f + 1)
    (cover : ∀ t : ℕ, L ≤ t → t ≤ U →
      ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t)
    (small : ∀ t : ℕ, t < L → t % 12 = 6 →
      ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t)
    (t : ℕ) (ht : t % 12 = 6) (hu : t ≤ U*(q+1)*(f+1)) :
    ∃ S ⊆ (unitaryDivisors (b*q*f)).filter (· < b*q*f), ∑ d ∈ S, d = t := by
  have hbq : 1 < b*q := by nlinarith
  by_cases h : L ≤ t
  · exact extend_band hbq hf cof big.1 (Or.inl big.2)
      (extend_band hb hq cop len bridge cover) t h hu
  exact carry hbq hf cof (carry hb hq cop (small t (by omega) ht))

theorem ratios {b s q f : ℕ} (h : s < 2*b) (hp : s*(q+1) < 2*b*q)
    (hord : q < f) (hab : 2*b*q*f < s*(q+1)*(f+1)) :
    (2*b-s)*q < 2*s + (2*b-s) ∧
    ∀ k : ℕ, k + s*(q+1) ≤ 2*b*q → k*f < s*(q+1) := by
  have hf (k : ℕ) (hk : k + s*(q+1) ≤ 2*b*q) : k*f < s*(q+1) := by
    nlinarith only [hab,Nat.mul_le_mul_right f hk]
  refine ⟨?_,hf⟩
  have hq : (2*b*q-s*(q+1))*q < s*(q+1) :=
    lt_of_le_of_lt (Nat.mul_le_mul_left _ hord.le) (hf _ (by omega))
  by_contra! hbad
  have hn := Nat.sub_add_cancel h.le
  have hm := Nat.sub_add_cancel hp.le
  nlinarith only [Nat.mul_le_mul_right q hbad, congrArg (· * q) hn, hn,
    congrArg (· * q) hm, congrArg (· * (q*q)) hn, hq,hp]

lemma upper {b s q f U : ℕ} (h : s*(q+1) < 2*b*q)
    (hf : s ≤ U*(f+1)) :
    s*(q+1)*(f+1)-2*(b*q*f) ≤ U*(q+1)*(f+1) := by
  have hh : s*(q+1)*(f+1) ≤ U*(q+1)*(f+1) + 2*(b*q*f) := by
    nlinarith only [Nat.mul_le_mul_right (q+1) hf, Nat.mul_le_mul_right f h.le]
  omega

lemma row_7_11 {q f : ℕ} (_h : 11 < q) (hf : q < f)
    (cop : Nat.Coprime 1155 q) (cof : Nat.Coprime (1155*q) f)
    (hp : 2304*(q+1) < 2*1155*q)
    (hab : 2*1155*q*f < 2304*(q+1)*(f+1))
    (hm : (2304*(q+1)*(f+1) - 2*(1155*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1155*q*f)).filter (· < 1155*q*f),
      ∑ x ∈ S, x = 2304*(q+1)*(f+1) - 2*(1155*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 6 (by omega)
  refine twice (L := 3) (U := 1000) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    omega

lemma row_7_13 {q f : ℕ} (_h : 13 < q) (hf : q < f)
    (cop : Nat.Coprime 1365 q) (cof : Nat.Coprime (1365*q) f)
    (hp : 2688*(q+1) < 2*1365*q)
    (hab : 2*1365*q*f < 2688*(q+1)*(f+1))
    (hm : (2688*(q+1)*(f+1) - 2*(1365*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1365*q*f)).filter (· < 1365*q*f),
      ∑ x ∈ S, x = 2688*(q+1)*(f+1) - 2*(1365*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 42 (by omega)
  refine twice (L := 3) (U := 1000) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,13,15,21,35,39,65,91,105,195,273,455] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    omega

lemma row_7_17 {q f : ℕ} (_h : 17 < q) (hf : q < f)
    (cop : Nat.Coprime 1785 q) (cof : Nat.Coprime (1785*q) f)
    (hp : 3456*(q+1) < 2*1785*q)
    (hab : 2*1785*q*f < 3456*(q+1)*(f+1))
    (hm : (3456*(q+1)*(f+1) - 2*(1785*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1785*q*f)).filter (· < 1785*q*f),
      ∑ x ∈ S, x = 3456*(q+1)*(f+1) - 2*(1785*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 78 (by omega)
  refine twice (L := 18) (U := 1500) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,15,17,21,35,51,85,105,119,255,357,595] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 := by omega
    subst t
    exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_7_19 {q f : ℕ} (_h : 19 < q) (hf : q < f)
    (cop : Nat.Coprime 1995 q) (cof : Nat.Coprime (1995*q) f)
    (hp : 3840*(q+1) < 2*1995*q)
    (hab : 2*1995*q*f < 3840*(q+1)*(f+1))
    (hm : (3840*(q+1)*(f+1) - 2*(1995*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1995*q*f)).filter (· < 1995*q*f),
      ∑ x ∈ S, x = 3840*(q+1)*(f+1) - 2*(1995*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 60 (by omega)
  refine twice (L := 18) (U := 1500) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,15,19,21,35,57,95,105,133,285,399,665] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 := by omega
    subst t
    exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_7_23 {q f : ℕ} (_h : 23 < q) (hf : q < f)
    (cop : Nat.Coprime 2415 q) (cof : Nat.Coprime (2415*q) f)
    (hp : 4608*(q+1) < 2*2415*q)
    (hab : 2*2415*q*f < 4608*(q+1)*(f+1))
    (hm : (4608*(q+1)*(f+1) - 2*(2415*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (2415*q*f)).filter (· < 2415*q*f),
      ∑ x ∈ S, x = 4608*(q+1)*(f+1) - 2*(2415*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 54 (by omega)
  refine twice (L := 18) (U := 1500) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,15,21,23,35,69,105,115,161,345,483,805] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 := by omega
    subst t
    exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_7_29 {q f : ℕ} (_h : 29 < q) (hf : q < f)
    (cop : Nat.Coprime 3045 q) (cof : Nat.Coprime (3045*q) f)
    (hp : 5760*(q+1) < 2*3045*q)
    (hab : 2*3045*q*f < 5760*(q+1)*(f+1))
    (hm : (5760*(q+1)*(f+1) - 2*(3045*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3045*q*f)).filter (· < 3045*q*f),
      ∑ x ∈ S, x = 5760*(q+1)*(f+1) - 2*(3045*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 180 (by omega)
  refine twice (L := 18) (U := 1500) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,15,21,29,35,87,105,145,203,435,609,1015] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 := by omega
    subst t
    exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_7_31 {q f : ℕ} (_h : 31 < q) (hf : q < f)
    (cop : Nat.Coprime 3255 q) (cof : Nat.Coprime (3255*q) f)
    (hp : 6144*(q+1) < 2*3255*q)
    (hab : 2*3255*q*f < 6144*(q+1)*(f+1))
    (hm : (6144*(q+1)*(f+1) - 2*(3255*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3255*q*f)).filter (· < 3255*q*f),
      ∑ x ∈ S, x = 6144*(q+1)*(f+1) - 2*(3255*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 78 (by omega)
  refine twice (L := 18) (U := 1500) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,7,15,21,31,35,93,105,155,217,465,651,1085] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 := by omega
    subst t
    exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_11_13 {q f : ℕ} (_h : 13 < q) (hf : q < f)
    (cop : Nat.Coprime 2145 q) (cof : Nat.Coprime (2145*q) f)
    (hp : 4032*(q+1) < 2*2145*q)
    (hab : 2*2145*q*f < 4032*(q+1)*(f+1))
    (hm : (4032*(q+1)*(f+1) - 2*(2145*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (2145*q*f)).filter (· < 2145*q*f),
      ∑ x ∈ S, x = 4032*(q+1)*(f+1) - 2*(2145*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 96 (by omega)
  refine twice (L := 30) (U := 1700) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,11,13,15,33,39,55,65,143,165,195,429,715] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 ∨ t = 18 := by omega
    rcases e with rfl|rfl
    · exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl
    · exact certificate (L := 18) (U := 18) [3,15] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_11_17 {q f : ℕ} (_h : 17 < q) (hf : q < f)
    (cop : Nat.Coprime 2805 q) (cof : Nat.Coprime (2805*q) f)
    (hp : 5184*(q+1) < 2*2805*q)
    (hab : 2*2805*q*f < 5184*(q+1)*(f+1))
    (hm : (5184*(q+1)*(f+1) - 2*(2805*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (2805*q*f)).filter (· < 2805*q*f),
      ∑ x ∈ S, x = 5184*(q+1)*(f+1) - 2*(2805*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 354 (by omega)
  refine twice (L := 30) (U := 1700) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,11,15,17,33,51,55,85,165,187,255,561,935] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 ∨ t = 18 := by omega
    rcases e with rfl|rfl
    · exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl
    · exact certificate (L := 18) (U := 18) [3,15] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_11_19 {q f : ℕ} (_h : 19 < q) (hf : q < f)
    (cop : Nat.Coprime 3135 q) (cof : Nat.Coprime (3135*q) f)
    (hp : 5760*(q+1) < 2*3135*q)
    (hab : 2*3135*q*f < 5760*(q+1)*(f+1))
    (hm : (5760*(q+1)*(f+1) - 2*(3135*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3135*q*f)).filter (· < 3135*q*f),
      ∑ x ∈ S, x = 5760*(q+1)*(f+1) - 2*(3135*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 360 (by omega)
  refine twice (L := 30) (U := 1700) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,11,15,19,33,55,57,95,165,209,285,627,1045] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 ∨ t = 18 := by omega
    rcases e with rfl|rfl
    · exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl
    · exact certificate (L := 18) (U := 18) [3,15] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

lemma row_13_17 {q f : ℕ} (_h : 17 < q) (hf : q < f)
    (cop : Nat.Coprime 3315 q) (cof : Nat.Coprime (3315*q) f)
    (hp : 6048*(q+1) < 2*3315*q)
    (hab : 2*3315*q*f < 6048*(q+1)*(f+1))
    (hm : (6048*(q+1)*(f+1) - 2*(3315*q*f)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3315*q*f)).filter (· < 3315*q*f),
      ∑ x ∈ S, x = 6048*(q+1)*(f+1) - 2*(3315*q*f) := by
  obtain ⟨le,bd⟩ := ratios (by decide) hp hf hab
  have bnd := bd 354 (by omega)
  refine twice (L := 30) (U := 1700) (by decide) (by omega) (by omega) cop cof
    (by omega) (by omega) (by omega) ?_ ?_ _ hm (upper hp (by omega))
  · exact certificate [1,3,5,13,15,17,39,51,65,85,195,221,255,663,1105] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro t ht em
    have e : t = 6 ∨ t = 18 := by omega
    rcases e with rfl|rfl
    · exact certificate (L := 6) (U := 6) [1,5] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl
    · exact certificate (L := 18) (U := 18) [3,15] (by decide) (by decide) (by decide) (by decide) _ le_rfl le_rfl

theorem compare_six {a b c d e f A B C D E F : ℕ}
    (h : 2*(a*b*c*d*e*f) < (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1))
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hd : D ≤ d) (he : E ≤ e) (hf : F ≤ f)
    (pos : 0 < A*B*C*D*E*F) :
    2*(A*B*C*D*E*F) < (A+1)*(B+1)*(C+1)*(D+1)*(E+1)*(F+1) := by
  by_contra! h'
  have one {i j : ℕ} (u : i ≤ j) : i*(j+1) ≤ (i+1)*j := by nlinarith
  have cmp := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (one ha) (one hb)) (one hc)) (one hd)) (one he)) (one hf)
  apply (Nat.mul_lt_mul_of_pos_left h pos).not_ge
  calc
    _ = _ := (show A*B*C*D*E*F * ((a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)) =
      A*(a+1)*(B*(b+1))*(C*(c+1))*(D*(d+1))*(E*(e+1))*(F*(f+1)) by ac_rfl)
    _ ≤ _ := cmp
    _ = ((A+1)*(B+1)*(C+1)*(D+1)*(E+1)*(F+1))*(a*b*c*d*e*f) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right (a*b*c*d*e*f) h').trans_eq (by ac_rfl)

set_option maxHeartbeats 1500000 in
lemma finite_list : ∀ i j : Fin 33, let c := i.val; let d := j.val
    7 ≤ c → c < d → c%2 = 1 → d%2 = 1 → Nat.Coprime 15 c → Nat.Coprime 15 d →
    2*(3*5*c*d*(d+2)*(d+4)) < (3+1)*(5+1)*(c+1)*(d+1)*(d+2+1)*(d+4+1) →
    (c = 7 ∧ d = 11) ∨
    (c = 7 ∧ d = 13) ∨
    (c = 7 ∧ d = 17) ∨
    (c = 7 ∧ d = 19) ∨
    (c = 7 ∧ d = 23) ∨
    (c = 7 ∧ d = 29) ∨
    (c = 7 ∧ d = 31) ∨
    (c = 11 ∧ d = 13) ∨
    (c = 11 ∧ d = 17) ∨
    (c = 11 ∧ d = 19) ∨
    (c = 13 ∧ d = 17) := by decide +kernel

theorem classify {a b c d e f : ℕ}
    (ha : 1 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (oa : a%2=1) (ob : b%2=1) (oc : c%2=1) (od : d%2=1) (oe : e%2=1) (of' : f%2=1)
    (ac : a.Coprime c) (bc : b.Coprime c) (ad : a.Coprime d) (bd : b.Coprime d)
    (ae : a.Coprime e)
    (h : 2*(a*b*c*d*e*f) < (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)) :
    a = 3 ∧ b = 5 ∧ ((c = 7 ∧ d = 11) ∨
    (c = 7 ∧ d = 13) ∨
    (c = 7 ∧ d = 17) ∨
    (c = 7 ∧ d = 19) ∨
    (c = 7 ∧ d = 23) ∨
    (c = 7 ∧ d = 29) ∨
    (c = 7 ∧ d = 31) ∨
    (c = 11 ∧ d = 13) ∨
    (c = 11 ∧ d = 17) ∨
    (c = 11 ∧ d = 19) ∨
    (c = 13 ∧ d = 17)) := by
  have a3 : a = 3 := by
    by_contra hn
    have := compare_six h (show 5 ≤ a by omega) (show 7 ≤ b by omega) (show 9 ≤ c by omega)
      (show 11 ≤ d by omega) (show 13 ≤ e by omega) (show 15 ≤ f by omega) (by decide)
    norm_num at this
  subst a
  have c9 : c ≠ 9 := by rintro rfl; exact absurd ac (by decide)
  have e15 : e ≠ 15 := by rintro rfl; exact absurd ae (by decide)
  have b5 : b = 5 := by
    by_contra hn
    have := compare_six h (le_refl 3) (show 7 ≤ b by omega) (show 11 ≤ c by omega)
      (show 13 ≤ d by omega) (show 17 ≤ e by omega) (show 19 ≤ f by omega) (by decide)
    norm_num at this
  subst b
  have dd : d < 33 := by
    by_contra! hn
    have := compare_six h (le_refl 3) (le_refl 5) (show 7 ≤ c by omega) hn
      (show 33 ≤ e by omega) (show 33 ≤ f by omega) (by decide)
    norm_num at this
  have cc : 7 ≤ c := by omega
  have cp : 0 < c := by omega
  have dp : 0 < d := by omega
  have cmp := compare_six h (le_refl 3) (le_refl 5) (le_refl c) (le_refl d)
    (show d+2 ≤ e by omega) (show d+4 ≤ f by omega) (by positivity)
  exact ⟨rfl,rfl,finite_list ⟨c,by omega⟩ ⟨d,dd⟩ cc hcd oc od
    (ac.mul_left bc) (ad.mul_left bd) cmp⟩

-- The multiplicativity and sorted prime-power argument below adapt
-- @7fff-zip, PR #162801 (including its adaptation of proofs/oeis-a063719.lean).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/proofs/oeis-a064114.R1.H1.R1.H1.lean
-- The next three lemmas are adapted from proofs/oeis-a063719.lean (same definition of usigma).
theorem usigma_eq (x : ℕ) :
    usigma x = ∑ d ∈ x.divisors, if Nat.Coprime d (x / d) then d else 0 :=
  Finset.sum_filter _ _

theorem usigma_mul {m n : ℕ} (h : m.Coprime n) : usigma (m * n) = usigma m * usigma n := by
  rw [usigma_eq, usigma_eq, usigma_eq, Nat.divisors_mul, Finset.mul_def,
    Finset.sum_image (fun p hp q hq hpq => h.mul_injOn_divisors hp hq hpq), Finset.sum_product,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun a ha => Finset.sum_congr rfl (fun b hb => ?_))
  have ha' := Nat.dvd_of_mem_divisors ha
  have hb' := Nat.dvd_of_mem_divisors hb
  simp only
  rw [← Nat.div_mul_div_comm ha' hb']
  have c1 : Nat.Coprime a (n / b) :=
    (h.coprime_dvd_left ha').coprime_dvd_right (Nat.div_dvd_of_dvd hb')
  have c2 : Nat.Coprime b (m / a) :=
    (h.symm.coprime_dvd_left hb').coprime_dvd_right (Nat.div_dvd_of_dvd ha')
  have key : Nat.Coprime (a * b) (m / a * (n / b)) ↔
      Nat.Coprime a (m / a) ∧ Nat.Coprime b (n / b) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]
    tauto
  rw [if_congr key rfl rfl, ite_zero_mul_ite_zero]

theorem usigma_prime_pow (q f : ℕ) (hq : q.Prime) (hf : 1 ≤ f) : usigma (q ^ f) = q ^ f + 1 := by
  have hlt : 1 < q ^ f := Nat.one_lt_pow (by omega) hq.one_lt
  have hset : (q ^ f).divisors.filter (fun d => Nat.Coprime d (q ^ f / d)) = {1, q ^ f} := by
    ext d
    simp only [Finset.mem_filter, Nat.mem_divisors_prime_pow hq, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨⟨i, hi, rfl⟩, hc⟩
      rw [Nat.pow_div hi hq.pos] at hc
      rcases Nat.eq_zero_or_pos i with h0 | hpos
      · left; simp [h0]
      · right
        by_contra hne
        have hi' : i < f := lt_of_le_of_ne hi (fun h => hne (by rw [h]))
        have h1 : Nat.Coprime q q :=
          (hc.coprime_dvd_left (dvd_pow_self q hpos.ne')).coprime_dvd_right
            (dvd_pow_self q (by omega))
        exact hq.one_lt.ne' ((Nat.coprime_self q).1 h1)
    · rintro (rfl | rfl)
      · exact ⟨⟨0, by omega, by simp⟩, by simp⟩
      · exact ⟨⟨f, le_rfl, rfl⟩, by simp [Nat.div_self (by omega : 0 < q ^ f)]⟩
  rw [usigma, unitaryDivisors, hset, Finset.sum_pair (by omega)]
  ring

theorem usigma_one : usigma 1 = 1 := by decide

/-- usigma of a product of pairwise coprime factors. -/
theorem usigma_prod (s : Finset ℕ) (g : ℕ → ℕ)
    (hc : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → Nat.Coprime (g p) (g q)) :
    usigma (∏ p ∈ s, g p) = ∏ p ∈ s, usigma (g p) := by
  induction s using Finset.induction_on with
  | empty => simp [usigma_one]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    have cop : Nat.Coprime (g a) (∏ p ∈ s, g p) := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact hc a (Finset.mem_insert_self a s) q (Finset.mem_insert_of_mem hq)
        (fun h => ha (h ▸ hq))
    rw [usigma_mul cop, ih (fun p hp q hq hpq =>
      hc p (Finset.mem_insert_of_mem hp) q (Finset.mem_insert_of_mem hq) hpq)]

theorem usigma_factor {n : ℕ} (hn : n ≠ 0) :
    usigma n = ∏ p ∈ n.primeFactors, (p ^ n.factorization p + 1) := by
  conv_lhs => rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [usigma_prod]
  · refine Finset.prod_congr rfl (fun p hp => ?_)
    have hpp := Nat.prime_of_mem_primeFactors hp
    exact usigma_prime_pow p _ hpp
      (Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp
        (by rwa [Nat.support_factorization])))
  · intro p hp q hq hpq
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)

lemma blocks {n : ℕ} (hn : 0 < n) (odd : ¬2 ∣ n) :
    ∃ B : List ℕ, B.length = n.primeFactors.card ∧ B.Pairwise (· < ·) ∧
      B.Pairwise Nat.Coprime ∧ (∀ b ∈ B, b%2 = 1 ∧ 1 < b ∧ usigma b = b+1) ∧
      n = B.prod ∧ usigma n = (B.map (· + 1)).prod := by
  have hn0 : n ≠ 0 := hn.ne'
  have hpos : ∀ p ∈ n.primeFactors, 1 ≤ n.factorization p := fun p hp =>
    Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization]))
  have hginj : Set.InjOn (fun p => p ^ n.factorization p) (n.primeFactors : Set ℕ) := by
    intro p hp q hq hpq
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hqp := Nat.prime_of_mem_primeFactors hq
    have h1 : p ∣ p ^ n.factorization p := dvd_pow_self p (by have := hpos p hp; omega)
    have h2 : p ∣ q ^ n.factorization q := by
      have e : p ^ n.factorization p = q ^ n.factorization q := hpq
      rw [e] at h1; exact h1
    exact (Nat.prime_dvd_prime_iff_eq hpp hqp).mp (hpp.dvd_of_dvd_pow h2)
  set B := n.primeFactors.image (fun p => p ^ n.factorization p) with hB
  have hprodB : n = ∏ x ∈ B, x := by
    rw [Finset.prod_image hginj]; exact Nat.prod_primeFactors_pow_factorization hn0
  have hsigB : usigma n = ∏ x ∈ B, (x + 1) := by
    rw [Finset.prod_image hginj]; exact usigma_factor hn0
  have hcardB : B.card = n.primeFactors.card := Finset.card_image_of_injOn hginj
  have hBodd : ∀ x ∈ B, x % 2 = 1 := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    have hpn : p ∣ n := Nat.dvd_of_mem_primeFactors hp
    have hpo : Odd p := by
      rcases (Nat.prime_of_mem_primeFactors hp).eq_two_or_odd' with h | h
      · exact absurd (h ▸ hpn) odd
      · exact h
    exact Nat.odd_iff.mp (hpo.pow)
  have hBgt : ∀ x ∈ B, 1 < x := by
    intro x hx
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    exact Nat.one_lt_pow (by have := hpos p hp; omega) (Nat.prime_of_mem_primeFactors hp).one_lt
  have hBcop : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → Nat.Coprime x y := by
    intro x hx y hy hxy
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hy
    have hpq : p ≠ q := fun h => hxy (h ▸ rfl)
    exact Nat.Coprime.pow _ _ ((Nat.coprime_primes (Nat.prime_of_mem_primeFactors hp)
      (Nat.prime_of_mem_primeFactors hq)).mpr hpq)
  have hsorted : B.sort.Pairwise (· < ·) := (Finset.sortedLT_sort B).pairwise
  have hmem : ∀ x, x ∈ B.sort ↔ x ∈ B := fun x => Finset.mem_sort _
  have hprodL : n = (B.sort.map id).prod := by
    rw [hprodB]
    conv_lhs => rw [← Finset.sort_toFinset B (fun a b => a ≤ b)]
    exact List.prod_toFinset _ (Finset.sort_nodup B _)
  have hsigL : usigma n = (B.sort.map (· + 1)).prod := by
    rw [hsigB]
    conv_lhs => rw [← Finset.sort_toFinset B (fun a b => a ≤ b)]
    exact List.prod_toFinset _ (Finset.sort_nodup B _)
  have hLodd : ∀ x ∈ B.sort, x % 2 = 1 := fun x hx => hBodd x ((hmem x).1 hx)
  have hLgt : ∀ x ∈ B.sort, 1 < x := fun x hx => hBgt x ((hmem x).1 hx)
  have hLcop : B.sort.Pairwise Nat.Coprime := hsorted.imp_of_mem
    (fun ha hb hab => hBcop _ ((hmem _).1 ha) _ ((hmem _).1 hb) (ne_of_lt hab))

  refine ⟨B.sort, by rw [Finset.length_sort,hcardB],hsorted,hLcop,?_,by simpa using hprodL,hsigL⟩
  intro b hb
  refine ⟨hLodd b hb,hLgt b hb,?_⟩
  obtain ⟨p,hp,rfl⟩ := Finset.mem_image.mp ((hmem b).mp hb)
  exact usigma_prime_pow p _ (Nat.prime_of_mem_primeFactors hp) (hpos p hp)

lemma drop_last {m f n : ℕ} (hn : 0 < n) (ne : n = m*f) (hf : 1 < f)
    (cop : m.Coprime f)
    (prim : ∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) : usigma m < 2*m := by
  subst n
  have hm : 0 < m := Nat.pos_of_dvd_of_pos (dvd_mul_right _ _) hn
  apply prim m _ (by nlinarith)
  exact mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right _ _,hn.ne'⟩,
    by rwa [Nat.mul_div_cancel_left _ hm]⟩

set_option maxHeartbeats 1500000 in
theorem six {n : ℕ} (hn : 0 < n) (odd : ¬2 ∣ n) (ab : IsUnitaryAbundant n)
    (card : n.primeFactors.card = 6)
    (prim : ∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) :
    ∃ S ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ S, d = usigma n - 2*n := by
  obtain ⟨B,hB,ltB,cop,props,prodB,sigB⟩ := blocks hn odd
  rw [card] at hB
  rcases B with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨q,_|⟨f,_|⟨g,L⟩⟩⟩⟩⟩⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hB <;> try omega
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,
    mul_one,← mul_assoc] at ltB cop props prodB sigB
  obtain ⟨⟨oa,ha,_⟩,⟨ob,_,_⟩,⟨oc,_,_⟩,⟨od,_,_⟩,⟨oq,_,_⟩,⟨of',hf,sf⟩⟩ := props
  have cmp : 2*(a*b*c*d*q*f) < (a+1)*(b+1)*(c+1)*(d+1)*(q+1)*(f+1) := by
    rw [← prodB, ← sigB]; exact ab
  have hdq : d < q := by tauto
  have hqf : q < f := by tauto
  obtain ⟨rfl,rfl,cs⟩ := classify ha (by tauto) (by tauto) (by tauto) hdq hqf
    oa ob oc od oq of' (by tauto) (by tauto) (by tauto) (by tauto) (by tauto) cmp
  have cq : (3*5*c*d).Coprime q := by simp only [Nat.coprime_mul_iff_left]; tauto
  have cf : (3*5*c*d*q).Coprime f := by simp only [Nat.coprime_mul_iff_left]; tauto
  have ht := drop_last hn prodB hf cf prim
  have sp : usigma (3*5*c*d*q) = 4*6*(c+1)*(d+1)*(q+1) := by
    rw [prodB, usigma_mul cf,sf] at sigB
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < f+1) sigB
  rw [sp] at ht
  have hm : (usigma n - 2*n) % 12 = 6 := by
    have dn : 3 ∣ n := by
      rw [prodB, mul_assoc, mul_assoc, mul_assoc, mul_assoc]
      exact dvd_mul_right _ _
    have ds : 12 ∣ usigma n := by
      rw [sigB]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left (by decide : 12 ∣ 4*6) _) _) _) _
    unfold IsUnitaryAbundant at ab
    omega
  rw [sigB,prodB] at hm ⊢
  have hh : 2*(3*5*c*d)*q*f < 4*6*(c+1)*(d+1)*(q+1)*(f+1) := by
    simpa only [mul_assoc] using cmp
  rw [← mul_assoc 2 _ q] at ht
  rcases cs with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact row_7_11 hdq hqf cq cf ht hh hm
  · exact row_7_13 hdq hqf cq cf ht hh hm
  · exact row_7_17 hdq hqf cq cf ht hh hm
  · exact row_7_19 hdq hqf cq cf ht hh hm
  · exact row_7_23 hdq hqf cq cf ht hh hm
  · exact row_7_29 hdq hqf cq cf ht hh hm
  · exact row_7_31 hdq hqf cq cf ht hh hm
  · exact row_11_13 hdq hqf cq cf ht hh hm
  · exact row_11_17 hdq hqf cq cf ht hh hm
  · exact row_11_19 hdq hqf cq cf ht hh hm
  · exact row_13_17 hdq hqf cq cf ht hh hm

/-- Three blocks remain. The first two intermediate deficits are k and h. -/
theorem three_bounds {b s q f g : ℕ} (h : s < 2*b)
    (hp : s*(q+1) < 2*b*q) (hp' : s*(q+1)*(f+1) < 2*b*q*f)
    (h1 : q < f) (h2 : f < g) (hab : 2*b*q*f*g < s*(q+1)*(f+1)*(g+1)) :
    let k := 2*b*q-s*(q+1)
    let y := s*(q+1)
    let r := 2*b*q*f-y*(f+1)
    (2*b-s)*q < 3*s ∧ 0 < k ∧ k*f < 2*s*(q+1) ∧
      y < k*f ∧ r = k*f-y ∧ 0 < r ∧ r*g < s*(q+1)*(f+1) := by
  let k := 2*b*q-s*(q+1)
  let y := s*(q+1)
  let r := 2*b*q*f-y*(f+1)
  have he : k+y = 2*b*q := Nat.sub_add_cancel hp.le
  have he' : r+y*(f+1) = 2*b*q*f := Nat.sub_add_cancel hp'.le
  have idn : k*f = r+y := by nlinarith only [congrArg (· * f) he,he']
  have rp : 0 < r := Nat.sub_pos_of_lt hp'
  have hg : r*g < y*(f+1) := by
    change 2*b*q*f*g < y*(f+1)*(g+1) at hab
    nlinarith only [hab,congrArg (· * g) he']
  have hr : r < y := by
    by_contra! hbad
    exact hg.not_ge (Nat.mul_le_mul hbad h2)
  have hf : k*f < 2*s*(q+1) := by unfold y at *; nlinarith only [idn,hr]
  have hq : (2*b-s)*q < 3*s := by
    have hu : k < 2*s := by
      by_contra! hc
      exact hf.not_ge (Nat.mul_le_mul hc h1)
    unfold y at he
    nlinarith only [he,hu,congrArg (· * q) (Nat.sub_add_cancel h.le)]
  exact ⟨hq, Nat.sub_pos_of_lt hp, hf, by change y < k*f; omega, by
    change r = k*f-y; omega, rp,hg⟩

lemma deficit_bound {k y f q K : ℕ} (h : y < k*f) (oft : f%2=1) (oq : q%2=1)
    (lt : q < f)
    (cert : y + K ≤ k * max (q+2) (2*((y/k+1)/2)+1)) : K ≤ k*f-y := by
  have kp : 0 < k := by by_contra! hn; simp [show k = 0 by omega] at h
  have l : y/k < f := (Nat.div_lt_iff_lt_mul kp).mpr (by rwa [mul_comm])
  have le : max (q+2) (2*((y/k+1)/2)+1) ≤ f := by omega
  have := Nat.mul_le_mul_left k le
  omega

lemma extend_three {b q f g L U : ℕ} (hb : 1 < b) (hq : 1 < q) (hf : q < f) (hg : f < g)
    (cop : b.Coprime q) (cof : (b*q).Coprime f) (cog : (b*q*f).Coprime g)
    (len : q + L ≤ U + 1)
    (bridge : q*L + L ≤ U + q + 1 ∨
      (b + L ≤ U + q + 1 ∧ q*L + L ≤ b + U + q + 1))
    (big : f + L ≤ U*(q+1)+1 ∧ f*L + L ≤ U*(q+1) + f + 1)
    (last : g + L ≤ U*(q+1)*(f+1)+1 ∧ g*L + L ≤ U*(q+1)*(f+1)+g+1)
    (cover : ∀ t : ℕ, L ≤ t → t ≤ U →
      ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t)
    (t : ℕ)
    (small : t < L → ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t)
    (hu : t ≤ U*(q+1)*(f+1)*(g+1)) :
    ∃ S ⊆ (unitaryDivisors (b*q*f*g)).filter (· < b*q*f*g), ∑ d ∈ S, d = t := by
  have hbq : 1 < b*q := by nlinarith
  have hbqf : 1 < b*q*f := by nlinarith
  have hf' : 1 < f := by omega
  have hg' : 1 < g := by omega
  by_cases h : L ≤ t
  · exact extend_band hbqf hg' cog last.1 (Or.inl last.2)
      (extend_band hbq hf' cof big.1 (Or.inl big.2)
        (extend_band hb hq cop len bridge cover)) t h hu
  exact carry hbqf hg' cog (carry hbq hf' cof (carry hb hq cop (small (by omega))))

lemma last_upper {b s q f g U : ℕ} (h : s*(q+1)*(f+1) < 2*b*q*f)
    (hg : s ≤ U*(g+1)) :
    s*(q+1)*(f+1)*(g+1)-2*(b*q*f*g) ≤ U*(q+1)*(f+1)*(g+1) := by
  have hh : s*(q+1)*(f+1)*(g+1) ≤ U*(q+1)*(f+1)*(g+1) + 2*(b*q*f*g) := by
    nlinarith only [Nat.mul_le_mul_right ((q+1)*(f+1)) hg, Nat.mul_le_mul_right g h.le]
  omega

lemma specific {n t : ℕ} (ds : List ℕ) (hn : 0 < n)
    (ok : ds.all (fun d => decide (d < n ∧ n % d = 0 ∧ d.Coprime (n/d))) = true)
    (nd : ds.Nodup) (total : ds.sum = t) :
    ∃ S ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ S, d = t := by
  refine ⟨ds.toFinset, ?_, ?_⟩
  · intro d hd
    have h := of_decide_eq_true (List.all_eq_true.mp ok d (List.mem_toFinset.mp hd))
    exact mem_filter.mpr ⟨mem_filter.mpr ⟨Nat.mem_divisors.mpr
      ⟨Nat.dvd_of_mod_eq_zero h.2.1,hn.ne'⟩,h.2.2⟩,h.1⟩
  simpa using (List.sum_toFinset id nd).trans (by simpa using total)

lemma q_restrict {q f g : ℕ} (oq : q%2=1) (of' : f%2=1) (og : g%2=1)
    (hf : q < f) (hg : f < g) (cq : Nat.Coprime 1155 q)
    (cg : Nat.Coprime (1155*q*f) g) (uq : usigma q = q+1)
    (ab : 2*1155*q*f*g < 2304*(q+1)*(f+1)*(g+1)) (bd : 6*q < 3*2304) :
    q ≤ 1144 ∧ q ≠ 385 := by
  have ex (p) (hp : ¬Nat.Coprime 1155 p) : q ≠ p := by rintro rfl; contradiction
  have e1 := ex 1145 (by decide)
  have e2 := ex 1149 (by decide)
  have e3 := ex 385 (by decide)
  have e4 : q ≠ 1147 := by
    intro he
    rw [he] at uq
    change usigma (31*37) = 1147+1 at uq
    rw [usigma_mul (by decide)] at uq
    have h (p : ℕ) (hp : Nat.Prime p) : usigma p = p+1 := by
      simpa using usigma_prime_pow p 1 hp le_rfl
    rw [h 31 (by decide),h 37 (by decide)] at uq
    omega
  have e5 : g ≠ 1155 := by
    intro he
    rw [he] at cg
    exact (by decide : ¬Nat.Coprime 1155 1155)
      (cg.coprime_dvd_left (dvd_mul_of_dvd_left (dvd_mul_right _ _) _))
  refine ⟨?_,e3⟩
  by_contra! h
  have u : q = 1151 := by omega
  subst q
  have v : 1153 ≤ f := by omega
  have w : 1157 ≤ g := by omega
  have hfg : 1153*g ≤ f*g := Nat.mul_le_mul_right _ v
  nlinarith only [ab,v,w,hfg, Nat.mul_le_mul_left f w]

set_option maxHeartbeats 1500000 in
lemma triple_1155 {q f g : ℕ} (_h : 11 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 1155 q) (cf : Nat.Coprime (1155*q) f) (cg : Nat.Coprime (1155*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 2304*(q+1) < 2*1155*q)
    (hp' : 2304*(q+1)*(f+1) < 2*1155*q*f)
    (hab : 2*1155*q*f*g < 2304*(q+1)*(f+1)*(g+1))
    (hm : (2304*(q+1)*(f+1)*(g+1) - 2*(1155*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1155*q*f*g)).filter (· < 1155*q*f*g),
      ∑ x ∈ S, x = 2304*(q+1)*(f+1)*(g+1) - 2*(1155*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  obtain ⟨qq,qne⟩ := q_restrict oq of' _og hf hg cq cg _uq hab le
  have klo : 18 ≤ 2*1155*q-2304*(q+1) := by omega
  have rlo : 6 ≤ 2*1155*q*f-2304*(q+1)*(f+1) := by
    have d1 : 6 ∣ 2*1155*q*f := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    have d2 : 6 ∣ 2304*(q+1)*(f+1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    have dv := Nat.dvd_sub d1 d2
    omega
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 2304] at gbd
  refine extend_three (L := 3) (U := 1146) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 1146]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,11,15,21,33,35,55,77,105,165,231,385] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    omega

set_option maxHeartbeats 1500000 in
lemma triple_1365 {q f g : ℕ} (_h : 13 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 1365 q) (cf : Nat.Coprime (1365*q) f) (cg : Nat.Coprime (1365*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 2688*(q+1) < 2*1365*q)
    (hp' : 2688*(q+1)*(f+1) < 2*1365*q*f)
    (hab : 2*1365*q*f*g < 2688*(q+1)*(f+1)*(g+1))
    (hm : (2688*(q+1)*(f+1)*(g+1) - 2*(1365*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1365*q*f*g)).filter (· < 1365*q*f*g),
      ∑ x ∈ S, x = 2688*(q+1)*(f+1)*(g+1) - 2*(1365*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have klo : 42 ≤ 2*1365*q-2688*(q+1) := by omega
  have rlo : 6 ≤ 2*1365*q*f-2688*(q+1)*(f+1) := by
    have d1 : 6 ∣ 2*1365*q*f := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    have d2 : 6 ∣ 2688*(q+1)*(f+1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (by decide) _) _
    have dv := Nat.dvd_sub d1 d2
    omega
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 2688] at gbd
  refine extend_three (L := 3) (U := 1320) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 1320]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,13,15,21,35,39,65,91,105,195,273,455] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    omega

set_option maxHeartbeats 1500000 in
lemma triple_1785 {q f g : ℕ} (h : 17 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 1785 q) (cf : Nat.Coprime (1785*q) f) (cg : Nat.Coprime (1785*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 3456*(q+1) < 2*1785*q)
    (hp' : 3456*(q+1)*(f+1) < 2*1785*q*f)
    (hab : 2*1785*q*f*g < 3456*(q+1)*(f+1)*(g+1))
    (hm : (3456*(q+1)*(f+1)*(g+1) - 2*(1785*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1785*q*f*g)).filter (· < 1785*q*f*g),
      ∑ x ∈ S, x = 3456*(q+1)*(f+1)*(g+1) - 2*(1785*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 91, let w := i.val
      17 < w → w%2=1 → Nat.Coprime 1785 w → 3456*(w+1) < 2*1785*w →
      let k := 2*1785*w-3456*(w+1)
      let y := 3456*(w+1)
      78 ≤ k ∧ y + 32 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 32 ≤ 2*1785*q*f-3456*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 3456] at gbd
  refine extend_three (L := 15) (U := 1656) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 1656]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,15,17,21,35,51,85,105,119,255,357,595] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 3456*(q+1)*(f+1)*(g+1) - 2*(1785*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_1995 {q f g : ℕ} (h : 19 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 1995 q) (cf : Nat.Coprime (1995*q) f) (cg : Nat.Coprime (1995*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 3840*(q+1) < 2*1995*q)
    (hp' : 3840*(q+1)*(f+1) < 2*1995*q*f)
    (hab : 2*1995*q*f*g < 3840*(q+1)*(f+1)*(g+1))
    (hm : (3840*(q+1)*(f+1)*(g+1) - 2*(1995*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (1995*q*f*g)).filter (· < 1995*q*f*g),
      ∑ x ∈ S, x = 3840*(q+1)*(f+1)*(g+1) - 2*(1995*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 77, let w := i.val
      19 < w → w%2=1 → Nat.Coprime 1995 w → 3840*(w+1) < 2*1995*w →
      let k := 2*1995*w-3840*(w+1)
      let y := 3840*(w+1)
      210 ≤ k ∧ y + 40 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 40 ≤ 2*1995*q*f-3840*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 3840] at gbd
  refine extend_three (L := 18) (U := 1827) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 1827]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,15,19,21,35,57,95,105,133,285,399,665] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 3840*(q+1)*(f+1)*(g+1) - 2*(1995*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_2415 {q f g : ℕ} (h : 23 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 2415 q) (cf : Nat.Coprime (2415*q) f) (cg : Nat.Coprime (2415*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 4608*(q+1) < 2*2415*q)
    (hp' : 4608*(q+1)*(f+1) < 2*2415*q*f)
    (hab : 2*2415*q*f*g < 4608*(q+1)*(f+1)*(g+1))
    (hm : (4608*(q+1)*(f+1)*(g+1) - 2*(2415*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (2415*q*f*g)).filter (· < 2415*q*f*g),
      ∑ x ∈ S, x = 4608*(q+1)*(f+1)*(g+1) - 2*(2415*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 63, let w := i.val
      23 < w → w%2=1 → Nat.Coprime 2415 w → 4608*(w+1) < 2*2415*w →
      let k := 2*2415*w-4608*(w+1)
      let y := 4608*(w+1)
      942 ≤ k ∧ y + 40 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 40 ≤ 2*2415*q*f-4608*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 4608] at gbd
  refine extend_three (L := 18) (U := 2175) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2175]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,15,21,23,35,69,105,115,161,345,483,805] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 4608*(q+1)*(f+1)*(g+1) - 2*(2415*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_3045 {q f g : ℕ} (h : 29 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3045 q) (cf : Nat.Coprime (3045*q) f) (cg : Nat.Coprime (3045*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 5760*(q+1) < 2*3045*q)
    (hp' : 5760*(q+1)*(f+1) < 2*3045*q*f)
    (hab : 2*3045*q*f*g < 5760*(q+1)*(f+1)*(g+1))
    (hm : (5760*(q+1)*(f+1)*(g+1) - 2*(3045*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3045*q*f*g)).filter (· < 3045*q*f*g),
      ∑ x ∈ S, x = 5760*(q+1)*(f+1)*(g+1) - 2*(3045*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 53, let w := i.val
      29 < w → w%2=1 → Nat.Coprime 3045 w → 5760*(w+1) < 2*3045*w →
      let k := 2*3045*w-5760*(w+1)
      let y := 5760*(w+1)
      4470 ≤ k ∧ y + 40 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 40 ≤ 2*3045*q*f-5760*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 5760] at gbd
  refine extend_three (L := 18) (U := 2697) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2697]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,15,21,29,35,87,105,145,203,435,609,1015] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 5760*(q+1)*(f+1)*(g+1) - 2*(3045*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_3255 {q f g : ℕ} (h : 31 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3255 q) (cf : Nat.Coprime (3255*q) f) (cg : Nat.Coprime (3255*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 6144*(q+1) < 2*3255*q)
    (hp' : 6144*(q+1)*(f+1) < 2*3255*q*f)
    (hab : 2*3255*q*f*g < 6144*(q+1)*(f+1)*(g+1))
    (hm : (6144*(q+1)*(f+1)*(g+1) - 2*(3255*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3255*q*f*g)).filter (· < 3255*q*f*g),
      ∑ x ∈ S, x = 6144*(q+1)*(f+1)*(g+1) - 2*(3255*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 51, let w := i.val
      31 < w → w%2=1 → Nat.Coprime 3255 w → 6144*(w+1) < 2*3255*w →
      let k := 2*3255*w-6144*(w+1)
      let y := 6144*(w+1)
      5000 ≤ k ∧ y + 40 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 40 ≤ 2*3255*q*f-6144*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 6144] at gbd
  refine extend_three (L := 18) (U := 2871) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2871]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,15,21,31,35,93,105,155,217,465,651,1085] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 6144*(q+1)*(f+1)*(g+1) - 2*(3255*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1500000 in
lemma triple_3885 {q f g : ℕ} (h : 37 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3885 q) (cf : Nat.Coprime (3885*q) f) (cg : Nat.Coprime (3885*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 7296*(q+1) < 2*3885*q)
    (hp' : 7296*(q+1)*(f+1) < 2*3885*q*f)
    (hab : 2*3885*q*f*g < 7296*(q+1)*(f+1)*(g+1))
    (_hm : (7296*(q+1)*(f+1)*(g+1) - 2*(3885*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3885*q*f*g)).filter (· < 3885*q*f*g),
      ∑ x ∈ S, x = 7296*(q+1)*(f+1)*(g+1) - 2*(3885*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 47, let w := i.val
      37 < w → w%2=1 → Nat.Coprime 3885 w → 7296*(w+1) < 2*3885*w →
      let k := 2*3885*w-7296*(w+1)
      let y := 7296*(w+1)
      11000 ≤ k ∧ y + 210000 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 210000 ≤ 2*3885*q*f-7296*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 7296] at gbd
  have fmax : f ≤ 62 := by omega
  have qmax : q ≤ 46 := by omega
  have qs : (q+1)*(f+1) ≤ 47*63 := Nat.mul_le_mul (by omega) (by omega)
  have gs : g ≤ 102 := by omega
  have fin : ∀ i : Fin 47, let q := i.val
      37 < q ∧ q%2=1 ∧ Nat.Coprime 3885 q →
      ∀ j : Fin 63, let f := j.val
      q < f ∧ f%2=1 ∧ Nat.Coprime (3885*q) f ∧
      7296*(q+1)*(f+1) < 2*3885*q*f →
      ∀ l : Fin 103, let g := l.val
      f < g ∧ g%2=1 ∧ Nat.Coprime (3885*q*f) g ∧
      2*3885*q*f*g < 7296*(q+1)*(f+1)*(g+1) →
      (q = 41 ∧ f = 43 ∧ g = 47) ∨
      (q = 41 ∧ f = 43 ∧ g = 53) ∨
      (q = 41 ∧ f = 43 ∧ g = 59) ∨
      (q = 41 ∧ f = 43 ∧ g = 61) ∨
      (q = 41 ∧ f = 47 ∧ g = 53) := by decide +kernel
  have hx := fin ⟨q,by omega⟩ ⟨h,oq,cq⟩ ⟨f,by omega⟩ ⟨hf,of',cf,hp'⟩ ⟨g,by omega⟩ ⟨hg,_og,cg,hab⟩
  rcases hx with ⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩
  · change q = 41 at eq1; change f = 43 at eq2; change g = 47 at eq3
    subst q f g
    exact specific [3065857,248583,37023,2021,903,21,5,1] (by decide) (by decide) (by decide) (by decide)
  · change q = 41 at eq1; change f = 43 at eq2; change g = 53 at eq3
    subst q f g
    exact specific [1962219,93439,5565,159,15,5] (by decide) (by decide) (by decide) (by decide)
  · change q = 41 at eq1; change f = 43 at eq2; change g = 59 at eq3
    subst q f g
    exact specific [728119,38055,2183,21,7,5] (by decide) (by decide) (by decide) (by decide)
  · change q = 41 at eq1; change f = 43 at eq2; change g = 61 at eq3
    subst q f g
    exact specific [326155,11137,61,21,7,5] (by decide) (by decide) (by decide) (by decide)
  · change q = 41 at eq1; change f = 47 at eq2; change g = 53 at eq3
    subst q f g
    exact specific [645169,68635,47,15,7,1] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_4305 {q f g : ℕ} (h : 41 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 4305 q) (cf : Nat.Coprime (4305*q) f) (cg : Nat.Coprime (4305*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 8064*(q+1) < 2*4305*q)
    (hp' : 8064*(q+1)*(f+1) < 2*4305*q*f)
    (hab : 2*4305*q*f*g < 8064*(q+1)*(f+1)*(g+1))
    (hm : (8064*(q+1)*(f+1)*(g+1) - 2*(4305*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (4305*q*f*g)).filter (· < 4305*q*f*g),
      ∑ x ∈ S, x = 8064*(q+1)*(f+1)*(g+1) - 2*(4305*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 45, let w := i.val
      41 < w → w%2=1 → Nat.Coprime 4305 w → 8064*(w+1) < 2*4305*w →
      let k := 2*4305*w-8064*(w+1)
      let y := 8064*(w+1)
      15000 ≤ k ∧ y + 40 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 40 ≤ 2*4305*q*f-8064*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 8064] at gbd
  refine extend_three (L := 18) (U := 3741) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 3741]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,7,15,21,35,41,105,123,205,287,615,861,1435] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 8064*(q+1)*(f+1)*(g+1) - 2*(4305*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_2145 {q f g : ℕ} (h : 13 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 2145 q) (cf : Nat.Coprime (2145*q) f) (cg : Nat.Coprime (2145*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 4032*(q+1) < 2*2145*q)
    (hp' : 4032*(q+1)*(f+1) < 2*2145*q*f)
    (hab : 2*2145*q*f*g < 4032*(q+1)*(f+1)*(g+1))
    (hm : (4032*(q+1)*(f+1)*(g+1) - 2*(2145*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (2145*q*f*g)).filter (· < 2145*q*f*g),
      ∑ x ∈ S, x = 4032*(q+1)*(f+1)*(g+1) - 2*(2145*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 47, let w := i.val
      13 < w → w%2=1 → Nat.Coprime 2145 w → 4032*(w+1) < 2*2145*w →
      let k := 2*2145*w-4032*(w+1)
      let y := 4032*(w+1)
      354 ≤ k ∧ y + 25 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 25 ≤ 2*2145*q*f-4032*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 4032] at gbd
  refine extend_three (L := 11) (U := 1876) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 1876]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,11,13,15,33,39,55,65,143,165,195,429,715] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 4032*(q+1)*(f+1)*(g+1) - 2*(2145*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_2805 {q f g : ℕ} (h : 17 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 2805 q) (cf : Nat.Coprime (2805*q) f) (cg : Nat.Coprime (2805*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 5184*(q+1) < 2*2805*q)
    (hp' : 5184*(q+1)*(f+1) < 2*2805*q*f)
    (hab : 2*2805*q*f*g < 5184*(q+1)*(f+1)*(g+1))
    (hm : (5184*(q+1)*(f+1)*(g+1) - 2*(2805*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (2805*q*f*g)).filter (· < 2805*q*f*g),
      ∑ x ∈ S, x = 5184*(q+1)*(f+1)*(g+1) - 2*(2805*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 37, let w := i.val
      17 < w → w%2=1 → Nat.Coprime 2805 w → 5184*(w+1) < 2*2805*w →
      let k := 2*2805*w-5184*(w+1)
      let y := 5184*(w+1)
      2910 ≤ k ∧ y + 32 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 32 ≤ 2*2805*q*f-5184*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 5184] at gbd
  refine extend_three (L := 14) (U := 2365) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2365]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,11,15,17,33,51,55,85,165,187,255,561,935] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 5184*(q+1)*(f+1)*(g+1) - 2*(2805*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_3135 {q f g : ℕ} (h : 19 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3135 q) (cf : Nat.Coprime (3135*q) f) (cg : Nat.Coprime (3135*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 5760*(q+1) < 2*3135*q)
    (hp' : 5760*(q+1)*(f+1) < 2*3135*q*f)
    (hab : 2*3135*q*f*g < 5760*(q+1)*(f+1)*(g+1))
    (hm : (5760*(q+1)*(f+1)*(g+1) - 2*(3135*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3135*q*f*g)).filter (· < 3135*q*f*g),
      ∑ x ∈ S, x = 5760*(q+1)*(f+1)*(g+1) - 2*(3135*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 34, let w := i.val
      19 < w → w%2=1 → Nat.Coprime 3135 w → 5760*(w+1) < 2*3135*w →
      let k := 2*3135*w-5760*(w+1)
      let y := 5760*(w+1)
      5900 ≤ k ∧ y + 33 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 33 ≤ 2*3135*q*f-5760*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 5760] at gbd
  refine extend_three (L := 14) (U := 2611) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2611]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,11,15,19,33,55,57,95,165,209,285,627,1045] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 5760*(q+1)*(f+1)*(g+1) - 2*(3135*q*f*g) = 6 := by omega
    rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_3795 {q f g : ℕ} (h : 23 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3795 q) (cf : Nat.Coprime (3795*q) f) (cg : Nat.Coprime (3795*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 6912*(q+1) < 2*3795*q)
    (hp' : 6912*(q+1)*(f+1) < 2*3795*q*f)
    (hab : 2*3795*q*f*g < 6912*(q+1)*(f+1)*(g+1))
    (hm : (6912*(q+1)*(f+1)*(g+1) - 2*(3795*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3795*q*f*g)).filter (· < 3795*q*f*g),
      ∑ x ∈ S, x = 6912*(q+1)*(f+1)*(g+1) - 2*(3795*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 31, let w := i.val
      23 < w → w%2=1 → Nat.Coprime 3795 w → 6912*(w+1) < 2*3795*w →
      let k := 2*3795*w-6912*(w+1)
      let y := 6912*(w+1)
      9000 ≤ k ∧ y + 60 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 60 ≤ 2*3795*q*f-6912*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 6912] at gbd
  refine extend_three (L := 26) (U := 3091) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 3091]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,11,15,23,33,55,69,115,165,253,345,759,1265] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 6912*(q+1)*(f+1)*(g+1) - 2*(3795*q*f*g) = 6 ∨ 6912*(q+1)*(f+1)*(g+1) - 2*(3795*q*f*g) = 18 := by omega
    rcases eq with eq|eq
    · rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)
    · rw [eq]; exact specific [3,15] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_3315 {q f g : ℕ} (h : 17 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3315 q) (cf : Nat.Coprime (3315*q) f) (cg : Nat.Coprime (3315*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 6048*(q+1) < 2*3315*q)
    (hp' : 6048*(q+1)*(f+1) < 2*3315*q*f)
    (hab : 2*3315*q*f*g < 6048*(q+1)*(f+1)*(g+1))
    (hm : (6048*(q+1)*(f+1)*(g+1) - 2*(3315*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3315*q*f*g)).filter (· < 3315*q*f*g),
      ∑ x ∈ S, x = 6048*(q+1)*(f+1)*(g+1) - 2*(3315*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 32, let w := i.val
      17 < w → w%2=1 → Nat.Coprime 3315 w → 6048*(w+1) < 2*3315*w →
      let k := 2*3315*w-6048*(w+1)
      let y := 6048*(w+1)
      5000 ≤ k ∧ y + 65 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 65 ≤ 2*3315*q*f-6048*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 6048] at gbd
  refine extend_three (L := 28) (U := 2705) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2705]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,5,13,15,17,39,51,65,85,195,221,255,663,1105] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have eq : 6048*(q+1)*(f+1)*(g+1) - 2*(3315*q*f*g) = 6 ∨ 6048*(q+1)*(f+1)*(g+1) - 2*(3315*q*f*g) = 18 := by omega
    rcases eq with eq|eq
    · rw [eq]; exact specific [1,5] (by decide) (by decide) (by decide) (by decide)
    · rw [eq]; exact specific [3,15] (by decide) (by decide) (by decide) (by decide)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1500000 in
lemma triple_3705 {q f g : ℕ} (h : 19 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3705 q) (cf : Nat.Coprime (3705*q) f) (cg : Nat.Coprime (3705*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 6720*(q+1) < 2*3705*q)
    (hp' : 6720*(q+1)*(f+1) < 2*3705*q*f)
    (hab : 2*3705*q*f*g < 6720*(q+1)*(f+1)*(g+1))
    (_hm : (6720*(q+1)*(f+1)*(g+1) - 2*(3705*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3705*q*f*g)).filter (· < 3705*q*f*g),
      ∑ x ∈ S, x = 6720*(q+1)*(f+1)*(g+1) - 2*(3705*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 30, let w := i.val
      19 < w → w%2=1 → Nat.Coprime 3705 w → 6720*(w+1) < 2*3705*w →
      let k := 2*3705*w-6720*(w+1)
      let y := 6720*(w+1)
      9000 ≤ k ∧ y + 67000 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 67000 ≤ 2*3705*q*f-6720*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 6720] at gbd
  have fmax : f ≤ 44 := by omega
  have qmax : q ≤ 29 := by omega
  have qs : (q+1)*(f+1) ≤ 30*45 := Nat.mul_le_mul (by omega) (by omega)
  have gs : g ≤ 135 := by omega
  have fin : ∀ i : Fin 30, let q := i.val
      19 < q ∧ q%2=1 ∧ Nat.Coprime 3705 q →
      ∀ j : Fin 45, let f := j.val
      q < f ∧ f%2=1 ∧ Nat.Coprime (3705*q) f ∧
      6720*(q+1)*(f+1) < 2*3705*q*f →
      ∀ l : Fin 136, let g := l.val
      f < g ∧ g%2=1 ∧ Nat.Coprime (3705*q*f) g ∧
      2*3705*q*f*g < 6720*(q+1)*(f+1)*(g+1) →
      (q = 23 ∧ f = 29 ∧ g = 31) ∨
      (q = 23 ∧ f = 29 ∧ g = 37) ∨
      (q = 23 ∧ f = 29 ∧ g = 41) ∨
      (q = 23 ∧ f = 29 ∧ g = 43) ∨
      (q = 23 ∧ f = 31 ∧ g = 37) ∨
      (q = 23 ∧ f = 31 ∧ g = 41) := by decide +kernel
  have hx := fin ⟨q,by omega⟩ ⟨h,oq,cq⟩ ⟨f,by omega⟩ ⟨hf,of',cf,hp'⟩ ⟨g,by omega⟩ ⟨hg,_og,cg,hab⟩
  rcases hx with ⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩|⟨eq1,eq2,eq3⟩
  · change q = 23 at eq1; change f = 29 at eq2; change g = 31 at eq3
    subst q f g
    exact specific [1344005,256215,11687,299,23,1] (by decide) (by decide) (by decide) (by decide)
  · change q = 23 at eq1; change f = 29 at eq2; change g = 37 at eq3
    subst q f g
    exact specific [962481,24679,555,95] (by decide) (by decide) (by decide) (by decide)
  · change q = 23 at eq1; change f = 29 at eq2; change g = 41 at eq3
    subst q f g
    exact specific [519593,50635,1235,41,23,3] (by decide) (by decide) (by decide) (by decide)
  · change q = 23 at eq1; change f = 29 at eq2; change g = 43 at eq3
    subst q f g
    exact specific [355395,7163,817,15] (by decide) (by decide) (by decide) (by decide)
  · change q = 23 at eq1; change f = 31 at eq2; change g = 37 at eq3
    subst q f g
    exact specific [630591,2553,111,15] (by decide) (by decide) (by decide) (by decide)
  · change q = 23 at eq1; change f = 31 at eq2; change g = 41 at eq3
    subst q f g
    exact specific [139035,4715,39,1] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 1500000 in
lemma triple_4485 {q f g : ℕ} (h : 23 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (_of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 4485 q) (_cf : Nat.Coprime (4485*q) f) (_cg : Nat.Coprime (4485*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 8064*(q+1) < 2*4485*q)
    (hp' : 8064*(q+1)*(f+1) < 2*4485*q*f)
    (hab : 2*4485*q*f*g < 8064*(q+1)*(f+1)*(g+1))
    (_hm : (8064*(q+1)*(f+1)*(g+1) - 2*(4485*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (4485*q*f*g)).filter (· < 4485*q*f*g),
      ∑ x ∈ S, x = 8064*(q+1)*(f+1)*(g+1) - 2*(4485*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have hq : q = 25 := by omega
  rw [hq] at cq
  exact absurd cq (by decide)

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1500000 in
lemma triple_4845 {q f g : ℕ} (h : 19 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 4845 q) (cf : Nat.Coprime (4845*q) f) (cg : Nat.Coprime (4845*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 8640*(q+1) < 2*4845*q)
    (hp' : 8640*(q+1)*(f+1) < 2*4845*q*f)
    (hab : 2*4845*q*f*g < 8640*(q+1)*(f+1)*(g+1))
    (_hm : (8640*(q+1)*(f+1)*(g+1) - 2*(4845*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (4845*q*f*g)).filter (· < 4845*q*f*g),
      ∑ x ∈ S, x = 8640*(q+1)*(f+1)*(g+1) - 2*(4845*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 25, let w := i.val
      19 < w → w%2=1 → Nat.Coprime 4845 w → 8640*(w+1) < 2*4845*w →
      let k := 2*4845*w-8640*(w+1)
      let y := 8640*(w+1)
      15000 ≤ k ∧ y + 180000 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 180000 ≤ 2*4845*q*f-8640*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 8640] at gbd
  have fmax : f ≤ 28 := by omega
  have qmax : q ≤ 24 := by omega
  have qs : (q+1)*(f+1) ≤ 25*29 := Nat.mul_le_mul (by omega) (by omega)
  have gs : g ≤ 34 := by omega
  have fin : ∀ i : Fin 25, let q := i.val
      19 < q ∧ q%2=1 ∧ Nat.Coprime 4845 q →
      ∀ j : Fin 29, let f := j.val
      q < f ∧ f%2=1 ∧ Nat.Coprime (4845*q) f ∧
      8640*(q+1)*(f+1) < 2*4845*q*f →
      ∀ l : Fin 35, let g := l.val
      f < g ∧ g%2=1 ∧ Nat.Coprime (4845*q*f) g ∧
      2*4845*q*f*g < 8640*(q+1)*(f+1)*(g+1) →
      False := by decide +kernel
  have hx := fin ⟨q,by omega⟩ ⟨h,oq,cq⟩ ⟨f,by omega⟩ ⟨hf,of',cf,hp'⟩ ⟨g,by omega⟩ ⟨hg,_og,cg,hab⟩
  exact hx.elim

set_option maxHeartbeats 1500000 in
lemma triple_3003 {q f g : ℕ} (h : 13 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3003 q) (cf : Nat.Coprime (3003*q) f) (cg : Nat.Coprime (3003*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 5376*(q+1) < 2*3003*q)
    (hp' : 5376*(q+1)*(f+1) < 2*3003*q*f)
    (hab : 2*3003*q*f*g < 5376*(q+1)*(f+1)*(g+1))
    (hm : (5376*(q+1)*(f+1)*(g+1) - 2*(3003*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3003*q*f*g)).filter (· < 3003*q*f*g),
      ∑ x ∈ S, x = 5376*(q+1)*(f+1)*(g+1) - 2*(3003*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 26, let w := i.val
      13 < w → w%2=1 → Nat.Coprime 3003 w → 5376*(w+1) < 2*3003*w →
      let k := 2*3003*w-5376*(w+1)
      let y := 5376*(w+1)
      5300 ≤ k ∧ y + 75 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 75 ≤ 2*3003*q*f-5376*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 5376] at gbd
  refine extend_three (L := 31) (U := 2342) (by decide) (by omega) hf hg cq cf cg
    (by omega) (by omega) (by omega) (by rw [mul_assoc 2342]; omega)
    ?_ _ ?_ (last_upper hp' (by omega))
  · exact certificate [1,3,7,11,13,21,33,39,77,91,143,231,273,429,1001] (by decide) (by decide) (by decide) (by decide +kernel)
  · intro ht
    have dn : 7 ∣ 3003*q*f*g := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _
    have ds : 7 ∣ 5376*(q+1)*(f+1)*(g+1) := dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
      (dvd_mul_of_dvd_left (by decide) _) _) _
    have dv : 7 ∣ 5376*(q+1)*(f+1)*(g+1) - 2*(3003*q*f*g) := Nat.dvd_sub ds (dvd_mul_of_dvd_right dn _)
    omega

set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
set_option maxHeartbeats 1500000 in
lemma triple_3927 {q f g : ℕ} (h : 17 < q) (hf : q < f) (hg : f < g)
    (oq : q%2=1) (of' : f%2=1) (_og : g%2=1)
    (cq : Nat.Coprime 3927 q) (cf : Nat.Coprime (3927*q) f) (cg : Nat.Coprime (3927*q*f) g)
    (_uq : usigma q = q+1)
    (hp : 6912*(q+1) < 2*3927*q)
    (hp' : 6912*(q+1)*(f+1) < 2*3927*q*f)
    (hab : 2*3927*q*f*g < 6912*(q+1)*(f+1)*(g+1))
    (_hm : (6912*(q+1)*(f+1)*(g+1) - 2*(3927*q*f*g)) % 12 = 6) :
    ∃ S ⊆ (unitaryDivisors (3927*q*f*g)).filter (· < 3927*q*f*g),
      ∑ x ∈ S, x = 6912*(q+1)*(f+1)*(g+1) - 2*(3927*q*f*g) := by
  obtain ⟨le,kp,fb,lb,er,rp,gb⟩ := three_bounds (by decide) hp hp' hf hg hab
  have cert : ∀ i : Fin 23, let w := i.val
      17 < w → w%2=1 → Nat.Coprime 3927 w → 6912*(w+1) < 2*3927*w →
      let k := 2*3927*w-6912*(w+1)
      let y := 6912*(w+1)
      10000 ≤ k ∧ y + 92000 ≤ k * max (w+2) (2*((y/k+1)/2)+1) := by decide +kernel
  obtain ⟨klo,cj⟩ := cert ⟨q,by omega⟩ h oq cq hp
  have rlo : 92000 ≤ 2*3927*q*f-6912*(q+1)*(f+1) := by
    rw [er]; exact deficit_bound lb of' oq hf cj
  have fbd := lt_of_le_of_lt (Nat.mul_le_mul_right f klo) fb
  have gbd := lt_of_le_of_lt (Nat.mul_le_mul_right g rlo) gb
  rw [mul_assoc 6912] at gbd
  have fmax : f ≤ 31 := by omega
  have qmax : q ≤ 22 := by omega
  have qs : (q+1)*(f+1) ≤ 23*32 := Nat.mul_le_mul (by omega) (by omega)
  have gs : g ≤ 55 := by omega
  have fin : ∀ i : Fin 23, let q := i.val
      17 < q ∧ q%2=1 ∧ Nat.Coprime 3927 q →
      ∀ j : Fin 32, let f := j.val
      q < f ∧ f%2=1 ∧ Nat.Coprime (3927*q) f ∧
      6912*(q+1)*(f+1) < 2*3927*q*f →
      ∀ l : Fin 56, let g := l.val
      f < g ∧ g%2=1 ∧ Nat.Coprime (3927*q*f) g ∧
      2*3927*q*f*g < 6912*(q+1)*(f+1)*(g+1) →
      (q = 19 ∧ f = 23 ∧ g = 25) := by decide +kernel
  have hx := fin ⟨q,by omega⟩ ⟨h,oq,cq⟩ ⟨f,by omega⟩ ⟨hf,of',cf,hp'⟩ ⟨g,by omega⟩ ⟨hg,_og,cg,hab⟩
  rcases hx with ⟨eq1,eq2,eq3⟩
  · change q = 19 at eq1; change f = 23 at eq2; change g = 25 at eq3
    subst q f g
    exact specific [360525,90321,5775,175,11,3] (by decide) (by decide) (by decide) (by decide)

set_option maxHeartbeats 900000 in
theorem compare_seven {a b c d e f g A B C D E F G : ℕ}
    (h : 2*(a*b*c*d*e*f*g) < (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)*(g+1))
    (ha : A ≤ a) (hb : B ≤ b) (hc : C ≤ c) (hd : D ≤ d) (he : E ≤ e) (hf : F ≤ f)
    (hg : G ≤ g) (pos : 0 < A*B*C*D*E*F*G) :
    2*(A*B*C*D*E*F*G) < (A+1)*(B+1)*(C+1)*(D+1)*(E+1)*(F+1)*(G+1) := by
  by_contra! h'
  have one {i j : ℕ} (u : i ≤ j) : i*(j+1) ≤ (i+1)*j := by nlinarith only [u]
  have cmp := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul
    (Nat.mul_le_mul (one ha) (one hb)) (one hc)) (one hd)) (one he)) (one hf)) (one hg)
  apply (Nat.mul_lt_mul_of_pos_left h pos).not_ge
  calc
    _ = _ := (show A*B*C*D*E*F*G * ((a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)*(g+1)) =
      A*(a+1)*(B*(b+1))*(C*(c+1))*(D*(d+1))*(E*(e+1))*(F*(f+1))*(G*(g+1)) by ac_rfl)
    _ ≤ _ := cmp
    _ = ((A+1)*(B+1)*(C+1)*(D+1)*(E+1)*(F+1)*(G+1))*(a*b*c*d*e*f*g) := by ac_rfl
    _ ≤ _ := (Nat.mul_le_mul_right (a*b*c*d*e*f*g) h').trans_eq (by ac_rfl)

set_option synthInstance.maxHeartbeats 400000 in
set_option synthInstance.maxSize 4096 in
set_option maxHeartbeats 2200000 in
lemma finite_seven : ∀ l : Fin 2, let b := 5+2*l.val
    ∀ i j : Fin 45, let c := i.val; let d := j.val
    b < c → c < d → c%2 = 1 → d%2 = 1 →
    Nat.Coprime (3*b) c → Nat.Coprime (3*b) d → Nat.Coprime c d →
    2*(3*b*c*d*(d+2)*(d+4)*(d+6)) <
      (3+1)*(b+1)*(c+1)*(d+1)*(d+2+1)*(d+4+1)*(d+6+1) →
    (b = 5 ∧ c = 7 ∧ d = 11) ∨
    (b = 5 ∧ c = 7 ∧ d = 13) ∨
    (b = 5 ∧ c = 7 ∧ d = 17) ∨
    (b = 5 ∧ c = 7 ∧ d = 19) ∨
    (b = 5 ∧ c = 7 ∧ d = 23) ∨
    (b = 5 ∧ c = 7 ∧ d = 29) ∨
    (b = 5 ∧ c = 7 ∧ d = 31) ∨
    (b = 5 ∧ c = 7 ∧ d = 37) ∨
    (b = 5 ∧ c = 7 ∧ d = 41) ∨
    (b = 5 ∧ c = 11 ∧ d = 13) ∨
    (b = 5 ∧ c = 11 ∧ d = 17) ∨
    (b = 5 ∧ c = 11 ∧ d = 19) ∨
    (b = 5 ∧ c = 11 ∧ d = 23) ∨
    (b = 5 ∧ c = 13 ∧ d = 17) ∨
    (b = 5 ∧ c = 13 ∧ d = 19) ∨
    (b = 5 ∧ c = 13 ∧ d = 23) ∨
    (b = 5 ∧ c = 17 ∧ d = 19) ∨
    (b = 7 ∧ c = 11 ∧ d = 13) ∨
    (b = 7 ∧ c = 11 ∧ d = 17) := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem classify_seven {a b c d e f g : ℕ}
    (ha : 1 < a) (hab : a < b) (hbc : b < c) (hcd : c < d) (hde : d < e) (hef : e < f)
    (hfg : f < g)
    (oa : a%2=1) (ob : b%2=1) (oc : c%2=1) (od : d%2=1) (oe : e%2=1) (of' : f%2=1)
    (og : g%2=1)
    (ab : a.Coprime b) (ac : a.Coprime c) (bc : b.Coprime c) (ad : a.Coprime d)
    (bd : b.Coprime d) (cd : c.Coprime d) (af : a.Coprime f)
    (h : 2*(a*b*c*d*e*f*g) < (a+1)*(b+1)*(c+1)*(d+1)*(e+1)*(f+1)*(g+1)) :
    a = 3 ∧ ((b = 5 ∧ c = 7 ∧ d = 11) ∨
    (b = 5 ∧ c = 7 ∧ d = 13) ∨
    (b = 5 ∧ c = 7 ∧ d = 17) ∨
    (b = 5 ∧ c = 7 ∧ d = 19) ∨
    (b = 5 ∧ c = 7 ∧ d = 23) ∨
    (b = 5 ∧ c = 7 ∧ d = 29) ∨
    (b = 5 ∧ c = 7 ∧ d = 31) ∨
    (b = 5 ∧ c = 7 ∧ d = 37) ∨
    (b = 5 ∧ c = 7 ∧ d = 41) ∨
    (b = 5 ∧ c = 11 ∧ d = 13) ∨
    (b = 5 ∧ c = 11 ∧ d = 17) ∨
    (b = 5 ∧ c = 11 ∧ d = 19) ∨
    (b = 5 ∧ c = 11 ∧ d = 23) ∨
    (b = 5 ∧ c = 13 ∧ d = 17) ∨
    (b = 5 ∧ c = 13 ∧ d = 19) ∨
    (b = 5 ∧ c = 13 ∧ d = 23) ∨
    (b = 5 ∧ c = 17 ∧ d = 19) ∨
    (b = 7 ∧ c = 11 ∧ d = 13) ∨
    (b = 7 ∧ c = 11 ∧ d = 17)) := by
  have a3 : a = 3 := by
    by_contra hn
    have ff : 17 ≤ f := by
      by_contra! hh
      have u : a = 5 := by omega
      have v : f = 15 := by omega
      rw [u,v] at af
      exact absurd af (by decide)
    have := compare_seven h (show 5 ≤ a by omega) (show 7 ≤ b by omega) (show 9 ≤ c by omega)
      (show 11 ≤ d by omega) (show 13 ≤ e by omega) ff (show 19 ≤ g by omega) (by decide)
    norm_num at this
  subst a
  have b9 : b ≠ 9 := by rintro rfl; exact absurd ab (by decide)
  have d15 : d ≠ 15 := by rintro rfl; exact absurd ad (by decide)
  have f21 : f ≠ 21 := by rintro rfl; exact absurd af (by decide)
  have bb : b = 5 ∨ b = 7 := by
    by_contra hn
    have := compare_seven h (le_refl 3) (show 11 ≤ b by omega) (show 13 ≤ c by omega)
      (show 17 ≤ d by omega) (show 19 ≤ e by omega) (show 23 ≤ f by omega)
      (show 25 ≤ g by omega) (by decide)
    norm_num at this
  have dd : d < 45 := by
    by_contra! hn
    have := compare_seven h (le_refl 3) (show 5 ≤ b by omega) (show 7 ≤ c by omega) hn
      (show 45 ≤ e by omega) (show 45 ≤ f by omega) (show 45 ≤ g by omega) (by decide)
    norm_num at this
  have bp : 0 < b := by omega
  have cp : 0 < c := by omega
  have dp : 0 < d := by omega
  have cmp := compare_seven h (le_refl 3) (le_refl b) (le_refl c) (le_refl d)
    (show d+2 ≤ e by omega) (show d+4 ≤ f by omega) (show d+6 ≤ g by omega) (by positivity)
  refine ⟨rfl,?_⟩
  rcases bb with rfl|rfl
  · exact finite_seven 0 ⟨c,by omega⟩ ⟨d,dd⟩ hbc hcd oc od
      (ac.mul_left bc) (ad.mul_left bd) cd cmp
  · exact finite_seven 1 ⟨c,by omega⟩ ⟨d,dd⟩ hbc hcd oc od
      (ac.mul_left bc) (ad.mul_left bd) cd cmp

set_option maxHeartbeats 2600000 in
theorem seven {n : ℕ} (hn : 0 < n) (odd : ¬2 ∣ n) (ab : IsUnitaryAbundant n)
    (card : n.primeFactors.card = 7)
    (prim : ∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) :
    ∃ S ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ S, d = usigma n - 2*n := by
  obtain ⟨B,hB,ltB,cop,props,prodB,sigB⟩ := blocks hn odd
  rw [card] at hB
  rcases B with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨q,_|⟨f,_|⟨g,_|⟨k,L⟩⟩⟩⟩⟩⟩⟩⟩ <;>
    simp only [List.length_cons,List.length_nil] at hB <;> try omega
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.prod_cons,List.prod_nil,List.map_cons,List.map_nil,
    mul_one,← mul_assoc] at ltB cop props prodB sigB
  obtain ⟨⟨oa,ha,_⟩,⟨ob,_,_⟩,⟨oc,_,_⟩,⟨od,_,_⟩,⟨oq,_,uq⟩,⟨of',hf,sf⟩,⟨og,hg,sg⟩⟩ := props
  have cmp : 2*(a*b*c*d*q*f*g) < (a+1)*(b+1)*(c+1)*(d+1)*(q+1)*(f+1)*(g+1) := by
    rw [← prodB, ← sigB]; exact ab
  have hdq : d < q := by tauto
  have hqf : q < f := by tauto
  have hfg : f < g := by tauto
  obtain ⟨rfl,cs⟩ := classify_seven ha (by tauto) (by tauto) (by tauto) hdq hqf hfg
    oa ob oc od oq of' og (by tauto) (by tauto) (by tauto) (by tauto) (by tauto)
    (by tauto) (by tauto) cmp
  have cq : (3*b*c*d).Coprime q := by simp only [Nat.coprime_mul_iff_left]; tauto
  have cf : (3*b*c*d*q).Coprime f := by simp only [Nat.coprime_mul_iff_left]; tauto
  have cg : (3*b*c*d*q*f).Coprime g := by simp only [Nat.coprime_mul_iff_left]; tauto
  have cg' : (3*b*c*d*q).Coprime (f*g) := by
    simp only [Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right]; tauto
  have ht := drop_last hn prodB hg cg prim
  have ht' := drop_last hn (show n = 3*b*c*d*q*(f*g) by rw [← mul_assoc,prodB])
    (show 1 < f*g by nlinarith only [hf,hg]) cg' prim
  have sp : usigma (3*b*c*d*q*f) = 4*(b+1)*(c+1)*(d+1)*(q+1)*(f+1) := by
    rw [prodB, usigma_mul cg,sg] at sigB
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < g+1) sigB
  rw [sp] at ht
  rw [usigma_mul cf,sf] at sp
  rw [Nat.eq_of_mul_eq_mul_right (by omega : 0 < f+1) sp] at ht'
  have hm : (usigma n - 2*n) % 12 = 6 := by
    have dn : 3 ∣ n := by rw [prodB]; simp only [mul_assoc]; exact dvd_mul_right _ _
    have ds : 12 ∣ usigma n := by
      rw [sigB]
      have h : 12 ∣ 4*(b+1)*(c+1) := by
        have key : b = 5 ∨ (b = 7 ∧ c = 11) := by omega
        rcases key with rfl|⟨rfl,rfl⟩
        · exact dvd_mul_of_dvd_left (by decide : 12 ∣ 4*6) _
        · decide
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_left h _) _) _) _
    unfold IsUnitaryAbundant at ab
    omega
  rw [sigB,prodB] at hm ⊢
  have hh : 2*(3*b*c*d)*q*f*g < 4*(b+1)*(c+1)*(d+1)*(q+1)*(f+1)*(g+1) := by
    simpa only [mul_assoc] using cmp
  rw [← mul_assoc 2 _ f, ← mul_assoc 2 _ q] at ht
  rw [← mul_assoc 2 _ q] at ht'
  rcases cs with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · exact triple_1155 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_1365 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_1785 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_1995 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_2415 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3045 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3255 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3885 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_4305 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_2145 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_2805 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3135 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3795 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3315 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3705 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_4485 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_4845 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3003 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm
  · exact triple_3927 hdq hqf hfg oq of' og cq cf cg uq ht' ht hh hm

/-- With odd blocks the excess is 2 modulo 4. -/
lemma excess_residue {n : ℕ} (hn : 0 < n) (odd : ¬2 ∣ n) (ab : IsUnitaryAbundant n)
    (card : 2 ≤ n.primeFactors.card) : (usigma n - 2*n)%4 = 2 := by
  obtain ⟨B,hB,_,_,hp,_,hs⟩ := blocks hn odd
  rcases B with _|⟨a,_|⟨b,t⟩⟩ <;> simp only [List.length_cons,List.length_nil] at hB <;> try omega
  have ha := (hp a (by simp)).1
  have hb := (hp b (by simp)).1
  have sd : 4 ∣ usigma n := by
    rw [hs,List.map_cons,List.map_cons,List.prod_cons,List.prod_cons,← mul_assoc]
    exact dvd_mul_of_dvd_left (Nat.mul_dvd_mul (by omega : 2 ∣ a+1) (by omega : 2 ∣ b+1)) _
  unfold IsUnitaryAbundant at ab
  omega

lemma two_congruence {n m q : ℕ} (hn : usigma n = 2*n + 2)
    (ne : n = m*q) (cop : m.Coprime q) (uq : usigma q = q+1) :
    q+1 ∣ 2*(m-1) := by
  have dv : q+1 ∣ 2*n+2 := by
    rw [← hn,ne,usigma_mul cop,uq]
    exact dvd_mul_left _ _
  have sub := Nat.dvd_sub (dvd_mul_left (q+1) (2*m)) dv
  rw [ne] at sub
  rw [show 2*m*(q+1) = 2*(m*q)+2*m by ring] at sub
  rwa [show 2*(m-1) = 2*(m*q)+2*m-(2*(m*q)+2) by omega]

/-- Every last block admitting this interval test gives a representation
regardless of the number of earlier blocks. -/
theorem last_block {n b q L U : ℕ} (hn : 0 < n)
    (prim : ∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d)
    (hb : 1 < b) (hq : 1 < q) (cop : b.Coprime q) (ne : n = b*q) (uq : usigma q = q+1)
    (len : q + L ≤ U + 1)
    (bridge : q*L + L ≤ U + q + 1 ∨
      (b + L ≤ U + q + 1 ∧ q*L + L ≤ b + U + q + 1))
    (lim : 2*b ≤ U*(q+1)) (lo : L ≤ usigma n - 2*n)
    (cover : ∀ t : ℕ, L ≤ t → t ≤ U →
      ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t) :
    ∃ S ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ S, d = usigma n - 2*n := by
  have h := drop_last hn ne hq cop prim
  have hi : usigma n - 2*n ≤ U*(q+1) := by
    rw [ne,usigma_mul cop,uq]
    have a : usigma b*(q+1) ≤ U*(q+1)+2*(b*q) := by
      nlinarith only [Nat.mul_le_mul_right q h.le,lim,h]
    omega
  rw [ne] at lo hi ⊢
  exact extend_band hb hq cop len bridge cover _ lo hi

/-- Exclude excess two. Every full prime-power block must obey the
displayed divisibility constraint. -/
def H1 : Prop :=
  ¬ ∃ n : ℕ, 0 < n ∧ ¬2 ∣ n ∧ 8 ≤ n.primeFactors.card ∧
    usigma n = 2*n+2 ∧
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) ∧
    ∀ m q : ℕ, n = m*q → m.Coprime q → usigma q = q+1 → q+1 ∣ 2*(m-1)

/-- For larger excesses it suffices to treat the cases with gaps in all
eligible prefix intervals. -/
def H2 : Prop :=
  ∀ n : ℕ, 0 < n → ¬ 2 ∣ n → IsUnitaryAbundant n → 8 ≤ n.primeFactors.card →
    (∀ d ∈ unitaryDivisors n, d < n → usigma d < 2*d) →
    6 ≤ usigma n - 2*n → (usigma n - 2*n)%4 = 2 →
    (∀ b q L U : ℕ, 1 < b → 1 < q → b.Coprime q → n = b*q → usigma q = q+1 →
      q + L ≤ U + 1 →
      (q*L + L ≤ U + q + 1 ∨ (b + L ≤ U + q + 1 ∧ q*L + L ≤ b + U + q + 1)) →
      2*b ≤ U*(q+1) → L ≤ usigma n - 2*n →
      ∃ t : ℕ, L ≤ t ∧ t ≤ U ∧
        ¬ ∃ S ⊆ (unitaryDivisors b).filter (· < b), ∑ d ∈ S, d = t) →
    ∃ S ⊆ (unitaryDivisors n).filter (· < n), ∑ d ∈ S, d = usigma n - 2*n

theorem main : H1 → H2 → OMA.R_oeis_a064114_R1_H1_R1.H2 := by
  intro small big n hn odd ab card prim
  by_cases c6 : n.primeFactors.card = 6
  · exact six hn odd ab c6 prim
  by_cases c7 : n.primeFactors.card = 7
  · exact seven hn odd ab c7 prim
  have c8 : 8 ≤ n.primeFactors.card := by omega
  have res := excess_residue hn odd ab (by omega)
  have he : 6 ≤ usigma n - 2*n := by
    by_contra! h
    have e : usigma n = 2*n+2 := by unfold IsUnitaryAbundant at ab; omega
    exact small ⟨n,hn,odd,c8,e,prim,fun _ _ => two_congruence e⟩
  by_contra no
  apply no
  apply big n hn odd ab c8 prim he res
  intro b q L U hb hq cop ne uq len bridge lim lo
  by_contra miss
  apply no
  apply last_block hn prim hb hq cop ne uq len bridge lim lo
  intro t hl hu
  by_contra h
  exact miss ⟨t,hl,hu,h⟩

end OMA.R_oeis_a064114_R1_H1_R1_H2_R1
