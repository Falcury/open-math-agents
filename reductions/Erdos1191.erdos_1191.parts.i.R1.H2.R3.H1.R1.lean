import OMAReductions.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3

-- Reduction Erdos1191.erdos_1191.parts.i.R1.H2.R3.H1.R1 of step Erdos1191.erdos_1191.parts.i.R1.H2.R3.H1
-- Credit: @Falcury

namespace OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1

open Finset
open scoped Classical

/-
For Sidon A the sets of b ∈ B with x-b ∈ A form cliques on B with disjoint
edges as x varies. A failure at every dyadic scale forces many ordered
pairs in large cliques, uniformly over B. The proof uses a geometric
superposition of prefix indicators, entirely over the natural numbers.
-/


/-- Squaring a superposition of powers of two costs a factor at most three. -/
lemma square_weights (f : ℕ → Prop) [DecidablePred f] (t : ℕ) :
    (∑ j ∈ range t, if f j then 2^j else 0 : ℕ)^2 ≤
      3 * ∑ j ∈ range t, if f j then (2:ℕ)^(2*j) else 0 := by
  have aux (k : ℕ) : (∑ j ∈ range k, if f j then 2^j else 0 : ℕ) < 2^k := by
    induction k with
    | zero => simp
    | succ k ih => rw [sum_range_succ,pow_succ]; split <;> omega
  induction t with
  | zero => simp
  | succ t ih =>
    rw [sum_range_succ,sum_range_succ]
    by_cases h : f t
    · simp only [if_pos h]
      rw [mul_comm 2 t,pow_mul]
      nlinarith [Nat.mul_le_mul_right (2^t) (aux t).le]
    · simpa only [if_neg h,add_zero] using ih

/-- Prefix test functions on the sum coordinate. -/
lemma dyadic_test (t : ℕ) (f : ℕ → ℕ) :
    (∑ j ∈ range t, 2^j *
      ∑ x ∈ range (2 * 2^(6*t-2*j)), f x)^2 ≤
      6*t*2^(6*t) * ∑ x ∈ range (2 * 2^(6*t)), (f x)^2 := by
  let U := range (2 * 2^(6*t))
  let V (j : ℕ) := range (2 * 2^(6*t-2*j))
  have sub (j : ℕ) : V j ⊆ U :=
    range_mono (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)))
  let W (x : ℕ) := ∑ j ∈ range t, if x ∈ V j then (2:ℕ)^j else 0
  have ind (j : ℕ) (g : ℕ → ℕ) :
      ∑ x ∈ U, (if x ∈ V j then g x else 0) = ∑ x ∈ V j, g x := by
    rw [← sum_filter]
    congr 1
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun h => sub j h)
  have size : ∑ x ∈ U, (W x)^2 ≤ 6*t*2^(6*t) := by
    calc
      _ ≤ ∑ x ∈ U, 3 * ∑ j ∈ range t, if x ∈ V j then (2:ℕ)^(2*j) else 0 :=
        sum_le_sum fun x _ => square_weights (fun j => x ∈ V j) t
      _ = 3 * ∑ j ∈ range t, (2 * 2^(6*t)) := by
        rw [← Finset.mul_sum,sum_comm]
        congr 1
        apply sum_congr rfl
        intro j hj
        rw [ind j (fun _ => 2^(2*j)),sum_const,smul_eq_mul]
        simp only [V,card_range,mul_assoc,← pow_add]
        rw [Nat.sub_add_cancel (by have := mem_range.mp hj; omega : 2*j ≤ 6*t)]
      _ = _ := by rw [sum_const,card_range,smul_eq_mul]; ring
  have e : ∑ j ∈ range t, 2^j * ∑ x ∈ V j, f x = ∑ x ∈ U, W x * f x := by
    simp only [W,Finset.sum_mul,ite_mul,zero_mul]
    rw [Finset.sum_comm (s:=U)]
    apply sum_congr rfl
    intro j _
    rw [ind j (fun x => 2^j * f x),Finset.mul_sum]
  rw [e]
  exact (Finset.sum_mul_sq_le_sq_mul_sq U W f).trans (Nat.mul_le_mul_right _ size)

/-- The sum representation counts include every pair from the shorter prefix. -/
lemma prefix_count (S B : Finset ℕ) {t r : ℕ} (hr : 4*t ≤ r) (ht : r ≤ 6*t)
    (hb : ∀ b ∈ B, b < 2^(4*t)) :
    (S.filter (· ≤ 2^r)).card * B.card ≤
      ∑ x ∈ range (2 * 2^r),
        ((((S.filter (· ≤ 2^(6*t))) ×ˢ B).filter fun p => p.1 + p.2 = x).card) := by
  let T := S.filter (· ≤ 2^r)
  have map : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) (↑(T ×ˢ B)) (↑(range (2*2^r))) := by
    intro p hp
    obtain ⟨ha,hb'⟩ := mem_product.mp hp
    have := (mem_filter.mp ha).2
    have h := (hb _ hb').trans_le (Nat.pow_le_pow_right (by decide : 0<2) hr)
    exact mem_range.mpr (show p.1+p.2 < 2*2^r by omega)
  rw [← card_product,card_eq_sum_card_fiberwise map]
  apply sum_le_sum
  intro x _
  refine card_le_card (filter_subset_filter _ (product_subset_product ?_ (Subset.refl _)))
  intro a ha
  obtain ⟨hs,he⟩ := mem_filter.mp ha
  exact mem_filter.mpr ⟨hs, he.trans (Nat.pow_le_pow_right (by decide) ht)⟩

/-- Exact inverse estimate. A small normalized cross energy gives a thin
    prefix at one of t scales, without any Sidon assumption. -/
theorem inverse_energy (S B : Finset ℕ) (L t : ℕ) (tp : 0<t)
    (bp : 0 < B.card) (hb : ∀ b ∈ B, b < 2^(4*t))
    (h : 36 * 2^L * (∑ x ∈ range (2*2^(6*t)),
        (((S.filter (· ≤ 2^(6*t))) ×ˢ B).filter fun p => p.1+p.2=x).card ^ 2)
          ≤ B.card ^ 2) :
    ∃ r : ℕ, 4*t ≤ r ∧ r ≤ 6*t ∧
      2^L * (S.filter (· ≤ 2^r)).card ^ 2 * r ≤ 2^r := by
  let f (x : ℕ) := (((S.filter (· ≤ 2^(6*t))) ×ˢ B).filter fun p => p.1+p.2=x).card
  let E := ∑ x ∈ range (2*2^(6*t)), (f x)^2
  let g (j : ℕ) := 2^j * (S.filter (· ≤ 2^(6*t-2*j))).card
  obtain ⟨i,hi,least⟩ := exists_min_image (range t) g (nonempty_range_iff.mpr tp.ne')
  have ilt := mem_range.mp hi
  have lower : t * g i * B.card ≤
      ∑ j ∈ range t, 2^j * ∑ x ∈ range (2*2^(6*t-2*j)), f x := by
    calc
      _ = ∑ _j ∈ range t, g i * B.card := by rw [sum_const,card_range,smul_eq_mul,mul_assoc]
      _ ≤ _ := by
        apply sum_le_sum
        intro j hj
        have := mem_range.mp hj
        apply (Nat.mul_le_mul_right B.card (least j hj)).trans
        unfold g
        rw [mul_assoc]
        exact Nat.mul_le_mul_left _ (prefix_count S B (r:=6*t-2*j) (by omega) (by omega) hb)
  have sq : (t*g i*B.card)^2 ≤ 6*t*2^(6*t)*E :=
    (Nat.pow_le_pow_left lower 2).trans (dyadic_test t f)
  have up : 2^L * (g i)^2 * (6*t) ≤ 2^(6*t) := by
    apply Nat.le_of_mul_le_mul_left (c:=t^2*B.card^2) _ (by positivity)
    calc
      _ = (6*t*2^L) * (t*g i*B.card)^2 := by ring
      _ ≤ (6*t*2^L) * (6*t*2^(6*t)*E) := Nat.mul_le_mul_left _ sq
      _ = (t^2 * 2^(6*t)) * (36*2^L*E) := by ring
      _ ≤ (t^2 * 2^(6*t)) * B.card^2 := Nat.mul_le_mul_left _ h
      _ = _ := by ring
  let r := 6*t-2*i
  have er : r+2*i=6*t := by unfold r; omega
  refine ⟨r,by omega,by omega,?_⟩
  apply Nat.le_of_mul_le_mul_left (c:=2^(2*i)) _ (by positivity)
  calc
    _ ≤ 2^(2*i) * (2^L * (S.filter (· ≤ 2^r)).card^2 * (6*t)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (by omega))
    _ = 2^L * (g i)^2 * (6*t) := by
      change _ = 2^L * (2^i * (S.filter (· ≤ 2^r)).card)^2 * (6*t)
      rw [mul_comm 2 i,pow_mul]
      ring
    _ ≤ 2^(6*t) := up
    _ = _ := by rw [← pow_add,mul_comm 2 i]; congr 1; omega

/-- No ordered pair of distinct second coordinates belongs to two
    different sum fibers. This is the graph interpretation of the moment. -/
theorem unique_sum {A : Finset ℕ} (sid : IsSidon (↑A : Set ℕ))
    {a b c d u v x y : ℕ} (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (huv : u ≠ v) (e1 : a+u=x) (e2 : b+v=x) (e3 : c+u=y) (e4 : d+v=y) : x=y := by
  rcases sid a ha c hc d hd b hb (by omega) with ⟨eq,_⟩|⟨eq,_⟩ <;> omega

/-- Only the cliques larger than q need to be counted. -/
lemma rich_energy (U : Finset ℕ) (f : ℕ → ℕ) (q L M b : ℕ) (hq : 0<q)
    (large : 108*2^L*q*M ≤ b)
    (mass : (∑ x ∈ U, f x) ≤ 2*M*b)
    (few : 108*2^L * (∑ x ∈ U, if q < f x then f x*(f x-1) else 0) ≤ b^2) :
    36*2^L * (∑ x ∈ U, (f x)^2) ≤ b^2 := by
  have bound : (∑ x ∈ U, (f x)^2) ≤
      (∑ x ∈ U, if q < f x then f x*(f x-1) else 0) + q * ∑ x ∈ U, f x := by
    rw [Finset.mul_sum,← Finset.sum_add_distrib]
    apply sum_le_sum
    intro x _
    rw [sq]
    split
    · have h := Nat.mul_le_mul_right (f x) hq
      rw [Nat.mul_sub_left_distrib,mul_one]
      omega
    · rw [zero_add]
      exact Nat.mul_le_mul_right _ (by omega)
  have lin : 108*2^L * (q * ∑ x ∈ U, f x) ≤ 2*b^2 := by
    calc
      _ ≤ 108*2^L*(q*(2*M*b)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ mass)
      _ = 2*b*(108*2^L*q*M) := by ring
      _ ≤ 2*b*b := Nat.mul_le_mul_left _ large
      _ = _ := by ring
  have raw := Nat.mul_le_mul_left (108*2^L) bound
  rw [mul_add] at raw
  apply Nat.le_of_mul_le_mul_left (c:=3) _ (by decide)
  rw [← mul_assoc,← mul_assoc]
  norm_num
  omega


/-- Rich fibers give genuinely distinct ordered edges. There is no
    multiplicity loss in replacing the moment by a graph edge count. -/
theorem edges (A B U : Finset ℕ) (q : ℕ) (sid : IsSidon (↑A : Set ℕ)) :
    let F (x : ℕ) := (A ×ˢ B).filter fun p => p.1+p.2=x
    let pred (e : ℕ × ℕ) : Prop := e.1 ≠ e.2 ∧
      ∃ x ∈ U, q < (F x).card ∧ ∃ a b : ℕ, (a,e.1) ∈ F x ∧ (b,e.2) ∈ F x
    let E := @Finset.filter (ℕ × ℕ) pred (Classical.decPred pred) (B ×ˢ B)
    (∑ x ∈ U, if q < (F x).card then (F x).card*((F x).card-1) else 0) = E.card := by
  intro F pred E
  let V := U.filter fun x => q < (F x).card
  let P := V.sigma fun x => (F x).offDiag
  have count : (∑ x ∈ U, if q < (F x).card then (F x).card*((F x).card-1) else 0) = P.card := by
    rw [← sum_filter]
    unfold P
    rw [card_sigma]
    apply sum_congr rfl
    intro x _
    rw [offDiag_card,Nat.mul_sub_left_distrib,mul_one]
  rw [count]
  let g (z : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) := (z.2.1.2,z.2.2.2)
  have different (z : Σ _ : ℕ, (ℕ × ℕ) × (ℕ × ℕ)) (hz : z ∈ P) :
      z.2.1.2 ≠ z.2.2.2 := by
    obtain ⟨hl,hr,ne⟩ := mem_offDiag.mp (mem_sigma.mp hz).2
    have e := (mem_filter.mp hl).2
    have f := (mem_filter.mp hr).2
    intro he
    exact ne (Prod.ext (by omega) he)
  refine card_bij (fun z _ => g z) ?_ ?_ ?_
  · intro z hz
    obtain ⟨hv,ho⟩ := mem_sigma.mp hz
    obtain ⟨hl,hr,_⟩ := mem_offDiag.mp ho
    obtain ⟨hu,hq⟩ := mem_filter.mp hv
    exact (@Finset.mem_filter _ pred (Classical.decPred pred) _ _).mpr ⟨mem_product.mpr ⟨(mem_product.mp (mem_filter.mp hl).1).2,
      (mem_product.mp (mem_filter.mp hr).1).2⟩,different z hz,z.1,hu,hq,z.2.1.1,z.2.2.1,hl,hr⟩
  · rintro ⟨x,⟨a,u⟩,⟨b,v⟩⟩ hx ⟨y,⟨c,w⟩,⟨d,z⟩⟩ hy eq
    have huv : u ≠ v := different _ hx
    change (u,v)=(w,z) at eq
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
    simp only [P,mem_sigma,mem_offDiag,F,mem_filter,mem_product] at hx hy
    have ex := unique_sum sid hx.2.1.1.1 hx.2.2.1.1.1 hy.2.1.1.1 hy.2.2.1.1.1
      huv hx.2.1.2 hx.2.2.1.2 hy.2.1.2 hy.2.2.1.2
    have ea : a=c := by omega
    have eb : b=d := by omega
    subst c; subst d; subst y
    rfl
  · rintro ⟨u,v⟩ he
    obtain ⟨_,ne,x,hu,hq,a,b,hl,hr⟩ := (@Finset.mem_filter _ pred (Classical.decPred pred) _ _).mp he
    refine ⟨⟨x,(a,u),(b,v)⟩,mem_sigma.mpr ⟨mem_filter.mpr ⟨hu,hq⟩,
      mem_offDiag.mpr ⟨hl,hr,fun h => ne (congrArg Prod.snd h)⟩⟩,rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6d09a972a3be3b845c89dfade1a5e37a79d844a7/reductions/Erdos1191.erdos_1191.parts.i.R1.H2.R1.lean#L18-L108 (via LTS Wiki)
lemma card_sq_le {T : Finset ℕ} (hpos : ∀ x ∈ T, 0 < x) (hT : IsSidon (T : Set ℕ)) (R : ℕ)
    (hsub : ∀ x ∈ T, x ≤ 2 ^ R) : T.card ^ 2 ≤ 3 * 2 ^ R := by
  classical
  have hmem : ∀ x ∈ T, x ∈ (T : Set ℕ) := fun x hx => Finset.mem_coe.mpr hx
  -- The pairing map: branch `A` when the second coordinate is smaller, branch `B` otherwise.
  set f : ℕ × ℕ → ℕ := fun p => if p.2 < p.1 then p.1 - p.2 else 2 ^ (R + 1) - (p.2 - p.1)
    with hf
  have hlt : ∀ p ∈ T.offDiag, f p < 2 ^ (R + 1) := by
    rintro ⟨a, b⟩ hp
    obtain ⟨ha, hb, hne⟩ := Finset.mem_offDiag.mp hp
    have hpa := hpos a ha
    have hpb := hpos b hb
    have hsa := hsub a ha
    have hsb := hsub b hb
    have h2 : 2 ^ (R + 1) = 2 * 2 ^ R := by rw [pow_succ]; ring
    simp only [hf]
    split_ifs with h
    · omega
    · have : 0 < b - a := by omega
      omega
  have hinj : Set.InjOn f (T.offDiag : Set (ℕ × ℕ)) := by
    rintro ⟨a, b⟩ hp ⟨c, d⟩ hq hEq
    rw [Finset.mem_coe] at hp hq
    obtain ⟨ha, hb, hab⟩ := Finset.mem_offDiag.mp hp
    obtain ⟨hc, hd, hcd⟩ := Finset.mem_offDiag.mp hq
    have hpa := hpos a ha
    have hpb := hpos b hb
    have hpc := hpos c hc
    have hpd := hpos d hd
    have hsa := hsub a ha
    have hsb := hsub b hb
    have hsc := hsub c hc
    have hsd := hsub d hd
    have h2 : 2 ^ (R + 1) = 2 * 2 ^ R := by rw [pow_succ]; ring
    simp only [hf] at hEq
    by_cases hltab : b < a
    · by_cases hltcd : d < c
      · rw [if_pos hltab, if_pos hltcd] at hEq
        have hsum : a + d = c + b := by omega
        obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ :=
          hT a (hmem a ha) c (hmem c hc) d (hmem d hd) b (hmem b hb) hsum
        · exact Prod.ext e1 e2.symm
        · exact absurd e1 hab
      · rw [if_pos hltab, if_neg hltcd] at hEq
        have hb1 : a - b < 2 ^ R := by omega
        have hb2 : 2 ^ R < 2 ^ (R + 1) - (d - c) := by
          have hdc : d - c < 2 ^ R := by omega
          omega
        omega
    · by_cases hltcd : d < c
      · rw [if_neg hltab, if_pos hltcd] at hEq
        have hb1 : c - d < 2 ^ R := by omega
        have hb2 : 2 ^ R < 2 ^ (R + 1) - (b - a) := by
          have hba : b - a < 2 ^ R := by omega
          omega
        omega
      · rw [if_neg hltab, if_neg hltcd] at hEq
        have hsum : b + c = d + a := by omega
        obtain ⟨e1, e2⟩ | ⟨e1, e2⟩ :=
          hT b (hmem b hb) d (hmem d hd) c (hmem c hc) a (hmem a ha) hsum
        · exact Prod.ext e2.symm e1
        · exact absurd e1.symm hab
  have hcard : (T.offDiag.image f).card = T.offDiag.card := Finset.card_image_of_injOn hinj
  have hle : T.offDiag.card ≤ 2 ^ (R + 1) := by
    rw [← hcard]
    have hsub2 : T.offDiag.image f ⊆ Finset.range (2 ^ (R + 1)) := by
      intro y hy
      obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_range.mpr (hlt p hp)
    calc (T.offDiag.image f).card ≤ (Finset.range (2 ^ (R + 1))).card := Finset.card_le_card hsub2
      _ = 2 ^ (R + 1) := Finset.card_range _
  rw [Finset.offDiag_card] at hle
  have hsmall : T.card ≤ 2 ^ R := by
    have hsub' : T ⊆ Finset.Icc 1 (2 ^ R) := fun x hx =>
      Finset.mem_Icc.mpr ⟨hpos x hx, hsub x hx⟩
    have hc : (Finset.Icc 1 (2 ^ R)).card = 2 ^ R := by
      rw [Nat.card_Icc]
      omega
    exact (Finset.card_le_card hsub').trans_eq hc
  have hpos_card : T.card ≤ T.card * T.card := by
    rcases Nat.eq_zero_or_pos T.card with h | h
    · simp [h]
    · exact Nat.le_mul_of_pos_left T.card h
  have hkey : T.card * T.card ≤ 2 ^ (R + 1) + T.card := by
    have h := Nat.sub_add_cancel hpos_card
    omega
  have hstep : 2 ^ (R + 1) + T.card ≤ 3 * 2 ^ R := by
    have h2 : 2 ^ (R + 1) = 2 * 2 ^ R := by rw [pow_succ]; ring
    omega
  calc T.card ^ 2 = T.card * T.card := by ring
    _ ≤ 3 * 2 ^ R := hkey.trans hstep

/-- Open combinatorial problem. Find a large test set whose pairs
    are rarely covered by large cliques. One may first discard a small
    exceptional set of marks anywhere on the ruler. -/
def H1 : Prop := ∀ d J : ℕ, 1 ≤ d → 1 ≤ J →
  ∃ K : ℕ, 6*J ≤ K ∧ ∀ S : Finset ℕ, (↑S : Set ℕ) ⊆ Set.Icc 1 (2^K) →
    IsSidon (↑S : Set ℕ) →
    ∃ (t q : ℕ) (B T : Finset ℕ), J ≤ t ∧ 6*t ≤ K ∧ 0 < q ∧
      (∀ b ∈ B, b < 2^(4*t)) ∧ d*q*2^(3*t) ≤ B.card ∧
      T ⊆ S ∧ d*t*(S \ T).card^2 ≤ 2^(4*t) ∧
      let A := T.filter (· ≤ 2^(6*t))
      let F (x : ℕ) := (A ×ˢ B).filter fun p => p.1+p.2=x
      let P (e : ℕ × ℕ) : Prop := e.1 ≠ e.2 ∧
        ∃ x ∈ range (2*2^(6*t)), q < (F x).card ∧
          ∃ a b : ℕ, (a,e.1) ∈ F x ∧ (b,e.2) ∈ F x
      d * (@Finset.filter (ℕ × ℕ) P (Classical.decPred P) (B ×ˢ B)).card ≤ B.card^2

/-- Linear contribution from the small cliques. -/
def H2 : Prop := ∀ (t : ℕ) (S B : Finset ℕ), (∀ a ∈ S, 0 < a) →
  IsSidon (↑S : Set ℕ) → (∀ b ∈ B, b < 2^(4*t)) →
  let A := S.filter (· ≤ 2^(6*t))
  let r (x : ℕ) := ((A ×ˢ B).filter fun p => p.1+p.2=x).card
  (∑ x ∈ range (2*2^(6*t)), r x) ≤ 2*2^(3*t)*B.card

theorem linear_bound : H2 := by
  intro t S B pos sid hb
  let A := S.filter (· ≤ 2^(6*t))
  have sub : A ⊆ S := filter_subset _ _
  have hs : IsSidon (↑A : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact sid a (sub ha) b (sub hb) c (sub hc) d (sub hd)
  have bound := card_sq_le (T:=A) (fun a ha => pos a (sub ha)) hs (6*t)
    (fun _ ha => (mem_filter.mp ha).2)
  have ca : A.card ≤ 2*2^(3*t) := by
    rw [show 6*t=3*t*2 by omega,pow_mul] at bound
    by_contra! gt
    have := Nat.pow_lt_pow_left gt (by decide : 2 ≠ 0)
    nlinarith
  have map : Set.MapsTo (fun p : ℕ × ℕ => p.1+p.2) (↑(A ×ˢ B)) (↑(range (2*2^(6*t)))) := by
    intro p hp
    obtain ⟨ha,hb'⟩ := mem_product.mp hp
    have := (mem_filter.mp ha).2
    have h := (hb _ hb').trans_le (Nat.pow_le_pow_right (by decide : 0<2) (by omega : 4*t≤6*t))
    exact mem_range.mpr (show p.1+p.2 < 2*2^(6*t) by omega)
  have e := card_eq_sum_card_fiberwise map
  rw [card_product] at e
  exact e.symm.le.trans (Nat.mul_le_mul_right _ ca)


/-- In particular, if *every* translate meets B at most q times, then the
    sparsity conclusion holds. More generally the displayed number counts
    only ordered pairs in cliques with more than q vertices. -/
theorem thin_from_cliques (L t q : ℕ) (S B : Finset ℕ)
    (ht : 0 < t) (hq : 0 < q)
    (pos : ∀ a ∈ S, 0 < a) (sid : IsSidon (↑S : Set ℕ))
    (hb : ∀ b ∈ B, b < 2^(4*t))
    (large : 108*2^L*q*2^(3*t) ≤ B.card)
    (few :
      let A := S.filter (· ≤ 2^(6*t))
      let r (x : ℕ) := ((A ×ˢ B).filter fun p => p.1+p.2=x).card
      108*2^L * (∑ x ∈ range (2*2^(6*t)), if q < r x then r x*(r x-1) else 0) ≤ B.card^2)
    (mass : H2) :
    ∃ r : ℕ, 4*t ≤ r ∧ r ≤ 6*t ∧
      2^L * (S.filter (· ≤ 2^r)).card ^ 2 * r ≤ 2^r := by
  let f (x : ℕ) := (((S.filter (· ≤ 2^(6*t))) ×ˢ B).filter fun p => p.1+p.2=x).card
  exact inverse_energy S B L t ht (lt_of_lt_of_le (by positivity) large)
    hb (rich_energy _ f q L _ _ hq large (mass t S B pos sid hb) few)

/-- The deletion budget allows e.g. throwing away an arbitrary initial
    cluster. It makes no assumption on where the omitted points occur. -/
theorem restore (S T : Finset ℕ) {L t r : ℕ} (hr : 4*t≤r) (hu : r≤6*t)
    (budget : 108*2^(L+2)*t*(S \ T).card^2 ≤ 2^(4*t))
    (thin : 2^(L+2) * (T.filter (· ≤ 2^r)).card^2 * r ≤ 2^r) :
    2^L * (S.filter (· ≤ 2^r)).card^2 * r ≤ 2^r := by
  let a := (T.filter (· ≤ 2^r)).card
  let b := (S \ T).card
  let c := (S.filter (· ≤ 2^r)).card
  have count : c ≤ a+b := by
    refine le_trans (card_le_card ?_) (card_union_le (T.filter (· ≤ 2^r)) (S \ T))
    intro x hx
    obtain ⟨hs,le⟩ := mem_filter.mp hx
    by_cases h : x ∈ T
    · exact mem_union_left _ (mem_filter.mpr ⟨h,le⟩)
    · exact mem_union_right _ (mem_sdiff.mpr ⟨hs,h⟩)
  have tail : 2^(L+2) * b^2 * r ≤ 2^r := by
    calc
      _ ≤ 2^(L+2) * b^2 * (108*t) := Nat.mul_le_mul_left _ (by omega)
      _ = 108*2^(L+2)*t*b^2 := by ring
      _ ≤ 2^(4*t) := budget
      _ ≤ _ := Nat.pow_le_pow_right (by decide) hr
  have sq : c^2 ≤ 2*(a^2+b^2) := by
    have := Nat.pow_le_pow_left count 2
    nlinarith [sq_nonneg ((a:ℤ)-b)]
  have est := Nat.mul_le_mul_right r (Nat.mul_le_mul_left (2^L) sq)
  change 2^(L+2)*a^2*r ≤ 2^r at thin
  change 2^L*c^2*r ≤ 2^r
  rw [pow_add] at thin tail
  nlinarith only [est,thin,tail]

theorem main : H1 → H2 → OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.H1 := by
  intro graph mass L R₀ hR hL
  obtain ⟨K,hK,cover⟩ := graph (108*2^(L+2)) (R₀+L) (by exact Nat.succ_le_of_lt (by positivity)) (by omega)
  refine ⟨K,by omega,?_⟩
  intro S hs sid _
  obtain ⟨t,q,B,T,ht,htK,hq,hb,large,sub,budget,few⟩ := cover S hs sid
  have pos : ∀ a ∈ T, 0 < a := fun a ha => (hs (sub ha)).1
  have htSid : IsSidon (↑T : Set ℕ) := by
    intro a ha b hb c hc d hd
    exact sid a (sub ha) b (sub hb) c (sub hc) d (sub hd)
  let A := T.filter (· ≤ 2^(6*t))
  have asid : IsSidon (↑A : Set ℕ) := by
    have subA : A ⊆ T := filter_subset _ _
    intro a ha b hb c hc d hd
    exact htSid a (subA ha) b (subA hb) c (subA hc) d (subA hd)
  have bij := edges A B (range (2*2^(6*t))) q asid
  have count := (Nat.mul_le_mul_left (108*2^(L+2)) (le_of_eq bij)).trans few
  obtain ⟨r,hr,hr',small⟩ := thin_from_cliques (L+2) t q T B (by omega) hq pos htSid hb large count mass
  have thin := restore S T (L:=L) hr hr' budget small
  let R := r-L
  have eq : R+L=r := by unfold R; omega
  have bound : (S.filter (· ≤ 2^r)).card^2*r ≤ 2^R := by
    apply Nat.le_of_mul_le_mul_left (c:=2^L) _ (by positivity)
    rw [← mul_assoc,← pow_add,add_comm L R,eq]
    exact thin
  have bridge := OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3.bridge
  refine ⟨R,⟨by omega,by omega⟩,?_,?_⟩
  · rw [← bridge S (fun a => a ≤ 2^R)]
    have sub : S.filter (· ≤ 2^R) ⊆ S.filter (· ≤ 2^r) := by
      intro a ha
      obtain ⟨mem,le⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem,le.trans (Nat.pow_le_pow_right (by decide) (by omega))⟩
    exact (Nat.mul_le_mul (Nat.pow_le_pow_left (card_le_card sub) 2)
      (by omega : R ≤ r)).trans (by omega)
  · rw [eq,← bridge S (fun a => 2^R < a ∧ a ≤ 2^r)]
    have sub : S.filter (fun a => 2^R < a ∧ a ≤ 2^r) ⊆ S.filter (· ≤ 2^r) := by
      intro a ha
      obtain ⟨mem,_,le⟩ := mem_filter.mp ha
      exact mem_filter.mpr ⟨mem,le⟩
    exact (Nat.mul_le_mul_right r (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (card_le_card sub) 2))).trans thin

end OMA.R_Erdos1191_erdos_1191_parts_i_R1_H2_R3_H1_R1
