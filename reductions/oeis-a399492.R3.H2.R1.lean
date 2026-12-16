import OMAReductions.R_oeis_a399492_R3
import Mathlib

/-!
For any strictly increasing path, sum the deficits (t - width)₊ of
nonadjacent intervals. A window of 2r or 2r+1 steps contains r disjoint
two-step pieces. Its deficit is at most the sum of their deficits at t/r.
Thus smoothing the entire distribution costs only twice a sum of inverse
squares at the leading cubic scale. Apply this to Paul Agyemang's A399492.
-/

namespace OMA.R_oeis_a399492_R3_H2_R1
open Finset OMA.S_oeis_a399492

private noncomputable def cut (t : ℝ) (s : ℕ) := max (t-s) 0

lemma linear_mass (m : ℕ) (u : ℝ) (hu : 0 ≤ u) :
    (∑ i ∈ range m, ((m:ℝ)+u-((i:ℝ)+1))*((i:ℝ)+1)) ≤ ((m:ℝ)+u)^3/6 ∧
    (∑ i ∈ range m, ((m:ℝ)+u-((i:ℝ)+1))) ≤ ((m:ℝ)+u)^2/2 := by
  have eq (n : ℕ) :
      (∑ i ∈ range n, ((n:ℝ)+u-((i:ℝ)+1))*((i:ℝ)+1)) =
        ((n:ℝ)^3-n+3*u*n*((n:ℝ)+1))/6 ∧
      (∑ i ∈ range n, ((n:ℝ)+u-((i:ℝ)+1))) = (n:ℝ)*((n:ℝ)-1+2*u)/2 ∧
      (∑ i ∈ range n, ((i:ℝ)+1)) = (n:ℝ)*((n:ℝ)+1)/2 := by
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,sum_range_succ,sum_range_succ,Nat.cast_succ]
      simp_rw [show ∀ i : ℕ, (n:ℝ)+1+u-((i:ℝ)+1) =
        ((n:ℝ)+u-((i:ℝ)+1))+1 from fun i => by ring, add_mul,one_mul]
      rw [sum_add_distrib,ih.1,ih.2.2,sum_add_distrib,ih.2.1,sum_const,card_range,nsmul_eq_mul]
      constructor
      · ring
      constructor <;> ring
  rw [(eq m).1,(eq m).2.1]
  have h : 0 ≤ 3*u^2-3*u+1 := by nlinarith [sq_nonneg (2*u-1)]
  constructor
  · linarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m) h,show 0 ≤ u^3 by positivity]
  · nlinarith [Nat.cast_nonneg (α := ℝ) m]

lemma profile {f : ℕ → ℕ} (N : ℕ) (hf : ∀ i, 0 < f i) {K C t : ℝ}
    (hk : 0 ≤ K) (hc : 0 ≤ C) (ht : 0 ≤ t)
    (h : ∀ d : ℕ, (((range N).filter (fun i => f i=d)).card:ℝ) ≤ K*d+C) :
    (∑ i ∈ range N, cut t (f i)) ≤ K*t^3/6+C*t^2/2 := by
  let m := ⌊t⌋₊
  let u := t-(m:ℝ)
  have hm : (m:ℝ) ≤ t := Nat.floor_le ht
  have ht' : t < (m:ℝ)+1 := Nat.lt_floor_add_one t
  have he : (m:ℝ)+u=t := by unfold u; ring
  have hx := linear_mass m u (by unfold u; linarith)
  rw [he] at hx
  have hsum (i : ℕ) : cut t (f i) =
      ∑ j ∈ range m, if f i=j+1 then t-((j:ℝ)+1) else 0 := by
    by_cases hz : f i ≤ m
    · have hp := hf i
      rw [sum_eq_single_of_mem (f i-1) (mem_range.mpr (by omega))]
      · rw [if_pos (by omega),cut,max_eq_left (sub_nonneg.mpr ((Nat.cast_le.mpr hz).trans hm))]
        have hh : ((f i-1:ℕ):ℝ)+1=f i := by exact_mod_cast Nat.sub_add_cancel hp
        rw [hh]
      · intro j _ hj
        exact if_neg (by omega)
    · rw [sum_eq_zero (fun j hj => if_neg (by have := mem_range.mp hj; omega))]
      have le : (m:ℝ)+1 ≤ f i := by exact_mod_cast Nat.lt_of_not_ge hz
      exact max_eq_right (by linarith)
  simp_rw [hsum]
  rw [sum_comm]
  calc
    _ ≤ ∑ j ∈ range m, ((t-((j:ℝ)+1))*((j:ℝ)+1)*K+(t-((j:ℝ)+1))*C) := by
      refine sum_le_sum fun j hj => ?_
      rw [← sum_filter,sum_const,nsmul_eq_mul]
      have hle : (j:ℝ)+1 ≤ m := by exact_mod_cast mem_range.mp hj
      have hh := mul_le_mul_of_nonneg_right (h (j+1)) (sub_nonneg.mpr (hle.trans hm))
      push_cast at hh
      linarith only [hh]
    _ ≤ _ := by
      rw [sum_add_distrib,← sum_mul,← sum_mul]
      linarith [mul_le_mul_of_nonneg_right hx.1 hk,mul_le_mul_of_nonneg_right hx.2 hc]

lemma invsq (n : ℕ) :
    (∑ i ∈ range n, (1:ℝ)/((i:ℝ)+1)^2) ≤ 5/3 := by
  suffices hh : ∀ m : ℕ, (∑ i ∈ range (m+1), (1:ℝ)/((i:ℝ)+1)^2) ≤
      5/3 - 1/((m:ℝ)+3/2) by
    cases n with
    | zero => norm_num
    | succ n => exact (hh n).trans (sub_le_self _ (by positivity))
  intro m
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [sum_range_succ,Nat.cast_succ]
    have h : 1/((m:ℝ)+1+1)^2 ≤ 1/((m:ℝ)+3/2)-1/((m:ℝ)+1+3/2) := by
      field_simp
      linarith
    linarith

lemma charge {α β : Type} [DecidableEq β] {A : Finset α} {B : Finset β}
    (j : α → β) (hj : Set.MapsTo j A B) (hi : Set.InjOn j A)
    (F : α → ℝ) (G : β → ℝ) (hg : ∀ y, 0 ≤ G y)
    (h : ∀ x ∈ A, F x ≤ G (j x)) :
    ∑ x ∈ A, F x ≤ ∑ y ∈ B, G y := by
  refine (sum_le_sum h).trans ?_
  rw [← sum_image hi]
  apply sum_le_sum_of_subset_of_nonneg
  · intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact hj hx
  · exact fun y _ _ => hg y

variable {f : ℕ → ℕ}

lemma pieces (hf : StrictMono f) (i r : ℕ) :
    (∑ j ∈ range r, ((f (i+2*j+2)-f (i+2*j):ℕ):ℝ)) =
    ((f (i+2*r)-f i:ℕ):ℝ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_range_succ,ih,show i+2*(r+1)=i+2*r+2 by omega,← Nat.cast_add]
    congr 1
    have := hf.monotone (show i ≤ i+2*r by omega)
    have := hf.monotone (show i+2*r ≤ i+2*r+2 by omega)
    omega

lemma spread (hf : StrictMono f) (i r : ℕ) (hr : 0 < r) (d : ℝ) :
    cut d (f (i+2*r)-f i) ≤
      ∑ j ∈ range r, cut (d/r) (f (i+2*j+2)-f (i+2*j)) := by
  refine max_le ?_ (sum_nonneg fun j _ => le_max_right _ _)
  have he : d = ∑ _j ∈ range r, d/(r:ℝ) := by
    rw [sum_const,card_range,nsmul_eq_mul]
    field_simp
  calc
    _ = ∑ j ∈ range r, (d/(r:ℝ)-((f (i+2*j+2)-f (i+2*j):ℕ):ℝ)) := by
      rw [sum_sub_distrib,pieces hf,← he]
    _ ≤ _ := sum_le_sum fun _ _ => le_max_left _ _

lemma layer (hf : StrictMono f) {K C : ℝ}
    (h : ∀ (t : ℝ), 0 ≤ t → ∀ N : ℕ,
      (∑ i ∈ range N, cut t (f (i+2)-f i)) ≤ K*t^3+C*t)
    (N r : ℕ) (hr : 0 < r) (d : ℝ) (hd : 0 ≤ d) :
    (∑ i ∈ range N, cut d (f (i+2*r)-f i)) ≤ K*d^3*(1/(r:ℝ)^2)+C*d := by
  refine (sum_le_sum (fun i (_ : i ∈ range N) => spread hf i r hr d)).trans ?_
  rw [sum_comm]
  calc
    _ ≤ ∑ _j ∈ range r, (K*(d/r)^3+C*(d/r)) := by
      refine sum_le_sum fun j _ => ?_
      refine le_trans ?_ (h (d/r) (by positivity) (N+2*j))
      refine charge (fun i => i+2*j) ?_ ?_ _ _ ?_ ?_
      · intro i hi
        exact mem_range.mpr (by dsimp; have := mem_range.mp hi; omega)
      · exact fun _ _ _ _ h' => Nat.add_right_cancel h'
      · exact fun _ => le_max_right _ _
      · exact fun _ _ => le_rfl
    _ = _ := by
      rw [sum_const,card_range,nsmul_eq_mul]
      field_simp

private def windows (f : ℕ → ℕ) (N d : ℕ) := ((range (N+1)) ×ˢ (range (N+1))).filter
  (fun z : ℕ×ℕ => z.1+1 < z.2 ∧ f z.2-f z.1 < d)

private def mass (f : ℕ → ℕ) (N d : ℕ) :=
  ∑ z ∈ windows f N d, (d-(f z.2-f z.1))

set_option maxHeartbeats 600000 in
lemma smooth (hf : StrictMono f) {K C : ℝ} (hk : 0 ≤ K)
    (h : ∀ (t : ℝ), 0 ≤ t → ∀ N : ℕ,
      (∑ i ∈ range N, cut t (f (i+2)-f i)) ≤ K*t^3+C*t)
    (N d : ℕ) : (mass f N d:ℝ) ≤ 10/3*K*d^3+2*C*d^2 := by
  let code (z : ℕ × ℕ) := ((z.2-z.1)/2-1,(z.2-z.1)%2,z.1)
  let W := range d ×ˢ (range 2 ×ˢ range (N+1))
  have maps : Set.MapsTo code (windows f N d) W := by
    rintro ⟨i,j⟩ hmem
    simp only [windows,Finset.mem_coe,mem_filter,mem_product,mem_range] at hmem
    have hh := hf.add_le_nat (j-i) i
    rw [show j-i+i=j by omega] at hh
    simp only [code,W,Finset.mem_coe,mem_product,mem_range]
    omega
  have inj : Set.InjOn code (windows f N d) := by
    rintro ⟨i,j⟩ hi ⟨k,l⟩ hk' he
    simp only [windows,Finset.mem_coe,mem_filter,mem_product,mem_range,code,Prod.mk.injEq] at hi hk' he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)
  let wt (p : ℕ × ℕ × ℕ) := cut d (f (p.2.2+2*(p.1+1))-f p.2.2)
  rw [mass,Nat.cast_sum]
  refine le_trans (charge code maps inj _ wt (fun _ => le_max_right _ _) ?_) ?_
  · rintro ⟨i,j⟩ hm
    simp only [windows,mem_filter,mem_product,mem_range] at hm
    dsimp only [wt,code]
    rw [Nat.cast_sub (by omega : f j-f i ≤ d)]
    refine le_trans ?_ (le_max_left _ _)
    apply sub_le_sub_left
    exact Nat.cast_le.mpr (Nat.sub_le_sub_right (hf.monotone (by omega)) (f i))
  · simp only [W,sum_product,wt]
    calc
      _ ≤ ∑ j ∈ range d, 2*(K*d^3*(1/((j:ℝ)+1)^2)+C*d) := by
        refine sum_le_sum fun j _ => ?_
        rw [sum_const,card_range,nsmul_eq_mul,Nat.cast_ofNat]
        apply mul_le_mul_of_nonneg_left _ (by norm_num)
        simpa only [Nat.cast_succ] using layer hf h (N+1) (j+1) (by omega) d (by positivity)
      _ ≤ _ := by
        rw [← mul_sum,sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul]
        linarith only [mul_le_mul_of_nonneg_left (invsq d)
          (show 0 ≤ K*(d:ℝ)^3 by positivity)]

-- Array recurrence and successive gap injectivity from Yu Masumoto (PR 124713)
-- as incorporated in the parent reduction (PR 148870).
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e67064d28576734b65a5dde374985c7cf3a27db1/reductions/oeis-a399492.R3.lean#L28-L368 (via LTS Wiki)
set_option maxHeartbeats 6000000 in
set_option maxRecDepth 12000 in
lemma echo : StrictMono a ∧ Function.Injective
    (fun i : ℕ => (a (i+1)-a i,a (i+2)-a (i+1))) := by
  classical
  have size_prefix (n : ℕ) : (termsThrough n).size=n+1 := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _|_|n
      · rfl
      · rfl
      · simpa only [termsThrough,Array.size_push] using congrArg (·+1) (ih (n+1) (by omega))

  have old_value (n i : ℕ) (hi : i≤n) :
      (termsThrough (n+1))[i]! = (termsThrough n)[i]! := by
    cases n with
    | zero => have : i=0 := by omega
              subst i; rfl
    | succ n =>
      have in0 : i<(termsThrough (n+1)).size := by rw [size_prefix]; omega
      have in1 : i<(termsThrough (n+2)).size := by rw [size_prefix]; omega
      rw [getElem!_pos (termsThrough (n+2)) i in1,getElem!_pos (termsThrough (n+1)) i in0]
      simp only [termsThrough,Array.getElem_push_lt in0]

  have prefix_eq (n i : ℕ) (hi : i≤n) : (termsThrough n)[i]! = a i := by
    induction n with
    | zero =>
      obtain rfl : i=0 := by omega
      rfl
    | succ n ih =>
      by_cases lt : i≤n
      · exact (old_value n i lt).trans (ih lt)
      · obtain rfl : i=n+1 := by omega
        rfl

  let gap (i : ℕ) : ℕ := a (i+1)-a i

  let pairs (n D : ℕ) : Finset (ℕ×ℕ) :=
    ((range (n+1)) ×ˢ (range (n+1))).filter fun z => z.1<z.2 ∧ a z.2-a z.1=D

  have next_eq (n : ℕ) : a (n+2)=a (n+1)+1+(pairs (n+1) (gap n)).card := by
    let A := termsThrough (n+1)
    let x := A[n+1]!
    let D := x-A[n]!
    let source := ((range (n+2)) ×ˢ (range (n+2))).filter fun z : ℕ×ℕ => z.1<z.2 ∧ A[z.2]!-A[z.1]! = D
    have heq : source=pairs (n+1) (gap n) := by
      ext z
      simp only [source,pairs,mem_filter,mem_product,mem_range]
      apply and_congr_right
      rintro ⟨h1,h2⟩
      simp only [A,x,D,gap,prefix_eq (n+1) _ (by omega : z.1≤n+1),
        prefix_eq (n+1) _ (by omega : z.2≤n+1),
        prefix_eq (n+1) _ le_rfl,prefix_eq (n+1) n (by omega)]
    have hs : A.size=n+2 := size_prefix _
    change (A.push (x+1+source.card))[n+2]! = _
    have hn : n+2<(A.push (x+1+source.card)).size := by simp [hs]
    rw [getElem!_pos (A.push (x+1+source.card)) (n+2) hn]
    simp only [Array.getElem_push,hs,lt_self_iff_false,heq]
    rfl

  have advance (n : ℕ) : a n<a (n+1) := by
    cases n with
    | zero => decide
    | succ n => rw [next_eq]; omega

  have mono_a : StrictMono a := strictMono_nat_of_lt_succ advance

  have step (n : ℕ) : gap (n+1)=1+(pairs (n+1) (gap n)).card := by
    simp only [gap,next_eq n]
    omega

  have echo_increases {i j : ℕ} (ij : i<j) (same : gap i=gap j) :
      gap (i+1)<gap (j+1) := by
    rw [step i,step j,←same]
    apply Nat.add_lt_add_left
    apply Finset.card_lt_card
    refine Finset.ssubset_iff_of_subset ?_ |>.mpr ?_
    · apply Finset.filter_subset_filter
      exact Finset.product_subset_product (range_mono (by omega)) (range_mono (by omega))
    · refine ⟨(j,j+1),?_,?_⟩
      · apply mem_filter.mpr
        exact ⟨by simp,by omega,same.symm⟩
      · simp [pairs]
        omega

  have no_repeat : Function.Injective (fun i : ℕ => (gap i,gap (i+1))) := by
    intro i j eq
    have h := congrArg Prod.fst eq
    have e := congrArg Prod.snd eq
    change gap i=gap j at h
    change gap (i+1)=gap (j+1) at e
    rcases lt_trichotomy i j with lt|rfl|gt
    · exact False.elim ((echo_increases lt h).ne e)
    · rfl
    · exact False.elim ((echo_increases gt h.symm).ne e.symm)

  exact ⟨mono_a,no_repeat⟩

private def diag (N d : ℕ) := (range N).filter fun i => a (i+2)-a i=d
private def g (i : ℕ) := a (i+1)-a i

lemma split_gap (i : ℕ) : g i + g (i+1) = a (i+2)-a i := by
  have h1 := echo.1 (show i < i+1 by omega)
  have h2 := echo.1 (show i+1 < i+2 by omega)
  unfold g
  rw [show i+1+1=i+2 by omega]
  omega

lemma strip {N d L U : ℕ} (h : ∀ i ∈ diag N d, L ≤ g i ∧ g i ≤ U) :
    (diag N d).card ≤ U-L+1 := by
  rw [← card_range (U-L+1)]
  refine card_le_card_of_injOn (fun i => g i-L) ?_ ?_
  · intro i hi
    have := h i hi
    exact mem_range.mpr (by dsimp; omega)
  · intro i hi j hj he
    have h1 := h i hi
    have h2 := h j hj
    have h3 := (split_gap i).trans (mem_filter.mp hi).2
    have h4 := (split_gap j).trans (mem_filter.mp hj).2
    apply echo.2
    change (g i,g (i+1))=(g j,g (j+1))
    change g i-L=g j-L at he
    exact Prod.ext (by dsimp; omega) (by dsimp; omega)

lemma sparse (N d : ℕ) : (diag N d).card ≤ d := by
  by_cases he : d=0
  · have hh : diag N d = ∅ := by
      apply eq_empty_of_forall_notMem
      intro i hi
      have := echo.1 (show i < i+2 by omega)
      have := (mem_filter.mp hi).2
      omega
    simp [hh]
  refine le_trans (strip (L:=0) (U:=d-1) ?_) (by omega)
  intro i hi
  have h := (split_gap i).trans (mem_filter.mp hi).2
  have hp : 0 < g (i+1) := Nat.sub_pos_of_lt (echo.1 (by omega))
  omega

/-- Unconditional cubic bound for the integrated histogram over every
prefix. All windows with at least two steps are included. -/
theorem integrated (N d : ℕ) :
    9 * (∑ z ∈ ((range (N+1)) ×ˢ (range (N+1))).filter
      (fun z : ℕ×ℕ => z.1+1 < z.2 ∧ a z.2-a z.1 < d), (d-(a z.2-a z.1))) ≤ 5*d^3 := by
  have h := smooth echo.1 (K:=1/6) (C:=0) (by norm_num) (by
    intro t ht M
    have e := profile (f:=fun i => a (i+2)-a i) M
      (fun i => Nat.sub_pos_of_lt (echo.1 (by omega))) (K:=1) (C:=0)
      (by norm_num) (by norm_num) ht (by
        intro s
        rw [one_mul,add_zero]
        exact_mod_cast sparse M s)
    linarith only [e]) N d
  change 9*mass a N d ≤ 5*d^3
  exact_mod_cast (show 9*(mass a N d:ℝ) ≤ 5*(d:ℝ)^3 by linarith only [h])

/-- An optional sufficient test for the first hypothesis, entirely in
terms of successive terms of the first difference sequence. -/
theorem corridor (B : ℕ) (h : ∀ i, 3*g i ≤ 5*g (i+1)+B ∧ 3*g (i+1) ≤ 5*g i+B)
    (N d : ℕ) : 4*(diag N d).card ≤ d+B+4 := by
  refine le_trans (Nat.mul_le_mul_left 4
    (strip (L:=(3*d-B+7)/8) (U:=(5*d+B)/8) ?_)) (by omega)
  intro i hi
  have := (split_gap i).trans (mem_filter.mp hi).2
  have := h i
  omega

lemma improved (B : ℕ) (h : ∀ N d, 4*(diag N d).card ≤ d+B)
    (N d : ℕ) : (mass a N d:ℝ) ≤ 17/120*(d:ℝ)^3+150*(B:ℝ)^2*(d:ℝ)^2 := by
  have hh := smooth echo.1 (K:=51/1200) (C:=75*(B:ℝ)^2) (by norm_num) (by
    intro t ht M
    have e := profile (f:=fun i => a (i+2)-a i) M
      (fun i => Nat.sub_pos_of_lt (echo.1 (by omega))) (K:=1/4) (C:=B)
      (by norm_num) (by positivity) ht (by
        intro s
        have h' : (4:ℝ)*(diag M s).card ≤ (s:ℝ)+B := by exact_mod_cast h M s
        change ((diag M s).card:ℝ) ≤ _
        linarith [Nat.cast_nonneg (α := ℝ) B])
    linarith only [e,mul_nonneg ht (sq_nonneg (t-300*(B:ℝ)))]) N d
  linarith only [hh]

/-- No assumptions on the histogram. Double all positions and test the
potential at 3d so that each original width at most d contributes at least d. -/
theorem short_windows (N d : ℕ) :
    4 * (((range (N+1)) ×ˢ (range (N+1))).filter
      (fun z : ℕ×ℕ => z.1+1 < z.2 ∧ a z.2-a z.1 ≤ d)).card ≤ 15*d^2 := by
  let V := ((range (N+1)) ×ˢ (range (N+1))).filter
    (fun z : ℕ×ℕ => z.1+1 < z.2 ∧ a z.2-a z.1 ≤ d)
  change 4*V.card ≤ _
  by_cases hd : d=0
  · have hh : V = ∅ := by
      apply eq_empty_of_forall_notMem
      intro z hz
      have ⟨hl,he⟩ := (mem_filter.mp hz).2
      have := echo.1 (show z.1 < z.2 by omega)
      omega
    simp [hh]
  let b := fun i => 2*a i
  have hb : StrictMono b := fun i j h => Nat.mul_lt_mul_of_pos_left (echo.1 h) (by decide)
  have hu := smooth hb (K:=1/24) (C:=0) (by norm_num) (by
    intro t ht M
    have e := profile (f:=fun i => a (i+2)-a i) M
      (fun i => Nat.sub_pos_of_lt (echo.1 (by omega))) (K:=1) (C:=0)
      (by norm_num) (by norm_num) (t:=t/2) (by positivity) (by
        intro s
        rw [one_mul,add_zero]
        exact_mod_cast sparse M s)
    have hh (i : ℕ) : cut t (b (i+2)-b i) = 2*cut (t/2) (a (i+2)-a i) := by
      dsimp [b,cut]
      rw [← Nat.mul_sub, Nat.cast_mul, Nat.cast_ofNat, mul_max_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
      congr 1 <;> ring
    simp_rw [hh]
    rw [← mul_sum]
    linarith only [e]) N (3*d)
  have hs : V.card*d ≤ mass b N (3*d) := by
    calc
      _ = ∑ _z ∈ V, d := by simp
      _ ≤ ∑ z ∈ V, (3*d-(b z.2-b z.1)) := by
        apply sum_le_sum
        intro z hz
        have h := (mem_filter.mp hz).2.2
        unfold b
        omega
      _ ≤ _ := by
        apply sum_le_sum_of_subset
        intro z hz
        obtain ⟨h,h1,h2⟩ := mem_filter.mp hz
        exact mem_filter.mpr ⟨h,h1,by unfold b; omega⟩
  have ht : 4*mass b N (3*d) ≤ 15*d^3 := by
    push_cast at hu
    exact_mod_cast (show 4*(mass b N (3*d):ℝ) ≤ 15*(d:ℝ)^3 by linarith only [hu])
  apply Nat.le_of_mul_le_mul_right _ (Nat.pos_of_ne_zero hd)
  rw [mul_assoc, mul_assoc,← pow_succ]
  exact (Nat.mul_le_mul_left 4 hs).trans ht

/-- Two-step widths occupy at most a quarter of the diagonal up to O(1). -/
def H1 : Prop :=
  ∃ B : ℕ, ∀ N d : ℕ, 4*((range N).filter (fun i => a (i+2)-a i=d)).card ≤ d+B

/-- At each query compare the observed count to the triangular average
of the counts at strictly smaller widths in the same prefix. For a linear
histogram the leading factor in this comparison would be six. -/
def H2 : Prop :=
  ∃ C : ℕ, ∀ i : ℕ,
    let d := a (i+1)-a i
    let W := ((range (i+2)) ×ˢ (range (i+2))).filter (fun z : ℕ×ℕ => z.1+1 < z.2)
    d^2 * (W.filter (fun z => a z.2-a z.1 = d)).card ≤
      7 * (∑ z ∈ W.filter (fun z => a z.2-a z.1 < d), (d-(a z.2-a z.1))) + C*d^2

theorem main : H1 → H2 → OMA.R_oeis_a399492_R3.H2 := by
  rintro ⟨B,hB⟩ ⟨C,hC⟩
  refine ⟨120,126000*B^2+120*C,by decide,?_⟩
  intro i
  let d := a (i+1)-a i
  let pairs := (range (i+2)) ×ˢ (range (i+2))
  let q := (pairs.filter (fun z : ℕ×ℕ => z.1+1 < z.2 ∧ a z.2-a z.1=d)).card
  have pos : 0 < d := Nat.sub_pos_of_lt (echo.1 (by omega))
  have hs : d^2*q ≤ 7*mass a (i+1) d+C*d^2 := by
    simpa only [q,d,pairs,mass,windows,filter_filter] using hC i
  have hk : (d:ℝ)^2*q ≤ 7*(mass a (i+1) d:ℝ)+(C:ℝ)*(d:ℝ)^2 := by
    exact_mod_cast hs
  have he := improved B hB (i+1) d
  have hq : 120*q+d ≤ 120*d+(126000*B^2+120*C) := by
    have hh : 120*(q:ℝ)+d ≤ 120*(d:ℝ)+(126000*(B:ℝ)^2+120*C) := by
      apply le_of_mul_le_mul_left _ (show (0:ℝ) < (d:ℝ)^2 by positivity)
      linarith only [hk,he]
    exact_mod_cast hh
  have eq : ((pairs.filter (fun z : ℕ×ℕ => z.1 < z.2 ∧ a z.2-a z.1=d)).filter
      (fun z => z.1+1 < z.2)).card=q := by
    unfold q
    congr 1
    ext z
    simp only [mem_filter]
    constructor
    · exact fun ⟨⟨h,_,e⟩,hl⟩ => ⟨h,hl,e⟩
    · exact fun ⟨h,hl,e⟩ => ⟨⟨h,by omega,e⟩,hl⟩
  change 120*((pairs.filter (fun z : ℕ×ℕ => z.1 < z.2 ∧ a z.2-a z.1=d)).filter
      (fun z => z.1+1 < z.2)).card+d ≤ 120*d+(126000*B^2+120*C)
  rwa [eq]

end OMA.R_oeis_a399492_R3_H2_R1
