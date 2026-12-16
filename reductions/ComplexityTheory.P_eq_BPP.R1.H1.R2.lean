import OMAReductions.R_ComplexityTheory_P_eq_BPP_R1
import Mathlib

/-!
Range avoidance for the sampling step of P = BPP.

If a fixed table estimates some acceptance probability badly, a common
XOR shift changes its count by at least one sixth of the number of rows.
Attach an arbitrary auxiliary bit to each row. Switch both the tape and
the bit by the same mask action, so this action is free even for the zero
mask. Orient each orbit toward the preferred answer of the test. One of
the two global tie conventions makes at least 7/12 of the orientation
bits positive. Such a word can be encoded in 59 bits per 60 positions.

The construction uses no access to the true acceptance count. It applies
to every predicate, without any promise gap. Only the implementation
and uniform avoidance hypotheses below concern running time.

Related mask argument for majority votes in R5.H2.R1.H2.R1. For range
avoidance see Korten, Range Avoidance and the Complexity of Explicit
Constructions, Bulletin of the EATCS 145 (2025).
-/

namespace OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R2
open Finset ComplexityTheory

private abbrev W (m : ℕ) := Fin m → Bool
private abbrev Table (m k : ℕ) := Fin k → W m
private def count {k : ℕ} (u : W k) := (univ.filter fun i => u i = true).card
private def cap (L : ℕ) := (univ : Finset (W (60*L))).filter (fun u => 35*L ≤ count u)

lemma wc (m : ℕ) : Fintype.card (W m) = 2^m := by simp [W]

-- Product-weight technique adapted from the majority estimate.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28736125e2bf6fb8a3b20a1884bdcedd64706e97/reductions/ComplexityTheory.P_eq_BPP.R5.H2.R1.H2.R1.lean#L70-L140 (via LTS Wiki)
lemma heavy_bound (L : ℕ) : (cap L).card ≤ 2^(59*L) := by
  let k := 60*L
  let w (b : Bool) : ℕ := if b then 7 else 5
  let F (u : W k) := ∏ i, w (u i)
  have he : (∑ u, F u) = 12^k := by
    have e : (∑ b, w b) = 12 := by decide
    exact (Fintype.prod_sum (fun (_ : Fin k) b => w b)).symm.trans (by simp only [e,prod_const,card_univ,Fintype.card_fin])
  have lower (u : W k) (hu : u ∈ cap L) : (7^35 * 5^25)^L ≤ F u := by
    have h1 : 35*L ≤ count u := (mem_filter.mp hu).2
    have h2 : count u ≤ k := by simpa [count] using
      (card_filter_le (s:=univ) (p:=fun i => u i = true))
    have hF : F u = 7^(count u)*5^(k-count u) := by
      unfold F
      rw [← prod_filter_mul_prod_filter_not (s:=univ) (p:=fun i => u i = true)]
      have hleft : (∏ i ∈ univ.filter (fun i => u i = true), w (u i)) =
          ∏ _i ∈ univ.filter (fun i => u i = true), (7:ℕ) := by
        exact prod_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]; rfl
      have hright : (∏ i ∈ univ.filter (fun i => ¬u i = true), w (u i)) =
          ∏ _i ∈ univ.filter (fun i => ¬u i = true), (5:ℕ) := by
        exact prod_congr rfl fun i hi => if_neg (mem_filter.mp hi).2
      rw [hleft,hright,prod_const,prod_const]
      have h := card_filter_add_card_filter_not (s:=univ) (p:=fun i => u i = true)
      rw [card_univ,Fintype.card_fin] at h
      unfold count
      congr 2
      omega
    rw [hF,mul_pow,←pow_mul,←pow_mul,show 25*L=count u-35*L+(k-count u) by unfold k at *; omega,
      pow_add,←mul_assoc]
    refine Nat.mul_le_mul_right _ ?_
    calc
      _ ≤ 7^(35*L)*7^(count u-35*L) := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by decide) _)
      _ = _ := by rw [← pow_add,Nat.add_sub_of_le h1]
  have hsum : (cap L).card*(7^35*5^25)^L ≤ 12^k := by
    rw [← he,← Nat.nsmul_eq_mul,← sum_const]
    exact (sum_le_sum lower).trans (sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (7^35*5^25:ℕ)^L by positivity)
  refine hsum.trans ?_
  unfold k
  rw [pow_mul,pow_mul,← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28736125e2bf6fb8a3b20a1884bdcedd64706e97/reductions/ComplexityTheory.P_eq_BPP.R5.H2.R1.H2.R1.lean#L25-L29 (via LTS Wiki)
private def shift {m : ℕ} (z : W m) : Equiv.Perm (W m) where
  toFun r i := xor (r i) (z i)
  invFun r i := xor (r i) (z i)
  left_inv r := by funext i; simp
  right_inv r := by funext i; simp

variable {m k : ℕ}

private def toggle (z : W m) (b : Bool) (r : W m) := if b then shift z r else r

private def mark (s t b x y : Bool) := if x = y then decide (b = t) else decide (x = s)

private def readBit (s t u x y : Bool) :=
  decide (u = (if x=y then t else decide (y=s)))

lemma invert (s t b x y : Bool) :
    readBit s t (mark s t b x y) (if b then y else x) (if b then x else y) = b := by
  revert s t b x y
  decide

private def decode (P : W m → Bool) (z : W m) (s t : Bool) (r : Table m k) (v : W k) :
    Table m k × W k :=
  let b := fun i => readBit s t (v i) (P (r i)) (P (shift z (r i)))
  (fun i => toggle z (b i) (r i),b)

private def orient (P : W m → Bool) (z : W m) (s t : Bool) (T : Table m k) (b : W k) :
    W k := fun i => mark s t (b i) (P (T i)) (P (shift z (T i)))

lemma recover (P : W m → Bool) (z : W m) (s t : Bool) (T : Table m k) (b : W k) :
    decode P z s t (fun i => toggle z (b i) (T i)) (orient P z s t T b) = (T,b) := by
  have inv (r : W m) : shift z (shift z r) = r := by funext j; simp [shift]
  have hb (i : Fin k) : readBit s t (orient P z s t T b i)
      (P (toggle z (b i) (T i))) (P (shift z (toggle z (b i) (T i)))) = b i := by
    have e := invert s t (b i) (P (T i)) (P (shift z (T i)))
    cases h : b i <;> simpa [h,orient,toggle,inv] using e
  dsimp only [decode]
  simp_rw [hb]
  congr 1
  funext i
  cases h : b i <;> simp [toggle,inv]

lemma point (s b x y : Bool) :
    (if mark s false b x y then 1 else 0) + (if mark s true b x y then 1 else 0) +
      (if y = s then 1 else 0) = 1 + (if x = s then 1 else 0) := by
  revert s b x y
  decide

lemma total (P : W m → Bool) (z : W m) (s : Bool) (T : Table m k) (b : W k) :
    count (orient P z s false T b) + count (orient P z s true T b) +
      (univ.filter fun i => P (shift z (T i)) = s).card =
      k + (univ.filter fun i => P (T i) = s).card := by
  have h := Finset.sum_congr (s₁:=univ) rfl
    (fun i _ => point s (b i) (P (T i)) (P (shift z (T i))))
  simp only [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at h
  unfold count
  rw [card_filter,card_filter,card_filter,card_filter]
  exact h

lemma both (P : W m → Bool) (z : W m) (T : Table m (60*k)) (b : W (60*k))
    (h : ∀ s t, count (orient P z s t T b) < 35*k) :
    let a := count (fun i => P (T i))
    let c := count (fun i => P (shift z (T i)))
    6*a < 6*c+60*k ∧ 6*c < 6*a+60*k := by
  have ht := total P z true T b
  have hf := total P z false T b
  have add (u : W (60*k)) :
      (univ.filter (fun i => u i = true)).card + (univ.filter (fun i => u i = false)).card =
        60*k := by
    simpa using card_filter_add_card_filter_not (s:=univ) (p:=fun i => u i=true)
  have e := add (fun i => P (T i))
  have g := add (fun i => P (shift z (T i)))
  have a1 := h true true
  have a2 := h true false
  have a3 := h false true
  have a4 := h false false
  dsimp only [count] at *
  omega

-- Double counting the translates, adapted to arbitrary Boolean tests.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/28736125e2bf6fb8a3b20a1884bdcedd64706e97/reductions/ComplexityTheory.P_eq_BPP.R5.H2.R1.H2.R1.lean#L46-L66 (via LTS Wiki)
lemma average (P : W m → Bool) (T : Table m k) :
    (∑ z, count (fun i => P (shift z (T i)))) =
      k * (univ.filter fun r => P r = true).card := by
  have he (r z : W m) : shift z r = shift r z := by
    funext j
    exact Bool.xor_comm _ _
  unfold count
  simp_rw [card_filter]
  rw [sum_comm]
  have h (i : Fin k) : (∑ z, if P (shift z (T i)) then 1 else 0) =
      ∑ r, if P r then 1 else 0 :=
    Fintype.sum_equiv (shift (T i)) _ _ (by intro z; rw [he])
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul]

private def accurate (P : W m → Bool) (T : Table m k) : Prop :=
  |(count (fun i => P (T i)) : ℚ) / (k:ℚ) -
   ((univ.filter fun r => P r = true).card:ℚ) / (2:ℚ)^m| < 1/6

lemma certificate (P : W m → Bool) (T : Table m (60*k)) (b : W (60*k))
    (hk : 0 < k) (h : ∀ z s t, count (orient P z s t T b) < 35*k) : accurate P T := by
  have ha := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (fun z _ => (both P z T b (h z)).1)
  have hc := sum_lt_sum_of_nonempty (s:=univ) univ_nonempty
    (fun z _ => (both P z T b (h z)).2)
  simp only [sum_add_distrib,← mul_sum,average,sum_const,card_univ,wc,smul_eq_mul] at ha hc
  have hq : 6 * ((2:ℚ)^m * count (fun i => P (T i))) <
      6 * (60*(k:ℚ)*(univ.filter fun r => P r=true).card) + 60*((2:ℚ)^m*k) := by
    exact_mod_cast ha
  have hr : 6 * (60*(k:ℚ)*(univ.filter fun r => P r=true).card) <
      6 * ((2:ℚ)^m * count (fun i => P (T i))) + 60*((2:ℚ)^m*k) := by
    exact_mod_cast hc
  unfold accurate
  push_cast
  rw [abs_lt]
  constructor <;> field_simp <;> linarith only [hq,hr]

/-- Every bad table, with arbitrary side bits, belongs to the range of
the same explicit decoder. This statement has no time assumption. -/
lemma covered {n L : ℕ} (hL : 0 < L) (P : W n → W m → Bool)
    (T : Table m (60*L)) (b : W (60*L)) (h : ¬ ∀ x, accurate (P x) T) :
    ∃ (x : W n) (z : W m) (s t : Bool) (r : Table m (60*L)) (v : W (60*L)),
      v ∈ cap L ∧ decode (P x) z s t r v = (T,b) := by
  by_contra hn
  apply h
  intro x
  apply certificate (P x) T b hL
  intro z s t
  by_contra! hbad
  exact hn ⟨x,z,s,t,_,_,mem_filter.mpr ⟨mem_univ _,hbad⟩,recover (P x) z s t T b⟩

set_option maxHeartbeats 1500000 in
/-- An exponential bound even for a test family with no promise gap.
For 120(n+m+2) rows at most a fraction 2^(-(n+m+2)) of all tables fail. -/
theorem finite_estimate (n m : ℕ) (P : (Fin n → Bool) → (Fin m → Bool) → Bool) :
    let k := 60*(2*(n+m+2))
    let bad := fun T : Fin k → Fin m → Bool => ¬ ∀ x,
      |((univ.filter fun i => P x (T i)=true).card:ℚ)/(k:ℚ) -
        ((univ.filter fun r => P x r=true).card:ℚ)/(2:ℚ)^m| < 1/6
    2^(n+m+2) * (univ.filter bad).card ≤ Fintype.card (Fin k → Fin m → Bool) := by
  classical
  let L := 2*(n+m+2)
  let k := 60*L
  let B := univ.filter (fun T : Table m k => ¬ ∀ x,
    |((univ.filter fun i => P x (T i)=true).card:ℚ)/(k:ℚ) -
     ((univ.filter fun r => P x r=true).card:ℚ)/(2:ℚ)^m| < 1/6)
  let U := (univ : Finset (W n)) ×ˢ ((univ : Finset (W m)) ×ˢ
    ((univ : Finset Bool) ×ˢ ((univ : Finset Bool) ×ˢ
      ((univ : Finset (Table m k)) ×ˢ cap L))))
  let d := fun p : W n × W m × Bool × Bool × Table m k × W k =>
    decode (P p.1) p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2
  have hh : B ×ˢ (univ : Finset (W k)) ⊆ U.image d := by
    rintro ⟨T,b⟩ ht
    have h := (mem_filter.mp (mem_product.mp ht).1).2
    obtain ⟨x,z,s,t,r,v,hv,he⟩ := covered (L:=L) (by unfold L; omega) P T b h
    exact mem_image.mpr ⟨(x,z,s,t,r,v),by simp [U,hv],he⟩
  have card := (card_le_card hh).trans card_image_le
  simp only [U,card_product,card_univ,wc,Fintype.card_bool] at card
  change 2^(n+m+2)*B.card ≤ Fintype.card (Table m k)
  apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^k by positivity)
  have he : 2^(n+m+2)*(2^n*(2^m*(2*(2*(Fintype.card (Table m k)*2^(59*L)))))) =
      Fintype.card (Table m k)*2^k := by
    have hk : k = (n+m+2)+(n+m+2)+59*L := by unfold k L; omega
    conv => rhs; rhs; rw [hk]
    simp only [pow_add]
    ring
  rw [← he,mul_assoc]
  refine Nat.mul_le_mul_left _ (card.trans ?_)
  gcongr
  exact heavy_bound L

private def pack (tb : Table m k × W k) : List Bool :=
  (List.ofFn fun i => List.ofFn (tb.1 i)).flatten ++ List.ofFn tb.2

private def L (n m : ℕ) := 2*(n+m+2)
private def short (n m : ℕ) := m*(60*L n m) + (n+m+2) + 59*L n m


/-- Uniform range avoidance restricted to stretch at least n+1.
The function sees a unary parameter and a string of d(n) bits. -/
def H1 : Prop :=
  ∀ (d e : Polynomial ℕ) (F : List Bool × List Bool → List Bool),
    IsPolyTime F → (∀ n, d.eval n + n + 1 ≤ e.eval n) →
    ∃ A : List Bool → List Bool, IsPolyTime A ∧ ∀ n : ℕ,
      let a := A (List.replicate n false)
      a.length = e.eval n ∧
        ∀ w : List Bool, w.length = d.eval n → F (List.replicate n false,w) ≠ a

/-- Implementation of a decoder on a Hamming ball. Read the input,
mask, two control bits, and raw table literally. Use the remaining 59l
bits as a lexicographic rank among heavy words, computed by counting
suffixes with binomial sums. Inputs beyond the last rank may be ignored.
Only coverage is required. -/
def H2 : Prop :=
  ∀ (p : Polynomial ℕ) (R : List Bool × List Bool → Bool), IsPolyTime R →
  ∃ F : List Bool × List Bool → List Bool, IsPolyTime F ∧ ∀ n : ℕ,
    let m := p.eval n
    let l := 2*(n+m+2)
    let k := 60*l
    let H := univ.filter (fun v : Fin k → Bool =>
      35*l ≤ (univ.filter fun i => v i=true).card)
    H.card ≤ 2^(59*l) →
    ∀ (x : Fin n → Bool) (z : Fin m → Bool) (s t : Bool)
      (r : Fin k → Fin m → Bool) (v : Fin k → Bool), v ∈ H →
    let flip := fun a : Fin m → Bool => fun j => xor (a j) (z j)
    let P := fun a : Fin m → Bool => R (List.ofFn x, List.ofFn a)
    let b := fun i => decide (v i = (if P (r i) = P (flip (r i)) then t
      else decide (P (flip (r i)) = s)))
    ∃ w : List Bool, w.length = m*k + (n+m+2) + 59*l ∧
      F (List.replicate n false,w) =
        (List.ofFn fun i => List.ofFn (if b i then flip (r i) else r i)).flatten ++ List.ofFn b

/-- Split a uniformly produced word into equal-width rows and auxiliary
bits, returning any requested row in polynomial time. -/
def H3 : Prop :=
  ∀ (p q : Polynomial ℕ) (A : List Bool → List Bool), IsPolyTime A →
    (∀ n : ℕ, (A (List.replicate n false)).length = p.eval n * q.eval n + q.eval n) →
    ∃ G : List Bool × ℕ → List Bool, IsPolyTime G ∧ ∀ n : ℕ,
      ∃ (T : Fin (q.eval n) → Fin (p.eval n) → Bool) (b : Fin (q.eval n) → Bool),
        A (List.replicate n false) =
          (List.ofFn fun i => List.ofFn (T i)).flatten ++ List.ofFn b ∧
        ∀ i : Fin (q.eval n), G (List.replicate n false,i.val) = List.ofFn (T i)

set_option maxHeartbeats 1500000 in
theorem main : H1 → H2 → H3 → OMA.R_ComplexityTheory_P_eq_BPP_R1.H1 := by
  intro avoid implement rows p R hR
  let l := Polynomial.C 2 * (Polynomial.X + p + Polynomial.C 2)
  let q := Polynomial.C 60 * l
  let d := p*q + (Polynomial.X+p+Polynomial.C 2) + Polynomial.C 59*l
  let e := p*q + q
  have qeq (n : ℕ) : q.eval n = 60*L n (p.eval n) := by
    simp [q,l,L]
  have deq (n : ℕ) : d.eval n = short n (p.eval n) := by
    simp [d,short,qeq,L,l]
  have eeq (n : ℕ) : e.eval n = p.eval n*q.eval n+q.eval n := by simp [e]
  obtain ⟨F,hF,hdec⟩ := implement p R hR
  obtain ⟨A,hA,hout⟩ := avoid d e F hF (by
    intro n
    rw [deq,eeq,qeq]
    unfold short L
    omega)
  obtain ⟨G,hG,hread⟩ := rows p q A hA (fun n => (hout n).1.trans (eeq n))
  refine ⟨q,G,hG,?_⟩
  intro x
  obtain ⟨n,y,rfl⟩ : ∃ n, ∃ y : W n, List.ofFn y = x := ⟨x.length,x.get,List.ofFn_get x⟩
  rw [List.length_ofFn,qeq]
  specialize hread n
  rw [qeq] at hread
  obtain ⟨T,b,hpack,hget⟩ := hread
  let m := p.eval n
  let k := 60*L n m
  let P := fun (x : W n) (r : W m) => R (List.ofFn x,List.ofFn r)
  have hall : ∀ x, accurate (P x) T := by
    by_contra hn
    obtain ⟨x',z,s,t,r,v,hv,he⟩ := covered (L:=L n m) (by unfold L; omega) P T b hn
    obtain ⟨w,hw,hres⟩ := hdec n (heavy_bound (L n m)) x' z s t r v hv
    apply (hout n).2 w (by rw [deq]; exact hw)
    change F (List.replicate n false,w) = pack (decode (P x') z s t r v) at hres
    rw [hres,he]
    exact hpack.symm
  have cc : ((range k).filter (fun i => R (List.ofFn y,G (List.replicate n false,i)) = true)).card =
      count (fun i => P y (T i)) := by
    unfold count
    rw [card_filter,card_filter,sum_range]
    exact sum_congr rfl fun i _ => by rw [hget]
  refine ⟨by unfold L; omega,?_,?_⟩
  · intro i hi
    rw [hget ⟨i,hi⟩]
    exact List.length_ofFn
  · rw [cc]
    exact hall y

end OMA.R_ComplexityTheory_P_eq_BPP_R1_H1_R2
