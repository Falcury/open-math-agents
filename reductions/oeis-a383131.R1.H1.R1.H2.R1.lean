import OMAReductions.R_oeis_a383131_R1_H1_R1

-- Reduction oeis-a383131.R1.H1.R1.H2.R1 of step oeis-a383131.R1.H1.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a383131_R1_H1_R1_H2_R1

/-! Count prefixes where the linear part of the composed map
has absolute value at most one. On an injective orbit, among the
first N times there can be at most 3|n| N^(1/6) such prefixes.
The exponent uses that positive odd inputs are distinct. -/

open OMA.S_oeis_a383131 (f)
open OMA.R_oeis_a383131_R1 (f_even f_odd)
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/4d4323618f341f42b3fa8c7e6e37f9411d5914da/proofs/Erdos971.erdos_971.R2.H4.lean#L578-L605 (via LTS Wiki)
private theorem prod_le_card_succ_mul (S : Finset ℕ) (hS : ∀ p ∈ S, 2 ≤ p) :
    ∏ p ∈ S, p ≤ (S.card + 1) * ∏ p ∈ S, (p - 1) := by
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M S hlt ih =>
    have hM : M ∉ S := fun h => lt_irrefl M (hlt M h)
    have hS' : ∀ p ∈ S, 2 ≤ p := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    have hM2 : 2 ≤ M := hS M (Finset.mem_insert_self M S)
    have hsub : S ⊆ Finset.Ico 2 M := by
      intro p hp
      rw [Finset.mem_Ico]
      exact ⟨hS' p hp, hlt p hp⟩
    have hcard : S.card + 2 ≤ M := by
      have := Finset.card_le_card hsub
      rw [Nat.card_Ico] at this
      omega
    rw [Finset.prod_insert hM, Finset.prod_insert hM, Finset.card_insert_of_notMem hM]
    have ih' := ih hS'
    set P := ∏ p ∈ S, p
    set Q := ∏ p ∈ S, (p - 1)
    obtain ⟨m, rfl⟩ : ∃ m, M = m + 1 := ⟨M - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    calc (m + 1) * P ≤ (m + 1) * ((S.card + 1) * Q) := Nat.mul_le_mul_left _ ih'
      _ = ((S.card + 1) * (m + 1)) * Q := by ring
      _ ≤ ((S.card + 1 + 1) * m) * Q := by
          apply Nat.mul_le_mul_right
          nlinarith
      _ = (S.card + 1 + 1) * (m * Q) := by ring

lemma sixth (a : ℕ) :
    (2 * (3 * (2*a+3) + 1))^6 * (a+1) ≤ (6 * (2*a+3))^6 * (a+2) := by
  ring_nf
  gcongr <;> omega

lemma step (x : ℤ) (hx : x ≠ 1) :
    (2 * (f x).natAbs)^6 ≤ ((if x % 2 = 1 then 6 else 1) * x.natAbs)^6 ∨
    ∃ p : ℕ, 2 ≤ p ∧ x+1 = 2*(p : ℤ) ∧
      (2 * (f x).natAbs)^6 * (p-1) ≤ ((if x % 2 = 1 then 6 else 1) * x.natAbs)^6 * p := by
  by_cases odd : x % 2 = 1
  · rw [if_pos odd, f_odd odd]
    by_cases small : x ≤ 0
    · exact Or.inl (Nat.pow_le_pow_left (by omega) _)
    obtain ⟨a, ha⟩ : ∃ a : ℕ, x = 2*(a : ℤ)+3 := ⟨x.natAbs/2-1,by omega⟩
    refine Or.inr ⟨a+2,by omega,by omega,?_⟩
    rw [show (3*x+1).natAbs = 3*(2*a+3)+1 by omega, show x.natAbs = 2*a+3 by omega]
    exact sixth a
  · rw [if_neg odd, f_even (x:=x) (by omega)]
    exact Or.inl (Nat.pow_le_pow_left (by omega) _)

lemma advance (a b x y c d u v m : ℕ)
    (ih : (a*x)^6 * c ≤ b^6 * d) (h : y^6 * u ≤ (m*x)^6 * v) :
    (a*y)^6 * (u*c) ≤ (b*m)^6 * (v*d) := by
  calc
    _ = a^6 * (y^6*u) * c := by ring
    _ ≤ a^6 * ((m*x)^6*v) * c := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h)
    _ = (a*x)^6*c*(m^6*v) := by ring
    _ ≤ b^6*d*(m^6*v) := Nat.mul_le_mul_right _ ih
    _ = _ := by ring

lemma accumulate (n : ℤ) (inj : Function.Injective fun k : ℕ => f^[k] n) (k : ℕ) :
    ∃ S : Finset ℕ, S.card ≤ k ∧ (∀ p ∈ S, 2 ≤ p) ∧
      (∀ p ∈ S, ∃ i < k, f^[i] n + 1 = 2*(p : ℤ)) ∧
      (2^k * (f^[k] n).natAbs)^6 * (∏ p ∈ S, (p-1)) ≤
        (6^((range k).filter (fun i => f^[i] n % 2 = 1)).card * n.natAbs)^6 * ∏ p ∈ S, p := by
  induction k with
  | zero => exact ⟨∅,by simp⟩
  | succ k ih =>
    obtain ⟨S,hs,lb,old,bound⟩ := ih
    let x := f^[k] n
    have hx : x ≠ 1 := by
      intro h
      have e : f^[3+k] n = f^[k] n := by
        rw [Function.iterate_add_apply, show f^[k] n = 1 from h]
        decide
      have := inj e
      omega
    let m : ℕ := if x % 2 = 1 then 6 else 1
    let a := 6^((range k).filter (fun i => f^[i] n % 2 = 1)).card
    have next : (6:ℕ)^((range (k+1)).filter (fun i => f^[i] n % 2 = 1)).card * n.natAbs =
        a * n.natAbs * m := by
      rw [range_add_one, filter_insert]
      dsimp [a,m,x]
      split
      · rw [card_insert_of_notMem (by simp),pow_succ]
        ring
      · simp
    rw [next, Function.iterate_succ_apply', pow_succ 2, mul_assoc]
    have prev (p : ℕ) (hp : p ∈ S) : ∃ i < k+1, f^[i] n + 1 = 2*(p : ℤ) := by
      obtain ⟨i,hi,eq⟩ := old p hp
      exact ⟨i,by omega,eq⟩
    rcases step x hx with easy | ⟨p,hp,e,hard⟩
    · refine ⟨S,by omega,lb,prev,?_⟩
      simpa only [one_mul,mul_one] using
        advance _ _ _ (2*(f x).natAbs) _ _ 1 1 m bound (by simpa only [mul_one] using easy)
    · have fresh : p ∉ S := by
        intro mem
        obtain ⟨i,hi,eq⟩ := old p mem
        have : i = k := inj (show f^[i] n = x by omega)
        omega
      refine ⟨insert p S,by rw [card_insert_of_notMem fresh]; omega,?_,?_,?_⟩
      · intro q hq
        rcases mem_insert.mp hq with rfl | h
        · exact hp
        · exact lb q h
      · intro q hq
        rcases mem_insert.mp hq with rfl | h
        · exact ⟨k,by omega,e⟩
        · exact prev q h
      · rw [prod_insert fresh,prod_insert fresh]
        exact advance _ _ _ _ _ _ _ _ m bound hard

lemma light (n : ℤ) (inj : Function.Injective fun k : ℕ => f^[k] n) (k : ℕ)
    (h : 6^((range k).filter (fun i => f^[i] n % 2 = 1)).card ≤ (2:ℕ)^k) :
    (f^[k] n).natAbs^6 ≤ n.natAbs^6 * (k+1) := by
  obtain ⟨S,hs,lb,_,ineq⟩ := accumulate n inj k
  let d := ∏ p ∈ S, (p-1)
  have pd : 0 < d := prod_pos fun p hp => by have := lb p hp; omega
  have ps := prod_le_card_succ_mul S lb
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (2^k)^6*d by positivity)
  calc
    _ = (2^k * (f^[k] n).natAbs)^6 * d := by ring
    _ ≤ _ := ineq
    _ ≤ (2^k * n.natAbs)^6 * ((S.card+1)*d) :=
      Nat.mul_le_mul (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ h) _) ps
    _ ≤ (2^k * n.natAbs)^6 * ((k+1)*d) := by gcongr
    _ = _ := by ring

lemma sparse (n : ℤ) (inj : Function.Injective fun k : ℕ => f^[k] n) (N : ℕ) :
    ((range N).filter (fun k =>
      (6:ℕ)^((range k).filter (fun i => f^[i] n % 2 = 1)).card ≤ 2^k)).card^6 ≤
      (3*n.natAbs)^6 * N := by
  let S := (range N).filter (fun k =>
    (6:ℕ)^((range k).filter (fun i => f^[i] n % 2 = 1)).card ≤ 2^k)
  change S.card^6 ≤ _
  rcases S.eq_empty_or_nonempty with emp | ne
  · simp [emp]
  obtain ⟨k,hk,hmax⟩ := S.exists_max_image (fun i => (f^[i] n).natAbs) ne
  let b := (f^[k] n).natAbs
  have pos : 0 < b := by
    by_contra! h
    have eq : f^[k] n = 0 := by unfold b at h; omega
    have bad : k+1 = k := inj (by
      show f^[k+1] n = f^[k] n
      rw [Function.iterate_succ_apply',eq]
      decide)
    omega
  have sub : S.image (fun i => f^[i] n) ⊆ Icc (-(b : ℤ)) (b : ℤ) := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    have : (f^[i] n).natAbs ≤ b := hmax i hi
    rw [mem_Icc]
    omega
  have cnt := card_le_card sub
  rw [card_image_of_injective _ inj,Int.card_Icc] at cnt
  have card : S.card ≤ 3*b := by omega
  obtain ⟨kn,small⟩ := mem_filter.mp hk
  have le : k+1 ≤ N := mem_range.mp kn
  calc
    _ ≤ (3*b)^6 := Nat.pow_le_pow_left card _
    _ = 3^6 * b^6 := mul_pow _ _ _
    _ ≤ 3^6 * (n.natAbs^6 * N) :=
      Nat.mul_le_mul_left _ ((light n inj k small).trans (Nat.mul_le_mul_left _ le))
    _ = _ := by ring

lemma visits (n : ℤ) (h : ¬ Function.Injective fun i : ℕ => f^[i] n) :
    ∃ B : ℕ, ∀ N : ℕ, ∃ k : ℕ, N ≤ k ∧ (f^[k] n).natAbs ≤ B := by
  have pair : ∃ i j : ℕ, i < j ∧ f^[i] n = f^[j] n := by
    by_contra! no
    apply h
    intro i j eq
    rcases lt_trichotomy i j with lt | e | gt
    · exact (no i j lt eq).elim
    · exact e
    · exact (no j i gt eq.symm).elim
  obtain ⟨i,j,lt,e⟩ := pair
  have periodic : Function.IsPeriodicPt f (j-i) (f^[i] n) := by
    change f^[j-i] (f^[i] n) = _
    rw [← Function.iterate_add_apply, Nat.sub_add_cancel lt.le,← e]
  refine ⟨(f^[i] n).natAbs,fun N => ⟨N*(j-i)+i,?_,?_⟩⟩
  · exact (Nat.le_mul_of_pos_right N (by omega : 0 < j-i)).trans (Nat.le_add_right _ _)
  · rw [Function.iterate_add_apply, show f^[N*(j-i)] (f^[i] n) = f^[i] n from periodic.const_mul N]

/-- Positive starts. The number of prefixes with non-expanding linear
part should exceed every constant multiple of the sixth-root bound. -/
def H1 : Prop := ∀ n : ℤ, n % 16 = 3 → 0 < n → ∀ C : ℕ, ∃ N : ℕ,
    C * N < ((range N).filter (fun k =>
      (6:ℕ)^((range k).filter (fun i => f^[i] n % 2 = 1)).card ≤ 2^k)).card^6

/-- The same parity-count test on negative starts. -/
def H2 : Prop := ∀ n : ℤ, n % 16 = 3 → n < 0 → ∀ C : ℕ, ∃ N : ℕ,
    C * N < ((range N).filter (fun k =>
      (6:ℕ)^((range k).filter (fun i => f^[i] n % 2 = 1)).card ≤ 2^k)).card^6

theorem main : H1 → H2 → OMA.R_oeis_a383131_R1_H1_R1.H2 := by
  intro hp hn n h
  apply visits
  intro inj
  rcases lt_or_gt_of_ne (by omega : n ≠ 0) with neg | pos
  · obtain ⟨N,hN⟩ := hn n h neg ((3*n.natAbs)^6)
    exact hN.not_ge (sparse n inj N)
  · obtain ⟨N,hN⟩ := hp n h pos ((3*n.natAbs)^6)
    exact hN.not_ge (sparse n inj N)

end OMA.R_oeis_a383131_R1_H1_R1_H2_R1
