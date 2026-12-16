import OMAReductions.R_oeis_a268343_R1
import Mathlib
-- Reduction oeis-a268343.R1.H2.R1 of step oeis-a268343.R1.H2
-- Credit: @Falcury

/-!
For the first N primes, define a sign for each successive gap comparison.
The sum of products of signs two positions apart differs from N minus
four times the number of hermits by at most 8 plus four times the tie count.
Consequently the proposed density is equivalent to lag-two cancellation,
using the existing sieve theorem on equal consecutive gaps.
-/

namespace OMA.R_oeis_a268343_R1_H2_R1
namespace Hermit
open OMA.S_oeis_a268343 Finset Filter

lemma five (a b c d e : ℕ) (pa : a.Prime) (pb : b.Prime) (pc : c.Prime)
    (pd : d.Prime) (pe : e.Prime) (hab : a < b) (hbc : b < c)
    (hcd : c < d) (hde : d < e)
    (cover : ∀ q : ℕ, q.Prime → q ≤ a ∨ q = b ∨ q = c ∨ q = d ∨ e ≤ q) :
    IsHermit c ↔ b-a < c-b ∧ e-d < d-c := by
  constructor
  · intro h
    constructor
    · by_contra! hle
      refine h.2 b ⟨pc,pb,by omega,?_⟩
      intro q hq hne
      simp only [abs_eq_max_neg]
      rcases cover q hq with h|h|h|h|h <;> omega
    · by_contra! hle
      refine h.2 d ⟨pc,pd,by omega,?_⟩
      intro q hq hne
      simp only [abs_eq_max_neg]
      rcases cover q hq with h|h|h|h|h <;> omega
  · rintro ⟨hl,hr⟩
    refine ⟨pc,?_⟩
    rintro q ⟨_,hq,hne,hmin⟩
    rcases cover q hq with h|h|h|h|h
    · have := hmin b pb (by omega)
      simp only [abs_eq_max_neg] at this
      omega
    · have := hmin a pa (by omega)
      simp only [abs_eq_max_neg] at this
      omega
    · omega
    · have := hmin e pe (by omega)
      simp only [abs_eq_max_neg] at this
      omega
    · have := hmin d pd (by omega)
      simp only [abs_eq_max_neg] at this
      omega

lemma pattern (n : ℕ) :
    let p := Nat.nth Nat.Prime
    let g := fun i => p (i+1) - p i
    IsHermit (p (n+2)) ↔ g n < g (n+1) ∧ g (n+3) < g (n+2) := by
  intro p g
  have hp : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  refine five (p n) (p (n+1)) (p (n+2)) (p (n+3)) (p (n+4))
    (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) (Nat.prime_nth_prime _)
    (Nat.prime_nth_prime _) (Nat.prime_nth_prime _) (hp (by omega))
    (hp (by omega)) (hp (by omega)) (hp (by omega)) ?_
  intro q hq
  obtain ⟨i,rfl⟩ : ∃ i, p i = q := ⟨_,Nat.nth_count hq⟩
  rcases (show i ≤ n ∨ i=n+1 ∨ i=n+2 ∨ i=n+3 ∨ n+4 ≤ i by omega) with hi|hi|hi|hi|hi
  · exact Or.inl (hp.monotone hi)
  · exact Or.inr (Or.inl (congrArg p hi))
  · exact Or.inr (Or.inr (Or.inl (congrArg p hi)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (congrArg p hi))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (hp.monotone hi))))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/b5d040f81ee93e95455fbdb44414df0f69c7784e/proofs/oeis-a351124.lean#L301-L305 (via LTS Wiki)
lemma nth_bound_iff {i x : ℕ} : Nat.nth Nat.Prime i ≤ x ↔ i < Nat.primeCounting x := by
  have h : Nat.count Nat.Prime (x + 1) ≤ i ↔ x + 1 ≤ Nat.nth Nat.Prime i :=
    Nat.count_le_iff_le_nth (p := Nat.Prime) Nat.infinite_setOfPred_prime
  change Nat.nth Nat.Prime i ≤ x ↔ i < Nat.count Nat.Prime (x + 1)
  omega

lemma not_first (i : ℕ) (h : IsHermit (Nat.nth Nat.Prime i)) : 2 ≤ i := by
  by_contra! hlt
  interval_cases i
  · rw [Nat.nth_prime_zero_eq_two] at h
    refine h.2 3 ⟨Nat.prime_two,Nat.prime_three,by decide,?_⟩
    intro q _ hn
    simp only [abs_eq_max_neg]
    omega
  · rw [Nat.nth_prime_one_eq_three] at h
    refine h.2 2 ⟨Nat.prime_three,Nat.prime_two,by decide,?_⟩
    intro q _ hn
    simp only [abs_eq_max_neg]
    omega

lemma counting (x : ℕ) :
    let p := Nat.nth Nat.Prime
    let g := fun i => p (i+1) - p i
    hermitCount x = ((range (Nat.primeCounting x - 2)).filter
      (fun i => g i < g (i+1) ∧ g (i+3) < g (i+2))).card := by
  intro p g
  let S := (range (Nat.primeCounting x - 2)).filter
      (fun i => g i < g (i+1) ∧ g (i+3) < g (i+2))
  have he : {q : ℕ | q ≤ x ∧ IsHermit q} = (fun i => p (i+2)) '' (S : Set ℕ) := by
    ext q
    constructor
    · rintro ⟨hqx,hq⟩
      obtain ⟨i,rfl⟩ : ∃ i, p i = q := ⟨_,Nat.nth_count hq.1⟩
      have hi := not_first i hq
      obtain ⟨j,rfl⟩ : ∃ j, i = j+2 := ⟨i-2, by omega⟩
      refine ⟨j,mem_filter.mpr ⟨mem_range.mpr ?_,(pattern j).mp hq⟩,rfl⟩
      have := nth_bound_iff.mp hqx
      omega
    · rintro ⟨i,hi,rfl⟩
      obtain ⟨hl,hh⟩ := mem_filter.mp hi
      have := mem_range.mp hl
      exact ⟨nth_bound_iff.mpr (by omega),(pattern i).mpr hh⟩
  have hm : StrictMono p := Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have hj : Function.Injective (fun i => p (i+2)) := fun i j heq =>
    Nat.add_right_cancel (hm.injective heq)
  unfold hermitCount
  rw [he,Set.ncard_image_of_injective _ hj,Set.ncard_coe_finset]

/-- Ties are encoded by −1, so a rise followed two places later by
    a tie needs one explicit correction. -/
theorem identity (g : ℕ → ℕ) (n : ℕ) :
    let a := fun i => if g i < g (i+1) then (1:ℤ) else -1
    let H := fun i => g i < g (i+1) ∧ g (i+3) < g (i+2)
    let E := fun i => g i < g (i+1) ∧ g (i+3) = g (i+2)
    4 * (↑((range n).filter H).card : ℤ) - n + ∑ i ∈ range n, a i * a (i+2) =
      a 0 + a 1 - a n - a (n+1) - 4 * ↑((range n).filter E).card := by
  intro a H E
  have step (i : ℕ) : 4 * (if H i then (1:ℤ) else 0) - 1 + a i * a (i+2) =
      a i - a (i+2) - 4 * (if E i then 1 else 0) := by
    dsimp only [H,E,a]
    rw [show i+2+1 = i+3 by omega]
    split_ifs <;> norm_num <;> omega
  rw [← sum_boole, ← sum_boole]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ,sum_range_succ,sum_range_succ]
    push_cast
    rw [show n+1+1 = n+2 by omega]
    have := step n
    omega

lemma discrepancy (x : ℕ) (hx : 2 ≤ Nat.primeCounting x) :
    let p := Nat.nth Nat.Prime
    let g := fun i => p (i+1) - p i
    let a := fun i => if g i < g (i+1) then (1:ℤ) else -1
    let N := Nat.primeCounting x
    |4 * (hermitCount x : ℤ) - N + ∑ i ∈ range N, a i * a (i+2)| ≤
      8 + 4 * (↑((range N).filter (fun i => g i = g (i+1))).card : ℤ) := by
  intro p g a N
  let n := N - 2
  have hn : n+2=N := Nat.sub_add_cancel hx
  let H := fun i => g i < g (i+1) ∧ g (i+3) < g (i+2)
  let E := fun i => g i < g (i+1) ∧ g (i+3) = g (i+2)
  let B := fun i => g i = g (i+1)
  have he : ((range n).filter E).card ≤ ((range N).filter B).card := by
    refine card_le_card_of_injOn (fun i => i+2) ?_ ?_
    · intro i hi
      obtain ⟨hl,_,h⟩ := mem_filter.mp hi
      have := mem_range.mp hl
      exact mem_filter.mpr ⟨mem_range.mpr (show i + 2 < N by omega),h.symm⟩
    · exact fun _ _ _ _ h => Nat.add_right_cancel h
  have hc : hermitCount x = ((range n).filter H).card := counting x
  have h := identity g n
  change 4*(↑((range n).filter H).card : ℤ) - n + ∑ i ∈ range n, a i * a (i+2) =
    a 0 + a 1 - a n - a (n+1) - 4*↑((range n).filter E).card at h
  have ha (i : ℕ) : -1 ≤ a i ∧ a i ≤ 1 := by unfold a; split <;> omega
  have hp (i : ℕ) : -1 ≤ a i * a (i+2) ∧ a i * a (i+2) ≤ 1 := by
    unfold a
    split_ifs <;> norm_num
  have ht : ∑ i ∈ range N, a i*a (i+2) =
      (∑ i ∈ range n, a i*a (i+2)) + a n*a (n+2) + a (n+1)*a (n+1+2) := by
    rw [← hn,sum_range_succ,sum_range_succ]
  change |4 * (hermitCount x : ℤ) - N + ∑ i ∈ range N, a i * a (i+2)| ≤
    8 + 4 * (↑((range N).filter B).card : ℤ)
  rw [hc,ht,abs_le]
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha n
  have h3 := ha (n+1)
  have h4 := hp n
  have h5 := hp (n+1)
  omega

/-- The factor 1/2 is a deterministic upper bound, even with ties. -/
theorem twice_le (x : ℕ) : 2 * hermitCount x ≤ Nat.primeCounting x := by
  let p := Nat.nth Nat.Prime
  let g := fun i => p (i+1) - p i
  let a := fun i => if g i < g (i+1) then (1:ℤ) else -1
  let n := Nat.primeCounting x - 2
  rw [counting]
  by_cases hn : Nat.primeCounting x < 2
  · simp [Nat.sub_eq_zero_of_le hn.le]
  have h := identity g n
  let H := fun i => g i < g (i+1) ∧ g (i+3) < g (i+2)
  let E := fun i => g i < g (i+1) ∧ g (i+3) = g (i+2)
  change 4*(↑((range n).filter H).card : ℤ) - n + ∑ i ∈ range n, a i * a (i+2) =
    a 0 + a 1 - a n - a (n+1) - 4*↑((range n).filter E).card at h
  have hlow : -(n:ℤ) ≤ ∑ i ∈ range n, a i * a (i+2) := calc
    _ = ∑ _i ∈ range n, (-1:ℤ) := by simp
    _ ≤ _ := sum_le_sum fun i _ => by unfold a; split_ifs <;> norm_num
  have ha (i : ℕ) : -1 ≤ a i ∧ a i ≤ 1 := by unfold a; split <;> omega
  have h0 := ha 0
  have h1 := ha 1
  have h2 := ha n
  have h3 := ha (n+1)
  change 2 * ((range n).filter H).card ≤ Nat.primeCounting x
  omega

lemma along_primes (f : ℕ → ℝ) :
    Tendsto (fun x => f (Nat.primeCounting x)) atTop (nhds 0) ↔
      Tendsto f atTop (nhds 0) := by
  refine ⟨fun h => ?_, fun h => h.comp Nat.tendsto_primeCounting⟩
  have hp : Tendsto (Nat.nth Nat.Prime) atTop atTop :=
    (Nat.nth_strictMono Nat.infinite_setOfPred_prime).tendsto_atTop
  have ht := h.comp hp
  have eq (n : ℕ) : Nat.primeCounting (Nat.nth Nat.Prime n) = n+1 := by
    exact (Nat.count_succ_eq_succ_count (Nat.prime_nth_prime n)).trans
      (congrArg (· + 1) (Nat.primeCounting'_nth_eq n))
  simp only [Function.comp_def,eq] at ht
  exact (tendsto_add_atTop_iff_nat 1).mp ht

lemma transfer (C : ℕ → ℤ) (B : ℕ → ℕ)
    (bound : ∀ x, 2 ≤ Nat.primeCounting x →
      |4 * (hermitCount x : ℤ) - Nat.primeCounting x + C (Nat.primeCounting x)| ≤
        8 + 4 * (B (Nat.primeCounting x) : ℤ))
    (ties : Tendsto (fun n => (B n : ℝ) / n) atTop (nhds 0)) :
    Tendsto (fun x => (hermitCount x : ℝ) / Nat.primeCounting x) atTop (nhds (1/4)) ↔
      Tendsto (fun n => (C n : ℝ) / n) atTop (nhds 0) := by
  let u := fun x => (hermitCount x : ℝ) / Nat.primeCounting x
  let v := fun n => (C n : ℝ) / n
  have hzero : Tendsto (fun n : ℕ => 8 / (n:ℝ) + 4 * ((B n : ℝ) / n)) atTop (nhds 0) := by
    have hi : Tendsto (fun n : ℕ => (n:ℝ)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa only [div_eq_mul_inv, mul_zero,add_zero] using (hi.const_mul 8).add (ties.const_mul 4)
  have he : Tendsto (fun x => 4*u x - 1 + v (Nat.primeCounting x)) atTop (nhds 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    simp only [sub_zero, Real.norm_eq_abs]
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (hzero.comp Nat.tendsto_primeCounting) (Eventually.of_forall fun _ => abs_nonneg _) ?_
    filter_upwards [Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 2)] with x hx
    let N := Nat.primeCounting x
    have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
    have h : |4*(hermitCount x : ℝ) - N + C N| ≤ 8 + 4*(B N : ℝ) := by
      exact_mod_cast bound x hx
    change |4*((hermitCount x : ℝ)/N) - 1 + (C N : ℝ)/N| ≤ 8/(N:ℝ) + 4*((B N : ℝ)/N)
    rw [show 4*((hermitCount x : ℝ)/N) - 1 + (C N : ℝ)/N =
        (4*(hermitCount x : ℝ) - N + C N)/N by field_simp,
      abs_div, abs_of_pos hn]
    exact (div_le_div_of_nonneg_right h hn.le).trans (le_of_eq (by ring))
  change Tendsto u atTop (nhds (1/4)) ↔ Tendsto v atTop (nhds 0)
  rw [← along_primes v]
  constructor
  · intro hu
    have ht := he.sub ((hu.const_mul 4).sub_const 1)
    norm_num at ht
    exact ht
  · intro hv
    have ht := ((he.sub hv).add_const 1).div_const 4
    norm_num at ht
    refine ht.congr' (Eventually.of_forall fun x => ?_)
    ring

lemma integer_core (h : Tendsto (fun x => (hermitCount x : ℝ) / Nat.primeCounting x)
    atTop (nhds (1/4))) :
    ∀ k : ℕ, ∃ M : ℕ, ∀ x ≥ M,
      ((k : ℤ)+1)*|4*(hermitCount x : ℤ)-1*(Nat.primeCounting x : ℤ)| <
        4*(Nat.primeCounting x : ℤ) := by
  intro k
  rw [← eventually_atTop]
  have hk : (0:ℝ) < k+1 := by positivity
  filter_upwards [h.eventually (Metric.ball_mem_nhds _ (one_div_pos.mpr hk)),
    Nat.tendsto_primeCounting.eventually (eventually_ge_atTop 1)] with x hx hx'
  rw [Real.dist_eq] at hx
  let N := Nat.primeCounting x
  have hn : (0:ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  change |(hermitCount x : ℝ)/N - 1/4| < 1 / ((k:ℝ)+1) at hx
  rw [show (hermitCount x : ℝ)/N - 1/4 = (4*(hermitCount x : ℝ)-N)/(4*N)
    by field_simp, abs_div, abs_of_pos (by positivity : 0 < 4*(N:ℝ)),
    div_lt_div_iff₀ (by positivity) hk,one_mul,mul_comm] at hx
  rw [one_mul]
  exact_mod_cast hx

end Hermit
open Filter Finset

/-- This density-zero estimate is already proved by @carterleffen in
    proofs/Erdos218.erdos_218.variants.ge.R1.H2.lean by a three-dimensional
    sieve. Here the prime gap and the density are written out explicitly. -/
def H1 : Prop :=
  let p := Nat.nth Nat.Prime
  let g := fun i => p (i+1) - p i
  Tendsto (fun n : ℕ =>
    (((range n).filter (fun i => g i = g (i+1))).card : ℝ) / n) atTop (nhds 0)

/-- Lag-two cancellation for the signs of successive gap changes. -/
def H2 : Prop :=
  let p := Nat.nth Nat.Prime
  let g := fun i => p (i+1) - p i
  let a := fun i => if g i < g (i+1) then (1:ℤ) else -1
  Tendsto (fun n : ℕ => ((∑ i ∈ range n, a i * a (i+2) : ℤ) : ℝ) / n) atTop (nhds 0)

theorem main : H1 → H2 → OMA.R_oeis_a268343_R1.H2 := by
  intro ties hcorr
  let p := Nat.nth Nat.Prime
  let g := fun i => p (i+1) - p i
  let a := fun i => if g i < g (i+1) then (1:ℤ) else -1
  let C := fun n => ∑ i ∈ range n, a i * a (i+2)
  let B := fun n => ((range n).filter (fun i => g i = g (i+1))).card
  exact Hermit.integer_core ((Hermit.transfer C B Hermit.discrepancy ties).mpr hcorr)

end OMA.R_oeis_a268343_R1_H2_R1
