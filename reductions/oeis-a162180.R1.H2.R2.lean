import OMAReductions.R_oeis_a162180_R1
import Mathlib

-- Credit: @Falcury
/-!
# The two ways to escape a bounded divisor excursion

Write the orbit as alternating troughs and peaks. A segment with troughs
at most B and peaks at most P must return within B·lcm(1,...,P) pairs
of moves. We sample only the troughs. Equal states cancel backwards
because the previous divisor is uniquely prescribed among divisors at
most P. This uses the reverse-cancellation idea of @pRizz (desk note
1822382), here on a finite prefix with separate bounds and no tail assumption.

Any peak above B² between two such troughs must be prime. Dividing the two
successive moduli by the peak gives consecutive numbers, each its adjacent
trough times a factor having no nontrivial divisor below the peak.

H1 bounds the troughs before the next return. H2 asks for each trough
cutoff for a finite window without such isolated prime peaks above the
window's cutoff. Both conditions are necessary too, by taking the cutoffs
larger than every divisor up to a known return.
-/
namespace OMA.R_oeis_a162180_R1_H2_R2

open OMA.S_oeis_a162180 Finset

variable {m a : ℕ → ℕ}

lemma small_factors {M d p : ℕ} (h : AdjacentDivisors M d p)
    (sq : d^2 < p) (pos : 0 < d) :
    Nat.Prime p ∧ ∃ k, M = p * (d*k) ∧ ∀ z, z ∣ k → 1 < z → p ≤ z := by
  have sm : ∀ z, z ∣ M → z < p → z ≤ d := by
    intro z hz hzp
    by_contra! hdz
    exact h.2.2.2 ⟨z,hz,hdz,hzp⟩
  have pp : Nat.Prime p := by
    by_contra no
    obtain ⟨z,hz,h2,hlt⟩ := (Nat.not_prime_iff_exists_dvd_lt (show 2 ≤ p by
      have := h.2.2.1
      omega)).mp no
    obtain ⟨u,hu⟩ := hz
    have hu0 : 0 < u := Nat.pos_of_ne_zero (by intro e; rw [e,mul_zero] at hu; omega)
    have hup : u < p := by nlinarith
    have hz' := sm z (dvd_trans (show z ∣ p from ⟨u,hu⟩) h.2.1) hlt
    have hu' := sm u (dvd_trans (show u ∣ p by rw [hu]; exact dvd_mul_left _ _) h.2.1) hup
    nlinarith [Nat.mul_le_mul hz' hu']
  obtain ⟨u,hu⟩ := h.2.1
  have cop : Nat.Coprime d p := (pp.coprime_iff_not_dvd.mpr
    (fun dv => (not_le_of_gt h.2.2.1) (Nat.le_of_dvd pos dv))).symm
  have du := cop.dvd_of_dvd_mul_left (show d ∣ p*u from hu ▸ h.1)
  obtain ⟨k,hk⟩ := du
  rw [hk] at hu
  refine ⟨pp,k,hu,?_⟩
  intro z hz large
  by_contra! lt
  have dz : d*z ∣ M := by
    rw [hu]
    exact dvd_mul_of_dvd_right (mul_dvd_mul_left d hz) p
  have le := sm z (dvd_trans (dvd_mul_left _ _) dz) lt
  have := sm (d*z) dz (by nlinarith)
  nlinarith

lemma cancel_one {i j L : ℕ}
    (hi : DivisorStep i (m (i+1)) (a i) (a (i+1)))
    (hj : DivisorStep j (m (j+1)) (a j) (a (j+1)))
    (par : i%2 = j%2) (same : a (i+1) = a (j+1))
    (cong : m (i+1) ≡ m (j+1) [MOD L])
    (di : a i ∣ L) (dj : a j ∣ L) : a i = a j := by
  rw [DivisorStep, par, same] at hi
  rw [DivisorStep] at hj
  split at hi <;> rename_i hh
  · rw [if_pos hh] at hj
    rcases lt_trichotomy (a i) (a j) with lt|eq|gt
    · exact (hi.2.2.2 ⟨_,(cong.dvd_iff dj).mpr hj.1,lt,hj.2.2.1⟩).elim
    · exact eq
    · exact (hj.2.2.2 ⟨_,(cong.dvd_iff di).mp hi.1,gt,hi.2.2.1⟩).elim
  · rw [if_neg hh] at hj
    rcases lt_trichotomy (a i) (a j) with lt|eq|gt
    · exact (hj.2.2.2 ⟨_,(cong.dvd_iff di).mp hi.2.1,hi.2.2.1,lt⟩).elim
    · exact eq
    · exact (hi.2.2.2 ⟨_,(cong.dvd_iff dj).mpr hj.2.1,hj.2.2.1,gt⟩).elim

lemma slide {n R L : ℕ}
    (tr : ∀ i, m (i+1) = m i + a i ∧ DivisorStep i (m (i+1)) (a i) (a (i+1)))
    (dv : ∀ i, n ≤ i → i < R → a i ∣ L)
    (an : a n = 1) (k j : ℕ) (lt : n+k < j) (endj : j ≤ R)
    (par : (n+k)%2 = j%2) (same : a (n+k) = a j)
    (cong : m (n+k) ≡ m j [MOD L]) : ∃ t, n < t ∧ t ≤ R ∧ a t = 1 := by
  induction k generalizing j with
  | zero => exact ⟨j,lt,endj,same.symm.trans an⟩
  | succ k ih =>
    cases j with
    | zero => omega
    | succ j =>
      have eq := cancel_one (tr (n+k)).2 (tr j).2 (by omega) same cong
        (dv _ (by omega) (by omega)) (dv _ (by omega) (by omega))
      change m (n+k+1) ≡ m (j+1) [MOD L] at cong
      rw [(tr (n+k)).1, (tr j).1, eq] at cong
      exact ih j (by omega) (by omega) (by omega) eq
        (Nat.ModEq.add_right_cancel' _ cong)

lemma bounded_return {n B L : ℕ}
    (tr : ∀ i, m (i+1) = m i + a i ∧ DivisorStep i (m (i+1)) (a i) (a (i+1)))
    (pos : 0 < L)
    (dv : ∀ i, n ≤ i → i < n+2*(B*L) → a i ∣ L)
    (lo : ∀ i, i ≤ B*L → 0 < a (n+2*i) ∧ a (n+2*i) ≤ B)
    (an : a n = 1) : ∃ t, n < t ∧ t ≤ n+2*(B*L) ∧ a t = 1 := by
  let F : Fin (B*L+1) → Fin B × Fin L := fun i =>
    (⟨a (n+2*i.val)-1, by have := lo i.val (by omega); omega⟩,
     ⟨m (n+2*i.val)%L, Nat.mod_lt _ pos⟩)
  obtain ⟨x,y,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by simp)
  have aux (i j : Fin (B*L+1)) (lt : i < j) (he : F i = F j) :
      ∃ t, n < t ∧ t ≤ n+2*(B*L) ∧ a t = 1 := by
    have fst := congrArg (fun z => z.1.val) he
    change a (n+2*i.val)-1 = a (n+2*j.val)-1 at fst
    have hi := lo i.val (by omega)
    have hj := lo j.val (by omega)
    have snd := congrArg (fun z => z.2.val) he
    exact slide tr dv an (2*i.val) (n+2*j.val) (by omega) (by omega)
      (by omega) (by omega) snd
  rcases ne.lt_or_gt with lt|gt
  · exact aux x y lt eq
  · exact aux y x gt eq.symm

/-- Bounded troughs in the block beginning at n. -/
def H1 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i, m (i+1) = m i + a i ∧ DivisorStep i (m (i+1)) (a i) (a (i+1))) →
    ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime →
    ∃ B : ℕ, 1 ≤ B ∧ ∀ i : ℕ, (∀ j, n < j → j ≤ n+2*i → a j ≠ 1) →
      a (n+2*i) ≤ B

/-- A finite obstruction test at each trough cutoff. At a trough d look for
a prime p separating consecutive quotients d*k and f*l with k,l p-rough.
Only m and a at the current trough enter the arithmetic test. -/
def H2 : Prop :=
  ∀ m a : ℕ → ℕ, (m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i, m (i+1) = m i + a i ∧ DivisorStep i (m (i+1)) (a i) (a (i+1))) →
    ∀ n : ℕ, a n = 1 → Even (m n) → ¬ (m n + 1).Prime →
    ∀ B : ℕ, 1 ≤ B →
    ∃ P : ℕ, B^2 ≤ P ∧
      ∀ i < B * (Icc 1 P).lcm id, (∀ j, n < j → j ≤ n+2*i → a j ≠ 1) →
      let d := a (n+2*i)
      d ≤ B →
      ∀ p f k l : ℕ, Nat.Prime p → 0 < f → f ≤ B →
        m (n+2*i) + d = p * (d*k) → d*k + 1 = f*l →
        (∀ z, z ∣ k → 1 < z → p ≤ z) → (∀ z, z ∣ l → 1 < z → p ≤ z) →
        p ≤ P

lemma pos_at (tr : m 0 = 1 ∧ a 0 = 1 ∧
    ∀ i, m (i+1) = m i + a i ∧ DivisorStep i (m (i+1)) (a i) (a (i+1)))
    (i : ℕ) : 0 < m i ∧ 0 < a i := by
  induction i with
  | zero => rw [tr.1,tr.2.1]; decide
  | succ i ih =>
    obtain ⟨step,h⟩ := tr.2.2 i
    have pos : 0 < m (i+1) := by omega
    refine ⟨pos,?_⟩
    unfold DivisorStep at h
    split at h
    · exact lt_of_le_of_lt (Nat.zero_le _) h.2.2.1
    · exact Nat.pos_of_dvd_of_pos h.1 pos

theorem main : H1 → H2 → OMA.R_oeis_a162180_R1.H2 := by
  intro trough test m a tr n an ev comp
  obtain ⟨B,hB,low⟩ := trough m a tr n an ev comp
  obtain ⟨P,hP,avoid⟩ := test m a tr n an ev comp B hB
  let L := (Icc 1 P).lcm id
  have pos : 0 < L := Nat.pos_of_ne_zero (lcm_ne_zero_iff.mpr (by
    intro x hx
    exact Nat.ne_of_gt (mem_Icc.mp hx).1))
  have par : n%2 = 0 := by
    by_contra hn
    have h := (tr.2.2 n).2
    rw [DivisorStep,if_neg hn,an] at h
    have := (pos_at tr (n+1)).2
    have := h.2.2.1
    omega
  by_contra! no
  have small (i : ℕ) : a (n+2*i) ≤ B := low i (fun j lt _ => no j lt)
  have BP : B ≤ P := by nlinarith
  have peak (i : ℕ) (hi : i < B*L) : a (n+2*i+1) ≤ P := by
    let j := n+2*i
    have up := (tr.2.2 j).2
    have dn := (tr.2.2 (j+1)).2
    rw [DivisorStep, if_pos (show j%2 = 0 by unfold j; omega)] at up
    rw [DivisorStep, if_neg (show (j+1)%2 ≠ 0 by unfold j; omega)] at dn
    have bd : a j ≤ B := small i
    have bf : a (j+1+1) ≤ B := by
      rw [show j+1+1 = n+2*(i+1) by unfold j; omega]
      exact small _
    by_contra! big
    change P < a (j+1) at big
    obtain ⟨pp,k,hk,rk⟩ := small_factors up (lt_of_le_of_lt
      ((Nat.pow_le_pow_left bd 2).trans hP) big) (pos_at tr j).2
    obtain ⟨_,l,hl,rl⟩ := small_factors dn (lt_of_le_of_lt
      ((Nat.pow_le_pow_left bf 2).trans hP) big) (pos_at tr _).2
    have consecutive : a j*k+1 = a (j+1+1)*l := by
      apply Nat.eq_of_mul_eq_mul_left pp.pos
      rw [mul_add,mul_one,← hk,← hl,(tr.2.2 (j+1)).1]
    exact (not_le_of_gt big) (avoid i hi (fun t lt _ => no t lt) bd _ _ _ _ pp
      (pos_at tr _).2 bf ((tr.2.2 j).1.symm.trans hk) consecutive rk rl)
  have dv (t : ℕ) (ht : n ≤ t) (ht' : t < n+2*(B*L)) : a t ∣ L := by
    have upper : a t ≤ P := by
      let i := (t-n)/2
      have split : t = n+2*i ∨ t = n+2*i+1 := by unfold i; omega
      rcases split with h|h
      · rw [h]; exact (small i).trans BP
      · rw [h]; exact peak i (by omega)
    exact dvd_lcm (f := id) (mem_Icc.mpr ⟨(pos_at tr t).2,upper⟩)
  obtain ⟨t,lt,_,eq⟩ := bounded_return tr.2.2 pos dv
    (fun i _ => ⟨(pos_at tr _).2,small i⟩) an
  exact no t lt eq


end OMA.R_oeis_a162180_R1_H2_R2
