import Mathlib
import OMAStatements.S_oeis_a308641

/-! Gaps between sums of two generalized pentagonal numbers and the least
square summand in Sun's A308641. The sum-of-two-squares reformulation
was previously recorded in project note #573275 by @perturbedmuffin. -/
namespace PentagonalGaps

/-- The two signed indices in a generalized pentagonal sum. -/
def PairSum (m : ℕ) : Prop := ∃ c d : ℤ, pentagonal (-c) + pentagonal (-d) = m

lemma pair_squares {m : ℕ} (hm : PairSum m) : ∃ u v : ℕ, 12*m+1 = u^2+v^2 := by
  obtain ⟨c,d,rfl⟩ := hm
  let x := 3*(c+d)+1
  let y := 3*(c-d)
  refine ⟨x.natAbs,y.natAbs,?_⟩
  zify
  simp only [sq_abs]
  dsimp [x,y]
  linarith only [two_mul_natCast_pentagonal_neg c, two_mul_natCast_pentagonal_neg d]

private lemma local_gap {p j r n : ℕ} (hp : p.Prime) (hp7 : 7 < p)
    (hp3 : p%4 = 3) (hr : 12*(r+j)+1=7*p) (hn : n ≡ r [MOD p^2]) :
    ¬ PairSum (n+j) := by
  intro hpair
  have h : 12*(n+j)+1 ≡ 7*p [MOD p^2] := hr ▸ (((hn.add_right j).mul_left 12).add_right 1)
  have hd : p ∣ 12*(n+j)+1 := (h.dvd_iff (by simp [pow_two])).mpr (dvd_mul_left p 7)
  have hnd : ¬p^2 ∣ 12*(n+j)+1 := by
    intro hsq
    have hb := (h.dvd_iff (dvd_refl _)).mp hsq
    rw [pow_two,mul_comm 7 p] at hb
    have := (Nat.dvd_of_mul_dvd_mul_left hp.pos hb)
    exact (Nat.not_dvd_of_pos_of_lt (by decide) hp7) this
  have hh := Nat.eq_sq_add_sq_iff.mp (pair_squares hpair) p
    (Nat.mem_primeFactors.mpr ⟨hp,hd,by omega⟩) hp3
  have one := (Nat.pow_dvd_iff_le_padicValNat (k:=1) hp.ne_one (by omega : 12*(n+j)+1≠0)).mp (by simpa using hd)
  have two := (Nat.pow_dvd_iff_le_padicValNat (k:=2) hp.ne_one (by omega : 12*(n+j)+1≠0)).not.mp hnd
  obtain ⟨w,hw⟩ := hh
  omega

/-- Each gap length occurs along a full arithmetic progression of starting points. -/
theorem gap_progression (B : ℕ) : ∃ M > 0, ∃ r : ℕ,
    ∀ n : ℕ, n ≡ r [MOD M] → ∀ j, 1 ≤ j → j ≤ B → ¬PairSum (n+j) := by
  induction B with
  | zero => exact ⟨1,by decide,0,by intros; omega⟩
  | succ B ih =>
    obtain ⟨M,hM,r,hr⟩ := ih
    obtain ⟨p,hlarge,hp,hres⟩ := Nat.forall_exists_prime_gt_and_modEq
      (M+12*(B+1)+7) (q:=12) (a:=7) (by decide) (by decide)
    change p%12=7%12 at hres
    have hp3 : p%4=3 := by omega
    let s := (7*p-1)/12-(B+1)
    have hs : 12*(s+(B+1))+1=7*p := by dsimp [s]; omega
    have hco := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM (by omega : M<p))).symm.pow_right 2
    obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder hco r s
    refine ⟨M*p^2,Nat.mul_pos hM (pow_pos hp.pos _),a,?_⟩
    intro n hn j hj hjB
    by_cases he : j=B+1
    · subst j
      exact local_gap hp (by omega) hp3 hs ((hn.of_dvd (dvd_mul_left _ _)).trans hb)
    · exact hr n ((hn.of_dvd (dvd_mul_right _ _)).trans ha) j hj (by omega)

/-- There are arbitrarily large pair sums immediately followed by any prescribed
number of consecutive nonrepresentable integers. -/
theorem isolated_on_right (B L : ℕ) : ∃ m > L, PairSum m ∧
    ∀ j, 1 ≤ j → j ≤ B → ¬PairSum (m+j) := by
  classical
  let u := pentagonal (-(L+1 : ℤ))
  have hu : L < u := by
    have h := two_mul_natCast_pentagonal_neg (L+1 : ℤ)
    change 2*(u:ℤ)=_ at h
    zify
    nlinarith [sq_nonneg (L:ℤ)]
  have hur : PairSum u := ⟨(L+1 : ℤ),0,by simp [u,pentagonal]⟩
  obtain ⟨M,hM,r,hr⟩ := gap_progression B
  let v := r+M*u
  have huv : u ≤ v := by dsimp [v]; nlinarith
  have hv : v ≡ r [MOD M] := by simp [v,Nat.ModEq]
  let S := (Finset.Iic v).filter PairSum
  have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr huv,hur⟩
  let m := S.max' ⟨u,huS⟩
  obtain ⟨hmv,hm⟩ := Finset.mem_filter.mp (S.max'_mem ⟨u,huS⟩)
  have hmv' : m ≤ v := Finset.mem_Iic.mp hmv
  refine ⟨m,hu.trans_le (S.le_max' u huS),hm,?_⟩
  intro j hj hjB hjr
  by_cases h : m+j ≤ v
  · have hh := S.le_max' (m+j) (Finset.mem_filter.mpr ⟨Finset.mem_Iic.mpr h,hjr⟩)
    change m+j ≤ m at hh
    omega
  · have hh := hr v hv (m+j-v) (by omega) (by omega)
    exact hh (by simpa only [show v+(m+j-v)=m+j by omega] using hjr)

private lemma cast_pent (c : ℤ) : (pentagonal (-c) : ℤ) = c*(3*c+1)/2 := by
  rw [natCast_pentagonal]
  congr 1
  ring

open OMA.S_oeis_a308641 in
/-- Every permitted square is the least square summand at arbitrarily large
arguments, unconditionally. The project predicate includes its ordering constraint. -/
theorem prescribed_least_square (a b L : ℕ) : ∃ n > L,
    (∃ c d : ℤ, P n a b c d) ∧
    ∀ a' b' c' d', P n a' b' c' d' → (2^a*5^b)^2 ≤ (2^a'*5^b' : ℕ)^2 := by
  let T := (2^a*5^b : ℕ)^2
  obtain ⟨m,hm,⟨c,d,hcd⟩,hg⟩ := isolated_on_right T L
  refine ⟨T+m,by omega,?_,?_⟩
  · have hcast := congrArg (fun x : ℕ => (x:ℤ)) hcd
    push_cast [cast_pent] at hcast
    by_cases h : c*(3*c+1)/2 ≤ d*(3*d+1)/2
    · exact ⟨c,d,by unfold P; push_cast [T]; exact ⟨by linarith,h⟩⟩
    · exact ⟨d,c,by unfold P; push_cast [T]; exact ⟨by linarith,by omega⟩⟩
  · intro a' b' c' d' hP
    let U := (2^a'*5^b' : ℕ)^2
    change T ≤ U
    by_contra! hsmall
    have he := hP.1
    have hnat : U+(pentagonal (-c')+pentagonal (-d'))=T+m := by
      zify
      push_cast [U,cast_pent]
      push_cast at he
      linarith only [he]
    exact hg (T-U) (by omega) (by omega) ⟨c',d',by omega⟩

end PentagonalGaps
