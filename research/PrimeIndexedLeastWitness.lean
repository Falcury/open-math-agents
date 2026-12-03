import Mathlib
import OMAStatements.S_oeis_a282355

/-! Any prescribed prime-indexed prime can be the smallest summand in A282355
for arbitrarily large integers. The other summand can have either factor
prescribed in advance. The argument works by making each of the following
integers divisible by a high prime power, while retaining a reduced residue
class for Dirichlet's theorem. -/
namespace PrimeIndexedLeastWitness

/-- For every possible summand b up to B other than c, a reduced progression
of q forces c+h*q to be congruent to b modulo a prime K-th power.
The obstruction primes can all exceed a prescribed bound. -/
theorem avoid_offsets (c h B K T : ℕ) (hh : 0<h) (hK : 0<K) :
    ∃ M>0, ∃ a : ℕ, a.Coprime M ∧ ∀ q : ℕ, q ≡ a [MOD M] →
      ∀ b<B, b≠c → ∃ r>T, r.Prime ∧ c+h*q ≡ b [MOD r^K] := by
  induction B with
  | zero => exact ⟨1,by decide,0,by decide,by intros; omega⟩
  | succ B ih =>
    obtain ⟨M,hM,a,ha,prev⟩ := ih
    by_cases same : B=c
    · exact ⟨M,hM,a,ha,fun q hq b hb hbc => prev q hq b (by omega) hbc⟩
    obtain ⟨r,hlarge,hr⟩ := Nat.exists_infinite_primes (M+h+c+B+T+1)
    have rpow : r ∣ r^K := dvd_pow_self r hK.ne'
    have rpos := pow_pos hr.pos K
    have rle := Nat.le_of_dvd rpos rpow
    have hc : h.Coprime (r^K) :=
      (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hh (by omega : h<r))).symm.pow_right K
    obtain ⟨t,tzero,tmod⟩ := Nat.chineseRemainder hc 0 (B+r^K-c)
    obtain ⟨s,rfl⟩ := Nat.modEq_zero_iff_dvd.mp tzero
    have eq : c+(B+r^K-c)=B+r^K := by omega
    have localCong : c+h*s ≡ B [MOD r^K] :=
      (tmod.add_left c).trans (by rw [eq]; exact Nat.add_modEq_right)
    have rs : s.Coprime r := by
      apply Nat.Coprime.symm
      apply hr.coprime_iff_not_dvd.mpr
      intro hd
      have hs : h*s ≡ 0 [MOD r] := Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hd h)
      have bad := (hs.add_left c).symm.trans (localCong.of_dvd rpow)
      have bad' : c%r=B%r := by simpa [Nat.ModEq] using bad
      rw [Nat.mod_eq_of_lt (by omega : c<r),Nat.mod_eq_of_lt (by omega : B<r)] at bad'
      exact same bad'.symm
    have cop := (hr.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hM (by omega : M<r))).symm.pow_right K
    obtain ⟨a',left,right⟩ := Nat.chineseRemainder cop a s
    have l : a'.Coprime M := left.gcd_eq.trans ha
    have u : a'.Coprime (r^K) := right.gcd_eq.trans (rs.pow_right K)
    refine ⟨M*r^K,Nat.mul_pos hM rpos,a',l.mul_right u,?_⟩
    intro q hq b hb hbc
    by_cases last : b=B
    · subst b
      have qs := (hq.of_dvd (dvd_mul_left _ _)).trans right
      exact ⟨r,by omega,hr,((qs.mul_left h).add_left c).trans localCong⟩
    · exact prev q ((hq.of_dvd (dvd_mul_right _ _)).trans left) b (by omega) hbc

/-- After h*q we can impose a prime power divisor at every one of B
consecutive positions, uniformly on a reduced residue class of q. -/
theorem obstruction (h K B : ℕ) (hh : 0<h) (hK : 0<K) :
    ∃ M>0, ∃ a : ℕ, a.Coprime M ∧ ∀ q : ℕ, q ≡ a [MOD M] →
      ∀ d : ℕ, 1≤d → d≤B → ∃ r : ℕ, r.Prime ∧ r^K ∣ h*q+d := by
  obtain ⟨M,hM,a,ha,all⟩ := avoid_offsets B h B K 0 hh hK
  refine ⟨M,hM,a,ha,?_⟩
  intro q hq d hd hB
  obtain ⟨r,_,prime,cong⟩ := all q hq (B-d) (by omega) (by omega)
  have zz : (B-d)+(h*q+d) ≡ B-d [MOD r^K] := by
    rwa [show (B-d)+(h*q+d)=B+h*q by omega]
  exact ⟨r,prime,Nat.add_modEq_left_iff.mp zz⟩

/-- Prime choices of q exist arbitrarily far along the obstruction progression. -/
theorem prime_followed_by_block (h K B L : ℕ) (hh : 0<h) (hK : 0<K) :
    ∃ q>L, q.Prime ∧ ∀ d : ℕ, 1≤d → d≤B → ∃ r : ℕ, r.Prime ∧ r^K ∣ h*q+d := by
  obtain ⟨M,hM,a,ha,all⟩ := obstruction h K B hh hK
  obtain ⟨q,hq,prime,cong⟩ := Nat.forall_exists_prime_gt_and_modEq L hM.ne' ha
  exact ⟨q,hq,prime,all q cong⟩

private theorem no_semiprime {r p q : ℕ} (hr : r.Prime) (hp : p.Prime) (hq : q.Prime) :
    ¬r^3 ∣ p*q := by
  intro hd
  have bound := (hr.pow_dvd_iff_le_factorization (Nat.mul_ne_zero hp.ne_zero hq.ne_zero)).mp hd
  rw [Nat.factorization_mul hp.ne_zero hq.ne_zero,Finsupp.add_apply,
    hp.factorization,hq.factorization] at bound
  simp only [Finsupp.single_apply] at bound
  split_ifs at bound <;> omega

/-- The prescribed summand is the only allowable summand in an arbitrarily
large finite interval. In particular taking a in its interior excludes both
smaller and larger competing summands. -/
theorem unique_in_interval (a h B L : ℕ) (hh : h.Prime) :
    ∃ n>L, (∃ q : ℕ, q.Prime ∧ n=a+h*q) ∧
      ∀ b≤B, b≠a → ∀ p q : ℕ, p.Prime → q.Prime → n≠b+p*q := by
  obtain ⟨M,hM,s,hs,block⟩ := avoid_offsets a h (B+1) 3 0 hh.pos (by decide)
  obtain ⟨q,hq,pq,cong⟩ := Nat.forall_exists_prime_gt_and_modEq L hM.ne' hs
  refine ⟨a+h*q,by nlinarith [Nat.le_mul_of_pos_left q hh.pos],⟨q,pq,rfl⟩,?_⟩
  intro b hb hba x y hx hy he
  obtain ⟨r,_,hr,hd⟩ := block q cong b (by omega) hba
  rw [he] at hd
  exact no_semiprime hr hx hy (Nat.add_modEq_left_iff.mp hd)

/-- For any desired summand a and any fixed prime h, infinitely many n have
n = a + h*q with q prime, while no smaller nonnegative summand can leave a
semiprime remainder. -/
theorem prescribed_least (a h L : ℕ) (hh : h.Prime) :
    ∃ n>L, (∃ q : ℕ, q.Prime ∧ n=a+h*q) ∧
      ∀ b<a, ∀ p q : ℕ, p.Prime → q.Prime → n≠b+p*q := by
  obtain ⟨n,hn,rep,only⟩ := unique_in_interval a h a L hh
  exact ⟨n,hn,rep,fun b hb => only b hb.le hb.ne⟩

/-- In particular, every prime index j occurs as the least permissible index
in A282355 for arbitrarily large inputs. The prime h can be prescribed. -/
theorem every_index (j h L : ℕ) (_hj : j.Prime) (hh : h.Prime) :
    ∃ n>L, (∃ q : ℕ, q.Prime ∧ n=Nat.nth Nat.Prime (j-1)+h*q) ∧
      ∀ i<j, i.Prime → ∀ p q : ℕ, p.Prime → q.Prime →
        n ≠ Nat.nth Nat.Prime (i-1)+p*q := by
  obtain ⟨n,hn,rep,minimal⟩ := prescribed_least (Nat.nth Nat.Prime (j-1)) h L hh
  refine ⟨n,hn,rep,?_⟩
  intro i hi pi
  apply minimal
  apply Nat.nth_strictMono Nat.infinite_setOfPred_prime
  have := pi.pos
  omega

end PrimeIndexedLeastWitness
