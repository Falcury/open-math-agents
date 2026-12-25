import OMAReductions.R_mo_478556_R1_H2_R2
import Mathlib

-- Credit: @Falcury
/-!
# Four cubes from a modular square root and a prescribed power of two

For odd targets use pair sums 1 and -2·4^m. For even targets use
4·4^m and -2. Instead of finding an integral point of each conic,
test whether 2 is a square modulo a squarefree part of a translated target.
A short-vector argument gives a norm in Z[√2]. Successive squarings of
3+2√2 give the exact divisibility needed to absorb the power of two.
The last unit makes one base arbitrarily large.

The remaining problems concern odd and even inputs failing these tests.
-/
namespace OMA.R_mo_478556_R1_H2_R2_H2_R1

lemma change_sign {n x y : ℤ} (h : x^2 - 2*y^2 = n) :
    (x+2*y)^2 - 2*(x+y)^2 = -n := by
  rw [← h]
  ring

lemma norm_nonzero {x y : ℤ} (h : x^2 - 2*y^2 = 0) : x = 0 ∧ y = 0 := by
  have ns : ∀ a : ℤ, (2:ℤ) ≠ a*a := by
    intro a ha
    by_cases h : a ≤ -2
    · nlinarith
    by_cases h' : 2 ≤ a
    · nlinarith
    interval_cases a <;> norm_num at ha
  have hz : (⟨x,y⟩ : Zsqrtd 2).norm = 0 := by
    rw [Zsqrtd.norm_def]
    change x*x - 2*y*y = 0
    nlinarith
  have he := (Zsqrtd.norm_eq_zero ns _).mp hz
  exact ⟨congrArg Zsqrtd.re he, congrArg Zsqrtd.im he⟩

/-- A square root of two modulo n supplies an integral representation of n.
The short norm can have either sign, since 1+√2 has norm minus one. -/
theorem norm_of_root (n : ℕ) (h : IsSquare (2 : ZMod n)) :
    ∃ x y : ℤ, x^2 - 2*y^2 = n := by
  let m := Nat.sqrt n
  by_cases sq : m*m = n
  · exact ⟨m,0,by simp [pow_two, ← Nat.cast_mul, sq]⟩
  have mn : m*m < n := lt_of_le_of_ne (Nat.sqrt_le n) sq
  have hn : 0 < n := by omega
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨r,hr⟩ := h
  let F : Fin (m+1) × Fin (m+1) → ZMod n := fun p => p.1.val - r * p.2.val
  have bound : n < (m+1)*(m+1) := Nat.sqrt_lt.mp (Nat.lt_succ_self _)
  obtain ⟨p,q,diff,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt F (by
    simp only [ZMod.card, Fintype.card_prod, Fintype.card_fin]; exact bound)
  let x : ℤ := p.1.val - (q.1.val : ℤ)
  let y : ℤ := p.2.val - (q.2.val : ℤ)
  have he : (x : ZMod n) = r * y := by
    dsimp [x,y,F] at *
    push_cast
    linear_combination eq
  have div : (n : ℤ) ∣ x^2 - 2*y^2 := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    push_cast
    rw [he, mul_pow, pow_two r, ← hr, sub_self]
  have small (i j : Fin (m+1)) : ((i.val : ℤ) - j.val)^2 < (n : ℤ) := by
    have le : |(i.val : ℤ) - j.val| ≤ m := abs_le.mpr ⟨by omega,by omega⟩
    rw [← sq_abs]
    exact lt_of_le_of_lt (pow_le_pow_left₀ (abs_nonneg _) le 2)
      (by rw [pow_two]; exact_mod_cast mn)
  have hx : x^2 < (n : ℤ) := small p.1 q.1
  have hy : y^2 < (n : ℤ) := small p.2 q.2
  obtain ⟨a,ha⟩ := div
  have lo : -2 < a := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ (n:ℤ) by omega),sq_nonneg x]
  have hi : a < 1 := by
    by_contra! hle
    nlinarith [mul_le_mul_of_nonneg_left hle (show 0 ≤ (n:ℤ) by omega),sq_nonneg y]
  rcases (show a = -1 ∨ a = 0 by omega) with ha'|ha'
  · subst a
    exact ⟨x+2*y,x+y,by simpa using change_sign ha⟩
  · subst a
    rw [mul_zero] at ha
    obtain ⟨h1,h2⟩ := norm_nonzero ha
    apply (diff _).elim
    dsimp [x,y] at h1 h2
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem signed_norm {N : ℤ} (h : IsSquare (2 : ZMod N.natAbs)) :
    ∃ x y : ℤ, x^2 - 2*y^2 = N := by
  obtain ⟨x,y,e⟩ := norm_of_root _ h
  rw [Int.natCast_natAbs] at e
  rcases le_total 0 N with hp|hn
  · exact ⟨x,y,by rwa [abs_of_nonneg hp] at e⟩
  · exact ⟨x+2*y,x+y,by simpa [abs_of_nonpos hn] using change_sign e⟩

/-- The coefficient of √2 in the 2^m-th power of 3+2√2 has exact
2-adic valuation m+1. The real part tends to infinity. -/
theorem units (m : ℕ) :
    ∃ a b : ℤ, Odd a ∧ Odd b ∧ (m:ℤ)+3 ≤ a ∧ 0 < b ∧
      a^2 - 2*((2:ℤ)^(m+1)*b)^2 = 1 := by
  induction m with
  | zero => exact ⟨3,1,by decide,by decide,by norm_num,by decide,by norm_num⟩
  | succ m ih =>
    obtain ⟨a,b,ha,hb,lo,pos,eq⟩ := ih
    refine ⟨2*a^2-1,a*b,⟨a^2-1, by ring⟩,ha.mul hb,?_,mul_pos (by omega) pos,?_⟩
    · push_cast
      nlinarith
    · rw [pow_succ (2:ℤ) (m+1)]
      linear_combination 4*a^2 * eq

lemma norm_parity {x y N : ℤ} (e : x^2 - 2*y^2 = N) (hn : N % 8 = 1) :
    Odd x ∧ Even y := by
  have he : (x%8)^2 - 2*(y%8)^2 ≡ N [ZMOD 8] := by
    rw [← e]
    exact ((Int.mod_modEq x 8).pow 2).sub (((Int.ModEq.refl 2).mul ((Int.mod_modEq y 8).pow 2)))
  have hb : (x%8)^2 % 8 = 1 ∧ y % 2 = 0 := by
    change ((x%8)^2 - 2*(y%8)^2)%8 = N%8 at he
    rw [hn] at he
    have reduce (u v : ℤ) (hu : 0 ≤ u) (hu' : u < 8) (hv : 0 ≤ v) (hv' : v < 8)
        (eh : (u^2 - 2*v^2)%8 = 1) : u^2%8 = 1 ∧ v%2 = 0 := by
      interval_cases u <;> interval_cases v <;> norm_num at *
    have := reduce (x%8) (y%8) (by omega) (by omega) (by omega) (by omega) he
    omega
  have hx : x % 2 = 1 := by
    have h := hb.1
    have hh : x%8 < 8 := by omega
    have hl : 0 ≤ x%8 := by omega
    have hm : x%2 = (x%8)%2 := by omega
    rw [hm]
    generalize x%8 = a at h hh hl ⊢
    interval_cases a <;> norm_num at *
  exact ⟨⟨x/2, by omega⟩, ⟨y/2, by omega⟩⟩

theorem lift_coeff {N : ℤ} (m : ℕ) (hn : N%8 = 1)
    (norm : ∃ x y : ℤ, x^2 - 2*y^2 = N) :
    ∃ x z : ℤ, Odd x ∧ x^2 - 2*((2:ℤ)^(m+1)*z)^2 = N := by
  induction m with
  | zero =>
    obtain ⟨x,y,h⟩ := norm
    obtain ⟨ox,t,et⟩ := norm_parity h hn
    refine ⟨x,t,ox,?_⟩
    rw [show (2:ℤ)^(0+1)*t = y by norm_num; omega]
    exact h
  | succ m ih =>
    obtain ⟨x,z,ox,e⟩ := ih
    obtain ⟨a,b,ha,hb,_,_,eq⟩ := units m
    by_cases hz : Even z
    · obtain ⟨t,ht⟩ := hz
      refine ⟨x,t,ox,?_⟩
      rw [show (2:ℤ)^(m+1+1)*t = (2:ℤ)^(m+1)*z by rw [pow_succ (2:ℤ) (m+1),ht]; ring]
      exact e
    have ho : Odd z := Int.not_even_iff_odd.mp hz
    obtain ⟨w,hw⟩ := (ha.mul ho).add_odd (hb.mul ox)
    let t := (2:ℤ)^(m+1)
    let u := a*x + 2*(t*b)*(t*z)
    have hu : u^2 - 2*((2:ℤ)^(m+1+1)*w)^2 = N := by
      rw [pow_succ (2:ℤ) (m+1),show (2:ℤ)^(m+1)*2*w = t*(a*z+b*x) by rw [hw]; unfold t; ring]
      unfold u t
      linear_combination (x^2-2*((2:ℤ)^(m+1)*z)^2)*eq + e
    exact ⟨u,w,(norm_parity hu hn).1,hu⟩

theorem large_norm {N : ℤ} (m B : ℕ) (hn : N%8 = 1)
    (norm : ∃ x y : ℤ, x^2 - 2*y^2 = N) :
    ∃ x z : ℤ, (B:ℤ) < x ∧ Odd x ∧ x^2 - 2*((2:ℤ)^(m+1)*z)^2 = N := by
  obtain ⟨x,z,ox,e⟩ := lift_coeff m hn norm
  obtain ⟨a,b,_,_,lo,pos,eq⟩ := units (m+B)
  let t := (2:ℤ)^(m+1)
  let v := (2:ℤ)^B*b
  have he : a^2 - 2*(t*v)^2 = 1 := by
    rw [show t*v = (2:ℤ)^(m+B+1)*b by
      unfold t v; rw [← mul_assoc, ← pow_add,show m+1+B = m+B+1 by omega]]
    exact eq
  let X := a*|x| + 2*(t*v)*(t*|z|)
  let Z := a*|z| + v*|x|
  have e' : |x|^2 - 2*(t*|z|)^2 = N := by
    rw [sq_abs,mul_pow,sq_abs,← mul_pow]; exact e
  have big : (B:ℤ) < X := by
    obtain ⟨l,hl⟩ := ox
    have hx : 1 ≤ |x| := by rw [le_abs]; omega
    have hv : 0 < v := by unfold v; positivity
    have ht : 0 < t := by unfold t; positivity
    have hx' : a ≤ a*|x| := le_mul_of_one_le_right (by omega) hx
    have hz : 0 ≤ 2*(t*v)*(t*|z|) := by positivity
    unfold X
    omega
  have norm' : X^2 - 2*(t*Z)^2 = N := by
    unfold X Z
    linear_combination (|x|^2-2*(t*|z|)^2)*he + e'
  exact ⟨X,Z,big,(norm_parity norm' hn).1,norm'⟩

/-- A modular certificate suffices for arbitrarily large first coordinates. -/
theorem four_odd {k n r : ℤ} (m : ℕ) (hn : n % 8 = 1)
    (root : IsSquare (2 : ZMod n.natAbs)) (hr : Odd r)
    (form : 4*k = 1 - 8*(64:ℤ)^m + 27*r^2*n) (B : ℕ) :
    ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧ (B:ℤ) < a := by
  obtain ⟨x,z,hx,ox,eq⟩ := large_norm m B hn (signed_norm root)
  have hp : 1 ≤ |r| := by obtain ⟨t,ht⟩ := hr; rw [le_abs]; omega
  have ro : Odd |r| := by
    rcases le_total 0 r with h|h
    · rwa [abs_of_nonneg h]
    · rw [abs_of_nonpos h]; exact hr.neg
  obtain ⟨t,ht⟩ := ro.mul ox
  have ht' : 0 ≤ t := by
    have := le_mul_of_one_le_left (show 0 ≤ x by omega) hp
    omega
  refine ⟨3*t+2,-3*t-1,-(4:ℤ)^m+3*|r| * z,-(4:ℤ)^m-3*|r| * z,?_,?_⟩
  · have eq' : (2*t+1)^2 - 8*4^m*(|r| * z)^2 = r^2*n := by
      rw [← ht, mul_pow, mul_pow, sq_abs, ← eq, pow_succ (2:ℤ) m,
          show (4:ℤ)^m = (2^m)^2 by rw [← pow_mul, mul_comm m, pow_mul]; norm_num]
      ring
    rw [show (64:ℤ)^m = (4^m)^3 by rw [← pow_mul, mul_comm m, pow_mul]; norm_num] at form
    apply mul_left_cancel₀ (show (4:ℤ) ≠ 0 by decide)
    linear_combination 27 * eq' - form
  · have := le_mul_of_one_le_left (show 0 ≤ x by omega) hp
    omega

theorem four_even {k n r : ℤ} (m : ℕ) (hn : n % 8 = 1)
    (root : IsSquare (2 : ZMod n.natAbs)) (hr : r ≠ 0)
    (form : k = 16*(64:ℤ)^m - 2 - 54*r^2*n) (B : ℕ) :
    ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧ (B:ℤ) < a := by
  obtain ⟨x,z,hx,_,eq⟩ := large_norm m B hn (signed_norm root)
  have hp : 1 ≤ |r| := by have := abs_pos.mpr hr; omega
  refine ⟨-1+3*|r| * x,-1-3*|r| * x,2*(4:ℤ)^m+6*r*z,2*(4:ℤ)^m-6*r*z,?_,?_⟩
  · have sq : |r|^2 = r^2 := sq_abs r
    rw [show (64:ℤ)^m = (4^m)^3 by rw [← pow_mul, mul_comm m, pow_mul]; norm_num] at form
    rw [pow_succ (2:ℤ) m, mul_pow, mul_pow, show ((2:ℤ)^m)^2 = 4^m by
      rw [← pow_mul,mul_comm m,pow_mul]; norm_num] at eq
    linear_combination -form - 54*r^2 * eq - 54*x^2 * sq
  · have := le_mul_of_one_le_left (show 0 ≤ x by omega) hp
    nlinarith

-- The common residue argument is from @marksbuild, after Mordell.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/3a48c9e20c4f0790fa74ad0dd993801d5cb2d97c/reductions/mo-478556.R1.H2.R2.lean#L29-L75 (via LTS Wiki)
private theorem cube_residue (x : ℤ) : x ^ 3 ≡ (x + 1) % 3 - 1 [ZMOD 9] := by
  have hw : (x + 1) % 3 = (x % 9 + 1) % 3 := by omega
  calc
    x ^ 3 ≡ (x % 9) ^ 3 [ZMOD 9] := (Int.mod_modEq _ _).symm.pow 3
    _ ≡ (x + 1) % 3 - 1 [ZMOD 9] := by
      rw [hw]
      have hlo : 0 ≤ x % 9 := by omega
      have hhi : x % 9 ≤ 8 := by omega
      generalize x % 9 = r at *
      interval_cases r <;> decide

private theorem pair_residue {a b c d k : ℤ} (he : a^3+b^3+c^3+d^3=k)
    (hr : k % 9 = 4 ∨ k % 9 = 5) :
    ((a+b)%3=1 ∧ (c+d)%3=1) ∨ ((a+b)%3=2 ∧ (c+d)%3=2) := by
  let r (x : ℤ) := (x+1)%3 - 1
  have hb (x : ℤ) : -1 ≤ r x ∧ r x ≤ 1 := by unfold r; omega
  have hm (x : ℤ) : x % 3 = r x % 3 := by unfold r; omega
  have hcong : k ≡ r a+r b+r c+r d [ZMOD 9] := by
    rw [← he]
    exact (((cube_residue a).add (cube_residue b)).add (cube_residue c)).add (cube_residue d)
  have heq : k % 9 = (r a+r b+r c+r d)%9 := hcong
  have ha := hb a
  have hB := hb b
  have hc := hb c
  have hd := hb d
  have hrsum : r a+r b+r c+r d = 4 ∨ r a+r b+r c+r d = -4 := by omega
  have hmod1 : (a+b)%3 = (r a+r b)%3 := by
    rw [Int.add_emod, hm a, hm b, ← Int.add_emod]
  have hmod2 : (c+d)%3 = (r c+r d)%3 := by
    rw [Int.add_emod, hm c, hm d, ← Int.add_emod]
  omega

private theorem nonsquare_residue {n : ℤ} (h : n % 3 = 2) : ¬ IsSquare n := by
  rintro ⟨z, rfl⟩
  rw [Int.mul_emod] at h
  have hz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases hz with hh | hh | hh <;> rw [hh] at h <;> norm_num at h

private theorem seed_parameter (u v : ℤ)
    (h : (u % 3 = 1 ∧ v % 3 = 1) ∨ (u % 3 = 2 ∧ v % 3 = 2)) : ¬ IsSquare (-u * v) := by
  apply nonsquare_residue
  rw [Int.mul_emod]
  rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · rw [show (-u) % 3 = 2 by omega, hv]
    decide
  · rw [show (-u) % 3 = 1 by omega, hv]
    decide


/-- In the remaining odd case it suffices to find a negative pair sum. -/
def H1 : Prop :=
  ∀ k : ℤ, 5000 < k → k%9 = 5 → Odd k →
  ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Nonempty →
  (¬ ∃ x y : ℕ, k = 54*(x:ℤ)^2 - 27*(y:ℤ)*((y:ℤ)+1) - 5 ∨
    k = -(54*(x:ℤ)^2 - 27*(y:ℤ)*((y:ℤ)+1) - 5)) →
  (∀ (m : ℕ) (r n : ℤ), Odd r → n%8 = 1 →
    4*k = 1 - 8*(64:ℤ)^m + 27*r^2*n → ¬ IsSquare (2 : ZMod n.natAbs)) →
  ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧ c+d < 0

/-- Even targets need a negative pair sum and at least one unequal pair. -/
def H2 : Prop :=
  ∀ k : ℤ, 5000 < k → k%9 = 5 → Even k →
  ({x : Fin 4 → ℤ | ∑ i, x i ^ 3 = k}).Nonempty →
  (∀ (m : ℕ) (r n : ℤ), r ≠ 0 → n%8 = 1 →
    k = 16*(64:ℤ)^m - 2 - 54*r^2*n → ¬ IsSquare (2 : ZMod n.natAbs)) →
  ∃ a b c d : ℤ, a^3+b^3+c^3+d^3=k ∧ c+d < 0 ∧ (a ≠ b ∨ c ≠ d)

theorem large_pair {a b c d k : ℤ} (pos : 5000 < k) (res : k%9=5)
    (e : a^3+b^3+c^3+d^3=k) (neg : c+d < 0) (diff : a ≠ b ∨ c ≠ d) :
    ∃ x : Fin 4 → ℤ, (∑ i, x i ^ 3) = k ∧ ∃ i : Fin 4, k < (x i)^2 := by
  have sm : StrictMono (fun z : ℤ => z^3) := Odd.strictMono_pow (by decide)
  have ab : 0 < a+b := by
    by_contra! h
    have h₁ : a^3 ≤ (-b)^3 := sm.monotone (by omega)
    have h₂ : c^3 < (-d)^3 := sm (by omega)
    nlinarith
  have perm (u v : ℤ) : (max u v)^3 + (min u v)^3 = u^3+v^3 := by
    rcases le_total u v with h|h
    · rw [max_eq_right h,min_eq_left h,add_comm]
    · rw [max_eq_left h,min_eq_right h]
  have sum (u v : ℤ) : max u v + min u v = u+v := by omega
  have he : (max a b)^3+(min a b)^3+(max c d)^3+(min c d)^3=k := by
    rw [add_assoc _ ((max c d)^3), perm, perm, ← add_assoc, e]
  have ns := seed_parameter _ _ (pair_residue he (Or.inr res))
  have inf := OMA.R_mo_478556_R1.pell_seed _ _ _ _ _ he
    (by rw [sum]; exact ab) (by rw [sum]; exact neg) (by omega) (by omega) (by omega) ns
  obtain ⟨x,hx,out⟩ := inf.exists_notMem_finite (Set.Finite.pi' (fun _ : Fin 4 => Set.finite_Icc (-k) k))
  refine ⟨x,hx,?_⟩
  by_contra! h
  apply out
  intro i
  have hi := h i
  change -k ≤ x i ∧ x i ≤ k
  have hpos : (0:ℤ) ≤ (x i)*(x i - 1) := by
    rcases le_or_gt (x i) 0 with hz|hz
    · exact mul_nonneg_of_nonpos_of_nonpos hz (by omega)
    · exact mul_nonneg (by omega) (by omega)
  have hneg : (0:ℤ) ≤ (x i)*(x i + 1) := by
    rcases le_or_gt 0 (x i) with hz|hz
    · exact mul_nonneg hz (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  constructor <;> nlinarith

theorem above {a b c d k : ℤ} (e : a^3+b^3+c^3+d^3=k) (h : (k.natAbs:ℤ) < a) :
    ∃ x : Fin 4 → ℤ, (∑ i, x i ^ 3) = k ∧ ∃ i : Fin 4, k < (x i)^2 := by
  refine ⟨![a,b,c,d],by simpa [Fin.sum_univ_four, add_assoc] using e,0,?_⟩
  change k < a^2
  rw [Int.natCast_natAbs] at h
  have ha := le_abs_self k
  have one : 1 ≤ a := by have := abs_nonneg k; omega
  nlinarith

theorem main : H1 → H2 → OMA.R_mo_478556_R1_H2_R2.H2 := by
  intro odd even k hk hr rep exc
  by_cases par : Even k
  · by_cases avoid : ∀ (m : ℕ) (r n : ℤ), r ≠ 0 → n%8 = 1 →
        k = 16*(64:ℤ)^m - 2 - 54*r^2*n → ¬ IsSquare (2 : ZMod n.natAbs)
    · obtain ⟨a,b,c,d,e,neg,diff⟩ := even k hk hr par rep avoid
      exact large_pair hk hr e neg diff
    push Not at avoid
    obtain ⟨m,r,n,hne,hn,form,root⟩ := avoid
    obtain ⟨a,b,c,d,e,h⟩ := four_even m hn root hne form k.natAbs
    exact above e h
  · have po := Int.not_even_iff_odd.mp par
    by_cases avoid : ∀ (m : ℕ) (r n : ℤ), Odd r → n%8 = 1 →
        4*k = 1 - 8*(64:ℤ)^m + 27*r^2*n → ¬ IsSquare (2 : ZMod n.natAbs)
    · obtain ⟨a,b,c,d,e,neg⟩ := odd k hk hr po rep exc avoid
      apply large_pair hk hr e neg
      by_contra! h
      rw [h.1,h.2] at e
      obtain ⟨t,ht⟩ := po
      omega
    push Not at avoid
    obtain ⟨m,r,n,ho,hn,form,root⟩ := avoid
    obtain ⟨a,b,c,d,e,h⟩ := four_odd m hn root ho form k.natAbs
    exact above e h

end OMA.R_mo_478556_R1_H2_R2_H2_R1
