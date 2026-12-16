import OMAReductions.R_mo_211283_R1

/-!
Digit-sum drops, MathOverflow 211283. Credit: @Falcury.
For any b > 1 not divisible by ten, construct a decimal prefix
whose digit sum drops arbitrarily far upon multiplication by b,
even after any incoming carry. Prove by pigeonholing that this prefix
recurs in the powers of b. What remains is an upper mean estimate
for the change in the low digits on visits to each prefix.
-/

namespace OMA.R_mo_211283_R1_H1_R2
open Finset

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a38c047f50ca1d0da2e988b0f5bd8465f2262a6/proofs/oeis-a331786.lean#L9-L13 (via LTS Wiki)
private lemma split10 (k : ℕ) :
    (Nat.digits 10 k).sum = k%10 + (Nat.digits 10 (k/10)).sum := by
  by_cases hk : k = 0
  · subst k; simp
  rw [Nat.digits_def' (by decide : 2 ≤ 10) (Nat.pos_of_ne_zero hk),List.sum_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a38c047f50ca1d0da2e988b0f5bd8465f2262a6/proofs/oeis-a331786.lean#L18-L33 (via LTS Wiki)
private lemma join10 (x : ℕ) :
    ∀ s r : ℕ, r < 10 ^ s → (Nat.digits 10 (x * 10 ^ s + r)).sum = (Nat.digits 10 x).sum + (Nat.digits 10 r).sum
  | 0, r, hr => by
    have hr0 : r = 0 := by omega
    subst hr0; simp
  | s + 1, r, hr => by
    have h1 : x * 10 ^ (s + 1) + r = (x * 10 ^ s + r / 10) * 10 + r % 10 := by
      rw [pow_succ, ← mul_assoc]; omega
    have hmod : (x * 10 ^ (s + 1) + r) % 10 = r % 10 := by omega
    have hdiv : (x * 10 ^ (s + 1) + r) / 10 = x * 10 ^ s + r / 10 := by omega
    have hr' : r / 10 < 10 ^ s := by
      have : 10 ^ (s + 1) = 10 ^ s * 10 := pow_succ 10 s
      omega
    rw [split10 (x * 10 ^ (s + 1) + r), hmod, hdiv,
      join10 x s (r / 10) hr', split10 r]
    omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/2a38c047f50ca1d0da2e988b0f5bd8465f2262a6/proofs/oeis-a068131.lean#L14-L25 (via LTS Wiki)
private lemma power_of_digit_sum_one (n : ℕ) (h : (Nat.digits 10 n).sum = 1) :
    ∃ k, n = 10 ^ k := by
  have hn : n ≠ 0 := by rintro rfl; simp at h
  have split := List.dropLast_append_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn :
    Nat.digits 10 n ≠ [])
  have lead := Nat.getLast_digit_ne_zero 10 hn
  rw [← split, List.sum_append, List.sum_singleton] at h
  have zeros := List.eq_replicate_of_mem (List.sum_eq_zero_iff_forall_eq_nat.mp
    (show (Nat.digits 10 n).dropLast.sum = 0 by omega))
  refine ⟨(Nat.digits 10 n).dropLast.length, ?_⟩
  conv_lhs => rw [← Nat.ofDigits_digits 10 n, ← split, zeros]
  simp [Nat.ofDigits_append, show (Nat.digits 10 n).getLast _ = 1 by omega]

private lemma complement (m x : ℕ) (h : x < 10^m) :
    (Nat.digits 10 (10^m-1-x)).sum + (Nat.digits 10 x).sum = 9*m := by
  induction m generalizing x with
  | zero =>
    have : x=0 := by omega
    subst x
    decide
  | succ m ih =>
    rw [pow_succ] at h ⊢
    rw [split10,split10 x,
      show (10^m*10-1-x)/10 = 10^m-1-x/10 by omega]
    have := ih (x/10) (by omega)
    omega

-- P = 10^m - 1 - 10^j costs one unit in a string of nines.
-- Its product has digit sum 9*m - S(b) by complementation.
private lemma first_loss (b : ℕ) (hb : 1 < b) (hu : b%10 ≠ 0) :
    ∃ P : ℕ, 0 < P ∧ (Nat.digits 10 (b*P)).sum < (Nat.digits 10 P).sum := by
  have two : 1 < (Nat.digits 10 b).sum := by
    have e := split10 b
    by_contra! h
    obtain ⟨k,hk⟩ := power_of_digit_sum_one b (by omega)
    cases k with
    | zero => simp at hk; omega
    | succ k => rw [hk,pow_succ,Nat.mul_mod_left] at hu; contradiction
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt b (by decide : 1 < (10:ℕ))
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt (b*10^j+b) (by decide : 1 < (10:ℕ))
  have small : 10^j ≤ b*10^j := Nat.le_mul_of_pos_left _ (by omega)
  let P := 10^m-1-10^j
  have eq : b*P = (b-1)*10^m + (10^m-1-(b*10^j+(b-1))) := by
    have a : P+1+10^j=10^m := by unfold P; omega
    have u := congrArg (b * ·) a
    simp only [mul_add,mul_one] at u
    rw [Nat.sub_mul,one_mul]
    have z := Nat.le_mul_of_pos_left (10^m) (show 0 < b by omega)
    omega
  have e := complement m (b*10^j+(b-1)) (by omega)
  rw [join10 b j (b-1) (by omega)] at e
  have f := complement m (10^j) (by omega)
  have one : (Nat.digits 10 (10^j)).sum = 1 := by
    simpa using join10 1 j 0 (by positivity)
  refine ⟨P,by unfold P; omega,?_⟩
  rw [eq,join10 _ m _ (by omega)]
  unfold P
  omega

-- Repeat this block with enough space that products do not overlap.
private lemma loss (b C : ℕ) (hb : 1 < b) (hu : b%10 ≠ 0) :
    ∃ P : ℕ, 0 < P ∧ (Nat.digits 10 (b*P)).sum + C < (Nat.digits 10 P).sum := by
  obtain ⟨p,hp,e⟩ := first_loss b hb hu
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (b*p) (by decide : 1 < (10:ℕ))
  have lo : p < 10^j := (Nat.le_mul_of_pos_left p (by omega : 0 < b)).trans_lt hj
  induction C with
  | zero => exact ⟨p,hp,by omega⟩
  | succ C ih =>
    obtain ⟨q,hq,eq⟩ := ih
    refine ⟨q*10^j+p,by positivity,?_⟩
    rw [mul_add,← mul_assoc,join10 _ _ _ hj,join10 _ _ _ lo]
    omega

-- Two normalized powers in the same one-out-of-P decimal bin give
-- a scale factor b^u/10^v close to one, on either side.
private lemma close_powers (b P : ℕ) (hb : 1 < b) (hu : b%10 ≠ 0) (hp : 0 < P) :
    ∃ u v : ℕ, (b^u < 10^v ∨ 10^v < b^u) ∧
        P*b^u < (P+1)*10^v ∧ P*10^v < (P+1)*b^u := by
  let e := fun i : ℕ => Nat.log 10 (b^i)
  let f := fun i : ℕ => P*b^i / 10^(e i)
  have lower (i : ℕ) : 10^(e i) ≤ b^i := Nat.pow_log_le_self _ (by positivity)
  have upper (i : ℕ) : b^i < 10*10^(e i) := by
    rw [mul_comm,← pow_succ]
    exact Nat.lt_pow_succ_log_self (by decide) _
  have small (i : ℕ) : f i < 10*P := by
    apply (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(e i))).mpr
    calc _ < P*(10*10^(e i)) := Nat.mul_lt_mul_of_pos_left (upper i) hp
         _ = _ := by ring
  obtain ⟨i,_,j,_,ne,eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (10*P+1)) (t := range (10*P)) (f := f) (by simp)
    (fun i _ => mem_range.mpr (small i))
  obtain ⟨i,j,lt,eq⟩ : ∃ i j : ℕ, i < j ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with a|a
    · exact ⟨i,j,a,eq⟩
    · exact ⟨j,i,a,eq.symm⟩
  have le : e i ≤ e j := Nat.log_mono_right (Nat.pow_le_pow_right (by omega) lt.le)
  let u := j-i
  let v := e j-e i
  have bj : b^j=b^u*b^i := by rw [← pow_add]; congr 1; unfold u; omega
  have ej : 10^(e j)=10^v*10^(e i) := by rw [← pow_add]; congr 1; unfold v; omega
  have near (x y : ℕ) (h : f x = f y) :
      P*b^x*10^(e y) < (P+1)*b^y*10^(e x) := by
    have left := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 10^(e x))).mp
      (show f x < f y + 1 by omega)
    have right : (f y+1)*10^(e y) ≤ (P+1)*b^y := by
      rw [add_mul,one_mul,add_mul P,one_mul]
      exact Nat.add_le_add (Nat.div_mul_le_self _ _) (lower y)
    calc _ < (f y+1)*10^(e x)*10^(e y) := Nat.mul_lt_mul_of_pos_right left (by positivity)
         _ = (f y+1)*10^(e y)*10^(e x) := by ring
         _ ≤ _ := Nat.mul_le_mul_right _ right
  refine ⟨u,v,lt_or_gt_of_ne ?_,?_,?_⟩
  · intro h
    cases hv : v with
    | zero =>
      rw [hv,pow_zero] at h
      exact (Nat.pow_lt_pow_right hb (show 0 < u by unfold u; omega)).ne (by simpa using h.symm)
    | succ k =>
      rw [hv,pow_succ] at h
      have un : ∀ i : ℕ, b^i%10 ≠ 0 := by
        intro i he
        have d := Nat.dvd_of_mod_eq_zero he
        have d2 := Nat.prime_two.dvd_of_dvd_pow (dvd_trans (by decide : 2 ∣ 10) d)
        have d5 := (by decide : Nat.Prime 5).dvd_of_dvd_pow (dvd_trans (by decide : 5 ∣ 10) d)
        omega
      exact un u (by rw [h,Nat.mul_mod_left])
  · have t := near j i eq.symm
    rw [bj,ej] at t
    apply Nat.lt_of_mul_lt_mul_right (a := b^i*10^(e i))
    convert t using 1 <;> ring
  · have t := near i j eq
    rw [bj,ej] at t
    apply Nat.lt_of_mul_lt_mul_right (a := b^i*10^(e i))
    convert t using 1 <;> ring

private lemma overtake (x y Z : ℕ) (h : y < x) (hy : 0 < y) : ∃ n : ℕ, Z*y^n < x^n := by
  have r : (1:ℝ) < (x:ℝ)/y := (one_lt_div (by positivity)).mpr (by exact_mod_cast h)
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (Z:ℝ) r
  rw [div_pow] at hn
  have lt := (lt_div_iff₀ (by positivity : 0 < (y:ℝ)^n)).mp hn
  exact ⟨n,by exact_mod_cast lt⟩

-- Move in multiplicative steps until first crossing one endpoint.
-- The two inequalities on the step size rule out overshooting.
private lemma cross (x y P A B : ℕ) (hx : 0 < x) (hy : 0 < y) (ha : 0 < A) (hb : 0 < B)
    (hi : P*x < (P+1)*y) (lo : P*y < (P+1)*x)
    (start : (x < y ∧ (P+1)*B ≤ A) ∨ (y < x ∧ A < P*B)) :
    ∃ i : ℕ, P*(B*y^i) ≤ A*x^i ∧ A*x^i < (P+1)*(B*y^i) := by
  rcases start with ⟨lt,init⟩|⟨lt,init⟩
  · have ex : ∃ i : ℕ, A*x^i < (P+1)*(B*y^i) := by
      obtain ⟨i,e⟩ := overtake y x A lt hx
      exact ⟨i,e.trans_le ((Nat.le_mul_of_pos_left _ hb).trans (Nat.le_mul_of_pos_left _ (by omega)))⟩
    have e := Nat.find_spec ex
    have nz : Nat.find ex ≠ 0 := by intro h; rw [h] at e; simp at e; omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have prev := le_of_not_gt (Nat.find_min ex (show j < Nat.find ex by omega))
    refine ⟨Nat.find ex,?_,e⟩
    rw [hj,pow_succ,pow_succ]
    calc _ = P*y*(B*y^j) := by ring
         _ ≤ (P+1)*x*(B*y^j) := Nat.mul_le_mul_right _ lo.le
         _ = (P+1)*(B*y^j)*x := by ring
         _ ≤ A*x^j*x := Nat.mul_le_mul_right _ prev
         _ = _ := by ring
  · have ex : ∃ i : ℕ, P*(B*y^i) ≤ A*x^i := by
      obtain ⟨i,e⟩ := overtake x y (P*B) lt hy
      rw [mul_assoc] at e
      exact ⟨i,e.le.trans (Nat.le_mul_of_pos_left _ ha)⟩
    have e := Nat.find_spec ex
    have nz : Nat.find ex ≠ 0 := by intro h; rw [h] at e; simp at e; omega
    obtain ⟨j,hj⟩ := Nat.exists_eq_succ_of_ne_zero nz
    have prev := lt_of_not_ge (Nat.find_min ex (show j < Nat.find ex by omega))
    refine ⟨Nat.find ex,e,?_⟩
    rw [hj,pow_succ,pow_succ]
    calc _ = A*x^j*x := by ring
         _ < P*(B*y^j)*x := Nat.mul_lt_mul_of_pos_right prev hx
         _ = P*x*(B*y^j) := by ring
         _ ≤ (P+1)*y*(B*y^j) := Nat.mul_le_mul_right _ hi.le
         _ = _ := by ring

private lemma prefix_hit (b P N : ℕ) (hb : 1 < b) (hu : b%10 ≠ 0) (hp : 0 < P) :
    ∃ k m : ℕ, N < k ∧ b^k/10^m = P := by
  obtain ⟨u,v,cmp,hi,lo⟩ := close_powers b P hb hu hp
  obtain ⟨a,d,na,start⟩ : ∃ a d : ℕ, N < a ∧
      ((b^u < 10^v ∧ (P+1)*10^d ≤ b^a) ∨ (10^v < b^u ∧ b^a < P*10^d)) := by
    rcases cmp with h|h
    · refine ⟨N+P+2,0,by omega,Or.inl ⟨h,?_⟩⟩
      rw [pow_zero,mul_one]
      have := Nat.lt_pow_self hb (n := N+P+2)
      omega
    · obtain ⟨d,hd⟩ := pow_unbounded_of_one_lt (b^(N+1)) (by decide : 1 < (10:ℕ))
      exact ⟨N+1,d,by omega,Or.inr ⟨h,hd.trans_le (Nat.le_mul_of_pos_left _ hp)⟩⟩
  obtain ⟨i,h1,h2⟩ := cross (b^u) (10^v) P (b^a) (10^d)
    (by positivity) (by positivity) (by positivity) (by positivity) hi lo start
  refine ⟨a+u*i,d+v*i,by omega,?_⟩
  rw [pow_add,pow_mul,pow_add,pow_mul]
  exact le_antisymm (Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (by positivity)).mpr h2))
    ((Nat.le_div_iff_mul_le (by positivity)).mpr h1)

-- Leave room for all possible carries from multiplication by b.
private lemma robust (b C : ℕ) (hb : 1 < b) (hu : b%10 ≠ 0) :
    ∃ P : ℕ, 0 < P ∧ ∀ c < b,
      (Nat.digits 10 (b*P+c)).sum + C < (Nat.digits 10 P).sum := by
  obtain ⟨p,hp,h⟩ := loss b (C + ∑ i ∈ range b, (Nat.digits 10 i).sum) hb hu
  obtain ⟨t,ht⟩ := pow_unbounded_of_one_lt b (by decide : 1 < (10:ℕ))
  refine ⟨p*10^t,by positivity,?_⟩
  intro c hc
  have sm := single_le_sum (f := fun i => (Nat.digits 10 i).sum)
    (fun i _ => Nat.zero_le _) (mem_range.mpr hc)
  have e : (Nat.digits 10 (p*10^t)).sum = (Nat.digits 10 p).sum := by
    simpa using join10 p t 0 (by positivity)
  rw [← mul_assoc,join10 _ _ _ (hc.trans ht),e]
  omega

private lemma parts (x j : ℕ) : (Nat.digits 10 x).sum =
    (Nat.digits 10 (x / 10^j)).sum + (Nat.digits 10 (x % 10^j)).sum := by
  have h := join10 (x / 10^j) j (x % 10^j) (Nat.mod_lt _ (by positivity))
  rw [mul_comm,Nat.div_add_mod] at h
  exact h

private lemma carry (b x j P : ℕ) (hb : 1 < b) (e : x/10^j = P) :
    ∃ c < b, b*x/10^j = b*P+c := by
  have h : b*x = 10^j*(b*P) + b*(x%10^j) := by
    rw [← e, mul_left_comm (10^j) b,← mul_add,Nat.div_add_mod]
  refine ⟨b*(x%10^j)/10^j,?_,?_⟩
  · apply (Nat.div_lt_iff_lt_mul (by positivity)).mpr
    exact Nat.mul_lt_mul_of_pos_left (Nat.mod_lt _ (by positivity)) (by omega)
  · rw [h,Nat.mul_add_div (by positivity)]

-- The cutoff A allows the averaging box to include a known prefix hit.
-- No quantitative equidistribution estimate for prefixes is needed.
private lemma drops (b C D : ℕ) (hb : 1 < b) (hu : b%10 ≠ 0)
    (avg : ∀ P : ℕ, 0 < P → ∀ N A : ℕ, ∃ M : ℕ, N+A < M ∧
    let E := (Ico N M ×ˢ range M).filter fun z => b^z.1 / 10^z.2 = P
    (∑ z ∈ E, (Nat.digits 10 (b^(z.1+1) % 10^z.2)).sum) ≤
      ∑ z ∈ E, ((Nat.digits 10 (b^z.1 % 10^z.2)).sum + C)) :
    Set.Infinite {k : ℕ | (Nat.digits 10 (b^(k+1))).sum + D < (Nat.digits 10 (b^k)).sum} := by
  obtain ⟨P,hP,h⟩ := robust b (C+D) hb hu
  apply Set.infinite_iff_exists_gt.mpr
  intro n
  obtain ⟨k,j,hk,hj⟩ := prefix_hit b P n hb hu hP
  obtain ⟨M,hm,mn⟩ := avg P hP (n+1) (k+j)
  let E := (Ico (n+1) M ×ˢ range M).filter fun z => b^z.1 / 10^z.2 = P
  have ne : E.Nonempty := ⟨(k,j),mem_filter.mpr ⟨mem_product.mpr
    ⟨mem_Ico.mpr ⟨hk,by change k < M; omega⟩,mem_range.mpr (by change j < M; omega)⟩,hj⟩⟩
  have good : ∃ z ∈ E, (Nat.digits 10 (b^(z.1+1) % 10^z.2)).sum ≤
      (Nat.digits 10 (b^z.1 % 10^z.2)).sum + C := by
    by_contra! hbad
    exact (not_lt_of_ge mn) (sum_lt_sum_of_nonempty ne hbad)
  obtain ⟨⟨i,t⟩,mem,ok⟩ := good
  obtain ⟨box,he⟩ := mem_filter.mp mem
  have ni : n < i := (mem_Ico.mp (mem_product.mp box).1).1
  change b^i/10^t = P at he
  change (Nat.digits 10 (b^(i+1) % 10^t)).sum ≤ (Nat.digits 10 (b^i % 10^t)).sum + C at ok
  obtain ⟨c,hc,ec⟩ := carry b (b^i) t P hb he
  have hp := h c hc
  refine ⟨i,?_,ni⟩
  change (Nat.digits 10 (b^(i+1))).sum + D < (Nat.digits 10 (b^i)).sum
  rw [parts (b^(i+1)) t,parts (b^i) t,he]
  rw [← pow_succ'] at ec
  rw [ec]
  omega

/-- Bounded upper mean change in the low j digits on each decimal prefix,
uniformly in the prefix, for bases coprime to ten. -/
def H1 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a^12) → b%10 = 1 → b%9 = 1 →
  ∃ C : ℕ, ∀ P : ℕ, 0 < P → ∀ N A : ℕ, ∃ M : ℕ, N+A < M ∧
    let E := (Ico N M ×ˢ range M).filter fun z => b^z.1 / 10^z.2 = P
    (∑ z ∈ E, (Nat.digits 10 (b^(z.1+1) % 10^z.2)).sum) ≤
      ∑ z ∈ E, ((Nat.digits 10 (b^z.1 % 10^z.2)).sum + C)

/-- Same estimate when the last digit is five or six. Here the low
digits are affected by growing powers of five or two, respectively. -/
def H2 : Prop :=
  ∀ b : ℕ, (∃ a : ℕ, 3 ≤ a ∧ b = a^12) → (b%10 = 5 ∨ b%10 = 6) → b%9 = 1 →
  ∃ C : ℕ, ∀ P : ℕ, 0 < P → ∀ N A : ℕ, ∃ M : ℕ, N+A < M ∧
    let E := (Ico N M ×ˢ range M).filter fun z => b^z.1 / 10^z.2 = P
    (∑ z ∈ E, (Nat.digits 10 (b^(z.1+1) % 10^z.2)).sum) ≤
      ∑ z ∈ E, ((Nat.digits 10 (b^z.1 % 10^z.2)).sum + C)

theorem main : H1 → H2 → OMA.R_mo_211283_R1.H1 := by
  intro h1 h2 b ha hd h9
  have hb : 1 < b := by
    obtain ⟨a,ha,rfl⟩ := ha
    simpa using Nat.pow_lt_pow_right (show 1 < a by omega) (show 0 < 12 by decide)
  rcases hd with h|h
  · obtain ⟨C,hC⟩ := h1 b ha h h9
    simpa using drops b C 0 hb (by omega) hC
  · obtain ⟨C,hC⟩ := h2 b ha h h9
    simpa using drops b C 0 hb (by omega) hC

end OMA.R_mo_211283_R1_H1_R2
