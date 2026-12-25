import OMAReductions.R_oeis_a402459_R1

-- Reduction oeis-a402459.R1.H2.R2 of step oeis-a402459.R1.H2
-- Credit: @Falcury

namespace OMA.R_oeis_a402459_R1_H2_R2

/-! A rational approximation obstruction at every length above 128.
Write 3^L = u T² with u = 1 or 3. If the smaller factor d is
close to bT/a, then x²/3^L is close to (u a² - 2 b²)²/(16 u a² b²).
For small a the first 24 ternary digits are stable and decisive. -/

lemma linear_error (u a b x d e t : ℤ)
    (hu : 1 ≤ u ∧ u ≤ 3) (ha : 1 ≤ a ∧ a ≤ 120) (hb : 1 ≤ b ∧ b ≤ 120)
    (ht : 3^64 ≤ t) (hx : 0 ≤ x) (hd : 0 ≤ d)
    (eq : 2*d*e+1 = u*t^2) (ex : e = d+2*x) (ed : e < 6*d) (de : 4*d < e)
    (dist : |b*t-a*d| * 3^43 ≤ t) :
    |3^24 * ((4*a*b*x)^2 - ((u*a*a-2*b*b)*t)^2)| < t^2 := by
  have ht' : 0 < t := by omega
  have dt : d < t := by
    by_contra! h
    nlinarith [mul_le_mul_of_nonneg_right hu.2 (sq_nonneg t),
      mul_le_mul_of_nonneg_left de.le hd, sq_le_sq₀ ht'.le hd |>.mpr h]
  have he : 0 ≤ e := by omega
  have he' : e ≤ 6*t := by omega
  have hx' : x ≤ 3*t := by omega
  have ap : 0 ≤ a := by omega
  have bp : 0 ≤ b := by omega
  have up : 0 ≤ u := by omega
  have bound : |a*e+b*t| ≤ 840*t := by
    rw [abs_of_nonneg (by positivity)]
    calc
      _ ≤ 120*(6*t)+120*t := by gcongr <;> omega
      _ = _ := by ring
  have aa : a^2 ≤ 14400 := by nlinarith [ha.2]
  have err : |4*a*b*x-(u*a*a-2*b*b)*t| * 3^43 ≤ 2000*t := by
    apply le_of_mul_le_mul_right _ ht'
    rw [mul_right_comm _ (3^43), ← show |(4*a*b*x-(u*a*a-2*b*b)*t)*t| = |4*a*b*x-(u*a*a-2*b*b)*t| * t by rw [abs_mul,abs_of_pos ht']]
    have ident : (4*a*b*x-(u*a*a-2*b*b)*t)*t = 2*(b*t-a*d)*(a*e+b*t)-a^2 := by
      linear_combination a^2 * eq - 2*a*b*t * ex
    rw [ident]
    refine le_trans (mul_le_mul_of_nonneg_right (abs_sub _ _) (by positivity)) ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg a), abs_of_pos (by decide : (0:ℤ) < 2)]
    calc
      _ = 2*(|b*t-a*d| * 3^43)* |a*e+b*t| + a^2*3^43 := by ring
      _ ≤ 2*t*(840*t)+14400*3^43 := by gcongr
      _ ≤ _ := by nlinarith only [ht, show t ≤ t*t by nlinarith]
  have big : |4*a*b*x+(u*a*a-2*b*b)*t| ≤ 250000*t := by
    have ub : 4*a*b*x + u*a*a*t ≤ 4*120*120*(3*t) + 3*120*120*t := by gcongr <;> omega
    have lb : 2*b*b*t ≤ 2*120*120*t := by gcongr <;> omega
    rw [abs_le]
    constructor <;> linarith [show 0 ≤ 4*a*b*x by positivity, show 0 ≤ u*a*a*t by positivity,
      show 0 ≤ 2*b*b*t by positivity]
  rw [sq_sub_sq, abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℤ)<3^24)]
  apply lt_of_mul_lt_mul_right _ (by positivity : (0:ℤ) ≤ 3^43)
  rw [mul_assoc, mul_assoc (|4*a*b*x+(u*a*a-2*b*b)*t|)]
  calc
    _ ≤ 3^24 * (250000*t*(2000*t)) := by gcongr
    _ < _ := by nlinarith only [sq_pos_of_pos ht']

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/c8c54f13ed2e2d47430b6ee2940f9b766ae1cdb5/proofs/OeisA259667.conjecture_2.R2.H1.lean#L5-L23 (via LTS Wiki)
theorem mem_of : ∀ i x : ℕ, x / 3 ^ i % 3 = 2 → 2 ∈ Nat.digits 3 x
  | 0, x, h => by
    have hx : x % 3 = 2 := by simpa using h
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at hx
      · exact h0
    rw [Nat.digits_def' (by norm_num) hx0, hx]
    exact List.mem_cons_self
  | i + 1, x, h => by
    have h' : x / 3 / 3 ^ i % 3 = 2 := by
      rwa [Nat.div_div_eq_div_mul, ← pow_succ']
    have ih := mem_of i (x / 3) h'
    have hx0 : 0 < x := by
      rcases Nat.eq_zero_or_pos x with h0 | h0
      · subst h0; simp at h
      · exact h0
    rw [Nat.digits_def' (by norm_num) hx0]
    exact List.mem_cons_of_mem _ ih

lemma stable (P D X t u : ℕ) (pd : 0 < D) (pu : 0 < u) (rem : 0 < P % D)
    (close1 : P*t^2 < 3^24*X*(D/u)+t^2)
    (close2 : 3^24*X*(D/u) < P*t^2+t^2)
    (dvd : u ∣ D) :
    3^24 * X / (u*t^2) = P / D := by
  have h1 := Nat.mul_lt_mul_of_pos_left close1 pu
  have h2 := Nat.mul_lt_mul_of_pos_left close2 pu
  have e : u*(3^24*X*(D/u)) = 3^24*X*D := by
    rw [mul_left_comm,Nat.mul_div_cancel' dvd]
  rw [mul_add,e] at h1 h2
  have bot : P / D * D + 1 ≤ P := by
    have := Nat.mod_add_div P D
    rw [mul_comm D] at this
    omega
  have top : P + 1 ≤ (P / D + 1)*D := by
    have := Nat.mod_add_div P D
    rw [mul_comm D] at this
    rw [add_mul,one_mul]
    have := Nat.mod_lt P pd
    omega
  apply Nat.div_eq_of_lt_le
  · apply Nat.le_of_mul_le_mul_right _ pd
    have h := Nat.mul_le_mul_right (u*t^2) bot
    nlinarith only [h,h1]
  · apply lt_of_mul_lt_mul_right _ (Nat.zero_le D)
    have h := Nat.mul_le_mul_right (u*t^2) top
    nlinarith only [h,h2]

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 4096 in
lemma table (u a b : ℕ) (hu : u = 1 ∨ u = 3)
    (ha : a ≤ 120) (hb : b ≤ a) (bp : 0 < b) :
    let D := u*(4*a*b)^2
    let P := 3^24 * ((u*a*a)^2 + (2*b*b)^2 - 2*(u*a*a)*(2*b*b))
    0 < P % D ∧ (P / D < 3^23 ∨ 3^24 ≤ P / D ∨
      ∃ i : Fin 24, P / D / 3^i.val % 3 = 2) := by
  have check : ∀ z : Bool, ∀ c : Fin 121, ∀ j : Fin c.val,
      let a := c.val
      let b := j.val+1
      let u : ℕ := if z then 3 else 1
      let D := u*(4*a*b)^2
      let P := 3^24 * ((u*a*a)^2 + (2*b*b)^2 - 2*(u*a*a)*(2*b*b))
      0 < P % D ∧ (P / D < 3^23 ∨ 3^24 ≤ P / D ∨
        ∃ i : Fin 24, P / D / 3^i.val % 3 = 2) := by
    decide +kernel
  obtain _ | b := b
  · omega
  rcases hu with rfl | rfl
  · exact check false ⟨a,by omega⟩ ⟨b,hb⟩
  · exact check true ⟨a,by omega⟩ ⟨b,hb⟩

lemma forbidden (L u t d e x a b : ℕ) (hu : u = 1 ∨ u = 3)
    (ht : 3^64 ≤ t) (factor : 3^L = u*t^2) (hl : 128 < L)
    (eq : 2*d*e+1 = u*t^2) (de : 4*d < e) (ed : e < 6*d) (ex : e = d+2*x)
    (len : (Nat.digits 3 (x*x)).length = L)
    (ha : a ≤ 120) (hb : b ≤ a) (bp : 0 < b)
    (dist : |(b:ℤ)*t-a*d| * 3^43 ≤ t) :
    2 ∈ Nat.digits 3 (x*x) := by
  let D := u*(4*a*b)^2
  let P := 3^24 * ((u*a*a)^2 + (2*b*b)^2 - 2*(u*a*a)*(2*b*b))
  have small := linear_error u a b x d e t (by omega) (by omega) (by omega)
    (by exact_mod_cast ht) (by omega) (by omega) (by exact_mod_cast eq)
    (by exact_mod_cast ex) (by exact_mod_cast ed) (by exact_mod_cast de) dist
  have up : 0 < u := by omega
  have ap : 0 < a := by omega
  have pd : 0 < D := by unfold D; positivity
  have du : D/u = (4*a*b)^2 := Nat.mul_div_cancel_left _ up
  have pe : (P : ℤ) = 3^24 * ((u:ℤ)*a*a-2*b*b)^2 := by
    have sub : 2*(u*a*a)*(2*b*b) ≤ (u*a*a)^2 + (2*b*b)^2 := by
      nlinarith [sq_nonneg ((u:ℤ)*a*a - 2*b*b)]
    unfold P
    rw [Nat.cast_mul, Nat.cast_sub sub]
    push_cast
    ring
  obtain ⟨rem, cases⟩ := table u a b hu ha hb bp
  have pref : 3^24 * (x*x) / (u*t^2) = P / D := by
    apply stable P D _ t u pd up rem _ _ (dvd_mul_right _ _)
    · rw [du]
      zify
      rw [pe]
      linarith only [(abs_lt.mp small).1]
    · rw [du]
      zify
      rw [pe]
      linarith only [(abs_lt.mp small).2]
  rw [← factor, show L = 24+(L-24) by omega, pow_add, Nat.mul_div_mul_left _ _ (by positivity)] at pref
  change P/D < 3^23 ∨ 3^24 ≤ P/D ∨ ∃ i : Fin 24, P/D/3^i.val%3 = 2 at cases
  rw [← pref] at cases
  rcases cases with low | high | ⟨i,hi⟩
  · have xp : x*x ≠ 0 := by intro h; rw [h] at len; simp at len; omega
    have h := Nat.base_pow_length_digits_le 3 (x*x) (by decide) xp
    rw [len,show L = 24+(L-24) by omega,pow_add] at h
    have ll := (Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^(L-24))).mp low
    omega
  · have h := Nat.lt_base_pow_length_digits (b:=3) (m:=x*x) (by decide)
    rw [len,show L = 24+(L-24) by omega,pow_add] at h
    exact ((Nat.div_lt_iff_lt_mul (by positivity : 0 < 3^(L-24))).mpr h).not_ge high |>.elim
  · apply mem_of (L-24+i.val)
    rwa [pow_add,← Nat.div_div_eq_div_mul]

lemma cross (t d e : ℕ) (ht : 3^64 ≤ t) (eq : 2*d*e+1 = t^2)
    (de : 4*d < e) (ed : e < 6*d)
    (far : ∀ a b : ℕ, a ≤ 120 → b ≤ a → 0 < b → (t : ℤ) < |(b:ℤ)*t-a*d| * 3^43)
    (U c b : ℕ) (lo : t ≤ U+1) (hi : U ≤ t+1)
    (bp : 0 < b) (link : c*d = b*U) : 120 < c ∧ 30 < b := by
  have dt : d ≤ U := by
    by_contra! h
    have le : t ≤ d := by omega
    nlinarith [Nat.mul_le_mul_left d de.le,Nat.pow_le_pow_left le 2]
  have td : U < 4*d := by
    by_contra! h
    have pd : 0 < d := by omega
    have h' : (4*d)^2 ≤ (t+1)^2 := Nat.pow_le_pow_left (h.trans hi) 2
    have t4 : t ≤ 4*d := by
      by_contra! g
      nlinarith [Nat.mul_le_mul_left d ed.le,Nat.pow_le_pow_left g.le 2]
    nlinarith [Nat.mul_le_mul_left d ed.le, Nat.mul_le_mul_left d (show 4 ≤ d by omega)]
  have bc : b ≤ c := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < d by omega)
    rw [link]
    exact Nat.mul_le_mul_left _ dt
  have cc : 120 < c := by
    by_contra! small
    have f := far c b small bc bp
    have h : (c:ℤ)*d = (b:ℤ)*U := by exact_mod_cast link
    rw [h,← mul_sub,abs_mul,abs_of_nonneg (Int.natCast_nonneg b)] at f
    have hu : |(t:ℤ)-U| ≤ 1 := abs_le.mpr (by omega)
    have bound := mul_le_mul_of_nonneg_left hu (Int.natCast_nonneg b)
    omega
  have cb : c < b*4 := by
    apply lt_of_mul_lt_mul_right _ (Nat.zero_le d)
    rw [link, mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left td bp
  exact ⟨cc,by omega⟩

lemma even_split (t d e : ℕ) (ht : 3^64 ≤ t) (eq : 2*d*e+1 = t^2)
    (de : 4*d < e) (ed : e < 6*d)
    (far : ∀ a b : ℕ, a ≤ 120 → b ≤ a → 0 < b → (t : ℤ) < |(b:ℤ)*t-a*d| * 3^43) :
    ∃ a b c r : ℕ, 30 < a ∧ 30 < b ∧ 120 < c ∧ 120 < r ∧
      a*c+1 = t ∧ b*r = t+1 ∧ d = a*b ∧ 2*e = c*r := by
  have tm : t-1+1 = t := by omega
  have factor : (t-1)*(t+1) = 2*d*e := by nlinarith [congrArg (fun z => z*t) tm]
  obtain ⟨a,b,⟨c,hc⟩,⟨r,hr⟩,ab⟩ :=
    exists_dvd_and_dvd_of_dvd_mul (show d ∣ (t-1)*(t+1) from ⟨2*e, by rw [factor]; ring⟩)
  have pd : 0 < d := by omega
  have pp := Nat.pos_of_mul_pos_right (show 0 < a*b by omega)
  have pq := Nat.pos_of_mul_pos_left (show 0 < a*b by omega)
  obtain ⟨cc,bb⟩ := cross t d e ht eq de ed far (t-1) c b (by omega) (by omega) pq
    (by rw [ab,hc]; ring)
  obtain ⟨rr,aa⟩ := cross t d e ht eq de ed far (t+1) r a (by omega) le_rfl pp
    (by rw [ab,hr]; ring)
  refine ⟨a,b,c,r,aa,bb,cc,rr,by omega,hr.symm,ab,?_⟩
  apply Nat.mul_left_cancel pd
  calc d*(2*e) = (t-1)*(t+1) := by rw [factor]; ring
       _ = d*(c*r) := by rw [hc,hr,ab]; ring

lemma odd_six (m d e x : ℕ) (eq : 2*d*e+1 = 3*(3^m)^2) (ex : e = d+2*x) :
    6 ∣ x := by
  have pow : (3^m)^2 % 8 = 1 := by
    clear eq
    induction m with
    | zero => decide
    | succ m ih => rw [pow_succ 3 m, mul_pow]; omega
  rw [mul_assoc] at eq
  have residue : d*e % 12 = 1 := by omega
  have check : ∀ a b : Fin 12, a.val*b.val % 12 = 1 → a.val = b.val := by decide
  have h : d%12 = e%12 := check ⟨d%12,by omega⟩ ⟨e%12,by omega⟩ (by
    change d%12*(e%12)%12 = 1
    rwa [← Nat.mul_mod])
  omega

/-- Even lengths require two large factors from each of the neighbouring
numbers 3^m - 1 and 3^m + 1. -/
def H1 : Prop :=
  ∀ m a b c r x : ℕ, 64 < m →
    30 < a → 30 < b → 120 < c → 120 < r →
    a*c + 1 = 3^m → b*r = 3^m + 1 →
    8*(a*b) < c*r → c*r < 12*(a*b) → c*r = 2*(a*b+2*x) →
    (∀ i j : ℕ, i ≤ 120 → j ≤ i → 0 < j →
      (3:ℤ)^m < |(j:ℤ)*3^m-i*(a*b:ℕ)| * 3^43) →
    (Nat.digits 3 (x*x)).length = 2*m → 2 ∈ Nat.digits 3 (x*x)

/-- Odd lengths require a root divisible by six, with d away from
every small rational multiple of 3^m. -/
def H2 : Prop :=
  ∀ m d y : ℕ, 64 ≤ m →
    2*d*(d+12*y)+1 = 3*(3^m)^2 →
    4*d < d+12*y → d+12*y < 6*d →
    (∀ i j : ℕ, i ≤ 120 → j ≤ i → 0 < j →
      (3:ℤ)^m < |(j:ℤ)*3^m-i*d| * 3^43) →
    (Nat.digits 3 (36*(y*y))).length = 2*m+1 → 2 ∈ Nat.digits 3 (36*(y*y))

theorem main : H1 → H2 → OMA.R_oeis_a402459_R1.H2 := by
  intro even odd L d e x hl h de ed ex len
  by_contra miss
  let m := L / 2
  have hm : 64 ≤ m := by unfold m; omega
  have ht := Nat.pow_le_pow_right (by decide : 0 < 3) hm
  have he : 2*d*e + 1 = 3^L := by
    have div : 2 ∣ 3^L-1 := by
      have hodd : Odd (3^L : ℕ) := (by decide : Odd (3:ℕ)).pow
      obtain ⟨i,hi⟩ := hodd
      omega
    have hp : 0 < 3^L := by positivity
    rw [mul_assoc, h, Nat.mul_div_cancel' div]
    omega
  have far (u : ℕ) (hu : u=1 ∨ u=3) (factor : 3^L = u*(3^m)^2) :
      ∀ a b : ℕ, a ≤ 120 → b ≤ a → 0 < b →
        (3:ℤ)^m < |(b:ℤ)*3^m-a*d| * 3^43 := by
    intro a b ha hb bp
    by_contra! near
    apply miss
    refine forbidden L u (3^m) d e x a b hu ht factor hl (he.trans factor) de ed ex len ha hb bp ?_
    push_cast
    exact near
  rcases (by unfold m; omega : L = 2*m ∨ L = 2*m+1) with le | lo
  · have factor : 3^L = 1*(3^m)^2 := by rw [le,mul_comm 2 m,pow_mul,one_mul]
    have eq := he.trans factor
    rw [one_mul] at eq
    have f := far 1 (Or.inl rfl) factor
    obtain ⟨a,b,c,r,ha,hb,hc,hr,ac,br,ab,cr⟩ :=
      even_split (3^m) d e ht eq de ed (by push_cast; exact f)
    apply miss
    apply even m a b c r x (by omega) ha hb hc hr ac br (by omega) (by omega) (by omega)
    · rw [← ab]; exact f
    · exact len.trans le
  · have factor : 3^L = 3*(3^m)^2 := by rw [lo,pow_succ',mul_comm 2 m,pow_mul]
    have eq := he.trans factor
    obtain ⟨y,rfl⟩ := odd_six m d e x eq ex
    rw [show 6*y*(6*y) = 36*(y*y) by ring] at len miss
    rw [show e = d+12*y by omega] at eq
    exact miss (odd m d y hm eq (by omega) (by omega) (far 3 (Or.inr rfl) factor) (len.trans lo))

end OMA.R_oeis_a402459_R1_H2_R2
