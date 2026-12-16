import OMAReductions.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1

-- Reduction Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H3.R1.H2.R1 of step Erdos1052.erdos_1052.R2.H1.R3.H2.R3.H3.R2.H3.R1.H2
-- Credit: @Falcury

namespace OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1_H2_R1

/-!
# A uniform one-sided separation theorem for arbitrary prime chains

The modular reversal idea for a power-of-two chain comes from @parton69,
https://github.com/lefttosolve2/open-math-agents/blob/15ab0de00c58c3d206716cb381649ac456d987e3/reductions/Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H2.R1.H4.R2.H1.R1.H1.R3.lean.
Here the integer multipliers need not be powers of two. We instead stabilize
the small divisors of the accumulated numerator.
-/
open Finset

lemma stabilize {B : ℕ → ℕ} (dv : ∀ i, B i ∣ B (i+1)) (M : ℕ) :
    ∃ N : ℕ, ∀ i ≥ N, ∀ j ≥ N, ∀ d ≤ M, d ∣ B i → d ∣ B j := by
  let S (i : ℕ) := (range (M+1)).filter (· ∣ B i)
  have f : (Set.range S).Finite := (finite_toSet (range (M+1)).powerset).subset (by
    rintro _ ⟨i,rfl⟩
    exact mem_powerset.mpr (filter_subset _ _))
  obtain ⟨t,⟨N,rfl⟩,max⟩ := Set.Finite.exists_maximalFor id _ f (Set.range_nonempty S)
  have eq (i : ℕ) (hi : N ≤ i) : S i = S N := by
    have d : B N ∣ B i := by
      induction i, hi using Nat.le_induction with
      | base => exact dvd_refl _
      | succ i _ ih => exact dvd_trans ih (dv i)
    have sub : S N ⊆ S i := by
      intro x hx
      obtain ⟨ha,hb⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨ha,dvd_trans hb d⟩
    exact Subset.antisymm (max (Set.mem_range_self i) sub) sub
  refine ⟨N,?_⟩
  intro i hi j hj d hd h
  have hh : d ∈ S i := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
  rw [eq i hi, ← eq j hj] at hh
  exact (mem_filter.mp hh).2

lemma reverse_factor {A p u v r d e : ℕ}
    (pr : p.Prime) (pd : d < p) (ad : 0 < d)
    (hu : A*p = u+d)
    (ge : A.gcd v ∣ e)
    (t : ℕ) (eq : t*d = r*e) (sub : r*(A.gcd v) ∣ u) :
    r*(A.gcd v) ∣ t*(A.gcd u) := by
  have cop : p.Coprime u := by
    apply pr.coprime_iff_not_dvd.mpr
    intro h
    have h' : p ∣ d := by
      have hh := Nat.dvd_sub (dvd_mul_left p A) h
      rwa [hu,Nat.add_sub_cancel_left] at hh
    exact pd.not_ge (Nat.le_of_dvd ad h')
  have dd : r*(A.gcd v) ∣ t*d := eq.symm ▸ mul_dvd_mul_left r ge
  have g : r*(A.gcd v) ∣ (t*(A*p)).gcd (t*u) := by
    rw [hu,mul_add]
    exact Nat.dvd_gcd (dvd_add (dvd_mul_of_dvd_right sub _) dd) (dvd_mul_of_dvd_right sub _)
  rwa [Nat.gcd_mul_left,cop.gcd_mul_right_cancel] at g

set_option maxHeartbeats 1300000 in
theorem no_infinite (A : ℕ) (ha : 0 < A) (p B r : ℕ → ℕ)
    (prime : ∀ i, (p i).Prime) (hstep : ∀ i, p (i+1)+1 = r i*p i)
    (mul : ∀ i, B (i+1) = r i*B i)
    (hi : ∀ i, B i < A*p i) (lo : ∀ i, A*p i ≤ B i+A) : False := by
  let d i := A*p i - B i
  have pos i : 0 < d i := Nat.sub_pos_of_lt (hi i)
  have lim i : d i ≤ A := Nat.sub_le_iff_le_add'.mpr (lo i)
  have bal i : A*p i = B i+d i := (Nat.add_sub_of_le (hi i).le).symm
  have rel i : d (i+1)+A = r i*d i := by
    have e := congrArg (A * ·) (hstep i)
    rw [mul_add,mul_one,mul_left_comm A,bal i,bal (i+1),mul i,mul_add] at e
    omega
  have rp i : 2 ≤ r i := by
    have h := rel i
    by_contra! h'
    have h'' : r i ≤ 1 := by omega
    nlinarith only [h,lim i,pos (i+1),Nat.mul_le_mul_right (d i) h'']
  have rb i : r i ≤ 2*A := by nlinarith [rel i,lim (i+1),pos i]
  have inc : StrictMono p := strictMono_nat_of_lt_succ fun i => by
    nlinarith [rp i,hstep i,(prime i).two_le]
  have dvd (i) : B i ∣ B (i+1) := by rw [mul]; exact dvd_mul_left _ _
  obtain ⟨N,hn⟩ := stabilize dvd (2*A*A)
  let m := N+2*A+1
  have pm : 2*A < p m := by have : m ≤ p m := inc.id_le m; unfold m at *; omega
  -- On this tail even the product of a multiplier and the common gcd
  -- divides every numerator, regardless of the ordering of i and j.
  have sub (i j) (ii : m ≤ i) (jj : m ≤ j) : r j * (A.gcd (B j)) ∣ B i := by
    apply hn (j+1) (by unfold m at *; omega) i (by unfold m at *; omega)
    · exact Nat.mul_le_mul (rb j) (Nat.gcd_le_left _ ha)
    rw [mul]
    exact mul_dvd_mul_left _ (Nat.gcd_dvd_right _ _)
  have back (i j) (ii : m ≤ i) (jj : m ≤ j) (de : d (i+1) = d (j+1)) :
      r j ∣ r i := by
    have cg (u v) (uu : m ≤ u) (vv : m ≤ v) : A.gcd (B u) ∣ A.gcd (B v) :=
      Nat.dvd_gcd (Nat.gcd_dvd_left _ _) (dvd_trans (dvd_mul_left _ _) (sub v u vv uu))
    have same := Nat.dvd_antisymm (cg i j ii jj) (cg j i jj ii)
    have ps : d i < p i := (lim i).trans_lt ((show A < p m by omega).trans_le (inc.monotone ii))
    have gd : A.gcd (B j) ∣ d j := Nat.dvd_sub
      (dvd_mul_of_dvd_left (Nat.gcd_dvd_left _ _) _) (Nat.gcd_dvd_right _ _)
    have dd := reverse_factor (prime i) ps (pos i) (bal i) gd (r i)
      (by rw [← rel,← rel,de]) (sub i j ii jj)
    rw [same] at dd
    exact Nat.dvd_of_mul_dvd_mul_right (Nat.gcd_pos_of_pos_left _ ha) dd
  -- Equal states propagate backwards to the index m of the modulus.
  have clash (i : ℕ) : ∀ j, m ≤ i → i < j → d i = d j → p i ≡ p j [MOD p m] → False := by
    induction i with
    | zero => intro j h; unfold m at h; omega
    | succ i ih =>
      intro j ii ij he eq
      by_cases first : i+1 = m
      · rw [first] at eq
        have h : p m ∣ p j := Nat.modEq_zero_iff_dvd.mp
          (eq.symm.trans (Nat.modEq_zero_iff_dvd.mpr (dvd_refl _)))
        exact (inc (show m < j by omega)).ne ((Nat.prime_dvd_prime_iff_eq (prime m) (prime j)).mp h)
      cases j with
      | zero => omega
      | succ j =>
        have same := Nat.dvd_antisymm (back j i (by omega) (by omega) he.symm)
          (back i j (by omega) (by omega) he)
        have rel' := rel i
        rw [he,rel j,← same] at rel'
        have e := eq.add_right 1
        rw [hstep i,hstep j,← same] at e
        have cop : (p m).Coprime (r i) := (prime m).coprime_iff_not_dvd.mpr
          (fun h => (lt_of_le_of_lt (rb i) pm).not_ge (Nat.le_of_dvd (by have := rp i;omega) h))
        exact ih j (by omega) (by omega) (Nat.eq_of_mul_eq_mul_left
          (by have := rp i; omega) rel'.symm) (Nat.ModEq.cancel_left_of_coprime cop e)
  let state (i : ℕ) : Fin (A+1) × Fin (p m) :=
    (⟨d (m+i),Nat.lt_succ_of_le (lim _)⟩,⟨p (m+i) % p m,Nat.mod_lt _ (prime m).pos⟩)
  obtain ⟨i,j,ne,e⟩ := Finite.exists_ne_map_eq_of_infinite state
  have de : d (m+i) = d (m+j) := congrArg (fun x => x.1.val) e
  have eq : p (m+i) ≡ p (m+j) [MOD p m] := congrArg (fun x : Fin (A+1) × Fin (p m) => x.2.val) e
  rcases ne.lt_or_gt with h|h
  · exact clash _ _ (by omega) (by omega) de eq
  · exact clash _ _ (by omega) (by omega) de.symm eq.symm

lemma enlarge {k m T L : ℕ} (h : (k+1)*T ≤ k*L) (km : k ≤ m) :
    (m+1)*T ≤ m*L := by
  by_cases lt : L < T
  · nlinarith
  obtain ⟨s,rfl⟩ := Nat.exists_eq_add_of_le km
  nlinarith [Nat.mul_le_mul_left s (le_of_not_gt lt)]

lemma uniform {P : ℕ → ℕ → Prop} (n : ℕ)
    (mono : ∀ i k m, k ≤ m → P i k → P i m)
    (ok : ∀ i, ∃ k, P i k) : ∃ k, ∀ i < n, P i k := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    obtain ⟨l,hl⟩ := ok n
    refine ⟨k+l, fun i h => ?_⟩
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|e
    · exact mono _ l _ (by omega) hl
    exact mono _ k _ (by omega) (hk i e)

set_option maxHeartbeats 2400000 in
theorem separation (A : ℕ) (u : ℕ × ℕ) (pr : u.1.Prime) :
  let Step (u v : ℕ × ℕ) : Prop :=
    v.1.Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ v.1+1 = r*u.1 ∧ v.2 = r*u.2
  let Reach := Relation.ReflTransGen Step
  let AtGap (A k : ℕ) (u : ℕ × ℕ) : Prop :=
    ∀ v, Reach u v → v.2 < A*v.1 → (k+1)*v.2 ≤ k*(A*v.1)
  let Good (A : ℕ) (u : ℕ × ℕ) : Prop := ∃ k, AtGap A k u
  Good A u := by
  intro Step Reach AtGap Good
  -- Outside the narrow strip a whole subtree has a common gap.
  have cone {A k : ℕ} {u : ℕ × ℕ} (h : (k+1)*u.2+k*A ≤ k*(A*u.1)) :
      AtGap A k u := by
    intro v hv lt
    clear lt
    suffices (k+1)*v.2+k*A ≤ k*(A*v.1) by omega
    induction hv with
    | refl => exact h
    | @tail a b _ e ih =>
      obtain ⟨_,r,rl,rp,rb⟩ := e
      rw [rb]
      have f := Nat.mul_le_mul_left r ih
      have g := congrArg (fun x => k*(A*x)) rp
      nlinarith only [f,g,Nat.mul_le_mul_right (k*A) rl]

  have above {A : ℕ} {u : ℕ × ℕ} (h : A*u.1 ≤ u.2) : Good A u := by
    refine ⟨0, fun v hv lt => False.elim (lt.not_ge ?_)⟩
    clear lt
    induction hv with
    | refl => exact h
    | @tail a b _ e ih =>
      obtain ⟨_,r,_,rp,rb⟩ := e
      rw [rb]
      nlinarith only [Nat.mul_le_mul_left r ih, Nat.mul_le_mul_left A (show b.1 ≤ r*a.1 by omega)]

  have narrow {A : ℕ} {u : ℕ × ℕ} (bad : ¬Good A u) :
      u.2 < A*u.1 ∧ A*u.1 ≤ u.2+A := by
    refine ⟨lt_of_not_ge (fun h => bad (above h)),?_⟩
    by_contra! h
    exact bad ⟨u.2,cone (by nlinarith [Nat.mul_le_mul_left u.2 (Nat.succ_le_of_lt h)])⟩

  have child {A : ℕ} {u : ℕ × ℕ} (bad : ¬Good A u) :
      ∃ v, Step u v ∧ ¬Good A v := by
    by_contra! h
    have lt := (narrow bad).1
    let P (r k : ℕ) := ∀ v, Step u v → v.1+1 = r*u.1 → v.2 = r*u.2 → AtGap A k v
    obtain ⟨k,hk⟩ := uniform (P:=P) (3*A)
      (fun _ _ _ le h v sv e b y vy lt' => enlarge (h v sv e b y vy lt') le) (by
        intro r
        by_cases exists_v : ∃ v, Step u v ∧ v.1+1 = r*u.1 ∧ v.2 = r*u.2
        · obtain ⟨v,sv,e,b⟩ := exists_v
          obtain ⟨l,hl⟩ := h v sv
          refine ⟨l,?_⟩
          intro w _ f g
          have : w = v := Prod.ext (by omega) (by omega)
          exact this.symm ▸ hl
        exact ⟨0,fun v sv e b => False.elim (exists_v ⟨v,sv,e,b⟩)⟩)
    apply bad
    refine ⟨k+3*u.2,?_⟩
    intro y uy hy
    rcases uy.cases_head with eq|⟨v,uv,vy⟩
    · subst y
      apply enlarge (k:=u.2) _ (by omega)
      rw [mul_comm (u.2+1)]
      exact Nat.mul_le_mul_left _ (Nat.succ_le_of_lt lt)
    obtain ⟨pr,r,rl,rp,rb⟩ := uv
    -- The unbounded fan of large multipliers shares a single bound.
    by_cases small : r < 3*A
    · exact enlarge (hk r small v ⟨pr,r,rl,rp,rb⟩ rp rb y vy hy) (by omega)
    apply enlarge (k:=3*u.2) _ (by omega)
    suffices AtGap A (3*u.2) v from this y vy hy
    apply cone
    rw [rb]
    have est : r*u.2+r ≤ A*v.1+A := by
      have := Nat.mul_le_mul_left r (Nat.succ_le_of_lt lt)
      nlinarith only [this,congrArg (A * ·) rp]
    nlinarith only [Nat.mul_le_mul_left (3*u.2) est,
      Nat.mul_le_mul_left u.2 (le_of_not_gt small)]

  by_contra bad
  have pos : 0 < A := Nat.pos_of_ne_zero (by intro h; have := (narrow bad).1; simp [h] at this)
  let X := {x : ℕ × ℕ // x.1.Prime ∧ ¬Good A x}
  have next (x : X) : ∃ y : X, Step x.val y.val := by
    obtain ⟨v,sv,bv⟩ := child x.property.2
    exact ⟨⟨v,sv.1,bv⟩,sv⟩
  choose f hf using next
  let x (i : ℕ) : X := f^[i] ⟨u,pr,bad⟩
  have sx (i : ℕ) : Step (x i).val (x (i+1)).val := by
    unfold x
    rw [Function.iterate_succ_apply']
    exact hf _
  choose r hr using fun i => (sx i).2
  exact no_infinite A pos (fun i => (x i).val.1) (fun i => (x i).val.2) r
    (fun i => (x i).property.1) (fun i => (hr i).2.1) (fun i => (hr i).2.2)
    (fun i => (narrow (x i).property.2).1) (fun i => (narrow (x i).property.2).2)

theorem chain_gap (A D : ℕ) :
    ∃ k : ℕ, ∀ (L : ℕ) (p : ℕ → ℕ), p 0 = 2 →
      (∀ i < L, (p (i+1)).Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ p (i+1)+1 = r*p i) →
      let w := ∏ i ∈ range L, (1 + 1 / (p (i+1) : ℚ))
      D*w < (A : ℚ) → (k+1 : ℚ)*(D*w) ≤ k*(A : ℚ) := by
  let Step (u v : ℕ × ℕ) : Prop :=
    v.1.Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ v.1+1 = r*u.1 ∧ v.2 = r*u.2
  obtain ⟨k,hk⟩ := separation A (2,2*D) Nat.prime_two
  refine ⟨k,?_⟩
  intro L p h0 hp w lt
  have move (l : ℕ) (hl : l ≤ L) :
      ∃ B, Relation.ReflTransGen Step (2,2*D) (p l,B) ∧ (p l).Prime ∧
        (B : ℚ) = D * (∏ i ∈ range l, (1 + 1 / (p (i+1) : ℚ))) * (p l : ℚ) := by
    induction l with
    | zero => rw [h0]; exact ⟨_,.refl,Nat.prime_two,by simp; ring⟩
    | succ i ih =>
      obtain ⟨B,h,_,hb⟩ := ih (by omega)
      obtain ⟨prime,r,rl,rp⟩ := hp i hl
      refine ⟨r*B,h.tail ⟨prime,r,rl,rp,rfl⟩,prime,?_⟩
      have nz : (p (i+1) : ℚ) ≠ 0 := by exact_mod_cast prime.ne_zero
      have e : (p (i+1) : ℚ)+1 = r*(p i : ℚ) := by exact_mod_cast rp
      rw [prod_range_succ,Nat.cast_mul,hb]
      generalize (∏ j ∈ range i, (1 + 1 / (p (j+1) : ℚ))) = x
      rw [mul_assoc (D : ℚ) (x * _),mul_assoc x,show (1+1/(p (i+1) : ℚ)) * p (i+1) =
        (p (i+1) : ℚ)+1 by field_simp,e]
      ring
  obtain ⟨B,h,prime,hb⟩ := move L le_rfl
  change (B : ℚ) = D * w * (p L : ℚ) at hb
  have pos : 0 < (p L : ℚ) := by exact_mod_cast prime.pos
  have lt' : B < A*p L := by
    have e := mul_lt_mul_of_pos_right lt pos
    rw [← hb] at e
    exact_mod_cast e
  have e : (k+1 : ℚ)*(B : ℚ) ≤ k*((A : ℚ)*p L) := by
    exact_mod_cast (show (k+1)*B ≤ k*(A*p L) from hk (p L,B) h lt')
  rw [hb,← mul_assoc,← mul_assoc (k : ℚ)] at e
  exact le_of_mul_le_mul_right e pos

lemma increase {w a : ℚ} {k m : ℕ} (h : (k+1 : ℚ)*w ≤ k*a)
    (lt : w < a) (km : k ≤ m) : (m+1 : ℚ)*w ≤ m*a := by
  have e : (k : ℚ) ≤ m := by exact_mod_cast km
  nlinarith [mul_le_mul_of_nonneg_left lt.le (sub_nonneg.mpr e)]

lemma large_factor {A D k q : ℕ} {x : ℚ}
    (hx : 0 ≤ x) (h : (k+1 : ℚ)*(D*x) ≤ k*(A : ℚ)) (large : 2*k+1 ≤ q) :
    (↑(2*k : ℕ)+1 : ℚ)*(D*(x*(1+1/(q : ℚ)))) ≤ ↑(2*k : ℕ)*(A : ℚ) := by
  have hq : 0 < (q : ℚ) := by exact_mod_cast (show 0 < q by omega)
  have e : 2*(k : ℚ)+1 ≤ q := by exact_mod_cast large
  push_cast
  calc
    _ = ((2*(k : ℚ)+1)*(1+1/(q : ℚ)))*(D*x) := by ring
    _ ≤ (2*((k : ℚ)+1))*(D*x) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      field_simp
      linarith
    _ ≤ _ := by linarith

set_option maxHeartbeats 1500000 in
theorem extra_gap (X : Set ℚ) (pos : ∀ x ∈ X, 0 ≤ x)
    (gap : ∀ A D : ℕ, ∃ k : ℕ, ∀ x ∈ X, D*x < (A : ℚ) → (k+1 : ℚ)*(D*x) ≤ k*(A : ℚ))
    (m A D : ℕ) :
    ∃ k : ℕ, ∀ x ∈ X, ∀ F : Finset ℕ, F.card ≤ m → ∀ g : ℕ → ℕ,
      let w := x * ∏ i ∈ F, (1 + 1 / (g i : ℚ))
      D*w < (A : ℚ) → (k+1 : ℚ)*(D*w) ≤ k*(A : ℚ) := by
  induction m generalizing A D with
  | zero =>
    obtain ⟨k,hk⟩ := gap A D
    refine ⟨k,?_⟩
    intro x hx F hf g
    have e := card_eq_zero.mp (Nat.eq_zero_of_le_zero hf)
    simpa [e] using hk x hx
  | succ m ih =>
    obtain ⟨k,hk⟩ := ih A D
    let P (q l : ℕ) := ∀ x ∈ X, ∀ F : Finset ℕ, F.card ≤ m → ∀ g : ℕ → ℕ,
      let w := x * ∏ i ∈ F, (1 + 1 / (g i : ℚ))
      ↑(D*(q+1) : ℕ)*w < (↑(A*q : ℕ) : ℚ) →
      (l+1 : ℚ)*(↑(D*(q+1) : ℕ)*w) ≤ l*(↑(A*q : ℕ) : ℚ)
    obtain ⟨l,hl⟩ := uniform (P:=P) (2*k+1)
      (fun q i j le h x hx F hf g lt => increase (h x hx F hf g lt) lt le)
      (fun q => ih (A*q) (D*(q+1)))
    refine ⟨l+2*k,?_⟩
    intro x hx F hf g
    rcases F.eq_empty_or_nonempty with rfl|⟨a,ha⟩
    · intro w lt
      exact increase (hk x hx ∅ (by simp) g lt) lt (by omega)
    have fc : (F.erase a).card ≤ m := by rw [card_erase_of_mem ha]; omega
    let q := g a
    let t := x * ∏ i ∈ F.erase a, (1 + 1 / (g i : ℚ))
    have tn : 0 ≤ t := by unfold t; have := pos x hx; positivity
    have e : x * ∏ i ∈ F, (1 + 1 / (g i : ℚ)) = t*(1+1/(q : ℚ)) := by
      rw [← prod_erase_mul _ _ ha,← mul_assoc]
    dsimp only
    rw [e]
    intro lt
    have tl : D*t < (A : ℚ) := lt_of_le_of_lt (by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      rw [mul_add,mul_one]
      exact le_add_of_nonneg_right (by positivity)) lt
    have hb := hk x hx (F.erase a) fc g tl
    by_cases q0 : q = 0
    · rw [q0] at lt ⊢
      simpa [t] using increase hb tl (show k ≤ l+2*k by omega)
    by_cases large : 2*k+1 ≤ q
    · exact increase (large_factor (x:=t) tn hb large) lt (by omega)
    have qp : (0 : ℚ) < q := by exact_mod_cast Nat.pos_of_ne_zero q0
    have eq : (D : ℚ)*(t*(1+1/(q : ℚ))) * q = ↑(D*(q+1) : ℕ)*t := by
      push_cast; field_simp
    have le := mul_lt_mul_of_pos_right lt qp
    rw [eq,← Nat.cast_mul] at le
    have small := hl q (by omega) x hx (F.erase a) fc g le
    apply increase _ lt (show l ≤ l+2*k by omega)
    apply le_of_mul_le_mul_right _ qp
    rw [mul_assoc,eq,mul_assoc (l : ℚ),← Nat.cast_mul]
    exact small

/-- Separation persists when at most m arbitrary factors are included.
The path starts at 2 as a bookkeeping device. Its first genuine term can
be any odd prime, since 2 divides p+1. -/
theorem path_with_extras (m A D : ℕ) :
    ∃ k : ℕ, ∀ (L : ℕ) (p : ℕ → ℕ), p 0 = 2 →
      (∀ i < L, (p (i+1)).Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ p (i+1)+1 = r*p i) →
      ∀ F : Finset ℕ, F.card ≤ m → ∀ g : ℕ → ℕ,
      let w := (∏ i ∈ range L, (1 + 1 / (p (i+1) : ℚ))) * ∏ i ∈ F, (1 + 1 / (g i : ℚ))
      D*w < (A : ℚ) → (k+1 : ℚ)*(D*w) ≤ k*(A : ℚ) := by
  let X : Set ℚ := {x | ∃ (L : ℕ) (p : ℕ → ℕ), p 0 = 2 ∧
    (∀ i < L, (p (i+1)).Prime ∧ ∃ r : ℕ, 2 ≤ r ∧ p (i+1)+1 = r*p i) ∧
    x = ∏ i ∈ range L, (1 + 1 / (p (i+1) : ℚ))}
  have pos : ∀ x ∈ X, 0 ≤ x := by
    rintro _ ⟨L,p,_,_,rfl⟩
    positivity
  obtain ⟨k,hk⟩ := extra_gap X pos (by
    intro a d
    obtain ⟨k,hk⟩ := chain_gap a d
    refine ⟨k,?_⟩
    rintro _ ⟨L,p,h0,hp,rfl⟩
    exact hk L p h0 hp) m A D
  exact ⟨k,fun L p h0 hp => hk _ ⟨L,p,h0,hp,rfl⟩⟩

lemma core_card {n c : ℕ} {U : Finset ℕ} (h : U ⊆ n.primeFactors)
    (e : (∏ p ∈ U, p ^ n.factorization p) = c) : U.card ≤ c := by
  have b : (∏ _p ∈ U, 2 : ℕ) ≤ ∏ p ∈ U, p ^ n.factorization p := by
    apply prod_le_prod (fun _ _ => Nat.zero_le _)
    intro p hp
    have pr := Nat.prime_of_mem_primeFactors (h hp)
    have ne : n.factorization p ≠ 0 := Finsupp.mem_support_iff.mp (h hp)
    exact pr.two_le.trans (Nat.le_self_pow ne _)
  rw [prod_const, e] at b
  exact Nat.lt_two_pow_self.le.trans b

lemma relative {w : ℚ} {k d : ℕ} (h : w < 2) (le : k ≤ d+1)
    (b : (k+1 : ℚ)*w ≤ k*2) : w*(1+1/((d : ℚ)+1)) ≤ 2 := by
  have e := increase b h le
  push_cast at e
  have : 0 < (d : ℚ)+1 := by positivity
  field_simp
  linarith

/- Application to an arbitrary retained support. Neither perfection nor
the cutoff bound is needed once the path and the exceptions are given. -/
set_option maxHeartbeats 1400000 in
theorem retained (c m : ℕ) :
    ∃ k : ℕ, ∀ n : ℕ,
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
    ∀ (L : ℕ) (p : ℕ → ℕ), p 0 = 2 →
      (∀ i < L, p (i+1) ∈ S ∧ ∃ r : ℕ, 2 ≤ r ∧ p (i+1)+1 = r*p i) →
      Set.InjOn (fun i => p (i+1)) ↑(range L) →
      (S \ (range L).image (fun i => p (i+1))).card ≤ m →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      w < 2 → (k+1 : ℚ)*w ≤ k*2 := by
  obtain ⟨k,hk⟩ := path_with_extras (m+c+1) 2 1
  refine ⟨k,?_⟩
  intro n R S U hu e L p h0 hp inj missed w lt
  let C := (range L).image (fun i => p (i+1))
  let T := n.primeFactors \ (R \ U)
  have cs : C ⊆ S := by
    intro q hq
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hq
    exact (hp i (mem_range.mp hi)).1
  have ct : C ⊆ T := by
    intro q hq
    obtain ⟨mem,_,simple⟩ := mem_filter.mp (cs hq)
    exact mem_sdiff.mpr ⟨mem,fun h => (mem_filter.mp (mem_sdiff.mp h).1).2.2 simple⟩
  have rem : T \ C ⊆ insert 2 ((S \ C) ∪ U) := by
    intro q hq
    obtain ⟨h,nc⟩ := mem_sdiff.mp hq
    obtain ⟨mem,hn⟩ := mem_sdiff.mp h
    by_cases q2 : q = 2
    · exact mem_insert.mpr (.inl q2)
    apply mem_insert_of_mem
    by_cases simple : n.factorization q = 1
    · exact mem_union_left _ (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,q2,simple⟩,nc⟩)
    exact mem_union_right _ (by
      by_contra h'
      exact hn (mem_sdiff.mpr ⟨mem_filter.mpr ⟨mem,q2,simple⟩,h'⟩))
  have uc := core_card (hu.trans (filter_subset _ _)) e
  have fc : (T \ C).card ≤ m+c+1 :=
    (card_le_card rem).trans ((card_insert_le _ _).trans
      (Nat.add_le_add_right ((card_union_le _ _).trans (Nat.add_le_add missed uc)) _))
  let g (q : ℕ) := q ^ n.factorization q
  let f (q : ℕ) : ℚ := 1 + 1 / (g q : ℚ)
  have wc : (∏ q ∈ C, f q) = ∏ i ∈ range L, (1 + 1 / (p (i+1) : ℚ)) := by
    unfold C
    rw [prod_image inj]
    apply prod_congr rfl
    intro i hi
    have eq := (mem_filter.mp (hp i (mem_range.mp hi)).1).2.2
    simp only [f,g,eq,pow_one]
  have ww : (∏ i ∈ range L, (1 + 1 / (p (i+1) : ℚ))) * ∏ q ∈ T \ C, f q = w := by
    rw [← wc,mul_comm,prod_sdiff ct]
    simp only [w,T,f,g,Nat.cast_pow]
  have result := hk L p h0 (fun i hi =>
    ⟨Nat.prime_of_mem_primeFactors (mem_filter.mp (hp i hi).1).1,(hp i hi).2⟩) (T \ C) fc g
  dsimp only at result
  unfold f at ww
  rw [ww,Nat.cast_one,one_mul,Nat.cast_ofNat] at result
  exact result lt

/-- Near 2 from below, bound the number of simple primes with no successor. -/
def H1 : Prop :=
  ∀ c : ℕ, ∃ D b : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (16 / 9 : ℚ) ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      (D : ℚ)*2 < (D+1 : ℚ)*w →
      (S.filter (fun p => ∀ q ∈ S, ¬ p ∣ q+1)).card ≤ b

/-- With boundedly many terminals, near 2 a single path misses boundedly
many simple primes. The constants can now depend on the terminal bound. -/
def H2 : Prop :=
  ∀ c b : ℕ, ∃ D m : ℕ, ∀ n : ℕ, (0 < n ∧ ∏ p ∈ n.primeFactors, (1 + p ^ n.factorization p) = 2 * n) →
    4 ≤ (n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)).card →
    let R := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p ≠ 1)
    ∀ U : Finset ℕ, U ⊆ R → (∏ p ∈ U, p ^ n.factorization p) = c →
      (∀ i ∈ U, ∀ j ∈ R \ U, i ^ n.factorization i ≤ j ^ n.factorization j) →
      3 ≤ n.factorization 2 → (R \ U).card + U.card + 3 ≤ n.factorization 2 →
      let w := ∏ p ∈ n.primeFactors \ (R \ U), (1 + 1 / (p : ℚ) ^ n.factorization p)
      (∀ Y : ℕ, 3 ≤ Y → (∀ q ∈ R \ U, Y ^ 2 ≤ q ^ n.factorization q) →
        (2 : ℚ) ≤ w * (1 + 3 / (2 * (Y : ℚ) - 3))) →
      w < 2 →
      let S := n.primeFactors.filter (fun p => p ≠ 2 ∧ n.factorization p = 1)
      (16 / 9 : ℚ) ≤
        (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) →
      (∏ q ∈ R, (1 + ((q : ℚ) ^ n.factorization q)⁻¹)) * (∏ p ∈ S, (1 + (p : ℚ)⁻¹)) < 2 →
      ∏ p ∈ S, (1 + p) < 2 * ∏ p ∈ S, p →
      (D : ℚ)*2 < (D+1 : ℚ)*w →
      (S.filter (fun p => ∀ q ∈ S, ¬ p ∣ q+1)).card ≤ b →
      ∃ (L : ℕ) (p : ℕ → ℕ), p 0 = 2 ∧
        (∀ i < L, p (i+1) ∈ S ∧ ∃ r : ℕ, 2 ≤ r ∧ p (i+1)+1 = r*p i) ∧
        Set.InjOn (fun i => p (i+1)) ↑(range L) ∧
        (S \ (range L).image (fun i => p (i+1))).card ≤ m

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1.H2 := by
  intro h1 h2 c
  obtain ⟨a,b,ha⟩ := h1 c
  obtain ⟨d,m,hd⟩ := h2 c b
  obtain ⟨k,hk⟩ := retained c m
  refine ⟨a+d+k,?_⟩
  intro n hn four R U hu e ordered three size w tail lt S lower upper simple
  by_contra! fail
  have near (j : ℕ) (hj : j ≤ a+d+k+1) : (j : ℚ)*2 < (j+1 : ℚ)*w :=
    lt_of_not_ge (fun h => fail.not_ge (relative lt hj h))
  have terminals := ha n hn four U hu e ordered three size tail lt lower upper simple
    (near a (by omega))
  obtain ⟨L,p,h0,hp,inj,missed⟩ :=
    hd n hn four U hu e ordered three size tail lt lower upper simple (near d (by omega)) terminals
  exact (near k (by omega)).not_ge (hk n U hu e L p h0 hp inj missed lt)

end OMA.R_Erdos1052_erdos_1052_R2_H1_R3_H2_R3_H3_R2_H3_R1_H2_R1
