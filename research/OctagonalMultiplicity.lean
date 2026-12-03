import Mathlib
import OMAStatements.S_oeis_a280472

/-! Multiplicity spikes in A280472. We use only strict partition value 1.
The OEIS entry's second conjecture predicts a finite limit a(n)/(log n)^2.
The same construction refutes the companion limit in OEIS A280455. Both project
statements ask about positivity, the first conjecture in each entry. -/
namespace OctagonalMultiplicity
open OMA.S_oeis_a280472
abbrev G := GaussianInt
private abbrev seed : G := ⟨-1,1⟩
private abbrev u : G := ⟨4,3⟩
private abbrev u' : G := ⟨4,-3⟩
private abbrev v : G := ⟨-5,12⟩
private abbrev v' : G := ⟨-5,-12⟩
private abbrev w : G := ⟨-8,15⟩
private abbrev w' : G := ⟨-8,-15⟩
private abbrev Box (k : ℕ) := Fin (k+1) × Fin (k+1) × Fin (k+1)
private def point (k : ℕ) (x : Box k) : G :=
  seed * (u^x.1.val*u'^(k-x.1.val)) * (v^x.2.1.val*v'^(k-x.2.1.val)) *
    (w^x.2.2.val*w'^(k-x.2.2.val))

private def ev5 : G →+* ZMod 5 := Zsqrtd.lift ⟨2,by decide⟩
private def ev13 : G →+* ZMod 13 := Zsqrtd.lift ⟨8,by decide⟩
private def ev17 : G →+* ZMod 17 := Zsqrtd.lift ⟨13,by decide⟩

private lemma exponent_le {F : Type*} [Field F] (f : G →+* F) {z s t : G} {i j : ℕ}
    (hz : z ≠ 0) (hf : f z = 0) (ht : f t ≠ 0) (h : z^i*s=z^j*t) : i ≤ j := by
  by_contra! hlt
  have he : z^j*(z^(i-j)*s)=z^j*t := by rw [← mul_assoc,← pow_add,Nat.add_sub_of_le hlt.le]; exact h
  have e := mul_left_cancel₀ (pow_ne_zero _ hz) he
  have a := congrArg f e
  rw [map_mul,map_pow,hf,zero_pow (by omega : i-j≠0),zero_mul] at a
  exact ht a.symm

private lemma coords_le {k : ℕ} (a b : Box k) (h : point k a = point k b) :
    a.1.val ≤ b.1.val ∧ a.2.1.val ≤ b.2.1.val ∧ a.2.2.val ≤ b.2.2.val := by
  let : Fact (Nat.Prime 5) := ⟨by decide⟩
  let : Fact (Nat.Prime 13) := ⟨by decide⟩
  let : Fact (Nat.Prime 17) := ⟨by decide⟩
  refine ⟨?_,?_,?_⟩
  · apply exponent_le ev5 (z:=u) (s:=seed*u'^(k-a.1.val)*(v^a.2.1.val*v'^(k-a.2.1.val))*(w^a.2.2.val*w'^(k-a.2.2.val)))
      (t:=seed*u'^(k-b.1.val)*(v^b.2.1.val*v'^(k-b.2.1.val))*(w^b.2.2.val*w'^(k-b.2.2.val))) (by decide) (by decide)
    · simp only [map_mul,map_pow]; repeat' first | apply mul_ne_zero | apply pow_ne_zero | decide
    · unfold point at h; linear_combination h
  · apply exponent_le ev13 (z:=v) (s:=seed*(u^a.1.val*u'^(k-a.1.val))*v'^(k-a.2.1.val)*(w^a.2.2.val*w'^(k-a.2.2.val)))
      (t:=seed*(u^b.1.val*u'^(k-b.1.val))*v'^(k-b.2.1.val)*(w^b.2.2.val*w'^(k-b.2.2.val))) (by decide) (by decide)
    · simp only [map_mul,map_pow]; repeat' first | apply mul_ne_zero | apply pow_ne_zero | decide
    · unfold point at h; linear_combination h
  · apply exponent_le ev17 (z:=w) (s:=seed*(u^a.1.val*u'^(k-a.1.val))*(v^a.2.1.val*v'^(k-a.2.1.val))*w'^(k-a.2.2.val))
      (t:=seed*(u^b.1.val*u'^(k-b.1.val))*(v^b.2.1.val*v'^(k-b.2.1.val))*w'^(k-b.2.2.val)) (by decide) (by decide)
    · simp only [map_mul,map_pow]; repeat' first | apply mul_ne_zero | apply pow_ne_zero | decide
    · unfold point at h; linear_combination h

private lemma point_injective (k : ℕ) : Function.Injective (point k) := by
  intro a b h
  obtain ⟨h₁,h₂,h₃⟩ := coords_le a b h
  obtain ⟨h₁',h₂',h₃'⟩ := coords_le b a h.symm
  exact Prod.ext (Fin.ext (by omega)) (Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))

private def cong (a b : G) : Prop :=
  (a.re : ZMod 3) = b.re ∧ (a.im : ZMod 3) = b.im

private lemma congr_mul {a b c d : G} (h : cong a b) (h' : cong c d) : cong (a*c) (b*d) := by
  simp only [cong,Zsqrtd.re_mul,Zsqrtd.im_mul,Int.cast_add,Int.cast_mul,h.1,h.2,h'.1,h'.2,and_self]

private lemma neutral_pow (z : G) (h : cong z 1) (k : ℕ) : cong (z^k) 1 := by
  induction k with
  | zero => simp [cong]
  | succ k ih => simpa [pow_succ] using congr_mul ih h

private lemma residue_point (k : ℕ) (x : Box k) : cong (point k x) seed := by
  have pair (a b : G) (ha : cong a 1) (hb : cong b 1) (i j : ℕ) : cong (a^i*b^j) 1 :=
    by simpa using congr_mul (neutral_pow a ha i) (neutral_pow b hb j)
  have hs : cong seed seed := ⟨rfl,rfl⟩
  simpa [point] using congr_mul (congr_mul (congr_mul hs
    (pair u u' (by unfold cong; decide) (by unfold cong; decide) x.1.val (k-x.1.val)))
    (pair v v' (by unfold cong; decide) (by unfold cong; decide) x.2.1.val (k-x.2.1.val)))
    (pair w w' (by unfold cong; decide) (by unfold cong; decide) x.2.2.val (k-x.2.2.val))

private lemma norm_point (k : ℕ) (x : Box k) : (point k x).norm=2*(1105:ℤ)^(2*k) := by
  let N := Zsqrtd.normMonoidHom (d:= -1)
  have norm_pair (a b : G) (p : ℤ) (ha : N a=p^2) (hb : N b=p^2) (j : Fin (k+1)) :
      N (a^j.val*b^(k-j.val))=p^(2*k) := by
    rw [map_mul,map_pow,map_pow,ha,hb,← pow_add,show j.val+(k-j.val)=k by omega,pow_mul]
  change N (point k x)=_
  have h := calc
    N (point k x) = N seed * N (u^x.1.val*u'^(k-x.1.val)) *
        N (v^x.2.1.val*v'^(k-x.2.1.val)) * N (w^x.2.2.val*w'^(k-x.2.2.val)) := by simp [point]
    _ = 2*5^(2*k)*13^(2*k)*17^(2*k) := by rw [norm_pair u u' 5 (by decide) (by decide),
      norm_pair v v' 13 (by decide) (by decide),norm_pair w w' 17 (by decide) (by decide)]; rfl
    _ = 2*1105^(2*k) := by rw [show (1105:ℤ)=5*13*17 by decide,mul_pow,mul_pow]; ring
  exact h

private def turns : Fin 6 → G := ![⟨1,0⟩,⟨-5,0⟩,⟨1,-6⟩,⟨-5,-6⟩,⟨1,6⟩,⟨-5,6⟩]

private lemma neutral_turn (i : Fin 6) : cong (turns i) 1 := by fin_cases i <;> unfold cong <;> decide
private lemma turn_bounds (i : Fin 6) : 1 ≤ (turns i).norm ∧ (turns i).norm ≤ 61 := by fin_cases i <;> decide
private lemma good_turn (z : G) : ∃ i : Fin 6, 0 ≤ (turns i*z).re ∧ 0 ≤ (turns i*z).im := by
  by_cases hx : 0 ≤ z.re <;> by_cases hy : 0 ≤ z.im
  · exact ⟨0,by change 0 ≤ 1*z.re + (-1)*0*z.im ∧ 0 ≤ 1*z.im+0*z.re; omega⟩
  · by_cases h : -z.im ≤ 6*z.re
    · exact ⟨4,by change 0 ≤ 1*z.re + (-1)*6*z.im ∧ 0 ≤ 1*z.im+6*z.re; omega⟩
    · exact ⟨5,by change 0 ≤ (-5)*z.re + (-1)*6*z.im ∧ 0 ≤ (-5)*z.im+6*z.re; omega⟩
  · by_cases h : -z.re ≤ 6*z.im
    · exact ⟨2,by change 0 ≤ 1*z.re + (-1)*(-6)*z.im ∧ 0 ≤ 1*z.im+(-6)*z.re; omega⟩
    · exact ⟨3,by change 0 ≤ (-5)*z.re + (-1)*(-6)*z.im ∧ 0 ≤ (-5)*z.im+(-6)*z.re; omega⟩
  · exact ⟨1,by change 0 ≤ (-5)*z.re + (-1)*0*z.im ∧ 0 ≤ (-5)*z.im+0*z.re; omega⟩

/-- Argument of A280472 determined by a Gaussian norm and a first-quadrant turn. -/
def spikeArgument (k : ℕ) (i : Fin 6) : ℕ :=
  (((turns i).norm * (2*(1105:ℤ)^(2*k)) + 1)/3).toNat

private def coords (z : G) : ℕ × ℕ × ℕ := (((z.re+1)/3).toNat,((z.im-1)/3).toNat,1)

private lemma recover {z : G} (h : cong z seed) (hx : 0 ≤ z.re) (hy : 0 ≤ z.im) :
    z.re = 3*((coords z).1:ℤ)-1 ∧ z.im = 3*((coords z).2.1:ℤ)+1 := by
  have ha := (ZMod.intCast_eq_intCast_iff z.re (-1) 3).mp h.1
  have hb := (ZMod.intCast_eq_intCast_iff z.im 1 3).mp h.2
  change z.re % 3 = (-1:ℤ)%3 at ha
  change z.im % 3 = (1:ℤ)%3 at hb
  dsimp [coords]
  omega

private lemma good_at {k : ℕ} (a : Box k) (i : Fin 6) (hx : 0 ≤ (turns i*point k a).re)
    (hy : 0 ≤ (turns i*point k a).im) :
    let t := coords (turns i*point k a)
    P (spikeArgument k i) t.1 t.2.1 t.2.2 := by
  let z := turns i*point k a
  have hm : cong z seed := by simpa [z] using congr_mul (neutral_turn i) (residue_point k a)
  obtain ⟨hr,hi⟩ := recover hm hx hy
  let X := (coords z).1
  let Y := (coords z).2.1
  change z.re=3*(X:ℤ)-1 at hr
  change z.im=3*(Y:ℤ)+1 at hi
  have hX : 0<X := by change 0 ≤ z.re at hx; omega
  have hn : z.norm = (turns i).norm * (2*1105^(2*k)) := by change (turns i*point k a).norm=_; rw [Zsqrtd.norm_mul,norm_point]
  have he : z.norm+1=3*((X:ℤ)*(3*X-2)+Y*(3*Y+2)+1) := by rw [Zsqrtd.norm_def,hr,hi]; ring
  refine ⟨⟨0,by change q 0=1; decide +kernel⟩,?_⟩
  change X*(3*X-2)+Y*(3*Y+2)+1=spikeArgument k i
  unfold spikeArgument
  rw [← hn,he,Int.mul_ediv_cancel_left _ (by decide : (3:ℤ)≠0)]
  have hnon : 0 ≤ (X:ℤ)*(3*X-2)+Y*(3*Y+2)+1 := by
    have hp : (0:ℤ) ≤ 3*X-2 := by omega
    positivity
  zify [show 2≤3*X by omega,hnon]
  omega

private lemma finite_solutions (n : ℕ) : {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨x,y,v⟩ ⟨_,he⟩
  change x*(3*x-2)+y*(3*y+2)+v=n at he
  change x ≤ n ∧ y ≤ n ∧ v ≤ n
  have hx : x ≤ x*(3*x-2) := by
    rcases x with _|x
    · decide
    · apply Nat.le_mul_of_pos_right; omega
  have hy : y ≤ y*(3*y+2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

/-- A280472 representations using strict partition value 1. -/
def fixedOneReps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | P n t.1 t.2.1 t.2.2 ∧ t.2.2=1}

/-- At one of six explicit turns, a single strict partition value already
produces at least (k+1)^3/6 distinct representations. -/
private theorem fixed_spikes (k : ℕ) : ∃ i : Fin 6, (k+1)^3/6 ≤ (fixedOneReps (spikeArgument k i)).ncard := by
  classical
  let f (x : Box k) := (good_turn (point k x)).choose
  have good (x : Box k) := (good_turn (point k x)).choose_spec
  have hcard : Fintype.card (Box k) = (k+1)^3 := by simp [Box,pow_succ,mul_assoc]
  obtain ⟨i,hi⟩ := Fintype.exists_le_card_fiber_of_mul_le_card f (n:=(k+1)^3/6)
    (by rw [hcard,Fintype.card_fin]; omega)
  let S := Finset.univ.filter fun x : Box k => f x=i
  let z (x : Box k) := turns i*point k x
  have spec (x : Box k) (hx : x∈S) : 0 ≤ (z x).re ∧ 0 ≤ (z x).im := by
    have he : f x=i := (Finset.mem_filter.mp hx).2
    simpa only [z,← he,f] using good x
  have residue (x : Box k) : cong (z x) seed := by
    simpa [z] using congr_mul (neutral_turn i) (residue_point k x)
  refine ⟨i,hi.trans ?_⟩
  change S.card ≤ (fixedOneReps (spikeArgument k i)).ncard
  rw [← Set.ncard_coe_finset]
  apply Set.ncard_le_ncard_of_injOn (fun x => coords (z x)) _ _ ((finite_solutions _).subset (fun _ h => h.1))
  · intro x hx
    exact ⟨good_at x i (spec x hx).1 (spec x hx).2,rfl⟩
  · intro x hx y hy hxy
    obtain ⟨hr,hi⟩ := recover (residue x) (spec x hx).1 (spec x hx).2
    obtain ⟨hr',hi'⟩ := recover (residue y) (spec y hy).1 (spec y hy).2
    change coords (z x) = coords (z y) at hxy
    rw [hxy] at hr hi
    have h : z x=z y := Zsqrtd.ext (hr.trans hr'.symm) (hi.trans hi'.symm)
    have ht : turns i ≠ 0 := by intro he; have := (turn_bounds i).1; rw [he] at this; norm_num at this
    exact point_injective k (mul_left_cancel₀ ht h)

theorem spikes (k : ℕ) : ∃ i : Fin 6, (k+1)^3/6 ≤ a (spikeArgument k i) := by
  obtain ⟨i,hi⟩ := fixed_spikes k
  exact ⟨i,hi.trans (Set.ncard_le_ncard (fun _ h => h.1) (finite_solutions _))⟩

private lemma target_bounds (k : ℕ) (i : Fin 6) : k ≤ spikeArgument k i ∧ spikeArgument k i ≤ 123*1105^(2*k) := by
  obtain ⟨ha,hb⟩ := turn_bounds i
  have hp : 2*k < 1105^(2*k) := Nat.lt_pow_self (by decide)
  have he : (2*(k:ℤ)) < 1105^(2*k) := by exact_mod_cast hp
  have hlow : 2*(1105:ℤ)^(2*k) ≤ (turns i).norm*(2*1105^(2*k)) := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ (turns i).norm-1) (by positivity : 0 ≤ (1105:ℤ)^(2*k))]
  have hup : (turns i).norm*(2*1105^(2*k)) ≤ 122*1105^(2*k) := by
    nlinarith only [mul_nonneg (by linarith : 0 ≤ 61-(turns i).norm) (by positivity : 0 ≤ (1105:ℤ)^(2*k))]
  unfold spikeArgument
  zify
  omega

private lemma log_target {k : ℕ} (hk : 0<k) (i : Fin 6) :
    Real.log (spikeArgument k i) ≤ 2500*((k:ℝ)+1) := by
  obtain ⟨hlo,hup⟩ := target_bounds k i
  have hpos : (0:ℝ)<spikeArgument k i := by exact_mod_cast hk.trans_le hlo
  have hr : (spikeArgument k i : ℝ) ≤ 123*1105^(2*k) := by exact_mod_cast hup
  have hl := Real.log_le_log hpos hr
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow] at hl
  push_cast at hl
  have h27 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<123)
  have h1105 := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<1105)
  nlinarith only [hl,h27,mul_le_mul_of_nonneg_left h1105 (show (0:ℝ) ≤ k by positivity)]

private lemma target_mod (k : ℕ) (i : Fin 6) : spikeArgument k i % 8 = 1 := by
  have ht : (turns i).norm % 12 = 1 := by fin_cases i <;> decide
  have hp : (1105:ℤ)^(2*k) % 12 = 1 := by
    have h := (show (1105:ℤ) ≡ 1 [ZMOD 12] by decide).pow (2*k)
    simpa [Int.ModEq] using h
  let D := (turns i).norm*(1105:ℤ)^(2*k)
  have hd : D % 12=1 := by dsimp [D]; rw [Int.mul_emod,ht,hp]; decide
  have hD : 0 ≤ D := mul_nonneg (by have := (turn_bounds i).1; omega) (by positivity)
  unfold spikeArgument
  rw [show (turns i).norm*(2*1105^(2*k))=2*D by dsimp [D]; ring]
  omega

private theorem rich_fixed (C : ℝ) (L : ℕ) : ∃ n>L, n%8=1 ∧
    C < ((fixedOneReps n).ncard : ℝ)/(Real.log n)^2 := by
  obtain ⟨t,ht⟩ := exists_nat_gt (max C 0*20000^2+(L:ℝ)+2)
  have htbound : max C 0*20000^2 < (t:ℝ) := by linarith
  have mt : 0 ≤ max C 0 * 20000^2 := by positivity
  have htLr : (L:ℝ)+2 < t := by linarith
  have htL : L+2<t := by exact_mod_cast htLr
  have htpos : (0:ℝ)<t := by exact_mod_cast (show 0<t by omega)
  obtain ⟨i,hi⟩ := fixed_spikes (6*t)
  let n := spikeArgument (6*t) i
  have hlow : 6*t ≤ n := (target_bounds _ i).1
  have hlog : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1<n by omega))
  have hub : Real.log n ≤ 20000*(t:ℝ) := by
    have H := log_target (k:=6*t) (by omega) i
    change Real.log n ≤ _ at H
    push_cast at H
    nlinarith only [H,htLr,Nat.cast_nonneg (α:=ℝ) L]
  have hpoly : t^3*6 ≤ (6*t+1)^3 := by nlinarith [Nat.zero_le (t^3),Nat.zero_le (t^2)]
  have ha : t^3 ≤ (fixedOneReps n).ncard := le_trans ((Nat.le_div_iff_mul_le (by decide : 0<6)).mpr hpoly) hi
  refine ⟨n,by omega,target_mod _ i,(lt_div_iff₀ (sq_pos_of_pos hlog)).mpr ?_⟩
  calc
    C*(Real.log n)^2 ≤ max C 0*(20000*(t:ℝ))^2 := by gcongr; exact le_max_left _ _
    _ = (max C 0*20000^2)*(t:ℝ)^2 := by ring
    _ < (t:ℝ)^3 := by simpa [pow_succ,mul_comm,mul_left_comm,mul_assoc] using mul_lt_mul_of_pos_right htbound (sq_pos_of_pos htpos)
    _ ≤ ((fixedOneReps n).ncard:ℝ) := by exact_mod_cast ha

/-- The normalized count exceeds every real bound arbitrarily far out. -/
theorem arbitrarily_large_ratio (C : ℝ) (L : ℕ) :
    ∃ n > L, C < (a n : ℝ)/(Real.log n)^2 := by
  obtain ⟨n,hn,_,h⟩ := rich_fixed C L
  have hc : (fixedOneReps n).ncard ≤ a n := Set.ncard_le_ncard (fun _ hx => hx.1) (finite_solutions _)
  exact ⟨n,hn,h.trans_le (div_le_div_of_nonneg_right (by exact_mod_cast hc) (sq_nonneg _))⟩

/-- In particular, part (ii) in the OEIS entry fails for every proposed finite limit. -/
theorem no_finite_limit (c : ℝ) :
    ¬ Filter.Tendsto (fun n : ℕ => (a n:ℝ)/(Real.log n)^2) Filter.atTop (nhds c) := by
  intro h
  have hev := h.eventually (gt_mem_nhds (show c<c+1 by linarith))
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp hev
  obtain ⟨n,hn,hh⟩ := arbitrarily_large_ratio (c+1) N
  exact (not_lt_of_ge (hN n hn.le).le) hh

/-- The representations counted by OEIS A280455, with positive partition index. -/
def pentReps (n : ℕ) : Set (ℕ × ℕ × ℕ) :=
  {t | 0<t.2.2 ∧ n=t.1*(3*t.1-1)/2+t.2.1*(3*t.2.1+1)/2+Fintype.card (Nat.Partition t.2.2)}

private lemma partition_ge (z : ℕ) : z ≤ Fintype.card (Nat.Partition z) := by
  let hook (j : Fin z) : Nat.Partition z :=
    ⟨(j.val+1) ::ₘ Multiset.replicate (z-(j.val+1)) 1,fun h => by
      rcases Multiset.mem_cons.mp h with e | e
      · omega
      · have := Multiset.eq_of_mem_replicate e; omega,by simp⟩
  have inj : Function.Injective hook := by
    intro i j h
    have e := congrArg (fun p : Nat.Partition z => p.parts.card) h
    simp only [hook,Multiset.card_cons,Multiset.card_replicate] at e
    exact Fin.ext (by omega)
  simpa using Fintype.card_le_of_injective hook inj

private lemma pent_finite (n : ℕ) : (pentReps n).Finite := by
  apply ((Set.finite_Iic (2*n+2)).prod ((Set.finite_Iic (2*n+2)).prod (Set.finite_Iic n))).subset
  rintro ⟨x,y,z⟩ ⟨_,he⟩
  change n=x*(3*x-1)/2+y*(3*y+1)/2+Fintype.card (Nat.Partition z) at he
  change x ≤ 2*n+2 ∧ y ≤ 2*n+2 ∧ z ≤ n
  have hx : x≤x*(3*x-1) := by rcases x with _|x; exact le_rfl; apply Nat.le_mul_of_pos_right; omega
  have hy : y≤y*(3*y+1) := Nat.le_mul_of_pos_right _ (by omega)
  have hz := partition_ge z
  omega

private lemma cast_first (x : ℕ) : ((x*(3*x-2):ℕ):ℤ)=(x:ℤ)*(3*x-2) := by
  rcases x with _|x
  · decide
  · push_cast [Nat.cast_sub (show 2≤3*(x+1) by omega)]; ring

private lemma even_indices {n x y : ℕ} (hm : n%8=1) (h : x*(3*x-2)+y*(3*y+2)+1=n) :
    x%2=0 ∧ y%2=0 := by
  have he := congrArg (fun v : ℕ => (v:ℤ)) h
  simp only [Nat.cast_add,cast_first] at he
  push_cast at he
  have hZ := congrArg (fun v : ℤ => (v:ZMod 8)) he
  push_cast at hZ
  have hn : (n:ZMod 8)=1 := (ZMod.natCast_eq_natCast_iff n 1 8).mpr hm
  rw [hn] at hZ
  have small : ∀ a b : ZMod 8, a*(3*a-2)+b*(3*b+2)+1=1 → a.val%2=0 ∧ b.val%2=0 := by decide
  obtain ⟨hx,hy⟩ := small (x:ZMod 8) (y:ZMod 8) hZ
  simp only [ZMod.val_natCast] at hx hy
  omega

private lemma scaled_minus (x : ℕ) : (2*x)*(3*(2*x)-2)=8*(x*(3*x-1)/2) := by
  rcases x with _|x
  · decide
  · have h : 2 ∣ (x+1)*(3*(x+1)-1) := by
      rw [show 3*(x+1)-1=3*x+2 by omega,show (x+1)*(3*x+2)=3*(x*(x+1))+2*(x+1) by ring]
      exact dvd_add (dvd_mul_of_dvd_right (Nat.two_dvd_mul_add_one _) _) (dvd_mul_right _ _)
    have he := Nat.mul_div_cancel' h
    rw [show 3*(2*(x+1))-2=2*(3*(x+1)-1) by omega]
    nlinarith only [he]

private lemma scaled_plus (x : ℕ) : (2*x)*(3*(2*x)+2)=8*(x*(3*x+1)/2) := by
  have h : 2 ∣ x*(3*x+1) := by
    rw [show x*(3*x+1)=x*(x+1)+2*x^2 by ring]
    exact dvd_add (Nat.two_dvd_mul_add_one _) (dvd_mul_right _ _)
  have he := Nat.mul_div_cancel' h
  nlinarith only [he]

/-- On this residue class, dividing the octagonal indices by two sends
fixed-one representations injectively to pentagonal representations with p(1)=1. -/
theorem transfer_to_pentagonal (n : ℕ) (hm : n%8=1) :
    (fixedOneReps n).ncard ≤ (pentReps ((n-1)/8+1)).ncard := by
  let f (t : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (t.1/2,t.2.1/2,1)
  have facts {t : ℕ × ℕ × ℕ} (ht : t∈fixedOneReps n) :
      t.2.2=1 ∧ t.1%2=0 ∧ t.2.1%2=0 ∧ t.1*(3*t.1-2)+t.2.1*(3*t.2.1+2)+1=n := by
    have he := ht.1.2
    rw [ht.2] at he
    exact ⟨ht.2,(even_indices hm he).1,(even_indices hm he).2,he⟩
  apply Set.ncard_le_ncard_of_injOn f _ _ (pent_finite _)
  · rintro ⟨x,y,v⟩ ht
    obtain ⟨_,hx,hy,he⟩ := facts ht
    change x%2=0 at hx
    change y%2=0 at hy
    change x*(3*x-2)+y*(3*y+2)+1=n at he
    obtain ⟨r,hr⟩ : ∃ r, x=2*r := ⟨x/2,by omega⟩
    obtain ⟨s,hs⟩ : ∃ s, y=2*s := ⟨y/2,by omega⟩
    subst x; subst y
    rw [scaled_minus,scaled_plus] at he
    change 0<1 ∧ (n-1)/8+1=(2*r/2)*(3*(2*r/2)-1)/2+(2*s/2)*(3*(2*s/2)+1)/2+Fintype.card (Nat.Partition 1)
    rw [show 2*r/2=r by omega,show 2*s/2=s by omega,show Fintype.card (Nat.Partition 1)=1 by decide +kernel]
    omega
  · rintro ⟨x,y,v⟩ hx ⟨X,Y,V⟩ hX he
    obtain ⟨hv,he₁,he₂,_⟩ := facts hx
    obtain ⟨hV,hE₁,hE₂,_⟩ := facts hX
    change (x/2,y/2,(1:ℕ))=(X/2,Y/2,1) at he
    simp only [Prod.mk.injEq,and_true] at he
    dsimp at hv he₁ he₂ hV hE₁ hE₂
    congr 1 <;> first | omega | congr 1 <;> omega

/-- The companion OEIS A280455 asymptotic also has unbounded limsup. -/
theorem pentagonal_arbitrarily_large_ratio (C : ℝ) (L : ℕ) :
    ∃ m>L, C<((pentReps m).ncard:ℝ)/(Real.log m)^2 := by
  obtain ⟨n,hn,hm,h⟩ := rich_fixed C (8*(L+2))
  let m := (n-1)/8+1
  have hL : L < m := by dsimp [m]; omega
  have hpos : 1 < m := by dsimp [m]; omega
  have hmn : m≤n := by dsimp [m]; omega
  have hl := Real.log_le_log (by exact_mod_cast (show 0 < m by omega) : (0:ℝ) < m) (show (m:ℝ)≤n by exact_mod_cast hmn)
  have hp := Real.log_pos (by exact_mod_cast hpos : (1:ℝ) < m)
  have hc : ((fixedOneReps n).ncard:ℝ) ≤ (pentReps m).ncard := by exact_mod_cast transfer_to_pentagonal n hm
  refine ⟨m,hL,h.trans_le ?_⟩
  calc
    ((fixedOneReps n).ncard:ℝ)/(Real.log n)^2 ≤ ((fixedOneReps n).ncard:ℝ)/(Real.log m)^2 := by
      apply div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hp); gcongr
    _ ≤ ((pentReps m).ncard:ℝ)/(Real.log m)^2 := div_le_div_of_nonneg_right hc (sq_nonneg _)

theorem pentagonal_no_finite_limit (c : ℝ) :
    ¬ Filter.Tendsto (fun n : ℕ => ((pentReps n).ncard:ℝ)/(Real.log n)^2) Filter.atTop (nhds c) := by
  intro h
  obtain ⟨N,hN⟩ := Filter.eventually_atTop.mp (h.eventually (gt_mem_nhds (show c<c+1 by linarith)))
  obtain ⟨n,hn,hh⟩ := pentagonal_arbitrarily_large_ratio (c+1) N
  exact (not_lt_of_ge (hN n hn.le).le) hh

end OctagonalMultiplicity
