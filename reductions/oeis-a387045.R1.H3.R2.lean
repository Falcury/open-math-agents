import OMAReductions.R_oeis_a387045_R1

/-!
OEIS A387045, after Zhao (arXiv:2609.16081, Lemma 1 and §5.3).
Credit: @Falcury. Parent shell formulation by @nixhound.
The supporting triple argument below is adapted from the accepted H1
solution (source links below), with squared distance inlined.
-/

namespace OMA.R_oeis_a387045_R1_H3_R2

open Set Filter OMA.S_oeis_a387045 OMA.R_oeis_a387045_R1
open scoped Topology

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/oeis-a387045.R1.H1.lean#L28-L47 (via LTS Wiki)
private lemma finite_disk (a b B : ℝ) : {p : ℤ × ℤ | (((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2) ≤ B}.Finite := by
  obtain ⟨N, hN⟩ := exists_nat_gt (|a| + |b| + |B| + 2)
  refine ((Set.finite_Icc (-(N : ℤ)) N).prod (Set.finite_Icc (-(N : ℤ)) N)).subset ?_
  intro p hp
  change ((p.1 : ℝ)-a)^2 + ((p.2 : ℝ)-b)^2 ≤ B at hp
  have ha := le_abs_self a
  have hna := neg_le_abs a
  have hb := le_abs_self b
  have hnb := neg_le_abs b
  have hB := le_abs_self B
  have hab := abs_nonneg a
  have hbb := abs_nonneg b
  have hBB := abs_nonneg B
  have h1 : -(N : ℝ) ≤ p.1 ∧ (p.1 : ℝ) ≤ N := by
    constructor <;> nlinarith [sq_nonneg ((p.1 : ℝ)-a-1),
      sq_nonneg ((p.1 : ℝ)-a+1), sq_nonneg ((p.2 : ℝ)-b)]
  have h2 : -(N : ℝ) ≤ p.2 ∧ (p.2 : ℝ) ≤ N := by
    constructor <;> nlinarith [sq_nonneg ((p.2 : ℝ)-b-1),
      sq_nonneg ((p.2 : ℝ)-b+1), sq_nonneg ((p.1 : ℝ)-a)]
  exact ⟨by exact_mod_cast h1, by exact_mod_cast h2⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/oeis-a387045.R1.H1.lean#L49-L122 (via LTS Wiki)
private lemma grow_disk (x y r vx vy : ℝ) (hr : 0 < r)
    (hv : 0 < vx^2+vy^2)
    (hboundary : ∀ p : ℤ × ℤ, (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) = r^2 →
      ((p.1 : ℝ)-x)*vx + ((p.2 : ℝ)-y)*vy ≤ 0) :
    ∃ a b s : ℝ, (a-x)^2+(b-y)^2 < 1 ∧ r < s ∧
      Set.ncard {p : ℤ × ℤ | (((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2) < s^2} =
      Set.ncard {p : ℤ × ℤ | (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) < r^2} := by
  let D := vx^2+vy^2
  let R : ℝ → ℝ := fun e => r^2+e^2*D/2
  let S := {p : ℤ × ℤ | (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) ≤ 2*r^2+4}
  have hS : S.Finite := finite_disk x y _
  have he : ∀ᶠ e : ℝ in 𝓝 0, ∀ p ∈ S, (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) ≠ r^2 →
      ((((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) < R e ↔ (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) < r^2) := by
    apply hS.eventually_all.mpr
    intro p hp
    by_cases hlt : (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) < r^2
    · have hcont : Continuous (fun e : ℝ => (((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) - R e) := by
        unfold R
        fun_prop
      have h0 : ((((p.1:ℝ)-(x+0*vx))^2+((p.2:ℝ)-(y+0*vy))^2) - R 0) < 0 := by
        simpa [R] using sub_neg.mpr hlt
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h0)] with e he
      exact fun _ => ⟨fun _ => hlt, fun _ => sub_neg.mp he⟩
    · by_cases heq : (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) = r^2
      · exact Filter.Eventually.of_forall (fun _ hn => (hn heq).elim)
      · have hgt : r^2 < (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm heq)
        have hcont : Continuous (fun e : ℝ => (((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) - R e) := by
          unfold R
          fun_prop
        have h0 : 0 < (((p.1:ℝ)-(x+0*vx))^2+((p.2:ℝ)-(y+0*vy))^2) - R 0 := by
          simpa [R] using sub_pos.mpr hgt
        filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h0)] with e he
        exact fun _ => ⟨fun hh => (not_lt_of_ge (sub_pos.mp he).le hh).elim,
          fun hh => (hlt hh).elim⟩
  have hsmall : ∀ᶠ e : ℝ in 𝓝 0, e^2*D < 1 := by
    have hc : Continuous (fun e : ℝ => e^2*D) := by fun_prop
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hδ,hd⟩ := Metric.eventually_nhds_iff.mp (he.and hsmall)
  let e := δ/2
  have hep : 0 < e := by dsimp [e]; positivity
  have heδ : dist e 0 < δ := by rw [Real.dist_eq, sub_zero, abs_of_pos hep]; dsimp [e]; linarith
  obtain ⟨hstable, hsize⟩ := hd heδ
  have heD : 0 < e^2*D := mul_pos (sq_pos_of_pos hep) hv
  have hR : r^2 < R e := by dsimp [R]; linarith
  have hR0 : 0 < R e := lt_of_le_of_lt (sq_nonneg r) hR
  have hbound : ∀ p : ℤ × ℤ, (((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) < R e → p ∈ S := by
    intro p hp
    change (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) ≤ 2*r^2+4
    dsimp only [R, D] at hp hsize ⊢
    nlinarith [sq_nonneg ((p.1 : ℝ)-x-2*e*vx), sq_nonneg ((p.2 : ℝ)-y-2*e*vy)]
  have houtside : ∀ p : ℤ × ℤ, (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) = r^2 →
      R e < (((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) := by
    intro p hp
    have hdot := hboundary p hp
    have hprod := mul_nonpos_of_nonneg_of_nonpos hep.le hdot
    dsimp only [R, D] at heD ⊢
    nlinarith
  have hsets : {p : ℤ × ℤ | (((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) < R e} =
      {p : ℤ × ℤ | (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) < r^2} := by
    ext p
    change (((p.1:ℝ)-(x+e*vx))^2+((p.2:ℝ)-(y+e*vy))^2) < R e ↔ (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) < r^2
    constructor
    · intro hp
      have hn : (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) ≠ r^2 := fun hh => (lt_asymm hp (houtside p hh))
      exact (hstable p (hbound p hp) hn).mp hp
    · intro hp
      have hpS : p ∈ S := by change (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) ≤ 2*r^2+4; nlinarith [sq_nonneg r]
      exact (hstable p hpS (ne_of_lt hp)).mpr hp
  refine ⟨x+e*vx, y+e*vy, Real.sqrt (R e), ?_, ?_, ?_⟩
  · dsimp only [D] at hsize
    nlinarith
  · nlinarith [Real.sq_sqrt hR0.le, Real.sqrt_nonneg (R e)]
  · rw [Real.sq_sqrt hR0.le, hsets]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/oeis-a387045.R1.H1.lean#L124-L134 (via LTS Wiki)
private lemma orient_normal (S : Set (ℤ × ℤ)) (x y vx vy c : ℝ)
    (hv : 0 < vx^2+vy^2)
    (hc : ∀ p ∈ S, ((p.1 : ℝ)-x)*vx+((p.2 : ℝ)-y)*vy = c) :
    ∃ wx wy : ℝ, 0 < wx^2+wy^2 ∧
      ∀ p ∈ S, ((p.1 : ℝ)-x)*wx+((p.2 : ℝ)-y)*wy ≤ 0 := by
  by_cases h : c ≤ 0
  · exact ⟨vx,vy,hv,fun p hp => (hc p hp).le.trans h⟩
  · refine ⟨-vx,-vy,by nlinarith,?_⟩
    intro p hp
    have := hc p hp
    nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/oeis-a387045.R1.H1.lean#L136-L172 (via LTS Wiki)
private lemma collinear_normal (S : Set (ℤ × ℤ)) (x y : ℝ)
    (hcol : ∀ p ∈ S, ∀ q ∈ S, ∀ z ∈ S,
      (q.1-p.1)*(z.2-p.2)-(q.2-p.2)*(z.1-p.1) = 0) :
    ∃ vx vy : ℝ, 0 < vx^2+vy^2 ∧
      ∀ p ∈ S, ((p.1 : ℝ)-x)*vx+((p.2 : ℝ)-y)*vy ≤ 0 := by
  classical
  by_cases hS : S.Nonempty
  · obtain ⟨p,hp⟩ := hS
    by_cases hq : ∃ q ∈ S, q ≠ p
    · obtain ⟨q,hq,hqp⟩ := hq
      let vx : ℝ := ((q.2-p.2 : ℤ) : ℝ)
      let vy : ℝ := -((q.1-p.1 : ℤ) : ℝ)
      have hv : 0 < vx^2+vy^2 := by
        by_contra hn
        have hx : vx = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
        have hy : vy = 0 := by nlinarith [sq_nonneg vx, sq_nonneg vy]
        dsimp only [vx] at hx
        dsimp only [vy] at hy
        have hx' : q.2-p.2 = 0 := by exact_mod_cast hx
        have hy' : -(q.1-p.1) = 0 := by exact_mod_cast hy
        exact hqp (Prod.ext (by omega) (by omega))
      apply orient_normal S x y vx vy (((p.1 : ℝ)-x)*vx+((p.2 : ℝ)-y)*vy) hv
      intro z hz
      have hd := hcol p hp q hq z hz
      have hd' : ((q.1 : ℝ)-p.1)*((z.2 : ℝ)-p.2)-
          ((q.2 : ℝ)-p.2)*((z.1 : ℝ)-p.1) = 0 := by exact_mod_cast hd
      dsimp only [vx,vy]
      push_cast
      linear_combination -hd'
    · apply orient_normal S x y 1 0 ((p.1 : ℝ)-x) (by norm_num)
      intro z hz
      have hzp : z = p := by by_contra hn; exact hq ⟨z,hz,hn⟩
      subst z
      ring
  · refine ⟨1,0,by norm_num,?_⟩
    intro p hp
    exact (hS ⟨p,hp⟩).elim

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/proofs/oeis-a387045.R1.H1.lean#L174-L200 (via LTS Wiki)
private lemma boundary_three (x y r : ℝ) (hr : 0 < r)
    (hmax : ∀ a b s : ℝ, (a-x)^2+(b-y)^2 < 1 → r < s →
      Set.ncard {p : ℤ × ℤ | (((p.1:ℝ)-a)^2+((p.2:ℝ)-b)^2) < s^2} ≠
      Set.ncard {p : ℤ × ℤ | (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) < r^2}) :
    ∃ p u v : ℤ × ℤ, u.1*v.2-u.2*v.1 ≠ 0 ∧
      ∀ z ∈ ({p,p+u,p+v} : Set (ℤ × ℤ)), (((z.1:ℝ)-x)^2+((z.2:ℝ)-y)^2) = r^2 := by
  classical
  by_contra hn
  let S := {p : ℤ × ℤ | (((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2) = r^2}
  have hcol : ∀ p ∈ S, ∀ q ∈ S, ∀ z ∈ S,
      (q.1-p.1)*(z.2-p.2)-(q.2-p.2)*(z.1-p.1) = 0 := by
    intro p hp q hq z hz
    by_contra hdet
    apply hn
    refine ⟨p,q-p,z-p,?_,?_⟩
    · simpa only [Prod.fst_sub, Prod.snd_sub] using hdet
    · have hqeq : p+(q-p) = q := by abel
      have hzeq : p+(z-p) = z := by abel
      intro w hw
      simp only [hqeq,hzeq,Set.mem_insert_iff,Set.mem_singleton_iff] at hw
      rcases hw with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hz
  obtain ⟨vx,vy,hv,hbound⟩ := collinear_normal S x y hcol
  obtain ⟨a,b,s,hd,hs,hc⟩ := grow_disk x y r vx vy hr hv hbound
  exact hmax a b s hd hs hc

private lemma inside_fin (a b r : ℝ) :
    {p : ℤ × ℤ | ((p.1:ℝ)-a)^2 + ((p.2:ℝ)-b)^2 < r^2}.Finite :=
  (finite_disk a b (r^2)).subset (by
    intro p hp
    simp only [Set.mem_ofPred_eq] at hp ⊢
    exact hp.le)

private lemma translate (x y r : ℝ) :
    cnt (Int.fract x) (Int.fract y) r = cnt x y r := by
  symm
  unfold cnt Int.fract
  apply Set.ncard_congr (fun p _ => (p.1-⌊x⌋,p.2-⌊y⌋))
  · rintro ⟨i,j⟩ h
    simp only [Set.mem_ofPred_eq, Int.cast_sub] at h ⊢
    convert h using 2 <;> ring
  · rintro ⟨i,j⟩ ⟨u,v⟩ _ _ h
    simpa using h
  · rintro ⟨i,j⟩ h
    refine ⟨(i+⌊x⌋,j+⌊y⌋),?_,by simp⟩
    simp only [Set.mem_ofPred_eq, Int.cast_add] at h ⊢
    convert h using 2 <;> ring

private lemma ceiling_radius (k : ℕ) (x y r : ℝ) (hx : x ∈ Icc (0:ℝ) 1)
    (hy : y ∈ Icc (0:ℝ) 1) (hk : cnt x y r ≤ k) : r ≤ k + 2 := by
  by_contra! h
  let F : Fin (k+1) → ℤ × ℤ := fun i => (i.val,0)
  have inj : Function.Injective F := by
    intro i j e
    simp [F] at e
    exact Fin.ext e
  have sub : Set.range F ⊆ {p : ℤ × ℤ | ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 < r^2} := by
    rintro _ ⟨i,rfl⟩
    have hi : (i.val:ℝ) ≤ k := by exact_mod_cast Nat.le_of_lt_succ i.isLt
    simp only [Set.mem_ofPred_eq,F,Int.cast_natCast,Int.cast_zero]
    have h1 : |(i.val:ℝ)-x| ≤ (k:ℝ)+1 := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,Nat.cast_nonneg (α := ℝ) i.val]
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs] at h2
    nlinarith [hy.1,hy.2,Nat.cast_nonneg (α := ℝ) k]
  have hc := (Set.ncard_le_ncard sub (inside_fin x y r)).trans hk
  rw [Set.ncard_range_of_injective inj, Nat.card_eq_fintype_card, Fintype.card_fin] at hc
  omega

private lemma compact_peak (k : ℕ) (x y r : ℝ) (_hr : 0 < r) (hk : cnt x y r ≤ k) :
    ∃ a b s : ℝ, a ∈ Icc (0:ℝ) 1 ∧ b ∈ Icc (0:ℝ) 1 ∧
      r ≤ s ∧ s ≤ k + 2 ∧ cnt a b s ≤ k ∧ ∀ u v t, cnt u v t ≤ k → t ≤ s := by
  let Q := {q : (ℝ × ℝ) × ℝ | cnt q.1.1 q.1.2 q.2 ≤ k}
  have closed : IsClosed Q := by
    rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
    intro q hq
    change ¬ cnt q.1.1 q.1.2 q.2 ≤ k at hq
    have he : ∀ᶠ z : (ℝ × ℝ) × ℝ in 𝓝 q,
        ∀ p : ℤ × ℤ, ((p.1:ℝ)-q.1.1)^2+((p.2:ℝ)-q.1.2)^2 < q.2^2 →
        ((p.1:ℝ)-z.1.1)^2+((p.2:ℝ)-z.1.2)^2 < z.2^2 := by
      apply (inside_fin q.1.1 q.1.2 q.2).eventually_all.mpr
      intro p hp
      have hc : Continuous (fun z : (ℝ × ℝ) × ℝ =>
          ((p.1:ℝ)-z.1.1)^2+((p.2:ℝ)-z.1.2)^2 - z.2^2) := by fun_prop
      exact (hc.continuousAt.eventually (gt_mem_nhds (sub_neg.mpr hp))).mono
        fun _ h => sub_neg.mp h
    filter_upwards [he] with z hz
    exact fun h => hq ((Set.ncard_le_ncard (fun p hp => hz p hp)
      (inside_fin z.1.1 z.1.2 z.2)).trans h)
  let K := Icc (((0:ℝ), (0:ℝ)),r) ((1,1),(k:ℝ)+2) ∩ Q
  have shift (u v t : ℝ) (ht : r ≤ t) (h : cnt u v t ≤ k) :
      ((Int.fract u, Int.fract v), t) ∈ K := by
    have a : Int.fract u ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have b : Int.fract v ∈ Icc (0:ℝ) 1 := ⟨Int.fract_nonneg _, (Int.fract_lt_one _).le⟩
    have hh := (translate u v t).le.trans h
    exact ⟨⟨⟨⟨a.1,b.1⟩,ht⟩,⟨⟨a.2,b.2⟩,ceiling_radius k _ _ _ a b hh⟩⟩,hh⟩
  have compact : IsCompact K := isCompact_Icc.inter_right closed
  obtain ⟨⟨⟨a,b⟩,s⟩,hmax,high⟩ := compact.exists_isMaxOn
    ⟨_,shift x y r le_rfl hk⟩ continuous_snd.continuousOn
  have lo : r ≤ s := hmax.1.1.2
  refine ⟨a,b,s,⟨hmax.1.1.1.1,hmax.1.2.1.1⟩,⟨hmax.1.1.1.2,hmax.1.2.1.2⟩,
    lo,hmax.1.2.2,hmax.2,fun u v t h => ?_⟩
  rcases le_total r t with rt|rt
  · exact high (shift u v t rt h)
  · exact rt.trans lo

private lemma closed_grow (k : ℕ) (x y r : ℝ)
    (hk : Set.ncard {p : ℤ × ℤ | ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 ≤ r^2} ≤ k) :
    ∃ s > r, cnt x y s ≤ k := by
  let S := {p : ℤ × ℤ | ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 ≤ r^2+1}
  have fs : S.Finite := finite_disk x y _
  have near : ∀ᶠ s in 𝓝 r, ∀ p ∈ S, r^2 < ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 →
      s^2 < ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 := by
    apply fs.eventually_all.mpr
    intro p _
    by_cases h : r^2 < ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2
    · exact ((continuous_id.pow 2).continuousAt.eventually (gt_mem_nhds h)).mono
        fun _ h' _ => h'
    · exact Eventually.of_forall fun _ h' => (h h').elim
  have sm : ∀ᶠ s in 𝓝 r, s^2 < r^2+1 :=
    (continuous_id.pow 2).continuousAt.eventually (gt_mem_nhds (by simp))
  obtain ⟨δ,hd,hδ⟩ := Metric.eventually_nhds_iff.mp (near.and sm)
  let s := r + δ/2
  obtain ⟨h,lt⟩ := hδ (show dist s r < δ by
    simp [s,abs_of_pos hd]
    linarith)
  refine ⟨s,by unfold s; linarith, le_trans (Set.ncard_le_ncard ?_ (finite_disk x y _)) hk⟩
  intro p hp
  change ((p.1:ℝ)-x)^2+((p.2:ℝ)-y)^2 < s^2 at hp
  exact le_of_not_gt fun hh => lt_asymm hp (h p (hp.trans lt).le hh)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/reductions/opg-quartic-rationally-derived-polynomials.R1.lean#L9-L30 (via LTS Wiki)
private lemma three_not_rat_square (r : ℚ) : r ^ 2 ≠ 3 := by
  intro hr
  have hnum : (r.num.natAbs) ^ 2 = 3 * r.den ^ 2 := by
    have hq : ((r.num : ℚ) / (r.den : ℚ)) ^ 2 = 3 := by rwa [Rat.num_div_den]
    have hden0 : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    have h1 : (r.num : ℚ) ^ 2 = 3 * (r.den : ℚ) ^ 2 := by field_simp at hq; linarith
    have h2 : (r.num ^ 2 : ℤ) = 3 * (r.den : ℤ) ^ 2 := by exact_mod_cast h1
    rw [← Int.natAbs_sq r.num] at h2
    exact_mod_cast h2
  have hex : ∃ b : ℕ, 0 < b ∧ ∃ a : ℕ, a ^ 2 = 3 * b ^ 2 :=
    ⟨r.den, r.pos, r.num.natAbs, hnum⟩
  let b₀ := Nat.find hex
  obtain ⟨hb₀_pos, a₀, ha₀⟩ := Nat.find_spec hex
  have h3a' : 3 ∣ a₀ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨b₀ ^ 2, ha₀⟩
  obtain ⟨k, rfl⟩ := h3a'
  have hb₀_sq : b₀ ^ 2 = 3 * k ^ 2 := by nlinarith
  have h3b' : 3 ∣ b₀ := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ⟨k ^ 2, hb₀_sq⟩
  obtain ⟨m, hm⟩ := h3b'
  have hm_lt : m < b₀ := by omega
  have hm_pos : 0 < m := by omega
  have hm_sq : k ^ 2 = 3 * m ^ 2 := by rw [hm] at hb₀_sq; nlinarith
  exact Nat.find_min hex hm_lt ⟨hm_pos, k, hm_sq⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/89dcb9557f66fad3a4939dee43b144a16acdf7b1/reductions/oeis-a295344.R2.lean#L185-L191 (via LTS Wiki)
private lemma support_identity (a b c d x y : ℚ)
    (hu : 2*(a*x+b*y)=a^2+b^2) (hv : 2*(c*x+d*y)=c^2+d^2) :
    4*(a*d-b*c)^2*(x^2+y^2) =
      (a^2+b^2)*(c^2+d^2)*((a-c)^2+(b-d)^2) := by
  calc _ = (2*(a*x+b*y)*c-2*(c*x+d*y)*a)^2+
      (2*(a*x+b*y)*d-2*(c*x+d*y)*b)^2 := by ring
       _ = _ := by rw [hu,hv]; ring

private lemma halve (x y : ℚ) (p : ℕ) (h : x^2 + y^2 = p)
    (i j : ℤ) (hi : 2*x = i) (hj : 2*y = j) : ∃ a b : ℤ, x = a ∧ y = b := by
  have eq : i^2 + j^2 = 4*(p:ℤ) := by
    have e : (i:ℚ)^2 + (j:ℚ)^2 = 4*(p:ℚ) := by rw [← hi,← hj,← h]; ring
    exact_mod_cast e
  have sq (z : ℤ) : z^2 % 4 = z % 2 := by
    rw [sq, Int.mul_emod]
    have r := Int.emod_nonneg z (by decide : (4:ℤ) ≠ 0)
    have t := Int.emod_lt_of_pos z (by decide : (0:ℤ) < 4)
    generalize he : z % 4 = w at *
    interval_cases w <;> norm_num <;> omega
  have e1 := sq i
  have e2 := sq j
  have a : i = 2*(i/2) := by omega
  have b : j = 2*(j/2) := by omega
  refine ⟨i/2,j/2,?_,?_⟩
  · rw [a,Int.cast_mul,Int.cast_ofNat] at hi
    linarith
  · rw [b,Int.cast_mul,Int.cast_ofNat] at hj
    linarith

/-- A nonzero chord whose squared length is divisible by the squared
radius forces an integral center.  The scaled cross product has square
k(4-k); the values k=1,3 are impossible over the rationals. -/
private lemma chord (p : ℕ) (hp : 0 < p) (x y : ℚ) (a b : ℤ)
    (h : x^2 + y^2 = p)
    (hd : 2*((a:ℚ)*x+(b:ℚ)*y) = (a:ℚ)^2+(b:ℚ)^2)
    (hn : 0 < a^2+b^2) (dvd : (p:ℤ) ∣ a^2+b^2) :
    ∃ i j : ℤ, x = i ∧ y = j := by
  obtain ⟨k,hk⟩ := dvd
  have hkpos : 0 < k := pos_of_mul_pos_right (hk ▸ hn : 0 < (p:ℤ)*k) (by positivity)
  have he : (a:ℚ)^2+(b:ℚ)^2 = (p:ℚ)*k := by exact_mod_cast hk
  let L : ℚ := (a:ℚ)^2+(b:ℚ)^2
  let D := 2*((a:ℚ)*y-(b:ℚ)*x)
  have idn : D^2 = 4*L*(p:ℚ)-L^2 := by
    calc D^2 = 4*L*(x^2+y^2) - (2*((a:ℚ)*x+(b:ℚ)*y))^2 := by unfold D L; ring
         _ = _ := by rw [h,hd]
  have lp : 0 < L := by unfold L; exact_mod_cast hn
  have h4 : k ≤ 4 := by
    have hq : L ≤ 4*(p:ℚ) := by nlinarith [sq_nonneg D]
    have : (k:ℚ) ≤ 4 := le_of_mul_le_mul_left (by rw [← he,mul_comm]; exact hq)
      (by positivity : 0 < (p:ℚ))
    exact_mod_cast this
  have val : (D/(p:ℚ))^2 = (k:ℚ)*(4-k) := by
    rw [div_pow,idn]
    unfold L
    rw [he]
    field_simp
  have ex : ∃ w : ℤ, D = (w:ℚ)*L := by
    interval_cases k
    · exact (three_not_rat_square (D/(p:ℚ)) (by norm_num at val; exact val)).elim
    · have h2 : L = (p:ℚ)*2 := by unfold L; norm_num at he; exact he
      have hh : (D - L)*(D + L) = 0 := by nlinarith
      rcases mul_eq_zero.mp hh with g|g
      · exact ⟨1,by push_cast; linarith⟩
      · exact ⟨-1,by push_cast; linarith⟩
    · exact (three_not_rat_square (D/(p:ℚ)) (by norm_num at val; exact val)).elim
    · have h2 : L = (p:ℚ)*4 := by unfold L; norm_num at he; exact he
      exact ⟨0,by push_cast; nlinarith [sq_nonneg D]⟩
  obtain ⟨w,hw⟩ := ex
  apply halve x y p h (a-w*b) (b+w*a)
  · push_cast
    apply mul_right_cancel₀ lp.ne'
    unfold D L at hw
    unfold L
    linear_combination (a:ℚ)*hd - (b:ℚ)*hw
  · push_cast
    apply mul_right_cancel₀ lp.ne'
    unfold D L at hw
    unfold L
    linear_combination (b:ℚ)*hd + (a:ℚ)*hw

private lemma prime_center (p : ℕ) (hp : p.Prime) (x y : ℚ) (u v : ℤ × ℤ)
    (det : u.1*v.2-u.2*v.1 ≠ 0)
    (h : x^2+y^2 = p)
    (hu : ((u.1:ℚ)-x)^2+((u.2:ℚ)-y)^2 = p)
    (hv : ((v.1:ℚ)-x)^2+((v.2:ℚ)-y)^2 = p) :
    ∃ i j : ℤ, x = i ∧ y = j := by
  have du : 2*((u.1:ℚ)*x+(u.2:ℚ)*y) = (u.1:ℚ)^2+(u.2:ℚ)^2 := by linarith
  have dv : 2*((v.1:ℚ)*x+(v.2:ℚ)*y) = (v.1:ℚ)^2+(v.2:ℚ)^2 := by linarith
  have eq := support_identity _ _ _ _ x y du dv
  rw [h] at eq
  have e : 4*(u.1*v.2-u.2*v.1)^2*(p:ℤ) =
      (u.1^2+u.2^2)*(v.1^2+v.2^2)*((u.1-v.1)^2+(u.2-v.2)^2) := by
    exact_mod_cast eq
  have pos : 0 < (u.1^2+u.2^2)*(v.1^2+v.2^2)*((u.1-v.1)^2+(u.2-v.2)^2) := by
    rw [← e]
    have := hp.pos
    positivity
  have both := pos_of_mul_pos_left pos (by positivity)
  have dvd : (p:ℤ) ∣ (u.1^2+u.2^2)*(v.1^2+v.2^2)*((u.1-v.1)^2+(u.2-v.2)^2) :=
    e ▸ dvd_mul_left _ _
  have pr := Nat.prime_iff_prime_int.mp hp
  rcases pr.dvd_or_dvd dvd with ab|dv'
  · rcases pr.dvd_or_dvd ab with a|b
    · exact chord p hp.pos x y u.1 u.2 h du (pos_of_mul_pos_left both (by positivity)) a
    · exact chord p hp.pos x y v.1 v.2 h dv (pos_of_mul_pos_right both (by positivity)) b
  · have eq' : (x-v.1)^2+(y-v.2)^2 = (p:ℚ) := by linarith
    have d : 2*((((u.1-v.1:ℤ):ℚ))*(x-v.1)+((u.2-v.2:ℤ):ℚ)*(y-v.2)) =
        ((u.1-v.1:ℤ):ℚ)^2+((u.2-v.2:ℤ):ℚ)^2 := by push_cast; linarith
    obtain ⟨i,j,a,b⟩ := chord p hp.pos _ _ _ _ eq' d
      (pos_of_mul_pos_right pos both.le) dv'
    exact ⟨i+v.1,j+v.2,by push_cast; linarith,by push_cast; linarith⟩

private lemma tie (p : ℕ) (hp : p.Prime) (x y r : ℝ) (hr : r^2 = (p:ℝ))
    (z u v : ℤ × ℤ) (det : u.1*v.2-u.2*v.1 ≠ 0)
    (bound : ∀ w ∈ ({z,z+u,z+v} : Set (ℤ × ℤ)),
      ((w.1:ℝ)-x)^2+((w.2:ℝ)-y)^2 = r^2) :
    cnt x y r = cnt 0 0 r := by
  obtain ⟨a,b,rfl,rfl⟩ := rational_center det bound
  have B (w : ℤ × ℤ) (hw : w ∈ ({z,z+u,z+v} : Set (ℤ × ℤ))) :
      ((w.1:ℚ)-a)^2 + ((w.2:ℚ)-b)^2 = p := by
    exact_mod_cast (bound w hw).trans hr
  have H := B z (by simp)
  have U := B (z+u) (by simp)
  have V := B (z+v) (by simp)
  simp only [Prod.fst_add,Prod.snd_add,Int.cast_add] at U V
  obtain ⟨i,j,hi,hj⟩ := prime_center p hp (a-z.1) (b-z.2) u v det
    (by linarith only [H]) (by linarith only [U]) (by linarith only [V])
  have ha : (a:ℝ) = ((i+z.1 : ℤ):ℝ) := by
    exact_mod_cast (show a = ((i+z.1 : ℤ):ℚ) by push_cast; linarith)
  have hb : (b:ℝ) = ((j+z.2 : ℤ):ℝ) := by
    exact_mod_cast (show b = ((j+z.2 : ℤ):ℚ) by push_cast; linarith)
  rw [ha,hb,← translate]
  simp

/-- Prime records: every strictly larger competing circle has at least
one more interior site than the origin disk. The parameter k is that
disk's count plus one. For each k there are finitely many competitors:
the three sites are in [-(k+2),k+3]² and determine the circle uniquely. -/
def H1 : Prop :=
  let f := fun (a b : ℚ) (z : ℤ × ℤ) => ((z.1:ℚ)-a)^2+((z.2:ℚ)-b)^2
  let competitor := fun (k p : ℕ) (a b T : ℚ) =>
    a ∈ Icc (0:ℚ) 1 ∧ b ∈ Icc (0:ℚ) 1 ∧ (p:ℚ) < T ∧ T ≤ ((k:ℚ)+2)^2 ∧
    ∃ z u v : ℤ × ℤ, u.1*v.2-u.2*v.1 ≠ 0 ∧
      ∀ w ∈ ({z,z+u,z+v} : Set (ℤ × ℤ)), f a b w = T
  let record := fun (k p : ℕ) => p.Prime ∧ Set.ncard {w | f 0 0 w < p} + 1 = k ∧
    ∀ a b T : ℚ, competitor k p a b T → k ≤ Set.ncard {w | f a b w < T}
  Set.Infinite {k : ℕ | ∃ p, record k p}

/-- On a cofinal subsequence of those records, rule out the immediate
successor count on strictly larger competitors. No equality-radius test
is assumed here. -/
def H2 : Prop :=
  let f := fun (a b : ℚ) (z : ℤ × ℤ) => ((z.1:ℚ)-a)^2+((z.2:ℚ)-b)^2
  let competitor := fun (k p : ℕ) (a b T : ℚ) =>
    a ∈ Icc (0:ℚ) 1 ∧ b ∈ Icc (0:ℚ) 1 ∧ (p:ℚ) < T ∧ T ≤ ((k:ℚ)+2)^2 ∧
    ∃ z u v : ℤ × ℤ, u.1*v.2-u.2*v.1 ≠ 0 ∧
      ∀ w ∈ ({z,z+u,z+v} : Set (ℤ × ℤ)), f a b w = T
  let record := fun (k p : ℕ) => p.Prime ∧ Set.ncard {w | f 0 0 w < p} + 1 = k ∧
    ∀ a b T : ℚ, competitor k p a b T → k ≤ Set.ncard {w | f a b w < T}
  ∀ k p, record k p → ∃ l q, k ≤ l ∧ record l q ∧
    ∀ a b T : ℚ, competitor l q a b T → Set.ncard {w | f a b w < T} ≠ l

theorem main : H1 → H2 → OMA.R_oeis_a387045_R1.H3 := by
  intro many gaps
  apply Set.infinite_iff_exists_gt.mpr
  intro N
  obtain ⟨m,⟨q,hq⟩,hm⟩ := Set.infinite_iff_exists_gt.mp many N
  obtain ⟨k,p,mk,⟨hp,orig,records⟩,skip⟩ := gaps m q hq
  let r := Real.sqrt (p:ℝ)
  have pp := hp.pos
  have hr : 0 < r := Real.sqrt_pos.mpr (by positivity)
  have sq : r^2 = (p:ℝ) := Real.sq_sqrt (by positivity)
  have low : cnt 0 0 r < k := by
    change Set.ncard {w : ℤ × ℤ | ((w.1:ℚ)-0)^2+((w.2:ℚ)-0)^2 < (p:ℚ)} + 1 = k at orig
    rw [shell_lt] at orig
    unfold cnt
    rw [sq]
    push_cast at orig
    omega
  have upper (x y s : ℝ) (h : cnt x y s ≤ k) : s ≤ r := by
    by_contra! hgt
    obtain ⟨a,b,t,ha,hb,st,ht,small,top⟩ := compact_peak k x y s (hr.trans hgt) h
    obtain ⟨z,u,v,det,edge⟩ := boundary_three a b t ((hr.trans hgt).trans_le st)
      (fun i j d _ bigger e => bigger.not_ge (top i j d (le_trans (le_of_eq e) small)))
    obtain ⟨A,B,rfl,rfl⟩ := rational_center det edge
    let T := ((z.1:ℚ)-A)^2+((z.2:ℚ)-B)^2
    have eT : (T:ℝ) = t^2 := by
      unfold T
      push_cast
      exact edge z (by simp)
    have ha' : A ∈ Icc (0:ℚ) 1 := by rw [mem_Icc] at ha ⊢; exact_mod_cast ha
    have hb' : B ∈ Icc (0:ℚ) 1 := by rw [mem_Icc] at hb ⊢; exact_mod_cast hb
    have hT : (p:ℚ) < T := by
      have hh : (p:ℝ) < (T:ℝ) := by rw [eT,← sq]; nlinarith
      exact_mod_cast hh
    have cap : T ≤ ((k:ℚ)+2)^2 := by
      have hh : (T:ℝ) ≤ ((k:ℝ)+2)^2 := by rw [eT]; nlinarith
      exact_mod_cast hh
    have sites : ∀ w ∈ ({z,z+u,z+v} : Set (ℤ × ℤ)),
        ((w.1:ℚ)-A)^2+((w.2:ℚ)-B)^2 = T := by
      intro w hw
      exact_mod_cast (edge w hw).trans eT.symm
    have ge := records A B T ⟨ha',hb',hT,cap,z,u,v,det,sites⟩
    apply skip A B T ⟨ha',hb',hT,cap,z,u,v,det,sites⟩
    refine le_antisymm ?_ ge
    dsimp only
    rw [shell_lt,eT]
    exact small
  refine ⟨k,⟨(p:ℚ),by positivity,⟨0,0,?_⟩,?_⟩,hm.trans_le mk⟩
  · dsimp only
    rw [shell_lt]
    push_cast
    rwa [← sq]
  · intro a b
    dsimp only
    rw [shell_lt,shell_le]
    push_cast
    rw [← sq]
    constructor
    · intro he
      change cnt a b r = k at he
      obtain ⟨z,u,v,det,edge⟩ := boundary_three a b r hr
        (fun i j s _ bigger e => bigger.not_ge (upper i j s (le_trans (le_of_eq e) he.le)))
      exact low.ne ((tie p hp a b r sq z u v det edge).symm.trans he)
    · by_contra! h
      obtain ⟨s,hs,small⟩ := closed_grow k a b r h
      exact hs.not_ge (upper a b s small)

end OMA.R_oeis_a387045_R1_H3_R2
