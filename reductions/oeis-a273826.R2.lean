import OMAStatements.S_oeis_a273826

/-! Primitive inputs for Sun's constrained four-square conjecture.
Source: https://oeis.org/A273826
Credit: @Falcury -/
namespace OMA.R_oeis_a273826_R2

open OMA.S_oeis_a273826

private theorem parity8 : ∀ a b c d : ZMod 8,
    a^2+b^2+c^2+d^2=0 → 4*a=0 ∧ 4*b=0 ∧ 4*c=0 ∧ 4*d=0 := by decide +kernel

private theorem parity4 : ∀ a b c d : ZMod 4,
    a^2+b^2+c^2+d^2=0 → a*b+b*c+c*d=0 → 2*a=0 ∧ 2*b=0 ∧ 2*c=0 ∧ 2*d=0 := by
  decide +kernel

private theorem even8 {a : ℤ} (h : 4*(a : ZMod 8)=0) : (2:ℤ) ∣ a := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (4*a) 8).mp (by push_cast; exact h)
  omega

private theorem even4 {a : ℤ} (h : 2*(a : ZMod 4)=0) : (2:ℤ) ∣ a := by
  have hh := (ZMod.intCast_zmod_eq_zero_iff_dvd (2*a) 4).mp (by push_cast; exact h)
  omega

private theorem divide_coordinates (a b c d t n : ℤ)
    (norm : a^2+b^2+c^2+d^2=16*n) (cross : a*b+b*c+c*d=t^4) :
    (4:ℤ) ∣ a ∧ (4:ℤ) ∣ b ∧ (4:ℤ) ∣ c ∧ (4:ℤ) ∣ d ∧ (2:ℤ) ∣ t := by
  have norm8 := congrArg (fun z : ℤ => (z:ZMod 8)) norm
  push_cast at norm8
  have e := parity8 a b c d (by simpa [show (16 : ZMod 8) = 0 by decide] using norm8)
  obtain ⟨a,rfl⟩ := even8 e.1
  obtain ⟨b,rfl⟩ := even8 e.2.1
  obtain ⟨c,rfl⟩ := even8 e.2.2.1
  obtain ⟨d,rfl⟩ := even8 e.2.2.2
  have tc : (2:ℤ) ∣ t^4 := ⟨2*(a*b+b*c+c*d), by linear_combination -cross⟩
  have te : (2:ℤ) ∣ t := (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow tc
  obtain ⟨t,rfl⟩ := te
  have sn : a^2+b^2+c^2+d^2=4*n := by ring_nf at norm ⊢; omega
  have sc : a*b+b*c+c*d=4*t^4 := by ring_nf at cross ⊢; omega
  have norm4 := congrArg (fun z : ℤ => (z:ZMod 4)) sn
  have cross4 := congrArg (fun z : ℤ => (z:ZMod 4)) sc
  push_cast at norm4 cross4
  have f := parity4 a b c d (by simpa [show (4 : ZMod 4) = 0 by decide] using norm4)
    (by simpa [show (4 : ZMod 4) = 0 by decide] using cross4)
  have := even4 f.1
  have := even4 f.2.1
  have := even4 f.2.2.1
  have := even4 f.2.2.2
  exact ⟨by omega,by omega,by omega,by omega,by omega⟩

theorem scale_sixteen (n : ℕ) : a (16*n) = a n := by
  symm
  unfold a
  apply Set.ncard_congr (fun q _ => (4*q.1,4*q.2.1,4*q.2.2.1,4*q.2.2.2))
  · rintro ⟨x,y,z,w⟩ ⟨hx,⟨t,ht⟩,hn⟩
    change P (16*n) (4*x) (4*y) (4*z) (4*w)
    refine ⟨by omega,⟨2*t,?_⟩,?_⟩
    · push_cast
      linear_combination 16*ht
    · push_cast
      linear_combination 16*hn
  · rintro ⟨x,y,z,w⟩ ⟨i,j,k,l⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨x,y,z,w⟩ ⟨hx,⟨t,ht⟩,hn⟩
    have divs := divide_coordinates x y z w t n (by exact_mod_cast hn) ht
    have dx : 4 ∣ x := by exact_mod_cast divs.1
    have dy : 4 ∣ y := by exact_mod_cast divs.2.1
    have dt : 2 ∣ t := by exact_mod_cast divs.2.2.2.2
    obtain ⟨i,rfl⟩ := dx
    obtain ⟨j,rfl⟩ := dy
    obtain ⟨k,hk⟩ := divs.2.2.1
    obtain ⟨l,hl⟩ := divs.2.2.2.1
    obtain ⟨b,rfl⟩ := dt
    subst z w
    refine ⟨(i,j,k,l),?_,rfl⟩
    refine ⟨by omega,⟨b,?_⟩,?_⟩
    · push_cast at ht
      ring_nf at ht ⊢
      omega
    · push_cast at hn
      ring_nf at hn ⊢
      omega

/-- For inputs divisible by eight, halving the four coordinates changes
the quartic side condition to four times a fourth power. -/
theorem scale_eight (n : ℕ) : a (8*n) =
    Set.ncard {q : ℕ × ℕ × ℤ × ℤ | 0 < q.1 ∧
      (∃ t : ℕ, (q.1:ℤ)*q.2.1+(q.2.1:ℤ)*q.2.2.1+q.2.2.1*q.2.2.2=4*(t:ℤ)^4) ∧
      (q.1:ℤ)^2+(q.2.1:ℤ)^2+q.2.2.1^2+q.2.2.2^2=2*(n:ℤ)} := by
  symm
  unfold a
  apply Set.ncard_congr (fun q _ => (2*q.1,2*q.2.1,2*q.2.2.1,2*q.2.2.2))
  · rintro ⟨x,y,z,w⟩ ⟨hx,⟨t,ht⟩,hn⟩
    refine ⟨by omega,⟨2*t,?_⟩,?_⟩
    · push_cast
      linear_combination 4*ht
    · push_cast
      linear_combination 4*hn
  · rintro ⟨x,y,z,w⟩ ⟨i,j,k,l⟩ _ _ h
    simp only [Prod.mk.injEq] at h ⊢
    exact ⟨by omega,by omega,by omega,by omega⟩
  · rintro ⟨x,y,z,w⟩ ⟨hx,⟨t,ht⟩,hn⟩
    have mod8 := congrArg (fun z : ℤ => (z:ZMod 8)) hn
    push_cast at mod8
    have e := parity8 x y z w (by simpa [show (8 : ZMod 8) = 0 by decide] using mod8)
    have dx : 2 ∣ x := by exact_mod_cast even8 (a := (x:ℤ)) (by simpa using e.1)
    have dy : 2 ∣ y := by exact_mod_cast even8 (a := (y:ℤ)) (by simpa using e.2.1)
    obtain ⟨i,rfl⟩ := dx
    obtain ⟨j,rfl⟩ := dy
    obtain ⟨k,rfl⟩ := even8 e.2.2.1
    obtain ⟨l,rfl⟩ := even8 e.2.2.2
    have tc : (2:ℤ) ∣ (t:ℤ)^4 := ⟨2*((i:ℤ)*j+j*k+k*l),by push_cast at ht; linear_combination -ht⟩
    have dt : 2 ∣ t := by exact_mod_cast (show Prime (2:ℤ) by norm_num).dvd_of_dvd_pow tc
    obtain ⟨b,rfl⟩ := dt
    refine ⟨(i,j,k,l),⟨by omega,⟨b,?_⟩,?_⟩,rfl⟩
    · push_cast at ht
      ring_nf at ht ⊢
      omega
    · push_cast at hn
      ring_nf at hn ⊢
      omega

private theorem finite_reps (n : ℕ) :
    {q : ℕ × ℕ × ℤ × ℤ | P n q.1 q.2.1 q.2.2.1 q.2.2.2}.Finite := by
  apply (Set.finite_Icc ((0,0,-(n:ℤ),-(n:ℤ)) : ℕ × ℕ × ℤ × ℤ)
    ((n,n,(n:ℤ),(n:ℤ)) : ℕ × ℕ × ℤ × ℤ)).subset
  rintro ⟨x,y,z,w⟩ ⟨_,_,hn⟩
  change (x:ℤ)^2+(y:ℤ)^2+z^2+w^2=n at hn
  have bound (a b c d : ℤ) (hs : a^2+b^2+c^2+d^2=n) : -(n:ℤ) ≤ a ∧ a ≤ n := by
    have h := Int.le_self_sq a
    have hn' := Int.le_self_sq (-a)
    constructor <;> nlinarith [sq_nonneg b,sq_nonneg c,sq_nonneg d]
  have hx := bound x y z w hn
  have hy := bound y x z w (by linarith only [hn])
  have hz := bound z y x w (by linarith only [hn])
  have hw := bound w y z x (by linarith only [hn])
  exact ⟨⟨Nat.zero_le _,Nat.zero_le _,hz.1,hw.1⟩,⟨by exact_mod_cast hx.2,by exact_mod_cast hy.2,hz.2,hw.2⟩⟩

private theorem two_squares {n u v : ℕ} (hu : 0 < u) (hv : 0 < v) (hn : u^2+v^2=n) :
    1 < a n := by
  apply (Set.one_lt_ncard_iff (finite_reps n)).2
  refine ⟨(u,0,(v:ℤ),0),(u,0,-(v:ℤ),0),?_,?_,?_⟩
  · refine ⟨hu,⟨0,by simp⟩,?_⟩
    simpa using (show (u:ℤ)^2+(v:ℤ)^2=n by exact_mod_cast hn)
  · refine ⟨hu,⟨0,by simp⟩,?_⟩
    simpa using (show (u:ℤ)^2+(v:ℤ)^2=n by exact_mod_cast hn)
  · simp only [ne_eq, Prod.mk.injEq]
    omega

private theorem exceptions_positive {n : ℕ}
    (hn : n ∈ ({1,14,56,91,184,329,355,1016} : Finset ℕ)) : 0 < a n := by
  apply (Set.ncard_pos (finite_reps n)).2
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with h | h | h | h | h | h | h | h <;> subst n
  · exact ⟨(1,0,0,0),by norm_num [P]; exact ⟨0,by norm_num⟩⟩
  · exact ⟨(3,1,-2,0),by norm_num [P]; exact ⟨1,by norm_num⟩⟩
  · exact ⟨(6,4,-2,0),by norm_num [P]; exact ⟨2,by norm_num⟩⟩
  · exact ⟨(4,7,-1,5),by norm_num [P]; exact ⟨2,by norm_num⟩⟩
  · exact ⟨(10,4,-2,8),by norm_num [P]; exact ⟨2,by norm_num⟩⟩
  · exact ⟨(18,1,-2,0),by norm_num [P]; exact ⟨2,by norm_num⟩⟩
  · exact ⟨(17,1,-8,1),by norm_num [P]; exact ⟨1,by norm_num⟩⟩
  · exact ⟨(2,20,6,-24),by norm_num [P]; exact ⟨2,by norm_num⟩⟩

/-- Inputs with at most two factors of two, after deleting the explicit
exceptions and those already represented with a zero cross term. -/
def H1 : Prop := ∀ n : ℕ, 0 < n → ¬ 8 ∣ n →
  n ∉ ({1,14,56,91,184,329,355,1016} : Finset ℕ) →
  (¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+v^2=n) → 1 < a n

/-- With exactly three factors of two, the residual norm is twice an odd
integer and the cross term is four times a fourth power. -/
def H2 : Prop := ∀ m : ℕ, Odd m → m ∉ ({7,23,127} : Finset ℕ) →
  (¬ ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+v^2=8*m) →
  1 < Set.ncard {q : ℕ × ℕ × ℤ × ℤ | 0 < q.1 ∧
    (∃ t : ℕ, (q.1:ℤ)*q.2.1+(q.2.1:ℤ)*q.2.2.1+q.2.2.1*q.2.2.2=4*(t:ℤ)^4) ∧
    (q.1:ℤ)^2+(q.2.1:ℤ)^2+q.2.2.1^2+q.2.2.2^2=2*(m:ℤ)}

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a273826.main := by
  intro low high n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases div16 : 16 ∣ n
    · obtain ⟨m,rfl⟩ := div16
      obtain ⟨pos,exception⟩ := ih m (by omega) (by omega)
      rw [scale_sixteen]
      refine ⟨pos,fun one => ?_⟩
      obtain ⟨k,b,hb,rfl⟩ := exception one
      exact ⟨k+1,b,hb,by ring⟩
    by_cases exc : n ∈ ({1,14,56,91,184,329,355,1016} : Finset ℕ)
    · exact ⟨exceptions_positive exc,fun _ => ⟨0,n,exc,by simp⟩⟩
    suffices two : 1 < a n by exact ⟨by omega,by omega⟩
    by_cases sq : ∃ u v : ℕ, 0 < u ∧ 0 < v ∧ u^2+v^2=n
    · obtain ⟨u,v,hu,hv,he⟩ := sq
      exact two_squares hu hv he
    by_cases div8 : 8 ∣ n
    · obtain ⟨m,rfl⟩ := div8
      rw [scale_eight]
      apply high m (by rw [Nat.odd_iff]; omega) _ sq
      intro hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with he | he | he <;> subst m <;> exact exc (by decide)
    exact low n hn div8 exc sq

end OMA.R_oeis_a273826_R2
