import OMAReductions.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1

-- Step mo-198749.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-198749.R1.H2.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1.H3.R1
-- Credit: @Falcury
-- H2 := ∀ (n : ℕ) (ga gb : ℕ → ℕ),     0 < n →     (∀ i < n, ga i < n) →     (∀ i < n, gb i < n) →     (∀ i < n, ga (ga i) = i) →     (∀ i < n, gb (gb (gb i)) = i) →     (∀ i < n, (fun y => ga (gb y))^[7] i = i) →     (∀ i < n, (fun y => ga (gb (gb (ga (gb y)))))^[10] i = i) →     (∀ i < n, ∃ w : List (Fin 3),       w.foldr (fun step acc =>         if step = 0 then ga acc else if step = 1 then gb acc else gb (gb acc)) 0 = i) →     ∃ (k3 : ℕ) (fa σ σinv : ℕ → ℕ),       3 * k3 ≤ n ∧       let fb : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 2 then i - 2 else i + 1) else i       let fb2 : ℕ → ℕ := fun i => if i < 3 * k3 then (if i % 3 = 0 then i + 2 else i - 1) else i       (∀ i < n, σ i < n ∧ σinv i < n ∧ σ (σinv i) = i ∧ σinv (σ i) = i) ∧       (∀ i < n, fa i < n) ∧       (∀ i < n, fa (fa i) = i) ∧       (∀ i < n, (fun y => fa (fb y))^[7] i = i) ∧       (∀ i < n, (fun y => fa (fb2 (fa (fb y))))^[10] i = i) ∧       (∀ i < n, ∃ w : List Bool,         w.foldr (fun bit acc => if bit then fb acc else fa acc) 0 = i) ∧       (∀ mword : List Bool, ∃ word : List Bool,         ∀ i < n,           word.foldr (fun bit acc => if bit then fb acc else fa acc) (σ i) =           σ (mword.foldr (fun bit acc => if bit then ga (gb (gb acc)) else ga (gb acc)) i))

namespace TripleBlocks

def rot (k i : ℕ) := if i < 3*k then (if i%3 = 2 then i-2 else i+1) else i
def back (k i : ℕ) := if i < 3*k then (if i%3 = 0 then i+2 else i-1) else i

theorem standard {n : ℕ} (b : Fin n → Fin n) (hb : ∀ i, b (b (b i)) = i) :
    ∃ k : ℕ, 3*k ≤ n ∧ ∃ e : Fin n ≃ Fin n, ∀ i, (e (b i)).val = rot k (e i).val := by
  classical
  let R := {x : Fin n // x < b x ∧ x < b (b x)}
  let F := {x : Fin n // b x = x}
  let T := (R × Fin 3) ⊕ F
  let read (x : Fin n) (j : Fin 3) :=
    if j = 0 then x else if j = 1 then b x else b (b x)
  let val : T → Fin n := Sum.elim (fun q => read q.1.val q.2) (fun x => x.val)
  have covers : Function.Surjective val := by
    intro x
    by_cases h : b x = x
    · exact ⟨.inr ⟨x,h⟩,rfl⟩
    have h' : b (b x) ≠ x := fun he => h (by simpa [he] using hb x)
    have h'' : b (b x) ≠ b x := by
      intro he
      apply h'
      exact (congrArg b he).symm.trans (hb x)
    by_cases h0 : x < b x ∧ x < b (b x)
    · exact ⟨.inl (⟨x,h0⟩,0),rfl⟩
    by_cases h1 : b x < x ∧ b x < b (b x)
    · have h2 : b x < b (b x) ∧ b x < b (b (b x)) := by rw [hb]; omega
      exact ⟨.inl (⟨b x,h2⟩,2),hb x⟩
    have h2 : b (b x) < b (b (b x)) ∧ b (b x) < b (b (b (b x))) := by
      rw [hb x]; omega
    exact ⟨.inl (⟨b (b x),h2⟩,1),hb x⟩
  let root (x : Fin n) := min x (min (b x) (b (b x)))
  have rootB (x) : root (b x) = root x := by
    unfold root
    rw [hb]
    grind
  have rootR (r : R) (j : Fin 3) : root (read r.val j) = r.val := by
    have h : root r.val = r.val :=
      min_eq_left (le_min r.property.1.le r.property.2.le)
    unfold read
    split_ifs <;> simp only [rootB,h]
  have distinct (r : R) : b (b r.val) ≠ b r.val := by
    intro h
    exact r.property.2.ne ((hb _).symm.trans (congrArg b h))
  have nofixed (r : R) (j : Fin 3) (y : F) (h : read r.val j = y.val) : False := by
    have hy : root y.val = y.val := by simp [root,y.property]
    have he := (rootR r j).symm.trans ((congrArg root h).trans hy)
    exact r.property.1.ne (by rw [he,y.property])
  have one : Function.Injective val := by
    rintro (⟨r,j⟩|x) (⟨s,k⟩|y) h
    · change read r.val j = read s.val k at h
      have rs : r = s :=
        Subtype.ext ((rootR r j).symm.trans ((congrArg root h).trans (rootR s k)))
      subst s
      have h1 := r.property.1.ne
      have h2 := r.property.2.ne
      have h3 := distinct r
      fin_cases j <;> fin_cases k <;> simp [read] at h ⊢ <;> grind
    · exact (nofixed r j y h).elim
    · exact (nofixed s k x h.symm).elim
    · exact congrArg Sum.inr (Subtype.ext h)
  let e : T ≃ Fin n := Equiv.ofBijective val ⟨one,covers⟩
  let k := Fintype.card R
  let l := Fintype.card F
  have eq : k*3+l = n := by
    simpa [T,k,l] using Fintype.card_congr e
  let f : T ≃ Fin n :=
    ((Equiv.sumCongr ((Equiv.prodCongr (Fintype.equivFin R) (Equiv.refl (Fin 3))).trans
      finProdFinEquiv) (Fintype.equivFin F)).trans finSumFinEquiv).trans (finCongr eq)
  have left (r : R) (j : Fin 3) :
      (f (.inl (r,j))).val = j.val + 3*((Fintype.equivFin R) r).val := rfl
  have right (x : F) : (f (.inr x)).val = k*3 + ((Fintype.equivFin F) x).val := rfl
  refine ⟨k,by omega,e.symm.trans f,?_⟩
  intro i
  obtain ⟨q,rfl⟩ := e.surjective i
  simp only [Equiv.trans_apply, Equiv.symm_apply_apply]
  rcases q with ⟨r,j⟩|x
  · have next : b (e (.inl (r,j))) = e (.inl (r,j+1)) := by
      change b (read r.val j) = read r.val (j+1)
      fin_cases j
      · rfl
      · rfl
      · exact hb _
    rw [next,Equiv.symm_apply_apply,left,left]
    have lt : ((Fintype.equivFin R) r).val < k := Fin.isLt _
    fin_cases j <;> simp [rot] <;> first | omega | split_ifs <;> omega
  · have hx : b (e (.inr x)) = e (.inr x) := x.property
    rw [hx,Equiv.symm_apply_apply,right,rot,if_neg (by omega)]

end TripleBlocks
namespace TripleBlocks

theorem transit {n : ℕ} (a b : ℕ → ℕ) (hn : 0 < n)
    (ha : ∀ i < n, a i < n) (hb : ∀ i < n, b i < n)
    (ha2 : ∀ i < n, a (a i) = i) (hb3 : ∀ i < n, b (b (b i)) = i)
    (reach : ∀ i < n, ∃ w : List (Fin 3),
      w.foldr (fun step acc =>
        if step = 0 then a acc else if step = 1 then b acc else b (b acc)) 0 = i)
    (P : ℕ → Prop) (pa : ∀ i < n, P i → P (a i)) (pb : ∀ i < n, P i → P (b i))
    (start : ∃ i < n, P i) : ∀ i < n, P i := by
  have ea (i) (hi : i < n) : P (a i) ↔ P i :=
    ⟨fun h => ha2 i hi ▸ pa _ (ha _ hi) h, pa _ hi⟩
  have eb (i) (hi : i < n) : P (b i) ↔ P i :=
    ⟨fun h => hb3 i hi ▸ pb _ (hb _ (hb _ hi)) (pb _ (hb _ hi) h), pb _ hi⟩
  let step (j : Fin 3) (x : ℕ) := if j = 0 then a x else if j = 1 then b x else b (b x)
  have aux (w : List (Fin 3)) :
      w.foldr step 0 < n ∧ (P (w.foldr step 0) ↔ P 0) := by
    induction w with
    | nil => exact ⟨hn,Iff.rfl⟩
    | cons j w ih =>
      rw [List.foldr_cons]
      unfold step at *
      split_ifs
      · exact ⟨ha _ ih.1,(ea _ ih.1).trans ih.2⟩
      · exact ⟨hb _ ih.1,(eb _ ih.1).trans ih.2⟩
      · exact ⟨hb _ (hb _ ih.1),(eb _ (hb _ ih.1)).trans ((eb _ ih.1).trans ih.2)⟩
  have all (i) (hi : i < n) : P i ↔ P 0 := by
    obtain ⟨w,rfl⟩ := reach i hi
    exact (aux w).2
  obtain ⟨j,hj,h⟩ := start
  exact fun i hi => (all i hi).mpr ((all j hj).mp h)

theorem transport {n : ℕ} (σ f g : ℕ → ℕ)
    (hf : ∀ i < n, f i < n) (h : ∀ i < n, g (σ i) = σ (f i))
    (m : ℕ) (hm : ∀ i < n, f^[m] i = i) :
    ∀ i < n, g^[m] (σ i) = σ i := by
  have aux (l i : ℕ) (hi : i < n) : g^[l] (σ i) = σ (f^[l] i) := by
    induction l generalizing i with
    | zero => rfl
    | succ l ih =>
      rw [Function.iterate_succ_apply,Function.iterate_succ_apply,h i hi,ih _ (hf i hi)]
  intro i hi
  rw [aux m i hi,hm i hi]

end TripleBlocks

open TripleBlocks

theorem OMA.solution : OMA.R_mo_198749_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro n a b hn ha hb ha2 hb3 h7 h10 reach
  let B (i : Fin n) : Fin n := ⟨b i,hb _ i.isLt⟩
  obtain ⟨k,hk,e,he⟩ := standard B (fun i => Fin.ext (hb3 _ i.isLt))
  let σ (i : ℕ) := if h : i < n then (e ⟨i,h⟩).val else i
  let τ (i : ℕ) := if h : i < n then (e.symm ⟨i,h⟩).val else i
  have s (i) (hi : i < n) : σ i < n := by rw [show σ i = _ from dif_pos hi]; exact Fin.isLt _
  have t (i) (hi : i < n) : τ i < n := by rw [show τ i = _ from dif_pos hi]; exact Fin.isLt _
  have st (i) (hi : i < n) : σ (τ i) = i := by
    simp [σ, τ, hi, Fin.isLt]
  have ts (i) (hi : i < n) : τ (σ i) = i := by
    simp [σ, τ, hi, Fin.isLt]
  let A (i) := σ (a (τ i))
  have ca (i) (hi : i < n) : A (σ i) = σ (a i) := by simp [A, ts _ hi]
  have cb (i) (hi : i < n) : rot k (σ i) = σ (b i) := by
    simpa only [σ, dif_pos hi, dif_pos (hb i hi)] using (he ⟨i,hi⟩).symm
  have cb2 (i) (hi : i < n) : back k (σ i) = σ (b (b i)) := by
    rw [← cb _ (hb _ hi),← cb i hi]
    unfold back rot
    split_ifs <;> omega
  refine ⟨k,A,σ,τ,hk,fun i hi => ⟨s _ hi,t _ hi,st _ hi,ts _ hi⟩,
    fun i hi => s _ (ha _ (t _ hi)),?_,?_,?_,?_,?_⟩
  · intro i hi
    have hu := t i hi
    have h := ca (a (τ i)) (ha _ hu)
    rw [ha2 _ hu,st _ hi] at h
    exact h
  · intro i hi
    have eq (j) (hj : j < n) : A (rot k (σ j)) = σ (a (b j)) := by
      rw [cb j hj,ca _ (hb _ hj)]
    have r := transport σ (fun y => a (b y)) (fun y => A (rot k y))
      (fun j hj => ha _ (hb _ hj)) eq 7 h7 (τ i) (t i hi)
    rw [st i hi] at r
    exact r
  · intro i hi
    have eq (j) (hj : j < n) :
        A (back k (A (rot k (σ j)))) = σ (a (b (b (a (b j))))) := by
      have h := ha _ (hb _ hj)
      rw [cb j hj,ca _ (hb _ hj),cb2 _ h,ca _ (hb _ (hb _ h))]
    have r := transport σ (fun y => a (b (b (a (b y)))))
      (fun y => A (back k (A (rot k y))))
      (fun j hj => ha _ (hb _ (hb _ (ha _ (hb _ hj))))) eq 10 h10 (τ i) (t i hi)
    rw [st i hi] at r
    exact r
  · let step (bit : Bool) (x : ℕ) := if bit then rot k x else A x
    let P (j : ℕ) := ∃ w : List Bool, w.foldr step 0 = σ j
    have pa (j) (hj : j < n) : P j → P (a j) := by
      rintro ⟨w,hw⟩
      exact ⟨false :: w,(congrArg A hw).trans (ca j hj)⟩
    have pb (j) (hj : j < n) : P j → P (b j) := by
      rintro ⟨w,hw⟩
      exact ⟨true :: w,(congrArg (rot k) hw).trans (cb j hj)⟩
    have start : ∃ j < n, P j := ⟨τ 0,t _ hn,[],(st _ hn).symm⟩
    intro i hi
    obtain ⟨w,hw⟩ := transit a b hn ha hb ha2 hb3 reach P pa pb start (τ i) (t i hi)
    exact ⟨w,hw.trans (st i hi)⟩
  · intro mword
    let old (bit : Bool) (x : ℕ) := if bit then a (b (b x)) else a (b x)
    let step (bit : Bool) (x : ℕ) := if bit then rot k x else A x
    have aux (l : List Bool) : ∃ w : List Bool, ∀ i < n,
        l.foldr old i < n ∧ w.foldr step (σ i) = σ (l.foldr old i) := by
      induction l with
      | nil => exact ⟨[],fun _ hi => ⟨hi,rfl⟩⟩
      | cons bit l ih =>
        obtain ⟨w,hw⟩ := ih
        cases bit
        · refine ⟨false::true::w,fun i hi => ?_⟩
          obtain ⟨h,hh⟩ := hw i hi
          refine ⟨ha _ (hb _ h),?_⟩
          change A (rot k (w.foldr step (σ i))) = σ (a (b (l.foldr old i)))
          rw [hh,cb _ h,ca _ (hb _ h)]
        · refine ⟨false::true::true::w,fun i hi => ?_⟩
          obtain ⟨h,hh⟩ := hw i hi
          refine ⟨ha _ (hb _ (hb _ h)),?_⟩
          change A (rot k (rot k (w.foldr step (σ i)))) = σ (a (b (b (l.foldr old i))))
          rw [hh,cb _ h,cb _ (hb _ h),ca _ (hb _ (hb _ h))]
    obtain ⟨w,hw⟩ := aux mword
    exact ⟨w,fun i hi => (hw i hi).2⟩
