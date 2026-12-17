import OMAReductions.R_mo_82173_R1
import Mathlib

-- Reduction mo-82173.R1.H2.R1 of step mo-82173.R1.H2
-- Credit: @Falcury
-- The metric criterion is due to P. Papasoglu, Invent. Math. 121 (1995), 323–334.

namespace OMA.R_mo_82173_R1_H2_R1
open OMA.S_mo_82173
namespace AutoCenter
variable {A G σ : Type} [Group G]

/-- A finite summary built by adding one letter on the left gives a
left-to-right recognizer by composing its transition functions. -/
lemma fold_regular {S : Type} [Finite S] (f : List A → S) (step : A → S → S)
    (h : ∀ a w, f (a :: w) = step a (f w)) (ok : S → Prop) :
    Language.IsRegular {w | ok (f w)} := by
  classical
  let M : DFA A (S → S) := {
    start := id
    step := fun F a => F ∘ step a
    accept := {F | ok (F (f []))} }
  have e (w : List A) (F : S → S) : M.evalFrom F w (f []) = F (f w) := by
    induction w generalizing F with
    | nil => rfl
    | cons a w ih => rw [DFA.evalFrom_cons,ih,h]; rfl
  refine ⟨S → S,Fintype.ofFinite _,M,?_⟩
  ext w
  change ok (M.evalFrom id w (f [])) ↔ ok (f w)
  rw [e]; rfl

lemma padded_cons (a b : A) (u v : List A) :
    paddedPair (a::u) (b::v) = (some a,some b) :: paddedPair u v := by
  unfold paddedPair
  simp only [List.length_cons,show max (u.length+1) (v.length+1) = max u.length v.length + 1 by omega]
  rw [List.ofFn_succ]
  simp

lemma padded_nil (b : A) (v : List A) :
    paddedPair ([] : List A) (b::v) = (none,some b) :: paddedPair [] v := by
  unfold paddedPair
  simp [List.ofFn_succ]

lemma lex_head [LinearOrder A] (a b : A) (u v : List A) :
    List.Lex (· < ·) (a::u) (b::v) ↔ a < b ∨ (a = b ∧ List.Lex (· < ·) u v) := by
  constructor
  · intro l
    cases l with
    | cons h => exact Or.inr ⟨rfl,h⟩
    | rel h => exact Or.inl h
  rintro (lt|⟨rfl,g⟩)
  · exact .rel lt
  exact .cons g

lemma padded_inj {u v x y : List A} (h : paddedPair u v = paddedPair x y) : u = x ∧ v = y := by
  have co (s t : List A) (i : ℕ) :
      (paddedPair s t)[i]?.getD (none,none) = (s[i]?,t[i]?) := by
    rw [paddedPair,List.getElem?_ofFn]
    split
    · rfl
    simp [List.getElem?_eq_none (show s.length ≤ i by omega),
      List.getElem?_eq_none (show t.length ≤ i by omega)]
  have eq (i : ℕ) : (u[i]?,v[i]?) = (x[i]?,y[i]?) := by rw [← co,← co,h]
  exact ⟨List.ext_getElem? fun i => (Prod.mk.inj (eq i)).1,
    List.ext_getElem? fun i => (Prod.mk.inj (eq i)).2⟩

set_option maxHeartbeats 800000 in
theorem normal_forms [Finite A] (gen : A → G) (L : Language A) (ha : IsAutomaticStructure gen L) :
    ∃ B : Language A, B.IsRegular ∧
      (∀ g, ∃ w ∈ B, wordValue gen w = g) ∧ Set.InjOn (wordValue gen) B := by
  classical
  obtain ⟨n,⟨e⟩⟩ := Finite.exists_equiv_fin A
  let _ := LinearOrder.lift' e e.injective
  obtain ⟨σ,fs,M,hM⟩ := ha.2.2.2 1 (Set.mem_insert _ _)
  let run (q : σ) (u v : List A) : Prop :=
    M.evalFrom q (paddedPair u v) ∈ M.accept

  let book (v : List A)
      (q : σ) : Prop × Prop × Prop × Prop :=
    (run q [] v,
     ∃ u : List A, u.length < v.length ∧ run q u v,
     ∃ u : List A, u.length = v.length ∧ run q u v,
     ∃ u : List A, u.length = v.length ∧ List.Lex (· < ·) u v ∧ run q u v)

  let advance (b : A)
      (F : σ → Prop × Prop × Prop × Prop) (q : σ) : Prop × Prop × Prop × Prop :=
    let v := F (M.step q (none,some b))
    let t (a) := F (M.step q (some a,some b))
    (v.1, v.1 ∨ ∃ a, (t a).2.1, ∃ a, (t a).2.2.1,
      ∃ a, (a < b ∧ (t a).2.2.1) ∨ (a = b ∧ (t a).2.2.2))

  have book_cons (b : A) (v : List A) :
      book (b::v) = advance b (book v) := by
    funext q
    simp only [book,advance,Prod.mk.injEq,run,padded_nil,DFA.evalFrom_cons]
    refine ⟨trivial,propext ?_,propext ?_,propext ?_⟩
    · constructor
      · rintro ⟨(_|⟨a,u⟩),l,e⟩
        · exact Or.inl (by simpa only [padded_nil,DFA.evalFrom_cons] using e)
        · exact Or.inr ⟨a,u,by simpa using l,by simpa only [padded_cons,DFA.evalFrom_cons] using e⟩
      rintro (e|⟨a,u,l,e⟩)
      · exact ⟨[],by simp,by simpa only [padded_nil,DFA.evalFrom_cons] using e⟩
      exact ⟨a::u,by simpa using l,by simpa only [padded_cons,DFA.evalFrom_cons] using e⟩
    · constructor
      · rintro ⟨(_|⟨a,u⟩),l,e⟩
        · simp at l
        exact ⟨a,u,by simpa using l,by simpa only [padded_cons,DFA.evalFrom_cons] using e⟩
      rintro ⟨a,u,l,e⟩
      exact ⟨a::u,by simpa using l,by simpa only [padded_cons,DFA.evalFrom_cons] using e⟩
    constructor
    · rintro ⟨(_|⟨a,u⟩),l,h,e⟩
      · simp at l
      rw [padded_cons,DFA.evalFrom_cons] at e
      rcases (lex_head a b u v).mp h with lt|⟨eq,h'⟩
      · exact ⟨a,Or.inl ⟨lt,u,by simpa using l,e⟩⟩
      exact ⟨a,Or.inr ⟨eq,u,by simpa using l,h',e⟩⟩
    rintro ⟨a,⟨lt,u,l,e⟩|⟨rfl,u,l,g,e⟩⟩
    · exact ⟨a::u,by simpa using l,.rel lt,by simpa only [padded_cons,DFA.evalFrom_cons] using e⟩
    exact ⟨a::u,by simpa using l,.cons g,by simpa only [padded_cons,DFA.evalFrom_cons] using e⟩

  let Bad : Language A := {v | (book v M.start).2.1 ∨ (book v M.start).2.2.2}
  have reg : Bad.IsRegular := fold_regular (book) (advance) (book_cons)
    (fun F => (F M.start).2.1 ∨ (F M.start).2.2.2)
  have read (u v : List A) : run M.start u v ↔
      u ∈ L ∧ v ∈ L ∧ wordValue gen u = wordValue gen v := by
    change paddedPair u v ∈ M.accepts ↔ _
    rw [hM]
    constructor
    · rintro ⟨x,hx,y,hy,eq,h⟩
      obtain ⟨rfl,rfl⟩ := padded_inj eq
      exact ⟨hx,hy,by simpa using h⟩
    rintro ⟨hu,hv,eq⟩
    exact ⟨u,hu,v,hv,rfl,by simpa using eq⟩
  let lt := List.Shortlex (α := A) (· < ·)
  have desc (v) : v ∈ Bad ↔ ∃ u ∈ L, v ∈ L ∧ wordValue gen u = wordValue gen v ∧ lt u v := by
    change ((book v M.start).2.1 ∨ (book v M.start).2.2.2) ↔ _
    constructor
    · rintro (⟨u,l,r⟩|⟨u,l,g,r⟩)
      · obtain ⟨a,b,c⟩ := (read u v).mp r
        exact ⟨u,a,b,c,List.Shortlex.of_length_lt l⟩
      obtain ⟨a,b,c⟩ := (read u v).mp r
      exact ⟨u,a,b,c,List.Shortlex.of_lex l g⟩
    rintro ⟨u,a,b,c,d⟩
    have r := (read u v).mpr ⟨a,b,c⟩
    rcases List.shortlex_def.mp d with h|⟨l,g⟩
    · exact Or.inl ⟨u,h,r⟩
    exact Or.inr ⟨u,l,g,r⟩
  refine ⟨L ⊓ Badᶜ,ha.2.1.inf reg.compl,?_,?_⟩
  · intro g
    let s := {w | w ∈ L ∧ wordValue gen w = g}
    have ne : s.Nonempty := ha.2.2.1 g
    have wf : WellFounded lt :=
      List.Shortlex.wf (Finite.wellFounded_of_trans_of_irrefl _)
    obtain ⟨ml,mg⟩ := wf.min_mem s ne
    refine ⟨_,⟨ml,?_⟩,mg⟩
    intro b
    obtain ⟨u,hu,_,eq,h⟩ := (desc _).mp b
    exact wf.not_lt_min s (show u ∈ s from ⟨hu,eq.trans mg⟩) h
  rintro u ⟨hu,nu⟩ v ⟨hv,nv⟩ eq
  exact Std.Trichotomous.trichotomous (r:=lt) u v
    (fun h => nv ((desc v).mpr ⟨u,hu,hv,eq,h⟩))
    (fun h => nu ((desc u).mpr ⟨v,hv,hu,eq.symm,h⟩))

lemma val_app (gen : A → G) (u v : List A) :
    wordValue gen (u ++ v) = wordValue gen u * wordValue gen v := by
  simp [wordValue]

lemma loop_value (M : DFA A σ) (q : σ) (gen : A → G)
    (u : List A) (pos : u ≠ []) (l : M.evalFrom q u = q)
    (n : ℕ) (np : 0 < n) :
    ∃ r : List A, 0 < r.length ∧ M.evalFrom q r = q ∧ wordValue gen r = wordValue gen u ^ n := by
  induction n with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨u,List.length_pos_iff.mpr pos,l,by simp⟩
    | succ n =>
      obtain ⟨w,sz,loop,val⟩ := ih (by omega)
      exact ⟨w++u,by simp; omega,by rw [DFA.evalFrom_of_append,loop,l],
        by rw [val_app,val,pow_succ _ (n+1)]⟩

lemma loop_bound [Fintype σ] (M : DFA A σ) (gen : A → G)
    (P : σ → G → Prop) (power : ∀ q u, M.evalFrom q u = q →
      ∃ n : ℕ, 0 < n ∧ P q (wordValue gen u ^ n)) :
    ∃ K : ℕ, ∀ q : σ, ∀ u : List A, 0 < u.length → M.evalFrom q u = q →
      ∃ r : List A, 0 < r.length ∧ r.length ≤ K ∧ M.evalFrom q r = q ∧ P q (wordValue gen r) := by
  classical
  have one (q : σ) : ∃ K : ℕ, ∀ u : List A, 0 < u.length → M.evalFrom q u = q →
      ∃ r : List A, 0 < r.length ∧ r.length ≤ K ∧ M.evalFrom q r = q ∧ P q (wordValue gen r) := by
    by_cases h : ∃ u : List A, 0 < u.length ∧ M.evalFrom q u = q
    · obtain ⟨u,ul,loop⟩ := h
      obtain ⟨n,np,hn⟩ := power q u loop
      obtain ⟨r,rp,rl,rv⟩ := loop_value M q gen u (List.length_pos_iff.mp ul) loop n np
      exact ⟨r.length,fun _ _ _ => ⟨r,rp,le_rfl,rl,by rw [rv]; exact hn⟩⟩
    exact ⟨0,fun u p l => (h ⟨u,p,l⟩).elim⟩
  choose k hk using one
  refine ⟨Finset.univ.sup k,?_⟩
  intro q u p l
  obtain ⟨r,rp,b,rl,rv⟩ := hk q u p l
  exact ⟨r,rp,b.trans (Finset.le_sup (Finset.mem_univ _)),rl,rv⟩

lemma wide_loop [Fintype σ] (M : DFA A σ) (w : List A) (K : ℕ)
    (hw : Fintype.card σ * (K+1) ≤ w.length) :
    ∃ (q : σ) (a b c : List A), w = a ++ b ++ c ∧ K < b.length ∧
      M.eval a = q ∧ M.evalFrom q b = q := by
  let f (i : Fin (Fintype.card σ + 1)) := M.eval (w.take (i.val * (K+1)))
  obtain ⟨i,j,ne,e⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog lt : i < j generalizing i j
  · exact this j i ne.symm e.symm (lt_of_le_of_ne (le_of_not_gt lt) ne.symm)
  let u := i.val * (K+1)
  let v := j.val * (K+1)
  have vw : v ≤ w.length := (Nat.mul_le_mul_right _ (show j.val ≤ Fintype.card σ by omega)).trans hw
  have gap : u + (K+1) ≤ v := by
    unfold u v; rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ lt
  have sv : (w.take v).length = v := by simp [Nat.min_eq_left vw]
  refine ⟨f i,(w.take v).take u,(w.take v).drop u,w.drop v,?_,?_,?_,?_⟩
  · rw [List.take_append_drop,List.take_append_drop]
  · rw [List.length_drop,sv]; omega
  · rw [List.take_take,Nat.min_eq_left (show u ≤ v by omega)]
  change M.evalFrom (M.evalFrom M.start (w.take u)) _ = _
  rw [← show (w.take v).take u = w.take u by rw [List.take_take,Nat.min_eq_left (by omega : u ≤ v)],
    ← DFA.evalFrom_of_append,List.take_append_drop]
  exact e.symm

theorem power_rel (rank : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f)
    (z : G) (inf : Function.Injective fun i : ℤ => z^i)
    (g : G) (c : Commute z g) : ∃ n : ℕ, 0 < n ∧ ∃ i : ℤ, g^n = z^i := by
  by_contra hn
  let f : Multiplicative (ℤ × ℤ) →* G := {
    toFun := fun x => g ^ x.toAdd.1 * z ^ x.toAdd.2
    map_one' := by change g^(0:ℤ) * z^(0:ℤ) = 1; simp
    map_mul' := by
      intro x y
      change g^(x.toAdd.1+y.toAdd.1) * z^(x.toAdd.2+y.toAdd.2) = _
      rw [zpow_add,zpow_add,mul_assoc,← mul_assoc (g^y.toAdd.1),
        (c.zpow_zpow x.toAdd.2 y.toAdd.1).eq.symm,mul_assoc,mul_assoc] }
  have ker (x) (hx : f x = 1) : x = 1 := by
    change g ^ x.toAdd.1 * z ^ x.toAdd.2 = 1 at hx
    have e : g ^ x.toAdd.1 = z ^ (-x.toAdd.2) := by
      rw [zpow_neg]; exact eq_inv_of_mul_eq_one_left hx
    have a : x.toAdd.1 = 0 := by
      by_contra ne
      refine hn ⟨x.toAdd.1.natAbs,by omega,?_⟩
      rw [← zpow_natCast,Int.natCast_natAbs]
      rcases le_total 0 x.toAdd.1 with h|h
      · rw [abs_of_nonneg h]; exact ⟨_,e⟩
      rw [abs_of_nonpos h,zpow_neg,e,← zpow_neg]
      exact ⟨_,rfl⟩
    rw [a,zpow_zero,one_mul] at hx
    have b : x.toAdd.2 = 0 := inf (hx.trans (zpow_zero z).symm)
    exact Multiplicative.toAdd.injective (Prod.ext a b)
  refine rank ⟨f,fun x y h => ?_⟩
  exact mul_inv_eq_one.mp (ker (x*y⁻¹) (by rw [map_mul,map_inv,h,mul_inv_cancel]))


lemma commute_cut (M : DFA A σ) (gen : A → G)
    (inj : Set.InjOn (wordValue gen) M.accepts)
    (q : σ) (a b c r : List A) (ok : a ++ b ++ c ∈ M.accepts)
    (aq : M.eval a = q) (bl : M.evalFrom q b = q) (rl : M.evalFrom q r = q)
    (short : r.length ≤ b.length) (com : Commute (wordValue gen r) (wordValue gen b)) :
    ∃ t : List A, b = r ++ t ∧ a ++ t ++ c ∈ M.accepts := by
  have fin : M.evalFrom q c ∈ M.accept := by
    rw [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append,DFA.evalFrom_of_append,
      show M.evalFrom M.start a = q from aq,bl] at ok
    exact ok
  have ins (u v) (hu : M.evalFrom q u = q) (hv : M.evalFrom q v = q) :
      a ++ (u ++ v) ++ c ∈ M.accepts := by
    rw [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append,DFA.evalFrom_of_append,
      show M.evalFrom M.start a = q from aq,DFA.evalFrom_of_append,hu,hv]
    exact fin
  have e : r ++ b = b ++ r :=
    List.append_cancel_left (List.append_cancel_right (inj (ins r b rl bl) (ins b r bl rl)
      (by simp only [val_app,com.eq])))
  have sub := congrArg (List.take r.length) e
  rw [List.take_append_of_le_length (le_refl _),List.take_length,
    List.take_append_of_le_length short] at sub
  have eq : b = r ++ b.drop r.length := by
    exact (List.take_append_drop r.length b).symm.trans (by rw [← sub])
  refine ⟨_,eq,?_⟩
  have t := congrArg (M.evalFrom q) eq
  rw [bl,DFA.evalFrom_of_append,rl] at t
  rw [DFA.mem_accepts,DFA.eval,DFA.evalFrom_of_append,DFA.evalFrom_of_append,
    show M.evalFrom M.start a = q from aq,← t]
  exact fin

set_option maxHeartbeats 800000 in
lemma finite_reps [Finite A] [Fintype σ] (M : DFA A σ) (gen : A → G)
    (sur : ∀ g, ∃ w ∈ M.accepts, wordValue gen w = g)
    (inj : Set.InjOn (wordValue gen) M.accepts) (z : G)
    (fc : (Set.range fun x : G => x⁻¹*z*x).Finite)
    (rel : ∀ g, Commute z g → ∃ n : ℕ, 0 < n ∧ ∃ i : ℤ, g^n = z^i) :
    ∃ F : Set G, F.Finite ∧ ∀ g : G, ∃ i : ℤ, ∃ f ∈ F, g = z^i*f := by
  classical
  let _ := fc.fintype
  let N :    DFA A (σ × Set.range (fun x : G => x⁻¹*z*x)) := {
    start := (M.start,⟨z,1,by simp⟩)
    accept := {p | p.1 ∈ M.accept}
    step := fun p a => (M.step p.1 a,⟨(gen a)⁻¹*p.2.val*gen a, by
      obtain ⟨x,hx⟩ := p.2.property
      exact ⟨x*gen a,by rw [← hx]; group⟩⟩) }

  have track_eval (w : List A) (p) :
      (N.evalFrom p w).1 = M.evalFrom p.1 w ∧
      (N.evalFrom p w).2.val = (wordValue gen w)⁻¹*p.2.val*wordValue gen w := by
    induction w generalizing p with
    | nil => simp [wordValue]
    | cons a w ih =>
      rw [DFA.evalFrom_cons,DFA.evalFrom_cons]
      have h := ih (N.step p a)
      refine ⟨h.1,?_⟩
      rw [h.2,show wordValue gen (a::w) = gen a * wordValue gen w by simp [wordValue]]
      change _⁻¹ * ((gen a)⁻¹*p.2.val*gen a) * _ = _
      group

  have comm (q) (u) (l : N.evalFrom q u = q) : Commute q.2.val (wordValue gen u) := by
    have e := (track_eval u q).2
    rw [show N.evalFrom q u = q from l] at e
    unfold Commute SemiconjBy
    calc
      _ = wordValue gen u * ((wordValue gen u)⁻¹*q.2.val*wordValue gen u) := by group
      _ = _ := by rw [← e]
  have power (q) (u) (l : N.evalFrom q u = q) :
      ∃ n : ℕ, 0 < n ∧ ∃ i : ℤ, wordValue gen u ^ n = q.2.val^i := by
    obtain ⟨x,hx⟩ := q.2.property
    let C := MulAut.conj x
    have cz : C q.2.val = z := by rw [← hx]; simp [C,MulAut.conj_apply,mul_assoc]
    have cc := congrArg C (comm q u l).eq
    rw [map_mul,map_mul,cz] at cc
    obtain ⟨n,np,i,hi⟩ := rel _ cc
    exact ⟨n,np,i,C.injective (by rw [map_pow,map_zpow,cz,hi])⟩
  obtain ⟨K,bound⟩ := loop_bound N gen (fun q g => ∃ i : ℤ, g = q.2.val^i) power
  let B := Fintype.card (σ × Set.range (fun x : G => x⁻¹*z*x)) * (K+1)
  refine ⟨_,(List.finite_length_le A B).image (wordValue gen),?_⟩
  intro g
  let P (n : ℕ) := ∃ w ∈ M.accepts, w.length = n ∧ ∃ i : ℤ, g = z^i * wordValue gen w
  have ex : ∃ n, P n := by
    obtain ⟨w,ok,v⟩ := sur g
    exact ⟨_,w,ok,rfl,0,by simp [v]⟩
  obtain ⟨w,ok,len,i,gi⟩ := Nat.find_spec ex
  refine ⟨i,_,⟨w,?_,rfl⟩,gi⟩
  change w.length ≤ B
  by_contra! h
  obtain ⟨q,a,b,c,rfl,big,aq,bl⟩ := wide_loop N w K h.le
  obtain ⟨r,rp,rs,rl,j,rj⟩ := bound q b (by omega) bl
  have lift (u) (l : N.evalFrom q u = q) : M.evalFrom q.1 u = q.1 :=
    (track_eval u q).1.symm.trans (congrArg Prod.fst l)
  have a1 : M.eval a = q.1 := (track_eval a N.start).1.symm.trans (congrArg Prod.fst aq)
  have a2 : q.2.val = (wordValue gen a)⁻¹*z*wordValue gen a :=
    (congrArg (fun p => p.2.val) aq.symm).trans (track_eval a N.start).2
  obtain ⟨t,bt,ok'⟩ := commute_cut M gen inj q.1 a b c r ok a1 (lift b bl) (lift r rl)
    (by omega) (by rw [rj]; exact (comm q b bl).zpow_left _)
  have rj' : wordValue gen r = (wordValue gen a)⁻¹*z^j*wordValue gen a := by
    rw [rj,a2]
    simpa only [MulAut.conj_apply,inv_inv] using
      (map_zpow (MulAut.conj (wordValue gen a)⁻¹) z j).symm
  have small : P (a ++ t ++ c).length := by
    refine ⟨_,ok',rfl,i+j,?_⟩
    rw [gi,bt,zpow_add]
    simp only [val_app,rj']
    group
  have m := Nat.find_min' ex small
  rw [bt] at len
  simp only [List.length_append] at m len
  omega

lemma at_most (gen : A → G) (x y : G) (w : List A) (v : wordValue gen w = x⁻¹*y) :
    wordDist gen x y ≤ w.length := Nat.sInf_le ⟨w,rfl,v⟩

lemma shortest (gen : A → G) (sur : Function.Surjective (wordValue gen)) (x y : G) :
    ∃ w, List.length w = wordDist gen x y ∧ wordValue gen w = x⁻¹*y := by
  obtain ⟨w,v⟩ := sur (x⁻¹*y)
  exact Nat.sInf_mem (s := {n | ∃ u : List A, u.length = n ∧ wordValue gen u = x⁻¹*y})
    ⟨_,w,rfl,v⟩

lemma tri (gen : A → G) (sur : Function.Surjective (wordValue gen)) (x y z : G) :
    wordDist gen x z ≤ wordDist gen x y + wordDist gen y z := by
  obtain ⟨w,l,v⟩ := shortest gen sur x y
  obtain ⟨t,m,u⟩ := shortest gen sur y z
  rw [← l,← m,← List.length_append]
  exact at_most gen x z _ (by rw [val_app,v,u]; group)

lemma symm_dist (gen : A → G) (sur : Function.Surjective (wordValue gen))
    (inv : ∀ a, ∃ b, gen b = (gen a)⁻¹) (x y : G) : wordDist gen x y = wordDist gen y x := by
  have rev (w : List A) : ∃ t, List.length t = w.length ∧ wordValue gen t = (wordValue gen w)⁻¹ := by
    induction w with
    | nil => exact ⟨[],rfl,by simp [wordValue]⟩
    | cons a w ih =>
      obtain ⟨b,hb⟩ := inv a
      obtain ⟨t,l,v⟩ := ih
      exact ⟨t++[b],by simp [l],by rw [val_app,v]; simp [wordValue,hb]⟩
  have le (a b) : wordDist gen a b ≤ wordDist gen b a := by
    obtain ⟨w,l,v⟩ := shortest gen sur b a
    obtain ⟨t,m,u⟩ := rev w
    rw [← l,← m]
    exact at_most gen a b t (by rw [u,v]; group)
  exact le_antisymm (le x y) (le y x)

theorem line_bound (gen : A → G) (sur : Function.Surjective (wordValue gen))
    (inv : ∀ a, ∃ b, gen b = (gen a)⁻¹) (f : G → ℤ) (K C : ℕ)
    (step : ∀ g a, f (g * gen a) ≤ f g + K)
    (near : ∀ x y, f x ≤ f y → f y ≤ f x + K → wordDist gen x y ≤ C) :
    WordHyperbolic gen := by
  have sym := symm_dist gen sur inv
  have tr := tri gen sur
  have cut (x y z : G) (w : List A) (v : x * wordValue gen w = z)
      (xy : f x ≤ f y) (yz : f y ≤ f z) :
      wordDist gen x y + wordDist gen y z ≤ w.length + 2*C := by
    induction w generalizing x with
    | nil =>
      simp [wordValue] at v
      subst z
      rw [sym y x]
      have := near x y xy (by omega)
      omega
    | cons a w ih =>
      have t : x * gen a * wordValue gen w = z := by
        simpa [wordValue,mul_assoc] using v
      let p := x * gen a
      have xp : wordDist gen x p ≤ 1 :=
        at_most gen x p [a] (by simp [wordValue,p])
      have b := tr x p y
      rw [List.length_cons]
      rcases le_total (f p) (f y) with l|l
      · have := ih p t l
        omega
      have e := near y p l ((step x a).trans (by omega))
      have d := tr y p z
      have r : wordDist gen p z ≤ w.length :=
        at_most gen p z w (by rw [← t]; unfold p; group)
      rw [sym p y] at b
      omega
  have between (x y z : G) (xy : f x ≤ f y) (yz : f y ≤ f z) :
      wordDist gen x y + wordDist gen y z ≤ wordDist gen x z + 2*C := by
    obtain ⟨w,l,v⟩ := shortest gen sur x z
    rw [← l]
    exact cut x y z w (by simp [v]) xy yz
  have low (a b c d : G) (ac : f a ≤ f c) (ad : f a ≤ f d) :
      wordDist gen a b + wordDist gen c d ≤
        max (wordDist gen a c + wordDist gen b d) (wordDist gen a d + wordDist gen b c) + 2*C := by
    rcases le_total (f c) (f d) with cd|dc
    · have h := between a c d ac cd
      have t := tr a c b
      rw [sym c b] at t
      omega
    have h := between a d c ad dc
    have t := tr a d b
    rw [sym d b] at t
    rw [sym d c] at h
    omega
  refine ⟨2*C,fun a b c d => ?_⟩
  by_cases ha : f a ≤ f c ∧ f a ≤ f d
  · exact low a b c d ha.1 ha.2
  by_cases hb : f b ≤ f c ∧ f b ≤ f d
  · have h := low b a c d hb.1 hb.2
    rw [sym b a] at h
    omega
  rcases le_total (f c) (f d) with cd|dc
  · have h := low c d a b (by omega) (by omega)
    rw [sym c a,sym d b,sym c b,sym d a] at h
    omega
  have h := low d c a b (by omega) (by omega)
  rw [sym d c,sym d a,sym c b,sym d b,sym c a] at h
  omega

theorem cyclic_bound [Finite A] (gen : A → G) (sur : Function.Surjective (wordValue gen))
    (inv : ∀ a, ∃ b, gen b = (gen a)⁻¹) (z : G)
    (inf : Function.Injective fun i : ℤ => z^i)
    (F : Set G) (fin : F.Finite) (rep : ∀ g : G, ∃ i : ℤ, ∃ r ∈ F, g = z^i*r) :
    WordHyperbolic gen := by
  classical
  let _ := fin.fintype
  choose f r mem eq using rep
  let u (g : G) : F := ⟨r g,mem g⟩
  let log := Function.invFun (fun i : ℤ => z^i)
  let jump (p : F × A × F) := (log (p.1.val * gen p.2.1 * p.2.2.val⁻¹)).toNat
  obtain ⟨K,hK⟩ := (Set.finite_range jump).bddAbove
  let cost (p : F × Fin (K+1) × F) :=
    wordDist gen 1 (p.1.val⁻¹ * z^(p.2.1.val : ℤ) * p.2.2.val)
  obtain ⟨C,hC⟩ := (Set.finite_range cost).bddAbove
  refine line_bound gen sur inv f K C ?_ ?_
  · intro g a
    have e : z^(f (g*gen a) - f g) = r g * gen a * (r (g*gen a))⁻¹ := by
      calc
        _ = (z^f g)⁻¹ * z^f (g*gen a) := by rw [sub_eq_neg_add,zpow_add,zpow_neg]
        _ = (z^f g)⁻¹ * (g*gen a * (r (g*gen a))⁻¹) := by
          congr 1; exact (eq_mul_inv_of_mul_eq (eq (g*gen a)).symm)
        _ = _ := by
          have h : (z^f g)⁻¹*g = r g := inv_mul_eq_of_eq_mul (eq g)
          rw [← mul_assoc,← mul_assoc,h]
    have b : jump (u g,a,u (g*gen a)) ≤ K := hK (Set.mem_range_self _)
    change (log (r g * gen a * (r (g*gen a))⁻¹)).toNat ≤ K at b
    rw [← e,show log (z^(f (g*gen a)-f g)) = f (g*gen a)-f g from Function.leftInverse_invFun inf _] at b
    omega
  intro x y le hi
  let n : Fin (K+1) := ⟨(f y - f x).toNat,by omega⟩
  have b : cost (u x,n,u y) ≤ C := hC (Set.mem_range_self _)
  have ex : (n.val : ℤ) = f y - f x := by dsimp [n]; omega
  have e : x⁻¹*y = (r x)⁻¹*z^(n.val : ℤ)*r y := by
    rw [ex,sub_eq_neg_add,zpow_add,zpow_neg]
    calc
      _ = (z^f x * r x)⁻¹ * (z^f y * r y) := congrArg₂ (· * ·) (congrArg Inv.inv (eq x)) (eq y)
      _ = _ := by group
  have d : wordDist gen x y = wordDist gen 1 (x⁻¹*y) := by simp [wordDist]
  rw [d,e]
  exact b

theorem fc_case [Finite A] (gen : A → G)
    (inv : ∀ a, ∃ b, gen b = (gen a)⁻¹)
    (B : Language A) (reg : B.IsRegular)
    (sur : ∀ g, ∃ w ∈ B, wordValue gen w = g)
    (inj : Set.InjOn (wordValue gen) B)
    (rank : ¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f)
    (z : G) (inf : Function.Injective fun i : ℤ => z^i)
    (fc : (Set.range fun x : G => x⁻¹*z*x).Finite) : WordHyperbolic gen := by
  obtain ⟨σ,fs,M,rfl⟩ := reg
  obtain ⟨F,fin,rep⟩ := finite_reps M gen sur inj z fc (power_rel rank z inf)
  exact cyclic_bound gen (fun g => by obtain ⟨w,_,v⟩ := sur g; exact ⟨w,v⟩) inv z inf F fin rep

theorem finite_torsion [Finite A] (gen : A → G) (B : Language A) (reg : B.IsRegular)
    (sur : ∀ g, ∃ w ∈ B, wordValue gen w = g)
    (inj : Set.InjOn (wordValue gen) B)
    (tor : ¬ ∃ z : G, Function.Injective fun i : ℤ => z^i) : Finite G := by
  classical
  have rel (g : G) (_ : Commute 1 g) : ∃ n : ℕ, 0 < n ∧ ∃ i : ℤ, g^n = (1:G)^i := by
    have h : ¬ Function.Injective (fun i : ℤ => g^i) := fun j => tor ⟨g,j⟩
    unfold Function.Injective at h
    push Not at h
    obtain ⟨i,j,e,ne⟩ := h
    wlog lt : j < i generalizing i j
    · exact this j i e.symm ne.symm (by omega)
    refine ⟨(i-j).toNat,by omega,0,?_⟩
    rw [← zpow_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ i-j),zpow_sub,e,mul_inv_cancel,zpow_zero]
  have fc : (Set.range fun x : G => x⁻¹*1*x).Finite := by
    exact (Set.finite_singleton 1).subset (by rintro _ ⟨x,rfl⟩; simp)
  obtain ⟨σ,fs,M,rfl⟩ := reg
  obtain ⟨F,fin,rep⟩ := finite_reps M gen sur inj 1 fc rel
  apply Set.finite_univ_iff.mp
  apply fin.subset
  intro g _
  obtain ⟨i,r,hr,e⟩ := rep g
  simpa [e] using hr

lemma finite_bound [Finite G] (gen : A → G) : WordHyperbolic gen := by
  obtain ⟨C,h⟩ := (Set.finite_range (fun p : G × G => wordDist gen p.1 p.2)).bddAbove
  have le (g k : G) : wordDist gen g k ≤ C := h ⟨(g,k),rfl⟩
  refine ⟨C+C,fun a b c d => ?_⟩
  exact (Nat.add_le_add (le a b) (le c d)).trans (Nat.le_add_left _ _)

end AutoCenter

open AutoCenter

/-- Thin geodesic bigons in the remaining case. Each sphere about 1
meets each interval [1,g] in a set of uniformly bounded diameter. -/
def H1 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Finite A] (gen : A → G) (L B : Language A),
    IsAutomaticStructure gen L →
    B.IsRegular → (∀ g, ∃ w ∈ B, wordValue gen w = g) → Set.InjOn (wordValue gen) B →
    (¬ ∃ f : Multiplicative (ℤ × ℤ) →* G, Function.Injective f) →
    (∃ z : G, Function.Injective fun i : ℤ => z^i) →
    (∀ z : G, (Function.Injective fun i : ℤ => z^i) →
      (Set.range fun x : G => x⁻¹*z*x).Infinite) →
    ∃ K : ℕ, ∀ g u v : G,
      wordDist gen 1 u + wordDist gen u g = wordDist gen 1 g →
      wordDist gen 1 v + wordDist gen v g = wordDist gen 1 g →
      wordDist gen 1 u = wordDist gen 1 v → wordDist gen u v ≤ K

/-- The thin bigon criterion of Papasoglu for Cayley graphs, formulated
using slices of intervals. This step requires no automatic structure. -/
def H2 : Prop :=
  ∀ (G : Type) [Group G] (A : Type) [Finite A] (gen : A → G),
    (∀ a, ∃ b, gen b = (gen a)⁻¹) → Function.Surjective (wordValue gen) →
    (∃ K : ℕ, ∀ g u v : G,
      wordDist gen 1 u + wordDist gen u g = wordDist gen 1 g →
      wordDist gen 1 v + wordDist gen v g = wordDist gen 1 g →
      wordDist gen 1 u = wordDist gen 1 v → wordDist gen u v ≤ K) →
    WordHyperbolic gen

theorem main : H1 → H2 → OMA.R_mo_82173_R1.H2 := by
  intro thin criterion G inst A fin gen L ha rank _
  obtain ⟨B,reg,sur,inj⟩ := normal_forms gen L ha
  by_cases inf : ∃ z : G, Function.Injective fun i : ℤ => z^i
  · by_cases h : ∀ z : G, (Function.Injective fun i : ℤ => z^i) →
        (Set.range fun x : G => x⁻¹*z*x).Infinite
    · exact criterion G A gen ha.1 (fun g => by obtain ⟨w,_,v⟩ := sur g; exact ⟨w,v⟩)
        (thin G A gen L B ha reg sur inj rank inf h)
    push Not at h
    obtain ⟨z,iz,fc⟩ := h
    exact fc_case gen ha.1 B reg sur inj rank z iz (by simpa using fc)
  have := finite_torsion gen B reg sur inj inf
  exact finite_bound gen

end OMA.R_mo_82173_R1_H2_R1
