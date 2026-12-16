import OMAReductions.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2

/-!
# Critical finite magmas for E677

Although the target asks about a proper quotient with large classes,
it already contains every finite instance via a direct product with two
seven-point factors. Work in a smallest counterexample, allowing the
least nonzero congruence to be indiscrete. We study its classes using
translations, without assuming that good points form a submagma.
-/

-- Credit: @Falcury
namespace OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H2_R1

open EquationalTheories_677_255
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1
open OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2
open OMA.E677SmallFibres

variable {G : Type} [Magma G] [Finite G]

/-- The extension step is already as strong as the original conjecture.
The projection onto one seven-point factor has large fibres regardless
of the size of the starting magma. -/
theorem full_of_lift
    (lift : OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2.H2)
    (h : Equation677 G) : Equation255 G := by
  intro x
  let f (a b : Fin 7) := 4*a+b
  have law : ∀ a b, a = f b (f a (f (f b a) b)) := by decide +kernel
  have fourth : ∀ a, a = f (f (f a a) a) a := by decide +kernel
  let T := G × Fin 7 × Fin 7
  let _ : Magma T := ⟨fun u v => (u.1 ◇ v.1, f u.2.1 v.2.1, f u.2.2 v.2.2)⟩
  let r : Setoid T := Setoid.ker (fun u : T => u.2.2)
  have lh : Equation677 T := by
    intro u v
    exact Prod.ext (h u.1 v.1) (Prod.ext (law _ _) (law _ _))
  have hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d) :=
    fun _ _ _ _ ha hb => congrArg₂ f ha hb
  have hb : r ≠ ⊥ := by
    intro e
    have hr : r.r (x,0,0) (x,1,0) := rfl
    rw [e] at hr
    exact (by decide : (0 : Fin 7) ≠ 1) (congrArg (fun u : T => u.2.1)
      (show (x,(0:Fin 7),(0:Fin 7)) = (x,1,0) from hr))
  have ht : r ≠ ⊤ := by
    intro e
    have hr : r.r (x,0,0) (x,0,1) := by rw [e]; trivial
    exact (by decide : (0 : Fin 7) ≠ 1) hr
  have big (a : T) : 5 ≤ Nat.card {u : T // r.r u a} := by
    let j (i : Fin 7) : {u : T // r.r u a} := ⟨(x,i,a.2.2),rfl⟩
    have inj : Function.Injective j := by
      intro i l eq
      exact congrArg (fun u : {u : T // r.r u a} => u.val.2.1) eq
    have := Nat.card_le_card_of_injective j inj
    rw [Nat.card_fin] at this
    omega
  have he := lift T lh r hc hb ht (fun u => fourth u.2.2) big (x,0,0)
  exact congrArg (fun u : T => u.1) he

/-- The E677 word gives a Mal'cev operation bijective in its last
coordinate. In particular any two congruences permute. -/
theorem permuting (h : Equation677 G) (r s : Setoid G)
    (hr : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hs : ∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d))
    {x y z : G} (hxy : r.r x y) (hyz : s.r y z) :
    ∃ t, s.r x t ∧ r.r t z := by
  obtain ⟨u,hu⟩ := left_surjective h y z
  obtain ⟨v,hv⟩ := left_surjective h y u
  obtain ⟨w,hw⟩ := left_surjective h (y ◇ y) v
  dsimp only at hu hv hw
  have e : y ◇ (y ◇ ((y ◇ y) ◇ w)) = z := by rw [hw,hv,hu]
  have sw : s.r y w := by
    have p : s.r (y ◇ (y ◇ ((y ◇ y) ◇ y))) (y ◇ (y ◇ ((y ◇ y) ◇ w))) := by
      rw [← h y y,e]; exact hyz
    apply cancel_left_related h s hs (y ◇ y)
    apply cancel_left_related h s hs y
    exact cancel_left_related h s hs y p
  refine ⟨y ◇ (x ◇ ((y ◇ x) ◇ w)),?_,?_⟩
  · have := hs _ _ _ _ (s.refl y) (hs _ _ _ _ (s.refl x) (hs _ _ _ _ (s.refl (y ◇ x)) sw))
    rwa [← h x y] at this
  · rw [← e]
    exact hr _ _ _ _ (r.refl y) (hr _ _ _ _ hxy (hr _ _ _ _ (hr _ _ _ _ (r.refl y) hxy) (r.refl w)))

/-- A cut through ANY class is witnessed by comparing two related rows
under just one or two outer translations. The intermediate point is
obtained by changing the middle occurrence in the E677 identity. -/
theorem distinguish (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (S : Set G) {x z : G} (hr : r.r x z) (hx : x ∈ S) (hz : z ∉ S) :
    ∃ (w : List G) (u v t : G), (w = [x] ∨ w = [z,x]) ∧ r.r u v ∧
      w.foldl (fun t a => a ◇ t) (u ◇ t) ∈ S ∧ w.foldl (fun t a => a ◇ t) (v ◇ t) ∉ S := by
  by_cases mid : x ◇ (z ◇ ((x ◇ x) ◇ x)) ∈ S
  · refine ⟨[z,x],x ◇ x,x ◇ z,x,Or.inr rfl,hc _ _ _ _ (r.refl x) hr,mid,?_⟩
    change x ◇ (z ◇ ((x ◇ z) ◇ x)) ∉ S
    rwa [← h z x]
  · refine ⟨[x],x,z,(x ◇ x) ◇ x,Or.inl rfl,hr,?_,mid⟩
    change x ◇ (x ◇ ((x ◇ x) ◇ x)) ∈ S
    rwa [← h x x]

/-- More explicitly, two conjugates of relative row differences carry x
to z. Any permutation fixing x but moving z fails to commute with at
least one of those two conjugates. All three are relative displacements
when z is related to x and the colliding rows are related. -/
theorem two_steps (h : Equation677 G) (d : Equiv.Perm G) (x z : G)
    (fix : d x = x) (move : d z ≠ z) :
    ∃ p q : Equiv.Perm G,
      (∀ t, p (x ◇ (x ◇ t)) = x ◇ (z ◇ t)) ∧
      (∀ t, q (x ◇ (z ◇ ((x ◇ x) ◇ t))) = x ◇ (z ◇ ((x ◇ z) ◇ t))) ∧
      q (p x) = z ∧ (¬ Commute d p ∨ ¬ Commute d q) := by
  let L (a : G) : Equiv.Perm G :=
    Equiv.ofBijective (fun t => a ◇ t) ⟨left_injective h a,left_surjective h a⟩
  let p := ((L x).trans (L x)).symm.trans ((L z).trans (L x))
  let F (u : G) := (L (x ◇ u)).trans ((L z).trans (L x))
  let q := (F x).symm.trans (F z)
  have hp (t : G) : p (x ◇ (x ◇ t)) = x ◇ (z ◇ t) :=
    congrArg ((L z).trans (L x)) (((L x).trans (L x)).symm_apply_apply t)
  have hq (t : G) : q (x ◇ (z ◇ ((x ◇ x) ◇ t))) = x ◇ (z ◇ ((x ◇ z) ◇ t)) :=
    congrArg (F z) ((F x).symm_apply_apply t)
  have he : q (p x) = z := by
    calc
      _ = q (p (x ◇ (x ◇ ((x ◇ x) ◇ x)))) := congrArg (fun t => q (p t)) (h x x)
      _ = z := by rw [hp,hq,← h z x]
  refine ⟨p,q,hp,hq,he,?_⟩
  by_contra! comm
  have dz : d z = z := by
    rw [← he]
    exact (congrArg (fun f : Equiv.Perm G => f x) (comm.2.mul_right comm.1).eq).trans
      (congrArg (fun t => q (p t)) fix)
  exact move dz

theorem noncommuting (h : Equation677 G) (a b x z : G)
    (e : a ◇ x = b ◇ x) (next : a ◇ z ≠ b ◇ z) :
    ∃ d p q : Equiv.Perm G, (∀ t, b ◇ d t = a ◇ t) ∧
      (∀ t, p (x ◇ (x ◇ t)) = x ◇ (z ◇ t)) ∧
      (∀ t, q (x ◇ (z ◇ ((x ◇ x) ◇ t))) = x ◇ (z ◇ ((x ◇ z) ◇ t))) ∧
      q (p x) = z ∧ (¬ Commute d p ∨ ¬ Commute d q) := by
  let L (a : G) : Equiv.Perm G :=
    Equiv.ofBijective (fun t => a ◇ t) ⟨left_injective h a,left_surjective h a⟩
  let d := (L a).trans (L b).symm
  have hd (t : G) : b ◇ d t = a ◇ t := (L b).apply_symm_apply (L a t)
  have fix : d x = x := left_injective h b ((hd x).trans e)
  have move : d z ≠ z := fun dz => next ((hd z).symm.trans (congrArg (fun t => b ◇ t) dz))
  obtain ⟨p,q,hp,hq,he,hn⟩ := two_steps h d x z fix move
  exact ⟨d,p,q,hd,hp,hq,he,hn⟩

/-- Restrict the column to the only possible class of a fixing row.
A collision separates on the next entry by the inverse word (compare
the agreement_next lemma in the sibling R2). -/
theorem local_collision (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    (x : G) (bad : x ≠ ((x ◇ x) ◇ x) ◇ x) :
    ∃ a b, r.r a ((x ◇ x) ◇ x) ∧ r.r b ((x ◇ x) ◇ x) ∧
      a ◇ x = b ◇ x ∧ a ◇ (a ◇ x) ≠ b ◇ (a ◇ x) := by
  classical
  let t := (x ◇ x) ◇ x
  let A := {a : G // r.r a t}
  let B := {b : G // r.r b x}
  let f (a : A) : B :=
    ⟨a.val ◇ x, r.trans (hc _ _ _ _ a.property (r.refl x)) (r.symm (hq x))⟩
  have hn : ¬ Function.Injective f := by
    intro hi
    let _ := Fintype.ofFinite A
    let _ := Fintype.ofFinite B
    have he : Nat.card A = Nat.card B := fibreCardEqual h r hc t x
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at he
    obtain ⟨a,ha⟩ := ((Fintype.bijective_iff_injective_and_card f).2
      ⟨hi,he⟩).surjective ⟨x,r.refl x⟩
    have fix : a.val ◇ x = x := congrArg Subtype.val ha
    rw [diagonal_preimage h fix] at fix
    exact bad fix.symm
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨a,b,he,hab⟩ := hn
  have e : a.val ◇ x = b.val ◇ x := congrArg Subtype.val he
  refine ⟨a.val,b.val,a.property,b.property,e,?_⟩
  intro next
  have ea := inverse_left h a.val x
  have eb := inverse_left h b.val x
  rw [← e] at eb
  rw [next] at ea
  exact hab (Subtype.ext (left_injective h _ (left_injective h _ (ea.trans eb.symm))))

/-- A sufficient criterion for lifting, also applicable to the universal
relation. It is enough for the row differences within classes to commute
with their conjugates by one and two rows. In fact one only needs the
two specific conjugates determined by a related pair y,z. -/
theorem lift_of_commuting (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (hq : ∀ x : G, r.r x (((x ◇ x) ◇ x) ◇ x))
    (comm : ∀ a b y z : G, r.r a b → r.r y z →
      ∀ d p q : Equiv.Perm G, (∀ t, d (a ◇ t) = b ◇ t) →
      (∀ t, p (y ◇ (y ◇ t)) = y ◇ (z ◇ t)) →
      (∀ t, q (y ◇ (z ◇ ((y ◇ y) ◇ t))) = y ◇ (z ◇ ((y ◇ z) ◇ t))) →
      Commute d p ∧ Commute d q) : Equation255 G := by
  intro x
  by_contra bad
  obtain ⟨a,b,ha,hb,e,next⟩ := local_collision h r hc hq x bad
  let y := a ◇ x
  let z := a ◇ y
  have xy : r.r x y := r.trans (hq x) (hc _ _ _ _ (r.symm ha) (r.refl x))
  have yz : r.r y z := hc _ _ _ _ (r.refl a) xy
  let L (a : G) : Equiv.Perm G :=
    Equiv.ofBijective (fun t => a ◇ t) ⟨left_injective h a,left_surjective h a⟩
  let d := (L a).symm.trans (L b)
  have hd (t : G) : d (a ◇ t) = b ◇ t := congrArg (L b) ((L a).symm_apply_apply t)
  have fix : d y = y := (hd x).trans e.symm
  have move : d z ≠ z := fun eq => next (eq.symm.trans (hd y))
  obtain ⟨p,q,hp,hq',_,hn⟩ := two_steps h d y z fix move
  have hh := comm a b y z (r.trans ha (r.symm hb)) yz d p q hd hp hq'
  exact hn.elim (fun h => h hh.1) (fun h => h hh.2)

/-- A proper submagma meeting the generating class surjects onto the
quotient. Its own rows preserve its complement by the division term. -/
theorem covers (h : Equation677 G) (r : Setoid G)
    (hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d))
    (x : G) (gen : ∀ S : Set G, x ∈ S →
      (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ)
    (S : Set G) (cl : ∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S)
    (y : G) (hy : y ∈ S) (hr : r.r y x) :
    (∀ z, ∃ t ∈ S, r.r t z) ∧ (∀ a ∈ S, ∀ b, a ◇ b ∈ S ↔ b ∈ S) := by
  constructor
  · let U : Set G := {z | ∃ t ∈ S, r.r t z}
    have hu : U = Set.univ := by
      apply gen U ⟨y,hy,hr⟩
      rintro a ⟨u,hu,ua⟩ b ⟨v,hv,vb⟩
      exact ⟨_,cl _ hu _ hv,hc _ _ _ _ ua vb⟩
    intro z
    change z ∈ U
    rw [hu]
    trivial
  · intro a ha b
    refine ⟨fun hab => ?_,cl _ ha _⟩
    have := cl _ hab _ (cl _ (cl _ ha _ hab) _ ha)
    rwa [inverse_left h] at this

/-- Descend simultaneously to every proper subalgebra and every proper
quotient. Intersect the nonzero congruences, which all contain the defect. -/
theorem critical [Fintype G] (h : Equation677 G)
    (ih : ∀ (T : Type) [Magma T] [Fintype T],
      Fintype.card T < Fintype.card G → Equation677 T → Equation255 T)
    (x : G) (bad : x ≠ ((x ◇ x) ◇ x) ◇ x) :
    (∀ S : Set G, S ≠ Set.univ → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) →
      ∀ y ∈ S, y = ((y ◇ y) ◇ y) ◇ y) ∧
    ∃ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) ∧
      (∀ s : Setoid G, (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) →
        s ≠ ⊥ → r ≤ s) ∧ r ≠ ⊥ ∧
      (∀ y : G, r.r y (((y ◇ y) ◇ y) ◇ y)) ∧
      (∀ y : G, 4 ≤ Nat.card {z : G // r.r z y}) := by
  classical
  constructor
  · intro S proper cl y hy
    obtain ⟨z,hz⟩ := not_forall.mp (fun hS => proper (Set.eq_univ_of_forall hS))
    let _ : Magma S := ⟨fun a b => ⟨_,cl _ a.property _ b.property⟩⟩
    have hh : Equation677 S := fun a b => Subtype.ext (h a.val b.val)
    have hs := ih S (Fintype.card_subtype_lt (p := fun t => t ∈ S) hz) hh
    exact congrArg Subtype.val (hs ⟨y,hy⟩)
  let r : Setoid G := {
    r := fun y z => ∀ s : Setoid G,
      (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) → s ≠ ⊥ → s.r y z
    iseqv := ⟨fun y s _ _ => s.refl y,
      fun e s hc hb => s.symm (e s hc hb),
      fun e f s hc hb => s.trans (e s hc hb) (f s hc hb)⟩ }
  have hc : ∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d) :=
    fun a b c d ac bd s sc sb => sc _ _ _ _ (ac s sc sb) (bd s sc sb)
  have hq (y : G) : r.r y (((y ◇ y) ◇ y) ◇ y) := by
    intro s sc sb
    let _ : Magma (Quotient s) := ⟨fun u v =>
      Quotient.liftOn₂ u v (fun a b => Quotient.mk s (a ◇ b))
        (fun a b c d ac bd => Quotient.sound (sc _ _ _ _ ac bd))⟩
    let _ := Fintype.ofFinite (Quotient s)
    have hh : Equation677 (Quotient s) := by
      intro u v
      induction u using Quotient.inductionOn with
      | h a =>
        induction v using Quotient.inductionOn with
        | h b => exact congrArg (Quotient.mk s) (h a b)
    exact Quotient.exact (ih (Quotient s) (quotient_card_lt s sb) hh (Quotient.mk s y))
  refine ⟨r,hc,fun s sc sb => Setoid.le_def.mpr (fun e => e s sc sb),?_,hq,?_⟩
  · intro eq
    have := hq x
    rw [eq] at this
    exact bad this
  · intro y
    have e : Nat.card {z : G // r.r z y} = Nat.card {z : G // r.r z x} :=
      fibreCardEqual h r hc y x
    rw [e]
    exact Nat.le_of_not_gt fun small => bad (liftAtSmallClass h r hc hq x (Nat.le_of_lt_succ small))

/-- A proper submagma meeting every class, with its rows preserving
the complement. Can a generator outside it have the indicated collision? -/
def H1 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    (∀ S : Set G, S ≠ Set.univ → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) →
      ∀ y ∈ S, y = ((y ◇ y) ◇ y) ◇ y) →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      (∀ s : Setoid G, (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) →
        s ≠ ⊥ → r ≤ s) → r ≠ ⊥ →
      (∀ y : G, r.r y (((y ◇ y) ◇ y) ◇ y)) →
      (∀ y : G, 4 ≤ Nat.card {z : G // r.r z y}) →
      (∀ (S : Set G) (y z : G), r.r y z → y ∈ S → z ∉ S →
        ∃ (w : List G) (u v t : G), (w = [y] ∨ w = [z,y]) ∧ r.r u v ∧
          w.foldl (fun t a => a ◇ t) (u ◇ t) ∈ S ∧ w.foldl (fun t a => a ◇ t) (v ◇ t) ∉ S) →
      ∀ x : G,
        (∀ S : Set G, x ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
        (∃ a b, r.r a ((x ◇ x) ◇ x) ∧ r.r b ((x ◇ x) ◇ x) ∧
          a ◇ x = b ◇ x ∧ a ◇ (a ◇ x) ≠ b ◇ (a ◇ x) ∧
          ∃ d p q : Equiv.Perm G, (∀ t, b ◇ d t = a ◇ t) ∧
            (∀ t, p (x ◇ (x ◇ t)) = x ◇ ((a ◇ x) ◇ t)) ∧
            (∀ t, q (x ◇ ((a ◇ x) ◇ ((x ◇ x) ◇ t))) = x ◇ ((a ◇ x) ◇ ((x ◇ (a ◇ x)) ◇ t))) ∧
            q (p x) = a ◇ x ∧ (¬ Commute d p ∨ ¬ Commute d q)) →
        (∃ S : Set G, S ≠ Set.univ ∧ x ∉ S ∧ (∀ z, ∃ t ∈ S, r.r t z) ∧
          (∀ a ∈ S, ∀ b, a ◇ b ∈ S ↔ b ∈ S)) →
        x = ((x ◇ x) ◇ x) ◇ x

/-- All members of the distinguished class generate. This includes
simple magmas in which every point generates. -/
def H2 : Prop :=
  ∀ (G : Type) [Magma G] [Finite G], Equation677 G →
    (∀ S : Set G, S ≠ Set.univ → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) →
      ∀ y ∈ S, y = ((y ◇ y) ◇ y) ◇ y) →
    ∀ r : Setoid G,
      (∀ a b c d, r.r a c → r.r b d → r.r (a ◇ b) (c ◇ d)) →
      (∀ s : Setoid G, (∀ a b c d, s.r a c → s.r b d → s.r (a ◇ b) (c ◇ d)) →
        s ≠ ⊥ → r ≤ s) → r ≠ ⊥ →
      (∀ y : G, r.r y (((y ◇ y) ◇ y) ◇ y)) →
      (∀ y : G, 4 ≤ Nat.card {z : G // r.r z y}) →
      (∀ (S : Set G) (y z : G), r.r y z → y ∈ S → z ∉ S →
        ∃ (w : List G) (u v t : G), (w = [y] ∨ w = [z,y]) ∧ r.r u v ∧
          w.foldl (fun t a => a ◇ t) (u ◇ t) ∈ S ∧ w.foldl (fun t a => a ◇ t) (v ◇ t) ∉ S) →
      ∀ x : G,
        (∀ S : Set G, x ∈ S → (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
        (∃ a b, r.r a ((x ◇ x) ◇ x) ∧ r.r b ((x ◇ x) ◇ x) ∧
          a ◇ x = b ◇ x ∧ a ◇ (a ◇ x) ≠ b ◇ (a ◇ x) ∧
          ∃ d p q : Equiv.Perm G, (∀ t, b ◇ d t = a ◇ t) ∧
            (∀ t, p (x ◇ (x ◇ t)) = x ◇ ((a ◇ x) ◇ t)) ∧
            (∀ t, q (x ◇ ((a ◇ x) ◇ ((x ◇ x) ◇ t))) = x ◇ ((a ◇ x) ◇ ((x ◇ (a ◇ x)) ◇ t))) ∧
            q (p x) = a ◇ x ∧ (¬ Commute d p ∨ ¬ Commute d q)) →
        (∀ y, r.r y x → ∀ S : Set G, y ∈ S →
          (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ) →
        x = ((x ◇ x) ◇ x) ◇ x

theorem main : H1 → H2 → OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2.H2 := by
  classical
  intro meet allGen
  have full (n : ℕ) : ∀ (T : Type) [Magma T] [Fintype T],
      Fintype.card T = n → Equation677 T → Equation255 T := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro T _ _ he h x
      by_contra bad
      obtain ⟨sub,r,hc,least,ne,hq,big⟩ :=
        critical h (fun U _ _ lt => ih _ (lt.trans_eq he) U rfl) x bad
      have gen (S : Set T) (hx : x ∈ S) (cl : ∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) :
          S = Set.univ := by
        by_contra p
        exact bad (sub S p cl x hx)
      have cut := fun (S : Set T) (y z : T) => distinguish h r hc S (x := y) (z := z)
      obtain ⟨a,b,ha,hb,e,next⟩ := local_collision h r hc hq x bad
      by_cases hg : ∀ y, r.r y x → ∀ S : Set T, y ∈ S →
          (∀ a ∈ S, ∀ b ∈ S, a ◇ b ∈ S) → S = Set.univ
      · exact bad (allGen T h sub r hc least ne hq big cut x gen
          ⟨a,b,ha,hb,e,next,noncommuting h a b x _ e next⟩ hg)
      · push Not at hg
        obtain ⟨y,hr,S,hy,cl,proper⟩ := hg
        exact bad (meet T h sub r hc least ne hq big cut x gen
          ⟨a,b,ha,hb,e,next,noncommuting h a b x _ e next⟩
          ⟨S,proper,fun hx => proper (gen S hx cl),covers h r hc x gen S cl y hy hr⟩)
  intro T _ _ h _ _ _ _ _ _
  let _ := Fintype.ofFinite T
  exact full _ T rfl h

end OMA.R_EquationalTheories_677_255_Finite_Equation677_implies_Equation255_R1_H2_R2_H2_R1
