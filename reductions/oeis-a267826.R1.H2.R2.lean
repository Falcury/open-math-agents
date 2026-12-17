import OMAReductions.R_oeis_a267826_R1

-- Reduction oeis-a267826.R1.H2.R2 of step oeis-a267826.R1.H2
-- Credit: @Falcury

/-!
For Sun's four weighted cubes we prove three unconditional results.
* Even omitting w, the ternary form attains every residue modulo every m > 0.
* A greedy construction in each progression has error O_m(n^(16/81)).
* The whole interval [41406, 2^21) is covered, by an exact bit mask.

For the tail take L = floor(cuberoot(n)) + 1 and Q = 10L³.
The exact count times Q splits into frequencies close to rationals of
denominator ≤ √L and their complement. Normalize by L⁴ times the modular
density at the lcm of these denominators. The first result ensures strict
positivity of this normalization even when w is fixed to zero.
Both frequency estimates below are open. Their constants leave a margin
of one tenth of the normalizing quantity. The gap bound is independent
of these estimates and gives a weaker unconditional conclusion.
-/

namespace OMA.R_oeis_a267826_R1_H2_R2

open Finset Polynomial
open scoped Pointwise

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L11-L22 (via LTS Wiki)
private theorem cube_fiber (p : ℕ) [Fact p.Prime] (s : Finset (ZMod p)) (a : ZMod p) :
    (s.filter fun x => x ^ 3 = a).card ≤ 3 := by
  let f : (ZMod p)[X] := X ^ 3 - C a
  have hef : f ≠ 0 := X_pow_sub_C_ne_zero (by decide : 0 < 3) a
  calc
    _ ≤ f.roots.toFinset.card := by
      apply Finset.card_le_card
      intro x hx
      have h := (Finset.mem_filter.mp hx).2
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hef).mpr (by simp [f, h]))
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ 3 := card_roots_X_pow_sub_C (by decide) a

-- Adapted to weighted cubes.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L24-L78 (via LTS Wiki)
private theorem cubic_image {p : ℕ} [Fact p.Prime] (a : ZMod p) (ha : a ≠ 0) :
    p + 2 ≤ 3 * (univ.image (fun x : ZMod p => a*x^3)).card := by
  let V : Finset (ZMod p) := univ.erase 0
  let S := V.image (fun x => x^3)
  have hV : V.card = p-1 := by simp [V, ZMod.card]
  have hsize : p-1 ≤ S.card * 3 := by
    by_contra! h
    rw [← hV] at h
    obtain ⟨b,_,hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (fun x hx => Finset.mem_image_of_mem (fun x : ZMod p => x^3) hx) h
    exact (not_lt_of_ge (cube_fiber p V b)) hb
  have hs0 : 0 ∉ S := by
    intro hm
    obtain ⟨x,hx,hz⟩ := Finset.mem_image.mp hm
    exact (Finset.mem_erase.mp hx).1 ((pow_eq_zero_iff (by decide : 3 ≠ 0)).mp hz)
  have hsub : (insert 0 S).image (a * ·) ⊆ univ.image (fun x : ZMod p => a*x^3) := by
    intro b hb
    obtain ⟨c,hc,rfl⟩ := mem_image.mp hb
    rcases mem_insert.mp hc with rfl|hs
    · exact mem_image.mpr ⟨0,mem_univ _,by simp⟩
    · obtain ⟨x,_,rfl⟩ := mem_image.mp hs
      exact mem_image.mpr ⟨x,mem_univ _,rfl⟩
  have h := card_le_card hsub
  rw [card_image_of_injective _ (fun _ _ h => mul_left_cancel₀ ha h), card_insert_of_notMem hs0] at h
  omega

private theorem prime_coeff {p : ℕ} [Fact p.Prime] {a : ℕ}
    (h : 0 < a) (hle : a < p) : (a : ZMod p) ≠ 0 := by
  intro he
  exact (not_le_of_gt hle) (Nat.le_of_dvd h ((ZMod.natCast_eq_zero_iff _ _).mp he))

private theorem three_images {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    let A := univ.image (fun x : ZMod p => 2*x^3)
    let B := univ.image (fun x : ZMod p => 3*x^3)
    let C := univ.image (fun x : ZMod p => 4*x^3)
    p + 2 ≤ A.card + B.card + C.card := by
  have ha := cubic_image (p:=p) _ (prime_coeff (by decide) (by omega : 2 < p))
  have hb := cubic_image (p:=p) _ (prime_coeff (by decide) (by omega : 3 < p))
  have hc := cubic_image (p:=p) _ (prime_coeff (by decide) (by omega : 4 < p))
  norm_num only [Nat.cast_ofNat] at ha hb hc
  dsimp only
  omega

private theorem nontrivial_zero {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ 2*x^3+3*y^3+4*z^3=0 := by
  by_contra hn
  have bad (x y z : ZMod p) (h : 2*x^3+3*y^3+4*z^3=0) :
      x = 0 ∧ y = 0 ∧ z = 0 := by
    by_contra he
    exact hn ⟨x,y,z,by tauto,h⟩
  let A := univ.image (fun x : ZMod p => 2*x^3)
  let B := univ.image (fun x : ZMod p => 3*x^3)
  let C := univ.image (fun x : ZMod p => 4*x^3)
  have hAB : (A ∩ B).card ≤ 1 := by
    apply card_le_one.mpr
    suffices ∀ v ∈ A ∩ B, v = 0 from fun _ hv _ hw => (this _ hv).trans (this _ hw).symm
    intro v hv
    obtain ⟨ha,hb⟩ := mem_inter.mp hv
    obtain ⟨x,_,hx⟩ := mem_image.mp ha
    obtain ⟨y,_,hy⟩ := mem_image.mp hb
    have := (bad x (-y) 0 (by linear_combination hx-hy)).1
    rw [← hx,this]; ring
  have hABC : ((A ∪ B) ∩ C).card ≤ 1 := by
    apply card_le_one.mpr
    suffices ∀ v ∈ (A ∪ B) ∩ C, v = 0 from fun _ hv _ hw => (this _ hv).trans (this _ hw).symm
    intro v hv
    obtain ⟨hu,hc⟩ := mem_inter.mp hv
    obtain ⟨z,_,hz⟩ := mem_image.mp hc
    rcases mem_union.mp hu with ha|hb
    · obtain ⟨x,_,hx⟩ := mem_image.mp ha
      have := (bad x 0 (-z) (by linear_combination hx-hz)).1
      rw [← hx,this]; ring
    · obtain ⟨y,_,hy⟩ := mem_image.mp hb
      have := (bad 0 y (-z) (by linear_combination hy-hz)).2.1
      rw [← hy,this]; ring
  have hall : A ∪ B ∪ C = univ := by
    apply Finset.eq_univ_of_card
    have hs : p+2 ≤ A.card+B.card+C.card := three_images hp
    have := card_union_add_card_inter A B
    have := card_union_add_card_inter (A ∪ B) C
    have h := Finset.card_le_univ (A ∪ B ∪ C)
    rw [ZMod.card] at h ⊢
    omega
  have chooseB (v : ZMod p) (ha : ∀ x : ZMod p, 2*x^3 ≠ v)
      (hc : ∀ z : ZMod p, 4*z^3 ≠ v) : ∃ y : ZMod p, 3*y^3 = v := by
    have hv : v ∈ A ∪ B ∪ C := by rw [hall]; exact mem_univ _
    rcases mem_union.mp hv with h|h
    · rcases mem_union.mp h with h|h
      · obtain ⟨x,_,hx⟩ := mem_image.mp h
        exact (ha x hx).elim
      · obtain ⟨y,_,hy⟩ := mem_image.mp h
        exact ⟨y,hy⟩
    · obtain ⟨z,_,hz⟩ := mem_image.mp h
      exact (hc z hz).elim
  obtain ⟨b,hb⟩ := chooseB 1
    (fun x h => one_ne_zero ((bad 1 0 (-x) (by linear_combination -2*h)).1))
    (fun z h => one_ne_zero ((bad (2*z) 0 (-1) (by linear_combination 4*h)).2.2 |> neg_eq_zero.mp))
  have allodd (i : ℕ) : (∃ x : ZMod p, 3*x^3 = 2*i-1) ∧ (∃ y : ZMod p, 3*y^3 = 2*i+1) := by
    induction i with
    | zero =>
      exact ⟨⟨-b, by push_cast; linear_combination -hb⟩,⟨b,by simpa using hb⟩⟩
    | succ i ih =>
      obtain ⟨⟨x,hx⟩,⟨y,hy⟩⟩ := ih
      rw [Nat.cast_succ]
      refine ⟨⟨y, by linear_combination hy⟩, chooseB _ ?_ ?_⟩
      · intro w hw
        exact one_ne_zero (bad (-w) x 1 (by linear_combination hx-hw)).2.2
      · intro w hw
        exact one_ne_zero (bad 1 y (-w) (by linear_combination hy-hw)).1
  obtain ⟨x,hx⟩ := (allodd ((p-1)/2)).1
  have hodd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have he : (2:ZMod p)*(((p-1)/2:ℕ):ZMod p)+1 = 0 := by
    have h := congrArg (fun n : ℕ => (n : ZMod p)) (show 2*((p-1)/2)+1 = p by omega)
    simpa using h
  exact one_ne_zero (bad 1 x 0 (by linear_combination hx+he)).1

-- Weighted version of the finite field sum argument above.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L24-L78 (via LTS Wiki)
private theorem prime_sum {p : ℕ} [Fact p.Prime] (hp : 5 ≤ p) (v : ZMod p) :
    ∃ x y z : ZMod p, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧ 2*x^3+3*y^3+4*z^3=v := by
  by_cases hv : v = 0
  · rw [hv]; exact nontrivial_zero hp
  let A := univ.image (fun x : ZMod p => 2*x^3)
  let B := univ.image (fun x : ZMod p => 3*x^3)
  let C := univ.image (fun x : ZMod p => 4*x^3)
  have ha : A.Nonempty := univ_nonempty.image _
  have hb : B.Nonempty := univ_nonempty.image _
  have hc : C.Nonempty := univ_nonempty.image _
  have hs : p+2 ≤ A.card+B.card+C.card := three_images hp
  have h2 := ZMod.cauchy_davenport (Fact.out : p.Prime) ha hb
  have h3 := ZMod.cauchy_davenport (Fact.out : p.Prime) (ha.add hb) hc
  have hall : A+B+C = univ := by
    apply Finset.eq_univ_of_card
    have hu := Finset.card_le_univ (A+B+C)
    rw [ZMod.card] at hu ⊢
    have := hc.card_pos
    omega
  have hm : v ∈ A+B+C := by rw [hall]; exact mem_univ _
  obtain ⟨d,hd,c,hc',he⟩ := Finset.mem_add.mp hm
  obtain ⟨a,ha',b,hb',hab⟩ := Finset.mem_add.mp hd
  obtain ⟨x,_,rfl⟩ := mem_image.mp ha'
  obtain ⟨y,_,rfl⟩ := mem_image.mp hb'
  obtain ⟨z,_,rfl⟩ := mem_image.mp hc'
  subst d
  refine ⟨x,y,z,?_,he⟩
  by_contra! h
  exact hv (by simpa [h.1,h.2.1,h.2.2] using he.symm)

-- Weighted single-coordinate versions of the lifting lemmas.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/ef053c4f0a8614bc471c3d8267e6d159131ddd4d/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L98-L126 (via LTS Wiki)
private theorem lift_residue (p k : ℕ) (hp : p.Prime) (n a c r w : ℤ)
    (ha : (a : ZMod p) ≠ 0) (hw : (w : ZMod p) ≠ 0)
    (hr : (p : ℤ) ∣ r) (hlin : 3*c*r = (p : ℤ)^k*w)
    (hquad : (p : ℤ)^(k+1) ∣ 3*r^2) (hcube : (p : ℤ)^(k+1) ∣ r^3)
    (hdvd : (p : ℤ)^k ∣ n - (c*a^3)) :
    ∃ A : ℤ, (A : ZMod p) ≠ 0 ∧ (p : ℤ)^(k+1) ∣ n - (c*A^3) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨d,hd⟩ := hdvd
  have hden : (w : ZMod p)*(a : ZMod p)^2 ≠ 0 := mul_ne_zero hw (pow_ne_zero _ ha)
  obtain ⟨u,hu⟩ := ZMod.natCast_zmod_surjective ((d : ZMod p) / ((w : ZMod p)*(a : ZMod p)^2))
  have hmod : (p : ℤ) ∣ d-w*a^2*(u : ℤ) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [hu, mul_comm ((w : ZMod p)*(a : ZMod p)^2), div_mul_cancel₀ _ hden, sub_self]
  refine ⟨a+r*(u : ℤ), ?_, ?_⟩
  · have hr0 := (ZMod.intCast_zmod_eq_zero_iff_dvd r p).mpr hr
    simpa [Int.cast_add, Int.cast_mul, hr0] using ha
  · have h₁ : (p : ℤ)^(k+1) ∣ (p : ℤ)^k * (d-w*a^2*(u : ℤ)) := by
      rw [pow_succ]
      exact mul_dvd_mul_left _ hmod
    have h₂ := dvd_mul_of_dvd_left hquad (c*a*(u : ℤ)^2)
    have h₃ := dvd_mul_of_dvd_left hcube (c*(u : ℤ)^3)
    have he : n - (c*(a+r*(u : ℤ))^3) =
        (p : ℤ)^k * (d-w*a^2*(u : ℤ)) - (3*r^2)*(c*a*(u : ℤ)^2) - r^3*(c*(u : ℤ)^3) := by
      calc
        _ = (n-(c*a^3)) - (3*c*r)*(a^2*(u : ℤ)) - (3*r^2)*(c*a*(u : ℤ)^2) - r^3*(c*(u : ℤ)^3) := by ring
        _ = _ := by rw [hd,hlin]; ring
    rw [he]
    exact Int.dvd_sub (Int.dvd_sub h₁ h₂) h₃

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L147-L173 (via LTS Wiki)
private theorem lift_unit {p : ℕ} (hp : p.Prime) (hp3 : p ≠ 3) {n a c : ℤ}
    (ha : (a : ZMod p) ≠ 0) (hc : (c : ZMod p) ≠ 0) (hd : (p:ℤ) ∣ n-c*a^3) (k : ℕ) :
    ∃ A : ℤ, (A : ZMod p) ≠ 0 ∧ (p:ℤ)^(k+1) ∣ n-c*A^3 := by
  let : Fact p.Prime := ⟨hp⟩
  have h3 : ((3 : ℤ) : ZMod p) ≠ 0 := by
    intro hh
    have hdv := (ZMod.intCast_zmod_eq_zero_iff_dvd 3 p).mp hh
    have hnat : p ∣ 3 := by exact_mod_cast hdv
    rcases (Nat.dvd_prime Nat.prime_three).mp hnat with he | he
    · exact hp.ne_one he
    · exact hp3 he

  induction k with
  | zero => exact ⟨a,ha,by simpa using hd⟩
  | succ k ih =>
    obtain ⟨A,hA,hAd⟩ := ih
    let r := (p:ℤ)^(k+1)
    have hw : ((3*c:ℤ) : ZMod p) ≠ 0 := by rw [Int.cast_mul]; exact mul_ne_zero h3 hc
    refine lift_residue p (k+1) hp n A c r (3*c) hA hw (dvd_pow_self _ (by omega)) (mul_comm _ _) ?_ ?_ hAd
    · unfold r
      rw [← pow_mul]
      exact dvd_mul_of_dvd_right (pow_dvd_pow _ (by omega)) _
    · unfold r
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)

private theorem dvd_by_eq {d a b : ℤ} (h : d ∣ a) (e : b = a) : d ∣ b := e.symm ▸ h

private theorem two_units (n c : ℤ) (hn : ¬ 2 ∣ n) (hc : ¬ 2 ∣ c) (k : ℕ) :
    ∃ a : ℤ, (2:ℤ)^k ∣ n-c*a^3 := by
  have hc' : (c : ZMod 2) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact hc
  obtain ⟨A,_,hA⟩ := lift_unit Nat.prime_two (by decide)
    (n:=n) (a:=1) (by decide) hc' (by norm_num; omega) k
  exact ⟨A,(pow_dvd_pow _ (Nat.le_succ k)).trans hA⟩

private theorem two_local (k : ℕ) (n : ℤ) :
    ∃ x y z : ℤ, (2:ℤ)^k ∣ n-(2*x^3+3*y^3+4*z^3) := by
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
  by_cases hk : k = 0
  · exact ⟨0,0,0,by simp [hk]⟩
  by_cases hn : 2 ∣ n
  swap
  · obtain ⟨y,hy⟩ := two_units n 3 hn (by decide) k
    exact ⟨0,y,0,by simpa using hy⟩
  obtain ⟨s,rfl⟩ := hn
  by_cases hs : 2 ∣ s
  swap
  · obtain ⟨x,hx⟩ := two_units s 1 hs (by decide) k
    refine ⟨x,0,0,?_⟩
    exact dvd_by_eq (dvd_mul_of_dvd_right hx 2) (by ring)
  obtain ⟨t,rfl⟩ := hs
  by_cases ht : 2 ∣ t
  swap
  · obtain ⟨z,hz⟩ := two_units t 1 ht (by decide) k
    refine ⟨0,0,z,?_⟩
    exact dvd_by_eq (dvd_mul_of_dvd_right hz 4) (by ring)
  obtain ⟨u,rfl⟩ := ht
  obtain ⟨x,y,z,hd⟩ := ih (k-3) (by omega) u
  have hf : (2:ℤ)^k ∣ 2^3 * 2^(k-3) := by rw [← pow_add]; exact pow_dvd_pow _ (by omega)
  refine ⟨2*x,2*y,2*z,?_⟩
  exact dvd_by_eq (hf.trans (mul_dvd_mul_left ((2:ℤ)^3) hd)) (by ring)

-- Start with x=1 and select the other two digits modulo 9.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L210-L230 (via LTS Wiki)
private theorem three_local (n : ℤ) (k : ℕ) :
    ∃ x y z : ℤ, (x : ZMod 3) ≠ 0 ∧ (3:ℤ)^(k+2) ∣ n-(2*x^3+3*y^3+4*z^3) := by
  induction k with
  | zero =>
    have tab : ∀ r : ZMod 9, ∃ y z : Fin 3,
        2+3*(y.val:ZMod 9)^3+4*(z.val:ZMod 9)^3 = r := by decide +kernel
    obtain ⟨y,z,he⟩ := tab (n:ZMod 9)
    refine ⟨1,y.val,z.val,by decide,?_⟩
    change (9:ℤ) ∣ n-_
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ n 9).mp
    simpa using he
  | succ k ih =>
    obtain ⟨a,b,c,ha,hdvd⟩ := ih
    let r := (3 : ℤ)^(k+1)
    have hlin : 3*2*r = (3:ℤ)^(k+2)*2 := by dsimp [r]; rw [pow_succ' _ (k+1)]; ring
    have hquad : (3 : ℤ)^(k+2+1) ∣ 3*r^2 := by
      unfold r
      rw [← pow_mul, ← pow_succ']
      exact pow_dvd_pow _ (by omega)
    have hcube : (3 : ℤ)^(k+2+1) ∣ r^3 := by
      unfold r
      rw [← pow_mul]
      exact pow_dvd_pow _ (by omega)
    obtain ⟨A,hA,hAd⟩ := lift_residue 3 (k+2) Nat.prime_three (n-3*b^3-4*c^3) a 2 r 2 ha
      (by decide) (dvd_pow_self _ (by omega)) hlin hquad hcube (by exact dvd_by_eq hdvd (by ring))
    exact ⟨A,b,c,hA,by exact dvd_by_eq hAd (by ring)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L135-L145 (via LTS Wiki)
private theorem large_local (p k : ℕ) (hp : p.Prime) (hp5 : 5 ≤ p) (n : ℤ) :
    ∃ a b c : ℤ, (p:ℤ)^k ∣ n-(2*a^3+3*b^3+4*c^3) := by
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,y,z,hn,he⟩ := prime_sum hp5 (n:ZMod p)
  obtain ⟨a,ha⟩ := ZMod.natCast_zmod_surjective x
  obtain ⟨b,hb⟩ := ZMod.natCast_zmod_surjective y
  obtain ⟨c,hc⟩ := ZMod.natCast_zmod_surjective z
  have hd : (p:ℤ) ∣ n-(2*(a:ℤ)^3+3*(b:ℤ)^3+4*(c:ℤ)^3) := by
    apply (ZMod.intCast_eq_intCast_iff_dvd_sub _ n p).mp
    push_cast
    rwa [ha,hb,hc]
  have hw (q : ℕ) (hq : 0 < q) (hl : q < p) (v : ℕ) (hv : (v:ZMod p) ≠ 0) (t : ℤ)
      (hdv : (p:ℤ) ∣ t-(q:ℤ)*(v:ℤ)^3) :
      ∃ V : ℤ, (p:ℤ)^k ∣ t-(q:ℤ)*V^3 := by
    obtain ⟨V,_,hV⟩ := lift_unit hp (by omega) (by simpa using hv : ((v:ℤ):ZMod p) ≠ 0)
      (by simpa using prime_coeff hq hl : ((q:ℤ):ZMod p) ≠ 0) hdv k
    exact ⟨V,(pow_dvd_pow _ (Nat.le_succ k)).trans hV⟩
  rcases hn with hx|hy|hz
  · obtain ⟨A,hA⟩ := hw 2 (by decide) (by omega) a (by rwa [ha])
      (n-3*(b:ℤ)^3-4*(c:ℤ)^3) (by push_cast; exact dvd_by_eq hd (by ring))
    exact ⟨A,b,c,by push_cast at hA; exact dvd_by_eq hA (by ring)⟩
  · obtain ⟨B,hB⟩ := hw 3 (by decide) (by omega) b (by rwa [hb])
      (n-2*(a:ℤ)^3-4*(c:ℤ)^3) (by push_cast; exact dvd_by_eq hd (by ring))
    exact ⟨a,B,c,by push_cast at hB; exact dvd_by_eq hB (by ring)⟩
  · obtain ⟨C,hC⟩ := hw 4 (by decide) (by omega) c (by rwa [hc])
      (n-2*(a:ℤ)^3-3*(b:ℤ)^3) (by push_cast; exact dvd_by_eq hd (by ring))
    exact ⟨a,b,C,by push_cast at hC; exact dvd_by_eq hC (by ring)⟩

-- Combine the three coordinates separately over coprime moduli.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/05d70ee9fdbca33b242455c33cb3c020709d618c/proofs/SumOfThreeCubes.isSumOfThreeCubes_iff_mod_9.R1.H2.R1.H1.lean#L83-L96 (via LTS Wiki)
theorem ternary_local (n : ℤ) (m : ℕ) (hm : 0 < m) :
    ∃ x y z : ZMod m, (n : ZMod m) = 2*x^3+3*y^3+4*z^3 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => omega
  | prime_pow p k hp =>
    have ex : ∃ a b c : ℤ, (p:ℤ)^k ∣ n-(2*a^3+3*b^3+4*c^3) := by
      by_cases h : p = 2
      · subst p; simpa using two_local k n
      by_cases h3 : p = 3
      · subst p
        obtain ⟨x,y,z,_,hxyz⟩ := three_local n k
        exact ⟨x,y,z,(pow_dvd_pow (3:ℤ) (by omega : k ≤ k+2)).trans hxyz⟩
      have h2 := hp.two_le
      have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left h
      exact large_local p k hp (by omega) n
    obtain ⟨a,b,c,h⟩ := ex
    refine ⟨a,b,c,?_⟩
    rw [← Nat.cast_pow] at h
    have hh := (ZMod.intCast_eq_intCast_iff_dvd_sub _ n (p^k)).mpr h
    push_cast at hh
    exact hh.symm
  | coprime a b ha hb hab ia ib =>
    obtain ⟨x,y,z,hxyz⟩ := ia (by omega)
    obtain ⟨X,Y,Z,hXYZ⟩ := ib (by omega)
    let e := ZMod.chineseRemainder hab
    refine ⟨e.symm (x,X),e.symm (y,Y),e.symm (z,Z),e.injective ?_⟩
    simp only [map_add, map_mul, map_ofNat, map_pow, map_intCast, RingEquiv.apply_symm_apply]
    exact Prod.ext hxyz hXYZ

-- Greedy choice in a prescribed residue class. N is the remaining budget.
private theorem greedy {m c a N : ℕ} (hm : 0 < m) (hc : 0 < c) (ha : c*a^3 ≤ N) :
    ∃ x : ℕ, x ≡ a [MOD m] ∧ c*x^3 ≤ N ∧ N < c*(x+m)^3 := by
  have hex : ∃ k : ℕ, N < c*(a + k*m)^3 := by
    refine ⟨N+1, ?_⟩
    have hu : N < a+(N+1)*m := by nlinarith
    exact hu.trans_le ((Nat.le_self_pow (by decide : 3 ≠ 0) _).trans
      (Nat.le_mul_of_pos_left _ hc))
  have hs := Nat.find_spec hex
  have hmin : ∀ j < Nat.find hex, ¬ N < c*(a + j*m)^3 := fun _ h => Nat.find_min hex h
  generalize Nat.find hex = k at hs hmin
  cases k with
  | zero => simp at hs; omega
  | succ k =>
    refine ⟨a+k*m, ?_, le_of_not_gt (hmin k (by omega)), ?_⟩
    · simp [Nat.ModEq]
    · simpa only [Nat.succ_mul, add_assoc] using hs

private theorem greedy_bound {m c a N B K : ℕ} (hm : 0 < m) (hc : 0 < c)
    (ha : c*a^3 ≤ N) (hb : m ≤ B) (hN : N ≤ c*(K*B)^3) :
    ∃ x r : ℕ, x ≡ a [MOD m] ∧ c*x^3 + r = N ∧
      r < c*(3*K^2+3*K+1)*m*B^2 := by
  obtain ⟨x,hx,hlo,hhi⟩ := greedy hm hc ha
  have hxb : x ≤ K*B := by
    by_contra! h
    exact (not_lt_of_ge (hlo.trans hN)) (by gcongr)
  refine ⟨x, N-c*x^3, hx, by omega, ?_⟩
  have h1 : c*(x+m)^3 ≤ c*x^3 + c*(3*K^2+3*K+1)*m*B^2 := by
    calc
      _ = c*x^3 + c*m*(3*x^2 + 3*x*m + m^2) := by ring
      _ ≤ c*x^3 + c*m*(3*(K*B)^2 + 3*(K*B)*B + B^2) := by gcongr
      _ = _ := by ring
  omega

private theorem residues (n w m : ℕ) (hm : 0 < m) :
    ∃ a b c : ℕ, a < m ∧ b < m ∧ c < m ∧
      w^3+2*a^3+3*b^3+4*c^3 ≡ n [MOD m] := by
  let : NeZero m := ⟨hm.ne'⟩
  obtain ⟨a,b,c,h⟩ := ternary_local ((n : ℤ)-w^3) m hm
  refine ⟨a.val,b.val,c.val,a.val_lt,b.val_lt,c.val_lt,?_⟩
  rw [← ZMod.natCast_eq_natCast_iff]
  push_cast at h ⊢
  simp only [ZMod.natCast_zmod_val]
  linear_combination -h

private theorem scale_bound {m t u i j : ℕ} (ht : m ≤ t^18)
    (hu : m ≤ u^9) (he : i+j=9) : m ≤ u^i*(t^2)^j := by
  apply le_of_pow_le_pow_left₀ (by decide : (9:ℕ) ≠ 0) (by positivity)
  calc
    m^9 = m^i*m^j := by rw [← pow_add, he]
    _ ≤ (u^9)^i*(t^18)^j := by gcongr
    _ = _ := by ring

/-- For fixed m, represented values in every class have gaps O_m(n^(16/81)).
Taking t,u to be the ceilings of n^(1/81),m^(1/9) gives an explicit uniform version
when m ≤ n^(2/9) and n ≥ 9m³. -/
theorem progression_gap (n m t u : ℕ) (hm : 0 < m) (hlo : 9*m^3 ≤ n)
    (ht : m ≤ t^18) (hu : m ≤ u^9) (hn : n ≤ t^81) :
    ∃ w x y z r : ℕ, w^3+2*x^3+3*y^3+4*z^3+r = n ∧ m ∣ r ∧ r < 244*u^19*t^16 := by
  have ht1 : 1 ≤ t^27 := by
    have ht0 : 0 < t := by
      by_contra! h
      simp [show t=0 by omega] at ht
      omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  obtain ⟨w,s,_,hs,hsb⟩ := greedy_bound (N:=n-9*m^3) (a:=0) (K:=1)
    (by decide : 0 < 1) (by decide : 0 < 1) (by simp) ht1 (by
      calc
        _ ≤ t^81 := by omega
        _ = _ := by ring)
  obtain ⟨a,b,c,ha,hb,hc,he⟩ := residues n w m hm
  have ha3 : a^3 ≤ m^3 := by gcongr
  have hb3 : b^3 ≤ m^3 := by gcongr
  have hc3 : c^3 ≤ m^3 := by gcongr
  have h0 : w^3 + (s+9*m^3) = n := by omega
  have hs' : s < 7*t^54 := by convert hsb using 1; ring
  have hm3 : m^3 ≤ t^54 := by simpa only [← pow_mul] using Nat.pow_le_pow_left ht 3
  obtain ⟨x,p,hx,hp,hpb⟩ := greedy_bound (N:=s+9*m^3-3*b^3-4*c^3) (K:=2)
    hm (by decide : 0 < 2) (a:=a) (by omega) ht (by
      rw [show 2*(2*t^18)^3 = 16*t^54 by ring]
      omega)
  have hp' : p < 38*u^9*t^36 := by
    calc
      _ < 2*(3*2^2+3*2+1)*u^9*(t^18)^2 := lt_of_lt_of_le hpb (by gcongr)
      _ = _ := by ring
  have hyb : m ≤ u^3*t^12 := by
    simpa only [← pow_mul] using scale_bound ht hu (by decide : 3+6=9)
  have hm3' : m^3 ≤ u^9*t^36 := by
    exact (Nat.pow_le_pow_left hyb 3).trans_eq (by ring)
  obtain ⟨y,q,hy,hq,hqb⟩ := greedy_bound (N:=p+3*b^3) (K:=3) hm
    (by decide : 0 < 3) (a:=b) (by omega) hyb (by
      rw [show 3*(3*(u^3*t^12))^3 = 81*(u^9*t^36) by ring]
      rw [mul_assoc] at hp'
      omega)
  have hq' : q < 111*(u^15*t^24) := by
    calc
      _ < 3*(3*3^2+3*3+1)*u^9*(u^3*t^12)^2 := lt_of_lt_of_le hqb (by gcongr)
      _ = _ := by ring
  have hzb : m ≤ u^5*t^8 := by
    simpa only [← pow_mul] using scale_bound ht hu (by decide : 5+4=9)
  have hm3'' : m^3 ≤ u^15*t^24 := (Nat.pow_le_pow_left hzb 3).trans_eq (by ring)
  obtain ⟨z,r,hz,hr,hrb⟩ := greedy_bound (N:=q+4*c^3) (K:=4) hm
    (by decide : 0 < 4) (a:=c) (by omega) hzb (by
      rw [show 4*(4*(u^5*t^8))^3 = 256*(u^15*t^24) by ring]
      omega)
  have hfin : w^3+2*x^3+3*y^3+4*z^3+r = n := by omega
  refine ⟨w,x,y,z,r,hfin,?_,?_⟩
  · have hrep : w^3+2*x^3+3*y^3+4*z^3 ≡ n [MOD m] :=
      ((((Nat.ModEq.refl _).add ((hx.pow 3).mul_left 2)).add
        ((hy.pow 3).mul_left 3)).add ((hz.pow 3).mul_left 4)).trans he
    rw [← hfin] at hrep
    have hh := Nat.ModEq.add_left_cancel' _ (show w^3+2*x^3+3*y^3+4*z^3+r ≡
      w^3+2*x^3+3*y^3+4*z^3+0 [MOD m] by simpa using hrep.symm)
    exact Nat.modEq_zero_iff_dvd.mp hh
  · calc
      _ < 4*(3*4^2+3*4+1)*u^9*(u^5*t^8)^2 := lt_of_lt_of_le hrb (by gcongr)
      _ = _ := by ring

-- Adapted to a larger tail interval, using foldr in place of orShift.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/0301659c27b46e713a284ce9550d07b429019970/proofs/oeis-a267826.R1.H1.lean#L7-L43 (via LTS Wiki)
private theorem shift_iff (M n k : ℕ) (L : List ℕ) :
    (L.foldr (fun a b => b ||| (M <<< (k*a^3))) 0).testBit n = true ↔
      ∃ a ∈ L, k*a^3 ≤ n ∧ M.testBit (n-k*a^3) = true := by
  induction L with
  | nil => simp
  | cons c L ih =>
    simp only [List.foldr_cons, Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (⟨d,hd,h⟩ | ⟨h1,h2⟩)
      · exact ⟨d,Or.inr hd,h⟩
      · exact ⟨c,Or.inl rfl,h1,h2⟩
    · rintro ⟨d,rfl | hd,h⟩
      · exact Or.inr h
      · exact Or.inl ⟨d,hd,h⟩

set_option maxRecDepth 10000 in
private theorem prefix_mask :
    let A := (List.range 128).foldr (fun a b => b ||| ((1:ℕ) <<< (1*a^3))) 0
    let B := (List.range 102).foldr (fun a b => b ||| (A <<< (2*a^3))) 0
    let C := (List.range 89).foldr (fun a b => b ||| (B <<< (3*a^3))) 0
    let D := (List.range 81).foldr (fun a b => b ||| (C <<< (4*a^3))) 0
    (D ||| ((1 <<< 41406)-1)) &&& ((1 <<< 2097152)-1) = ((1:ℕ) <<< 2097152)-1 := by
  decide +kernel

theorem finite_range (n : ℕ) (hn : 41405 < n) (hu : n < 2097152) :
    ∃ w x y z : ℕ, w^3+2*x^3+3*y^3+4*z^3 = n := by
  have one_bit : ∀ k, (1 : ℕ).testBit k = true ↔ k = 0 := by
    intro k
    rw [show (1 : ℕ) = 2 ^ 0 by rfl, Nat.testBit_two_pow]
    simp [eq_comm]
  have h := congrArg (fun t : ℕ => t.testBit n) prefix_mask
  have hlow : ¬ n < 41406 := by omega
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.one_shiftLeft 41406,
    Nat.one_shiftLeft 2097152, Nat.testBit_two_pow_sub_one,
    hu, hlow, decide_true, decide_false, Bool.or_false, Bool.and_true, shift_iff, one_bit] at h
  obtain ⟨z,_,hz,y,_,hy,x,_,hx,w,_,hw,h0⟩ := h
  exact ⟨w,x,y,z,by omega⟩

-- Finite Fourier inversion. If a,n lie in [0,Q), no other translate enters.
private theorem fourier_indicator {Q a n : ℕ} {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q)
    (ha : a < Q) (hn : n < Q) :
    (∑ t ∈ range Q, ((ζ^(a+Q-n))^t).re) = if a = n then (Q:ℝ) else 0 := by
  by_cases h : a = n
  · subst a
    simp [show n+Q-n=Q by omega,hζ.pow_eq_one]
  rw [if_neg h, ← Complex.re_sum]
  have hne : ζ^(a+Q-n) ≠ 1 := by
    intro he
    have hh := (Nat.modEq_iff_dvd' (by omega : n ≤ a+Q)).mpr
      ((hζ.pow_eq_one_iff_dvd _).mp he)
    exact h (by simpa [Nat.ModEq,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hn] using hh.symm)
  have he := geom_sum_mul (ζ^(a+Q-n)) Q
  rw [← pow_mul, mul_comm (a+Q-n) Q, pow_mul, hζ.pow_eq_one, one_pow, sub_self] at he
  rw [(mul_eq_zero.mp he).resolve_right (sub_ne_zero.mpr hne), Complex.zero_re]

private theorem fourier_count {ι : Type} (s : Finset ι) (F : ι → ℕ)
    (Q n : ℕ) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ Q)
    (hF : ∀ a ∈ s, F a < Q) (hn : n < Q) :
    (∑ t ∈ range Q, ∑ a ∈ s, ((ζ^(F a+Q-n))^t).re) =
      ((s.filter (fun a => F a = n)).card : ℝ)*Q := by
  rw [sum_comm]
  calc
    _ = ∑ a ∈ s, if F a = n then (Q:ℝ) else 0 :=
      sum_congr rfl fun a ha => fourier_indicator hζ (hF a ha) hn
    _ = _ := by rw [← sum_filter]; simp

private theorem scale_pos (B : ℕ) : 0 < (Icc 1 B).lcm id := by
  refine Nat.pos_of_ne_zero (Finset.lcm_ne_zero_iff.mpr ?_)
  intro x hx
  exact Nat.ne_of_gt (mem_Icc.mp hx).1

private theorem box_bound (L : ℕ) (v : ℕ × ℕ × ℕ × ℕ)
    (hv : v ∈ range L ×ˢ range L ×ˢ range L ×ˢ range L) :
    v.1^3 + 2*v.2.1^3 + 3*v.2.2.1^3 + 4*v.2.2.2^3 < 10*L^3 := by
  simp only [mem_product, mem_range] at hv
  obtain ⟨hw,hx,hy,hz⟩ := hv
  have hw' : v.1^3 < L^3 := by gcongr
  have hx' : v.2.1^3 < L^3 := by gcongr
  have hy' : v.2.2.1^3 < L^3 := by gcongr
  have hz' : v.2.2.2^3 < L^3 := by gcongr
  omega

/-- Major arcs, measured against the density modulo lcm(1,...,B). -/
def H1 : Prop :=
  ∀ n : ℕ, 2097152 ≤ n →
    let L := Nat.nthRoot 3 n + 1
    let B := Nat.sqrt L
    let Q : ℕ := 10*L^3
    let m := (Icc 1 B).lcm id
    let F := fun v : ℕ × ℕ × ℕ × ℕ => v.1^3+2*v.2.1^3+3*v.2.2.1^3+4*v.2.2.2^3
    let box := fun r : ℕ => range r ×ˢ range r ×ˢ range r ×ˢ range r
    let S := ((box m).filter (fun v => F v % m = n % m)).card
    let ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
    let arc := fun t : ℕ => ∃ d ∈ Icc 1 B, d*t%Q ≤ L ∨ Q-d*t%Q ≤ L
    let f := fun t : ℕ => ∑ v ∈ box L, ((ζ^(F v+Q-n))^t).re
    22 * (L:ℝ)^4 * S ≤ 10 * (m:ℝ)^3 * ∑ t ∈ range Q with arc t, f t

/-- One-sided cancellation on the complementary frequencies. -/
def H2 : Prop :=
  ∀ n : ℕ, 2097152 ≤ n →
    let L := Nat.nthRoot 3 n + 1
    let B := Nat.sqrt L
    let Q : ℕ := 10*L^3
    let m := (Icc 1 B).lcm id
    let F := fun v : ℕ × ℕ × ℕ × ℕ => v.1^3+2*v.2.1^3+3*v.2.2.1^3+4*v.2.2.2^3
    let box := fun r : ℕ => range r ×ˢ range r ×ˢ range r ×ˢ range r
    let S := ((box m).filter (fun v => F v % m = n % m)).card
    let ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
    let arc := fun t : ℕ => ∃ d ∈ Icc 1 B, d*t%Q ≤ L ∨ Q-d*t%Q ≤ L
    let f := fun t : ℕ => ∑ v ∈ box L, ((ζ^(F v+Q-n))^t).re
    (-21:ℝ) * (L:ℝ)^4 * S ≤ 10 * (m:ℝ)^3 * ∑ t ∈ range Q with ¬ arc t, f t

theorem main : H1 → H2 → OMA.R_oeis_a267826_R1.H2 := by
  intro h₁ h₂ n hn
  by_cases hu : n < 2097152
  · exact finite_range n hn hu
  have hn' := Nat.le_of_not_gt hu
  let L := Nat.nthRoot 3 n + 1
  let B := Nat.sqrt L
  let Q : ℕ := 10*L^3
  let m := (Icc 1 B).lcm id
  let F := fun v : ℕ × ℕ × ℕ × ℕ => v.1^3+2*v.2.1^3+3*v.2.2.1^3+4*v.2.2.2^3
  let box := fun r : ℕ => range r ×ˢ range r ×ˢ range r ×ˢ range r
  let S := ((box m).filter (fun v => F v % m = n % m)).card
  let ζ := Complex.exp (2 * Real.pi * Complex.I / Q)
  let arc := fun t : ℕ => ∃ d ∈ Icc 1 B, d*t%Q ≤ L ∨ Q-d*t%Q ≤ L
  let f := fun t : ℕ => ∑ v ∈ box L, ((ζ^(F v+Q-n))^t).re
  have hm : 0 < m := scale_pos B
  have hS : 0 < S := by
    obtain ⟨a,b,c,ha,hb,hc,he⟩ := residues n 0 m hm
    refine card_pos.mpr ⟨(0,a,b,c), mem_filter.mpr ⟨?_,he⟩⟩
    simp [box,hm,ha,hb,hc]
  have hL : 0 < L := Nat.succ_pos _
  have hQ : 0 < Q := by unfold Q; positivity
  have hζ : IsPrimitiveRoot ζ Q := Complex.isPrimitiveRoot_exp Q hQ.ne'
  have hnQ : n < Q := by
    have hh : n < L^3 := Nat.lt_pow_nthRoot_add_one (by decide : 3 ≠ 0) n
    unfold Q
    omega
  have hmaj : 22 * (L:ℝ)^4 * S ≤ 10 * (m:ℝ)^3 * ∑ t ∈ range Q with arc t, f t :=
    h₁ n hn'
  have hmin : -(21:ℝ) * (L:ℝ)^4 * S ≤ 10 * (m:ℝ)^3 * ∑ t ∈ range Q with ¬ arc t, f t :=
    h₂ n hn'
  have hsum := add_le_add hmaj hmin
  rw [← mul_add, sum_filter_add_sum_filter_not] at hsum
  have hpos : 0 < 10 * (m:ℝ)^3 * ∑ t ∈ range Q, f t := by
    apply lt_of_lt_of_le _ hsum
    have he : 22 * (L:ℝ)^4 * S + -(21:ℝ) * (L:ℝ)^4 * S = (L:ℝ)^4 * S := by ring
    rw [he]
    positivity
  have count : (∑ t ∈ range Q, f t) =
      (((box L).filter (fun v => F v = n)).card : ℝ) * Q :=
    fourier_count (box L) F Q n hζ (box_bound L) hnQ
  rw [count] at hpos
  have hne : 0 < ((box L).filter (fun v => F v = n)).card := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h] at hpos
  obtain ⟨⟨w,x,y,z⟩,hv⟩ := card_pos.mp hne
  exact ⟨w,x,y,z,(mem_filter.mp hv).2⟩

end OMA.R_oeis_a267826_R1_H2_R2
