import OMAReductions.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1

/-!
# Unbounded families of triangular billiard words and a real triple map

Put a = arctan (y/x) and b = arctan (y/(1-x)). At a = n b the word
1 (20)^n 2 has period 2n+2. The odd family 1 (20)^m 1 2 has period
2m+3 under a strict sine inequality. Choosing the largest m with m b < π/2
gives the entire region in cusp, including x-x²/2 ≤ y < x for 0 < x ≤ 1/4.
These are least periods of the constructed side sequences, without any
assertion about the shortest orbit in a given table.

The reconstruction adapts @Ethant35's signed heights from R1.H2.R2.
The new dynamics theorem is reversible for every normalized triangle of
positive height. A nonzero periodic point of one piecewise linear map on
three real coordinates is necessary and sufficient. No word is specified
in the remaining hypotheses. Zero absorbs any invalid crossing.
-/

namespace OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R3

open OMA.S_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path


-- The reconstruction below follows @Ethant35's signed-height proof in R2.
-- Retain the given bounce count and side sequence throughout the construction.
private def orbit (v : Fin 3 → Plane) (k : ℕ) (s : ℕ → Fin 3) : Prop :=
  ∃ q : ℕ → Plane, 0 < k ∧
    (∀ i, q (i+k) = q i ∧ s (i+k) = s i) ∧
    (∀ i, q i ∈ openSegment ℝ (sideEnds v (s i)).1 (sideEnds v (s i)).2) ∧
    (∀ i, s (i+1) ≠ s i) ∧
    ∀ i, ∃ t : ℝ, 0 < t ∧
      q (i+2) - q (i+1) =
        t • reflectDir ((sideEnds v (s (i+1))).2 - (sideEnds v (s (i+1))).1)
          (q (i+1) - q i)

private lemma forget {v : Fin 3 → Plane} {k : ℕ} {s : ℕ → Fin 3}
    (h : orbit v k s) : HasPeriodicBilliardPath v := by
  obtain ⟨q,hq⟩ := h
  exact ⟨k,q,s,hq⟩

section OrientedArea

variable {D : Plane → Plane → ℝ}
  (hD : ∀ u v, D u v = u 0 * v 1 - u 1 * v 0)
include hD

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L28-L29 (via LTS Wiki)
private lemma skew (a b : Plane) : D a b = -D b a := by
  rw [hD, hD]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L31-L32 (via LTS Wiki)
private lemma diffL (a b c : Plane) : D (a-b) c = D a c - D b c := by
  simp only [hD, PiLp.sub_apply]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L34-L35 (via LTS Wiki)
private lemma diffR (a b c : Plane) : D a (b-c) = D a b - D a c := by
  simp only [hD, PiLp.sub_apply]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L37-L39 (via LTS Wiki)
private lemma combR (a b c : Plane) (s t : ℝ) :
    D a (s • b + t • c) = s * D a b + t * D a c := by
  simp only [hD, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L41-L42 (via LTS Wiki)
private lemma scaleR (a b : Plane) (s : ℝ) : D a (s • b) = s * D a b := by
  simp only [hD, PiLp.smul_apply, smul_eq_mul]; ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L44-L55 (via LTS Wiki)
private lemma par {a b u : Plane} (ha : D u a ≠ 0) (hb : D a b = 0) :
    ∃ r : ℝ, b = r • a := by
  refine ⟨D u b / D u a, ?_⟩
  apply PiLp.ext
  intro i
  rw [PiLp.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff ha]
  simp only [hD] at hb ⊢
  fin_cases i
  · change b 0 * _ = _ * a 0
    linear_combination -(u 0) * hb
  · change b 1 * _ = _ * a 1
    linear_combination -(u 1) * hb

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L57-L61 (via LTS Wiki)
private lemma forward {a b u : Plane} (ha : 0 < D u a) (hb : 0 < D u b)
    (hab : D a b = 0) : ∃ r : ℝ, 0 < r ∧ b = r • a := by
  obtain ⟨r, rfl⟩ := par hD ha.ne' hab
  rw [scaleR hD] at hb
  exact ⟨r, pos_of_mul_pos_left hb ha.le, rfl⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L63-L65 (via LTS Wiki)
omit hD in
private lemma ip (u w : Plane) : inner ℝ u w = u 0 * w 0 + u 1 * w 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two, mul_comm]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L67-L69 (via LTS Wiki)
private lemma cross_dot (z u a : Plane) :
    inner ℝ z u * D u a = inner ℝ u u * D z a - inner ℝ a u * D z u := by
  simp only [ip, hD]; ring

/-- Two differences of signed heights determine the reflection, including its scale. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L72-L96 (via LTS Wiki)
private lemma mirror {u a d e : Plane} {r : ℝ} (ha : 0 < D u a)
    (hr : inner ℝ a u = r * inner ℝ u u)
    (he : D e u = -D d u)
    (hf : D e a = D d a - 2 * r * D d u) :
    e = reflectDir u d := by
  have nz : D a u ≠ 0 := by rw [skew hD]; exact neg_ne_zero.mpr ha.ne'
  have hu : u ≠ 0 := by
    intro h
    simp [h, hD] at nz
  have heq : inner ℝ e u = inner ℝ d u := by
    apply mul_right_cancel₀ ha.ne'
    rw [cross_dot hD, cross_dot hD, he, hf, hr]
    ring
  have parallel : D u (e + d) = 0 := by
    rw [skew hD]
    have : D (e+d) u = D e u + D d u := by
      simp only [hD, PiLp.add_apply]; ring
    rw [this, he]; ring
  obtain ⟨m, hm⟩ := par hD nz parallel
  have hm' : m = 2 * inner ℝ d u / inner ℝ u u := by
    apply (eq_div_iff (real_inner_self_pos.mpr hu).ne').mpr
    rw [← real_inner_smul_left, ← hm, inner_add_left, heq]
    ring
  rw [reflectDir, ← hm']
  exact eq_sub_of_add_eq hm

/-- Every interior point of either other side lies in the open left half-plane. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L99-L119 (via LTS Wiki)
private lemma other_side {v : Fin 3 → Plane} {j b : Fin 3} {q : Plane}
    (hj : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1))) (hb : b ≠ j)
    (hq : q ∈ openSegment ℝ (v (b+1)) (v (b+2))) :
    0 < D (v (j+2) - v (j+1)) (q - v (j+1)) := by
  obtain ⟨s, t, hs, ht, hst, rfl⟩ := hq
  let u := v (j+2) - v (j+1)
  change 0 < D u _
  have hbase : D u (v (j+2)) = D u (v (j+1)) := by
    apply sub_eq_zero.mp
    rw [← diffR hD]
    change D u u = 0
    rw [hD]; ring
  change 0 < D u _ at hj
  rw [diffR hD] at hj
  rw [diffR hD, combR hD]
  rcases (show (b+1 = j ∧ b+2 = j+1) ∨ (b+1 = j+2 ∧ b+2 = j)
      from (by revert hb; clear * - b j; revert b j; decide)) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · rw [h₁, h₂]
    nlinarith only [mul_pos hs hj, congrArg (· * D u (v (j+1))) hst]
  · rw [h₁, h₂, hbase]
    nlinarith only [mul_pos ht hj, congrArg (· * D u (v (j+1))) hst]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L121-L134 (via LTS Wiki)
private lemma intersection {a b d : Plane} {c : ℝ}
    (ha : 0 < D d a + c) (hb : D d b + c < 0) :
    ∃ q ∈ openSegment ℝ a b, D d q + c = 0 := by
  have ht : 0 < D d a - D d b := by linarith
  let s := -(D d b + c) / (D d a - D d b)
  let t := (D d a + c) / (D d a - D d b)
  refine ⟨s • a + t • b, ⟨s, t, div_pos (neg_pos.mpr hb) ht, div_pos ha ht, ?_, rfl⟩, ?_⟩
  · unfold s t
    rw [← add_div, div_eq_iff ht.ne']
    ring
  · rw [combR hD]
    unfold s t
    field_simp
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L136-L159 (via LTS Wiki)
private lemma land {v : Fin 3 → Plane} {j b : Fin 3} {q p d : Plane} {c : ℝ}
    (hj : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1))) (hb : b ≠ j)
    (hin : 0 < D d (v (j+1)) + c) (hout : D d (v (j+2)) + c < 0)
    (hq : q ∈ openSegment ℝ (v (j+1)) (v (j+2)))
    (hp : p ∈ openSegment ℝ (v (b+1)) (v (b+2)))
    (hq0 : D d q + c = 0) (hp0 : D d p + c = 0) :
    ∃ t : ℝ, 0 < t ∧ p - q = t • d := by
  let u := v (j+2) - v (j+1)
  have hd : 0 < D u d := by
    unfold u
    rw [skew hD, diffR hD]
    linarith
  have hx : D u q = D u (v (j+1)) := by
    obtain ⟨s,t,_,_,hst,rfl⟩ := hq
    have eq : D u (v (j+2)) = D u (v (j+1)) := by
      apply sub_eq_zero.mp
      rw [← diffR hD]
      change D u u = 0
      rw [hD]; ring
    rw [combR hD, eq, ← add_mul, hst, one_mul]
  apply forward hD hd
  · rw [diffR hD, hx, ← diffR hD]
    exact other_side hD hj hb hp
  · rw [diffR hD]; linarith

/-- The local update at b is an involution on three heights. It both transports
the zero of the affine function and reflects the direction of its zero line. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L163-L181 (via LTS Wiki)
private lemma update {v : Fin 3 → Plane} {b : Fin 3} {d e p : Plane} {c f r : ℝ}
    (ha : 0 < D (v (b+2) - v (b+1)) (v b - v (b+1)))
    (hr : inner ℝ (v b - v (b+1)) (v (b+2) - v (b+1)) =
      r * inner ℝ (v (b+2) - v (b+1)) (v (b+2) - v (b+1)))
    (h₁ : D e (v (b+1)) + f = -(D d (v (b+1)) + c))
    (h₂ : D e (v (b+2)) + f = -(D d (v (b+2)) + c))
    (h₀ : D e (v b) + f = D d (v b) + c -
      2 * ((1-r) * (D d (v (b+1)) + c) + r * (D d (v (b+2)) + c)))
    (hp : p ∈ openSegment ℝ (v (b+1)) (v (b+2))) (hp0 : D e p + f = 0) :
    D d p + c = 0 ∧ e = reflectDir (v (b+2) - v (b+1)) d := by
  constructor
  · obtain ⟨s,t,_,_,hst,rfl⟩ := hp
    rw [combR hD] at hp0 ⊢
    linear_combination s * h₁ + t * h₂ - hp0 - (c+f) * hst
  · apply mirror hD ha hr
    · simp only [diffR hD]
      linarith only [h₁,h₂]
    · simp only [diffR hD]
      linear_combination h₀ - h₁

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L183-L188 (via LTS Wiki)
omit hD in
private lemma reflect_hom (u w : Plane) (r : ℝ) :
    reflectDir u (r • w) = r • reflectDir u w := by
  simp only [reflectDir, real_inner_smul_left, smul_sub, smul_smul]
  congr 2
  ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L190-L238 (via LTS Wiki)
private lemma closed_path {v : Fin 3 → Plane} {r : Fin 3 → ℝ}
    (ha : ∀ j : Fin 3, 0 < D (v (j+2) - v (j+1)) (v j - v (j+1)))
    (hr : ∀ j : Fin 3, inner ℝ (v j - v (j+1)) (v (j+2) - v (j+1)) =
      r j * inner ℝ (v (j+2) - v (j+1)) (v (j+2) - v (j+1)))
    (k : ℕ) (hk : 0 < k) (s : ℕ → Fin 3) (d : ℕ → Plane) (c : ℕ → ℝ)
    (hs : ∀ i, s (i+k) = s i) (hd : ∀ i, d (i+k) = d i) (hc : ∀ i, c (i+k) = c i)
    (hm : ∀ i, 0 < D (d i) (v (s i+1)) + c i ∧ D (d i) (v (s i+2)) + c i < 0)
    (hu : ∀ i, let b := s (i+1)
      D (d (i+1)) (v (b+1)) + c (i+1) = -(D (d i) (v (b+1)) + c i) ∧
      D (d (i+1)) (v (b+2)) + c (i+1) = -(D (d i) (v (b+2)) + c i) ∧
      D (d (i+1)) (v b) + c (i+1) = D (d i) (v b) + c i -
        2 * ((1-r b) * (D (d i) (v (b+1)) + c i) + r b * (D (d i) (v (b+2)) + c i))) :
    orbit v k s := by
  have points (i : ℕ) : ∃ q ∈ openSegment ℝ (v (s i+1)) (v (s i+2)), D (d i) q + c i = 0 :=
    intersection hD (hm i).1 (hm i).2
  choose p hp hz using points
  let q := fun i => p (i % k)
  have red (i : ℕ) : s (i%k) = s i ∧ d (i%k) = d i ∧ c (i%k) = c i := by
    have aux (n : ℕ) : s (i%k+n*k) = s (i%k) ∧ d (i%k+n*k) = d (i%k) ∧
        c (i%k+n*k) = c (i%k) := by
      induction n with
      | zero => simp
      | succ n ih => rw [Nat.succ_mul, ← add_assoc, hs, hd, hc]; exact ih
    have he := aux (i/k)
    rw [Nat.mod_add_div' i k] at he
    exact ⟨he.1.symm, he.2.1.symm, he.2.2.symm⟩
  have hq (i : ℕ) : q i ∈ openSegment ℝ (v (s i+1)) (v (s i+2)) := by
    rw [← (red i).1]; exact hp _
  have hq0 (i : ℕ) : D (d i) (q i) + c i = 0 := by
    rw [← (red i).2.1, ← (red i).2.2]; exact hz _
  have hn (i : ℕ) : s (i+1) ≠ s i := by
    intro he
    have ht := (hu i).1
    have hp' := (hm (i+1)).1
    rw [he] at ht hp'
    linarith only [ht,hp',(hm i).1]
  have step (i : ℕ) :
      (∃ a : ℝ, 0 < a ∧ q (i+1) - q i = a • d i) ∧
      d (i+1) = reflectDir (v (s (i+1)+2) - v (s (i+1)+1)) (d i) := by
    obtain ⟨h₁,h₂,h₀⟩ := hu i
    obtain ⟨hz',he⟩ := update hD (ha _) (hr _) h₁ h₂ h₀ (hq (i+1)) (hq0 (i+1))
    exact ⟨land hD (ha _) (hn i) (hm i).1 (hm i).2 (hq i) (hq (i+1)) (hq0 i) hz',he⟩
  refine ⟨q,hk,fun i => ⟨by simp [q],hs i⟩,hq,hn,?_⟩
  intro i
  obtain ⟨⟨a,ha',he⟩,hr'⟩ := step i
  obtain ⟨b,hb,hf⟩ := (step (i+1)).1
  refine ⟨b/a, div_pos hb ha', ?_⟩
  change q (i+1+1) - q (i+1) = (b/a) • reflectDir (v (s (i+1)+2) - v (s (i+1)+1)) _
  rw [hf, he, reflect_hom, ← hr', smul_smul, div_mul_cancel₀ _ ha'.ne']

end OrientedArea

/-- Reconstruct the direction from three signed heights and close the folded orbit.
Here z is the squared length of the shorter side at the origin. -/
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L244-L289 (via LTS Wiki)
private lemma heights {x y z : ℝ} (hy : 0 < y) (hz : z = x^2 + y^2)
    (k : ℕ) (hk : 0 < k) (s : ℕ → Fin 3) (w : ℕ → Fin 3 → ℝ)
    (hs : s k = s 0) (hw : w k = w 0)
    (hm : ∀ i < k, 0 < w i (s i+1) ∧ w i (s i+2) < 0)
    (hu : ∀ i < k, let b := s (i+1)
      let a : ℝ := (![(1-x)/(1-2*x+z), 1-x/z, x] : Fin 3 → ℝ) b
      w (i+1) (b+1) = -w i (b+1) ∧ w (i+1) (b+2) = -w i (b+2) ∧
      w (i+1) b = w i b - 2 * ((1-a) * w i (b+1) + a * w i (b+2))) :
    orbit (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) k (fun i => s (i%k)) := by
  let D : Plane → Plane → ℝ := fun a b => a 0 * b 1 - a 1 * b 0
  let v : Fin 3 → Plane := ![!₂[0,0], !₂[1,0], !₂[x,y]]
  let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
  let d := fun i : ℕ => (!₂[(w i 2 - w i 0 - x * (w i 1 - w i 0)) / y,
      w i 0 - w i 1] : Plane)
  have ha (j : Fin 3) : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1)) := by
    fin_cases j <;> simp [D,v,PiLp.sub_apply] <;> linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : 0 < 1-2*x+z := by
    rw [hz]
    nlinarith [sq_nonneg (1-x), sq_pos_of_pos hy]
  have hr (j : Fin 3) : inner ℝ (v j - v (j+1)) (v (j+2) - v (j+1)) =
      r j * inner ℝ (v (j+2) - v (j+1)) (v (j+2) - v (j+1)) := by
    simp only [ip]
    fin_cases j <;> simp [v,r,PiLp.sub_apply]
    · rw [div_mul_eq_mul_div, eq_div_iff hz1.ne', hz]; ring
    · field_simp; rw [hz]; ring
  have eval (i : ℕ) (j : Fin 3) : D (d i) (v j) + w i 0 = w i j := by
    fin_cases j <;> simp [D,v,d]
    field_simp
    ring
  refine closed_path (v:=v) (r:=r) (D:=D) (fun _ _ => rfl) ha hr k hk (fun i => s (i%k))
    (fun i => d (i%k)) (fun i => w (i%k) 0) (by simp) (by simp) (by simp) ?_ ?_
  · intro i
    simp only [eval]
    exact hm _ (Nat.mod_lt i hk)
  · intro i
    dsimp only
    simp only [eval]
    have hh := hu (i%k) (Nat.mod_lt i hk)
    have he (α : Type) (f : ℕ → α) (hf : f k = f 0) : f ((i+1)%k) = f (i%k+1) := by
      rw [← Nat.mod_add_mod i k 1]
      rcases lt_or_eq_of_le (show i%k+1 ≤ k from Nat.mod_lt i hk) with h | h
      · rw [Nat.mod_eq_of_lt h]
      · rw [h,Nat.mod_self,hf]
    rw [he _ s hs, he _ w hw]
    exact hh

-- The side orders on the two boundaries also appear in @lettucrisp's reduction
-- R1.H2.R1. Here we verify their signed-height orbits directly.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/d4a7114bc76bb8b8353e464122b00282fed88759/reductions/wp-triangular-billiards-does-every-triangle-have-a-periodic-billiards-path.R1.H2.R2.lean#L293-L347 (via LTS Wiki)
private lemma right_case (x y : ℝ) (hx : 0 < x) (hx' : x ≤ 1/2)
    (hy : 0 < y) (hz : x = x^2 + y^2) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let s : Fin 6 → Fin 3 := ![2,1,0,2,0,1]
  let w : Fin 6 → Fin 3 → ℝ := ![
    ![x, x-2, -x], ![-x, 3*x-2, x], ![-3*x, 2-3*x, -x],
    ![3*x, 3*x-2, x], ![x, 2-3*x, -x], ![-x, 2-x, x]]
  have h₀ : (1-x)/(1-2*x+x) = 1 := by
    rw [div_eq_iff (by linarith : 1-2*x+x ≠ 0)]; ring
  have h₁ : 1-x/x = 0 := by rw [div_self hx.ne', sub_self]
  refine forget (heights hy hz 6 (by decide) (fun i => s (Fin.ofNat _ i)) (fun i => w (Fin.ofNat _ i)) rfl rfl ?_ ?_)
  · intro i hi
    interval_cases i
    · change 0 < x ∧ x-2 < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < 2-3*x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < 3*x ∧ 3*x-2 < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < 2-3*x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
    · change 0 < x ∧ -x < 0
      constructor <;> linarith only [hx,hx']
  · intro i hi
    interval_cases i
    · change (x = -(-x)) ∧ (-x = -(x)) ∧
        3*x-2 = x-2 - 2 * ((1-(1-x/x)) * (-x) + (1-x/x) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₁]
      ring
    · change (2-3*x = -(3*x-2)) ∧ (-x = -(x)) ∧
        -3*x = -x - 2 * ((1-((1-x)/(1-2*x+x))) * (3*x-2) + ((1-x)/(1-2*x+x)) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₀]
      ring
    · change (3*x = -(-3*x)) ∧ (3*x-2 = -(2-3*x)) ∧
        x = -x - 2 * ((1-(x)) * (-3*x) + (x) * (2-3*x))
      refine ⟨by ring, by ring, ?_⟩
      ring
    · change (2-3*x = -(3*x-2)) ∧ (-x = -(x)) ∧
        x = 3*x - 2 * ((1-((1-x)/(1-2*x+x))) * (3*x-2) + ((1-x)/(1-2*x+x)) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₀]
      ring
    · change (x = -(-x)) ∧ (-x = -(x)) ∧
        2-x = 2-3*x - 2 * ((1-(1-x/x)) * (-x) + (1-x/x) * (x))
      refine ⟨by ring, by ring, ?_⟩
      rw [h₁]
      ring
    · change (x = -(-x)) ∧ (x-2 = -(2-x)) ∧
        -x = x - 2 * ((1-(x)) * (-x) + (x) * (2-x))
      refine ⟨by ring, by ring, ?_⟩
      ring

/-- Side 1 is visited exactly once. The remaining sides alternate. -/
private def itinerary (L i : ℕ) : Fin 3 :=
  if i = 0 ∨ i = L+1 then 1 else if i%2 = 0 then 0 else 2


private noncomputable def ray (P : ℕ → ℝ) (u : ℝ) (i : ℕ) : Fin 3 → ℝ :=
  if i%2=0 then ![u-P (i+1),u,u-P i] else ![P i-u,-u,P (i+1)-u]

private lemma initial {x z u : ℝ} (L : ℕ) (hl : 1 ≤ L) (P : ℕ → ℝ)
    (hu : 0 < u) (hp : P 0 < u) (hi : ∀ i, 1 ≤ i → i ≤ L → u < P i)
    (step : ∀ i : ℕ, P (i+2) =
      2 * (if i%2 = 0 then 1-x else (1-x)/(1-2*x+z)) * P (i+1) - P i)
    (s : ℕ → Fin 3) (w : ℕ → Fin 3 → ℝ)
    (hs : ∀ i ≤ L, s i = itinerary L i)
    (hw : ∀ i ≤ L, w i = ray P u i) :
    (∀ i ≤ L, 0 < w i (s i+1) ∧ w i (s i+2) < 0) ∧
    (∀ i < L, let b := s (i+1)
      let a : ℝ := (![(1-x)/(1-2*x+z), 1-x/z, x] : Fin 3 → ℝ) b
      w (i+1) (b+1) = -w i (b+1) ∧ w (i+1) (b+2) = -w i (b+2) ∧
      w (i+1) b = w i b - 2 * ((1-a) * w i (b+1) + a * w i (b+2))) := by
  constructor
  · intro i h
    rw [hw i h,hs i h]
    by_cases h0 : i=0
    · subst i
      change 0 < u-P 0 ∧ u-P 1 < 0
      exact ⟨sub_pos.mpr hp,sub_neg.mpr (hi 1 le_rfl (by omega))⟩
    have ne : i≠L+1 := by omega
    have hi' := hi i (by omega) h
    by_cases he : i%2=0
    · rw [show itinerary L i=0 by simp [itinerary,h0,ne,he]]
      simp only [ray,if_pos he]
      exact ⟨hu,sub_neg.mpr hi'⟩
    · rw [show itinerary L i=2 by simp [itinerary,h0,ne,he]]
      simp only [ray,if_neg he]
      exact ⟨sub_pos.mpr hi',neg_lt_zero.mpr hu⟩
  · intro i h
    dsimp only
    rw [hw i h.le,hw (i+1) h,hs (i+1) h]
    have last := h.ne
    have eq := step i
    by_cases he : i%2 = 0
    · have he' : (i+1)%2 ≠ 0 := by omega
      rw [show itinerary L (i+1)=2 by simp [itinerary,last,he']]
      simp only [ray,if_pos he,if_neg he'] at eq ⊢
      change P (i+1)-u = -(u-P (i+1)) ∧ -u = -u ∧
        P (i+2)-u = u-P i - 2*((1-x)*(u-P (i+1))+x*u)
      rw [eq]
      exact ⟨by ring,rfl,by ring⟩
    · have he' : (i+1)%2 = 0 := by omega
      rw [show itinerary L (i+1)=0 by simp [itinerary,last,he']]
      simp only [ray,if_neg he,if_pos he'] at eq ⊢
      change u = -(-u) ∧ u-P (i+1) = -(P (i+1)-u) ∧
        u-P (i+2) = P i-u - 2*((1-(1-x)/(1-2*x+z))*(-u)+(1-x)/(1-2*x+z)*(P (i+1)-u))
      rw [eq]
      exact ⟨by ring,by ring,by ring⟩
private lemma fan {x y z u : ℝ} (hy : 0 < y) (hz : z = x^2+y^2)
    (L : ℕ) (hl : L%2=1) (P : ℕ → ℝ)
    (hu : 0 < u) (hp : P 0 < u) (hi : ∀ i, 1 ≤ i → i ≤ L → u < P i)
    (hf : P L = P 1) (hg : P (L+1) = P 0)
    (ha : x * P 0 = (x-z) * P 1)
    (step : ∀ i : ℕ, P (i+2) =
      2 * (if i%2 = 0 then 1-x else (1-x)/(1-2*x+z)) * P (i+1) - P i) :
    orbit (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) (L+1)
      (fun i => itinerary L (i%(L+1))) := by
  let w : ℕ → Fin 3 → ℝ := fun i =>
    if i=L+1 then ![u-P 1,u,u-P 0]
    else if i%2=0 then ![u-P (i+1),u,u-P i]
    else ![P i-u,-u,P (i+1)-u]
  have hw : w (L+1) = w 0 := by simp [w]
  have hs : itinerary L (L+1) = itinerary L 0 := by simp [itinerary]
  obtain ⟨start,run⟩ := initial L (by omega) P hu hp hi step (itinerary L) w
    (by intros; rfl) (by intro i h; simp only [w,if_neg (by omega : i≠L+1),ray])
  refine heights hy hz (L+1) (by omega) (itinerary L) w hs hw (fun i h => start i (by omega)) ?_
  intro i h
  by_cases last : i=L
  · dsimp only
    subst i
    have hwL : w L = ![P 1-u,-u,P 0-u] := by simp [w,hl,hf,hg]
    rw [hwL,hw,show itinerary L (L+1)=1 by simp [itinerary]]
    have hw0 : w 0 = ![u-P 1,u,u-P 0] := by simp [w]
    rw [hw0]
    change u-P 0 = -(P 0-u) ∧ u-P 1 = -(P 1-u) ∧
      u = -u - 2*((1-(1-x/z))*(P 0-u)+(1-x/z)*(P 1-u))
    have hz0 : 0 < z := by rw [hz]; positivity
    refine ⟨by ring,by ring,?_⟩
    field_simp
    linear_combination 2 * ha
  exact run i (by omega)

private def oddSide (L i : ℕ) : Fin 3 :=
  if i ≤ L then itinerary L i else if i = L+2 then 2 else 1

private lemma odd_fan {x y z u v A B C : ℝ} (hy : 0 < y) (hz : z = x^2+y^2)
    (L : ℕ) (hl : L%2=0) (hpos : 1 ≤ L) (P : ℕ → ℝ)
    (hu : 0 < u) (hv : 0 < v) (ha : 0 < A) (hb : 0 < B) (hc : 0 < C)
    (hp : P 0 = u-B) (hq : P 1 = u+A) (hi : ∀ i, 1 ≤ i → i ≤ L → u < P i)
    (hf : P L = u+C) (hg : P (L+1) = u-A)
    (h₁ : v = u-2*((1-(1-x/z))*(-C)+(1-x/z)*A))
    (h₂ : -B = C-2*((1-x)*(-A)+x*v))
    (h₃ : u = -v-2*((1-(1-x/z))*(-B)+(1-x/z)*A))
    (step : ∀ i : ℕ, P (i+2) =
      2 * (if i%2 = 0 then 1-x else (1-x)/(1-2*x+z)) * P (i+1) - P i) :
    orbit (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) (L+3)
      (fun i => oddSide L (i%(L+3))) := by
  let w : ℕ → Fin 3 → ℝ := fun i =>
    if i≤L then ray P u i else if i=L+1 then ![-A,v,C]
    else if i=L+2 then ![A,-v,-B] else ![-A,u,B]
  have hw0 : w 0 = ![-A,u,B] := by simp [w,ray,hp,hq]
  have hw1 : w (L+1) = ![-A,v,C] := by simp [w]
  have hw2 : w (L+2) = ![A,-v,-B] := by simp [w]
  have hw3 : w (L+3) = ![-A,u,B] := by simp [w]
  have hwL : w L = ![A,u,-C] := by simp [w,ray,hl,hf,hg]
  have hs1 : oddSide L (L+1)=1 := by simp [oddSide]
  have hs2 : oddSide L (L+2)=2 := by simp [oddSide]
  have hs3 : oddSide L (L+3)=1 := by simp [oddSide]
  obtain ⟨start,run⟩ := initial L hpos P hu (by linarith) hi step (oddSide L) w
    (by intro i h; simp [oddSide,h]) (by intro i h; simp [w,h])
  refine heights hy hz (L+3) (by omega) (oddSide L) w
    (by rw [hs3]; simp [oddSide,itinerary]) (by rw [hw0,hw3]) ?_ ?_
  · intro i h
    rcases show i≤L ∨ i=L+1 ∨ i=L+2 by omega with hi'|rfl|rfl
    · exact start i hi'
    · rw [hw1,hs1]
      exact ⟨hc,neg_lt_zero.mpr ha⟩
    · rw [hw2,hs2]
      exact ⟨ha,neg_lt_zero.mpr hv⟩
  · intro i h
    rcases show i<L ∨ i=L ∨ i=L+1 ∨ i=L+2 by omega with hi'|rfl|rfl|rfl
    · exact run i hi'
    · dsimp only
      rw [hwL,hw1,hs1]
      exact ⟨(neg_neg _).symm,rfl,h₁⟩
    · dsimp only
      rw [hw1,hw2,hs2]
      exact ⟨(neg_neg _).symm,rfl,h₂⟩
    · dsimp only
      rw [hw2,hw3,hs3]
      exact ⟨(neg_neg _).symm,rfl,h₃⟩

open Real

private lemma coords {t y : ℝ} (ht : 0 < t) (hy : 0 < y) :
    let a := Real.arctan (y/t)
    let d := √(t^2+y^2)
    d * cos a = t ∧ d * sin a = y := by
  dsimp only
  have he : √(1+(y/t)^2) = √(t^2+y^2) / t := by
    rw [show 1+(y/t)^2=(t^2+y^2)/t^2 by field_simp,
        Real.sqrt_div (by positivity),Real.sqrt_sq ht.le]
  rw [Real.cos_arctan,Real.sin_arctan,he]
  have h : 0 < √(t^2+y^2) := by positivity
  constructor <;> field_simp

private lemma angles {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hy : 0 < y)
    (ho : x^2+y^2 ≤ x) :
    let a := Real.arctan (y/x)
    let b := Real.arctan (y/(1-x))
    let d := √((1-x)^2+y^2)
    0 < d ∧ d ≤ 1 ∧ d*cos b = 1-x ∧
      x*(d*cos (a+b)) = (x-(x^2+y^2))*cos a := by
  have hx1 : 0 < 1-x := by linarith
  obtain ⟨hb,hs⟩ := coords hx1 hy
  have ha : x * sin (Real.arctan (y/x)) = y * cos (Real.arctan (y/x)) := by
    rw [Real.sin_arctan,Real.cos_arctan]
    field_simp
  have hd : 0 < √((1-x)^2+y^2) := by positivity
  have hd2 := Real.sq_sqrt (show 0 ≤ (1-x)^2+y^2 by positivity)
  refine ⟨hd,by nlinarith,hb,?_⟩
  rw [Real.cos_add]
  linear_combination x * cos (Real.arctan (y/x)) * hb -
    x * sin (Real.arctan (y/x)) * hs - y * ha

private lemma cos_rec (a b : ℝ) (i : ℕ) :
    cos (a+b-((i+2:ℕ):ℝ)*b) =
      2 * cos b * cos (a+b-((i+1:ℕ):ℝ)*b) - cos (a+b-(i:ℝ)*b) := by
  let c := a+b-((i+1:ℕ):ℝ)*b
  have h1 : a+b-((i+2:ℕ):ℝ)*b=c-b := by unfold c; push_cast; ring
  have h2 : a+b-(i:ℝ)*b=c+b := by unfold c; push_cast; ring
  rw [h1,h2,Real.cos_add c,Real.cos_sub c]
  unfold c
  ring

private lemma bounds {a b d : ℝ} {n : ℕ} (ha : 0 < a) (ha' : a < π/2)
    (hb : 0 < b) (hb' : b < π/2) (hd : 0 < d) (hd' : d ≤ 1) (hm : a = (n:ℝ)*b) :
    let P := fun i : ℕ => (if i%2=0 then d else 1) * cos (a+b-(i:ℝ)*b)
    P 0 < d*cos a ∧ 0 < d*cos a ∧
    (∀ i, 1 ≤ i → i ≤ 2*n+1 → d*cos a ≤ P i) ∧
    P (2*n+1) = P 1 ∧ P (2*n+1+1) = P 0 := by
  have hc : 0 < cos a := Real.cos_pos_of_mem_Ioo ⟨by linarith,ha'⟩
  refine ⟨?_,mul_pos hd hc,?_,?_,?_⟩
  · simp only [Nat.cast_zero,zero_mul,sub_zero,show 0%2=0 by decide,if_true]
    exact mul_lt_mul_of_pos_left (Real.cos_lt_cos_of_nonneg_of_le_pi ha.le
      (by linarith) (by linarith)) hd
  · intro i hi hl
    have low : (1:ℝ) ≤ i := by exact_mod_cast hi
    have high : (i:ℝ) ≤ 2*n+1 := by exact_mod_cast hl
    have ht : |a+b-(i:ℝ)*b| ≤ a := by
      exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right high hb.le],
        by nlinarith⟩
    have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith : a ≤ π) ht
    rw [Real.cos_abs] at h
    exact mul_le_mul (by split <;> first | exact le_rfl | exact hd') h hc.le
      (by split <;> positivity)
  · have eq : a+b-((2*n+1:ℕ):ℝ)*b= -a := by push_cast; linarith
    push_cast at eq
    simp [eq]
  · have eq : a+b-((2*n+1+1:ℕ):ℝ)*b= -(a+b) := by push_cast; linarith
    simp only [show (2*n+1+1)%2=0 by omega,show 0%2=0 by decide,if_true,eq,
      Real.cos_neg,Nat.cast_zero,zero_mul,sub_zero]

/-- If the left base angle is n times the right one, the side word is
1,2,0,2,0,...,2 with 2n+2 bounces. Since side 1 occurs just once, this
is the least period of the side sequence. The angles need not be rational
multiples of π. -/
theorem multiple {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hy : 0 < y)
    (ho : x^2+y^2 ≤ x) (n : ℕ)
    (hm : Real.arctan (y/x) = (n:ℝ) * Real.arctan (y/(1-x))) :
    ∃ s : ℕ → Fin 3,
      orbit (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) (2*n+2) s ∧
        s 0 = 1 ∧ ∀ i, 0 < i → i < 2*n+2 → s i = if i%2=0 then 0 else 2 := by
  let a := Real.arctan (y/x)
  let b := Real.arctan (y/(1-x))
  let d := √((1-x)^2+y^2)
  let P := fun i : ℕ => (if i%2=0 then d else 1) * cos (a+b-(i:ℝ)*b)
  have ha : 0 < a := Real.arctan_pos.mpr (by positivity)
  have hx1 : 0 < 1-x := by linarith
  have hb : 0 < b := Real.arctan_pos.mpr (by positivity)
  obtain ⟨hd,hd',hdc,hend⟩ := angles hx hx' hy ho
  obtain ⟨hp0,hc,hi,hf,hg⟩ := bounds ha (Real.arctan_lt_pi_div_two _)
    hb (Real.arctan_lt_pi_div_two _) hd hd' hm
  obtain ⟨u,hu,hu'⟩ := exists_between (max_lt hp0 hc)
  obtain ⟨hp,hu⟩ := max_lt_iff.mp hu
  refine ⟨fun i => itinerary (2*n+1) (i%(2*n+2)),?_,by simp [itinerary],?_⟩
  · refine fan (z:=x^2+y^2) hy rfl (2*n+1) (by omega) P hu hp
      (fun i h₁ h₂ => hu'.trans_le (hi i h₁ h₂)) hf hg ?_ ?_
    · have h0 : P 0 = d*cos (a+b) := by simp [P]
      have h1 : P 1 = cos a := by simp [P]
      rw [h0,h1]
      exact hend
    · intro i
      have hd2 : 1-2*x+(x^2+y^2) = d^2 := by
        unfold d
        rw [Real.sq_sqrt (by positivity)]
        ring
      change d*cos b = 1-x at hdc
      change 0 < d at hd
      by_cases he : i%2=0
      · simp only [P,show (i+2)%2=0 by omega,show (i+1)%2≠0 by omega,he,
          if_true,if_false,cos_rec a b i]
        rw [← hdc]
        ring
      · simp only [P,show (i+2)%2≠0 by omega,show (i+1)%2=0 by omega,he,
          if_true,if_false,cos_rec a b i]
        rw [hd2,← hdc]
        field_simp
  · intro i hi hl
    dsimp only
    rw [Nat.mod_eq_of_lt hl, itinerary, if_neg (by omega)]

private noncomputable def wave (s c t : ℝ) := s*cos t+c*sin t

private lemma wave_rec (s c t b : ℝ) :
    wave s c (t-b) = 2*cos b*wave s c t - wave s c (t+b) := by
  simp only [wave,cos_add,cos_sub,sin_add,sin_sub]
  ring

private lemma wave_le {s c T t : ℝ} (hs : 0 < s) (hc : 0 < c)
    (ht : |t| ≤ T) (hT : T < π/2) : wave s c (-T) ≤ wave s c t := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos] : T ≤ π) ht
  rw [Real.cos_abs] at h
  have h' := Real.sin_le_sin_of_le_of_le_pi_div_two
    (by linarith : -(π/2) ≤ -T) ((abs_le.mp ht).2.trans hT.le) (abs_le.mp ht).1
  simp only [wave,cos_neg]
  exact add_le_add (mul_le_mul_of_nonneg_left h hs.le) (mul_le_mul_of_nonneg_left h' hc.le)

private lemma wave_ends {d b x y : ℝ} (hdc : d*cos b=1-x) (hds : d*sin b=y) (M : ℝ) :
    let s := 2*x*y
    let c := x^2-y^2
    let z := x^2+y^2
    d * wave s c (M+b) = s*cos M - ((z*x-c)*sin M+z*y*cos M) ∧
    d * wave s c (-(M-b)) = s*cos M + ((z*x-c)*sin M-z*y*cos M) := by
  dsimp only
  constructor
  · simp only [wave,cos_add,sin_add]
    linear_combination (2*x*y*cos M+(x^2-y^2)*sin M)*hdc +
      ((x^2-y^2)*cos M-2*x*y*sin M)*hds
  · simp only [wave,cos_neg,sin_neg,cos_sub,sin_sub]
    linear_combination (2*x*y*cos M-(x^2-y^2)*sin M)*hdc +
      ((x^2-y^2)*cos M+2*x*y*sin M)*hds

private lemma odd_rec {x y d b : ℝ} (hd : 0 < d)
    (hd2 : 1-2*x+(x^2+y^2) = d^2) (hdc : d*cos b=1-x) (s c M : ℝ) :
    let P := fun i : ℕ => (if i%2=0 then d else 1) * wave s c (M+b-(i:ℝ)*b)
    ∀ i : ℕ, P (i+2) =
      2 * (if i%2 = 0 then 1-x else (1-x)/(1-2*x+(x^2+y^2))) * P (i+1) - P i := by
  intro P i
  let t := M+b-((i+1:ℕ):ℝ)*b
  have h1 : M+b-((i+2:ℕ):ℝ)*b=t-b := by unfold t; push_cast; ring
  have h2 : M+b-(i:ℝ)*b=t+b := by unfold t; push_cast; ring
  by_cases he : i%2=0
  · simp only [P,show (i+2)%2=0 by omega,show (i+1)%2≠0 by omega,he,
      if_true,if_false,h1,h2,wave_rec s c t b]
    rw [← hdc]
    unfold t
    ring
  · simp only [P,show (i+2)%2≠0 by omega,show (i+1)%2=0 by omega,he,
      if_true,if_false,h1,h2,wave_rec s c t b]
    rw [hd2,← hdc]
    unfold t
    field_simp

/-- A family with two visits to side 1, for an open set at each m for
which the strict tests are feasible. -/
theorem odd_orbit {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hy : 0 < y)
    (hyx : y < x) (m : ℕ) (hm : 1 ≤ m)
    (ht : (m:ℝ)*Real.arctan (y/(1-x)) < π/2)
    (test : ((x^2+y^2)*x-(x^2-y^2))*sin ((m:ℝ)*Real.arctan (y/(1-x))) >
      (x^2+y^2)*y*cos ((m:ℝ)*Real.arctan (y/(1-x)))) :
    orbit (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) (2*m+3)
      (fun i => oddSide (2*m) (i%(2*m+3))) := by
  let b := Real.arctan (y/(1-x))
  let M := (m:ℝ)*b
  let d := √((1-x)^2+y^2)
  let s := 2*x*y
  let c := x^2-y^2
  let z := x^2+y^2
  let P := fun i : ℕ => (if i%2=0 then d else 1) * wave s c (M+b-(i:ℝ)*b)
  let u := s*cos M
  let v := (z-c)*sin M
  let A := c*sin M
  let B := (z*x-c)*sin M + z*y*cos M
  let C := (z*x-c)*sin M - z*y*cos M
  have hx1 : 0 < 1-x := by linarith
  have hb : 0 < b := Real.arctan_pos.mpr (by positivity)
  have hM : 0 < M := by unfold M; positivity
  change M < π/2 at ht
  have hcos : 0 < cos M := Real.cos_pos_of_mem_Ioo ⟨by linarith,ht⟩
  have hsin : 0 < sin M := Real.sin_pos_of_pos_of_lt_pi hM (by linarith)
  have hz : 0 < z := by unfold z; positivity
  have hc : 0 < c := by unfold c; nlinarith
  have hs : 0 < s := by unfold s; positivity
  have hu : 0 < u := mul_pos hs hcos
  have hv : 0 < v := mul_pos (by unfold z c; nlinarith) hsin
  have hA : 0 < A := mul_pos hc hsin
  have hC : 0 < C := sub_pos.mpr test
  have hB : 0 < B := by unfold B; unfold C at hC; linarith [mul_pos (mul_pos hz hy) hcos]
  have hd : 0 < d := by unfold d; positivity
  have hd2 : 1-2*x+(x^2+y^2) = d^2 := by
    unfold d
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hd' : d ≤ 1 := by nlinarith
  obtain ⟨hdc,hds⟩ := coords hx1 hy
  change d*cos b=1-x at hdc
  change d*sin b=y at hds
  obtain ⟨hp0,hpL⟩ := wave_ends hdc hds M
  have h1 : P 1 = u+A := by simp [P,u,A,wave]
  have he : M+b-((2*m:ℕ):ℝ)*b= -(M-b) := by unfold M; push_cast; ring
  have he' : M+b-((2*m+1:ℕ):ℝ)*b= -M := by unfold M; push_cast; ring
  refine odd_fan (z:=z) hy rfl (2*m) (by omega) (by omega) P hu hv hA hB hC
    ?_ h1 ?_ ?_ ?_ ?_ ?_ ?_ (odd_rec hd hd2 hdc s c M)
  · simpa only [P,Nat.cast_zero,zero_mul,sub_zero,show 0%2=0 by decide,if_true] using hp0
  · intro i hi hl
    by_cases h : i=1
    · rw [h,h1]
      linarith
    have low : (2:ℝ) ≤ i := by exact_mod_cast (show 2 ≤ i by omega)
    have high : (i:ℝ) ≤ 2*m := by exact_mod_cast hl
    have hab : |M+b-(i:ℝ)*b| ≤ M-b := by
      unfold M
      exact abs_le.mpr ⟨by nlinarith [mul_le_mul_of_nonneg_right high hb.le],by nlinarith⟩
    have hle := wave_le hs hc hab (by linarith)
    have hleft : u < d * wave s c (-(M-b)) := by
      change d * wave s c (-(M-b)) = u+C at hpL
      linarith
    have hmid := lt_of_lt_of_le hleft (mul_le_mul_of_nonneg_left hle hd.le)
    by_cases h' : i%2=0
    · simpa only [P,if_pos h'] using hmid
    · simp only [P,if_neg h',one_mul]
      exact hmid.trans_le (mul_le_of_le_one_left
        (le_of_lt (pos_of_mul_pos_right (hu.trans hmid) hd.le)) hd')
  · simp only [P,show (2*m)%2=0 by omega,if_true,he]
    exact hpL
  · simp only [P,show (2*m+1)%2≠0 by omega,if_false,he',wave,cos_neg,sin_neg,u,A]
    ring
  · unfold u v C A s
    field_simp
    unfold z c
    ring
  · unfold B C A v
    ring
  · unfold u v B A s
    field_simp
    unfold z c
    ring

private lemma last_multiple {b : ℝ} (hb : 0 < b) (hb' : b < π/2) :
    ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ)*b < π/2 ∧ π/2 ≤ (m:ℝ)*b+b := by
  obtain ⟨n,hn⟩ := exists_nat_gt (π/2/b)
  have ex : ∃ k : ℕ, π/2 ≤ (k:ℝ)*b := ⟨n,((div_lt_iff₀ hb).mp hn).le⟩
  have h := Nat.find_spec ex
  have h1 : 1 < Nat.find ex := by
    by_contra! hle
    have le : ((Nat.find ex):ℝ) ≤ 1 := by exact_mod_cast hle
    nlinarith
  obtain ⟨m,hm⟩ := Nat.exists_eq_succ_of_ne_zero (show Nat.find ex ≠ 0 by omega)
  refine ⟨m,by omega,lt_of_not_ge (Nat.find_min ex (by omega : m < Nat.find ex)),?_⟩
  rw [hm,Nat.cast_succ,add_mul,one_mul] at h
  exact h

/-- A single polynomial test covers a whole region with no positive lower
bound on the smaller base angle. The period is chosen, not bounded. -/
theorem cusp {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/2) (hy : 0 < y)
    (hyx : y < x) (h : 2*x^2*(1-x) < (x^2+y^2) - (x^2+y^2)^2) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let b := Real.arctan (y/(1-x))
  have hx1 : 0 < 1-x := by linarith
  have hb : 0 < b := Real.arctan_pos.mpr (by positivity)
  have hb' : b < π/2 := Real.arctan_lt_pi_div_two _
  obtain ⟨m,hm,ht,ht'⟩ := last_multiple hb hb'
  refine forget (odd_orbit hx hx' hy hyx m hm ht ?_)
  let M := (m:ℝ)*b
  let d := √((1-x)^2+y^2)
  have hd : 0 < d := by unfold d; positivity
  have hM : 0 < M := by unfold M; positivity
  change M < π/2 at ht
  change π/2 ≤ M+b at ht'
  have hsin := Real.sin_pos_of_pos_of_lt_pi hM (by linarith)
  have nc := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (by linarith : M+b ≤ π) ht'
  rw [Real.cos_pi_div_two,Real.cos_add] at nc
  obtain ⟨hdc,hds⟩ := coords hx1 hy
  change d*cos b=1-x at hdc
  change d*sin b=y at hds
  have est : (1-x)*cos M ≤ y*sin M := by
    rw [← hdc,← hds]
    linear_combination d * nc
  have hh : (x^2+y^2)*y^2 < ((x^2+y^2)*x-(x^2-y^2))*(1-x) := by
    linarith
  change ((x^2+y^2)*x-(x^2-y^2))*sin M > (x^2+y^2)*y*cos M
  apply lt_of_mul_lt_mul_left _ hx1.le
  linarith only [mul_lt_mul_of_pos_right hh hsin,
    mul_le_mul_of_nonneg_left est (show 0 ≤ (x^2+y^2)*y by positivity)]

/-- In particular, a parabolic band of width x²/2 reaches x=0. -/
theorem thin_band {x y : ℝ} (hx : 0 < x) (hx' : x ≤ 1/4)
    (hy : x-x^2/2 ≤ y) (hyx : y < x) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  have ht : 0 < x-x^2/2 := by nlinarith
  have hyy := ht.trans_le hy
  refine cusp hx (by linarith) hyy hyx ?_
  have h1 : (x-x^2/2)^2 ≤ y^2 := by nlinarith
  have h2 : (x^2+y^2)^2 < (2*x^2)^2 := by
    exact pow_lt_pow_left₀ (by nlinarith) (by positivity) (by decide)
  have h3 := mul_le_mul_of_nonneg_right hx' (show 0 ≤ x^3 by positivity)
  linarith [show 0 < x^3 by positivity]

theorem odd_minimal (m : ℕ) (hm : 1 ≤ m) (k : ℕ) (hk : 0 < k)
    (h : ∀ i : ℕ, oddSide (2*m) ((i+k)%(2*m+3)) = oddSide (2*m) (i%(2*m+3))) :
    2*m+3 ≤ k := by
  by_contra! hlt
  have h0 := h 0
  rw [zero_add,Nat.mod_eq_of_lt hlt, Nat.zero_mod] at h0
  have he : k = 2*m+1 := by
    by_contra hne
    simp [oddSide,itinerary,show k≠0 by omega,hne] at h0
    split_ifs at h0 <;> first | contradiction | omega
  subst k
  have h1 := h (2*m+1)
  have eq : (2*m+1+(2*m+1))%(2*m+3) = 2*m-1 := by
    rw [show 2*m+1+(2*m+1) = 2*m-1+(2*m+3) by omega,Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  rw [eq,Nat.mod_eq_of_lt (by omega : 2*m+1<2*m+3)] at h1
  simp [oddSide,itinerary,show 2*m-1 ≤ 2*m by omega,show 2*m-1≠0 by omega,
    show 2*m-1≠2*m+1 by omega,show (2*m-1)%2≠0 by omega] at h1

section Dynamics

private noncomputable def pick (w : Fin 3 → ℝ) : Fin 3 :=
  if w 1 < 0 ∧ 0 < w 2 then 0 else if w 2 < 0 ∧ 0 < w 0 then 1 else 2

private noncomputable def bounce (r w : Fin 3 → ℝ) : Fin 3 → ℝ :=
  let b := pick w
  if w (b+1) < 0 ∧ 0 < w (b+2) then
    fun j => if j=b then w b - 2*((1-r b)*w (b+1) + r b*w (b+2)) else -w j
  else 0

private lemma certified {x y : ℝ} (hy : 0 < y)
    (w : Fin 3 → ℝ) (hw : w ≠ 0) (k : ℕ) (hk : 0 < k)
    (hc : (bounce ![(1-x)/(1-2*x+(x^2+y^2)), 1-x/(x^2+y^2), x])^[k] w = w) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) := by
  let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+(x^2+y^2)), 1-x/(x^2+y^2), x]
  let W := fun i : ℕ => (bounce r)^[i] w
  let s := fun i : ℕ => pick (W i)
  have he : W k = W 0 := hc
  have hs : s k=s 0 := congrArg pick he
  have step (i : ℕ) : W (i+1) = bounce r (W i) := Function.iterate_succ_apply' _ _ _
  have nz (i : ℕ) (hi : i ≤ k) : W i ≠ 0 := by
    intro hz
    have hz' (j : ℕ) : W (i+j)=0 := by
      induction j with
      | zero => exact hz
      | succ j ih =>
        rw [← Nat.add_assoc,step,ih]
        simp [bounce]
    apply hw
    change W 0 = 0
    rw [← he, ← Nat.add_sub_of_le hi]
    exact hz' _
  have good (i : ℕ) (hi : i < k) : W i (s i+1) < 0 ∧ 0 < W i (s i+2) := by
    by_contra hn
    apply nz (i+1) hi
    rw [step]
    simp only [s] at hn
    simp only [bounce,if_neg hn]
  refine forget (heights (x:=x) hy rfl k hk s (fun i => W (i+1)) hs ?_ ?_ ?_)
  · rw [step,step,he]
  · intro i hi
    have g := good i hi
    change 0 < W (i+1) (s i+1) ∧ W (i+1) (s i+2) < 0
    have h1 : s i + 1 ≠ s i := by omega
    have h2 : s i + 2 ≠ s i := by omega
    rw [step]
    change 0 < bounce r (W i) (s i+1) ∧ bounce r (W i) (s i+2) < 0
    have eq : pick (W i) = s i := rfl
    simp only [bounce,eq,if_pos g,if_neg h1,if_neg h2]
    exact ⟨neg_pos.mpr g.1,neg_lt_zero.mpr g.2⟩
  · intro i hi
    dsimp only
    have good' : W (i+1) (s (i+1)+1) < 0 ∧ 0 < W (i+1) (s (i+1)+2) := by
      rcases lt_or_eq_of_le (show i+1 ≤ k by omega) with lt|eq
      · exact good (i+1) lt
      · rw [eq,hs,he]; exact good 0 hk
    have h1 : s (i+1) + 1 ≠ s (i+1) := by omega
    have h2 : s (i+1) + 2 ≠ s (i+1) := by omega
    have eq : pick (W (i+1)) = s (i+1) := rfl
    rw [step (i+1)]
    simp only [bounce,eq,if_pos good',if_neg h1,if_neg h2,if_true,and_self,r]

private lemma choose_side {w : Fin 3 → ℝ} (b : Fin 3)
    (h : w (b+1)<0 ∧ 0<w (b+2)) : pick w = b := by
  fin_cases b
  · change w 1 < 0 ∧ 0 < w 2 at h
    simp [pick,h]
  · change w 2 < 0 ∧ 0 < w 0 at h
    simp [pick,h,not_lt_of_ge h.1.le]
  · change w 0 < 0 ∧ 0 < w 1 at h
    simp [pick,not_lt_of_ge h.2.le,not_lt_of_ge h.1.le]

private noncomputable def unitDir (d : Plane) := ‖d‖⁻¹ • d

private lemma unit_reflect {u d : Plane} (hu : u ≠ 0) {t : ℝ} (ht : 0 < t) :
    unitDir (t • reflectDir u d) = reflectDir u (unitDir d) := by
  have hn : ‖reflectDir u d‖ = ‖d‖ := by
    have hu' := (real_inner_self_pos.mpr hu).ne'
    rw [norm_eq_sqrt_real_inner,norm_eq_sqrt_real_inner]
    congr 1
    simp only [reflectDir,inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right]
    rw [real_inner_comm u d]
    field_simp
    ring
  rw [unitDir,unitDir,reflect_hom,norm_smul,hn,Real.norm_of_nonneg ht.le,smul_smul]
  congr 1
  field_simp

section
variable {D : Plane → Plane → ℝ}
  (hD : ∀ u v, D u v = u 0 * v 1 - u 1 * v 0)
include hD

private lemma incident {a b p q : Plane}
    (hp : p ∈ openSegment ℝ a b)
    (hq : 0 < D (b-a) (q-a)) :
    let d := unitDir (p-q)
    D d a - D d p < 0 ∧ 0 < D d b - D d p := by
  obtain ⟨s,t,hs,ht,hst,eq⟩ := hp
  have hp0 : D (b-a) (p-a) = 0 := by
    have hh : D (b-a) b = D (b-a) a := by
      apply sub_eq_zero.mp
      rw [← diffR hD,hD]; ring
    rw [← eq,diffR hD,combR hD,hh]
    linear_combination D (b-a) a * hst
  have raw : 0 < D (p-q) (b-a) := by
    rw [skew hD,diffR hD]
    rw [diffR hD] at hp0 hq
    linarith
  have nz : p-q ≠ 0 := by
    intro he
    rw [he,hD] at raw
    simp at raw
  let d := unitDir (p-q)
  have f : 0 < D d (b-a) := by
    have hd : 0 < ‖p-q‖ := norm_pos_iff.mpr nz
    simp only [d,unitDir,hD,PiLp.smul_apply,smul_eq_mul] at *
    nlinarith only [mul_pos (inv_pos.mpr hd) raw]
  rw [diffR hD] at f
  change D d a - D d p < 0 ∧ 0 < D d b - D d p
  have ff : D d p = s*D d a + t*D d b := by rw [← eq,combR hD]
  constructor
  · nlinarith only [mul_pos ht f,congrArg (· * D d a) hst,ff]
  · nlinarith only [mul_pos hs f,congrArg (· * D d b) hst,ff]

private lemma cross_reflect {u a : Plane} {r : ℝ}
    (hu : u ≠ 0) (hr : inner ℝ a u = r * inner ℝ u u) (d : Plane) :
    D (reflectDir u d) a = D d a - 2*r*D d u := by
  have h := cross_dot hD d u a
  rw [hr] at h
  have hu' := (real_inner_self_pos.mpr hu).ne'
  rw [reflectDir,diffL hD]
  have hs (c : ℝ) : D (c • u) a = c*D u a := by
    simp only [hD,PiLp.smul_apply,smul_eq_mul]
    ring
  rw [hs]
  field_simp
  linear_combination 2 * h

private lemma reflect_map {v : Fin 3 → Plane} {p d : Plane} {b : Fin 3} {r : Fin 3 → ℝ}
    (hu : v (b+2)-v (b+1) ≠ 0)
    (hr : inner ℝ (v b-v (b+1)) (v (b+2)-v (b+1)) =
      r b * inner ℝ (v (b+2)-v (b+1)) (v (b+2)-v (b+1)))
    (hp : p ∈ openSegment ℝ (v (b+1)) (v (b+2)))
    (hi : D d (v (b+1))-D d p < 0 ∧ 0 < D d (v (b+2))-D d p) :
    let e := reflectDir (v (b+2)-v (b+1)) d
    bounce r (fun j => D d (v j) - D d p) = (fun j => D e (v j) - D e p) := by
  intro e
  have he : D e (v (b+2)-v (b+1)) = - D d (v (b+2)-v (b+1)) := by
    unfold e
    rw [cross_reflect hD (r:=1) hu (by simp)]
    ring
  have hf : D e (v b-v (b+1)) = D d (v b-v (b+1)) -
      2*r b*D d (v (b+2)-v (b+1)) := cross_reflect hD hu hr d
  simp only [diffR hD] at he hf
  have ha : D e (v (b+1)) - D e p = -(D d (v (b+1)) - D d p) := by
    obtain ⟨s,t,_,_,hst,rfl⟩ := hp
    rw [combR hD,combR hD]
    linear_combination -t * he - (D d (v (b+1)) + D e (v (b+1))) * hst
  have pickb := choose_side (w:=fun j => D d (v j) - D d p) b hi
  simp only [bounce,pickb,if_pos hi]
  funext j
  rcases (show j=b ∨ j=b+1 ∨ j=b+2 from
    (by clear * - j b; revert j b; decide)) with rfl|rfl|rfl
  · rw [if_pos rfl]
    linear_combination -hf - ha
  · rw [if_neg (show b+1 ≠ b by omega)]
    exact ha.symm
  · rw [if_neg (show b+2 ≠ b by omega)]
    linarith only [he,ha]

private lemma forward_map {v : Fin 3 → Plane} {r : Fin 3 → ℝ}
    (ha : ∀ j : Fin 3, 0 < D (v (j+2)-v (j+1)) (v j-v (j+1)))
    (hr : ∀ j : Fin 3, inner ℝ (v j-v (j+1)) (v (j+2)-v (j+1)) =
      r j * inner ℝ (v (j+2)-v (j+1)) (v (j+2)-v (j+1)))
    (h : HasPeriodicBilliardPath v) :
    ∃ (w : Fin 3 → ℝ) (k : ℕ), w ≠ 0 ∧ 0 < k ∧ (bounce r)^[k] w = w := by
  obtain ⟨k,q,s,hk,hper,hseg,hne,hstep⟩ := h
  let d := fun i : ℕ => unitDir (q (i+1)-q i)
  let W := fun (i : ℕ) (j : Fin 3) => D (d i) (v j) - D (d i) (q (i+1))
  have hi (i : ℕ) : W i (s (i+1)+1) < 0 ∧ 0 < W i (s (i+1)+2) :=
    incident hD (hseg (i+1)) (other_side hD (ha _) (hne i).symm (hseg i))
  have hs (i : ℕ) : bounce r (W i) = W (i+1) := by
    let j := s (i+1)
    have hu : v (j+2)-v (j+1) ≠ 0 := by
      intro hz
      have hh := ha j
      rw [hz,hD] at hh
      simp at hh
    have eq : d (i+1) = reflectDir (v (j+2)-v (j+1)) (d i) := by
      obtain ⟨t,ht,he⟩ := hstep i
      unfold d
      rw [he]
      exact unit_reflect hu ht
    have line : D (d (i+1)) (q (i+1+1)) = D (d (i+1)) (q (i+1)) := by
      apply sub_eq_zero.mp
      rw [← diffR hD]
      unfold d unitDir
      rw [hD]
      simp only [PiLp.smul_apply,smul_eq_mul]
      ring
    have hh := reflect_map hD (d:=d i) (p:=q (i+1)) hu (hr j) (hseg (i+1)) (hi i)
    unfold W
    rw [line,eq]
    exact hh
  refine ⟨W 0,k,?_,hk,?_⟩
  · intro h
    have hh := (hi 0).1
    rw [h] at hh
    simp at hh
  · have iter (i : ℕ) : (bounce r)^[i] (W 0) = W i := by
      induction i with
      | zero => rfl
      | succ i ih => rw [Function.iterate_succ_apply',ih,hs]
    rw [iter]
    have he (i : ℕ) : q (k+i) = q i := by rw [add_comm]; exact (hper i).1
    have he0 : q k = q 0 := by simpa using he 0
    simp only [W,d,he,he0,zero_add]

end

/-- Two-way characterization using a single map on triples of real numbers.
The zero branch discards any triple without an admissible next crossing. -/
theorem dynamics {x y : ℝ} (hy : 0 < y) :
    HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane) ↔
      ∃ (w : Fin 3 → ℝ) (k : ℕ), w ≠ 0 ∧ 0 < k ∧
        (bounce ![(1-x)/(1-2*x+(x^2+y^2)), 1-x/(x^2+y^2), x])^[k] w = w := by
  refine ⟨fun h => ?_,fun ⟨w,k,hw,hk,hc⟩ => certified hy w hw k hk hc⟩
  let z := x^2+y^2
  have hz : z=x^2+y^2 := rfl
  let D : Plane → Plane → ℝ := fun a b => a 0 * b 1 - a 1 * b 0
  let v : Fin 3 → Plane := ![!₂[0,0], !₂[1,0], !₂[x,y]]
  let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
  have ha (j : Fin 3) : 0 < D (v (j+2) - v (j+1)) (v j - v (j+1)) := by
    fin_cases j <;> simp [D,v,PiLp.sub_apply] <;> linarith
  have hz0 : 0 < z := by rw [hz]; positivity
  have hz1 : 0 < 1-2*x+z := by
    rw [hz]
    nlinarith [sq_nonneg (1-x), sq_pos_of_pos hy]
  have hr (j : Fin 3) : inner ℝ (v j - v (j+1)) (v (j+2) - v (j+1)) =
      r j * inner ℝ (v (j+2) - v (j+1)) (v (j+2) - v (j+1)) := by
    simp only [ip]
    fin_cases j <;> simp [v,r,PiLp.sub_apply]
    · rw [div_mul_eq_mul_div, eq_div_iff hz1.ne', hz]; ring
    · field_simp; rw [hz]; ring
  exact forward_map (D:=D) (fun _ _ => rfl) ha hr h
end Dynamics

/-- Both base angles below 45 degrees. The even resonances and the whole
odd family have been removed. Only a periodic vector is needed. -/
def H1 : Prop :=
  ∀ x y : ℝ, 0 < x → x < 1/2 → 0 < y → y < x →
    x^2+y^2-(x^2+y^2)^2 ≤ 2*x^2*(1-x) →
    (∀ n : ℕ, Real.arctan (y/x) ≠ (n:ℝ) * Real.arctan (y/(1-x))) →
    (∀ m : ℕ, 1 ≤ m → (m:ℝ)*Real.arctan (y/(1-x)) < Real.pi/2 →
      ((x^2+y^2)*x-(x^2-y^2))*Real.sin ((m:ℝ)*Real.arctan (y/(1-x))) ≤
        (x^2+y^2)*y*Real.cos ((m:ℝ)*Real.arctan (y/(1-x)))) →
    let z := x^2+y^2
    let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
    let T := fun w : Fin 3 → ℝ =>
      let b : Fin 3 := if w 1 < 0 ∧ 0 < w 2 then 0 else if w 2 < 0 ∧ 0 < w 0 then 1 else 2
      if w (b+1) < 0 ∧ 0 < w (b+2) then
        fun j => if j=b then w b - 2*((1-r b)*w (b+1)+r b*w (b+2)) else -w j
      else (0 : Fin 3 → ℝ)
    ∃ (w : Fin 3 → ℝ) (k : ℕ), w ≠ 0 ∧ 0 < k ∧ T^[k] w = w

/-- The larger base angle is at least 45 degrees. -/
def H2 : Prop :=
  ∀ x y : ℝ, 0 < x → x < 1/2 → x ≤ y → x^2+y^2 < x →
    (∀ n : ℕ, Real.arctan (y/x) ≠ (n:ℝ) * Real.arctan (y/(1-x))) →
    let z := x^2+y^2
    let r : Fin 3 → ℝ := ![(1-x)/(1-2*x+z), 1-x/z, x]
    let T := fun w : Fin 3 → ℝ =>
      let b : Fin 3 := if w 1 < 0 ∧ 0 < w 2 then 0 else if w 2 < 0 ∧ 0 < w 0 then 1 else 2
      if w (b+1) < 0 ∧ 0 < w (b+2) then
        fun j => if j=b then w b - 2*((1-r b)*w (b+1)+r b*w (b+2)) else -w j
      else (0 : Fin 3 → ℝ)
    ∃ (w : Fin 3 → ℝ) (k : ℕ), w ≠ 0 ∧ 0 < k ∧ T^[k] w = w

theorem main : H1 → H2 →
    OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1.H2 := by
  intro small large x y hx hx' hy ho
  change HasPeriodicBilliardPath (![!₂[0,0], !₂[1,0], !₂[x,y]] : Fin 3 → Plane)
  rcases ho.eq_or_lt with he|hl
  · exact right_case x y hx hx' hy he.symm
  by_cases res : ∃ n : ℕ, Real.arctan (y/x) = (n:ℝ) * Real.arctan (y/(1-x))
  · obtain ⟨n,hn⟩ := res
    obtain ⟨s,h,_,_⟩ := multiple hx hx' hy hl.le n hn
    exact forget h
  push Not at res
  have hh : x < 1/2 := by
    refine lt_of_le_of_ne hx' (fun he => res 1 ?_)
    rw [show 1-x=x by linarith]
    simp
  by_cases hyx : y < x
  · by_cases inside : 2*x^2*(1-x) < (x^2+y^2)-(x^2+y^2)^2
    · exact cusp hx hx' hy hyx inside
    by_cases ok : ∃ m : ℕ, 1 ≤ m ∧ (m:ℝ)*Real.arctan (y/(1-x)) < Real.pi/2 ∧
        ((x^2+y^2)*x-(x^2-y^2))*Real.sin ((m:ℝ)*Real.arctan (y/(1-x))) >
          (x^2+y^2)*y*Real.cos ((m:ℝ)*Real.arctan (y/(1-x)))
    · obtain ⟨m,hm,ht,hc⟩ := ok
      exact forget (odd_orbit hx hx' hy hyx m hm ht hc)
    push Not at ok
    exact (dynamics hy).mpr (small x y hx hh hy hyx (le_of_not_gt inside) res ok)
  · exact (dynamics hy).mpr (large x y hx hh (le_of_not_gt hyx) hl res)

end OMA.R_wp_triangular_billiards_does_every_triangle_have_a_periodic_billiards_path_R1_H2_R3
