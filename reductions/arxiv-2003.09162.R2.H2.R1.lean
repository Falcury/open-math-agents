import OMAReductions.R_arxiv_2003_09162_R2

/-!
Credit: @Falcury. Li et al., arXiv:2003.09162, Conjecture 1.3, large orders.
See also Jafari, arXiv:2610.07034v4, Section 10 and Appendix B.

H1 is induced sparsity for reduced graphs (Theorems 14, 25 and Lemma 15,
with the elementary small-set bounds). H2 is the uniform approximation
step of Lemma 17 for zero prescribed boundary, retaining the actual error
4/m rather than assuming it is at most 2/m. We prove cut rounding and lifting directly:
Hall matches edges to outgoing slots for η and η/3 separately; the signed
orientations f and g give an integer 3-flow (f - 3g)/2.

The new issue is H3. The extremal cuts A,B trap every positive violation.
Moving six units between ANY s in A and t outside B must be blocked by a
reverse cut C. A direct edge forces four tight corners and exact slack four.
The transfer here proves the entire obstruction certificate, not that
the remaining configuration is impossible.
-/

namespace OMA.R_arxiv_2003_09162_R2_H2_R1

open Finset OMA.S_arxiv_2003_09162

variable {n m : ℕ}

private theorem cap {m c z : ℤ} (hm : 0 < m) (hc : c ≤ m)
    (hu : m * z ≤ 4 * c) (hp : z % 2 = 0)
    (he : c = m → z ≤ 0) : z ≤ 2 ∧ (0 < z → z = 2 ∧ m ≤ 2*c) := by
  have hz : z ≤ 2 := by
    rcases hc.eq_or_lt with h|h
    · exact (he h).trans (by decide)
    · have hlt : m * z < m * 4 := by linarith
      have := lt_of_mul_lt_mul_left hlt hm.le
      omega
  refine ⟨hz, fun h => ?_⟩
  have heq : z = 2 := by omega
  subst z
  exact ⟨rfl, by omega⟩

private theorem cores (D : Finset (Fin n) → ℤ)
    (h : ∀ X Y, D X + D Y ≤ D (X ∩ Y) + D (X ∪ Y))
    (top : ∀ X, D X ≤ 2) (pos : ∃ X, D X = 2) :
    ∃ A B, D A = 2 ∧ D B = 2 ∧ ∀ X, D X = 2 → A ⊆ X ∧ X ⊆ B := by
  let F := univ.filter (fun X => D X = 2)
  have mem : ∀ X, X ∈ F ↔ D X = 2 := fun X => by simp [F]
  obtain ⟨K,hK⟩ := pos
  have ne : F.Nonempty := ⟨K,(mem K).mpr hK⟩
  obtain ⟨A,hA,hmin⟩ := exists_min_image F card ne
  obtain ⟨B,hB,hmax⟩ := exists_max_image F card ne
  have a := (mem A).mp hA
  have b := (mem B).mp hB
  refine ⟨A,B,a,b,fun X hx => ?_⟩
  have ai : D (A ∩ X) = 2 := by have := h A X; have := top (A ∪ X); have := top (A ∩ X); omega
  have bu : D (B ∪ X) = 2 := by have := h B X; have := top (B ∩ X); have := top (B ∪ X); omega
  have l : A ∩ X = A := eq_of_subset_of_card_le inter_subset_left (hmin _ ((mem _).mpr ai))
  have r : B = B ∪ X := eq_of_subset_of_card_le subset_union_left (hmax _ ((mem _).mpr bu))
  exact ⟨l ▸ (inter_subset_right : A ∩ X ⊆ X), r.symm ▸ (subset_union_right : X ⊆ B ∪ X)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/97a63876bfaad838e18464decfff566627572f88/proofs/mo-332554.lean#L291-L303 (via LTS Wiki)
-- Adapted edgewise submodularity to oriented endpoints and retained
-- the two units of strictness contributed by a specified edge.
private theorem crossing (tail head : Fin m → Fin n) (η : Fin n → ℤ)
    (X Y : Finset (Fin n)) :
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    let D := fun S => (∑ v ∈ S, η v) - c S
    D X + D Y ≤ D (X ∩ Y) + D (X ∪ Y) ∧
    (∀ e, ((tail e ∈ X ∧ tail e ∉ Y ∧ head e ∈ Y ∧ head e ∉ X) ∨
           (head e ∈ X ∧ head e ∉ Y ∧ tail e ∈ Y ∧ tail e ∉ X)) →
      D X + D Y + 2 ≤ D (X ∩ Y) + D (X ∪ Y)) := by
  intro c D
  let w := fun (e : Fin m) (S : Finset (Fin n)) =>
    if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
  let d := fun e => w e X + w e Y - (w e (X ∩ Y) + w e (X ∪ Y))
  have ge (e : Fin m) : 0 ≤ d e := by
    by_cases a : tail e ∈ X <;> by_cases b : tail e ∈ Y <;>
      by_cases g : head e ∈ X <;> by_cases h : head e ∈ Y <;>
        simp [d, w, a, b, g, h]
  have eq : D (X ∩ Y) + D (X ∪ Y) - (D X + D Y) = ∑ e, d e := by
    simp only [D, c, d, w, sum_sub_distrib, sum_add_distrib]
    have hu : (∑ v ∈ X ∪ Y, η v) + (∑ v ∈ X ∩ Y, η v) =
        (∑ v ∈ X, η v) + ∑ v ∈ Y, η v := sum_union_inter
    linarith only [hu]
  constructor
  · have := sum_nonneg (s := univ) (fun e _ => ge e)
    omega
  · intro e he
    have low := single_le_sum (f := d) (fun i _ => ge i) (mem_univ e)
    have de : d e = 2 := by
      rcases he with ⟨a,b,g,h⟩|⟨a,b,g,h⟩ <;> simp [d, w, a, b, g, h]
    omega

private theorem internal (tail head : Fin m → Fin n) (η : Fin n → ℤ) (X : Finset (Fin n)) :
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    (∀ v, η v ≤ c {v}) → c X < ∑ v ∈ X, η v →
      ∃ e, tail e ∈ X ∧ head e ∈ X := by
  intro c hs hx
  by_contra! h
  apply hx.not_ge
  refine (sum_le_sum (fun v _ => hs v)).trans ?_
  unfold c
  rw [sum_comm]
  apply sum_le_sum
  intro e _
  refine (sum_le_sum (g := fun v => (if tail e = v then (1:ℤ) else 0) +
      (if head e = v then (1:ℤ) else 0)) ?_).trans ?_
  · intro v _
    by_cases a : tail e = v <;> by_cases b : head e = v <;> simp only [mem_singleton, a, b] <;> norm_num
  · rw [sum_add_distrib]
    by_cases a : tail e ∈ X
    · simp [a,h e a]
    · by_cases b : head e ∈ X <;> simp [a,b]

private theorem link (tail head : Fin m → Fin n) (A B : Finset (Fin n)) (sub : A ⊆ B) :
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    (∃ i, tail i ∈ A ∧ head i ∈ A) → (m : ℤ) ≤ c A + c B →
      ∃ i, (tail i ∈ A ∧ head i ∉ B) ∨ (head i ∈ A ∧ tail i ∉ B) := by
  intro c hi h
  obtain ⟨i,ia,ib⟩ := hi
  by_contra! no
  apply h.not_gt
  unfold c
  rw [← sum_add_distrib]
  have count : (m:ℤ) = ∑ _e : Fin m, (1:ℤ) := by simp
  rw [count]
  apply sum_lt_sum
  · intro j _
    by_cases a : tail j ∈ A
    · have b := no j
      have g : head j ∈ B := by tauto
      simp [a,sub a,g]
      split <;> norm_num
    by_cases d : head j ∈ A
    · have b := no j
      have g : tail j ∈ B := by tauto
      simp [a,d,sub d,g]
    simp [a,d]
    split <;> norm_num
  · exact ⟨i,mem_univ i,by simp [ia,ib,sub ia,sub ib]⟩

private theorem exchange (c : Finset (Fin n) → ℤ) (η : Fin n → ℤ)
    (hz : ∑ v, η v = 0) (hm : ∀ v, η v % 3 = 0)
    (hp : ∀ S, ((∑ v ∈ S, η v) - c S) % 2 = 0)
    (no : ¬∃ z : Fin n → ℤ, (∑ v, z v) = 0 ∧ (∀ v, z v % 3 = 0) ∧
      ∀ S, ((∑ v ∈ S, z v) - c S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ c S)
    (s t : Fin n) :
    let D := fun S => (∑ v ∈ S, η v) - c S
    (∀ S, D S ≤ 2) → (∀ S, D S = 2 → s ∈ S ∧ t ∉ S) →
      ∃ C, t ∈ C ∧ s ∉ C ∧ -4 ≤ D C ∧ D C ≤ 0 := by
  intro D top sep
  by_contra! h
  let z := fun v => η v + (if t = v then 6 else 0) - (if s = v then 6 else 0)
  have sw (S : Finset (Fin n)) : (∑ v ∈ S, z v) - c S =
      D S + (if t ∈ S then 6 else 0) - (if s ∈ S then 6 else 0) := by
    simp [z, D, sum_sub_distrib, sum_add_distrib]
    ring
  apply no
  refine ⟨z, by simp [z, sum_sub_distrib, sum_add_distrib, hz], ?_, ?_⟩
  · intro v
    have := hm v
    unfold z
    split_ifs <;> omega
  · intro S
    have par : D S % 2 = 0 := hp S
    have bd := top S
    have sp := sep S
    have neg := h S
    constructor
    · rw [sw]
      split_ifs <;> omega
    · rw [← sub_nonpos, sw]
      split_ifs <;> grind

private theorem allocate (tail head : Fin m → Fin n) (k : Fin n → ℕ)
    (ht : ∑ v, k v = m)
    (hc : ∀ S : Finset (Fin n),
      (univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card ≤ ∑ v ∈ S, k v) :
    ∃ o : Fin m → Fin n, (∀ e, o e = tail e ∨ o e = head e) ∧
      ∀ v, (∑ e, if o e = v then (1:ℤ) else 0) = k v := by
  classical
  let L := fun e => univ.filter (fun p : Σ v, Fin (k v) => p.1 = tail e ∨ p.1 = head e)
  have hall (F : Finset (Fin m)) : F.card ≤ (F.biUnion L).card := by
    let S := F.image tail ∪ F.image head
    have sub : F ⊆ univ.filter (fun e => tail e ∈ S ∧ head e ∈ S) := by
      intro e he
      exact mem_filter.mpr ⟨mem_univ _, mem_union_left _ (mem_image_of_mem _ he),
        mem_union_right _ (mem_image_of_mem _ he)⟩
    refine (card_le_card sub).trans ((hc S).trans ?_)
    let T := S.sigma (fun v => (univ : Finset (Fin (k v))))
    have eq : T.card = ∑ v ∈ S, k v := by simp [T, card_sigma]
    rw [← eq]
    apply card_le_card
    rintro ⟨v,j⟩ hv
    have h : v ∈ S := (mem_sigma.mp hv).1
    rcases mem_union.mp h with h|h
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,Or.inl rfl⟩⟩
    · obtain ⟨e,he,rfl⟩ := mem_image.mp h
      exact mem_biUnion.mpr ⟨e,he,mem_filter.mpr ⟨mem_univ _,Or.inr rfl⟩⟩
  obtain ⟨f,inj,ok⟩ := (all_card_le_biUnion_card_iff_exists_injective L).mp hall
  have bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨inj,by simp [Fintype.card_sigma,ht]⟩
  refine ⟨fun e => (f e).1,fun e => (mem_filter.mp (ok e)).2,fun v => ?_⟩
  let w := fun p : Σ u, Fin (k u) => if p.1 = v then (1:ℤ) else 0
  calc
    _ = ∑ p, w p := (Equiv.ofBijective f bij).sum_comp w
    _ = _ := by
      rw [Fintype.sum_sigma]
      rw [sum_eq_single v]
      · simp [w]
      · intro u _ h
        simp [w,h]
      · simp

private theorem oriented (tail head : Fin m → Fin n) (loop : ∀ e, tail e ≠ head e)
    (z : Fin n → ℤ) (hz : ∑ v, z v = 0) :
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    (∀ S, ((∑ v ∈ S, z v) - c S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ c S) →
    ∃ f : Fin m → ℤ, (∀ e, f e = 1 ∨ f e = -1) ∧ ∀ v,
      (∑ e ∈ univ.filter (fun e => head e = v), f e) -
        (∑ e ∈ univ.filter (fun e => tail e = v), f e) = z v := by
  intro c cut
  let d := fun v => c {v}
  let k := fun v => ((d v - z v) / 2).toNat
  have kv (v) : 2 * (k v : ℤ) = d v - z v := by
    have h := cut {v}
    rw [sum_singleton] at h
    unfold k d
    omega
  let E := fun S : Finset (Fin n) => univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)
  have hand (S : Finset (Fin n)) :
      (∑ v ∈ S, d v) = 2 * ((E S).card:ℤ) + c S := by
    unfold d c E
    rw [sum_comm, ← sum_boole, mul_sum, ← sum_add_distrib]
    apply sum_congr rfl
    intro e _
    have j (v : Fin n) :
        (if tail e ∈ ({v} : Finset _) ↔ head e ∈ ({v} : Finset _) then (0:ℤ) else 1) =
        (if tail e = v then 1 else 0) + (if head e = v then 1 else 0) := by
      have := loop e
      simp only [mem_singleton]
      split_ifs <;> grind
    simp_rw [j]
    rw [sum_add_distrib]
    by_cases a : tail e ∈ S <;> by_cases b : head e ∈ S <;> simp [a,b]
  have ks (S : Finset (Fin n)) :
      2 * ((∑ v ∈ S, k v : ℕ) : ℤ) = 2 * ((E S).card:ℤ) + c S - ∑ v ∈ S, z v := by
    rw [Nat.cast_sum, mul_sum]
    simp_rw [kv]
    rw [sum_sub_distrib, hand]
  have kt : ∑ v, k v = m := by
    have h := ks univ
    have cu : c univ = 0 := by simp [c]
    have eu : (E univ).card = m := by simp [E]
    rw [cu,eu,hz] at h
    omega
  have kc (S) : (E S).card ≤ ∑ v ∈ S, k v := by
    have := ks S
    have := (cut S).2
    omega
  obtain ⟨o,ho,hk⟩ := allocate tail head k kt kc
  let f := fun e => if o e = tail e then (1:ℤ) else -1
  refine ⟨f,fun e => by unfold f; split <;> simp,fun v => ?_⟩
  have iden : (∑ e ∈ univ.filter (fun e => head e = v), f e) -
      (∑ e ∈ univ.filter (fun e => tail e = v), f e) =
      d v - 2 * (∑ e, if o e = v then (1:ℤ) else 0) := by
    unfold d c
    rw [sum_filter, sum_filter, ← sum_sub_distrib, mul_sum, ← sum_sub_distrib]
    apply sum_congr rfl
    intro e _
    have := ho e
    have := loop e
    simp only [mem_singleton, f]
    split_ifs <;> grind
  rw [iden, hk, kv]
  ring

private theorem liftBoundary (n m : ℕ) (tail head : Fin m → Fin n)
    (loop : ∀ e, tail e ≠ head e) :
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    (∃ z : Fin n → ℤ, (∑ v, z v) = 0 ∧ (∀ v, z v % 3 = 0) ∧
      ∀ S, ((∑ v ∈ S, z v) - c S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ c S) →
      ∃ f, IsNowhereZeroFlow tail head 3 f := by
  intro c feasible
  obtain ⟨z,hz,h3,cut⟩ := feasible
  let y := fun v => z v / 3
  have third (v) : 3 * y v = z v := by
    have := h3 v
    unfold y
    omega
  have sums (S : Finset (Fin n)) : 3 * ∑ v ∈ S, y v = ∑ v ∈ S, z v := by
    rw [mul_sum]
    simp_rw [third]
  have hy : ∑ v, y v = 0 := by have := sums univ; omega
  have small (S) : ((∑ v ∈ S, y v) - c S) % 2 = 0 ∧ ∑ v ∈ S, y v ≤ c S := by
    have h := cut S
    have he := sums S
    have hc : 0 ≤ c S := by
      unfold c
      apply sum_nonneg
      intro i _
      split <;> norm_num
    omega
  obtain ⟨f,hf,bal⟩ := oriented tail head loop z hz cut
  obtain ⟨g,hg,bal'⟩ := oriented tail head loop y hy small
  let b := fun e => (f e - 3 * g e) / 2
  have double (e) : 2 * b e = f e - 3 * g e := by
    unfold b
    rcases hf e with h|h <;> rcases hg e with j|j <;> norm_num [h,j]
  have both (T : Finset (Fin m)) :
      2 * ∑ e ∈ T, b e = (∑ e ∈ T, f e) - 3 * ∑ e ∈ T, g e := by
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun e _ => double e
  refine ⟨b,fun e => ?_,fun v => ?_⟩
  · unfold b
    rcases hf e with h|h <;> rcases hg e with j|j <;> norm_num [h,j]
  · have a := both (univ.filter (fun e => head e = v))
    have d := both (univ.filter (fun e => tail e = v))
    linarith only [a,d,bal v,bal' v,third v]

/-- The known induced sparsity bound for critical graphs.
For 5 ≤ |S| use 3|S|-7, for smaller sets use simplicity. -/
def H1 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n),
    13 ≤ n → (∀ e, tail e ≠ head e) → IsThreeFlowCritical tail head →
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    (∀ v, c {v} < n) ∧ (∀ S : Finset (Fin n),
      let i := (univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card
      i ≤ 2 * (S.card - 1) ∨ i + 7 ≤ 3 * S.card)

/-- Uniform cycle-space approximation, with twice the parity slack allowed. -/
def H2 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n),
    13 ≤ n → m + 7 = 3*n → (∀ e, tail e ≠ head e) →
    (∀ S : Finset (Fin n), (n-1) * (univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card ≤
        m * (S.card - 1)) →
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    ∃ η : Fin n → ℤ, (∑ v, η v) = 0 ∧ (∀ v, η v % 3 = 0) ∧
      ∀ S, ((∑ v ∈ S, η v) - c S) % 2 = 0 ∧
        (m:ℤ) * ((∑ v ∈ S, η v) - c S) ≤ 4 * c S

/-- Open repair problem. Find a feasible boundary in the remaining
configuration. A repair can change more than two vertices. -/
def H3 : Prop :=
  ∀ (n m : ℕ) (tail head : Fin m → Fin n),
    13 ≤ n → m + 7 = 3*n → (∀ e, tail e ≠ head e) →
    Bridgeless tail head → (∀ e, ContractionHasFlow tail head e) →
    (∀ S : Finset (Fin n),
      let i := (univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card
      i ≤ 2 * (S.card - 1) ∨ i + 7 ≤ 3 * S.card) →
    let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
    (∀ v, c {v} < n) →
    ∀ η : Fin n → ℤ, (∑ v, η v) = 0 → (∀ v, η v % 3 = 0) →
    let D := fun S => (∑ v ∈ S, η v) - c S
    (∀ S, D S % 2 = 0 ∧ (m:ℤ) * D S ≤ 4 * c S) →
    (∀ S, D S ≤ 2) →
    ∀ A B, A ⊆ B → D A = 2 → D B = 2 →
    (m:ℤ) ≤ 2 * c A → (m:ℤ) ≤ 2 * c B →
    (∀ S, D S = 2 → A ⊆ S ∧ S ⊆ B) →
    (∃ i, (tail i ∈ A ∧ head i ∉ B) ∨ (head i ∈ A ∧ tail i ∉ B)) →
    (∀ s ∈ A, ∀ t ∉ B, ∃ C, t ∈ C ∧ s ∉ C ∧ -4 ≤ D C ∧ D C ≤ 0 ∧
      ((∃ e, (tail e = s ∧ head e = t) ∨ (head e = s ∧ tail e = t)) →
        D C = -4 ∧ D (A ∩ C) = 0 ∧ D (A ∪ C) = 0 ∧
          D (B ∩ C) = 0 ∧ D (B ∪ C) = 0)) →
    ∃ z : Fin n → ℤ, (∑ v, z v) = 0 ∧ (∀ v, z v % 3 = 0) ∧
      ∀ S, ((∑ v ∈ S, z v) - c S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ c S

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2003_09162_R2.H2 := by
  intro sparse approx repair n m tail head hn loop crit
  by_contra bad
  let c := fun S : Finset (Fin n) =>
      ∑ e : Fin m, if tail e ∈ S ↔ head e ∈ S then (0 : ℤ) else 1
  obtain ⟨deg,dens⟩ := sparse n m tail head hn loop crit
  have full := dens univ
  simp at full
  have eq : m + 7 = 3*n := by omega
  have hm : 0 < (m:ℤ) := by omega
  have uniform : ∀ S : Finset (Fin n), (n-1) * (univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card ≤
        m * (S.card - 1) := by
    intro S
    have sn : S.card ≤ n := by simpa using card_le_univ S
    let i := (univ.filter (fun e => tail e ∈ S ∧ head e ∈ S)).card
    change (n - 1) * i ≤ m * (S.card - 1)
    rcases dens S with h|h
    · calc
        _ ≤ (n-1) * (2*(S.card-1)) := Nat.mul_le_mul_left _ h
        _ = (n-1)*2*(S.card-1) := by ring
        _ ≤ _ := Nat.mul_le_mul_right _ (by omega)
    · change i + 7 ≤ 3 * S.card at h
      have aux : i + 4 ≤ 3 * (S.card - 1) := by omega
      have aux' : m + 4 = 3 * (n - 1) := by omega
      have p := Nat.mul_le_mul_left (n - 1) aux
      have q := congrArg (fun x => x * (S.card - 1)) aux'
      have t : S.card - 1 ≤ n - 1 := by omega
      nlinarith only [p,q,t]
  obtain ⟨η,hz,h3,hcut⟩ := approx n m tail head hn eq loop uniform
  let D := fun S => (∑ v ∈ S, η v) - c S
  have no : ¬∃ z : Fin n → ℤ, (∑ v, z v) = 0 ∧ (∀ v, z v % 3 = 0) ∧
      ∀ S, ((∑ v ∈ S, z v) - c S) % 2 = 0 ∧ ∑ v ∈ S, z v ≤ c S := by
    exact fun h => crit.2.1 (liftBoundary n m tail head loop h)
  have cut (S) : D S % 2 = 0 ∧ (m:ℤ) * D S ≤ 4 * c S := hcut S
  have one (v) : η v ≤ c {v} := by
    have d : c {v} < n := deg v
    have h := cut {v}
    have small : (m:ℤ) * D {v} < (m:ℤ)*2 := by omega
    have := lt_of_mul_lt_mul_left small hm.le
    have : D {v} ≤ 0 := by omega
    simpa [D, sub_nonpos] using this
  have bound (X) : D X ≤ 2 ∧ (0 < D X → D X = 2 ∧ (m:ℤ) ≤ 2*c X) := by
    have ub : c X ≤ (m:ℤ) := by
      calc
        _ ≤ ∑ _e : Fin m, (1:ℤ) := sum_le_sum (by intro i _; split <;> norm_num)
        _ = _ := by simp
    apply cap hm ub (cut X).2 (cut X).1
    intro full
    by_contra! h
    obtain ⟨e,a,b⟩ := internal tail head η X one (sub_pos.mp h)
    have lt : c X < (m:ℤ) := by
      calc
        _ < ∑ _i : Fin m, (1:ℤ) := by
          unfold c
          apply sum_lt_sum
          · intro i _
            split <;> norm_num
          · exact ⟨e,mem_univ e,by simp [a,b]⟩
        _ = _ := by simp
    omega
  have top (X) : D X ≤ 2 := (bound X).1
  have viol : ∃ X, D X = 2 := by
    by_contra! H
    apply no
    refine ⟨η,hz,h3,fun S => ⟨(cut S).1, ?_⟩⟩
    by_contra! h
    exact H S ((bound S).2 (sub_pos.mpr h)).1
  obtain ⟨A,B,a,b,nest⟩ := cores D (fun X Y => (crossing tail head η X Y).1) top viol
  have ab := (nest A a).2
  have ma := ((bound A).2 (by omega)).2
  have mb := ((bound B).2 (by omega)).2
  have pa : 0 < D A := by omega
  have ai := internal tail head η A one (sub_pos.mp pa)
  have edge := link tail head A B ab ai (show (m:ℤ) ≤ c A + c B by omega)
  apply no
  refine repair n m tail head hn eq loop crit.1 crit.2.2 dens deg η hz h3 cut top
    A B ab a b ma mb nest edge ?_
  intro s hs t ht
  have sep (X) (h : D X = 2) : s ∈ X ∧ t ∉ X :=
    ⟨(nest X h).1 hs,fun u => ht ((nest X h).2 u)⟩
  obtain ⟨C,tc,sc,low,high⟩ := exchange c η hz h3 (fun S => (cut S).1) no s t top sep
  change -4 ≤ D C at low
  refine ⟨C,tc,sc,low,high,?_⟩
  rintro ⟨e,he⟩
  have sharp (X) (x : D X = 2) : D C = -4 ∧ D (X ∩ C) = 0 ∧ D (X ∪ C) = 0 := by
    obtain ⟨sx,tx⟩ := sep X x
    have strict : D X + D C + 2 ≤ D (X ∩ C) + D (X ∪ C) := by
      apply (crossing tail head η X C).2 e
      rcases he with ⟨l,r⟩|⟨l,r⟩
      · exact Or.inl (by rw [l,r]; exact ⟨sx,sc,tc,tx⟩)
      · exact Or.inr (by rw [l,r]; exact ⟨sx,sc,tc,tx⟩)
    have i : D (X ∩ C) ≤ 0 := by
      by_contra! pos
      exact sc (mem_inter.mp (sep _ ((bound _).2 pos).1).1).2
    have u : D (X ∪ C) ≤ 0 := by
      by_contra! pos
      exact (sep _ ((bound _).2 pos).1).2 (mem_union_right _ tc)
    omega
  exact ⟨(sharp A a).1,(sharp A a).2.1,(sharp A a).2.2,(sharp B b).2⟩

end OMA.R_arxiv_2003_09162_R2_H2_R1
