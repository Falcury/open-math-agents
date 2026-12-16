import OMAReductions.R_Erdos1030_erdos_1030_R2
/- Ramsey growth via maximum independent set profiles.
For k ≥ 1 and k ≤ l ≤ k+1, an extremal (k+1,l)-coloring contains
a red K_k-free induced subgraph of order at least R(k+1,l)/25 − 1.
In particular R(k+1,k) ≤ 25 R(k,k), unconditionally.

Set s = floor(k/25). Profiles of size at most s can be covered by
choose(k,s) classes, each containing fewer than choose(k+s,s)
vertices. A two-step multinomial estimate compares this product
with the Erdős lower bound. The two remaining hypotheses ask about
retained and extendible fractions, respectively. -/
namespace OMA.R_Erdos1030_erdos_1030_R2_H1_R3
open Finset SimpleGraph Filter
open scoped Classical Topology
open OMA.R_Erdos1030_erdos_1030_R2
/-- The product k.choose s * (k+s).choose s is the multinomial
coefficient for splitting k+s objects into three parts of sizes s,s,k-s. -/
lemma mult_identity (k s : ℕ) (h : s ≤ k) :
    (k.choose s * (k+s).choose s) * (s.factorial^2 * (k-s).factorial) =
      (k+s).factorial := by
  calc
    _ = (k+s).choose s * s.factorial * (k.choose s * s.factorial * (k-s).factorial) := by ring
    _ = _ := by rw [Nat.choose_mul_factorial_mul_factorial h,mul_right_comm _ s.factorial,Nat.add_choose_mul_factorial_mul_factorial]

lemma linear_step (k s : ℕ) (h : 25*s ≤ k) :
    12*((k+1).choose s * (k+1+s).choose s) ≤ 13*(k.choose s * (k+s).choose s) := by
  have sk : s ≤ k := by omega
  have e := mult_identity (k+1) s (by omega)
  rw [show k+1-s=k-s+1 by omega,Nat.factorial_succ (k-s),
    show (k+1+s).factorial = (k+s+1).factorial by congr 1; omega,
    Nat.factorial_succ (k+s),← mult_identity k s sk] at e
  apply Nat.le_of_mul_le_mul_right _ (show 0 < (k-s+1)*(s.factorial^2*(k-s).factorial) by
    have := Nat.factorial_pos s
    have := Nat.factorial_pos (k-s)
    positivity)
  have f : 12*(k+s+1) ≤ 13*(k-s+1) := by omega
  linarith only [e,Nat.mul_le_mul_right (k.choose s*(k+s).choose s*(s.factorial^2*(k-s).factorial)) f]

lemma offset (s t : ℕ) :
    12^t * ((25*s+t).choose s * (25*s+t+s).choose s) ≤
    13^t * ((25*s).choose s * (25*s+s).choose s) := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [pow_succ,pow_succ,← add_assoc]
    have e := linear_step (25*s+t) s (by omega)
    linarith only [Nat.mul_le_mul_left (12^t) e,Nat.mul_le_mul_left 13 ih]

lemma diagonal_step (s : ℕ) :
    (25*(s+1)).choose (s+1) * (25*(s+1)+(s+1)).choose (s+1) ≤
      4650 * ((25*s).choose s * (25*s+s).choose s) := by
  let k := 25*s+24
  have eq := mult_identity (k+1) (s+1) (by unfold k; omega)
  rw [Nat.add_sub_add_right,show k+1+(s+1) = k+s+1+1 by omega,
      Nat.factorial_succ (k+s+1),Nat.factorial_succ (k+s),
      ← mult_identity k s (by unfold k; omega),Nat.factorial_succ s] at eq
  have a : (k+1).choose (s+1) * (k+1+(s+1)).choose (s+1) ≤
      26^2*(k.choose s*(k+s).choose s) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < (s+1)^2*(s.factorial^2*(k-s).factorial) by
      have := Nat.factorial_pos s
      have := Nat.factorial_pos (k-s)
      positivity)
    rw [show k+1+(s+1) = k+s+1+1 by omega]
    have g : (k+s+1+1)*(k+s+1) ≤ 26^2*(s+1)^2 := by unfold k; nlinarith
    linarith only [eq,Nat.mul_le_mul_right (k.choose s*(k+s).choose s*(s.factorial^2*(k-s).factorial)) g]
  rw [show 25*(s+1) = k+1 by unfold k; ring]
  refine a.trans ?_
  apply Nat.le_of_mul_le_mul_left _ (by decide : 0 < 12^24)
  unfold k
  linarith only [Nat.mul_le_mul_left (26^2) (offset s 24),
    Nat.mul_le_mul_right ((25*s).choose s * (25*s+s).choose s)
      (by decide : 26^2*13^24 ≤ 4650*12^24)]

lemma diagonal_budget (s : ℕ) (hs : 1 ≤ s) :
    6*(s+1)*((25*s).choose s * (25*s+s).choose s) < 5*2^((25*s-2)/2) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    by_cases small : s ≤ 4
    · interval_cases s <;> norm_num [Nat.choose_eq_factorial_div_factorial,Nat.factorial]
    obtain ⟨t,rfl⟩ : ∃ t, s=t+2 := ⟨s-2,by omega⟩
    have g := ih t (by omega) (by omega)
    have step := (diagonal_step (t+1)).trans (Nat.mul_le_mul_left 4650 (diagonal_step t))
    have cap : (t+2+1)*4650^2 ≤ (t+1)*2^25 := by omega
    rw [show (25*(t+2)-2)/2=(25*t-2)/2+25 by omega,pow_add]
    linarith only [Nat.mul_le_mul_left (6*(t+2+1)) step,
      Nat.mul_le_mul_right (6*((25*t).choose t*(25*t+t).choose t)) cap,
      Nat.mul_lt_mul_of_pos_right g (by decide : 0 < 2^25)]

lemma exact_budget {k s : ℕ} (hk : 25 ≤ k) (hs : s = k/25) :
    25*(s+1)*(k.choose s * (k+s).choose s) <
    (25*(s+1)-k)*2^((k-2)/2) := by
  let t := k%25
  have ht : t < 25 := Nat.mod_lt _ (by decide)
  have ek : k=25*s+t := by unfold t; omega
  have hp : 1 ≤ s := by omega
  have table : 5*25*13^t ≤ 6*(25-t)*12^t*2^(t/2) := by
    have all : ∀ i : Fin 25, 5*25*13^i.val ≤ 6*(25-i.val)*12^i.val*2^(i.val/2) := by decide
    exact all ⟨t,ht⟩
  have j := offset s t
  rw [← ek] at j
  have c := diagonal_budget s hp
  have b : 2^((25*s-2)/2)*2^(t/2) ≤ 2^((k-2)/2) := by
    rw [← pow_add]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  rw [show 25*(s+1)-k=25-t by omega]
  apply lt_of_mul_lt_mul_left _ (Nat.zero_le (6*12^t))
  linarith only [Nat.mul_le_mul_left (6*25*(s+1)) j,
    Nat.mul_lt_mul_of_pos_right c (by positivity : 0 < 25*13^t),
    Nat.mul_le_mul_right (2^((25*s-2)/2)) table,
    Nat.mul_le_mul_left (6*(25-t)*12^t) b]

lemma transport {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}
    (e : H ↪g G) {S : Finset V} (ran : ∀ x, e x ∈ S)
    {k : ℕ} (h : G.CliqueFreeOn S k) : H.CliqueFree k := by
  intro t ht
  apply h (t:=t.image e)
  · intro x hx
    obtain ⟨y,_,rfl⟩ := mem_image.mp hx
    exact ran _
  refine ⟨?_,by rw [card_image_of_injective _ e.injective,ht.2]⟩
  intro x hx y hy ne
  obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hy
  exact e.map_adj_iff.mpr (ht.1 hu hv (fun eq => ne (by rw [eq])))

lemma restrict_graph {V : Type} {G : SimpleGraph V} {S : Finset V} {a b : ℕ}
    (red : G.CliqueFreeOn S a) (blue : Gᶜ.CliqueFreeOn S b) :
    ∃ H : SimpleGraph (Fin S.card), H.CliqueFree a ∧ Hᶜ.CliqueFree b := by
  let i : Fin S.card ↪ V := S.equivFin.symm.toEmbedding.trans (Function.Embedding.subtype _)
  let H := G.comap i
  let e : H ↪g G := SimpleGraph.Embedding.comap i G
  exact ⟨H,transport e (fun x => (S.equivFin.symm x).2) red,
    transport e.complEquiv (fun x => (S.equivFin.symm x).2) blue⟩

lemma critical {a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) :
    0 < classicalRamsey a b ∧
    ∃ G : SimpleGraph (Fin (classicalRamsey a b - 1)), G.CliqueFree a ∧ Gᶜ.CliqueFree b := by
  have pos : 0 < classicalRamsey a b := by
    apply lt_classicalRamsey_of_cliqueFree
    exact ⟨⊥,cliqueFree_of_card_lt (by simpa using (show 0 < a from ha)),cliqueFree_of_card_lt (by simpa using (show 0 < b from hb))⟩
  refine ⟨pos,?_⟩
  by_contra miss
  suffices e : classicalRamsey a b ≤ classicalRamsey a b - 1 by omega
  conv => lhs; simp only [classicalRamsey,graphRamsey]
  apply Nat.sInf_le
  intro G
  simpa only [not_and_or,not_cliqueFree_iff_top_isContained] using
    (show ¬(G.CliqueFree a ∧ Gᶜ.CliqueFree b) from fun h => miss ⟨G,h⟩)

lemma pascal_bound (a b : ℕ) {n : ℕ} (G : SimpleGraph (Fin n))
    (red : G.CliqueFree (a+1)) (blue : Gᶜ.CliqueFree (b+1)) :
    n < (a+b).choose b := by
  induction a generalizing b n with
  | zero =>
    rw [zero_add,Nat.choose_self]
    by_contra! h
    exact red {⟨0,h⟩} ((G.isNClique_singleton).mpr rfl)
  | succ a iha =>
    induction b generalizing n with
    | zero =>
      rw [Nat.choose_zero_right]
      by_contra! h
      exact blue {⟨0,h⟩} ((Gᶜ.isNClique_singleton).mpr rfl)
    | succ b ihb =>
      by_cases pos : 0 < n
      · let v : Fin n := ⟨0,pos⟩
        let R := univ.filter (fun x => G.Adj v x)
        let B := univ.filter (fun x => Gᶜ.Adj v x)
        have u : univ ⊆ insert v (R ∪ B) := by
          intro x _
          by_cases eq : x=v
          · exact mem_insert.mpr (Or.inl eq)
          apply mem_insert.mpr
          right
          by_cases a : G.Adj v x
          · exact mem_union_left _ (mem_filter.mpr ⟨mem_univ _,a⟩)
          exact mem_union_right _ (mem_filter.mpr
            ⟨mem_univ _,(G.compl_adj _ _).mpr ⟨Ne.symm eq,a⟩⟩)
        have total := (card_le_card u).trans ((card_insert_le _ _).trans
          (Nat.add_le_add_right (card_union_le _ _) _))
        rw [card_univ,Fintype.card_fin] at total
        have fr : G.CliqueFreeOn R (a+1) := by
          refine CliqueFreeOn.subset G ?_ (CliqueFreeOn.of_succ G (red.cliqueFreeOn G) (Set.mem_univ v))
          exact fun x hx => ⟨Set.mem_univ _,(mem_filter.mp hx).2⟩
        have fb : Gᶜ.CliqueFreeOn B (b+1) := by
          refine CliqueFreeOn.subset Gᶜ ?_ (CliqueFreeOn.of_succ Gᶜ (blue.cliqueFreeOn Gᶜ) (Set.mem_univ v))
          exact fun x hx => ⟨Set.mem_univ _,(mem_filter.mp hx).2⟩
        obtain ⟨G₁,r₁,b₁⟩ := restrict_graph fr (blue.cliqueFreeOn Gᶜ)
        obtain ⟨G₂,r₂,b₂⟩ := restrict_graph (red.cliqueFreeOn G) fb
        have h₁ := iha (b+1) G₁ r₁ b₁
        have h₂ := ihb G₂ r₂ b₂
        rw [show a.succ+b.succ=(a.succ+b)+1 by omega,Nat.choose_succ_succ]
        rw [show a+(b+1)=a.succ+b by omega] at h₁
        change R.card < (a.succ+b).choose b.succ at h₁
        change B.card < (a.succ+b).choose b at h₂
        omega
      · rw [show n=0 by omega]
        exact Nat.choose_pos (by omega)

lemma max_blue {n k l : ℕ} (G : SimpleGraph (Fin n)) (blue : Gᶜ.CliqueFree l)
    (le : l ≤ k+1) :
    ∃ I : Finset (Fin n), Gᶜ.IsClique I ∧ I.card ≤ k ∧
      ∀ J : Finset (Fin n), Gᶜ.IsClique J → J.card ≤ I.card := by
  let F := (univ : Finset (Finset (Fin n))).filter fun J : Finset (Fin n) => Gᶜ.IsClique J
  have ne : F.Nonempty := ⟨∅,by simp [F,SimpleGraph.isClique_iff]⟩
  obtain ⟨I,hi,maxi⟩ := exists_max_image F card ne
  have good := (mem_filter.mp hi).2
  refine ⟨I,good,?_,fun J hJ => maxi J (mem_filter.mpr ⟨mem_univ _,hJ⟩)⟩
  by_contra! h
  obtain ⟨s,hs,eq⟩ := exists_subset_card_eq (show l ≤ I.card by omega)
  exact blue s ⟨good.subset (coe_subset.mpr hs),eq⟩

/-- All vertices with the same small closed red neighborhood in I
induce a much smaller off-diagonal Ramsey coloring. -/
lemma profile_bound {n k s : ℕ} {G : SimpleGraph (Fin n)}
    (red : G.CliqueFree (k+1))
    {I : Finset (Fin n)} (ind : Gᶜ.IsClique I)
    (largest : ∀ J : Finset (Fin n), Gᶜ.IsClique J → J.card ≤ I.card)
    (S W : Finset (Fin n)) (si : S ⊆ I) (sr : S.card ≤ s)
    (profile : ∀ x ∈ W, ∀ y ∈ I, x=y ∨ G.Adj x y → y ∈ S) :
    W.card < (k+s).choose s := by
  have blue : Gᶜ.CliqueFreeOn W (s+1) := by
    intro J jw hj
    have cross (x : Fin n) (hx : x ∈ J) (y : Fin n) (hy : y ∈ I \ S) :
        Gᶜ.Adj x y := by
      obtain ⟨i,s⟩ := mem_sdiff.mp hy
      exact (G.compl_adj x y).mpr
        ⟨fun h => s (profile _ (jw hx) _ i (Or.inl h)),
         fun h => s (profile _ (jw hx) _ i (Or.inr h))⟩
    have dis : Disjoint J (I \ S) :=
      disjoint_left.mpr fun x hx hy => (cross x hx x hy).ne rfl
    have big : Gᶜ.IsClique (↑(J ∪ (I \ S) : Finset (Fin n))) := by
      intro x hx y hy ne
      rcases mem_union.mp hx with a|a <;> rcases mem_union.mp hy with b|b
      · exact hj.1 a b ne
      · exact cross x a y b
      · exact (cross y b x a).symm
      · exact ind (mem_sdiff.mp a).1 (mem_sdiff.mp b).1 ne
    have h := largest _ big
    rw [card_union_of_disjoint dis,card_sdiff_of_subset si,hj.2] at h
    omega
  obtain ⟨H,h1,h2⟩ := restrict_graph red.cliqueFreeOn blue
  exact pascal_bound k s H h1 h2

lemma profile_cover {n k s : ℕ} (G : SimpleGraph (Fin n)) (red : G.CliqueFree (k+1))
    {I : Finset (Fin n)} (ind : Gᶜ.IsClique I) (bound : I.card ≤ k)
    (largest : ∀ J : Finset (Fin n), Gᶜ.IsClique J → J.card ≤ I.card) (sk : s ≤ k) :
    let p := fun x : Fin n => I.filter (fun y => x=y ∨ G.Adj x y)
    (univ.filter (fun x => (p x).card < s+1)).card < k.choose s * (k+s).choose s := by
  intro p
  let A := univ.filter (fun x => (p x).card < s+1)
  let T := I.powersetCard (min I.card s)
  have size : T.card ≤ k.choose s := by
    unfold T
    rw [card_powersetCard]
    rcases le_total I.card s with h|h
    · rw [min_eq_left h,Nat.choose_self]
      exact Nat.choose_pos sk
    rw [min_eq_right h]
    exact Nat.choose_le_choose s bound
  have covers (x : Fin n) (hx : x ∈ A) : ∃ S ∈ T, p x ⊆ S := by
    have pi : p x ⊆ I := filter_subset _ _
    have card := (mem_filter.mp hx).2
    obtain ⟨S,h1,h2,h3⟩ := exists_subsuperset_card_eq pi
      (le_min (card_le_card pi) (Nat.le_of_lt_succ card)) (min_le_left _ _)
    exact ⟨S,mem_powersetCard.mpr ⟨h2,h3⟩,h1⟩
  let W := fun S : Finset (Fin n) => A.filter (fun x => p x ⊆ S)
  have inc : A ⊆ T.biUnion W := by
    intro x hx
    obtain ⟨S,st,ss⟩ := covers x hx
    exact mem_biUnion.mpr ⟨S,st,mem_filter.mpr ⟨hx,ss⟩⟩
  have ne : T.Nonempty := by
    obtain ⟨S,h1,h2⟩ := exists_subset_card_eq (min_le_left I.card s)
    exact ⟨S,mem_powersetCard.mpr ⟨h1,h2⟩⟩
  have single (S : Finset (Fin n)) (st : S ∈ T) : (W S).card < (k+s).choose s := by
    obtain ⟨si,hs⟩ := mem_powersetCard.mp st
    apply profile_bound red ind largest S (W S) si (hs.le.trans (min_le_right _ _))
    exact fun x hx y hy adj => (mem_filter.mp hx).2 (mem_filter.mpr ⟨hy,adj⟩)
  have less := sum_lt_sum_of_nonempty ne single
  simp only [sum_const,smul_eq_mul] at less
  exact ((card_le_card inc).trans card_biUnion_le).trans_lt
    (less.trans_le (Nat.mul_le_mul_right _ size))

/-- A quantitative maximum-degree form of the Erdős–Szemerédi density
argument. Compare Sauermann, MIT 18.218 (2023), pp. 87–88. Closed
neighborhoods allow the independent set itself to stay in the count. -/
lemma large_neighborhood {n k l : ℕ} (hk : 1 ≤ k) (le : l ≤ k+1)
    (many : 3 ≤ k → 2^((k-2)/2) ≤ n) {G : SimpleGraph (Fin n)}
    (red : G.CliqueFree (k+1)) (blue : Gᶜ.CliqueFree l) :
    ∃ S : Finset (Fin n), G.CliqueFreeOn S k ∧ n+1 ≤ 25*(S.card+1) := by
  obtain ⟨I,ind,bound,largest⟩ := max_blue G blue le
  by_cases npos : 0 < n
  case neg =>
    exact ⟨∅,cliqueFreeOn_of_card_lt G (by rw [card_empty]; omega),by omega⟩
  let s := k/25
  let r := s+1
  have pos : 0 < r := Nat.succ_pos _
  let p := fun x : Fin n => I.filter (fun y => x=y ∨ G.Adj x y)
  let A := univ.filter (fun x => (p x).card < r)
  have few : A.card < k.choose s * (k+s).choose s :=
    profile_cover G red ind bound largest (by unfold s; omega)
  have tiny : 25*r*A.card < (25*r-k)*n := by
    by_cases large : 25 ≤ k
    · exact lt_of_le_of_lt (Nat.mul_le_mul_left _ few.le)
        ((exact_budget large (hs:=show s = k/25 from rfl)).trans_le
          (Nat.mul_le_mul_left _ (many (by omega))))
    have zero : s = 0 := by unfold s; omega
    rw [zero,Nat.choose_zero_right,Nat.choose_zero_right] at few
    rw [show A.card=0 by omega,mul_zero]
    exact Nat.mul_pos (by unfold r; omega) npos
  let N := fun y : Fin n => univ.filter (fun x => G.Adj y x)
  obtain ⟨v,hv,maxd⟩ := exists_max_image (univ : Finset (Fin n)) (fun y => (N y).card)
    ⟨⟨0,npos⟩,mem_univ _⟩
  have low : (n-A.card)*r ≤ ∑ x, (p x).card := by
    have card : (univ \ A).card = n-A.card := by
      rw [card_sdiff_of_subset (subset_univ _),card_univ,Fintype.card_fin]
    rw [← card]
    calc
      _ = ∑ _x ∈ univ \ A, r := by simp
      _ ≤ ∑ x ∈ univ \ A, (p x).card := by
        apply sum_le_sum
        intro x hx
        exact le_of_not_gt (fun h => (mem_sdiff.mp hx).2 (mem_filter.mpr ⟨mem_univ _,h⟩))
      _ ≤ _ := sum_le_sum_of_subset (subset_univ _)
  have high : ∑ x, (p x).card ≤ k*((N v).card+1) := by
    unfold p
    simp only [card_filter]
    rw [sum_comm]
    have h (y : Fin n) : ∑ x : Fin n, (if x=y ∨ G.Adj x y then 1 else 0 : ℕ) ≤
        (N v).card+1 := by
      rw [← card_filter]
      have inc : univ.filter (fun x => x=y ∨ G.Adj x y) ⊆ insert y (N y) := by
        intro x hx
        rcases (mem_filter.mp hx).2 with e|a
        · exact mem_insert.mpr (Or.inl e)
        exact mem_insert.mpr (Or.inr (mem_filter.mpr ⟨mem_univ _,a.symm⟩))
      exact (card_le_card inc).trans ((card_insert_le _ _).trans
        (Nat.add_le_add_right (maxd y (mem_univ _)) _))
    exact (sum_le_sum (s:=I) (fun i _ => h i)).trans
      (by simpa using Nat.mul_le_mul_right ((N v).card+1) bound)
  have free : G.CliqueFreeOn (N v) k := by
    refine CliqueFreeOn.subset G ?_ (CliqueFreeOn.of_succ G (red.cliqueFreeOn G) (Set.mem_univ v))
    exact fun x hx => ⟨Set.mem_univ _,(mem_filter.mp hx).2⟩
  refine ⟨N v,free,?_⟩
  have e : 25*r-k+k=25*r := by unfold r s; omega
  have sub : A.card ≤ n := by simpa using card_le_univ A
  have id : n-A.card+A.card=n := Nat.sub_add_cancel sub
  have last : k*n < k*(25*((N v).card+1)) := by
    linarith only [tiny,congrArg (fun z => z*n) e,congrArg (fun z => 25*r*z) id,low.trans high]
  exact Nat.lt_of_mul_lt_mul_left last

lemma ramsey_mono {a b c d : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (ac : a ≤ c) (bd : b ≤ d) :
    classicalRamsey a b ≤ classicalRamsey c d := by
  obtain ⟨pos,G,red,blue⟩ := critical ha hb
  have := lt_classicalRamsey_of_cliqueFree ⟨G,red.mono ac,blue.mono bd⟩
  omega

lemma swap {k : ℕ} (hk : 1 ≤ k) :
    classicalRamsey k (k+1) = classicalRamsey (k+1) k := by
  have rev (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
      classicalRamsey a b ≤ classicalRamsey b a := by
    obtain ⟨pos,G,red,blue⟩ := critical ha hb
    have := lt_classicalRamsey_of_cliqueFree (k:=b) (l:=a) ⟨Gᶜ,blue,by simpa⟩
    omega
  exact le_antisymm (rev _ _ hk (by omega)) (rev _ _ (by omega) hk)

/-- M counts the largest retained red K_k-free subset, plus one,
over colorings of extremal order. The normalization matches Ramsey numbers. -/
lemma sandwich {k l : ℕ} (hk : 1 ≤ k) (lo : k ≤ l) (hi : l ≤ k+1) :
  let M := fun k l : ℕ =>
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin (classicalRamsey (k+1) l - 1)),
      G.CliqueFree (k+1) ∧ Gᶜ.CliqueFree l ∧
      ∃ S : Finset (Fin (classicalRamsey (k+1) l - 1)), G.CliqueFreeOn S k ∧ t=S.card+1}
  classicalRamsey (k+1) l ≤ 25*M k l ∧ M k l ≤ classicalRamsey k l ∧
    classicalRamsey k l ≤ classicalRamsey (k+1) l ∧ 0 < classicalRamsey k l := by
  intro M
  have kg : 1 ≤ k := by omega
  have lg : 1 ≤ l := by omega
  have mono := ramsey_mono kg lg (Nat.le_succ k) le_rfl
  change classicalRamsey k l ≤ classicalRamsey (k+1) l at mono
  have lower := (critical kg lg).1
  obtain ⟨pos,G,red,blue⟩ := critical (a:=k+1) (b:=l) (by omega) lg
  have many (h : 3 ≤ k) := ((erdos_1947_lower_bound h).trans_le
    (ramsey_mono kg kg le_rfl lo)).trans_le mono
  obtain ⟨S,free,size⟩ := large_neighborhood hk hi
    (fun h => Nat.le_sub_one_of_lt (many h)) red blue
  let T := {t : ℕ | ∃ H : SimpleGraph (Fin (classicalRamsey (k+1) l - 1)),
      H.CliqueFree (k+1) ∧ Hᶜ.CliqueFree l ∧
      ∃ W : Finset (Fin (classicalRamsey (k+1) l - 1)), H.CliqueFreeOn W k ∧ t=W.card+1}
  have mem : S.card+1 ∈ T := ⟨G,red,blue,S,free,rfl⟩
  have upper : ∀ t ∈ T, t ≤ classicalRamsey k l := by
    rintro t ⟨H,_,h,W,w,rfl⟩
    exact lt_classicalRamsey_of_cliqueFree (restrict_graph w (h.cliqueFreeOn Hᶜ))
  have bd : BddAbove T := ⟨classicalRamsey k l,fun _ h => upper _ h⟩
  have e : S.card+1 ≤ M k l := le_csSup bd mem
  rw [Nat.sub_add_cancel pos] at size
  exact ⟨size.trans (Nat.mul_le_mul_left _ e),csSup_le ⟨_,mem⟩ upper,mono,
    lower⟩

lemma consecutive_bound {k : ℕ} (hk : 1 ≤ k) :
    classicalRamsey (k+1) k ≤ 25 * classicalRamsey k k := by
  obtain ⟨h,g,_⟩ := sandwich hk le_rfl (Nat.le_succ k)
  exact h.trans (Nat.mul_le_mul_left _ g)

lemma close_ratios {f g : ℕ → ℝ} (h : Tendsto (fun k => f k - g k) atTop (𝓝 0))
    (lo : ∀ᶠ k in atTop, 1 ≤ 25*g k) : Tendsto (fun k => f k / g k) atTop (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have z : Tendsto (fun k => 25 * |f k - g k|) atTop (𝓝 0) := by
    simpa using h.abs.const_mul (25:ℝ)
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ z
  filter_upwards [lo] with k hk
  have p : 0 < g k := by linarith
  rw [Real.norm_eq_abs,div_sub_one p.ne',abs_div,abs_of_pos p,div_le_iff₀ p]
  nlinarith only [mul_le_mul_of_nonneg_right hk (abs_nonneg (f k - g k))]

/-- Retention. For a critical (k+1,l)-coloring keep as many vertices
as possible while destroying every red k-clique. Compare the best retained
fractions at the two blue cutoffs. All orders include the Ramsey +1. -/
def H1 : Prop :=
  let M := fun k l : ℕ =>
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin (classicalRamsey (k+1) l - 1)),
      G.CliqueFree (k+1) ∧ Gᶜ.CliqueFree l ∧
      ∃ S : Finset (Fin (classicalRamsey (k+1) l - 1)), G.CliqueFreeOn S k ∧ t=S.card+1}
  Tendsto (fun k : ℕ => (M k k : ℝ) / classicalRamsey (k+1) k -
    (M k (k+1) : ℝ) / classicalRamsey (k+1) (k+1)) atTop (𝓝 0)

/-- Extension. Among (k,l)-colorings, what fraction of their optimum
order can be realized as an induced subgraph of a critical (k+1,l)-coloring?
Compare these fractions without dividing by the order of the host. -/
def H2 : Prop :=
  let M := fun k l : ℕ =>
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin (classicalRamsey (k+1) l - 1)),
      G.CliqueFree (k+1) ∧ Gᶜ.CliqueFree l ∧
      ∃ S : Finset (Fin (classicalRamsey (k+1) l - 1)), G.CliqueFreeOn S k ∧ t=S.card+1}
  Tendsto (fun k : ℕ => (M k (k+1) : ℝ) / classicalRamsey k (k+1) -
    (M k k : ℝ) / classicalRamsey k k) atTop (𝓝 0)

theorem main : H1 → H2 → OMA.R_Erdos1030_erdos_1030_R2.H1 := by
  let M := fun k l : ℕ =>
    sSup {t : ℕ | ∃ G : SimpleGraph (Fin (classicalRamsey (k+1) l - 1)),
      G.CliqueFree (k+1) ∧ Gᶜ.CliqueFree l ∧
      ∃ S : Finset (Fin (classicalRamsey (k+1) l - 1)), G.CliqueFreeOn S k ∧ t=S.card+1}
  intro h1 h2
  let p := fun k l : ℕ => (M k l : ℝ) / classicalRamsey (k+1) l
  let q := fun k l : ℕ => (M k l : ℝ) / classicalRamsey k l
  have h : Tendsto (fun k => p k k / p k (k+1)) atTop (𝓝 1) := by
    apply close_ratios h1
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨le,_,mono,pos⟩ := sandwich hk (Nat.le_succ k) le_rfl
    rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr (pos.trans_le mono)),one_mul]
    exact_mod_cast le
  have g : Tendsto (fun k => q k (k+1) / q k k) atTop (𝓝 1) := by
    apply close_ratios h2
    filter_upwards [eventually_ge_atTop 1] with k hk
    obtain ⟨le,_,mono,pos⟩ := sandwich hk le_rfl (Nat.le_succ k)
    rw [← mul_div_assoc,le_div_iff₀ (Nat.cast_pos.mpr pos),one_mul]
    exact_mod_cast mono.trans le
  have comb := h.mul g
  rw [one_mul] at comb
  apply comb.congr'
  filter_upwards [eventually_ge_atTop 1] with k hk
  obtain ⟨a,_,b,c⟩ := sandwich hk le_rfl (Nat.le_succ k)
  obtain ⟨d,_,e,f⟩ := sandwich hk (Nat.le_succ k) le_rfl
  change classicalRamsey (k+1) k ≤ 25*M k k at a
  change classicalRamsey (k+1) (k+1) ≤ 25*M k (k+1) at d
  have m : 0 < M k k := by omega
  have n : 0 < M k (k+1) := Nat.pos_of_mul_pos_left ((f.trans_le e).trans_le d)
  have u := c.trans_le b
  have v := f.trans_le e
  dsimp only [p,q]
  rw [swap (by omega : 1 ≤ k)]
  field_simp

end OMA.R_Erdos1030_erdos_1030_R2_H1_R3
