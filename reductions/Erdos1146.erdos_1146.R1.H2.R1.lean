import OMAReductions.R_Erdos1146_erdos_1146_R1

/- A balanced expansion problem on dyadic cycles.
For a prefix [1,n] and a power of two L, wrap the first two blocks
of the enlarged set onto one cycle. This contains the cyclic expansion
of the first block. The shift L is itself allowed, so the resulting
lower bound propagates through all complete blocks, with an error
controlled by the number of new elements of the whole prefix. -/

namespace OMA.R_Erdos1146_erdos_1146_R1_H2_R1
open Finset
open scoped Classical

lemma card_prefix (T : Set ℕ) {L n K : ℕ} (size : K*L ≤ n) :
    ∑ i ∈ range K, ((Ioc (i*L) (i*L+L)).filter (· ∈ T)).card ≤
    ((Ioc 0 n).filter (· ∈ T)).card := by
  induction K generalizing n with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    rw [Nat.succ_mul] at size
    refine (Nat.add_le_add_right (ih (n:=k*L) le_rfl) _).trans ?_
    have dis : Disjoint ((Ioc 0 (k*L)).filter (· ∈ T))
        ((Ioc (k*L) (k*L+L)).filter (· ∈ T)) := by
      simp only [disjoint_left,mem_filter,mem_Ioc]
      grind
    rw [← card_union_of_disjoint dis]
    apply card_le_card
    simp only [subset_iff,mem_union,mem_filter,mem_Ioc]
    grind

lemma shift_block {B T : Set ℕ} (sub : B ⊆ T) {n L i : ℕ}
    (shift : ∀ x ∈ B, x+L ∈ T) (sz : i*L+L ≤ n) :
    ((Ioc (i*L) (i*L+L)).filter (· ∈ T)).card ≤
      ((Ioc ((i+1)*L) ((i+1)*L+L)).filter (· ∈ T)).card +
      (((Ioc 0 n).filter (· ∈ T)).card - ((Ioc 0 n).filter (· ∈ B)).card) := by
  let A := (Ioc (i*L) (i*L+L)).filter (· ∈ T)
  let E := (Ioc 0 n).filter (· ∈ T)
  let F := (Ioc 0 n).filter (· ∈ B)
  have f : F ⊆ E := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩
  have small : A.filter (· ∉ B) ⊆ E \ F := by
    simp only [A,E,F,subset_iff,mem_filter,mem_Ioc,mem_sdiff]
    grind
  have good : (A.filter (· ∈ B)).card ≤
      ((Ioc ((i+1)*L) ((i+1)*L+L)).filter (· ∈ T)).card := by
    apply card_le_card_of_injOn (fun x => x+L)
    · intro x hx
      simp only [A,mem_coe,mem_filter,mem_Ioc,Nat.succ_mul] at hx ⊢
      exact ⟨by omega,shift _ hx.2⟩
    intro x _ y _ h
    exact Nat.add_right_cancel h
  have bad := card_le_card small
  rw [card_sdiff_of_subset f] at bad
  exact (card_filter_add_card_filter_not (s:=A) (fun x => x ∈ B)).symm.le.trans (Nat.add_le_add good bad)

lemma wrapped_card {B T : Set ℕ} (sub : B ⊆ T) {n L : ℕ} [NeZero L]
    (shift : ∀ x ∈ B, x+L ∈ T) (sz : L ≤ n) :
    (((Ioc 0 (L+L)).filter (· ∈ T)).image (fun x : ℕ => (x : ZMod L))).card ≤
      ((Ioc L (L+L)).filter (· ∈ T)).card +
      (((Ioc 0 n).filter (· ∈ T)).card - ((Ioc 0 n).filter (· ∈ B)).card) := by
  let E := (Ioc 0 n).filter (· ∈ T)
  let F := (Ioc 0 n).filter (· ∈ B)
  let π := fun x : ℕ => (x : ZMod L)
  let A := (Ioc L (L+L)).filter (· ∈ T)
  have f : F ⊆ E := by
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩
  have inc : ((Ioc 0 (L+L)).filter (· ∈ T)).image π ⊆
      A.image π ∪ (E \ F).image π := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    obtain ⟨hx,xt⟩ := mem_filter.mp hx
    obtain ⟨lo,hi⟩ := mem_Ioc.mp hx
    by_cases h : L < x
    · exact mem_union_left _ (mem_image_of_mem _ (mem_filter.mpr ⟨mem_Ioc.mpr ⟨h,hi⟩,xt⟩))
    by_cases b : x ∈ B
    · apply mem_union_left
      refine mem_image.mpr ⟨x+L,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),shift _ b⟩,?_⟩
      simp [π]
    exact mem_union_right _ (mem_image_of_mem _ (mem_sdiff.mpr
      ⟨mem_filter.mpr ⟨mem_Ioc.mpr (by omega),xt⟩,fun h => b (mem_filter.mp h).2⟩))
  have g := (card_le_card inc).trans ((card_union_le _ _).trans (Nat.add_le_add card_image_le card_image_le))
  rw [card_sdiff_of_subset f] at g
  exact g

lemma propagate {B T : Set ℕ} (sub : B ⊆ T) {n L K : ℕ} [NeZero L]
    (shift : ∀ x ∈ B, x+L ∈ T) (sz : (K+1)*L ≤ n) :
    K * (((Ioc 0 (L+L)).filter (· ∈ T)).image (fun x : ℕ => (x : ZMod L))).card ≤
      ((Ioc 0 n).filter (· ∈ T)).card + K^2 *
      (((Ioc 0 n).filter (· ∈ T)).card - ((Ioc 0 n).filter (· ∈ B)).card) := by
  let g := ((Ioc 0 n).filter (· ∈ T)).card - ((Ioc 0 n).filter (· ∈ B)).card
  let Y := (((Ioc 0 (L+L)).filter (· ∈ T)).image (fun x : ℕ => (x : ZMod L))).card
  let F := fun i : ℕ => ((Ioc (i*L) (i*L+L)).filter (· ∈ T)).card
  have bound (i : ℕ) (hi : i < K) : Y ≤ F (i+1) + (i+1)*g := by
    induction i with
    | zero =>
      have h := wrapped_card sub shift (show L ≤ n by rw [Nat.succ_mul] at sz; omega)
      simpa [F,g,Y] using h
    | succ i ih =>
      have s : (i+1)*L+L ≤ n := by
        rw [← Nat.succ_mul]
        exact (Nat.mul_le_mul_right L (by omega : i+1+1 ≤ K+1)).trans sz
      have step : F (i+1) ≤ F (i+1+1)+g := shift_block sub shift s
      rw [Nat.succ_mul (i+1) g]
      have := ih (by omega)
      omega
  have all := sum_le_sum (s:=range K) (f:=fun _ => Y) (g:=fun i => F (i+1)+K*g)
    (fun i hi => (bound i (mem_range.mp hi)).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right g (mem_range.mp hi)) _))
  rw [sum_add_distrib] at all
  simp only [sum_const,card_range,smul_eq_mul] at all
  have top : ∑ i ∈ range (K+1), F i ≤ ((Ioc 0 n).filter (· ∈ T)).card := card_prefix T sz
  rw [sum_range_succ'] at top
  rw [sq,mul_assoc]
  exact all.trans (Nat.add_le_add_right ((Nat.le_add_right _ _).trans top) _)

lemma wrap_cycle {B T : Set ℕ} (sub : B ⊆ T)
    (smooth : ∀ x ∈ B, ∀ a b : ℕ, x+2^a*3^b ∈ T)
    (L : ℕ) [NeZero L] :
    let X := ((Ioc 0 L).filter (· ∈ B)).image (fun x : ℕ => (x : ZMod L))
    let Y := ((Ioc 0 (L+L)).filter (· ∈ T)).image (fun x : ℕ => (x : ZMod L))
    X.card = ((Ioc 0 L).filter (· ∈ B)).card ∧ X ⊆ Y ∧
      ∀ x ∈ X, ∀ a b : ℕ, 2^a*3^b ≤ L → x+↑(2^a*3^b : ℕ) ∈ Y := by
  intro X Y
  refine ⟨card_image_iff.mpr ?_,?_,?_⟩
  · intro x hx y hy eq
    have hi := mem_Ioc.mp (mem_filter.mp hx).1
    have hj := mem_Ioc.mp (mem_filter.mp hy).1
    apply ((ZMod.natCast_eq_natCast_iff x y L).mp eq).eq_of_abs_lt
    rw [abs_lt]
    omega
  · intro x hx
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hb⟩ := mem_filter.mp hu
    have := mem_Ioc.mp hi
    exact mem_image_of_mem _ (mem_filter.mpr ⟨mem_Ioc.mpr (by omega),sub hb⟩)
  · intro x hx a b le
    obtain ⟨u,hu,rfl⟩ := mem_image.mp hx
    obtain ⟨hi,hb⟩ := mem_filter.mp hu
    have := mem_Ioc.mp hi
    exact mem_image.mpr ⟨u+2^a*3^b,mem_filter.mpr ⟨mem_Ioc.mpr (by omega),
      smooth u hb a b⟩,Nat.cast_add _ _⟩

lemma choose_blocks (n R : ℕ) (hr : 1 ≤ R) (hn : R+1 ≤ n) :
    ∃ k K : ℕ, R ≤ K ∧ K ≤ 2*R+2 ∧
      (K+1)*2^k ≤ n ∧ n < (K+2)*2^k := by
  let k := Nat.log 2 (n/(R+1))
  have pos : 0 < 2^k := by positivity
  have lower : (R+1)*2^k ≤ n := by
    rw [mul_comm]
    exact (Nat.le_div_iff_mul_le (by omega)).mp
      (Nat.pow_log_le_self _ (Nat.div_pos hn (by omega)).ne')
  have upper : n < (2*R+2)*2^k := by
    have h : n/(R+1) < 2^(k+1) := Nat.lt_pow_succ_log_self (by decide) _
    rw [Nat.div_lt_iff_lt_mul (by omega)] at h
    convert h using 1
    ring
  let J := n/2^k
  have l : R+1 ≤ J := (Nat.le_div_iff_mul_le pos).mpr lower
  have u : J < 2*R+2 := (Nat.div_lt_iff_lt_mul pos).mpr upper
  refine ⟨k,J-1,by omega,by omega,?_,?_⟩
  · exact (Nat.le_div_iff_mul_le pos).mp (show J-1+1 ≤ J by omega)
  · exact (Nat.div_lt_iff_lt_mul pos).mp (show J < J-1+2 by omega)

lemma transfer_estimate (α t n b y C P K L : ℝ)
    (a : 0 ≤ α) (a' : α ≤ 1) (cp : 1 ≤ C) (pl : 0 ≤ L)
    (kr : 4*C ≤ K) (kp : K ≤ P) (size : n ≤ (K+2)*L)
    (low : α*n ≤ b) (inc : b ≤ t) (gain : (C*α+1)*L ≤ C*y)
    (up : K*y ≤ t + K^2*(t-b)) :
    n ≤ (P+2)*C*(1+P^2)*(t-α*n) := by
  have kn : 0 ≤ K := by linarith
  have pn : 0 ≤ P := kn.trans kp
  have cn : 0 ≤ C := by linarith
  have diff : 0 ≤ t-α*n := by linarith
  have left : C*(α*n)+L ≤ K*(C*α+1)*L := by
    have sc := mul_le_mul_of_nonneg_left size (mul_nonneg cn a)
    have ea : 2*C*α + 1 ≤ K := by nlinarith
    linarith only [sc,mul_le_mul_of_nonneg_right ea pl]
  have right : L ≤ C*(1+P^2)*(t-α*n) := by
    have d : K^2*(t-b) ≤ P^2*(t-α*n) :=
      mul_le_mul (pow_le_pow_left₀ kn kp 2) (by linarith) (by linarith) (sq_nonneg _)
    linarith only [left,mul_le_mul_of_nonneg_left gain kn,
      mul_le_mul_of_nonneg_left up cn,mul_le_mul_of_nonneg_left d cn]
  have bound := mul_le_mul_of_nonneg_left right (show 0 ≤ P+2 by linarith)
  linarith only [bound,size,mul_le_mul_of_nonneg_right kp pl]

lemma large_cycle {D C L x y : ℕ} (a : ℝ) (hd : a*D+2 ≤ D)
    (hx : a*L ≤ x) (hxy : x ≤ y) (dc : D ≤ C)
    (cases : L ≤ C*(y-x) ∨ D*(L-x) < L) :
    ((C:ℝ)*a+1)*L ≤ C*y := by
  have xy : (x:ℝ) ≤ y := by exact_mod_cast hxy
  rcases cases with h|h
  · have g : (L:ℝ) ≤ C*((y:ℝ)-x) := by
      simpa only [Nat.cast_mul,Nat.cast_sub hxy] using (Nat.cast_le (α:=ℝ)).mpr h
    linarith only [g,mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg (α:=ℝ) C)]
  have g : (D:ℝ)*((L:ℝ)-x) < L := by
    by_cases xl : x ≤ L
    · simpa only [Nat.cast_mul,Nat.cast_sub xl] using (Nat.cast_lt (α:=ℝ)).mpr h
    · have hL : 0 < L := lt_of_le_of_lt (by omega) h
      have ex : (L:ℝ) < x := by exact_mod_cast lt_of_not_ge xl
      exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by linarith))
        (by exact_mod_cast hL)
  have f : (L:ℝ) ≤ D*((y:ℝ)-a*L) := by
    linarith only [g,mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg (α:=ℝ) L),
      mul_le_mul_of_nonneg_left xy (Nat.cast_nonneg (α:=ℝ) D)]
  have e : (D:ℝ) ≤ C := by exact_mod_cast dc
  linarith only [f,mul_le_mul_of_nonneg_right e (show 0 ≤ (y:ℝ)-a*L by linarith)]

lemma finite_gain {B T : Set ℕ} (sub : B ⊆ T) (one : 1 ∈ T)
    (step : ∀ x ∈ B, x+1 ∈ T) {n : ℕ} (_hn : 0 < n) :
    ((Ioc 0 n).filter (· ∈ T)).card = n ∨
    ((Ioc 0 n).filter (· ∈ B)).card < ((Ioc 0 n).filter (· ∈ T)).card := by
  let V := (Ioc 0 n).filter (· ∈ T)
  let U := (Ioc 0 n).filter (· ∈ B)
  have f : U ⊆ V := fun x hx => mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩
  by_cases h : V ⊆ U
  · left
    have all (x : ℕ) (hx : 0 < x) (le : x ≤ n) : x ∈ V := by
      induction x with
      | zero => omega
      | succ x ih =>
        refine mem_filter.mpr ⟨mem_Ioc.mpr ⟨hx,le⟩,?_⟩
        by_cases z : x = 0
        · subst x; exact one
        exact step _ (mem_filter.mp (h (ih (by omega) (by omega)))).2
    have eq : V = Ioc 0 n := Subset.antisymm (filter_subset _ _) fun x hx =>
      all x (mem_Ioc.mp hx).1 (mem_Ioc.mp hx).2
    change V.card = n
    rw [eq,Nat.card_Ioc,Nat.sub_zero]
  · exact Or.inr (card_lt_card ⟨f,h⟩)

lemma rational_separator {B T : Set ℕ} (strict : schnirelmannDensity B < schnirelmannDensity T) :
    ∃ r s : ℕ, 0 < s ∧
      (∃ N : ℕ, 1 ≤ N ∧ s * ((Ioc 0 N).filter (· ∈ B)).card < r*N) ∧
      ∀ n : ℕ, 1 ≤ n → r*n ≤ s*((Ioc 0 n).filter (· ∈ T)).card := by
  obtain ⟨q,hq⟩ := exists_nat_one_div_lt (sub_pos.mpr strict)
  let s := q+1
  let r := ⌊schnirelmannDensity B * s⌋₊+1
  have hs : 0 < (s:ℝ) := by unfold s; positivity
  have low : schnirelmannDensity B < (r:ℝ)/s := by
    apply (lt_div_iff₀ hs).mpr
    simpa [r] using Nat.lt_floor_add_one (schnirelmannDensity B * s)
  have high : (r:ℝ)/s ≤ schnirelmannDensity T := by
    apply (div_le_iff₀ hs).mpr
    have g : 1/(s:ℝ) < schnirelmannDensity T - schnirelmannDensity B := by
      simpa [s] using hq
    have e : (r:ℝ) ≤ schnirelmannDensity B * s + 1 := by
      unfold r
      rw [Nat.cast_add,Nat.cast_one]
      exact add_le_add_left (Nat.floor_le (mul_nonneg schnirelmannDensity_nonneg hs.le)) _
    linarith [(div_lt_iff₀ hs).mp g]
  obtain ⟨N,hN,w⟩ := schnirelmannDensity_lt_iff.mp low
  refine ⟨r,s,by unfold s; omega,⟨N,hN,?_⟩,?_⟩
  · rw [mul_comm s]
    exact_mod_cast (div_lt_div_iff₀ (Nat.cast_pos.mpr hN) hs).mp w
  intro n hn
  rw [mul_comm s]
  exact_mod_cast (div_le_div_iff₀ hs (Nat.cast_pos.mpr hn)).mp
    (le_schnirelmannDensity_iff.mp high n hn)

lemma density_gain {B T : Set ℕ} (sub : B ⊆ T) (one : 1 ∈ T)
    (smooth : ∀ x ∈ B, ∀ a b : ℕ, x+2^a*3^b ∈ T)
    {D C : ℕ} (hd : 0 < D) (dc : D ≤ C)
    (alo : 1 ≤ schnirelmannDensity B * D)
    (ahi : schnirelmannDensity B * D + 2 ≤ D)
    (expansion : ∀ (k : ℕ) (X Y : Finset (ZMod (2^k))),
      X ⊆ Y → 2^k ≤ D*X.card → 2^k ≤ D*(2^k-X.card) →
      (∀ x ∈ X, ∀ a b : ℕ, 2^a*3^b ≤ 2^k → x+↑(2^a*3^b : ℕ) ∈ Y) →
      2^k ≤ C*(Y.card-X.card)) :
    schnirelmannDensity B < schnirelmannDensity T := by
  let α := schnirelmannDensity B
  let R := 4*C
  let P := 2*R+2
  let Z := (P+2)*C*(1+P^2)
  have hc : 0 < C := hd.trans_le dc
  have hr : 1 ≤ R := by unfold R; omega
  have hz : 0 < Z := by unfold Z; positivity
  have rz : R ≤ Z := by
    have e : P+2 ≤ Z := by
      unfold Z
      exact (Nat.le_mul_of_pos_right _ hc).trans (Nat.le_mul_of_pos_right _ (by positivity))
    unfold P at e
    omega
  have a0 : 0 ≤ α := schnirelmannDensity_nonneg
  have a1 : α ≤ 1 := schnirelmannDensity_le_one
  have pref (x : ℕ) (hx : 0 < x) : α*x ≤ (((Ioc 0 x).filter (· ∈ B)).card:ℝ) :=
    (le_div_iff₀ (Nat.cast_pos.mpr hx)).mp (le_schnirelmannDensity_iff.mp le_rfl x hx)
  refine lt_of_lt_of_le (show α < α+1/(Z:ℝ) from lt_add_of_pos_right _ (by positivity))
    (le_schnirelmannDensity_iff.mpr ?_)
  intro n hn
  let t := ((Ioc 0 n).filter (· ∈ T)).card
  let b := ((Ioc 0 n).filter (· ∈ B)).card
  have bt : b ≤ t := card_le_card (fun x hx =>
    mem_filter.mpr ⟨(mem_filter.mp hx).1,sub (mem_filter.mp hx).2⟩)
  have lower : α*n ≤ (b:ℝ) := pref n hn
  suffices h : (n:ℝ) ≤ Z*((t:ℝ)-α*n) by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    change (α + 1/(Z:ℝ))*n ≤ (t:ℝ)
    rw [add_mul,div_mul_eq_mul_div,one_mul]
    exact (le_sub_iff_add_le'.mp ((div_le_iff₀ (by positivity : 0 < (Z:ℝ))).mpr
      (by rwa [mul_comm _ (Z:ℝ)])))
  by_cases large : R+1 ≤ n
  · obtain ⟨k,K,kr,kp,sz,up⟩ := choose_blocks n R hr large
    let L := 2^k
    let X := ((Ioc 0 L).filter (· ∈ B)).image (fun x : ℕ => (x : ZMod L))
    let Y := ((Ioc 0 (L+L)).filter (· ∈ T)).image (fun x : ℕ => (x : ZMod L))
    obtain ⟨card,xy,closure⟩ := wrap_cycle sub smooth L
    have ax : α*L ≤ (X.card:ℝ) := by
      unfold X
      rw [card]
      exact pref L (by unfold L; positivity)
    have low : L ≤ D*X.card := by
      have g : (L:ℝ) ≤ D*(X.card:ℝ) := by
        change 1 ≤ α*D at alo
        linarith only [mul_le_mul_of_nonneg_right alo (Nat.cast_nonneg (α:=ℝ) L),
          mul_le_mul_of_nonneg_left ax (Nat.cast_nonneg (α:=ℝ) D)]
      exact_mod_cast g
    have gain : ((C:ℝ)*α+1)*L ≤ C*(Y.card:ℝ) := by
      apply large_cycle α ahi ax (card_le_card xy) dc
      by_cases good : L ≤ D*(L-X.card)
      · exact Or.inl (expansion k X Y xy low good closure)
      exact Or.inr (lt_of_not_ge good)
    have hL : ∀ x ∈ B, x+L ∈ T := fun x hx => by simpa [L] using smooth x hx k 0
    have prop : K*Y.card ≤ t+K^2*(t-b) := propagate sub hL sz
    have last : (K:ℝ)*Y.card ≤ t+(K:ℝ)^2*((t:ℝ)-b) := by
      simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_pow,Nat.cast_sub bt] using
        (Nat.cast_le (α:=ℝ)).mpr prop
    unfold Z
    push_cast
    apply transfer_estimate α t n b Y.card C P K L a0 a1 _ (by positivity) _ _ _ lower
      (by exact_mod_cast bt) gain last
    · exact_mod_cast hc
    · exact_mod_cast (show 4*C ≤ K from kr)
    · exact_mod_cast kp
    · exact_mod_cast up.le
  · have nz : (n:ℝ) ≤ Z := by exact_mod_cast (show n ≤ Z by omega)
    rcases finite_gain sub one (fun x hx => by simpa using smooth x hx 0 0) hn with full|inc
    · change t = n at full
      rw [full]
      have dz : (D:ℝ) ≤ Z := by exact_mod_cast (show D ≤ Z by unfold R at rz; omega)
      have bound : 1 ≤ (Z:ℝ)*(1-α) := by
        change α*D+2 ≤ D at ahi
        linarith [mul_le_mul_of_nonneg_right dz (sub_nonneg.mpr a1)]
      linarith only [mul_le_mul_of_nonneg_right bound (Nat.cast_nonneg (α:=ℝ) n)]
    · have h : (b:ℝ)+1 ≤ t := by exact_mod_cast (show b+1 ≤ t from inc)
      have := mul_le_mul_of_nonneg_left (show 1 ≤ (t:ℝ)-α*n by linarith) (Nat.cast_nonneg (α:=ℝ) Z)
      linarith

/-- Expansion only for subsets between one quarter and one half of a dyadic cycle. -/
def H1 : Prop :=
  ∃ A : ℕ, 0 < A ∧ ∀ (k : ℕ) (X Y : Finset (ZMod (2^k))),
    X ⊆ Y → 2^k ≤ 4*X.card → 2*X.card ≤ 2^k →
    (∀ x ∈ X, ∀ a b : ℕ, 2^a*3^b ≤ 2^k → x+↑(2^a*3^b : ℕ) ∈ Y) →
    2^k ≤ A*(Y.card-X.card)

/-- A finite translation lemma. Either the gap is already large, or one
can balance the sets while retaining every allowed translation. -/
def H2 : Prop :=
  ∀ D : ℕ, 0 < D → ∃ F : ℕ, 0 < F ∧
    ∀ (L : ℕ) [NeZero L] (X Y : Finset (ZMod L)),
    X ⊆ Y → L ≤ D*X.card → L ≤ D*(L-X.card) →
    L ≤ F*(Y.card-X.card) ∨
    ∃ U V : Finset (ZMod L), U ⊆ V ∧ L ≤ 4*U.card ∧ 2*U.card ≤ L ∧
      V.card-U.card ≤ F*(Y.card-X.card) ∧
      ∀ s : ZMod L, (∀ x ∈ X, x+s ∈ Y) → ∀ u ∈ U, u+s ∈ V

theorem main : H1 → H2 → OMA.R_Erdos1146_erdos_1146_R1.H2 := by
  rintro ⟨A,ha,balance⟩ amplify B ⟨p,q,hp,hq,pos⟩ ⟨m,hm,miss⟩
  let T : Set ℕ := {x | x ∈ B ∨ ∃ a b : ℕ, 2^a*3^b ≤ x ∧
    (x = 2^a*3^b ∨ x-2^a*3^b ∈ B)}
  have one : 1 ∈ T := Or.inr ⟨0,0,by decide,Or.inl (by decide)⟩
  have smooth : ∀ x ∈ B, ∀ a b : ℕ, x+2^a*3^b ∈ T := by
    intro x hx a b
    exact Or.inr ⟨a,b,by omega,Or.inr (by rwa [Nat.add_sub_cancel])⟩
  have sub : B ⊆ T := fun _ h => Or.inl h
  have unfoldT : ∀ x ∈ T, x ∈ B ∨ ∃ a b : ℕ, 2^a*3^b ≤ x ∧
      (x = 2^a*3^b ∨ x-2^a*3^b ∈ B) := fun _ h => h
  clear_value T
  let α := schnirelmannDensity B
  have h0 : 0 < α := by
    refine lt_of_lt_of_le (by positivity : 0 < (p:ℝ)/q) (le_schnirelmannDensity_iff.mpr ?_)
    intro n hn
    apply (div_le_div_iff₀ (Nat.cast_pos.mpr hq) (Nat.cast_pos.mpr hn)).mpr
    rw [mul_comm _ (q:ℝ)]
    exact_mod_cast pos n hn
  have h1 : α < 1 := lt_of_le_of_ne schnirelmannDensity_le_one fun e =>
    miss (schnirelmannDensity_eq_one_iff.mp e (show m ∈ ({0} : Set ℕ)ᶜ from
      (show m ≠ 0 by omega)))
  obtain ⟨D,hD⟩ := exists_nat_gt (max (1/α) (2/(1-α)))
  obtain ⟨l,r⟩ := max_lt_iff.mp hD
  have dp : 0 < D := by exact_mod_cast (lt_trans (by positivity : 0 < 1/α) l)
  have dl : 1 ≤ α*D := by rw [mul_comm]; exact ((div_lt_iff₀ h0).mp l).le
  have dr : α*D+2 ≤ D := by linarith [(div_lt_iff₀ (sub_pos.mpr h1)).mp r]
  obtain ⟨F,hF,amp⟩ := amplify D dp
  let C := D+A*F
  suffices strict : schnirelmannDensity B < schnirelmannDensity T by
    obtain ⟨r,s,hs,w,all⟩ := rational_separator (B:=B) (T:=T) strict
    refine ⟨r,s,hs,w,fun n hn => ?_⟩
    refine (all n hn).trans (Nat.mul_le_mul_left _ (card_le_card ?_))
    intro x hx
    exact mem_filter.mpr ⟨(mem_filter.mp hx).1,unfoldT _ (mem_filter.mp hx).2⟩
  refine density_gain (B:=B) (T:=T) sub one smooth dp (show D ≤ C by unfold C; omega)
    dl dr ?_
  intro k X Y xy lo hi preserve
  rcases amp _ X Y xy lo hi with big|⟨U,V,uv,lower,upper,small,keep⟩
  · have f : F ≤ C := (Nat.le_mul_of_pos_left _ ha).trans (Nat.le_add_left _ _)
    exact big.trans (Nat.mul_le_mul_right _ f)
  have g := balance k U V uv lower upper (fun _ hu a b h =>
    keep _ (fun x hx => preserve x hx a b h) _ hu)
  refine (g.trans (Nat.mul_le_mul_left A small)).trans ?_
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (Nat.le_add_left _ _)

end OMA.R_Erdos1146_erdos_1146_R1_H2_R1
