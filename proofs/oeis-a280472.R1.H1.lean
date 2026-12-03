import OMAReductions.R_oeis_a280472_R1

/-! Qing-Hu Hou previously verified the conjecture numerically through 10^9.
Here the kernel checks the strict partition counts by subset-sum recursion,
and the octagonal sums by a finite bit mask. -/
namespace A280472Finite
open OMA.S_oeis_a280472

private def subsets (k n : ℕ) := (Finset.Icc 1 k).powerset.filter fun s => ∑ i ∈ s, i = n

private lemma mem_subsets {k n : ℕ} {s : Finset ℕ} : s ∈ subsets k n ↔
    (∀ i ∈ s, 1 ≤ i ∧ i ≤ k) ∧ ∑ i ∈ s, i = n := by
  simp [subsets, Finset.subset_iff]

private lemma q_subsets (n : ℕ) : q n = (subsets n n).card := by
  apply Finset.card_bij (fun (p : n.Partition) _ => p.parts.toFinset)
  · intro p hp
    have hnd : p.parts.Nodup := (Finset.mem_filter.mp hp).2
    apply mem_subsets.mpr
    refine ⟨fun i hi => ⟨p.parts_pos (by simpa using hi),Nat.Partition.le_of_mem_parts (by simpa using hi)⟩,?_⟩
    simpa [Finset.sum,Multiset.toFinset_val,hnd.dedup] using p.parts_sum
  · intro p hp t ht he
    apply Nat.Partition.ext
    have hd := congrArg Finset.val he
    simpa [Multiset.toFinset_val,(Finset.mem_filter.mp hp).2.dedup,(Finset.mem_filter.mp ht).2.dedup] using hd
  · intro s hs
    obtain ⟨hpos,hsum⟩ := mem_subsets.mp hs
    let p : n.Partition := ⟨s.val,fun hi => (hpos _ hi).1,by simpa only [Finset.sum,Multiset.map_id'] using hsum⟩
    exact ⟨p,Finset.mem_filter.mpr ⟨Finset.mem_univ _,s.nodup⟩,by simp [p]⟩

private def ways : ℕ → ℕ → ℕ
  | 0,n => if n=0 then 1 else 0
  | k+1,n => ways k n + if k+1 ≤ n then ways k (n-(k+1)) else 0

private lemma ways_count (k n : ℕ) : (subsets k n).card = ways k n := by
  induction k generalizing n with
  | zero => by_cases h : n=0 <;> simp [subsets,ways,Finset.filter_singleton,h,eq_comm]
  | succ k ih =>
    let A := subsets k n
    let B := if k+1 ≤ n then subsets k (n-(k+1)) else ∅
    have no_top {s : Finset ℕ} (hs : s ∈ B) : k+1 ∉ s := by
      dsimp [B] at hs
      split at hs
      · intro h
        have := (mem_subsets.mp hs).1 _ h
        omega
      · simp at hs
    have split_sets : subsets (k+1) n = A ∪ B.image (insert (k+1)) := by
      ext s
      constructor
      · intro hs
        obtain ⟨hbound,hsum⟩ := mem_subsets.mp hs
        by_cases h : k+1 ∈ s
        · apply Finset.mem_union.mpr ∘ Or.inr
          have hins := Finset.insert_erase h
          have hsum' := Finset.sum_erase_add (s:=s) (fun i : ℕ => i) h
          have hle : k+1 ≤ n := by omega
          refine Finset.mem_image.mpr ⟨s.erase (k+1),?_,hins⟩
          simp only [B,if_pos hle]
          exact mem_subsets.mpr ⟨fun i hi => by obtain ⟨hne,hi'⟩ := Finset.mem_erase.mp hi; have := hbound i hi'; omega,by omega⟩
        · apply Finset.mem_union.mpr ∘ Or.inl
          exact mem_subsets.mpr ⟨fun i hi => by have := hbound i hi; have : i≠k+1 := fun e => h (e ▸ hi); omega,hsum⟩
      · intro hs
        rcases Finset.mem_union.mp hs with ha | hb
        · obtain ⟨hu,he⟩ := mem_subsets.mp ha
          exact mem_subsets.mpr ⟨fun i hi => ⟨(hu i hi).1,(hu i hi).2.trans (Nat.le_succ _)⟩,he⟩
        · obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
          have hnot := no_top ht
          dsimp [B] at ht
          split at ht
          · rename_i hle
            obtain ⟨hu,he⟩ := mem_subsets.mp ht
            refine mem_subsets.mpr ⟨?_,?_⟩
            · intro i hi
              rcases Finset.mem_insert.mp hi with rfl | h
              · omega
              · have := hu i h; omega
            · rw [Finset.sum_insert hnot]; omega
          · simp at ht
    have hdis : Disjoint A (B.image (insert (k+1))) := by
      apply Finset.disjoint_left.mpr
      intro s ha hb
      obtain ⟨s,_,rfl⟩ := Finset.mem_image.mp hb
      have := (mem_subsets.mp ha).1 _ (Finset.mem_insert_self _ _)
      omega
    have hinj : Set.InjOn (insert (k+1)) (B : Set (Finset ℕ)) := by
      intro x hx y hy he
      simpa [no_top hx,no_top hy] using congrArg (fun s : Finset ℕ => s.erase (k+1)) he
    rw [split_sets,Finset.card_union_of_disjoint hdis,Finset.card_image_of_injOn hinj]
    by_cases h : k+1 ≤ n <;> simp [A,B,ways,h,ih]

private def collect (values : List ℕ) (f : ℕ → ℕ) : ℕ :=
  values.foldr (fun i acc => f i ||| acc) 0

private lemma collect_sound (values : List ℕ) (f : ℕ → ℕ) (n : ℕ)
    (h : (collect values f).testBit n = true) : ∃ i ∈ values, (f i).testBit n = true := by
  induction values with
  | nil => simp [collect] at h
  | cons i values ih =>
    change ((f i) ||| collect values f).testBit n = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with hi | hs
    · exact ⟨i,by simp,hi⟩
    · obtain ⟨j,hj,hb⟩ := ih hs
      exact ⟨j,List.mem_cons_of_mem _ hj,hb⟩

private def values := collect (List.range 44) fun m => 2^(ways m m)
private def valuesCache : ℕ := 0x400000000000000000000000000000000000000000000040000000000000000000000000000000000000000100000000000000000000000000000000000020000000000000000000000000000000040000000000000000000000000000100000000000000000000000001000000000000000000000010000000000000000000020000000000000000010000000000000001000000000000004000000000001000000000010000000001000000004000000100000020000040000400010002001001004040410844957e

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem values_checked : values = valuesCache := by decide +kernel

private def second := collect (List.range 59) fun y => valuesCache <<< (y*(3*y+2))
private def secondCache : ℕ := 0x4000000000000000000000000000000000000000000000400000000000000000000000000000000000000009000000000000000000000000000000000000200000000800000000000000000000000400000000000000402000000000001000000000000000000000000410000040000000000000000100000000800000000000a0010000000000000210000000000000001000002002008004000000000001000020000014000000005000060004000000100010020000040000400012006001501004048410844957e020010000080200080000030020000080000002200010400000800008003208042020020084808210892afd02000400401000002000104000000400001010002002000004000440201010200100100c040410844957e08000000021000000002000000008020000201000040000a8000090022000400200240808082148b7afc00002001000000004100000001400000012000042400004000250001000200100900c040419846957e00000020000002002000020008000001a002000400000803008000200044024020084828231892afc000010000040001010000004400024100000020000142000408010002009009005040412844957e000200020000220008000082010002000000402005800008000200044020020080809210892afc01004001040100000400402000010000812000204000040001900a001001004042410844957e22820000002200000009000400200200040100080002c000204060020020081808210c92afc000004001000008024000000100000022001048000400019002001001006840410866977e00000402000001008000200200002140400080000802420004042002108081825489aafc00000100002000410000110000a020000040001408810002001003024642410864957e0000200100020a0000006001000400000c2000c0002000480350200c0808210892afc001021100004008000102000820001040008400010222003003004040430844957e03200000408000040300000042800080400c010200041060020080819210892bfd008000804000002500001020000248020400010002001003004060410a45d57e000008080001002020004400014800008000241040020020090908230c93afc000004002001300000020008040002402012002041001e24041410846957e0000850200020100004050008000488016000481200300a0808211892afc007000020102000028040842000402410202001021004040412844957f091000002c000044000408080091002000400302200808092138b2afc0000001000080224000402024000104030210011440c341094495fe00000200c040400100801208000a2205002002108180a210896afc40010a00022044004218040101002300300100614041084c957e8463000424000018000280202110400200234c0808214c92bfc1000000200020410004020b000280110702424041c844d57e00000046102080100849020054202102028280c298892bfd00002700284022042001010601300500404841a844b57e52140008080001800220004702002108ca0ca30993afe02000004803050001c01200104140c040512e44957e400200a1200b020a01048028026081808312892afc04256400040001200252100b8048627109c4957e010c10008403208041034862082928a149b2afc0421004024f3182009001104244690847b57e892009040206045026028180908730896afe44248401420a101201204441450b4c9d7f00c5003269400643a42a2828610ad3efc400338002031301406c50550bd4977e0242030403604300a280a256992ffc430043a011010d41606b4846f5fe624159620522182848238f93afc2020113610040e0432845977e163021a321cb848610b92bfe2410134a5051c90a65957f0282604a0f092128d2eff181214960432a4c957e234480c78312c93afda16060534a76977e0908ab2338f3afe1c545684ff5ff80f331adeeff492a4e9dff216bd2ffcbd4f77ec96afd9dfebffe

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem second_checked : second = secondCache := by decide +kernel

private def sums := collect (List.range 59) fun x => secondCache <<< (x*(3*x-2))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 4000000 in
private theorem complete_mask : ((sums ||| 1) &&& (2^10001-1))=2^10001-1 := by decide +kernel

private theorem represents (n : ℕ) (hn : 0<n) (hmax : n≤10000) : ∃ x y v, P n x y v := by
  have ht := congrArg (fun w : ℕ => w.testBit n) complete_mask
  have h0 : (1:ℕ).testBit n = false := by
    simpa only [Nat.pow_zero] using
      (show (2^0 : ℕ).testBit n = false by rw [Nat.testBit_two_pow]; simp [Nat.ne_of_lt hn])
  have hs : sums.testBit n = true := by
    change (((sums ||| 1) &&& (2^10001-1)).testBit n) = (2^10001-1 : ℕ).testBit n at ht
    simpa only [Nat.testBit_and,Nat.testBit_or,Nat.testBit_two_pow_sub_one,h0,
      decide_eq_true (show n<10001 by omega), Bool.or_false,Bool.and_true] using ht
  obtain ⟨x,_,hx⟩ := collect_sound _ _ _ hs
  change (secondCache <<< (x*(3*x-2))).testBit n = true at hx
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hx
  have hybits : second.testBit (n-x*(3*x-2)) = true := second_checked ▸ hx.2
  obtain ⟨y,_,hy⟩ := collect_sound _ _ _ hybits
  change (valuesCache <<< (y*(3*y+2))).testBit (n-x*(3*x-2)) = true at hy
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at hy
  have hmBits : values.testBit (n-x*(3*x-2)-y*(3*y+2)) = true := values_checked ▸ hy.2
  obtain ⟨m,_,hm⟩ := collect_sound _ _ _ hmBits
  change (2^(ways m m)).testBit (n-x*(3*x-2)-y*(3*y+2)) = true at hm
  rw [Nat.testBit_two_pow,decide_eq_true_eq] at hm
  exact ⟨x,y,ways m m,⟨m,(q_subsets m).trans (ways_count m m)⟩,by omega⟩

private theorem finite_representations (n : ℕ) :
    {t : ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2}.Finite := by
  apply ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))).subset
  rintro ⟨x,y,v⟩ ⟨_,he⟩
  change x*(3*x-2)+y*(3*y+2)+v=n at he
  change x ≤ n ∧ y ≤ n ∧ v ≤ n
  have hx : x ≤ x*(3*x-2) := by
    rcases x with _|x
    · decide
    · apply Nat.le_mul_of_pos_right; omega
  have hy : y ≤ y*(3*y+2) := Nat.le_mul_of_pos_right _ (by omega)
  omega

end A280472Finite

theorem OMA.solution : OMA.R_oeis_a280472_R1.H1 := by
  intro n hn hmax
  obtain ⟨x,y,v,h⟩ := A280472Finite.represents n hn hmax
  exact (Set.ncard_pos (A280472Finite.finite_representations n)).mpr ⟨(x,y,v),h⟩
