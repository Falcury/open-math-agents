import OMAReductions.R_oeis_a271578_R1
import Mathlib

-- Step oeis-a271578.R1.H1
-- Credit: @Falcury

/-
The same offsets were also used by @k-karthik-pai in PR 353494.
This independent construction extends the interval and checks
the exact lower cutoff for those offsets.

One fixed pattern suffices on the entire even interval from 628 through
2097152. Each block contains p, p+12, p+30, p+42. A start x encodes
p = 2*x+1. The four blocks are disjoint precisely when the sorted
starts avoid differences 6, 9, 15, 21. The result is sharp for this
pattern (626 is impossible). Other patterns can realize 626.

Bit n in sums xs k certifies a k-element sublist of sum n. After
selecting four blocks, shifting by 44 accounts for the constant part
of half the line sum. The long list is separated by at least 22.
The three small lists use the exact difference test near the lower end.
-/

namespace OMA.Range271578
open Finset OMA.S_oeis_a271578

def sums : List ℕ → ℕ → ℕ
  | [], k => if k = 0 then 1 else 0
  | _::_, 0 => 1
  | a::xs, k+1 => sums xs (k+1) ||| (sums xs k <<< a)

def sought : ℕ := (2^1048577 - 1) ^^^ (2^314 - 1)
def marks (xs : List ℕ) := sums xs 4 <<< 44

set_option maxRecDepth 8192 in
def starts0 : List ℕ :=
  [5,29,68,90,113,168,194,224,278,300,363,398,470,504,575,
   638,740,783,873,993,1034,1119,1190,1289,1323,1349,1448,1518,1650,1749,
   1848,1910,1938,2114,2225,2345,2478,2504,2583,2703,2913,3050,3128,3330,3485,
   3513,3743,3773,3953,4040,4089,4338,4403,4499,4640,4695,4800,5069,5129,5559,
   5643,5844,5948,6119,6189,6455,6648,6728,6839,7194,7313,7370,7638,7880,7938,
   8030,8309,8694,8769,9023,9084,9350,9603,9695,9770,9848,9974,10109,10260,10743,
   10778,10925,11339,11514,11663,11894,11928,12045,12423,12969,13070,13334,13424,13515,13620,
   13868,14028,14138,14309,14589,14784,15105,15414,15519,15573,16478,16574,16658,16793,17064,
   17228,17534,17564,17703,18264,18374,18450,18579,18768,19094,19143,19395,19430,19874,19913,
   20298,20600,21098,22014,22044,22079,22253,22349,22778,23030,23070,23969,24039,24170,25703,
   25775,26270,26909,27060,27893,28083,28244,28523,28818,29015,29268,29483,29678,30248,30974,
   31365,31793,32289,32549,32703,32793,32843,32975,33360,33740,33773,33888,34595,34949,35484,
   35658,35918,36429,37094,37343,37415,37590,37770,38618,38739,38865,39233,39270,39668,39828,
   40104,40335,40494,41004,41070,41228,41523,41789,41945,42489,42545,43155,43469,43755,43965,
   44535,44883,44988,45234,45690,45954,46178,46313,46389,46523,46968,47265,47390,47958,48068,
   48378,48914,48965,49188,49448,51000,51414,51828,51975,52340,53130,54458,54783,55454,55790,
   56124,56279,56454,56525,56565,56664,56859,56945,57000,57134,57324,57875,57924,58164,58619,
   58749,59415,59513,59829,59898,60185,60368,60438,60569,60789,61019,61895,61955,62223,62748,
   63099,63903,64469,64748,64853,65028,65105,65168,65738,65850,66249,66333,66620,66900,67023,
   67544,67779,69293,69539,70160,70818,71009,71195,72750,73010,73080,73403,74235,74528,74690,
   74745,76040,76188,76404,76728,77145,77910,78294,78503,78588,78818,79164,80319,80765,80865,
   81584,81920,81990,82139,82755,83300,83504,85170,85764,85814,86588,86765,86808,87024,87974,
   88194,88299,88388,88488,89298,89454,89720,89969,91049,92139,92763,92840,93003,93590,93668,
   94130,94758,95135,96045,96285,96423,96474,97035,97614,99048,99198,99464,100940,101654,101709,
   101988,102753,102975,103004,103089,103613,103739,104049,105048,105413,105593,105840,106653,107010,107219,
   107364,109299,109494,109520,109970,110180,110438,110598,110999,111168,111503,111608,112104,112670,112959,
   113183,113573,113729,114869,115023,115163,116334,117249,117384,117473,118433,118635,118665,120518,120645,
   120890,120975,121239,121295,121323,121598,121695,122190,122225,122345,122855,123248,123704,123884,124010,
   124298,124353,124593,125354,125595,125985,126069,126434,126953,127020,127428,127464,127728,127818,128084,
   129050,129269,129345,129885,130269,130529,131054,131585,131613,131745,131934,132035,132459,133593,133694,
   133719,133818,134373,134594,134874,135533,136128,136158,136184,136479,136848,137333,137465,137849,137984,
   138179,139755,139803,140448,140979,141029,141770,142254,142710,142799,143228,143360,143568,143619,144494,
   144549,145248,145928,146175,146403,147084,147915,148238,149679,150659,150729,151143,151275,151488,152255,
   152550,152760,152999,153173,154539,155394,155664,156099,156185,156974,157758,158660,159080,159129,159320,
   159390,159558,160328,160455,160644,161033,161768,162044,162489,162525,162594,163218,163638,163898,165305,
   165570,165653,168245,168819,168930,169070,169133,169380,170448,170640,170808,171395,171690,171758,171893,
   172863,173313,173565,173598,173643,173789,173858,174194,174678,175349,175505,176184,176240,176729,177498,
   177764,178274,178473,178599,178673,179208,179688,180473,180710,180734,181095,181973,182145,182328,182439,
   183084,183594,184023,184049,184989,185045,185528,185645,186068,186338,186408,187370,187403,187983,188405,
   189068,189638,190685,191499,192123,192513,192564,192624,193059,193185,194955,195203,195930,196050,196104,
   196160,196848,196988,197358,197615,199155,199785,199863,201164,202209,202844,203595,204933,205238,205535,
   205854,207009,207339,207579,207815,208250,208580,208755,208860,209088,209354,209783,210159,210384,210573,
   210848,211028,211434,211545,211589,211713,211988,212078,212115,213030,213365,214815,214943,215439,215493,
   216263,216614,216923,217089,217764,218748,219105,219714,220268,220899,221054,221228,221345,221558,222263,
   222578,224078,224964,225035,225393,225443,225650,226598,227715,228305,229013,229458,230453,231033,231603,
   232448,232538,236144,236993,237998,239195,239400,239450,240143,240918,241604,243320,244098,244994,246008,
   246308,247304,247359,247673,247878,248724,248829,249374,249824,250083,250500,251343,251669,252663,252740,
   253035,253085,253224,253449,253658,253898,254450,256289,256859,257319,257825,258728,259358,259754,260190,
   260504,261338,261864,262094,262485,262848,263318,264614,264690,265118,265350,267099,267308,268028,268140,
   268224,268343,268499,269354,269564,269654,271040,271125,271493,271920,272958,273678,273720,274853]

def starts1 : List ℕ :=
  [5,8,15,33,35,68,75,99,113,125,168,194,239,278,300,
   363,398,470,509,510,575,638,740,783,785,873,993,1034,1119,1190,
   1289,1338,1349,1448,1518,1665,1758,1848,1910,1938,2115,2120,2225]

def starts2 : List ℕ :=
  [5,8,15,33,35,68,90,113,125,183,194,224,278,300,363,
   398,470,509,510,575,638,740,783,785,873,993,1049,1119,1190,1289,
   1323,1349,1448,1518,1650,1749,1848,1910,1938,2115,2120,2225]

def starts3 : List ℕ :=
  [5,8,15,35,48,68,75,99,119,183,209,239,278,315,363,
   398,470,509,510,575,638,740,783,785,873,993,1034,1119,1190,1289,
   1323,1349,1448,1518,1665,1749,1848,1910,1938,2114,2115,2225]

def table := marks starts0 ||| marks starts1 ||| marks starts2 ||| marks starts3

set_option maxRecDepth 8192 in
theorem covers : table &&& sought = sought := by decide +kernel

theorem sums_sound (xs : List ℕ) (k n : ℕ) (h : (sums xs k).testBit n = true) :
    ∃ ys : List ℕ, ys.Sublist xs ∧ ys.length = k ∧ ys.sum = n := by
  induction xs generalizing k n with
  | nil =>
    cases k with
    | zero =>
      have hn : n = 0 := by
        rw [sums] at h
        change Nat.testBit (2^0) n = true at h
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        omega
      exact ⟨[], .slnil, rfl, hn.symm⟩
    | succ k => simp [sums] at h
  | cons a xs ih =>
    cases k with
    | zero =>
      have hn : n = 0 := by
        rw [sums] at h
        change Nat.testBit (2^0) n = true at h
        rw [Nat.testBit_two_pow, decide_eq_true_eq] at h
        omega
      exact ⟨[], List.nil_sublist _, rfl, hn.symm⟩
    | succ k =>
      simp only [sums, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
        Bool.and_eq_true, decide_eq_true_eq] at h
      rcases h with h | ⟨ha,h⟩
      · obtain ⟨ys,hy,hl,hs⟩ := ih _ _ h
        exact ⟨ys,hy.cons _,hl,hs⟩
      · obtain ⟨ys,hy,hl,hs⟩ := ih _ _ h
        exact ⟨a :: ys,hy.cons_cons _,by simp [hl],by simp [hs, Nat.add_sub_of_le ha]⟩

def Apart (x y : ℕ) : Prop :=
  x < y ∧ x+6 ≠ y ∧ x+9 ≠ y ∧ x+15 ≠ y ∧ x+21 ≠ y

def Four (x : ℕ) : Prop :=
  (2*x+1).Prime ∧ (2*x+13).Prime ∧ (2*x+31).Prime ∧ (2*x+43).Prime

def Pattern (s : ℕ) : Prop := ∃ a b c d : ℕ, [a,b,c,d].Pairwise Apart ∧
  Four a ∧ Four b ∧ Four c ∧ Four d ∧ 2*(a+b+c+d+44) = s

def Good (xs : List ℕ) : Prop := xs.Pairwise Apart ∧ ∀ x ∈ xs, Four x

lemma pattern_of_sublist (xs ys : List ℕ) (hg : Good xs) (hy : ys.Sublist xs)
    (hl : ys.length = 4) : Pattern (2*(ys.sum+44)) := by
  obtain ⟨a,b,c,d,rfl⟩ := List.length_eq_four.mp hl
  have hh : ∀ x ∈ [a,b,c,d], Four x := fun x hx => hg.2 x (hy.subset hx)
  refine ⟨a,b,c,d,hg.1.sublist hy,hh a (by simp),hh b (by simp),hh c (by simp),
    hh d (by simp),?_⟩
  simp only [List.sum_cons,List.sum_nil,Nat.add_zero,Nat.add_assoc]

theorem marks_sound {xs : List ℕ} (hg : Good xs) (n : ℕ)
    (h : (marks xs).testBit n = true) : Pattern (2*n) := by
  unfold marks at h
  rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨ys,hy,hl,hs⟩ := sums_sound xs 4 (n-44) h.2
  have hp := pattern_of_sublist xs ys hg hy hl
  rw [hs,Nat.sub_add_cancel h.1] at hp
  exact hp

-- Primality by factorial gcd, as in my A234567 proof.
def small (m : ℕ) : Bool :=
  if m ≤ 46 then decide m.Prime
  else if m ≤ 1024 then m.gcd (Nat.factorial 46) == 1
  else decide (m < 1048576) && (m.gcd (Nat.factorial 1024) == 1)

theorem by_factorial {m b : ℕ} (hm : 1 < m) (hlim : m < b*b)
    (hg : m.gcd (Nat.factorial b) = 1) : m.Prime := by
  have low := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp
    (show m.Coprime (Nat.factorial b) from hg)
  by_contra hn
  have high := Nat.minFac_sq_le_self (by omega : 0 < m) hn
  rw [pow_two] at high
  exact (not_le_of_gt hlim) ((Nat.mul_le_mul low.le low.le).trans high)

theorem small_sound (m : ℕ) (h : small m = true) : m.Prime := by
  unfold small at h
  split_ifs at h
  · exact of_decide_eq_true h
  · exact by_factorial (b := 46) (by omega) (by omega) (beq_iff_eq.mp h)
  · simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
    exact by_factorial (b := 1024) (by omega) h.1 h.2


def quad (x : ℕ) := small (2*x+1) && small (2*x+13) && small (2*x+31) && small (2*x+43)

theorem quad_sound {x : ℕ} (h : quad x = true) : Four x := by
  simp only [quad, Bool.and_eq_true] at h
  exact ⟨small_sound _ h.1.1.1, small_sound _ h.1.1.2, small_sound _ h.1.2, small_sound _ h.2⟩

instance : DecidableRel Apart := fun a b => by unfold Apart; infer_instance

def spaced : ℕ → List ℕ → Bool
  | _, [] => true
  | m, a::xs => decide (m ≤ a) && spaced (a+22) xs

lemma spaced_sound (m : ℕ) (xs : List ℕ) (h : spaced m xs = true) :
    xs.Pairwise Apart ∧ ∀ x ∈ xs, m ≤ x := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    simp only [spaced, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨hp,hl⟩ := ih _ h.2
    rw [List.pairwise_cons]
    refine ⟨⟨fun b hb => ?_,hp⟩,?_⟩
    · have := hl b hb
      unfold Apart
      omega
    · intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact h.1
      · have := hl b hb
        omega

lemma certify (xs : List ℕ) (hp : xs.Pairwise Apart) (hq : xs.all quad = true) : Good xs :=
  ⟨hp,fun _ hx => quad_sound (List.all_eq_true.mp hq _ hx)⟩

set_option maxRecDepth 8192 in
theorem ok0 : Good starts0 :=
  certify _ (spaced_sound 0 _ (by decide +kernel)).1 (by decide +kernel)
theorem ok1 : Good starts1 :=
  certify _ (by decide +kernel) (by decide +kernel)
theorem ok2 : Good starts2 :=
  certify _ (by decide +kernel) (by decide +kernel)
theorem ok3 : Good starts3 :=
  certify _ (by decide +kernel) (by decide +kernel)

theorem pattern_range (n : ℕ) (he : Even n) (hl : 626 < n) (hu : n ≤ 2097152) :
    Pattern n := by
  obtain ⟨x,hx⟩ := he
  have ht : sought.testBit x = true := by
    simp only [sought, Nat.testBit_xor, Nat.testBit_two_pow_sub_one,
      decide_eq_true (show x < 1048577 by omega), decide_eq_false (show ¬ x < 314 by omega)]
    rfl
  have h := congrArg (fun z : ℕ => z.testBit x) covers
  simp only [Nat.testBit_and, ht, Bool.and_true, table, Nat.testBit_or, Bool.or_eq_true] at h
  rw [show n = 2*x by omega]
  rcases h with ((h|h)|h)|h
  · exact marks_sound ok0 x h
  · exact marks_sound ok1 x h
  · exact marks_sound ok2 x h
  · exact marks_sound ok3 x h

def pool : List ℕ := [5,8,14,15,20,29,33,35,48,68,75,90,99,113,119,125,168,183,194,209,224,239]

set_option maxRecDepth 8192 in
theorem complete_pool : ∀ x ∈ List.range 270, (2*x+1).Prime → (2*x+13).Prime →
    (2*x+31).Prime → (2*x+43).Prime → x ∈ pool := by decide +kernel

theorem pool_mem (x : ℕ) (hf : Four x) (hx : x < 270) : x ∈ pool :=
  complete_pool x (List.mem_range.mpr hx) hf.1 hf.2.1 hf.2.2.1 hf.2.2.2

set_option maxRecDepth 8192 in
theorem impossible : ∀ a ∈ pool, ∀ b ∈ pool, Apart a b → ∀ c ∈ pool,
    Apart a c → Apart b c → let d := 269 - (a+b+c)
    d ∈ pool → Apart a d → Apart b d → Apart c d → False := by decide +kernel

theorem sharp : ¬ Pattern 626 := by
  rintro ⟨a,b,c,d,hp,ha,hb,hc,hd,hs⟩
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hp
  rcases hp with ⟨⟨hab,hac,had⟩,⟨hbc,hbd⟩,hcd,_⟩
  have hi := impossible a (pool_mem a ha (by omega)) b (pool_mem b hb (by omega)) hab
    c (pool_mem c hc (by omega)) hac hbc
  dsimp only at hi
  rw [show 269 - (a+b+c) = d by omega] at hi
  exact hi (pool_mem d hd (by omega)) had hbd hcd

-- The orthogonal diagonal Latin squares and the line-sum argument
-- are adapted from @vmancier's parent reduction.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/462fdb135d29d7219ade7eccf5b89bbc948bb5a8/reductions/oeis-a271578.R1.lean
private def L1 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![2, 3, 0, 1], ![3, 2, 1, 0], ![1, 0, 3, 2]]
private def L2 : Fin 4 → Fin 4 → Fin 4 := ![![0, 1, 2, 3], ![3, 2, 1, 0], ![1, 0, 3, 2], ![2, 3, 0, 1]]
private def shift : Fin 4 → ℕ := ![1,13,31,43]
private def tile (x : ℕ) (u : Fin 4) := 2*x + shift u
private def grid (a b c d : ℕ) (i j : Fin 4) :=
  tile (![a,b,c,d] (L1 i j)) (L2 i j)

theorem disjoint {x y : ℕ} (h : Apart x y) (i j : Fin 4) : tile x i ≠ tile y j := by
  unfold Apart at h
  fin_cases i <;> fin_cases j <;> simp [tile,shift] <;> omega

theorem orthogonal : ∀ i j k l : Fin 4, L1 i j = L1 k l → L2 i j = L2 k l → i = k ∧ j = l :=
  by decide +kernel

set_option maxHeartbeats 1500000 in
theorem unique_tile (a b c d : ℕ) (hp : [a,b,c,d].Pairwise Apart)
    (u v i j : Fin 4) (h : tile (![a,b,c,d] u) i = tile (![a,b,c,d] v) j) :
    u = v ∧ i = j := by
  simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq_or_imp, forall_eq, List.Pairwise.nil, and_true] at hp
  rcases hp with ⟨⟨hab,hac,had⟩,⟨hbc,hbd⟩,hcd,_⟩
  have self : ∀ x : ℕ, tile x i = tile x j → i = j := by
    intro x e
    have hh : ∀ p q : Fin 4, shift p = shift q → p = q := by decide
    exact hh i j (Nat.add_left_cancel e)
  fin_cases u <;> fin_cases v <;> simp at h ⊢
  all_goals first
    | exact self _ h
    | exact disjoint hab _ _ h
    | exact disjoint hac _ _ h
    | exact disjoint had _ _ h
    | exact disjoint hbc _ _ h
    | exact disjoint hbd _ _ h
    | exact disjoint hcd _ _ h
    | exact disjoint hab _ _ h.symm
    | exact disjoint hac _ _ h.symm
    | exact disjoint had _ _ h.symm
    | exact disjoint hbc _ _ h.symm
    | exact disjoint hbd _ _ h.symm
    | exact disjoint hcd _ _ h.symm

set_option maxHeartbeats 1500000 in
theorem realize {s : ℕ} (hp : Pattern s) : IsMagicSum s := by
  obtain ⟨a,b,c,d,hp,ha,hb,hc,hd,rfl⟩ := hp
  refine ⟨grid a b c d, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j
    have all : ∀ u : Fin 4, Four (![a,b,c,d] u) := by
      intro u
      fin_cases u
      · exact ha
      · exact hb
      · exact hc
      · exact hd
    have q := all (L1 i j)
    unfold grid
    generalize L2 i j = t
    fin_cases t
    · exact q.1
    · exact q.2.1
    · exact q.2.2.1
    · exact q.2.2.2
  · intro i j k l h
    obtain ⟨hu,hv⟩ := unique_tile a b c d hp (L1 i j) (L1 k l) (L2 i j) (L2 k l) h
    exact orthogonal i j k l hu hv
  · intro i
    fin_cases i <;> simp [Fin.sum_univ_four, grid, tile, shift, L1, L2] <;> ring
  · intro j
    fin_cases j <;> simp [Fin.sum_univ_four, grid, tile, shift, L1, L2] <;> ring
  · simp [Fin.sum_univ_four, grid, tile, shift, L1, L2]
    ring
  · simp [Fin.sum_univ_four, grid, tile, shift, L1, L2, Fin.rev]
    ring

theorem even_range (n : ℕ) (he : Even n) (hl : 626 < n) (hu : n ≤ 2097152) :
    IsMagicSum n := realize (pattern_range n he hl hu)

end OMA.Range271578

theorem OMA.solution : OMA.R_oeis_a271578_R1.H1 := by
  intro n he hl hu
  exact OMA.Range271578.even_range n he (by omega) (by omega)
