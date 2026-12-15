import FormalConjectures.OEIS.«232616»

-- Reduction OeisA232616.conjecture_2.R3
-- Credit: @Falcury

/-!
A conditional finite search outside fixed small signatures in Sun's equation.

The abc input is only for coprime neighbours with a logarithmically small gap.
It is conjectural. Dividing by the gcd does not cause a loss in the final bound:
the gap in the radical also gets divided by this gcd. For any s ≤ m this gives
x^(n*(3*s-5)) ≤ (n*x)^(5*s). We use s = 2, 3, 5, 7, 10 for n ≥ 3.

The finite search is certified below by tables of integer roots. This leaves
two fixed lists of small signatures with unrestricted bases (H2 and H3).
For passage to prime exponents we reuse the gap argument of @BulletproofXXII
from R2, with the three source links below.
-/

namespace OMA.R_OeisA232616_conjecture_2_R3

open UniqueFactorizationMonoid

/-- The quality ≤ 5/3 inequality for triples with gap a ≤ log₂ c. -/
def H1 : Prop :=
  ∀ a b c : ℕ, 0 < a → 0 < b → a.Coprime b → a + b = c → 2 ^ a ≤ c →
    c ^ 3 ≤ radical (a * b * c) ^ 5

/-- Odd exponents through 13 on the left, squares on the right. -/
def H2 : Prop :=
  ∀ x y n : ℕ, 1 < x → 1 < y → 1 < n → n ≤ 13 → ¬ 2 ∣ n →
    x ^ n = n + y ^ 2 → x = 2 ∧ n = 7 ∧ y = 11

/-- Only the three odd primes through 7 remain in the x² − 2 problem. -/
def H3 : Prop :=
  ∀ x y p : ℕ, 1 < x → 1 < y → p.Prime → 3 ≤ p → p ≤ 7 →
    x ^ 2 ≠ 2 + y ^ p

lemma small_gap {g a c : ℕ} (hg : 0 < g) (ha : 0 < a)
    (h : 2 ^ (g * a) ≤ g * c) : 2 ^ a ≤ c := by
  apply Nat.le_of_mul_le_mul_left _ hg
  have he : a + (g - 1) ≤ g * a := by
    have := Nat.mul_le_mul_left (g - 1) (show 1 ≤ a from ha)
    rw [mul_one] at this
    rw [Nat.sub_mul, one_mul] at this
    have := Nat.mul_le_mul_right a (show 1 ≤ g from hg)
    omega
  calc
    g * 2 ^ a ≤ 2 ^ (g - 1) * 2 ^ a :=
      Nat.mul_le_mul_right _ (by have : g - 1 < 2 ^ (g - 1) := Nat.lt_two_pow_self; omega)
    _ = 2 ^ (a + (g - 1)) := by rw [mul_comm, pow_add]
    _ ≤ 2 ^ (g * a) := Nat.pow_le_pow_right (by decide) he
    _ ≤ g * c := h

private lemma height (abc : H1) {x y n m : ℕ}
    (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (eq : x ^ n = n + y ^ m) :
    (x ^ n) ^ 3 ≤ (n * y * x) ^ 5 := by
  obtain ⟨g, a, b, hg, hab, ha, hb⟩ :=
    Nat.exists_coprime' (Nat.gcd_pos_of_pos_left (y ^ m) (show 0 < n by omega))
  have hap : 0 < a := Nat.pos_of_mul_pos_right (ha ▸ (show 0 < n by omega) : 0 < a * g)
  have hbp : 0 < b := Nat.pos_of_mul_pos_right
    (hb ▸ (show 0 < y ^ m by positivity) : 0 < b * g)
  have hc : x ^ n = g * (a + b) := by rw [eq, ha, hb, ← add_mul, mul_comm]
  have hs : 2 ^ a ≤ a + b := small_gap hg hap (by
    rw [← hc, mul_comm g, ← ha]
    exact Nat.pow_le_pow_left hx n)
  have hd : radical (a * b * (a + b)) ≤ a * y * x := by
    apply Nat.le_of_dvd (by positivity)
    apply radical_mul_dvd.trans
    apply Nat.mul_dvd_mul
    · exact radical_mul_dvd.trans (Nat.mul_dvd_mul radical_dvd_self
        ((radical_dvd_radical (show b ∣ y ^ m from ⟨g, hb⟩) (by positivity)).trans
          (radical_pow_dvd.trans radical_dvd_self)))
    · exact (radical_dvd_radical (show a + b ∣ x ^ n from ⟨g, by rw [hc, mul_comm]⟩)
        (by positivity)).trans (radical_pow_dvd.trans radical_dvd_self)
  calc
    (x ^ n) ^ 3 = g ^ 3 * (a + b) ^ 3 := by rw [hc, mul_pow]
    _ ≤ g ^ 5 * (a * y * x) ^ 5 :=
      Nat.mul_le_mul (Nat.pow_le_pow_right hg (by decide))
        ((abc a b _ hap hbp hab rfl hs).trans (Nat.pow_le_pow_left hd 5))
    _ = (n * y * x) ^ 5 := by rw [← mul_pow, ha]; ring

private lemma eliminate_y {x y n m s : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hs : 2 ≤ s) (hm : s ≤ m) (eq : x ^ n = n + y ^ m)
    (h : (x ^ n) ^ 3 ≤ (n * y * x) ^ 5) :
    (x ^ n) ^ (3 * s - 5) ≤ (n * x) ^ (5 * s) := by
  have hys : y ^ s ≤ x ^ n :=
    (Nat.pow_le_pow_right (by omega : 0 < y) hm).trans (by omega)
  apply Nat.le_of_mul_le_mul_left _ (show 0 < (x ^ n) ^ 5 by positivity)
  calc
    (x ^ n) ^ 5 * (x ^ n) ^ (3 * s - 5) = ((x ^ n) ^ 3) ^ s := by
      rw [← pow_add, show 5 + (3 * s - 5) = 3 * s by omega, pow_mul]
    _ ≤ ((n * y * x) ^ 5) ^ s := Nat.pow_le_pow_left h s
    _ = (y ^ s) ^ 5 * (n * x) ^ (5 * s) := by
      rw [← pow_mul, show n * y * x = y * (n * x) by ring, mul_pow, ← pow_mul, mul_comm s]
    _ ≤ (x ^ n) ^ 5 * (n * x) ^ (5 * s) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hys _)

/-- A uniform rectangular exclusion, certified by two inequalities at the corner.
The factor ((n+1)/n)^k decreases, whereas x^d only grows with x. -/
private lemma corner {x n X N d k : ℕ} (hx : X ≤ x) (hn : N ≤ n)
    (hp : 0 < X) (hq : 0 < N) (hk : k ≤ N * d)
    (base : N ^ k < X ^ (N * d - k))
    (step : (N + 1) ^ k ≤ N ^ k * X ^ d) :
    (n * x) ^ k < (x ^ n) ^ d := by
  have hx' : 0 < x := hp.trans_le hx
  induction n, hn using Nat.le_induction with
  | base =>
    rw [mul_pow, ← pow_mul]
    have h := Nat.mul_lt_mul_of_pos_right (base.trans_le (Nat.pow_le_pow_left hx _))
      (show 0 < x ^ k by positivity)
    rwa [← pow_add, Nat.sub_add_cancel hk] at h
  | succ n hn ih =>
    have hg : (n + 1) ^ k ≤ n ^ k * x ^ d := by
      apply Nat.le_of_mul_le_mul_left _ (show 0 < N ^ k by positivity)
      calc
        N ^ k * (n + 1) ^ k = (N * (n + 1)) ^ k := (mul_pow ..).symm
        _ ≤ ((N + 1) * n) ^ k := Nat.pow_le_pow_left (by nlinarith) _
        _ = (N + 1) ^ k * n ^ k := mul_pow ..
        _ ≤ (N ^ k * X ^ d) * n ^ k := Nat.mul_le_mul_right _ step
        _ = N ^ k * (n ^ k * X ^ d) := by ring
        _ ≤ N ^ k * (n ^ k * x ^ d) := by gcongr
    calc
      ((n + 1) * x) ^ k = (n + 1) ^ k * x ^ k := mul_pow ..
      _ ≤ n ^ k * x ^ d * x ^ k := Nat.mul_le_mul_right _ hg
      _ = (n * x) ^ k * x ^ d := by rw [mul_pow]; ring
      _ < (x ^ n) ^ d * x ^ d := Nat.mul_lt_mul_of_pos_right ih (by positivity)
      _ = (x ^ (n + 1)) ^ d := by rw [pow_succ x n, mul_pow]

private lemma indexed {α : Type} (L : List α) {j i : ℕ}
    (lo : j ≤ i) (hi : i < j + L.length) :
    ∃ a : α, (a, i) ∈ L.zipIdx j := by
  have h : i - j < (L.zipIdx j).length := by simp; omega
  have hmem := List.getElem_mem h
  rw [List.getElem_zipIdx, Nat.add_sub_of_le lo] at hmem
  exact ⟨_, hmem⟩

/-- Each row gives the integer roots rounded down, starting at base 2.
The first two checks bound n, the next pair bound x for the row, and the
last check brackets the gap between consecutive powers. At s = 10 the
first alternative already excludes all m ≥ 10. -/
private lemma table {x n y m s L U : ℕ} (rows : List (List ℕ))
    (hx : 1 < x) (hy : 1 < y) (hs : 2 ≤ s) (hm : s ≤ m)
    (he : s < 10 → m = s) (hl : L ≤ n)
    (eq : x ^ n = n + y ^ m)
    (bound : (x ^ n) ^ (3 * s - 5) ≤ (n * x) ^ (5 * s))
    (hU : L + rows.length = U)
    (hpos : 0 < U) (hk : 5 * s ≤ U * (3 * s - 5))
    (hb : U ^ (5 * s) < 2 ^ (U * (3 * s - 5) - 5 * s))
    (ht : (U + 1) ^ (5 * s) ≤ U ^ (5 * s) * 2 ^ (3 * s - 5))
    (cert : (rows.zipIdx L).all (fun rn =>
      let N := rn.2
      let X := 2 + rn.1.length
      decide (5 * s ≤ N * (3 * s - 5) ∧
        N ^ (5 * s) < X ^ (N * (3 * s - 5) - 5 * s)) &&
      (rn.1.zipIdx 2).all (fun wx =>
        let w := wx.1
        let z := wx.2
        decide (z ^ N < N + 2 ^ s ∨
          (s < 10 ∧ N + w ^ s ≤ z ^ N ∧ z ^ N < N + (w + 1) ^ s ∧
          (N + w ^ s = z ^ N → z = 2 ∧ N = 5 ∧ w = 3 ∧ s = 3))))) = true) :
    x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3 := by
  have hu : n < U := by
    by_contra! h
    exact (not_lt_of_ge bound) (corner (show 2 ≤ x from hx) h (by decide) hpos hk hb ht)
  obtain ⟨row, hr⟩ := indexed rows hl (by omega)
  have hc := List.all_eq_true.mp cert _ hr
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨hkn, hbn⟩, hrw⟩ := hc
  have hX : x < 2 + row.length := by
    by_contra! h
    apply (not_lt_of_ge bound)
    rw [mul_pow, ← pow_mul]
    have hlt := Nat.mul_lt_mul_of_pos_right (hbn.trans_le (Nat.pow_le_pow_left h _))
      (show 0 < x ^ (5 * s) by positivity)
    rwa [← pow_add, Nat.sub_add_cancel hkn] at hlt
  obtain ⟨w, hw⟩ := indexed row (show 2 ≤ x from hx) hX
  have hcell := List.all_eq_true.mp hrw _ hw
  simp only [decide_eq_true_eq] at hcell
  rcases hcell with hsmall | ⟨hs10, hbot, htop, hwit⟩
  · have hy' : 2 ^ s ≤ y ^ m :=
      (Nat.pow_le_pow_left hy s).trans (Nat.pow_le_pow_right (by omega) hm)
    omega
  · specialize he hs10
    subst m
    have hwle : w ≤ y := (Nat.pow_le_pow_iff_left (by omega : s ≠ 0)).mp (by omega)
    have hyle : y ≤ w := by
      by_contra! h
      have := Nat.pow_le_pow_left (show w + 1 ≤ y from h) s
      omega
    obtain rfl := le_antisymm hyle hwle
    exact hwit eq.symm

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma check2 {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 15 ≤ n)
    (hm : m = 2) (eq : x ^ n = n + y ^ m)
    (h : (x ^ n) ^ 3 ≤ (n * y * x) ^ 5) :
    x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3 := by
  have hs : 2 ≤ m := by omega
  exact table (U := 72) [
    [180, 3787, 32767, 174692, 685700, 2178889, 5931641,
      14348906, 31622776, 64631634, 124125023, 226242995, 394421215, 661735513,
      1073741823, 1691869691, 2597429617, 3896296578, 5724334022, 8253624572, 11699575548,
      16328969210, 22469029417, 30517578124, 40954356816, 54353589638, 71397866601, 92893426826,
      119786923326, 153183752375, 194368031998, 244824315579, 306261128045, 380636413501, 470184984575,
      577448065155, 705305019487, 857007362028, 1036215143683, 1247035811431, 1494065639564, 1782433832095,
      2117849397083, 2506650894908, 2955859163711, 3473233126471, 4067328785321, 4747561509942, 5524271728019,
      6408794126883, 7413530476636, 8552026186175, 9839050704628, 11290681881873, 12924394402851, 14759152411532,
      16815506441415, 19115694770544, 21683749320078, 24545606216490, 27729221138516, 31264689571002, 35184372088831,
      39523024795116, 44317935038839, 49609062538150, 55439186036483, 61854055619673, 68902550823195, 76636844659638,
      85112573697480, 94389014323180, 104529265319550, 115600436894321, 127673846293724, 140825220136868, 155134903607599,
      170688076641415, 187574977245985, 205891132094648, 225737594533216, 247221190141269, 270454769990044, 295557471739849,
      322654988720874, 351879847142078, 383371691573742, 417277578850097, 453752280539336, 492958594129119, 535067663076554,
      580259305872481, 628722354270692, 680655000833574, 736265155946489, 795770814454004, 859400432071920, 927393311729866,
      999999999999999, 1077482693768210, 1160115657304964, 1248185649893782, 1341992364176084, 1441848875371953, 1548082101537153,
      1661033275017491, 1781058425262424, 1908528873160560, 2043831737060478, 2187370450641061, 2339565292796300, 2500853929700270,
      2671691969218753, 2852553527834724, 3043931810255668, 3246339701871437, 3460310374232100, 3686397903715982, 3925177903558814,
      4177248169415650, 4443229338627953, 4723765563368940, 5019525197841045, 5331201499700044, 5659513345881118, 6005205963002837,
      6369051672525772, 6751850650843133, 7154431704481548, 7577653060590797, 8022403172902016, 8489601543334580, 8980199559432572,
      9495181347812440, 10035564643804118, 10602401677468599, 11196780076175602, 11819823783925684, 12472693997601810, 13156590120336075,
      13872750732177949, 14622454578251080, 15407021574586367, 16227813831819691, 17086236696943314, 17983739813300685, 18921818199014990,
      19902013344042477, 20925914326042228, 21995158945254708, 23111434878582071, 24276480853063850, 25492087838942305, 26760100262512345,
      28082417238951598, 29460993825326813, 30897842293973441, 32395033426445881, 33954697828236477, 35579027264462032, 37270276016717189,
      39030762261294699, 40862869468973180, 42769047826573630, 44751815680486567, 46813761002372276, 48957542877237279, 51185893014090756,
      53501617279385263, 55907597253446677, 58406791810098970, 61002238719689943, 63697056275724744, 66494444945314518, 69397689043648201,
      72410158432696051, 75535310244354094, 78776690628239289, 82137936524345791, 85622777460773306, 89235037376739099, 92978636471085835,
      96857593076498011, 100876025559640321, 105038154247431883, 109348303379670869, 113810903088224610, 118430491403000887, 123211716284916664,
      128159337686081100, 133278229637410280, 138573382363891643, 144049904427716697, 149713024899501157, 155568095557812223, 161620593117223291,
      167876121485116942, 174340414047457649, 181019335983756166, 187918886611448175, 195045201759910289, 202404556174337097, 210003365949703478,
      217848190995036993, 225945737528225687, 234302860601587230, 242926566658425840, 251824016120804014, 261002526008756632, 270469572591175546,
      280232794068593327, 290299993288095377, 300679140490590170, 311378376090667927, 322406013489278571, 333770541919460359, 345480629325351115,
      357545125274714550, 369973063905214661, 382773666904671783, 395956346525534356, 409530708633801040, 423506555792628334, 437893890380859374],
    [255, 6560, 65535, 390624, 1679615, 5764800, 16777215,
      43046720, 99999999, 214358880, 429981695, 815730720, 1475789055, 2562890624,
      4294967295, 6975757440, 11019960575, 16983563040, 25599999999, 37822859360, 54875873535,
      78310985280, 110075314175, 152587890624, 208827064575, 282429536480, 377801998335, 500246412960,
      656099999999, 852891037440, 1099511627775, 1406408618240, 1785793904895, 2251875390624, 2821109907455,
      3512479453920, 4347792138495, 5352009260480, 6553599999999, 7984925229120, 9682651996415, 11688200277600,
      14048223625215, 16815125390624, 20047612231935, 23811286661760, 28179280429055, 33232930569600, 39062499999999,
      45767944570400, 53459728531455, 62259690411360, 72301961339135, 83733937890624, 96717311574015, 111429157112000,
      128063081718015, 146830437604320, 167961599999999, 191707312997280, 218340105584895, 248155780267520, 281474976710655,
      318644812890624, 360040606269695, 406067677556640, 457163239653375, 513798374428640, 576480099999999, 645753531245760,
      722204136308735, 806460091894080, 899194740203775, 1001129150390624, 1113034787454975, 1235736291547680, 1370114370683135,
      1517108809906560, 1677721599999999, 1853020188851840, 2044140858654975, 2252292232139040, 2478758911082495, 2724905250390624,
      2992179271065855, 3282116715437120, 3596345248055295, 3936588805702080, 4304672099999999, 4702525276151520, 5132188731375615,
      5595818096650400, 6095689385410815, 6634204312890624, 7213895789838335, 7837433594376960, 8507630225817855, 9227446944279200,
      9999999999999999, 10828567056280800],
    [362, 11363, 131071, 873464, 4114202, 15252229, 47453132,
      129140162, 316227766, 710947978, 1489500287, 2941158941, 5521897022, 9926032708,
      17179869183, 28761784747, 46753733110, 74029634996, 114486680447, 173326116021, 257390662067,
      375566291832, 539256706015, 762939453124, 1064813277239, 1467546920229, 1999140264840, 2693909377972,
      3593607699791, 4748696323641, 6219777023950, 8079202414116, 10412878353556, 13322274472536, 16926659444735,
      21365578410753, 26801590740543, 33423287119113, 41448605747358, 51128468268673, 62750756861693, 76644654780098,
      93185373471695, 112799290270860, 135969521530728, 163241956944169, 195231781695425, 232630513987206, 276213586400995,
      326848500471035, 385503584785099, 453257387867292, 531308738049958, 620987503503015, 723766086559667, 841271687457379],
    [511, 19682, 262143, 1953124, 10077695, 40353606, 134217727,
      387420488, 999999999, 2357947690, 5159780351, 10604499372, 20661046783, 38443359374,
      68719476735, 118587876496, 198359290367, 322687697778, 511999999999, 794280046580, 1207269217791,
      1801152661462, 2641807540223, 3814697265624, 5429503678975, 7625597484986, 10578455953407, 14507145975868,
      19682999999999, 26439622160670, 35184372088831, 46411484401952, 60716992766463, 78815638671874, 101559956668415,
      129961739795076],
    [724, 34091, 524287, 4367320, 24685212, 106765608, 379625062,
      1162261466, 3162277660, 7820427766, 17874003451, 38235066239, 77306558317, 148890490631,
      274877906943, 488950340714, 841567195983, 1406563064942, 2289733608959, 3639848436450, 5662594565481,
      8638024712142, 12942160944371, 19073486328124, 27685145208222],
    [1023, 59048, 1048575, 9765624, 60466175, 282475248, 1073741823,
      3486784400, 9999999999, 25937424600, 61917364223, 137858491848, 289254654975, 576650390624,
      1099511627775, 2015993900448, 3570467226623, 6131066257800, 10239999999999],
    [1448, 102275, 2097151, 21836601, 148111277, 747359260, 3037000499,
      10460353202, 31622776601, 86024705429, 214488041413, 497055861119, 1082291816449, 2233357359474],
    [2047, 177146, 4194303, 48828124, 362797055, 1977326742, 8589934591,
      31381059608, 99999999999, 285311670610, 743008370687, 1792160394036],
    [2896, 306827, 8388607, 109183006, 888667667, 5231514822, 24296003999,
      94143178826, 316227766016, 946271759726],
    [4095, 531440, 16777215, 244140624, 2176782335, 13841287200, 68719476735,
      282429536480],
    [5792, 920482, 33554431, 545915033, 5332006004, 36620603758, 194368031998],
    [8191, 1594322, 67108863, 1220703124, 13060694015, 96889010406],
    [11585, 2761448, 134217727, 2729575167, 31992036025],
    [16383, 4782968, 268435455, 6103515624, 78364164095],
    [23170, 8284345, 536870911, 13647875839],
    [32767, 14348906, 1073741823, 30517578124],
    [46340, 24853035, 2147483647, 68239379196],
    [65535, 43046720, 4294967295],
    [92681, 74559107, 8589934591],
    [131071, 129140162, 17179869183],
    [185363, 223677323, 34359738367],
    [262143, 387420488],
    [370727, 671031970],
    [524287, 1162261466],
    [741455, 2013095912],
    [1048575, 3486784400],
    [1482910, 6039287737],
    [2097151, 10460353202],
    [2965820, 18117863212],
    [4194303, 31381059608],
    [5931641],
    [8388607],
    [11863283],
    [16777215],
    [23726566],
    [33554431],
    [47453132],
    [67108863],
    [94906265],
    [134217727],
    [189812531],
    [268435455],
    [379625062],
    [536870911],
    [759250124],
    [1073741823],
    [1518500249],
    [2147483647],
    [3037000499],
    [4294967295],
    [6074000999],
    [8589934591],
    [12148001999],
    [17179869183],
    [24296003999],
    [34359738367],
    [48592007999]] hx hy (by decide : 2 ≤ 2) hs (by omega) hn eq
    (eliminate_y hx hy (by decide) hs eq h) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma check3 {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 5 ≤ n)
    (hm : m = 3) (eq : x ^ n = n + y ^ m)
    (h : (x ^ n) ^ 3 ≤ (n * y * x) ^ 5) :
    x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3 := by
  have hs : 3 ≤ m := by omega
  exact table (U := 20) [
    [3, 6, 10, 14, 19, 25, 31,
      38, 46, 54, 62, 71, 81, 91,
      101, 112, 123, 135, 147, 159, 172,
      186, 199, 213, 228, 242, 258, 273,
      289, 305, 322, 339, 356, 374, 392,
      410, 429, 448, 467, 487, 507, 527,
      548, 569, 590, 612, 633, 656, 678,
      701, 724, 747, 771, 795, 819, 844,
      869, 894, 919, 945, 971, 997, 1023,
      1050, 1077, 1105, 1132, 1160, 1188, 1217,
      1246, 1275, 1304, 1333, 1363, 1393, 1423,
      1454, 1485, 1516, 1547, 1579, 1611, 1643,
      1675, 1708, 1741, 1774, 1807, 1841, 1874,
      1908, 1943, 1977, 2012, 2047, 2083, 2118,
      2154, 2190, 2226, 2263, 2299, 2336, 2374,
      2411, 2449, 2487, 2525, 2563, 2602, 2641,
      2680, 2719, 2759, 2798, 2838, 2879, 2919,
      2960, 3001, 3042, 3083, 3124],
    [3, 8, 15, 24, 35, 48, 63,
      80, 99, 120, 143, 168, 195, 224,
      255, 288, 323, 360],
    [4, 12, 25, 42, 65, 93, 127,
      168],
    [6, 18, 40, 73, 118],
    [7, 26, 63],
    [10, 38],
    [12, 56],
    [15, 80],
    [20],
    [25],
    [31],
    [40],
    [50],
    [63],
    [80]] hx hy (by decide : 2 ≤ 3) hs (by omega) hn eq
    (eliminate_y hx hy (by decide) hs eq h) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma check5 {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 3 ≤ n)
    (hm : m = 5) (eq : x ^ n = n + y ^ m)
    (h : (x ^ n) ^ 3 ≤ (n * y * x) ^ 5) :
    x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3 := by
  have hs : 5 ≤ m := by omega
  exact table (U := 12) [
    [1, 1, 2, 2, 2, 3, 3,
      3, 3, 4, 4, 4, 4, 5,
      5, 5, 5, 5, 6, 6, 6,
      6, 6, 6, 7, 7, 7, 7,
      7, 7, 7, 8, 8, 8, 8,
      8, 8, 9, 9, 9, 9, 9,
      9, 9, 9, 10, 10, 10, 10,
      10, 10, 10, 10, 11, 11, 11,
      11, 11, 11, 11, 11, 12, 12,
      12, 12, 12, 12, 12, 12, 12,
      13, 13, 13, 13, 13, 13, 13,
      13, 13, 13, 14, 14, 14, 14,
      14, 14, 14, 14, 14, 14, 15,
      15, 15, 15, 15, 15, 15, 15,
      15, 15, 16, 16, 16, 16, 16,
      16, 16, 16, 16, 16, 16, 17,
      17, 17, 17, 17, 17, 17, 17,
      17, 17, 17, 18, 18, 18, 18,
      18, 18, 18, 18, 18, 18, 18,
      18, 19, 19, 19, 19, 19, 19,
      19, 19, 19, 19, 19, 19, 20,
      20, 20, 20, 20, 20, 20, 20,
      20, 20, 20, 20, 21, 21, 21,
      21, 21, 21, 21, 21, 21, 21,
      21, 21, 21, 22, 22, 22, 22,
      22, 22, 22, 22, 22, 22, 22,
      22, 22, 22, 23, 23, 23, 23,
      23, 23, 23, 23, 23, 23, 23,
      23, 23, 24, 24, 24, 24, 24,
      24, 24, 24, 24, 24, 24, 24,
      24, 24, 25, 25, 25, 25, 25,
      25, 25, 25, 25, 25, 25, 25,
      25, 25, 25, 26, 26, 26, 26,
      26, 26, 26, 26, 26, 26, 26,
      26, 26, 26, 26],
    [1, 2, 3, 3, 4, 4, 5,
      5, 6],
    [1, 2, 3, 4],
    [2, 3],
    [2],
    [3],
    [3],
    [3],
    [4]] hx hy (by decide : 2 ≤ 5) hs (by omega) hn eq
    (eliminate_y hx hy (by decide) hs eq h) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma check7 {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 3 ≤ n)
    (hm : m = 7) (eq : x ^ n = n + y ^ m)
    (h : (x ^ n) ^ 3 ≤ (n * y * x) ^ 5) :
    x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3 := by
  have hs : 7 ≤ m := by omega
  exact table (U := 10) [
    [1, 1, 1, 1, 2, 2, 2,
      2, 2, 2, 2, 3, 3, 3,
      3, 3, 3, 3],
    [1, 1, 2, 2],
    [1, 2],
    [1],
    [1],
    [2],
    [2]] hx hy (by decide : 2 ≤ 7) hs (by omega) hn eq
    (eliminate_y hx hy (by decide) hs eq h) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma check10 {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 3 ≤ n)
    (hm : 10 ≤ m) (eq : x ^ n = n + y ^ m)
    (h : (x ^ n) ^ 3 ≤ (n * y * x) ^ 5) :
    x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3 := by
  have hs : 10 ≤ m := by omega
  exact table (U := 9) [
    [1, 1, 1, 1, 1, 1, 1,
      1],
    [1, 1, 1],
    [1],
    [1],
    [1],
    [1]] hx hy (by decide : 2 ≤ 10) hs (by omega) hn eq
    (eliminate_y hx hy (by decide) hs eq h) (by rfl) (by decide) (by decide)
    (by decide) (by decide) (by decide +kernel)

private lemma nonsquare {x a b i p : ℕ} (roots : List ℕ)
    (hi : i < roots.length)
    (cert : (roots.zipIdx 0).all (fun wi =>
      let z := 2 + (a + b * wi.2) ^ p
      decide (wi.1 ^ 2 < z ∧ z < (wi.1 + 1) ^ 2)) = true)
    (eq : x ^ 2 = 2 + (a + b * i) ^ p) : False := by
  obtain ⟨w, hw⟩ := indexed roots (Nat.zero_le i) (by omega)
  have hc := List.all_eq_true.mp cert _ hw
  simp only [decide_eq_true_eq, ← eq] at hc
  by_cases h : x ≤ w
  · exact (not_lt_of_ge (Nat.pow_le_pow_left h 2)) hc.1
  · exact (not_lt_of_ge (Nat.pow_le_pow_left (show w + 1 ≤ x by omega) 2)) hc.2

/- At n = 2 the radical bound gives y^(p-10) < 1024. The only long
row is p = 11, where y must be 7 modulo 8. -/
set_option maxHeartbeats 1500000 in
set_option maxRecDepth 4096 in
private lemma two_large {x y p : ℕ} (hx : 1 < x) (hy : 1 < y)
    (hp : p.Prime) (hl : 11 ≤ p) (eq : x ^ 2 = 2 + y ^ p)
    (h : (x ^ 2) ^ 3 ≤ (2 * y * x) ^ 5) : False := by
  have hx' : x ≤ (2 * y) ^ 5 := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < x ^ 5 by positivity)
    rw [mul_pow (2 * y), ← pow_mul, show 2 * 3 = 6 by decide, pow_succ, mul_comm] at h
    exact h
  have hb : y ^ (p - 10) < 1024 := by
    apply lt_of_mul_lt_mul_right _ (show 0 ≤ y ^ 10 by omega)
    rw [← pow_add, Nat.sub_add_cancel (by omega : 10 ≤ p)]
    have hh := Nat.pow_le_pow_left hx' 2
    rw [← pow_mul, mul_pow] at hh
    change x ^ 2 ≤ 1024 * y ^ 10 at hh
    omega
  by_cases he : p = 11
  · subst p
    have hr : y % 8 = 7 := by
      have hh : ∀ a b : Fin 8, a.val ^ 2 % 8 = (2 % 8 + b.val ^ 11 % 8) % 8 →
          b.val = 7 := by decide
      have he := congrArg (· % 8) eq
      rw [Nat.pow_mod, Nat.add_mod, Nat.pow_mod y] at he
      exact hh ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩ he
    change y ^ 1 < 1024 at hb
    rw [pow_one] at hb
    have hi : y / 8 < 128 := by omega
    rw [show y = 7 + 8 * (y / 8) by omega] at eq
    exact nonsquare
      [44467, 2941046, 30867616, 159400366, 563449942,
        1572310152, 3732456820, 7877220854, 15202706736, 27349475507,
        46489608553, 75418836657, 117653468742, 177531892755, 260320450795,
        372323514353, 520997604818, 715069420424, 964657644193, 1281398418830,
        1678574384250, 2171247181887, 2776393337247, 3513043438668, 4402424535932,
        5468105687450, 6736146589305, 8235249223467, 9996912466214, 12055589601100,
        14448848683839, 17217535709236, 20405940532840, 24061965502298, 28237296755532,
        32987578144838, 38372587747840, 44456416927899, 51307651908193, 58999557825117,
        67610265228043, 77222958993749, 87926069625040, 99813466904189, 112984655872919,
        127544975111601, 143605797291321, 161284731973330, 180705830631241, 201999793872133,
        225304180833454, 250763620733361, 278530026552775, 308762810828106, 341629103534182,
        377303972037532, 415970643100712, 457820726918877, 503054443170359, 551880849063426,
        604518069361931, 661193528372944, 722144183879923, 787616763005378, 857867999987352,
        933164875854462, 1013784859984554, 1100016153532404, 1192157934712226, 1290520605921061,
        1395426042689433, 1507207844445955, 1626211587082862, 1752795077309715, 1887328608782786,
        2030195219997910, 2181790953934815, 2342525119441194, 2512820554345026, 2693113890283852,
        2883855819239952, 3085511361770576, 3298560136922584, 3523496633821036, 3760830484921494,
        4011086740915954, 4274806147282525, 4552545422469143, 4844877537701772, 5152391998407719,
        5475695127244850, 5815410348727629, 6172178475441092, 6546657995833985, 6939525363582437,
        7351475288515713, 7783221029095677, 8235494686441782, 8709047499893475, 9204650144102091,
        9723093027644378, 10265186593149953, 10831761618935082, 11423669522135300, 12041782663329506,
        12686994652648242, 13360220657359028, 14062397710921655, 14794485023506518, 15557464293969087,
        16352340023273788, 17180139829360591, 18041914763447747, 18938739627764170, 19871713294705060,
        20841959027404460, 21850624801718491, 22898883629613137, 23987933883950477, 25118999624667394,
        26293330926340829, 27512204207133728, 28776922559115935, 30088816079954299, 31449242205966401,
        32859586046532305, 34321260719858869, 35835707690091177]
      hi (by decide +kernel) eq
  have h12 : p ≠ 12 := fun e => (by decide : ¬ Nat.Prime 12) (e ▸ hp)
  by_cases h13 : p = 13
  · subst p
    have hy' : y ≤ 10 := by
      by_contra! hbig
      exact (not_lt_of_ge ((by decide : 1024 ≤ 11 ^ 3).trans
        (Nat.pow_le_pow_left (show 11 ≤ y from hbig) 3))) hb
    have hi : y - 2 < 9 := by omega
    rw [show y = 2 + 1 * (y - 2) by omega] at eq
    exact nonsquare [90, 1262, 8192, 34938, 114283,
        311269, 741455, 1594323, 3162277] hi (by decide +kernel) eq
  have h14 : p ≠ 14 := fun e => (by decide : ¬ Nat.Prime 14) (e ▸ hp)
  have h15 : p ≠ 15 := fun e => (by decide : ¬ Nat.Prime 15) (e ▸ hp)
  have h16 : p ≠ 16 := fun e => (by decide : ¬ Nat.Prime 16) (e ▸ hp)
  have hy2 : y = 2 := by
    by_contra hne
    have h3 := Nat.pow_le_pow_left (show 3 ≤ y by omega) 7
    have h7 := Nat.pow_le_pow_right (show 0 < y by omega) (show 7 ≤ p - 10 by omega)
    exact (not_lt_of_ge ((by decide : 1024 ≤ 3 ^ 7).trans (h3.trans h7))) hb
  subst y
  have hd : 4 ∣ 2 ^ p := pow_dvd_pow 2 (show 2 ≤ p by omega)
  have hc : x ^ 2 % 4 = 2 := by omega
  rw [Nat.pow_mod] at hc
  have : x % 4 < 4 := Nat.mod_lt _ (by decide)
  interval_cases x % 4 <;> contradiction

/-- The extra cubic signature 4,3 cannot occur. For an odd base the two
factors x² ± 2 are coprime cubes four apart. -/
private lemma quartic {x y : ℕ} (hx : 1 < x) (eq : x ^ 4 = 4 + y ^ 3) : False := by
  have ha : 4 ≤ x ^ 2 := Nat.pow_le_pow_left (show 2 ≤ x from hx) 2
  have hodd : (x ^ 2 - 2) % 2 = 1 := by
    have hc : x ^ 4 % 8 = (4 + y ^ 3) % 8 := congrArg (· % 8) eq
    rw [Nat.pow_mod, Nat.add_mod, Nat.pow_mod y] at hc
    have hmod : x % 8 = 1 ∨ x % 8 = 3 ∨ x % 8 = 5 ∨ x % 8 = 7 := by
      have hh : ∀ a b : Fin 8, a.val ^ 4 % 8 = (4 % 8 + b.val ^ 3 % 8) % 8 →
          a.val = 1 ∨ a.val = 3 ∨ a.val = 5 ∨ a.val = 7 := by decide
      exact hh ⟨x % 8, by omega⟩ ⟨y % 8, by omega⟩ hc
    have h : x ^ 2 % 2 = 1 := by rw [Nat.pow_mod, show x % 2 = 1 by omega]
    omega
  have hc : Nat.Coprime (x ^ 2 - 2) (x ^ 2 + 2) := by
    have hc2 : Nat.Coprime (x ^ 2 - 2) 2 := Nat.coprime_two_right.mpr (by
      exact ⟨(x ^ 2 - 2) / 2, by omega⟩)
    rw [show x ^ 2 + 2 = (x ^ 2 - 2) + 4 by omega, Nat.coprime_self_add_right]
    exact hc2.pow_right 2
  have hp : (x ^ 2 - 2) * (x ^ 2 + 2) = y ^ 3 := by
    have he := Nat.sub_add_cancel (show 2 ≤ x ^ 2 by omega)
    nlinarith [congrArg (fun z : ℕ => z * (x ^ 2 + 2)) he]
  obtain ⟨u, hu⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.gcd_eq_one) hp
  obtain ⟨v, hv⟩ := exists_eq_pow_of_mul_eq_pow (Nat.isUnit_iff.mpr hc.symm.gcd_eq_one)
    ((mul_comm _ _).trans hp)
  have hpos : 1 ≤ u := by by_contra! h; interval_cases u; simp at hu; omega
  have huv : u < v := by
    by_contra! h
    have := Nat.pow_le_pow_left h 3
    omega
  have := Nat.pow_le_pow_left (show u + 1 ≤ v from huv) 3
  have hh : v ^ 3 = u ^ 3 + 4 := by omega
  nlinarith

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e36384ee107d24c3721165d207e6a753dc0fbdf/reductions/OeisA232616.conjecture_2.R2.lean#L17-L26 (via LTS Wiki)
private theorem twice_le_two_pow (j : ℕ) (hj : 0 < j) : 2 * j ≤ 2 ^ j := by
  induction j with
  | zero => omega
  | succ j ih =>
    by_cases hzero : j = 0
    · subst j
      decide
    · have h := ih (by omega)
      rw [pow_succ]
      omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e36384ee107d24c3721165d207e6a753dc0fbdf/reductions/OeisA232616.conjecture_2.R2.lean#L28-L71 (via LTS Wiki)
private theorem gap_no_shared_exponent {x z n p : ℕ} (hx : 1 < x)
    (hz : 1 < z) (hn : 1 < n) (hp : 2 ≤ p) (he : x ^ n - n = z ^ p) :
    ¬ p ∣ n := by
  rintro ⟨a, ha⟩
  have haPos : 0 < a := by
    by_contra! h
    have : a = 0 := by omega
    simp [this] at ha
    omega
  have hzPos : 0 < z ^ p := pow_pos (by omega) _
  have hsum : z ^ p + n = (x ^ a) ^ p := by
    rw [← pow_mul, mul_comm a p, ← ha]
    omega
  have hlt : z < x ^ a := by
    by_contra! h
    have := Nat.pow_le_pow_left h p
    omega
  obtain ⟨s, rfl⟩ : ∃ s : ℕ, p = s + 2 := ⟨p - 2, by omega⟩
  have hpow : z ^ (s + 1) < (x ^ a) ^ (s + 1) :=
    Nat.pow_lt_pow_left hlt (by omega)
  have hmul := Nat.mul_lt_mul_of_pos_right hpow (by omega : 0 < z)
  have hsucc : (z + 1) * (x ^ a) ^ (s + 1) ≤ (x ^ a) ^ (s + 2) := by
    rw [show s + 2 = (s + 1) + 1 by omega, pow_succ (x ^ a) (s + 1),
      mul_comm (z + 1)]
    exact Nat.mul_le_mul_left _ (by omega)
  have hgap : z ^ (s + 2) + (x ^ a) ^ (s + 1) < (x ^ a) ^ (s + 2) := by
    calc
      _ = z ^ (s + 1) * z + (x ^ a) ^ (s + 1) := by
        rw [show s + 2 = (s + 1) + 1 by omega, pow_succ z (s + 1)]
      _ < (x ^ a) ^ (s + 1) * z + (x ^ a) ^ (s + 1) := Nat.add_lt_add_right hmul _
      _ = (z + 1) * (x ^ a) ^ (s + 1) := by ring
      _ ≤ _ := hsucc
  have halow : (s + 2) * a ≤ 2 * (a * (s + 1)) := by
    calc
      _ ≤ (2 * (s + 1)) * a := Nat.mul_le_mul_right a (by omega)
      _ = _ := by ring
  have hbound : n ≤ (x ^ a) ^ (s + 1) := by
    calc
      n = (s + 2) * a := ha
      _ ≤ 2 * (a * (s + 1)) := halow
      _ ≤ 2 ^ (a * (s + 1)) := twice_le_two_pow _ (Nat.mul_pos haPos (by omega))
      _ ≤ x ^ (a * (s + 1)) := Nat.pow_le_pow_left (by omega) _
      _ = _ := pow_mul _ _ _
  omega
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5e36384ee107d24c3721165d207e6a753dc0fbdf/reductions/OeisA232616.conjecture_2.R2.lean#L97-L105 (via LTS Wiki)
private theorem prime_base_power {y a z : ℕ} (hy : 1 < y) (ha : 0 < a)
    (hz : z.Prime) (he : y ^ a = z) : y = z ∧ a = 1 := by
  have hdvd : y ∣ z := he ▸ dvd_pow_self y (by omega : a ≠ 0)
  have hey : y = z := (hz.eq_one_or_self_of_dvd y hdvd).resolve_left (by omega)
  refine ⟨hey, ?_⟩
  by_contra! h
  have hgt : y ^ 1 < y ^ a := Nat.pow_lt_pow_right hy (by omega)
  rw [pow_one, he, hey] at hgt
  exact (Nat.lt_irrefl _ hgt)

private lemma prime_case (abc : H1) (square : H2) (two : H3)
    {x y n m : ℕ} (hx : 1 < x) (hy : 1 < y) (hn : 1 < n) (hp : m.Prime)
    (eq : x ^ n = n + y ^ m) :
    (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2) := by
  have hm := hp.two_le
  have hcop := gap_no_shared_exponent hx hy hn hm (by omega : x ^ n - n = y ^ m)
  have h := height abc hx hy hn eq
  by_cases hn2 : n = 2
  · subst n
    by_cases h11 : 11 ≤ m
    · exact (two_large hx hy hp h11 eq h).elim
    · have h2 : m ≠ 2 := by rintro rfl; exact hcop (dvd_refl _)
      have h8 : m ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hp)
      have h9 : m ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
      have h10 : m ≠ 10 := fun e => (by decide : ¬ Nat.Prime 10) (e ▸ hp)
      exact (two x y m hx hy hp (by omega) (by omega) eq).elim
  by_cases hm2 : m = 2
  · subst m
    by_cases hl : 15 ≤ n
    · exact Or.inl (check2 hx hy hl rfl eq h)
    · obtain ⟨rfl, rfl, rfl⟩ := square x y n hx hy hn (by omega) hcop eq
      exact Or.inr ⟨rfl, rfl, rfl, rfl⟩
  left
  by_cases hm3 : m = 3
  · subst m
    by_cases hl : 5 ≤ n
    · exact check3 hx hy hl rfl eq h
    · have hn3 : n ≠ 3 := by rintro rfl; exact hcop (dvd_refl _)
      have : n = 4 := by omega
      subst n
      exact (quartic hx eq).elim
  by_cases hl : 10 ≤ m
  · exact check10 hx hy (by omega) hl eq h
  have hor : m = 5 ∨ m = 7 := by
    have h4 : m ≠ 4 := fun e => (by decide : ¬ Nat.Prime 4) (e ▸ hp)
    have h6 : m ≠ 6 := fun e => (by decide : ¬ Nat.Prime 6) (e ▸ hp)
    have h8 : m ≠ 8 := fun e => (by decide : ¬ Nat.Prime 8) (e ▸ hp)
    have h9 : m ≠ 9 := fun e => (by decide : ¬ Nat.Prime 9) (e ▸ hp)
    omega
  rcases hor with h5 | h7
  · exact check5 hx hy (by omega) h5 eq h
  · exact check7 hx hy (by omega) h7 eq h

theorem main : H1 → H2 → H3 → type_of% @OeisA232616.conjecture_2 := by
  intro abc square two x y n m hx hy hn hm
  constructor
  · intro h
    have hp : m.minFac.Prime := Nat.minFac_prime (by omega)
    obtain ⟨a, ha⟩ := Nat.minFac_dvd m
    have ha' : 0 < a := by
      by_contra! hn'
      simp [show a = 0 by omega] at ha
      omega
    have he : x ^ n = n + (y ^ a) ^ m.minFac := by
      rw [← pow_mul, mul_comm a, ← ha]
      have : 0 < y ^ m := by positivity
      omega
    rcases prime_case abc square two hx (Nat.one_lt_pow ha'.ne' hy) hn hp he with
      ⟨hx', hn', hy', hp'⟩ | ⟨hx', hn', hy', hp'⟩
    · obtain ⟨hy3, ha1⟩ := prime_base_power hy ha' (by decide : Nat.Prime 3) hy'
      exact Or.inl ⟨hx', hn', hy3, ha.trans (by rw [hp', ha1, mul_one])⟩
    · obtain ⟨hy11, ha1⟩ := prime_base_power hy ha' (by decide : Nat.Prime 11) hy'
      exact Or.inr ⟨hx', hn', hy11, ha.trans (by rw [hp', ha1, mul_one])⟩
  · rintro (⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩) <;> decide

end OMA.R_OeisA232616_conjecture_2_R3
