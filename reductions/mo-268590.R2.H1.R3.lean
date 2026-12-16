import OMAReductions.R_mo_268590_R2

/-!
# No nine-digit palindromes in four consecutive bases

This treats the next odd length after @sdphadke's seven-digit proof.
It uses the two-sided first-order expansion suggested by @mkahugu.
For middle base B and leading pair (a,c), it gives
c ≡ 4a+u ≡ -4a+v mod B, where 0 ≤ u ≤ 8 and -4 ≤ v ≤ 4.
Use a high-digit bound for the carries in the three adjacent pairs.
For B ≥ 96 the two middle multiples are both 1 and the leading digits
differ by one. The outer bases then force 2 ≤ u, v ≤ 2 at B and
U ≤ 6, -2 ≤ V at B+1. But (U-V)-(u-v) must be 9.

For smaller bases, a polynomial identity determines 108N modulo the
product of the four squared bases. The possible prefixes give short
intervals. A kernel-checked scan of those intervals suffices.
-/
namespace OMA.R_mo_268590_R2_H1_R3
open OMA.S_mo_268590

private def word (B N a c : ℤ) : Prop :=
  1 ≤ a ∧ a < B ∧ 0 ≤ c ∧ c < B ∧
  (B*a+c)*B^7 ≤ N ∧ N < (B*a+c+1)*B^7 ∧
  (∃ r, N = a+B*c+B^2*r) ∧
  ∃ d e f : ℤ, 0 ≤ d ∧ d < B ∧ 0 ≤ e ∧ e < B ∧ 0 ≤ f ∧ f < B ∧
    N = a*(1+B^8)+c*(B+B^7)+d*(B^2+B^6)+e*(B^3+B^5)+f*B^4

private lemma extract {B N : ℕ} (hb : 2 ≤ B) (hl : (Nat.digits B N).length=9)
    (hp : NontrivPalindrome B N) :
    word B N (N%B : ℕ) (N/B%B : ℕ) := by
  obtain ⟨ha,_,ht,hlo⟩ := CoffeeMonkey.palindrome_ends (p:=8) hb (by decide) hl hp.2
  have hh : N/B^7 = B*(N%B)+N/B%B := by simpa [add_comm] using ht
  have h₁ := Nat.div_mul_le_self N (B^7)
  have h₂ : N < (N/B^7+1)*B^7 := (Nat.div_lt_iff_lt_mul (by positivity : 0 < B^7)).mp (by omega)
  rw [hh] at h₁ h₂
  have h₃ : N = N%B+B*(N/B%B)+B^2*(N/B^2) := by
    rw [← hlo,Nat.mod_add_div]
  refine ⟨by exact_mod_cast ha, by exact_mod_cast Nat.mod_lt N (show 0 < B by omega),
    by positivity, by exact_mod_cast Nat.mod_lt (N/B) (show 0 < B by omega),
    by exact_mod_cast h₁,by exact_mod_cast h₂,⟨↑(N/B^2),by exact_mod_cast h₃⟩,?_⟩
  have list9 (l : List ℕ) (h : l.length=9) :
      ∃ a b c d e f g j k, l=[a,b,c,d,e,f,g,j,k] := by
    rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨j,_|⟨k,_|⟨r,l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
    all_goals first | exact ⟨a,b,c,d,e,f,g,j,k,rfl⟩ | simp at h
  obtain ⟨a,c,d,e,f,e',d',c',a',he⟩ := list9 _ hl
  have hrev := hp.2
  rw [he] at hrev
  simp at hrev
  obtain ⟨rfl,rfl,rfl,rfl,_⟩ := hrev
  have ea : N%B=a' := by simpa [he] using (Nat.getD_digits N 0 hb).symm
  have ec : N/B%B=c' := by simpa [he] using (Nat.getD_digits N 1 hb).symm
  have hd : d'<B := Nat.digits_lt_base (m:=N) (by omega) (by rw [he];simp)
  have he' : e'<B := Nat.digits_lt_base (m:=N) (by omega) (by rw [he];simp)
  have hf : f<B := Nat.digits_lt_base (m:=N) (by omega) (by rw [he];simp)
  refine ⟨d',e',f,by positivity,by exact_mod_cast hd,by positivity,by exact_mod_cast he',
    by positivity,by exact_mod_cast hf,?_⟩
  rw [ea,ec]
  have eval := Nat.ofDigits_digits B N
  rw [he] at eval
  simp only [Nat.ofDigits_cons,Nat.ofDigits_nil] at eval
  exact_mod_cast (show N = a'*(1+B^8)+c'*(B+B^7)+d'*(B^2+B^6)+e'*(B^3+B^5)+f*B^4 by
    rw [←eval];ring)

private lemma carry {B N a c S t : ℤ} (hb : 2 ≤ B)
    (lo : ∃ r, N=a+B*c+B^2*r) (hi : ∃ q, N=S+t*B*S+B^2*q) :
    ∃ u p : ℤ, S = a+B*u ∧ c=t*a+u+B*p := by
  obtain ⟨r,hr⟩ := lo
  obtain ⟨q,hq⟩ := hi
  let u := c+B*r-t*S-B*q
  have he : S=a+B*u := by unfold u; linarith
  refine ⟨u,t*u+q-r,he,?_⟩
  apply mul_left_cancel₀ (show B ≠ 0 by omega)
  linear_combination hq - hr + (1+t*B)*he

private lemma plus {B N x y a c : ℤ} (hb : 2 ≤ B)
    (lo : word B N x y) (hi : word (B+1) N a c) :
    ∃ u p : ℤ, 0 ≤ u ∧ u ≤ 8 ∧ y=4*x+u+B*p ∧
      2*a+2*c ≤ x+B*u ∧ x+B*u ≤ 2*a+2*c+5*B := by
  obtain ⟨hx,hx',_,_,_,_,hl,_⟩ := lo
  obtain ⟨ha,ha',hc,hc',_,_,_,d,e,f,hd,hd',he,he',hf,hf',hn⟩ := hi
  obtain ⟨u,p,hs,hy⟩ := carry (S:=2*a+2*c+2*d+2*e+f) (t:=4) hb hl (by
    refine ⟨(1*d+3*e+6*f+10*e+15*d+21*c+28*a)*B^0 +
      (1*e+4*f+10*e+20*d+35*c+56*a)*B^1 +
      (1*f+5*e+15*d+35*c+70*a)*B^2 +
      (1*e+6*d+21*c+56*a)*B^3 +
      (1*d+7*c+28*a)*B^4 +
      (1*c+8*a)*B^5 +
      (1*a)*B^6,?_⟩
    rw [hn]
    ring)
  refine ⟨u,p,?_,?_,hy,by omega,by omega⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

private lemma minus {B N x y a c : ℤ} (hb : 3 ≤ B)
    (hi : word B N x y) (lo : word (B-1) N a c) :
    ∃ v q : ℤ, -4 ≤ v ∧ v ≤ 4 ∧ y= -4*x+v+B*q ∧
      2*a-2*c-2*(B-2) ≤ x+B*v ∧ x+B*v ≤ 2*a-2*c+3*(B-2) := by
  obtain ⟨hx,hx',_,_,_,_,hl,_⟩ := hi
  obtain ⟨ha,ha',hc,hc',_,_,_,d,e,f,hd,hd',he,he',hf,hf',hn⟩ := lo
  obtain ⟨v,q,hs,hy⟩ := carry (S:=2*a-2*c+2*d-2*e+f) (t:=-4) (by omega : 2 ≤ B) hl (by
    refine ⟨(1*d-3*e+6*f-10*e+15*d-21*c+28*a)*B^0 +
      (1*e-4*f+10*e-20*d+35*c-56*a)*B^1 +
      (1*f-5*e+15*d-35*c+70*a)*B^2 +
      (1*e-6*d+21*c-56*a)*B^3 +
      (1*d-7*c+28*a)*B^4 +
      (1*c-8*a)*B^5 +
      (1*a)*B^6,?_⟩
    rw [hn]
    ring)
  refine ⟨v,q,?_,?_,hy,by omega,by omega⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith

private def testAll (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | k+1 => f k && testAll f k

private def interval (l h : ℕ) (f : ℕ → Bool) :=
  testAll (fun j => f (l+j)) (h+1-l)

private def swap2 (B t : ℕ) := t/B+B*(t%B)
private def outsideOK (B N : ℕ) := N%(B^2) == swap2 B (N/B^7)
private def bad (b N : ℕ) :=
  outsideOK b N && outsideOK (b+1) N && outsideOK (b+2) N && outsideOK (b+3) N &&
    (N/b^2%b == N/b^6%b)

private def period (b : ℕ) := (b*(b+1)*(b+2)*(b+3))^2

private def combine (b r s t u : ℕ) : ℤ :=
  let x := (b : ℤ)
  (3-11*x)*((x+1)*(x+2)*(x+3))^2*r -
  27*x*(x*(x+2)*(x+3))^2*s +
  27*(x+3)*(x*(x+1)*(x+3))^2*t +
  (3+11*(x+3))*(x*(x+1)*(x+2))^2*u

private def residue (b r s t u : ℕ) :=
  (combine b r s t u % (period b:ℤ)).toNat

private def finish (b l h r s t u : ℕ) :=
  let Q := period b
  let R := residue b r s t u
  interval (108*l/Q) (108*h/Q) fun j =>
    let W := Q*j+R
    let N := W/108
    !(W%108 == 0 && l ≤ N && N ≤ h && bad b N)

private def probe (B l h : ℕ) (middle : Bool) (f : ℕ → Bool) :=
  interval (l/B^7) (h/B^7) fun t =>
    let a := t/B
    let c := t%B
    if (c+4*a+4)%B ≤ 8 ∧ (middle = false ∨ (c+4*(B-a))%B ≤ 8)
    then f (swap2 B t) else true

private def scan (b : ℕ) :=
  testAll (fun j => testAll (fun u =>
    let a := j+1
    let c := (4*a+u)%b
    let l := (b*a+c)*b^7
    let h := l+b^7-1
    if (b+3)^8 ≤ h then
      probe (b+1) l h true fun s =>
      probe (b+2) l h true fun t =>
      probe (b+3) l h false fun v =>
      finish b l h (a+b*c) s t v
    else true) 9) (b-1)

private lemma all_elim {f : ℕ → Bool} {n i : ℕ} (ht : testAll f n = true) (hi : i<n) :
    f i = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [testAll,Bool.and_eq_true] at ht
    rcases (show i=n ∨ i<n by omega) with rfl|h
    · exact ht.1
    · exact ih ht.2 h

private lemma in_interval {l h i : ℕ} {f : ℕ → Bool}
    (ht : interval l h f = true) (hl : l ≤ i) (hh : i ≤ h) : f i = true := by
  have he := all_elim (i:=i-l) ht (by omega)
  simpa only [Nat.add_sub_of_le hl] using he

/-- A fixed interpolation identity works even when the squares of the
four bases are not relatively prime. -/
private lemma crt (b n : ℕ) :
    residue b (n%b^2) (n%(b+1)^2) (n%(b+2)^2) (n%(b+3)^2) = 108*n % period b := by
  let R := combine b (n%b^2) (n%(b+1)^2) (n%(b+2)^2) (n%(b+3)^2)
  have he : ∃ t : ℤ, (↑(108*n:ℕ) : ℤ) - R = (period b:ℤ)*t := by
    refine ⟨(3-11*(b:ℤ))*↑(n/b^2) - 27*(b:ℤ)*↑(n/(b+1)^2:ℕ) +
      27*((b:ℤ)+3)*↑(n/(b+2)^2:ℕ) + (3+11*((b:ℤ)+3))*↑(n/(b+3)^2:ℕ),?_⟩
    have hr (m : ℕ) : (↑(n%m^2) : ℤ) = n - (↑(m^2:ℕ):ℤ)*↑(n/m^2) := by
      have hh := congrArg (fun x : ℕ => (x:ℤ)) (Nat.mod_add_div n (m^2))
      rw [Nat.cast_add,Nat.cast_mul] at hh
      omega
    unfold R combine period
    dsimp only
    rw [hr b,hr (b+1),hr (b+2),hr (b+3)]
    push_cast
    ring
  have h : R ≡ (↑(108*n:ℕ):ℤ) [ZMOD (period b:ℤ)] := Int.modEq_iff_dvd.mpr he
  change (R % (period b:ℤ)).toNat = _
  rw [h,← Int.natCast_emod,Int.toNat_natCast]

private lemma finish_sound {b l h n : ℕ} (hl : l ≤ n) (hh : n ≤ h) (hb : bad b n = true)
    (ht : finish b l h (n%b^2) (n%(b+1)^2) (n%(b+2)^2) (n%(b+3)^2) = true) : False := by
  unfold finish at ht
  dsimp only at ht
  have he := in_interval (i:=108*n/period b) ht
    (Nat.div_le_div_right (by omega)) (Nat.div_le_div_right (by omega))
  have eq : period b*(108*n/period b) +
      residue b (n%b^2) (n%(b+1)^2) (n%(b+2)^2) (n%(b+3)^2) = 108*n := by
    rw [crt,add_comm,Nat.mod_add_div]
  rw [eq,Nat.mul_div_cancel_left _ (by decide : 0 < 108)] at he
  simp [hl,hh,hb] at he

private def pal (b N : ℕ) : Prop :=
  (Nat.digits b N).length=9 ∧ NontrivPalindrome b N

private lemma first_two {b N : ℕ} (hb : 2 ≤ b) (p : pal b N) :
    0 < N%b ∧ N/b^7 = b*(N%b)+N/b%b ∧
    N%b^2 = N%b + b*(N/b%b) ∧ outsideOK b N = true := by
  obtain ⟨ha,_,ht,hlo⟩ := CoffeeMonkey.palindrome_ends (p:=8) hb (by decide) p.1 p.2.2
  have hh : N/b^7 = b*(N%b)+N/b%b := by simpa [add_comm] using ht
  have hb' : 0 < b := by omega
  have hl := Nat.mod_lt (N/b) hb'
  refine ⟨ha,hh,hlo,?_⟩
  simp only [outsideOK,swap2,hh,hlo,beq_iff_eq,
    Nat.mul_add_div hb',Nat.div_eq_of_lt hl,add_zero,Nat.mul_add_mod,Nat.mod_eq_of_lt hl]

private lemma low_mod {B N : ℕ} (hb : 2 ≤ B) (p : pal B N) (p' : pal (B+1) N) :
    ∃ u : ℕ, u ≤ 8 ∧ N/B%B = (4*(N%B)+u)%B := by
  have h := extract hb p.1 p.2
  have h' := extract (by omega : 2 ≤ B+1) p'.1 p'.2
  rw [Nat.cast_add,Nat.cast_one] at h'
  obtain ⟨u,t,hu,hu',he,_⟩ := plus (by omega) h h'
  refine ⟨u.toNat,by omega,?_⟩
  have hm := congrArg (fun z : ℤ => z % (B:ℤ)) he
  rw [Int.add_mul_emod_self_left,← Int.natCast_emod,Nat.mod_mod] at hm
  have cast : (4:ℤ)*↑(N%B)+u = ↑(4*(N%B)+u.toNat) := by
    push_cast;omega
  rw [cast,← Int.natCast_emod] at hm
  exact_mod_cast hm

private lemma high_mod {B N : ℕ} (hb : 2 ≤ B) (p : pal B N) (p' : pal (B+1) N) :
    (N/(B+1)%(B+1)+4*(N%(B+1))+4)%(B+1) ≤ 8 := by
  have h := extract hb p.1 p.2
  have h' := extract (by omega : 2 ≤ B+1) p'.1 p'.2
  obtain ⟨v,q,hv,hv',he,_⟩ := minus (by omega) h' (a:=↑(N%B)) (c:=↑(N/B%B))
    (by simpa using h)
  have he' : (↑(N/(B+1)%(B+1)+4*(N%(B+1))+4):ℤ) = ↑((v+4).toNat)+(↑(B+1:ℕ):ℤ)*q := by
    rw [Int.toNat_of_nonneg (by omega),Nat.cast_add,Nat.cast_add,Nat.cast_mul]
    norm_num
    push_cast at he
    linarith
  have hm := congrArg (fun z : ℤ => z % (↑(B+1:ℕ):ℤ)) he'
  rw [Int.add_mul_emod_self_left,← Int.natCast_emod,← Int.natCast_emod] at hm
  exact le_trans (le_of_eq (Int.ofNat_inj.mp hm)) ((Nat.mod_le _ _).trans (by omega))

private lemma probe_sound {b N l h : ℕ} (lb : l ≤ N) (ub : N ≤ h)
    (hb : 2 ≤ b) (p : pal b N)
    (hv : (N/b%b+4*(N%b)+4)%b ≤ 8) {mid : Bool}
    (hu : mid=true → ∃ u : ℕ, u ≤ 8 ∧ N/b%b=(4*(N%b)+u)%b)
    {f : ℕ → Bool} (ht : probe b l h mid f = true) :
    f (N%b^2) = true := by
  obtain ⟨_,hh,hlo,_⟩ := first_two hb p
  have he := in_interval (i:=N/b^7) ht (Nat.div_le_div_right lb) (Nat.div_le_div_right ub)
  have hl := Nat.mod_lt (N/b) (by omega : 0 < b)
  have hb' : 0 < b := by omega
  have hu' : mid=false ∨ (N/b%b+4*(b-N%b))%b ≤ 8 := by
    cases mid
    · exact Or.inl rfl
    · obtain ⟨u,hu,eq⟩ := hu rfl
      right
      rw [eq,Nat.mod_add_mod,show 4*(N%b)+u+4*(b-N%b)=u+4*b by
        have := Nat.mod_lt N hb';omega,Nat.add_mul_mod_self_right]
      exact (Nat.mod_le _ _).trans hu
  simp only [hh,Nat.mul_add_div hb',Nat.div_eq_of_lt hl,add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hl,swap2,if_pos (And.intro hv hu')] at he
  rw [hlo]
  exact he

private lemma third {B N : ℕ} (hb : 2 ≤ B) (p : pal B N) :
    N/B^2%B=N/B^6%B := by
  rw [← Nat.getD_digits N 2 hb,← Nat.getD_digits N 6 hb]
  have hl := p.1
  have hp := p.2.2
  generalize Nat.digits B N = l at hl hp ⊢
  rcases l with _|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨f,_|⟨g,_|⟨j,_|⟨k,_|⟨r,l⟩⟩⟩⟩⟩⟩⟩⟩⟩⟩
  all_goals simp at hl
  simp at hp
  simp [List.getD]
  tauto

private lemma small {b N : ℕ} (hb : 2 ≤ b) (hscan : scan b = true)
    (p : pal b N) (q : pal (b+1) N) (r : pal (b+2) N) (s : pal (b+3) N) : False := by
  obtain ⟨u,hu,he⟩ := low_mod hb p q
  obtain ⟨ha,ht,_,hp⟩ := first_two hb p
  let l := (b*(N%b)+(4*(N%b)+u)%b)*b^7
  let h := l+b^7-1
  have el : l=N/b^7*b^7 := by unfold l; rw [ht,he]
  have hlo : l ≤ N := by rw [el];exact Nat.div_mul_le_self _ _
  have hhi : N ≤ h := by
    have hh := Nat.mod_add_div N (b^7)
    have hlt := Nat.mod_lt N (show 0 < b^7 by positivity)
    unfold h
    rw [el,mul_comm (N/b^7)]
    omega
  have high : (b+3)^8 ≤ h := by
    obtain ⟨ha,hh,_⟩ := CoffeeMonkey.palindrome_ends (p:=8)
      (by omega : 2 ≤ b+3) (by decide) s.1 s.2.2
    have hg : 1 ≤ N/(b+3)^8 := by omega
    exact (by simpa using (Nat.le_div_iff_mul_le (by positivity : 0 < (b+3)^8)).mp hg :
      (b+3)^8 ≤ N).trans hhi
  have lt := Nat.mod_lt N (by omega : 0 < b)
  have h1 := all_elim (i:=N%b-1) hscan (by omega)
  rw [show N%b-1+1=N%b by omega] at h1
  have h2 := all_elim (i:=u) h1 (by omega)
  rw [if_pos high] at h2
  have eh : N%b+b*((4*(N%b)+u)%b)=N%b^2 := by rw [←he,(first_two hb p).2.2.1]
  rw [eh] at h2
  have c1 := probe_sound hlo hhi (by omega) q (high_mod hb p q) (fun _ => low_mod (by omega) q r) h2
  have c2 := probe_sound hlo hhi (by omega) r (high_mod (by omega) q r) (fun _ => low_mod (by omega) r s) c1
  have c3 := probe_sound hlo hhi (by omega) s (high_mod (by omega) r s) (by simp) c2
  have hs : bad b N = true := by
    simp [bad,hp,(first_two (by omega) q).2.2.2,(first_two (by omega) r).2.2.2,
      (first_two (by omega) s).2.2.2,third hb p]
  exact finish_sound hlo hhi hs c3

private lemma leading {B N a c A C : ℤ} (hb : 95 ≤ B)
    (lo : word B N a c) (hi : word (B+1) N A C) :
    0 ≤ (a-A)*B+c-8*A-C ∧ (a-A)*B+c-8*A-C ≤ 38 := by
  obtain ⟨_,_,_,_,hl,hl',_⟩ := lo
  obtain ⟨hA,hA',hC,hC',hh,hh',_⟩ := hi
  have bp : 0 < B := by omega
  have b7 : 0 < B^7 := by positivity
  have b6 : 0 < B^6 := by positivity
  have p8 : 0 ≤ (B+1)^8-(B^8+8*B^7) := by ring_nf; positivity
  have p7 : 0 ≤ (B+1)^7-B^7 := by ring_nf; positivity
  have q8 : 0 ≤ B^8+8*B^7+29*B^6-(B+1)^8 := by
    obtain ⟨k,hk,h⟩ : ∃ k : ℤ, 0 ≤ k ∧ B=k+95 := ⟨B-95,by omega,by omega⟩
    rw [h]; ring_nf; positivity
  have q7 : 0 ≤ B^7+8*B^6-(B+1)^7 := by
    obtain ⟨k,hk,h⟩ : ∃ k : ℤ, 0 ≤ k ∧ B=k+95 := ⟨B-95,by omega,by omega⟩
    rw [h]; ring_nf; positivity
  constructor
  · have hh1 : 0 < ((a-A)*B+c-8*A-C+1)*B^7 := by
      linarith only [hl',hh,mul_nonneg (by omega : 0 ≤ A) p8,mul_nonneg hC p7]
    have := pos_of_mul_pos_left hh1 b7.le
    omega
  · have hh2 : 0 < (39-((a-A)*B+c-8*A-C))*B^7 := by
      linarith only [hl,hh',mul_nonneg (by omega : 0 ≤ A) q8,
        mul_nonneg (by omega : 0 ≤ C+1) q7,
        mul_nonneg (show 0 ≤ 38*B-29*A-8*(C+1) by omega) b6.le]
    have := pos_of_mul_pos_left hh2 b7.le
    omega

private lemma digits_core {B a c u v : ℤ} (hb : 96 ≤ B) (ha : 1 ≤ a)
    (ha' : a < B) (hc : 0 ≤ c) (hc' : c < B)
    (hu : 0 ≤ u) (hu' : u ≤ 8) (hv : -4 ≤ v) (hv' : v ≤ 4)
    (pp : ∃ p, c=4*a+u+B*p) (qq : ∃ q, c= -4*a+v+B*q) :
    ∃ m : ℤ, 1 ≤ m ∧ m ≤ 8 ∧ m*B=8*a+u-v ∧
      (m=1 → 2*c=B+u+v) ∧ (m=2 → 2*c=u+v ∨ 2*c=2*B+u+v) := by
  obtain ⟨p,hp⟩ := pp
  obtain ⟨q,hq⟩ := qq
  have he : (q-p)*B=8*a+u-v := by linarith
  have he' : (q+p)*B=2*c-u-v := by linarith
  have hlow : 0 ≤ q+p := by
    by_contra! h
    nlinarith
  have hhigh : q+p ≤ 2 := by
    by_contra! h
    nlinarith
  refine ⟨q-p,?_,?_,he,?_,?_⟩
  · by_contra! h
    nlinarith
  · by_contra! h
    nlinarith
  · intro hm
    rw [show q+p=1 by omega] at he'
    linarith
  · intro hm
    rcases (show q+p=0 ∨ q+p=2 by omega) with hz|hz
    · rw [hz] at he';left;linarith
    · rw [hz] at he';right;linarith

private lemma middle {B a c A C u v U V m M : ℤ} (hb : 96 ≤ B)
    (ha : 1 ≤ a) (ha' : a < B) (hc : 0 ≤ c) (hc' : c < B)
    (hC : 0 ≤ C) (hC' : C < B+1)
    (hu : 0 ≤ u) (hu' : u ≤ 8) (hv : -4 ≤ v) (hv' : v ≤ 4)
    (hU : 0 ≤ U) (hU' : U ≤ 8) (hV : -4 ≤ V) (hV' : V ≤ 4)
    (hm : 1 ≤ m) (hm' : m ≤ 8) (he : m*B=8*a+u-v)
    (hM : 1 ≤ M) (hM' : M ≤ 8) (hE : M*(B+1)=8*A+U-V)
    (ht : 0 ≤ (a-A)*B+c-8*A-C) (ht' : (a-A)*B+c-8*A-C ≤ 38)
    (h1 : m=1 → 2*c=B+u+v) (h2 : m=2 → 2*c=u+v ∨ 2*c=2*B+u+v) (hs : 2*A+2*C ≤ a+B*u) :
    m=1 ∧ M=1 ∧ a=A+1 := by
  have hd : 0 ≤ a-A := by
    by_contra! h
    nlinarith
  have hd' : a-A ≤ 9 := by
    by_contra! h
    nlinarith
  have eq : m=M := by
    have e : (m-M)*B=8*(a-A)+u-v-U+V+M := by linarith
    rcases lt_trichotomy m M with lt|eq|gt
    · nlinarith
    · exact eq
    · nlinarith
  subst M
  have heq : U-V-(u-v)=8*(a-A)+m := by linarith
  have hle : a-A ≤ 1 := by omega
  have hle' : m ≤ 2 := by
    have e : (a-A)*B ≤ B := by nlinarith
    by_contra! h
    nlinarith
  have hm1 : m=1 := by
    by_contra! h
    have eq : m=2 := by omega
    rw [eq] at he hE
    have ht2 : a-A=1 := by
      by_contra! h'
      rw [show a-A=0 by omega, zero_mul] at ht
      omega
    rw [ht2,one_mul] at ht
    have hh : 1 ≤ u := by
      by_contra! h'
      rw [show u=0 by omega] at hs
      omega
    specialize h2 eq
    omega
  refine ⟨hm1,hm1,?_⟩
  rw [hm1,one_mul] at he hE
  by_contra! h
  rw [show a-A=0 by omega,zero_mul] at ht
  specialize h1 hm1
  -- In this case even the second leading digit cannot wrap.
  omega

private lemma outside {B a c A C u v U V l t r w : ℤ} (hb : 96 ≤ B)
    (ht : 0 ≤ t) (ht' : t < B-1) (hw : 0 ≤ w) (hw' : w < B+2)
    (hu : 0 ≤ u) (hu' : u ≤ 8) (hv : -4 ≤ v) (hv' : v ≤ 4)
    (hU : 0 ≤ U) (hU' : U ≤ 8) (hV : -4 ≤ V) (hV' : V ≤ 4)
    (he : B=8*a+u-v) (hE : B+1=8*A+U-V) (hd : a=A+1)
    (hc : 2*c=B+u+v) (hC : 2*C=B+1+U+V)
    (tl : 0 ≤ (l-a)*(B-1)+t-8*a-c) (tl' : (l-a)*(B-1)+t-8*a-c ≤ 38)
    (tr : 0 ≤ (A-r)*(B+1)+C-8*r-w) (tr' : (A-r)*(B+1)+C-8*r-w ≤ 38)
    (hs : 2*A+2*C ≤ a+B*u) (hs' : a+B*v ≤ 2*l-2*t+3*(B-2))
    (hS : A+(B+1)*U ≤ 2*r+2*w+5*(B+1))
    (hS' : 2*a-2*c-2*(B-1) ≤ A+(B+1)*V) : False := by
  have dl : l-a=1 := by
    rcases lt_trichotomy (l-a) 1 with h|h|h
    · have h' : (l-a)*(B-1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · exact h
    · have h' := mul_le_mul_of_nonneg_right (show 2 ≤ l-a by omega) (show 0 ≤ B-1 by omega)
      omega
  have dr : A-r=1 := by
    rcases lt_trichotomy (A-r) 1 with h|h|h
    · have h' : (A-r)*(B+1) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)
      omega
    · exact h
    · have h' := mul_le_mul_of_nonneg_right (show 2 ≤ A-r by omega) (show 0 ≤ B+1 by omega)
      omega
  rw [dl,one_mul] at tl tl'
  rw [dr,one_mul] at tr tr'
  have hu2 : 2 ≤ u := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show u ≤ 1 by omega) (show 0 ≤ B by omega)
    omega
  have hv2 : v ≤ 2 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 3 ≤ v by omega) (show 0 ≤ B by omega)
    omega
  have hU6 : U ≤ 6 := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show 7 ≤ U by omega) (show 0 ≤ B+1 by omega)
    omega
  have hV2 : -2 ≤ V := by
    by_contra! h
    have := mul_le_mul_of_nonneg_left (show V ≤ -3 by omega) (show 0 ≤ B+1 by omega)
    omega
  omega

private lemma large {B N a c A C l t r w : ℤ} (hb : 96 ≤ B)
    (h0 : word (B-1) N l t) (h1 : word B N a c)
    (h2 : word (B+1) N A C) (h3 : word (B+2) N r w) : False := by
  obtain ⟨u,p,hu,hu',ep,hs,_⟩ := plus (by omega) h1 h2
  obtain ⟨v,q,hv,hv',eq,_,hs'⟩ := minus (by omega) h1 h0
  obtain ⟨U,P,hU,hU',eP,_,hS⟩ := plus (by omega) h2 (a:=r) (c:=w) (by rw [show B+1+1=B+2 by omega];exact h3)
  obtain ⟨V,Q,hV,hV',eQ,hS',_⟩ := minus (by omega) h2 (a:=a) (c:=c) (by simpa using h1)
  have hl := leading (by omega) h0 (A:=a) (C:=c) (by simpa using h1)
  have hmid := leading (by omega) h1 h2
  have hr := leading (by omega) h2 (A:=r) (C:=w) (by rw [show B+1+1=B+2 by omega];exact h3)
  obtain ⟨ha,ha',hc,hc',_⟩ := h1
  obtain ⟨hA,hA',hC,hC',_⟩ := h2
  obtain ⟨m,hm,hm',he,he1,he2⟩ :=
    digits_core hb ha ha' hc hc' hu hu' hv hv' ⟨p,ep⟩ ⟨q,eq⟩
  obtain ⟨M,hM,hM',hE,hE1,_⟩ :=
    digits_core (by omega) hA hA' hC hC' hU hU' hV hV' ⟨P,eP⟩ ⟨Q,eQ⟩
  obtain ⟨em,eM,hd⟩ := middle hb ha ha' hc hc' hC hC' hu hu' hv hv' hU hU' hV hV'
    hm hm' he hM hM' hE hmid.1 hmid.2 he1 he2 hs
  rw [em,one_mul] at he
  rw [eM,one_mul] at hE
  rw [show B+1-2=B-1 by omega] at hS'
  exact outside hb h0.2.2.1 h0.2.2.2.1 h3.2.2.1 h3.2.2.2.1 hu hu' hv hv' hU hU' hV hV'
    he hE hd (he1 em) (hE1 eM) hl.1 hl.2 hr.1 hr.2 hs hs' hS hS'

set_option maxHeartbeats 0 in
set_option maxRecDepth 8192 in
private theorem scanned : interval 2 94 scan = true := by decide +kernel

/-- Four consecutive bases cannot all give nine-digit palindromes. -/
theorem nine {b N : ℕ} (hb : 2 ≤ b)
    (hlen : ∀ i < 4, (Nat.digits (b+i) N).length=9) :
    ¬ ∀ i < 4, NontrivPalindrome (b+i) N := by
  intro hp
  have P (i : ℕ) (hi : i < 4) : pal (b+i) N := ⟨hlen i hi,hp i hi⟩
  rcases Nat.lt_or_ge b 95 with smallB|largeB
  · exact small hb (in_interval scanned hb (by omega))
      (P 0 (by decide)) (P 1 (by decide)) (P 2 (by decide)) (P 3 (by decide))
  have w (i : ℕ) (hi : i < 4) := extract (by omega : 2 ≤ b+i) (hlen i hi) (hp i hi)
  have w0 := w 0 (by decide)
  have w1 := w 1 (by decide)
  have w2 := w 2 (by decide)
  have w3 := w 3 (by decide)
  rw [show (↑(b+0:ℕ) : ℤ) = ↑(b+1:ℕ)-1 by omega] at w0
  rw [show (↑(b+2:ℕ) : ℤ) = ↑(b+1:ℕ)+1 by omega] at w2
  rw [show (↑(b+3:ℕ) : ℤ) = ↑(b+1:ℕ)+2 by omega] at w3
  exact large (by omega) w0 w1 w2 w3

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/reductions/mo-268590.R1.lean#L15-L25 (via LTS Wiki)
private lemma even_palindrome_dvd_succ {b N : ℕ} (h : NontrivPalindrome b N)
    (he : Even (Nat.digits b N).length) : b + 1 ∣ N := by
  let dig := (Nat.digits b N).map (fun d : ℕ => (d : ℤ))
  have hp : dig.Palindrome := (List.Palindrome.of_reverse_eq h.2).map _
  have he' : Even dig.length := by simpa [dig] using he
  have hdiv : ((b + 1 : ℕ) : ℤ) ∣ (b : ℤ) - (-1) := ⟨1, by push_cast; ring⟩
  rw [Nat.dvd_iff_dvd_ofDigits (b + 1) b (-1) hdiv, Nat.ofDigits_neg_one]
  refine ⟨0, (show dig.alternatingSum = 0 from ?_)⟩
  have hrev := dig.alternatingSum_reverse
  rw [hp.reverse_eq, pow_succ', he'.neg_one_pow, mul_one, neg_one_zsmul] at hrev
  exact eq_zero_of_neg_eq hrev.symm

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/reductions/mo-268590.R1.lean#L27-L29 (via LTS Wiki)
private lemma palindrome_ne_zero {b N : ℕ} (h : NontrivPalindrome b N) : N ≠ 0 := by
  intro hN
  simpa [hN] using h.1

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/6875b3e9280fde2362b0c43f52dd52f160fd7b21/reductions/mo-268590.R1.lean#L31-L43 (via LTS Wiki)
private lemma odd_length_of_next_palindrome {b N : ℕ} (hb : 2 ≤ b)
    (h : NontrivPalindrome b N) (hnext : NontrivPalindrome (b + 1) N) :
    Odd (Nat.digits b N).length := by
  rcases Nat.even_or_odd (Nat.digits b N).length with he | ho
  · exfalso
    have hdiv := even_palindrome_dvd_succ h he
    have hn := palindrome_ne_zero hnext
    have hhead : (Nat.digits (b + 1) N).head! = 0 := by
      rw [Nat.head!_digits (by omega : b + 1 ≠ 1), Nat.mod_eq_zero_of_dvd hdiv]
    have hlast := congrArg List.head? hnext.2
    rw [List.head?_reverse, List.getLast?_eq_getLast (Nat.digits_ne_nil_iff_ne_zero.mpr hn)] at hlast
    exact Nat.getLast_digit_ne_zero (b + 1) hn ((List.head!_of_head? hlast.symm).symm.trans hhead)
  · exact ho

/-- The small odd lengths. This matches R2.H1.R2.H1, for reuse of the
known length 3, 5 and 7 work once that proof lands. -/
def H1 : Prop :=
  ∀ N b k : ℕ, 2 ≤ b → 1 ≤ k → k ≤ 3 →
    (∀ i < 4, (Nat.digits (b+i) N).length = 2*k+1) →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) N

/-- Only equal odd lengths at least eleven remain beyond H1. -/
def H2 : Prop :=
  ∀ N b k : ℕ, 2 ≤ b → 5 ≤ k →
    (∀ i < 4, (Nat.digits (b+i) N).length = 2*k+1) →
    ¬ ∀ i < 4, NontrivPalindrome (b+i) N

theorem main : H1 → H2 → OMA.R_mo_268590_R2.H1 := by
  intro sm lg N b hb hl h
  obtain ⟨k,hk⟩ := odd_length_of_next_palindrome hb (h 0 (by decide)) (h 1 (by decide))
  have h2 : 2 ≤ (Nat.digits b N).length := (h 0 (by decide)).1
  have he (i : ℕ) (hi : i < 4) := (hl i hi).trans hk
  rcases lt_trichotomy k 4 with lt|eq|gt
  · exact sm N b k hb (by omega) (by omega) he h
  · subst k
    exact nine hb he h
  · exact lg N b k hb (by omega) he h

end OMA.R_mo_268590_R2_H1_R3
