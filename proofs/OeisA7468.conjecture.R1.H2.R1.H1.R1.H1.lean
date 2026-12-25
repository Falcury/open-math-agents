import OMAReductions.R_OeisA7468_conjecture_R1_H2_R1_H1_R1

-- Credit: @Falcury
-- Source: https://oeis.org/A007468
-- The factorial-gcd sieve and batch pattern draw on the earlier odd-row proof.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA7468.conjecture.R1.H2.R1.H2.R1.H1.lean (via LTS Wiki)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/oeis-a394660.R2.H1.R1.lean (wheel certificate)

/-!
We verify the stronger assertion that no row from 101 to 400 has square sum.
The table contains only proposed cuts and square roots. The kernel checks the
count and sum on every interval by a balanced recursion. Prefix counts then
identify the exact prime indices in each row, independently of the table.
-/

namespace RowSum400

private def wheel : ℕ := 15161806181366890704755537519628428221282838501257142250824360639698299050776571382489681778825684381429314058890905101687022024744606800532531764952734582389201393752832486383043169059475949454418063248428056646723694341952991408637386677631205400831455008554143754794994126167401137152222379676492247471515691285702536834646805381995650206229354446213284302569283840180834930263739794772017863585682362821412785936104792844891075228278568320000

private def flag (x : ℕ) : Bool :=
  if x ≤ 1024 then decide x.Prime else x.gcd wheel == 1


set_option maxRecDepth 6000 in
private theorem wheel_dvd : wheel ∣ Nat.factorial 1024 := by decide +kernel

set_option maxRecDepth 6000 in
private theorem wheel_all : ∀ i : Fin 1023, i.val + 2 ∣ wheel := by decide +kernel

private theorem flag_iff {n : ℕ} (hn : n < 1048576) : flag n = true ↔ n.Prime := by
  by_cases small : n ≤ 1024
  · simp [flag, small]
  rw [flag, if_neg small, beq_iff_eq]
  constructor
  · intro h
    by_contra hnp
    have low := (Nat.minFac_prime (by omega : n ≠ 1)).two_le
    have high : n.minFac ≤ 1024 := by
      have hh := Nat.minFac_sq_le_self (by omega : 0 < n) hnp
      rw [pow_two] at hh
      by_contra! hbig
      have := Nat.mul_le_mul hbig hbig
      omega
    have hd : n.minFac ∣ wheel := by
      simpa only [Nat.sub_add_cancel low] using wheel_all ⟨n.minFac-2, by omega⟩
    have hbad := Nat.dvd_gcd (Nat.minFac_dvd n) hd
    rw [h] at hbad
    exact (by omega : n.minFac ≠ 1) (Nat.eq_one_of_dvd_one hbad)
  · intro hp
    have hc : n.Coprime (Nat.factorial 1024) :=
      (Nat.coprime_factorial_iff hp.ne_one).mpr (by rw [hp.minFac_eq]; omega)
    exact (hc.of_dvd_right wheel_dvd).gcd_eq_one

private noncomputable def pc (x : ℕ) := Nat.count Nat.Prime x
private noncomputable def ps (x : ℕ) := ∑ i ∈ Finset.range (pc x), Nat.nth Nat.Prime i

private theorem step (l : ℕ) (hl : l < 1048576) :
    pc (l+1) = pc l + (if flag l then 1 else 0) ∧
    ps (l+1) = ps l + (if flag l then l else 0) := by
  by_cases h : l.Prime
  · have hf := (flag_iff hl).mpr h
    simp [ps, pc, Nat.count_succ, h, hf, Finset.sum_range_succ, Nat.nth_count h]
  · have hf := mt (flag_iff hl).mp h
    simp [ps, pc, Nat.count_succ, hf, h]

private def scan : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, l, w => if w == 1 && flag l then (1,l) else (0,0)
  | k+1, l, w => if w == 0 then (0,0) else
    let m := w / 2
    let a := scan k l m
    let b := scan k (l+m) (w-m)
    (a.1+b.1, a.2+b.2)

private theorem scan_spec (k l w : ℕ) (hw : w ≤ 2^k) (hu : l+w ≤ 1048576) :
    pc (l+w) = pc l + (scan k l w).1 ∧ ps (l+w) = ps l + (scan k l w).2 := by
  induction k generalizing l w with
  | zero =>
    rw [pow_zero] at hw
    interval_cases w
    · simp [scan]
    · have h := step l (by omega)
      cases hf : flag l <;> simp [scan,hf] at h ⊢ <;> exact h
  | succ k ih =>
    rw [pow_succ] at hw
    by_cases hz : w = 0
    · simp [hz, scan]
    have ha := ih l (w/2) (by omega) (by omega)
    have hb := ih (l+w/2) (w-w/2) (by omega) (by omega)
    rw [show l+w/2+(w-w/2) = l+w by omega] at hb
    simp only [scan, beq_iff_eq, hz, if_false]
    omega

/- The endpoints are exclusive. Each entry holds an endpoint in its lower
20 bits and a proposed lower square root in the remaining bits. -/
private def hint : ℕ → ℕ
  | 0 => 0
  | 1 => 1048579
  | 2 => 2097158
  | 3 => 5242894
  | 4 => 9437214
  | 5 => 14680112
  | 6 => 19923018
  | 7 => 26214508
  | 8 => 33554584
  | 9 => 41943238
  | 10 => 50331906
  | 11 => 58720574
  | 12 => 69206414
  | 13 => 78643668
  | 14 => 89129532
  | 15 => 100663956
  | 16 => 112198402
  | 17 => 124781428
  | 18 => 137364476
  | 19 => 149947520
  | 20 => 163579148
  | 21 => 178259374
  | 22 => 191891016
  | 23 => 206571256
  | 24 => 222300100
  | 25 => 238028906
  | 26 => 254806340
  | 27 => 270535202
  | 28 => 287312616
  | 29 => 304090078
  | 30 => 322964716
  | 31 => 340790742
  | 32 => 358616790
  | 33 => 377491434
  | 34 => 396366086
  | 35 => 416289330
  | 36 => 436212590
  | 37 => 456135864
  | 38 => 478156298
  | 39 => 498079540
  | 40 => 519051422
  | 41 => 540023320
  | 42 => 562043756
  | 43 => 585112886
  | 44 => 607133334
  | 45 => 630202420
  | 46 => 654320106
  | 47 => 676340612
  | 48 => 700458260
  | 49 => 723527372
  | 50 => 747645116
  | 51 => 772811416
  | 52 => 799026336
  | 53 => 825241252
  | 54 => 850407574
  | 55 => 875573884
  | 56 => 900740248
  | 57 => 928003770
  | 58 => 955267358
  | 59 => 981482286
  | 60 => 1007697216
  | 61 => 1034960786
  | 62 => 1064321572
  | 63 => 1092633712
  | 64 => 1119897312
  | 65 => 1148209518
  | 66 => 1179667484
  | 67 => 1207979696
  | 68 => 1237340538
  | 69 => 1267749906
  | 70 => 1296062094
  | 71 => 1326471542
  | 72 => 1356880968
  | 73 => 1386241790
  | 74 => 1418748476
  | 75 => 1450206522
  | 76 => 1481664576
  | 77 => 1513122650
  | 78 => 1545629314
  | 79 => 1578135940
  | 80 => 1609594082
  | 81 => 1644197978
  | 82 => 1676704668
  | 83 => 1711308524
  | 84 => 1742766656
  | 85 => 1775273382
  | 86 => 1808828690
  | 87 => 1844481202
  | 88 => 1879085116
  | 89 => 1912640496
  | 90 => 1948293076
  | 91 => 1983945622
  | 92 => 2019598226
  | 93 => 2055250770
  | 94 => 2089854672
  | 95 => 2124458760
  | 96 => 2162208510
  | 97 => 2198909760
  | 98 => 2236659606
  | 99 => 2274409394
  | 100 => 2311110628
  | 101 => 2347811818
  | 102 => 2385561748
  | 103 => 2423311570
  | 104 => 2461061466
  | 105 => 2499859864
  | 106 => 2538658368
  | 107 => 2576408196
  | 108 => 2614158098
  | 109 => 2651907986
  | 110 => 2691755182
  | 111 => 2732650870
  | 112 => 2772498048
  | 113 => 2813393736
  | 114 => 2854289502
  | 115 => 2894136704
  | 116 => 2935032386
  | 117 => 2975928228
  | 118 => 3018921218
  | 119 => 3058768302
  | 120 => 3099664186
  | 121 => 3141608554
  | 122 => 3182504404
  | 123 => 3225497368
  | 124 => 3267441880
  | 125 => 3310434882
  | 126 => 3352379290
  | 127 => 3394323756
  | 128 => 3438365424
  | 129 => 3481358570
  | 130 => 3525400196
  | 131 => 3570490550
  | 132 => 3613483594
  | 133 => 3657525340
  | 134 => 3700518408
  | 135 => 3744560128
  | 136 => 3787553282
  | 137 => 3833692300
  | 138 => 3879831190
  | 139 => 3924921568
  | 140 => 3968963378
  | 141 => 4016150930
  | 142 => 4062289956
  | 143 => 4108428986
  | 144 => 4154567960
  | 145 => 4201755644
  | 146 => 4247894590
  | 147 => 4295082364
  | 148 => 4342270014
  | 149 => 4389457666
  | 150 => 4437693916
  | 151 => 4483832988
  | 152 => 4531020628
  | 153 => 4579256944
  | 154 => 4627493312
  | 155 => 4675729554
  | 156 => 4722917316
  | 157 => 4772202240
  | 158 => 4821487256
  | 159 => 4870772062
  | 160 => 4917959890
  | 161 => 4967244914
  | 162 => 5016529778
  | 163 => 5066863540
  | 164 => 5118245706
  | 165 => 5168579354
  | 166 => 5217864308
  | 167 => 5267149288
  | 168 => 5316434400
  | 169 => 5367816634
  | 170 => 5419198970
  | 171 => 5471629812
  | 172 => 5523012206
  | 173 => 5574394430
  | 174 => 5627874050
  | 175 => 5680305056
  | 176 => 5733784442
  | 177 => 5785166786
  | 178 => 5836549284
  | 179 => 5890028716
  | 180 => 5942459664
  | 181 => 5993842174
  | 182 => 6047321674
  | 183 => 6100801162
  | 184 => 6152183684
  | 185 => 6205663306
  | 186 => 6260191470
  | 187 => 6313671146
  | 188 => 6368199390
  | 189 => 6421679094
  | 190 => 6477255914
  | 191 => 6531784332
  | 192 => 6587361212
  | 193 => 6641889414
  | 194 => 6694320432
  | 195 => 6749897512
  | 196 => 6806523076
  | 197 => 6863148640
  | 198 => 6918725520
  | 199 => 6974302440
  | 200 => 7029879454
  | 201 => 7086505088
  | 202 => 7141033334
  | 203 => 7196610506
  | 204 => 7256381984
  | 205 => 7315104858
  | 206 => 7371730534
  | 207 => 7428356154
  | 208 => 7484981766
  | 209 => 7542655952
  | 210 => 7599281704
  | 211 => 7656955992
  | 212 => 7715678896
  | 213 => 7774401886
  | 214 => 7833124914
  | 215 => 7892896442
  | 216 => 7950570726
  | 217 => 8007196470
  | 218 => 8065919400
  | 219 => 8125691024
  | 220 => 8185462670
  | 221 => 8245234278
  | 222 => 8303957324
  | 223 => 8363728928
  | 224 => 8425597878
  | 225 => 8485369510
  | 226 => 8547238418
  | 227 => 8609107360
  | 228 => 8670976264
  | 229 => 8730747928
  | 230 => 8789470946
  | 231 => 8850291370
  | 232 => 8913208938
  | 233 => 8974029238
  | 234 => 9034849494
  | 235 => 9093572582
  | 236 => 9155441586
  | 237 => 9216261938
  | 238 => 9278130876
  | 239 => 9339999924
  | 240 => 9402917580
  | 241 => 9464786648
  | 242 => 9528752870
  | 243 => 9591670526
  | 244 => 9653539576
  | 245 => 9716457260
  | 246 => 9778326232
  | 247 => 9842292650
  | 248 => 9907307700
  | 249 => 9972322520
  | 250 => 10035240174
  | 251 => 10100255416
  | 252 => 10167367616
  | 253 => 10230285284
  | 254 => 10295300350
  | 255 => 10360315318
  | 256 => 10424281808
  | 257 => 10490345354
  | 258 => 10553263022
  | 259 => 10617229598
  | 260 => 10683293286
  | 261 => 10750405614
  | 262 => 10818566586
  | 263 => 10883581652
  | 264 => 10949645356
  | 265 => 11015709058
  | 266 => 11081772790
  | 267 => 11147836424
  | 268 => 11214948890
  | 269 => 11281012556
  | 270 => 11344979002
  | 271 => 11411042920
  | 272 => 11480252448
  | 273 => 11545267550
  | 274 => 11614477368
  | 275 => 11681589838
  | 276 => 11750799466
  | 277 => 11818960724
  | 278 => 11890267556
  | 279 => 11957380028
  | 280 => 12024492400
  | 281 => 12091604908
  | 282 => 12158717400
  | 283 => 12226878512
  | 284 => 12296088500
  | 285 => 12367395214
  | 286 => 12435556412
  | 287 => 12503717522
  | 288 => 12571878622
  | 289 => 12642137204
  | 290 => 12712395576
  | 291 => 12782654082
  | 292 => 12852912482
  | 293 => 12921073596
  | 294 => 12990283486
  | 295 => 13060541834
  | 296 => 13130800472
  | 297 => 13202107612
  | 298 => 13273414672
  | 299 => 13344721814
  | 300 => 13417077668
  | 301 => 13488384778
  | 302 => 13559692000
  | 303 => 13632047782
  | 304 => 13703355038
  | 305 => 13775710874
  | 306 => 13848066534
  | 307 => 13918325208
  | 308 => 13990680960
  | 309 => 14061988214
  | 310 => 14134343864
  | 311 => 14205651424
  | 312 => 14279055686
  | 313 => 14351411694
  | 314 => 14423767592
  | 315 => 14497172074
  | 316 => 14569528006
  | 317 => 14642932396
  | 318 => 14715288440
  | 319 => 14789741694
  | 320 => 14865243658
  | 321 => 14940745390
  | 322 => 15014150176
  | 323 => 15090700740
  | 324 => 15165153800
  | 325 => 15238558554
  | 326 => 15314060328
  | 327 => 15388513570
  | 328 => 15462966810
  | 329 => 15537420272
  | 330 => 15613970698
  | 331 => 15688424144
  | 332 => 15762877334
  | 333 => 15838379248
  | 334 => 15913881280
  | 335 => 15989383198
  | 336 => 16065933846
  | 337 => 16142484222
  | 338 => 16216937684
  | 339 => 16291391218
  | 340 => 16368990540
  | 341 => 16446589572
  | 342 => 16522091724
  | 343 => 16598642368
  | 344 => 16675193054
  | 345 => 16751743800
  | 346 => 16831440600
  | 347 => 16911136994
  | 348 => 16987687772
  | 349 => 17066335652
  | 350 => 17141837754
  | 351 => 17218388478
  | 352 => 17295987906
  | 353 => 17375684514
  | 354 => 17453283884
  | 355 => 17530883290
  | 356 => 17608482664
  | 357 => 17686082178
  | 358 => 17764730256
  | 359 => 17844426996
  | 360 => 17923075036
  | 361 => 18002771852
  | 362 => 18081419696
  | 363 => 18159019270
  | 364 => 18238715846
  | 365 => 18318412832
  | 366 => 18399158174
  | 367 => 18478855052
  | 368 => 18559600514
  | 369 => 18640345896
  | 370 => 18720042712
  | 371 => 18799739346
  | 372 => 18879436392
  | 373 => 18960181680
  | 374 => 19039878544
  | 375 => 19120623962
  | 376 => 19202418084
  | 377 => 19283163752
  | 378 => 19366006500
  | 379 => 19446751712
  | 380 => 19526448956
  | 381 => 19609291678
  | 382 => 19691085646
  | 383 => 19770782768
  | 384 => 19853625636
  | 385 => 19936468432
  | 386 => 20018262760
  | 387 => 20102154212
  | 388 => 20186045918
  | 389 => 20269937254
  | 390 => 20351731512
  | 391 => 20433525790
  | 392 => 20516368768
  | 393 => 20602357680
  | 394 => 20686249256
  | 395 => 20770140852
  | 396 => 20852983724
  | 397 => 20935826610
  | 398 => 21017620940
  | 399 => 21100463886
  | 400 => 21184355420
  | _ => 0

private def cut (n : ℕ) := hint n % 1048576
private def rt (n : ℕ) := hint n / 1048576

private def verifyRow (i : ℕ) : Bool :=
  let l := cut i
  let u := cut (i+1)
  let r := rt (i+1)
  let z := scan 13 l (u-l)
  decide (l ≤ u ∧ u-l ≤ 8192 ∧ z.1 = i+1 ∧
    (i < 100 ∨ (r*r < z.2 ∧ z.2 < (r+1)*(r+1))))

private def Rows (l u : ℕ) : Prop := ∀ i, l ≤ i → i < u → verifyRow i = true

private theorem batch {l u : ℕ}
    (h : (List.range (u-l)).all (fun i => verifyRow (l+i)) = true) : Rows l u := by
  intro i hl hu
  have hi := List.all_eq_true.mp h (i-l) (List.mem_range.mpr (by omega))
  rwa [show l + (i-l) = i by omega] at hi

private theorem join {l m u : ℕ} (a : Rows l m) (b : Rows m u) : Rows l u := by
  intro i hl hu
  rcases lt_or_ge i m with hm | hm
  · exact a i hl hm
  · exact b i hm hu

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 8000 in
section
private theorem r0 : Rows 0 5 := batch (by decide +kernel)
private theorem r5 : Rows 5 10 := batch (by decide +kernel)
private theorem r10 : Rows 10 15 := batch (by decide +kernel)
private theorem r15 : Rows 15 20 := batch (by decide +kernel)
private theorem r20 : Rows 20 25 := batch (by decide +kernel)
private theorem r25 : Rows 25 30 := batch (by decide +kernel)
private theorem r30 : Rows 30 35 := batch (by decide +kernel)
private theorem r35 : Rows 35 40 := batch (by decide +kernel)
private theorem r40 : Rows 40 45 := batch (by decide +kernel)
private theorem r45 : Rows 45 50 := batch (by decide +kernel)
private theorem r50 : Rows 50 55 := batch (by decide +kernel)
private theorem r55 : Rows 55 60 := batch (by decide +kernel)
private theorem r60 : Rows 60 65 := batch (by decide +kernel)
private theorem r65 : Rows 65 70 := batch (by decide +kernel)
private theorem r70 : Rows 70 75 := batch (by decide +kernel)
private theorem r75 : Rows 75 80 := batch (by decide +kernel)
private theorem r80 : Rows 80 85 := batch (by decide +kernel)
private theorem r85 : Rows 85 90 := batch (by decide +kernel)
private theorem r90 : Rows 90 95 := batch (by decide +kernel)
private theorem r95 : Rows 95 100 := batch (by decide +kernel)
private theorem r100 : Rows 100 105 := batch (by decide +kernel)
private theorem r105 : Rows 105 110 := batch (by decide +kernel)
private theorem r110 : Rows 110 115 := batch (by decide +kernel)
private theorem r115 : Rows 115 120 := batch (by decide +kernel)
private theorem r120 : Rows 120 125 := batch (by decide +kernel)
private theorem r125 : Rows 125 130 := batch (by decide +kernel)
private theorem r130 : Rows 130 135 := batch (by decide +kernel)
private theorem r135 : Rows 135 140 := batch (by decide +kernel)
private theorem r140 : Rows 140 145 := batch (by decide +kernel)
private theorem r145 : Rows 145 150 := batch (by decide +kernel)
private theorem r150 : Rows 150 155 := batch (by decide +kernel)
private theorem r155 : Rows 155 160 := batch (by decide +kernel)
private theorem r160 : Rows 160 165 := batch (by decide +kernel)
private theorem r165 : Rows 165 170 := batch (by decide +kernel)
private theorem r170 : Rows 170 175 := batch (by decide +kernel)
private theorem r175 : Rows 175 180 := batch (by decide +kernel)
private theorem r180 : Rows 180 185 := batch (by decide +kernel)
private theorem r185 : Rows 185 190 := batch (by decide +kernel)
private theorem r190 : Rows 190 195 := batch (by decide +kernel)
private theorem r195 : Rows 195 200 := batch (by decide +kernel)
private theorem r200 : Rows 200 205 := batch (by decide +kernel)
private theorem r205 : Rows 205 210 := batch (by decide +kernel)
private theorem r210 : Rows 210 215 := batch (by decide +kernel)
private theorem r215 : Rows 215 220 := batch (by decide +kernel)
private theorem r220 : Rows 220 225 := batch (by decide +kernel)
private theorem r225 : Rows 225 230 := batch (by decide +kernel)
private theorem r230 : Rows 230 235 := batch (by decide +kernel)
private theorem r235 : Rows 235 240 := batch (by decide +kernel)
private theorem r240 : Rows 240 245 := batch (by decide +kernel)
private theorem r245 : Rows 245 250 := batch (by decide +kernel)
private theorem r250 : Rows 250 255 := batch (by decide +kernel)
private theorem r255 : Rows 255 260 := batch (by decide +kernel)
private theorem r260 : Rows 260 265 := batch (by decide +kernel)
private theorem r265 : Rows 265 270 := batch (by decide +kernel)
private theorem r270 : Rows 270 275 := batch (by decide +kernel)
private theorem r275 : Rows 275 280 := batch (by decide +kernel)
private theorem r280 : Rows 280 285 := batch (by decide +kernel)
private theorem r285 : Rows 285 290 := batch (by decide +kernel)
private theorem r290 : Rows 290 295 := batch (by decide +kernel)
private theorem r295 : Rows 295 300 := batch (by decide +kernel)
private theorem r300 : Rows 300 305 := batch (by decide +kernel)
private theorem r305 : Rows 305 310 := batch (by decide +kernel)
private theorem r310 : Rows 310 315 := batch (by decide +kernel)
private theorem r315 : Rows 315 320 := batch (by decide +kernel)
private theorem r320 : Rows 320 325 := batch (by decide +kernel)
private theorem r325 : Rows 325 330 := batch (by decide +kernel)
private theorem r330 : Rows 330 335 := batch (by decide +kernel)
private theorem r335 : Rows 335 340 := batch (by decide +kernel)
private theorem r340 : Rows 340 345 := batch (by decide +kernel)
private theorem r345 : Rows 345 350 := batch (by decide +kernel)
private theorem r350 : Rows 350 355 := batch (by decide +kernel)
private theorem r355 : Rows 355 360 := batch (by decide +kernel)
private theorem r360 : Rows 360 365 := batch (by decide +kernel)
private theorem r365 : Rows 365 370 := batch (by decide +kernel)
private theorem r370 : Rows 370 375 := batch (by decide +kernel)
private theorem r375 : Rows 375 380 := batch (by decide +kernel)
private theorem r380 : Rows 380 385 := batch (by decide +kernel)
private theorem r385 : Rows 385 390 := batch (by decide +kernel)
private theorem r390 : Rows 390 395 := batch (by decide +kernel)
private theorem r395 : Rows 395 400 := batch (by decide +kernel)
private theorem checked : Rows 0 400 := (join (join (join (join (join (join r0 r5) (join r10 (join r15 r20))) (join (join r25 r30) (join r35 (join r40 r45)))) (join (join (join r50 r55) (join r60 (join r65 r70))) (join (join r75 r80) (join r85 (join r90 r95))))) (join (join (join (join r100 r105) (join r110 (join r115 r120))) (join (join r125 r130) (join r135 (join r140 r145)))) (join (join (join r150 r155) (join r160 (join r165 r170))) (join (join r175 r180) (join r185 (join r190 r195)))))) (join (join (join (join (join r200 r205) (join r210 (join r215 r220))) (join (join r225 r230) (join r235 (join r240 r245)))) (join (join (join r250 r255) (join r260 (join r265 r270))) (join (join r275 r280) (join r285 (join r290 r295))))) (join (join (join (join r300 r305) (join r310 (join r315 r320))) (join (join r325 r330) (join r335 (join r340 r345)))) (join (join (join r350 r355) (join r360 (join r365 r370))) (join (join r375 r380) (join r385 (join r390 r395)))))))
end

private theorem row_spec (i : ℕ) (hi : i < 400) :
    pc (cut (i+1)) = pc (cut i) + (i+1) ∧
    (100 ≤ i → ∃ r : ℕ, r*r < ps (cut (i+1)) - ps (cut i) ∧
      ps (cut (i+1)) - ps (cut i) < (r+1)*(r+1)) := by
  have hc := checked i (Nat.zero_le i) hi
  simp only [verifyRow, decide_eq_true_eq] at hc
  obtain ⟨le,hw,hcnt,hgap⟩ := hc
  have hu : cut (i+1) ≤ 1048576 := (Nat.mod_lt _ (by decide : 0 < 1048576)).le
  have hx := Nat.add_sub_of_le le
  have hv := scan_spec 13 (cut i) (cut (i+1) - cut i) hw (by rw [hx]; exact hu)
  rw [hx,hcnt] at hv
  refine ⟨hv.1,fun hl => ⟨rt (i+1),?_⟩⟩
  rw [hv.2, Nat.add_sub_cancel_left]
  exact hgap.resolve_left (not_lt.mpr hl)

private theorem row_count (i : ℕ) (hi : i ≤ 400) : pc (cut i) = i*(i+1)/2 := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [(row_spec i hi).1, ih (by omega)]
    rw [show (i+1)*(i+1+1) = i*(i+1)+2*(i+1) by ring]
    omega

private theorem between_squares (n : ℕ) (lo : 100 < n) (hi : n ≤ 400) :
    ∃ r : ℕ, r*r < OeisA7468.a n ∧ OeisA7468.a n < (r+1)*(r+1) := by
  cases n with
  | zero => omega
  | succ i =>
    have h := (row_spec i hi).2 (by omega)
    have hcount := (row_spec i hi).1
    unfold ps at h
    rw [hcount, row_count i (by omega), Finset.sum_range_add, Nat.add_sub_cancel_left] at h
    simpa only [OeisA7468.a, Nat.add_sub_cancel, Nat.mul_comm (i+1) i] using h

end RowSum400

theorem OMA.solution : OMA.R_OeisA7468_conjecture_R1_H2_R1_H1_R1.H1 := by
  intro n lo hi _ h4 _
  obtain ⟨r, hr, hs⟩ := RowSum400.between_squares n lo hi
  let v := OeisA7468.a n / 4
  change v.sqrt^2 < v
  rw [pow_two]
  refine lt_of_le_of_ne (Nat.sqrt_le v) ?_
  intro he
  have eq : OeisA7468.a n = (2*v.sqrt)*(2*v.sqrt) := by
    calc
      OeisA7468.a n = 4*v := (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h4)).symm
      _ = 4*(v.sqrt*v.sqrt) := congrArg (4 * ·) he.symm
      _ = _ := by ring
  rw [eq] at hr hs
  rcases le_or_gt (2*v.sqrt) r with h|h
  · exact hr.not_ge (Nat.mul_le_mul h h)
  · exact hs.not_ge (Nat.mul_le_mul h h)
