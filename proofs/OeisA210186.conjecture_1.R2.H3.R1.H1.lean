import OMAReductions.R_OeisA210186_conjecture_1_R2_H3_R1
import Mathlib

-- Step OeisA210186.conjecture_1.R2.H3.R1.H1
-- Credit: @Falcury
-- Adapted from my proof for differences at proofs/oeis-a214196.R1.H1.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/OeisA238585.conjecture_5.R1.H1.lean (via LTS Wiki)

/-
A210186 through 304 and its strict quadratic bound through 4096.
The minimum is constant on each of the first 36 intervals. At the right endpoint, track primorial
residues, testing for the complementary residue before insertion so
that the indices are distinct. At the left endpoint, rule out each
newly excluded modulus by giving a pair of indices whose primorials
sum to a multiple of that modulus. Each pair takes 20 bits with the
earlier index in the low 10 bits. The kernel checks the pairs and the
17-bit prime table. The empty prefix is excluded throughout.

For larger lengths, minimality is unnecessary for the bound. Two
additional sweeps certify admissible moduli for the whole tail.
-/

namespace OMA.PrimorialSums
open OeisA210186

private def trialPrime (n : ℕ) : Bool :=
  decide (2 ≤ n) && (List.range (n.sqrt + 1)).all (fun d => decide (d < 2 ∨ n % d ≠ 0))

private theorem trialPrime_iff (n : ℕ) : trialPrime n = true ↔ n.Prime := by
  simp only [trialPrime, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range, Nat.prime_def_le_sqrt]
  constructor
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd hs hdvd => ?_⟩
    rcases h d (by omega) with hl | hnd
    · omega
    · exact hnd (Nat.mod_eq_zero_of_dvd hdvd)
  · rintro ⟨hn, h⟩
    refine ⟨hn, fun d hd => or_iff_not_imp_left.mpr (fun hl hmod => ?_)⟩
    exact h d (by omega) (by omega) (Nat.dvd_of_mod_eq_zero hmod)

private def primeBool (r : ℕ) : Bool :=
  if r ≤ 362 then trialPrime r else decide (Nat.gcd r (Nat.factorial 362) = 1)

private theorem primeBool_iff {r : ℕ} (hr : r < 131072) : primeBool r = true ↔ r.Prime := by
  unfold primeBool
  split
  · exact trialPrime_iff r
  · rename_i hbig
    rw [decide_eq_true_eq]
    constructor
    · intro hg
      by_contra hnp
      have hsq := Nat.minFac_sq_le_self (by omega : 0 < r) hnp
      have hm : r.minFac ≤ 362 := by
        by_contra! hl
        have := Nat.mul_le_mul hl hl
        rw [pow_two] at hsq
        omega
      have hfac := Nat.dvd_factorial (Nat.minFac_pos r) hm
      have hdiv := Nat.dvd_gcd (Nat.minFac_dvd r) hfac
      rw [hg] at hdiv
      have := (Nat.minFac_prime (by omega : r ≠ 1)).two_le
      have := Nat.le_of_dvd one_pos hdiv
      omega
    · intro hp
      apply Nat.Coprime.gcd_eq_one
      rw [Nat.Prime.coprime_iff_not_dvd hp, hp.dvd_factorial]
      omega

private def Tp : ℕ := 0x12fee97eb4beca5f4d2f9a97c34bdba5ec52f4a97934bc3a5dfd2ede975d4bada5d452e9297434b9ca5cdd2e66972b4b92a5c552e1e970d4b7ea5bed2dde96e54b69a5b452d9696c14b54a5a9d2d42969d4b47a59952c7a963b4b1aa58c52c5e961f4afca57a52bc695cf4adea56e52b6e95b14ad6a567d2b36958f4ac4a56052aea955f4aaea555d2a9695394a9aa54b52a4e95214a8ba54252a0a94e74a70a530d296a94a54a4fa525d28f6946d4a34a519d28c6944f4a25a5115287e94134a04a500527ee93ef49f2a4f7527ae93c749daa4ecd274e939749caa4dcd26aa9343499ea4ced263e93194988a4c2d260292f34973a4b5d25aa92cb4962a4b0d257e92b94956a4aad254292994946a4a1d2506927d493aa49c524d692574923a4905245e9221490aa480d23f291f348f8a47b523b691d948e4a4705237a91bb48cea4665230a917b48b3a458522a2914f48a2a44f5226691274889a440d21fa90e9486fa4315218290b94857a4275213690954845a421520e6906d4829a413d20869041481da40dd206290254811a405d201a900747fca3fbd1fc28fd547e4a3ee51f6e8fb347d6a3ead1f3e8f9947c6a3e0d1ee28f6947b2a3d651ea68f4b47a2a3cfd1e5a8f23478ea3c551dfe8ef74775a3b9d1db68ed34767a3b1d1d7a8eb14757a3aad1d228e8d473fa39e51cea8e734734a398d1ca28e25470fa38551c028df746faa377d1bb28dd346e5a37151b6a8dad46d3a366d1b228d8546bca35c51abe8d5b46a0a34dd1a528d234686a342d1a028cf34674a338d19ba8cc54658a32b519568ca7464fa3265191e8c894640a31ed18de8c5d4629a311d18768c394613a3075182e8c0b45ffa2ff517ee8be145eda2f6517aa8bbb45d7a2ea517468b9345c8a2d7516ae8b214589a2c3516128b07457aa2bc515ae8ad14566a2b2d158e8ac1455aa2acd15468a85453ca29dd14da8a5f452da293d14928a41451aa288d14328a0b44ffa27ed13ea89ef44eda2745139e89c344dca26cd1336899544c0a258d12ae895144a6a25151272892d4493a248d123689114485a242511fa88f34476a23ad11a688cf4452a224d11228885443da219d10c288514421a20f5106e8821440fa206d1032880343fba1f750f9687c743e2a1eed0f6687a943d0a1e3d0f0a877f43bba1dc50ed6875b43aca1d1d0e6a872f4395a1c7d0e3a8717437aa1bbd0dd286d74368a1b3d0d8a86c3435ba1acd0d4e86a5434ca1a1d0cfa86754331a19350c82863f431ca18bd0c4286174307a18250bfe85fd42fca17ad0bc285db42eaa174d0b9a85b742d4a16950b46858742bda15bd0ada856342aea15450a9e854b4286a142509ee84f14277a138d099a84af4254a12550922848b4241a11dd08ca84614227a111d0882843b4212a108d082684114202a0ffd07da83e941f3a0f7507ae83d541e5a0ee5076283a741c7a0dbd06d2836541aea0d5d06a6835141a6a0d05067e83354199a0cb506528321418da0c2d05fa82f94178a0b7d05aa82cf4163a0af5056a82b14149a0a150502827b4137a0985049e82494122a090d047e82334118a0895043e82154104a081d03be81c740dda06cd035e81a740cea066d0312817f40bea057d02b2815340a1a04ed0262812f408ea0465021a8105407fa03d501ce80e1406da035d019680c9405ea02b5015680a5404aa023d011a80774032a012d008e8041401fa008d0042801d400aa003d001680033ff69ff3cff9a7fc93fe19fed4ff5e7f8d3fc39fde4feda7f633fb09fd6cfe967f433f9e9fce4fe667f313f8c9fc54fe267efb3f7b9fbc4fdd67edf3f699faecfd727ead3f539fa74fd367e913f3e9f9e4fce67e713f359f99cfcc27e553f239f90cfc827e353f179f8acfc527e053f009f7ecfbda7de93eea9f72cfb7e7dbd3edb9f6b4fb3e7d8f3ec69f5dcfaea7d633eac9f54cfa9a7d453e9f9f4ecfa727d333e8e9f46cfa127d033e7b9f3b4f9ca7cdb3e6a9f28cf9267c8b3e409f1ccf8d27c673e249f0dcf8627c1b3e0c9f01cf7fa7bf13df79efacf7d27bd33de39eeccf75e7ba93dd09ee6cf7167b773db89ed7cf6aa7b4f3d9d9ecdcf66a7b2b3d8e9ec64f62e7b013d7c9ebd4f5da7aa53d509ea7cf5367a933d3e9e9a4f4ca7a5f3d2c9e95cf4967a2d3d139e88cf4367a153d089e83cf40a79ff3cfb9e7ccf3b279d53ce79e734f39279b73cd89e6bcf35679a33cc99e644f2e679693cb39e574f2ae794b3c9f9e4e4f25679253c839e404f1f678e53c6e9e364f1a678bf3c569e284f12e78953c459e214f10678793c3b9e1b4f0c278593c299e0f4f06a782b3c129e01ceff277f33bf79dfa4efc277d53be79df14ef7277b33bd69de9cef0277713baf9dd74eeb2774b3ba09dcd4ee5a77213b8e9dc6cee0a77033b789db7cedb676c33b5b9dad4ed3e768b3b429d9ccecde76693b319d954ec7e763d3b199d8b4ec42760f3b019d7ecebea75eb3af29d764eba275bb3adc9d6d4eb4e75a13ace9d65ceb22758b3ac49d5dcead6755f3aa69d4f4ea7675253a8f9d41ce9f674e73a709d374e97274b73a589d2ace94e749b3a469d224e8f6746b3a2e9d104e87e74393a169d06ce82a73f339f39cf94e7be73c939e09cef4e756739f39c99ce34e70a738139bf9cd84e6b67357399e9ccace642730d39819cbf4e5ea72ef39719cb64e5ae72cd39659cb1ce56672a3394d9ca54e51e727f393b9c9c4e4ce725539219c8ece45e7225390c9c85ce422720738fd9c7d4e3de71e138ed9c744e39671c938e19c6b4e32a718738c19c5a4e2c6715f38ae9c564e2a2713338909c454e20a70ff387c9c3b4e1ca70cf38639c30ce17670ab38529c244e11a7087383c9c1d4e0c6705738289c13ce072703338139c07ce032700f37fe9bfdcdfea6ff137f49bf8cdfae6fd337e69bf2cdf7e6fbb37da9bebcdf466f9d37cd9be3cdf0a6f8337be9bde4deca6f6137a99bd34de7a6f2f378f9bc5cde226f0d377d9bbe4dde66ee937719bafcdd7a6e9f374a9ba4cdd126e81373d9b9dcdcea6e45371d9b8ccdc526e17370a9b80cdbee6ddb36e79b734db866dc136db9b6c4db4a6d9936c99b5fcdaf66d7336b09b574da9e6d3f369c9b4c4da566d2736929b43cda1a6cfd367a9b3acd9966cc736599b2bcd9526ca1364d9b25cd9226c8f36419b1f4d8ee6c7336339b194d8be6c5b362c9b154d86a6c3136159b0a4d8326c0535ff9afbcd7c26bdb35df9aef4d73e6b9535c99ae24d70e6b7535af9ad64d6ae6b41359c9acb4d64e6b2335889ac3cd60a6ae735709ab24d5826aa335499aa44d51a6a87353d9a9d4d4d26a6735259a8f4d46e6a2b35039a7dcd3ca69e334ef9a74cd38a69c134dd9a6d4d36669a334cb9a624d306697134b59a594d29e694934a39a50cd25e6929348b9a434d2166901347f9a3bcd1da68e1346b9a344d18a68bd34589a27cd132688734389a1acd0d26863342e9a164d0ae684d34259a114d07e683b341c9a0b4d02e681134049a00ccfca67df33e699f04cf7a67ab33c899e14cf02677933b799d6ccea26745339f99cdcce626727338f99c64ce266703337a99baccdc666d1336699b14cd7266b5334d99a5ccd2a668b3344999f4cce66661332d99934cc8e6641331d998c4cc52661d330399804cbfe65fb32f99978ccb8a65b932d699694cb42659332c799634cafa657132af9955ccaa6654d32a5994fcca72652f329099444ca1664f9327b993c4c9b664c9326399304c95664a3324f9924cc91a6485323a9919cc8ba644f32249910cc872642b321399084c82a6409320199004c7ea63ef31f598fa4c7b263c531e098eccc6fe637d31bb98dc4c6da636731af98d3cc6866341319798c74c62e630d318298bfcc5f662e9316e98b6cc5ae62d5315698a94c53e629b314a98a34c5066265312f9894cc4a2624b3120988ecc44e6221310e9885cc41261ff30f898784c39a61c930e3986d4c33a619330c89862cc30e617930b79856cc2ae615530a5984e4c25a611b30899843cc21260f530749837cc1b260cd305f982ecc15a609d3042981e4c0e6606b30329817cc0a6603730179808cc0225ffb2ff397f8cbfaa5fcf2fe297ef4bf665fa12fcc97e54bef65f772fb297d8cbeba5f572fa397cecbe6a5f332f9397c44be125efd2f6c97aecbd6e5eaf2f5297a7cbd165e852f3a979ccbcd25e572f2497914bc725e312f16978acbc4e5e212f0d9784cbc1a5e072efe977c4bbd65ddd2eeb9774cbb8e5dc12edc976b4bb525da32eca975e4bada5d672eb29756cbaaa5d4f2ea397504ba7a5d312e8c9745cba265d0b2e82973e4b9da5cdd2e6b97344b9925cc32e5f972f4b94e5c892e43971f4b8ee5c752e3797144b89a5c4b2e23970e4b8665c2f2e1497074b81e5c0b2e0497014b7fa5bf32df896facb7aa5bc92dd896e8cb72e5b872dbc96d9cb6965b492d9e96cacb64a5b1f2d8c96c3cb6025afd2d7d96bbcb5ca5ad32d5d96aa4b5465aa12d4e96a54b50a5a7f2d3b9699cb4b65a4d2d1d968bcb4525a1f2d0b9684cb4225a0d2d00967fcb3ea59f32cf6967a4b3c659db2ce8966f4b36659b12ccf96664b312597b2cba96574b2ae594d2ca596514b242591b2c8b9640cb1fe58f92c789637cb1aa58d32c6396304b17a58b52c55962a4b14658972c46961ecb0e6586f2c3696174b0b658552c16960acb04e58152c0796034b00657ef2bf295f4cafa257c52bda95ebcaf5257a12bc495df4aeee576d2bb095d7cae9a57472b9195c7cae26570b2b8395c14ae0256ff2b7995b9cadaa56b12b5695a6cad1e568d2b4495a0cacea56712b359597cacba564d2b25958fcac7256332b179588cac2e56152b079582cabfa55f32af69579cabb255c92adb956c4ab5255972ac2955e4aade55672ab19556caaa2554f2a9e954e4aa5655272a8d95434aa0e54fd2a7b953aca9d254df2a6895314a96654a92a4e95244a91e54712a36951aca8c2545f2a2a9514ca89254412a1d950dca86a54192a0995044a81a53ff29fd94fd4a7e653ef29f494f6ca77253ab29cf94e64a72a538f29c394e0ca702536329ae94d2ca68e534529a094c8ca63a5315297f94baca5ca52db296494b1ca58652bb295894aaca54a529d294b94a4ca5025273293694984a496524529219489ca43e521b290c94854a426520928fb947d4a3c651df28e99472ca38251b928d39468ca342519728c794624a2f2517128a49451ca26a512528919445ca222510d28859441ca1f650ef28769438ca1aa50c9285b94284a13e50932841941dca0e25053282394114a07e5035281494074a036500327ff93ff49fb64fd927e793eec9f6e4faf27d493e949f224f8727c293e049ef64f7527b693d9c9ec64f49279f93cb49e4a4f19278493c1c9df64ee9276b93b449d9a4ec1275a93acc9d5e4ea1274d93a549d224e8b2742939e49cce4e5f27299393c9c7a4e37271a938ac9c3a4e19270b9382c9c0a4dfb26fc937b49bc24dd726e7937249b664db126cd936549b1a4d8326c0935ac9aca4d5926a8935049a664d2f26949349c9a364d0f2682933f499e64cf1267393384999a4c9926499323498fe4c7926399319c98c24c57262a9312c98664c2d26109306c982a4c0f26069301c98024bf725f892fa497ca4be325ef92f7497b24bcb25df92eec976a4bb325d692e1496ee4b6d25b292d6496924b43259d92cc4964a4b1f258992c3496164b07257792bb495b64ad5256292b0c95624a8f254492a1c95024a7d25359297494ae4a452520928e494464a1d25079280c93ce49e524f09277c93a649b524d59265c92e6496d24b49258c92aa4945249e924dc9256491f248c92434920648f7247792394919a48b924509226c912e48792436921ac90b64859242a9211c907a4831240e920649026480b2403920048ff647ed23f091f748f9647c323df91ec48f4a479923c491e1c8f06477d23b891dbc8eba475123a691d2c8e724735239791ca48e464717238791c148df246e5236f91b548da646cf236491b1c8d6246a9234e91a348d164681233f919ec8cf2465d23229190c8c7a463923199189c8c4a461323049180c8c0245f722fa917bc8bc645d922e3916ec8b5e45ad22d19163c8afe457d22bb915848aaa455322a4915048a62452b2289914448a0a44fb227c9136c89ae44c9225f912f4895a44ab225291284891e448322379119488b2445322289112c888a443f221d910a48846441722059102487f243f121f690fac87ce43e121e790f1c877a43b521d790ea4874a439321c690e2c86d2435721a790ce4866e4333219390c94863e430f218390bc485c642dd216990b2c858a42b5214e90a5c85224289214290a0c84fa427321309096c84aa42532121908bc84524223210f90864840e420520fc907cc83de41e720e5906fc837a41b720d59064c82f6417720b59059482b2413f209d904d482664121208a9044482164109207c903dc81d640df206d902f4816e40b120549028c8122408720369019c80c2405d20229010c807e40312015900948042401b1ffe8ffc47fd63fe91fee8ff4c7f9a3fbf1fd68fe447f163f7d1fbc8fd9c7eca3f5f1fac8fd047e7a3f3b1f9b8fc347e163eff1f778fb9c7dc23edb1f6b8fb247d8a3ec31f5f8faf47d723ea11f438fa047cee3e651f318f95c7c823e331f178f8a47c463e1d1f088f83c7c123e051ef98f73c7b923dc11edd8f6d47b5e3dab1ece8f65c7b223d851ebd8f5e47aea3d731eb78f50c7a7e3d371e998f4b47a423d1f1e8d8f4647a1a3d031e7b8f3c479be3cdd1e688f31c797e3cb51e538f25c79123c851e388f1ac78ca3c5b1e298f13c78863c351e148f07c782e3c111e068f00477fe3bf51df18ef8477ae3bd11de58ef0c77723bb71dd68ee9c774a3b9f1dcd8ee2477023b7b1db88ed7c76b23b531da28ece4765a3b231d908ec6c76223b031d7e8ebcc75d63ae51d708eb54759a3ab71d548ea94750e3a791d368e99c74c63a5b1d288e92c74623a2b1d138e87c742a3a131d018e7ec73de39eb1cf28e774739a39bf1cdd8e6cc735e39a71cd08e66c732a39911cc58e60c72fa39791cb58e56c729a39411c9e8e4bc725239251c918e474720238ff1c718e38471ba38d71c6a8e33c719238c51c5b8e29c7132388f1c3e8e1c470de38651c2f8e15c70a6384b1c238e104706a38331c108e02c700a37f71bf98dfc46fbe37d51be48deac6f5237a31bc68ddfc6eea37611bae8dd3c6e9237451b9f8dc6c6e0e37031b808dbdc6dd236e31b688db346d7636b91b578dab46d1e368b1b368d9ac6cc236591b298d93c6c9a363b1b1b8d8d46c6236231b088d81c6c0a35ef1af38d7746baa35c31adf8d6f46b6e35a11acd8d6646b1e358d1ac08d5f46af635771ab88d5bc6aca35511aa08d4ec6a66352d1a8e8d45c6a1234ff1a788d38469a634c91a5d8d2bc694a349d1a4b8d244691634811a368d1a468c634571a2a8d114686e341b1a0c8d04c681e340119fe8cfc467d633d319e58cf04677233ad19d18ce846706337f19bc8cdcc66d6336719af8cd6c668e3341199a8ccbc6656332519838cbe465e632ed19748cb44659e32cb19648cadc656632ad19538ca7c6532328d193d8c9dc64ea326f19358c98c64ba3259191a8c8a4643a3217190a8c82463fe31f718f68c76c63aa31c718e18c6c46352319f18cc8c64462fe317318b68c59c62c2315d18a58c5146286313918968c49c6242311918848c40c61fa30fb18778c39461be30d718688c32c618e30bf185c8c2a46146309518488c21460fa307918388c19c60b63059182a8c0ec606e302918118c03460022ff917fa8bfb45fce2fdd17ed8bf445f9e2fc317d98beac5f4a2f8317c08bdf45eea2f6f17ab8bd445e9a2f4b17a28bd045e522f2717888bc2c5e122f0517758bb9c5da62ecd17618bb045d6e2eb117528ba8c5d3a2e9717498ba145cfe2e7917378b96c5cae2e3f171c8b8dc5c662e2d17128b87c5c322e0d17038b80c5c022ddf16e98b71c5b8a2db516d98b6a45b422d9d16c48b5c45aca2d6116a68b5245a862d3b168f8b4745a0e2cff16778b3a459c62ce1166d8b33c59962cb716598b2b4593e2c9316438b20458ee2c69162c8b15c58822c39161a8b0bc58462c1716078b02457fa2bf915f98afac57ce2bcd15de8aea4574a2ba315cc8ae5c571a2b7b15b78adb456d22b5515a78ad2c567e2b3d15998acc4564e2b13157d8abc455d62ae3156e8ab34558a2abb155c8aa74552e2a8b15448aa0c54e62a6d15358a99454be2a5515278a8bc544a2a1d15098a80453e629ed14f48a78c53ae29d514e18a6fc535629a714d08a66c531e298714c18a5d452de296914b28a574528e293f14918a4845222290514818a3dc51da28df146d8a36451aa28c1145e8a2ec513e289714408a1d450ce2861142e8a16c50a22849141f8a0f450622821140f8a06c5026280d14038a00c4fde27e313e889f144f8227b913d989ebc4f4e279d13cd89e544efe277713b989db44ed6275f13aa89d4c4e9a2737139a89c644e2e26f5137789b744daa26cb136489b0c4d6626ad134f89a6c4d1e26831340899ec4cde26691332899644ca6264b131f898ec4c6a26291313898544c1e260b1302897e44bee25e112ec8973c4b9a25bd12d8896ac4b3e259d12cb8964c4b1a258112b98953c4a962543129e894c44a4e251912898941c4a0224fb127b893d449be24dd126c8935c499a24cb1262892ec496a24af12508926c490a247f123e891e448d62467122f8913448862441121e890a44832241712058901447f223f311f788f8c47ba23d511e488f14477e23b111d688e9c472a238f11c188dac46c6235911a988d44468a2335119988cbc46522327118588c24460622f7117688b9445c222db115e88adc4546229f114e88a44450e2285113f889d444e6226711318893c449622391118888ac444a2221110d8883c4412220310fd887d443e221e910f28877443ae21c710e0886d4436621af10d08865c432a218510be885cc42be215b10ac8853c42922141109a8844c421a20ff107d883bc41da20e7107188314418620b91058882ac41422089103e881dc40d2206510318817c40a2204d1023880cc405a2029101388074403620110fff87fcc3fd61fe70ff087f4c3f761fb50fd787e943f3a1f990fcb87e443f0a1f7b0fba87d9c3ea21f4b0fa487ce43e361f0f0f8687c043dfa1ef70f7787b8c3dba1ecb0f6387b143d821ebb0f5687a843d2a1e8f0f44879c43cda1e4f0f26879243c7a1e2f0f15878943c2e1e130f058781c3c021df90efa877843bb61dd70ee2876dc3b661da70ed28767c3b321d950ec48761c3afa1d7b0eba875c43ad21d630eae8754c3a961d410e9f874e43a6a1d230e908746c3a121cf90e798738439921cb70e5a8729439461c990e468722c39021c730e2a8713c38961c450e1e870cc385a1c2b0e138706438261c090dfb86fbc37b21bd70de886f14377e1ba70dce86e4437061b7f0db986dac36ca1b590daa86d3c368e1b410d9d86cdc36621b2f0d9286c8c360a1aff0d7d86bcc35c61ad70d6a86b3c35921ab90d5886ab435561aa70d4986a24350e1a7d0d3d869ac34d21a510d26868fc346a1a2f0d168688c34421a170d0886814340619fd0cf68676c339e19c70cda866c4335619a90cd186664332e19930cc0865e432b619510ca486514326619310c8d8645431fa18f50c758639431be18d90c6b86344318e18c10c5c862cc315a18a70c4e8626c311e18850c3f861f430ee18710c3386154309a18490c21860ec306e18350c0e8604c300e17ff0bfa85fcc2fd217e10bea85f2c2f9217bf0bdc85ecc2f4a179f0bcd85e542f1a177b0bbb85d8c2eba17410b9985c9c2e46170f0b8485be42dee16ed0b7585b942dc216db0b6c85b4c2d9e16c30b5e85ad42d5e16a90b4f85a5c2d2616750b37859b42cd216550b27859142c7a16390b19858942c3616190b0a8584c2c1e16090b03857dc2bae15cd0ae2857042b7615b50acd8565c2b22158f0ac1855fc2afa156b0ab3855942abe15490aa1855042a7a15370a95854a42a4a151f0a8b854442a1615050a738538c29aa14cb0a5e852dc296214a10a4f85264291a14750a38851bc28d614590a2685114287614330a1785084283613ff09fc84fcc27da13eb09ef84f6427aa13c309dd84ebc273e139d09c984e442716138709c084dec26da136909b384d7426ae134f09a484d1426861337099684c9c2632130d098384bf425be12d1096684b04257e12b9095a84acc255e12970947849f424f2127309388497c24a612470920848dc2462122b09148488c243e121d0906847ec23ea11ef08f38475c23a211c508e1846ac234e11a508d08466c231a118308c0845bc22d2116308af84564228e1145089c844b4224e111508858441421fa10f308788439c219210c1085d842c4215e10a50851842742126109108438421420f610790839841a420a2103f081e840e42056102508108407c201e100307fe83fec1fde0fe907ec83f4c1fa20fbb07da83ecc1f5a0fa707d183e841f2a0f7f07b583d9c1eb60f5907a983d3c1e9a0f4707a183cc41e520f25078b83c341e160f07077c83bbc1dda0edb076a83b441d860eb9075b83ac41d360e95074783a1c1cfa0e750738839ac1cba0e59072b8392c1c760e3507178389c1c420e1d070b838241bfe0dfd06f98379c1bca0ddb06ea8374c1b9a0dc906e3836f41b6e0dab06d1836341b160d8706c2836041af20d6906aa8353c1a7e0d3d0696834ac1a420d1f06898343c1a060d01067d833dc19e20ceb06728338c198e0cbb065c832d419660c9d064a8324419120c83063b831cc18da0c61062f8316c18820c3106178309418220c0b060382fec17ea0be905f082f74179e0bcb05e182ee4176e0b9b05cc82e4c171a0b8905bd82dbc16ca0b5d05ab82d44168e0b3f059682ca416460b1b058a82c4416060af3057882bb415ce0ae5056c82b3c15820abd055a82aac15520a9f054c82a5c15260a8b054282a0414fe0a7b053a829bc14ce0a6305308295c14920a3d051c828c414420a1f0509827f413ee09f504f7827ac13c609d904e3826b4135209a304cd8263c1312098504bb825c412d6095f04ac82554129e094d04a48250c126a092f0495824941246091d04838241411f208f50477823a411c208dd046d8232c118608bf045e822b4114a089f044d8220c10e20869042f8217410b20853042882104107e083304148209c10460821040a8203c100a07f703f681fac0fc207db03e981f3c0f9a07c903e181eec0f6a079f03ce81e340f16077903b981db40ec2075703aa81d440e9e074b03a281cdc0e4e071f038981c240dfa06fb037b81bc40dbe06d9036981b340d8a06bb035c81ab40d4606a1034e81a140d06067f033c819940cb606550329819340c9206470320818f40c5e062b03118187c0c2e061103068181c0bf605f302f38176c0baa05d102e78172c0b9205bf02d9816b40b5605a702cf816640b2a059302c7816040aee056502ae8155c0aa2052f02948149c0a360517028a814440a1605090281813fc09fa04eb027081354099e04cd026381304097a04b102548128c093a049302458120408fe046902318117408aa044f0224811140886043f02168109c084a041b020c8103c0812040701fe80fec07ea03f101f280f7c07ae03d101e580f1c077203b301d680ea40742039701c780e2c06ee037301b880db406be035b01ac80d54068e033d019d80cdc066a032b019480c7406260305018080be405ea02ef017380b8c05ba02d7016780b14057a02b3015580a9405420295014980a34050e02830140809dc04d6026901328097c04b2025701288092c0482023b011c808cc045a0223010e8082c041201fd00fb807cc03d601e700ef8074c039e01cd00e480704037601b700d8806bc034a01a300cc80644031a018500bf805ec02ea016f00b38058402ba015b00a88052c027a0139009b804cc024a011b008c80454021e010d00838040401f600f10077803a401ca00e3006f8034c018e00c50060802fc016a00b300568029c0146009d004b80254011600890041801fc00e2006d00358019c00ca0061002c8014c009e004900238010c007a003b001a800bc0056002900128007c003a0017000980044001a000b00038001400060002

private def T (i : ℕ) : ℕ := (Tp >>> (17 * i)) % 131072

private def scan : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, c, e => decide (c = e)
  | f + 1, n, c, e =>
    if primeBool n then decide (T c = n) && scan f (n + 1) (c + 1) e
    else scan f (n + 1) c e

private def Pref (n : ℕ) : Prop := ∀ m < n, m.Prime → T (Nat.count Nat.Prime m) = m

private theorem scan_sound : ∀ (f n c e : ℕ), Pref n → Nat.count Nat.Prime n = c →
    n + f ≤ 131072 → scan f n c e = true → Pref (n + f) ∧ Nat.count Nat.Prime (n + f) = e
  | 0, n, c, e, hp, hc, _, h => by
    simp only [scan, decide_eq_true_eq] at h
    exact ⟨hp, by simpa using hc.trans h⟩
  | f + 1, n, c, e, hp, hc, hb, h => by
    have hn : n < 131072 := by omega
    unfold scan at h
    split at h
    · rename_i hpb
      have hpr := (primeBool_iff hn).mp hpb
      rw [Bool.and_eq_true, decide_eq_true_eq] at h
      have hc' : Nat.count Nat.Prime (n + 1) = c + 1 := by
        rw [Nat.count_succ, if_pos hpr, hc]
      have hp' : Pref (n + 1) := by
        intro m hm hmp
        by_cases hmn : m < n
        · exact hp m hmn hmp
        · have : m = n := by omega
          subst this
          rw [hc]; exact h.1
      have := scan_sound f (n + 1) (c + 1) e hp' hc' (by omega) h.2
      rw [show n + (f + 1) = n + 1 + f by omega]
      exact this
    · rename_i hpb
      have hnp : ¬ n.Prime := fun hpr => hpb ((primeBool_iff hn).mpr hpr)
      have hc' : Nat.count Nat.Prime (n + 1) = c := by
        rw [Nat.count_succ, if_neg hnp, hc, add_zero]
      have hp' : Pref (n + 1) := by
        intro m hm hmp
        by_cases hmn : m < n
        · exact hp m hmn hmp
        · have : m = n := by omega
          subst this
          exact absurd hmp hnp
      have := scan_sound f (n + 1) c e hp' hc' (by omega) h
      rw [show n + (f + 1) = n + 1 + f by omega]
      exact this

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk0 : scan 2048 0 0 309 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk1 : scan 2048 2048 309 564 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk2 : scan 2048 4096 564 801 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk3 : scan 2048 6144 801 1028 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk4 : scan 2048 8192 1028 1254 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk5 : scan 2048 10240 1254 1469 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk6 : scan 2048 12288 1469 1681 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk7 : scan 2048 14336 1681 1900 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk8 : scan 2048 16384 1900 2110 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk9 : scan 2048 18432 2110 2312 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk10 : scan 2048 20480 2312 2517 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk11 : scan 2048 22528 2517 2725 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk12 : scan 2048 24576 2725 2918 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk13 : scan 2048 26624 2918 3124 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk14 : scan 2048 28672 3124 3314 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk15 : scan 2048 30720 3314 3512 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk16 : scan 2048 32768 3512 3716 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk17 : scan 2048 34816 3716 3908 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem blk18 : scan 2048 36864 3908 4098 = true := by decide +kernel

private theorem pref0 : Pref 0 := fun m hm => absurd hm (Nat.not_lt_zero m)

private theorem prefAll : Pref 38912 ∧ Nat.count Nat.Prime 38912 = 4098 := by
  have s0 : Pref 0 ∧ Nat.count Nat.Prime 0 = 0 := ⟨pref0, Nat.count_zero _⟩
  have s1 := scan_sound 2048 0 0 309 s0.1 s0.2 (by norm_num) blk0
  have s2 := scan_sound 2048 2048 309 564 s1.1 s1.2 (by norm_num) blk1
  have s3 := scan_sound 2048 4096 564 801 s2.1 s2.2 (by norm_num) blk2
  have s4 := scan_sound 2048 6144 801 1028 s3.1 s3.2 (by norm_num) blk3
  have s5 := scan_sound 2048 8192 1028 1254 s4.1 s4.2 (by norm_num) blk4
  have s6 := scan_sound 2048 10240 1254 1469 s5.1 s5.2 (by norm_num) blk5
  have s7 := scan_sound 2048 12288 1469 1681 s6.1 s6.2 (by norm_num) blk6
  have s8 := scan_sound 2048 14336 1681 1900 s7.1 s7.2 (by norm_num) blk7
  have s9 := scan_sound 2048 16384 1900 2110 s8.1 s8.2 (by norm_num) blk8
  have s10 := scan_sound 2048 18432 2110 2312 s9.1 s9.2 (by norm_num) blk9
  have s11 := scan_sound 2048 20480 2312 2517 s10.1 s10.2 (by norm_num) blk10
  have s12 := scan_sound 2048 22528 2517 2725 s11.1 s11.2 (by norm_num) blk11
  have s13 := scan_sound 2048 24576 2725 2918 s12.1 s12.2 (by norm_num) blk12
  have s14 := scan_sound 2048 26624 2918 3124 s13.1 s13.2 (by norm_num) blk13
  have s15 := scan_sound 2048 28672 3124 3314 s14.1 s14.2 (by norm_num) blk14
  have s16 := scan_sound 2048 30720 3314 3512 s15.1 s15.2 (by norm_num) blk15
  have s17 := scan_sound 2048 32768 3512 3716 s16.1 s16.2 (by norm_num) blk16
  have s18 := scan_sound 2048 34816 3716 3908 s17.1 s17.2 (by norm_num) blk17
  have s19 := scan_sound 2048 36864 3908 4098 s18.1 s18.2 (by norm_num) blk18
  exact s19

private theorem nth_eq {i : ℕ} (hi : i < 4098) : Nat.nth Nat.Prime i = T i := by
  have hcount : i < Nat.count Nat.Prime 38912 := by rw [prefAll.2]; omega
  have hlt := Nat.nth_lt_of_lt_count hcount
  have hpr := Nat.prime_nth_prime i
  have hc := Nat.count_nth_of_infinite Nat.infinite_setOfPred_prime i
  have := prefAll.1 _ hlt hpr
  rw [hc] at this
  exact this.symm

private def Avoids (n m : ℕ) : Prop :=
  ∀ i j : ℕ, 1 ≤ i → i < j → j ≤ n → ¬ m ∣ Nat.kthPrimorial i + Nat.kthPrimorial j

private theorem complementary {q a b : ℕ} (hq : 0 < q) (h : q ∣ a+b) :
    a % q = (q - b % q) % q := by
  have he : q - b % q + b % q ≡ 0 [MOD q] := by
    rw [Nat.sub_add_cancel (Nat.mod_lt b hq).le]
    exact Nat.modEq_zero_iff_dvd.mpr (dvd_refl q)
  exact (Nat.mod_modEq b q).symm.add_right_cancel ((Nat.modEq_zero_iff_dvd.mpr h).trans he.symm)

/-- Bit y records an earlier nonempty prefix with residue y. -/
private def sweep (q : ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0, _, _, _ => true
  | f + 1, i, x, seen =>
    let y := x * T i % q
    (!seen.testBit ((q-y)%q)) && sweep q f (i+1) y (seen ||| (1 <<< y))

private theorem sweep_sound (q : ℕ) (hq : 0 < q) : ∀ (f i x seen : ℕ),
    i + f ≤ 4098 → x = Nat.kthPrimorial i % q →
    (∀ k, 1 ≤ k → k ≤ i → seen.testBit (Nat.kthPrimorial k % q) = true) →
    sweep q f i x seen = true →
    ∀ j, i < j → j ≤ i + f → ∀ k, 1 ≤ k → k < j → ¬ q ∣ Nat.kthPrimorial k + Nat.kthPrimorial j
  | 0, i, _, _, _, _, _, _, j, hj, hj', _, _, _ => by omega
  | f + 1, i, x, seen, hb, hx, hs, h, j, hj, hj', k, hk, hkj => by
    have hy : x * T i % q = Nat.kthPrimorial (i+1) % q := by
      rw [hx, ← nth_eq (by omega : i < 4098), Nat.mod_mul_mod]
      unfold Nat.kthPrimorial
      rw [Finset.prod_range_succ]
    simp only [sweep, hy, Bool.and_eq_true] at h
    by_cases he : j = i + 1
    · subst j
      intro eq
      have hh := hs k hk (by omega)
      rw [complementary hq eq] at hh
      have hf := h.1
      rw [hh] at hf
      contradiction
    · refine sweep_sound q hq f (i+1) _ _ (by omega) rfl ?_ h.2 j (by omega) (by omega) k hk hkj
      intro a ha hai
      rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow]
      by_cases hal : a ≤ i
      · simp [hs a ha hal]
      · have : a = i + 1 := by omega
        simp [this]

private def P : ℕ → ℕ
  | 0 => 1
  | i + 1 => P i * T i

private def collisions (l a b data : ℕ) : Bool :=
  (List.range (b-a)).all fun d =>
    let z := data >>> (20*d)
    let i := z % 1024
    let j := (z >>> 10) % 1024
    decide (1 ≤ i ∧ i < j ∧ j ≤ l ∧ (P i + P j) % (a+d) = 0)

private theorem P_eq {i : ℕ} (h : i ≤ 4098) : P i = Nat.kthPrimorial i := by
  induction i with
  | zero => simp [P, Nat.kthPrimorial]
  | succ i ih =>
    rw [P, ih (by omega), ← nth_eq (by omega : i < 4098)]
    unfold Nat.kthPrimorial
    rw [Finset.prod_range_succ]

private def Lower (l q : ℕ) : Prop :=
  ∀ m, 1 < m → Avoids l m → q ≤ m

private theorem Lower.mono {l r q : ℕ} (h : Lower l q) (hl : l ≤ r) : Lower r q := by
  intro m hm hd
  exact h m hm (fun i j hi hij hj => hd i j hi hij (hj.trans hl))

private theorem raise {l a b data : ℕ} (h : Lower l a) (hl : l ≤ 4098)
    (hc : collisions l a b data = true) : Lower l b := by
  intro m hm hd
  have ha := h m hm hd
  by_contra! hmb
  simp only [collisions, List.all_eq_true, List.mem_range, decide_eq_true_eq] at hc
  have hm' := hc (m-a) (by omega)
  rw [Nat.add_sub_of_le ha] at hm'
  obtain ⟨hi, hij, hj, he⟩ := hm'
  rw [P_eq (hij.le.trans (hj.trans hl)), P_eq (hj.trans hl)] at he
  exact hd _ _ hi hij hj (Nat.dvd_of_mod_eq_zero he)

private def window (l r q : ℕ) : Bool :=
  decide (q < 131072) && primeBool q &&
    ((List.range (r + 1 - l)).all fun d =>
      decide (1 < l+d → q < (l+d)^2)) &&
    sweep q r 0 (1 % q) 0

private def Good (n : ℕ) : Prop :=
  ∃ q : ℕ, q.Prime ∧ (1 < n → q < n^2) ∧ IsLeast {k : ℕ | 1 < k ∧ Avoids n k} q

private theorem cover {l r q n : ℕ} (h : window l r q = true) (hr : r ≤ 4098)
    (hb : Lower l q) (hl : l ≤ n) (hu : n ≤ r) : Good n := by
  simp only [window, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at h
  obtain ⟨⟨⟨hq, hp⟩, hw⟩, hs⟩ := h
  have hn := hw (n-l) (by omega)
  rw [Nat.add_sub_of_le hl] at hn
  have hpr := (primeBool_iff hq).mp hp
  refine ⟨q, hpr, hn, ⟨⟨hpr.one_lt, ?_⟩, fun m hm => hb.mono hl m hm.1 hm.2⟩⟩
  intro i j hi hij hj
  exact sweep_sound q hpr.pos r 0 _ _ (by omega) (by simp [Nat.kthPrimorial]) (by intros; omega)
    hs j (by omega) (by omega) i hi hij

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w0 : window 1 1 2 = true := by decide +kernel

private theorem low0 : Lower 1 2 := fun _ h _ => h

private theorem upto0 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 1) : Good n :=
  cover w0 (by decide) low0 hl hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w1 : window 2 2 3 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2 : collisions 2 2 3 0x00801 = true := by decide +kernel

private theorem low1 : Lower 2 3 :=
  raise (low0.mono (by decide : 1 ≤ 2)) (by decide) gap2

private theorem upto1 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 2) : Good n := by
  by_cases h : n < 2
  · exact upto0 n hl (by omega)
  · exact cover w1 (by decide) low1 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w2 : window 3 3 5 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap3 : collisions 3 3 5 0x0080100c02 = true := by decide +kernel

private theorem low2 : Lower 3 5 :=
  raise (low1.mono (by decide : 2 ≤ 3)) (by decide) gap3

private theorem upto2 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 3) : Good n := by
  by_cases h : n < 3
  · exact upto1 n hl (by omega)
  · exact cover w2 (by decide) low2 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w3 : window 4 4 7 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap5 : collisions 4 5 7 0x00c0201003 = true := by decide +kernel

private theorem low3 : Lower 4 7 :=
  raise (low2.mono (by decide : 3 ≤ 4)) (by decide) gap5

private theorem upto3 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 4) : Good n := by
  by_cases h : n < 4
  · exact upto2 n hl (by omega)
  · exact cover w3 (by decide) low3 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w4 : window 5 5 11 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap7 : collisions 5 7 11 0x0100300c020080101404 = true := by decide +kernel

private theorem low4 : Lower 5 11 :=
  raise (low3.mono (by decide : 4 ≤ 5)) (by decide) gap7

private theorem upto4 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 5) : Good n := by
  by_cases h : n < 5
  · exact upto3 n hl (by omega)
  · exact cover w4 (by decide) low4 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w5 : window 6 6 19 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap11 : collisions 6 11 19 0x00c020140100c0101003014040140300c0201805 = true := by decide +kernel

private theorem low5 : Lower 6 19 :=
  raise (low4.mono (by decide : 5 ≤ 6)) (by decide) gap11

private theorem upto5 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 6) : Good n := by
  by_cases h : n < 6
  · exact upto4 n hl (by omega)
  · exact cover w5 (by decide) low5 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w6 : window 7 9 23 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap19 : collisions 7 19 23 0x01805014040100301c04 = true := by decide +kernel

private theorem low6 : Lower 7 23 :=
  raise (low5.mono (by decide : 6 ≤ 7)) (by decide) gap19

private theorem upto6 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 9) : Good n := by
  by_cases h : n < 7
  · exact upto5 n hl (by omega)
  · exact cover w6 (by decide) low6 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w7 : window 10 10 47 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap23 : collisions 10 23 47 0x028090140401805024050140402802010030140301c0401c0500c0201404014010180500c01020040100301c02014040100201403020070100302809 = true := by decide +kernel

private theorem low7 : Lower 10 47 :=
  raise (low6.mono (by decide : 7 ≤ 10)) (by decide) gap23

private theorem upto7 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 10) : Good n := by
  by_cases h : n < 10
  · exact upto6 n hl (by omega)
  · exact cover w7 (by decide) low7 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w8 : window 11 11 59 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap47 : collisions 11 47 59 0x01c0201c0401404018050100201001014030200702007018050100302c05 = true := by decide +kernel

private theorem low8 : Lower 11 59 :=
  raise (low7.mono (by decide : 10 ≤ 11)) (by decide) gap47

private theorem upto8 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 11) : Good n := by
  by_cases h : n < 11
  · exact upto7 n hl (by omega)
  · exact cover w8 (by decide) low8 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w9 : window 12 12 61 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap59 : collisions 12 59 61 0x0100303002 = true := by decide +kernel

private theorem low9 : Lower 12 61 :=
  raise (low8.mono (by decide : 11 ≤ 12)) (by decide) gap59

private theorem upto9 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 12) : Good n := by
  by_cases h : n < 12
  · exact upto8 n hl (by omega)
  · exact cover w9 (by decide) low9 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w10 : window 13 15 71 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap61 : collisions 13 61 71 0x01404028090140101c03018050140301c04014040200403407 = true := by decide +kernel

private theorem low10 : Lower 13 71 :=
  raise (low9.mono (by decide : 12 ≤ 13)) (by decide) gap61

private theorem upto10 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 15) : Good n := by
  by_cases h : n < 13
  · exact upto9 n hl (by omega)
  · exact cover w10 (by decide) low10 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w11 : window 16 21 101 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap71 : collisions 16 71 101 0x0200701c0601805034030180401c0402c05020040280901c0601404034060200701c020240502007014040300202802020060100303801014030180501c040200701c0502407010020400c = true := by decide +kernel

private theorem low11 : Lower 16 101 :=
  raise (low10.mono (by decide : 13 ≤ 16)) (by decide) gap71

private theorem upto11 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 21) : Good n := by
  by_cases h : n < 16
  · exact upto10 n hl (by omega)
  · exact cover w11 (by decide) low11 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w12 : window 22 30 113 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap101 : collisions 22 101 113 0x0180401c05018050200101002030080100101404020070400a0200705812 = true := by decide +kernel

private theorem low12 : Lower 22 113 :=
  raise (low11.mono (by decide : 16 ≤ 22)) (by decide) gap101

private theorem upto12 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 30) : Good n := by
  by_cases h : n < 22
  · exact upto11 n hl (by omega)
  · exact cover w12 (by decide) low12 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w13 : window 31 48 223 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap113 : collisions 31 113 223 0x01c0502007018050240702001020040100202405030080400c0100102c08014040240802408028090400a0300a0200702c0a0581201c030200702c0401c0605c110180501403034030140201c040500301c040180402c05020070200401c0502c0a0340701c06040030140405c100340603002020050200701c020540302405024080200702c06014040180303002018050280201c02020060280901804024030380103c050140302004018050240801c040380b020070200401c05018050240702c0a0180401c060400c02c050140402c060280907014014010180401c0301c040180505002014030240501c0401c03014040200502004028020340702c060100302007030020140301c020280901c0407c1e = true := by decide +kernel

private theorem low13 : Lower 31 223 :=
  raise (low12.mono (by decide : 22 ≤ 31)) (by decide) gap113

private theorem upto13 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 48) : Good n := by
  by_cases h : n < 31
  · exact upto12 n hl (by omega)
  · exact cover w13 (by decide) low13 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w14 : window 49 50 487 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap223 : collisions 49 223 487 0x020060340302c0602809078040340c0180407c050801702403020070280905c16024050300203c0502c0502805014030901204c0f0200402c0a07c03018050b4040280902c09038070340401c0401c06024020380b07c1e0300a020050541101c04020040c4300340601c050841402007020050200706c0602407028090200102c0a02004054070180405c100240501c0603008034070400c020070300202c0502c0809815014040800f0240802c0602c0a0601702809048110400a070140300a06c0d0200701c0502c0a02006058120300b01c030540b0200501c0402c040b41c01c0605c1605c11050020200502809014030800c0340303c0e014020180501c040a0020500301c0301c04038090180402c0a02c05020050200702c01020040380a01c050280202c0a04007034070240701c0602c06040030300b0140405c0c05c1002007034060400c030020681002c0a01c06020070700401c020bc24054030280903c0e02804024080300b0200707c1e02c0603c0d0180401c030180301c0503002070080180502c050300a0680e01c02020070200602408028090300801c0402c0a0240307401038010140403c05050030200708010020040400a0180502804024080340701c04058120380b0240502007028090200401c060380d048110180506c18024070340302c0a01401018040300a01c0601c040400c0801902c0507c1a014040340c02c060c00402809020070701401c06024080600b018040340601c030340601c04024030200704c050500201c020140301c05024050580301c040200701c0302809014040540602005030020380d024080280201805034070200602c060780401003080170200705c160300202c050140304c0f02c0a01805028090380701c040240207c1e02005018040c430 = true := by decide +kernel

private theorem low14 : Lower 49 487 :=
  raise (low13.mono (by decide : 31 ≤ 49)) (by decide) gap223

private theorem upto14 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 50) : Good n := by
  by_cases h : n < 49
  · exact upto13 n hl (by omega)
  · exact cover w14 (by decide) low14 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w15 : window 51 59 661 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap487 : collisions 51 487 661 0x0180507c1102c050240703c0e060090680e0801c01c02020040200704811020060b40f024080240502809060070300804c0b01c040400c02c0a02c080240301c030740102c080380103408014040340c03c05024080500305c0d02408034060801002c0902004074190400a0cc10020070300a0280406c0302408034060340702c0a01c0407c0f0581202c060380b028050240506c0b020070b4170280902c04020040200701c060740c03c0e05c11048110300b018050240106c180140304c110380a034030601702c0a01402014010801504c0e028090300a0500301c060440801c0408c0105815020060801907c1e02c0505c1307c1a020070180403c0e0340c05c1202c0601c050c00405c1602c0a02c0a0200703407070140941b01c060680e02c0a040030600b0a80201804018050340605c100501303008034060300a01c0403002024030340b020050300b04c0502007050020540101c0206c10020070540301c0502c05024050400a0580302c0902804024070200706c0201c0302c06028090581201404058120540601803020050a005030020400c0380b01c060240802c0a028020540b0180501c02034070cc03 = true := by decide +kernel

private theorem low15 : Lower 51 661 :=
  raise (low14.mono (by decide : 49 ≤ 51)) (by decide) gap487

private theorem upto15 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 59) : Good n := by
  by_cases h : n < 51
  · exact upto14 n hl (by omega)
  · exact cover w15 (by decide) low15 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w16 : window 60 65 719 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap661 : collisions 60 661 719 0x05c0c0801705c1001c06020070300b0340605c160400c0640e03002058120681002c0502c0a0340c01c06044030200704c0f070040300a02c0a02c060bc2401c060540308c04028090380a03c0e03807028040701402408040010300b02402020070681907c1e0601502c060240303c0d06c0d018040340701c030c4300180302c0a01c0501c040300202007070080f035 = true := by decide +kernel

private theorem low16 : Lower 60 719 :=
  raise (low15.mono (by decide : 51 ≤ 60)) (by decide) gap661

private theorem upto16 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 65) : Good n := by
  by_cases h : n < 60
  · exact upto15 n hl (by omega)
  · exact cover w16 (by decide) low16 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w17 : window 66 75 811 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap719 : collisions 66 719 811 0x020060440605812034060300b0280901c03024070540b04c05040090400f01c0406c0b02c04024030b41c034070200607c1e05c1604c0505c110680f0500203c050200501c02028090400c014030300a0800c01c05034030200403c0e0a8110140205803018050580601c04048110a00202408050030680e01c030580101c04028090380903c01018040380b02c0a054060440f0980e0200503008020070300202c01020040380d024060380a0240801c0509417028020280502c0a01805040070981c0340703c0e024070741b020070540f02c060441004003078040300b0400a0180410840 = true := by decide +kernel

private theorem low17 : Lower 66 811 :=
  raise (low16.mono (by decide : 60 ≤ 66)) (by decide) gap719

private theorem upto17 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 75) : Good n := by
  by_cases h : n < 66
  · exact upto16 n hl (by omega)
  · exact cover w17 (by decide) low17 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w18 : window 76 86 947 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap811 : collisions 76 811 947 0x0240501804030020300a03c0510c3602c0505003028050780b0200602007090120801004c0f02c08020040bc2602c0a0400a07c0304410018050400c0b4040280402c0a07c1102c09060090380703407034040601701c041001101c06058120240205c090380b0400307c1e024050300a0380a020050300b054110280901c0405c10020040400f0c43002006034060640d0380d0540408414048110200706402020050c4070200506c1806c060a01c0240702005028090340307c1e0480702c0a05c160200403c0905407054030180408c2105c100300a0240511c1101c060b00e05805024080340707c040400c0340c02007080190300202c0602c0502c0602c0807c1a098150400b014040600d0800f0380c024080180302c0602c0802c0a0c004060170d015028090d40e04811020070400a07c14070140b8040300a01c0606c0d03c0e024080640c01c050600b02c0a13042 = true := by decide +kernel

private theorem low18 : Lower 76 947 :=
  raise (low17.mono (by decide : 66 ≤ 76)) (by decide) gap811

private theorem upto18 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 86) : Good n := by
  by_cases h : n < 76
  · exact upto17 n hl (by omega)
  · exact cover w18 (by decide) low18 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w19 : window 87 94 1327 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap947 : collisions 87 947 1327 0x020070240307008030090f03508016020070a00707c1106c0602c0504c05024070581203c0e0280906009020070680e158030801c0340c0640c0d829020040d42302007054070481112c140300901c050b40f05c10024080f015024050b41702c0a01c060600705803030080982204c0b0340701c04080170400c05c0f02c0a0200702c0805013030020380d01c030400f074010540a02c080280903801098150340806819014040a8210340c0800f03c05054060240805c100500302c0605c0d0bc0702c0a03c0e03406060170801007c1e02c09024070380d048110741913c310400a024080cc1008c22020050c4020300a0e82a0280406c0d06c030200502408070070340601c05034070380a02c0a0b01201c040200607c0f0e0070581206c1102c060300b0380b0400c0280507804024050540b06c0b0f409020050680e0b41702408028090801702c0413816054010b41c020070300a01c06060090740c05c1603c0e02c0605c110781704811084200300b030080200504410024010280906c180740d014030280804c110800c0380a04c0f034030bc05060170400f02c0a0400c01402034060140101805080150741904c060b009028090a0020300a0340c0500303807020070801f044080640c01c040480708c01038090581508c15020060400a0801902c0a07c1e0901b02c050300a05c130200507c1a024050200704811018040e00a03c0e0c0200340c0c43005c120380a02c060581201c050480f0c0040280205c160200702c0a0a01d02c0a040070200703c050340704c0f08821024070941b0400d01c061582e0680e02c0602c0a0e02f04003020040600b0300b0a8020400f01804060170180505c0c034060441005c100340c0501302408030080e80d03406068190300a0400c01c040dc1f030021183702403068100340b0380b02c0a02c080300b0200604c0506802020070c0170882107004054010240801c020200406c100bc240240803c08054030340701c050280902c050640f03c0e120150400a028040580305c1602c0904410028040300b02407068170200705c0706c020801f0640d02c0a02c0606c150280903c0d0581209414018040380a0581201c0305406048110180301c06020050380c0a0050ac080300202c040400c070080380b1241e01c0603c0e0240802c0502c0a05c110300a0d42b0540b0680e018050340601c020f40805013020070cc0302c06020060d82f034030240802c060b8070280903805078040781d0340c0481101c040701407c0502c0a08017050030240307017020070b01b028090240705c1615c21 = true := by decide +kernel

private theorem low19 : Lower 87 1327 :=
  raise (low18.mono (by decide : 76 ≤ 87)) (by decide) gap947

private theorem upto19 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 94) : Good n := by
  by_cases h : n < 87
  · exact upto18 n hl (by omega)
  · exact cover w19 (by decide) low19 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w20 : window 95 115 1621 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap1327 : collisions 95 1327 1621 0x020060dc0b044060180506c1a0240803406170140300b05c10028090f837050130dc1802407030080540b0380704c0509c10040090300a0400f0681301c0402c0a06c0b050130ac2603c0e0240308c150b41c0340b034070b01b020051180c07c1e0300b05c161343204c050601708401020050680f02c06050021002103c0506012028040841001c02050030280906c100400c0c43002007024030300a054030800c0801001c050480106c1a02c05020040480503c0e020070a8110400a05c0b1383705803050130180503009058060380a028040280404811024070a0020941f0240802c0609c1306c020680e0581501c030b4200580102c0601c040340c028090380d038090581203c010400e018040f8270380b0581202c0a07014054060240504810018030980e05c160200503c02030080a0050200702809030021701b02c010400c0200406c0b0380b0a4060240601c060380a0cc0c02408054060380d02c0a0941702c080280205815028050540b02c0a114090180507c1e0400701c020981c06c18034070240803c0e0cc0302407048030741b0400f02408034030540f0940c02c060f0230441002809040030f00a0780403c090300b0340c0400a0600901804064171084007c0505c0c0300a080171302e05c100240301c06134490200707c130300b028090500f0cc1905c160300a0400c024050640e0680e03002080190581203c05068100601702c050e42f0480c028050340c07c1a01c060400c0440309012020071701504c0f0640d070040340c0300a02c0402c0a0300802c0607c030bc2404c1101c060c00406c110b40408c040c4120280905c110380a0300903c0e0200503807084170280403404070140541402408098070400101c060300b0400f0240211c3f024080380b068190481107c1e0600b060150300a02c0603805024030400c03c0d0541106c0d0340601c0405c160340709c2601c030400a0c43009421028080340602c0a03c0e01c050500a01c04084140300217c4e = true := by decide +kernel

private theorem low20 : Lower 95 1621 :=
  raise (low19.mono (by decide : 87 ≤ 95)) (by decide) gap1327

private theorem upto20 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 115) : Good n := by
  by_cases h : n < 95
  · exact upto19 n hl (by omega)
  · exact cover w20 (by decide) low20 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w21 : window 116 116 2039 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap1621 : collisions 116 1621 2039 0x05c070681906c0201c050801f030080640d0601502c0a0f00e02c060dc0206c150500c02c0a03c0903c0d0400f0581206c0d094140a425018040300b0380a03407058120cc2801c030300a0e0370c430048110540b018030941901c0602c0a020050e8180380c0740f0a00501c040ac081102c030020540a02c04024080400c09420070080b41c0480c0f0351241e0801901c060ec1703c0e07c11024080601702c0509c1202c0a0601705c1105c1003c0e07c1a0d42b060090540b0380b0680e04410020050801c034060400a01c02028090f4080340c054130d825020070dc0d0cc030481102c060800c02006050130d82f0b40f034030c004024080902302c0603c0e0b80705c0b028090d0310380506007078040400f0781d020070340c04c0b0481107c1e01c0405812070140440e07c050c01102c0a1a42508c2002c0805003060170240308c0e0701701c030240806c110b01b0c40a0280906c06024070600b05c160380915c2103408024050400c0180405c0c030020340c0300a02c0a03c050340610c360240802c050300105003018010280505c0d0780b04c05024080c82202007034060901205412080100e00a0740c0300902c081304a0200402c060bc260741902c0a0380a0400a0680e07c030cc10044100480f02007060160400c03c0e0b404068190280404c0502c0a06c0307c110280802c09040070600903406090010f0330340704811034040340c0601704c0c01c040cc0d1001107c0f01c06030080581205c1608c1502c0605c090340c0380b09c0d040030501307c1e02c06024050300b0300a06c0b0380a0d0030200508c180300b0b4170541105c0c028090640c01c0409c0e05c100d03002004134260400f020070c430194470200607014034060740c0640d16c4803c0e0440e054040c4300841402809048110400c020070300b06402068100200503c0e0c4070bc1502c0a1040a06c180540606c0601c060a01c0480a04c110400a020050380a0280910c24034030700407c1e06017048070741a02c0a0400f05c16084050380d0bc2403c090f41f0540708015054030240804c0e03c0508c210280905c100980d0300a1441603c0e0500311c110581201c06028040b00e044080600d04811024081b856034070c02507c040300b05815060090340c020060200710c0a0801906c0c0300207c1e02c060980602c050400e02c0605c1306c120780407c1a03c0d09815024080400b054100180404c110600d03c0e0800f058150380c080170240805c12018031083b02c060500702c0801c050480c05c090c0040380b0601705c160d0150340802c09070080d40e02c0a048110640d0200706819058140501307c1402c0507014044100b8040941b0300a0380501c060a02206c0d0680e03c0e0400c02c0a04c0f0640c0400301c051102b0600b02c0902c0a0a802130421d01a = true := by decide +kernel

private theorem low21 : Lower 116 2039 :=
  raise (low20.mono (by decide : 95 ≤ 116)) (by decide) gap1621

private theorem upto21 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 116) : Good n := by
  by_cases h : n < 116
  · exact upto20 n hl (by omega)
  · exact cover w21 (by decide) low21 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w22 : window 117 125 2161 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2039 : collisions 117 2039 2161 0x018040640d06017108400180505c1005c0c1cc1c0340608017044100280405c1007c1e0340c01c0605413154370240804009030080300b0e80d09822034060340706819060170300a1682e0400c1701401c040640e0dc1f02c0903002038051183705812044100640c0681004c110340b02c050380b1604c02c0a0bc0702c080340c0300b0400e020060981504c05044030680209421020070ac0a0c0170740c08c210800f0700402809054010300a024080880f0340a0580a0200402c0606c100b8060bc240ac0d02c0a01c0603c080501305403060170340708c040380d0680e028090701902c050380a0640f0481103c0e0b02812015038070400a0400c0280403009058030701405c160781c02c0906c180441007018028040400e0300b06c0d024070a8100681708419020071d44a = true := by decide +kernel

private theorem low22 : Lower 117 2161 :=
  raise (low21.mono (by decide : 116 ≤ 117)) (by decide) gap2039

private theorem upto22 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 125) : Good n := by
  by_cases h : n < 117
  · exact upto21 n hl (by omega)
  · exact cover w22 (by decide) low22 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w23 : window 126 126 2377 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2161 : collisions 126 2161 2377 0x0200602c090600907c1e0740c0840205c160400a0480c04c0502c060240505c110580d078170680f04c1203c0d084200940d0300b03c05030080540a020050901a044100380b0240102803028090280506c180400c0740d11c080140308816028080300a05815090120800c0b00e0380a01c0504c0f070140340305c100bc050200406017058120400f02c0802c0a0a8110400c070080140207c030340605803014011844f018050a8240801505806074190b40404c0604c110b0090481102809030090a0021b0140300a02c090340c114010500305c16038070680e024080d8260801f03404044080781a0640c0c82401c0404410048070280908c01020070380906c14058150680908c151002b0200610c310400a0380b0881c04c1102c0a0240807c1e0941a0901b0400c0440f0300a0300a0980e05c13034060200506c1107c1a030080240505411020071b420048110601701c0411c110e00a0d02903c0e020040c02002c0a0380c068190c4300240605c12060090380a04c0502c0602408058120a00f01c050b01b0480f094170f43c08414028021043605c1602805020070501102c0a08c1c0a01d0200502c0a04c07040070400c020070981c03c050400c0340706c0604c0f03c0e08c2108c05024070941c0941b0741b0400d0280902007048111582e0540f0680e1302a02c06080100480c044100e02f044100400302808020040d8350600b05c110300b054070a8020400a0400f1f810 = true := by decide +kernel

private theorem low23 : Lower 126 2377 :=
  raise (low22.mono (by decide : 117 ≤ 126)) (by decide) gap2161

private theorem upto23 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 126) : Good n := by
  by_cases h : n < 126
  · exact upto22 n hl (by omega)
  · exact cover w23 (by decide) low23 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w24 : window 127 127 2381 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2377 : collisions 127 2377 2381 0x02007034070300a1fc56 = true := by decide +kernel

private theorem low24 : Lower 127 2381 :=
  raise (low23.mono (by decide : 126 ≤ 127)) (by decide) gap2377

private theorem upto24 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 127) : Good n := by
  by_cases h : n < 127
  · exact upto23 n hl (by omega)
  · exact cover w24 (by decide) low24 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w25 : window 128 139 2699 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2381 : collisions 128 2381 2699 0x0400c0300b10c3801805054110801106c0d02809034061101a01c041001205c1605c10034071100909c260c011050130400f0400a180350c43003008094210200605c080e837034060841902c0a0640d03c0e0300a0380c0c4020500a0540401c0411828084140dc0c030020501317c4e03809020070b80f02403064020700807003030090340b0f0350c407080160580d0200502c0a0a00706c1807c110300b06c061481402c050a01c04c0508017024070400c058120200504c0e04c1202809054110600906c19020071541307c1e0601215803048070801c0e00a0340c110300640c05c160d82906c1002004070140d42303c090200707c1e0540704c11048110540312c140a80a0300908c1b01c0508c210b40f0941c05c1002c050240803c0e0f0150400e024051b80a0b41711c1102c0a0601301c0606017060070b00e0580304007058050380b0982202c0904c0b04c0f0340705c110280407c04080171fc560400c0240705c0f0340c02c0a09c06020071ec2402c080881c050131003a030021043c0380d02c0601c031242f0400f048110740102c060540a0902302c081304302809084180741b0300b0981505812034080400b068190a81001404038070a8210600d0340c058120800f05c0c09c260380b0540605c0b024080680e05c100180308c050180202c0604c1205c0d02c080bc0708c1502c0a0a00503c0e0f03b03406044100601706009080100d01507c1e0400c02c0909421024070d40e0380b05013048110c80e074190200513c3118c2c0400a068100240807c140cc101ec0d08c2202c0a02c0a0b8040c4020600d0300a0b80e0e82a01c06028040540b06c0d0c43006c0303c0e0200505c160240808012070070640c034060700401c0519c46034070600b0380a0880502c0a0cc030b0121304201c0402007020060bc2407c0f044060e0070741c058120840a06c110680e02c06048110300b0c82b0380b028090400c0640d028051d04e078040240703c0e060170540b0340c06c0b06c190f409050110400909c150680e0400f0b41707c05024080cc2302c0a06c0b080171083802c040300b138160240305401194500b41c2000a = true := by decide +kernel

private theorem low25 : Lower 128 2699 :=
  raise (low24.mono (by decide : 127 ≤ 128)) (by decide) gap2381

private theorem upto25 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 139) : Good n := by
  by_cases h : n < 128
  · exact upto24 n hl (by omega)
  · exact cover w25 (by decide) low25 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w26 : window 140 142 2957 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2699 : collisions 140 2699 2957 0x0941705c1102c081400603c0e08c15058150d42b02805098150540b0300b0480c088201140906c11018051e85e07c1e03406040070bc1501c020800f0981c0f40806c1805812050130e42d024080280903c0e05c160cc030640d04c1102c060480322c460741b0380a0400f0d82f02c0a0440e034031343d0540f024080940c0601702c061d0420f0230b807044100c430028091280207c0a038050f00a04c050780404c1103c0908820050101804b0340c080150400a04811060090501304c0e0a81706417070141084002c0907c050300805c0c0340c0300a0380b0801704c121302e0500305c1006c0d024031944a01c0607017134491f830020070440807c130b01b0300b208750280901c050741b024070cc190c02505c161fc0b0300a15c210581502808024050f8380640e020060680e0c01c0300209023080190300a0581208c1803c050841e0681010c36060170300b02c05094010e42f0500304c0605c1302805068190340c0780b07c1a06816020060540b0400c02007044030741009012170260200509808170150500304c0f03c0e0640d02c08070041d8040340c1201c0300a0bc2602c0405c1202c0a03009030080400a02c060b41c07c030880d120470441004c110481101c060640c0c0040400c06c112140e0b40405c1608c0407c020c4120540602c0a0400e05c1107c110380a02c0a030090a81304c0e06009020051a001038070501308417034070280402c08034040c82807014060170541402809024080941b09807100110400120c0701c060b0180380d058120400f0680e024020800c11c3f05c0902c0a0c4200380b024080681904003048111c04d07c1e138340600b03c0e060150b0110300a0b02402c060380a0380504c11024032304a = true := by decide +kernel

private theorem low26 : Lower 140 2957 :=
  raise (low25.mono (by decide : 128 ≤ 140)) (by decide) gap2699

private theorem upto26 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 142) : Good n := by
  by_cases h : n < 140
  · exact upto25 n hl (by omega)
  · exact cover w26 (by decide) low26 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w27 : window 143 144 3011 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap2957 : collisions 143 2957 3011 0x024050481105413068190180306c0b0980e01c0605c161941b020050f81103c020400f030080b4170a00504c11024080ac080280905814030020400a1701b02c040e00a084190400c0600b020040700806c0b038070380b020070a4061241e024060dc3001c060d0180441003c0e0cc0c0740c024080dc030540602c0503c0e0340602c0a23c79 = true := by decide +kernel

private theorem low27 : Lower 143 3011 :=
  raise (low26.mono (by decide : 140 ≤ 143)) (by decide) gap2957

private theorem upto27 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 144) : Good n := by
  by_cases h : n < 143
  · exact upto26 n hl (by omega)
  · exact cover w27 (by decide) low27 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w28 : window 145 156 3607 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap3011 : collisions 145 3011 3607 0x06c0b0400a0380a0f4090d0030c81d0200504c1208c180680e0300b108400b4171e0750f42002c0905c0c068190280902c080640c08017028041200709c0e1900505c10138160d03004c110902302007134260b41c0400f1302002007060170c8300300a194470300b020061003a0701406009034061ac2f0740c174130640d05c1616c480240803c0e050130440e02c06054040d0200c4300640e12c3407817028090940d048111381f0400c0882002408058120300b110050640203008068100c02b020051600a03c0e044100c4070600b0bc150581202c0a028091040a1842e06c180340c054060740d06c061ec3f01c060340b0a01c028080480a0440304c1107c1e0400a0800c02005238680380a0340602c0a04c0f10c240a0050340313846070040bc0507c1e0b01b060170300a048070400f0741a0801e02c0a058140400f0400c05c1608c22084050380b0380b034060bc240fc0303c090d01f0f41f01c060900c11822080150c8020540307419024080e41d0541308c0403c050b00908c2102c0a028091785405c101344c0980d0380a0300a08c05144160340c03c0e0540a050030540b11c1103807058121844d0200704c1102804088200b00e09023044080882107c1e0640c0481108010024080941b1b8560480703407070180c0251403d07c040e02c0300b0e00d058150941f0600908c150340c060170200605c10020070400a10c0a05c16080190681906c0c0340c054130a80a07c1e1f03b02c060901b098060601502c050941c0400e0300a02c060680e05c130881c06c0602c09078041f43307c1a0440503c0d02405098150340c0240806c0d0400b04811054100c02e018041c43b04c11110410600d0340703c0e07c050800f0c0200581505c110380c11c42080170c430024081d45605c1208c18018030380a1083b0541402c0602c0a050070581202c081342e01c051b40704c060480f05c09028090c0041744c0380b0280206c1a0841005c160600d0d015020070340812c360300902405070080a01d0d40e0c00502c0a0f03504c12040070640d144380200709c090681903c050741b07c11050130400e07c1404c0f02c05028090882106c1104410024070b804058140941b05c0b03c0e0400d0380507c1e01c06088210a0221582e0b8031884b0680e0901203c0e030090400c0801c02c0a0540604c0f0e02f0640c12c3004003064160380d020041102b118190600b2204a02c090500a02c0a094210a80204811130420400f1d01a08c130200605c160dc0b06017044060b40f0180504c120741b0981a024080940f034060b40417014044100380d06c1805c1004c0b028090340c0f8371780105013060070dc1802c0902407030080300806c040540b0e80d0380704c0b04c0515c4e09c100681905c0d034040300a0580d0400f0400c068130440d01c040dc2f02c0a0dc1f06c0b03c0c0501302c080c02f1183703c0e0b00a0240303c0908c15068100c015088210340b02808034070380b0b01b1243002c06084191180c02c0807c1e114400300b0680e05c1602006134320300a04c050340806017068020b82d0701402005050130680f0c01702c060340c0882105411100210700403c0504c1106012124470280402408084100b80f01c0205812050030200402c0a0300206c10090220400c0bc240c4300cc2002408148240240303c080300a0340605403080190800c034070801015c1801c05080170480102c090741b0600d02c0508414020040640f048050640c03c0e0741902007120150a81107c1a0400a14c270a8140380c138370cc1005803114200501305c160200716816030090540a05806044100380a06c060280406017028040340c04811110070240706c030c011068170941f13446024080280902c0605c070b82d0340606c020440e0680e088200581504c010640d0c81d0b42002c0a0580105c1002c0615c1b01c0406c150340c058050280907c0f0380d03c0d0e02c054070581204c0f03c01094140400e03008018041885b0f8270380a0380b0d4180581205c1002c0a028050701406009054062444a = true := by decide +kernel

private theorem low28 : Lower 145 3607 :=
  raise (low27.mono (by decide : 143 ≤ 145)) (by decide) gap3011

private theorem upto28 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 156) : Good n := by
  by_cases h : n < 145
  · exact upto27 n hl (by omega)
  · exact cover w28 (by decide) low28 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w29 : window 157 178 3727 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap3607 : collisions 157 3607 3727 0x030090200402c08024071304a050120380d1fc5802c06050130bc26024060741905c160480c13c310380a10c260400a03c0d0680e0240807c030340b0cc100ac1204410090220480f218160200509417060160c4020400c1c86003c0e0300b0b4040e82a0681902805028040640d04c0506c0d02c0a0801906c031384c07c1102005028081b42e02c090f00d04007070070600905c0b034060981c0d03301c050f03306012034070e029048110380a0881103c0e0340c07c1a060170b01204c0c0400e01c0406c100cc0d0741b1001109c0a07c0f07008020070e0070300817832058120540f05c1606c110d0331241102c060942105c090340c0340c048100380b0440109c0d0400c0400302c05050131541307c1e0780402c061500a02405084190300b0540b0300a27454 = true := by decide +kernel

private theorem low29 : Lower 157 3727 :=
  raise (low28.mono (by decide : 145 ≤ 157)) (by decide) gap3607

private theorem upto29 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 178) : Good n := by
  by_cases h : n < 157
  · exact upto28 n hl (by omega)
  · exact cover w29 (by decide) low29 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w30 : window 179 182 4093 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap3727 : collisions 179 3727 4093 0x0300b1582706c0d0400f04c11050130a81003c0e0681711c3f084190380a024080d4271d44a0380b05c070a428068191703106c020481101c050d0150801f06418030080600b08c2008017060150842002c0a03c0e0f00e0d82402c06130420dc020380506c15288830500c1a03802c0a0400c03c090440603c0d080100400f05411058120801506c0d0400709414034060a4250680e04c0e0580d0300b05c160380a15c150340702809058120a4280cc280f42a01c030d8110300a0400a0e037024070c4301704304811094210540b02c08028081e4130941904c0501c062803602c0a110250481003c0e0e818044080380c0400f0740f0500a0bc100881c01c042244e0ac08084141102c06c0b030020c0250540a17c4e02c0406c11024080681905815024030942007014070080300b0b41c030090480c124310f035034071241e080160801904c0f020060600d0ec170a00703c0e07c1e07c11050130240806c060601705c0c02c051103109c1204c0502c0a140290601705c1305c110581205c100640d03c0e0680f07c1a028090d42b0ec12060090b01c0540b020070380b05c040680e1541e0441015803020050340a0801c02801034060380c0400a03c0e0640c1c840028090d8290f4080dc2e0340c0400c054130d4230d825060170200705c120dc0d05407108240300a048110380702c0612c140800c02c0204c0e03c0c0501301c050d82f068100b40f0480e0340305c100c00414c500240804810090230f01502c0605c1603c0e04c110b8070b41705c0b0a81102c0a2a42a0d03101c060380508c150600702c0a07804058030400f1182e0781d0f40302007098220380d0801204c0b05806048110340707c1e0701a01c0409c25058120801707014048110440e1905f07c0505c0f0c0110941b02c0a0400e1a4250280908c200b02302c080dc2d0500305013060170bc24030020680e08c0e0380d070170440d01c0306c1802c0a0400f06c110781a0b01b1805e0c40a0540a02c090842006c060ac1202407028090600b06816068160c430038090d40c15c210b024034080680903c0e068190400c0941c018040980205c0c0a8210541304c0d0340c02c080300a0800f02c0a1b43b03c0513806034060540610c360541402408138280440f05c100300103c09050030980e0180109022050130340b05c0d0640c0780b0bc0704c050300802c0605c110c82203c0e020071b05003406058120b40b06017054121b85b080100300a0e00a07c1e0d0332cc96 = true := by decide +kernel

private theorem low30 : Lower 179 4093 :=
  raise (low29.mono (by decide : 157 ≤ 179)) (by decide) gap3727

private theorem upto30 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 182) : Good n := by
  by_cases h : n < 179
  · exact upto29 n hl (by omega)
  · exact cover w30 (by decide) low30 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w31 : window 183 192 4549 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap4093 : collisions 183 4093 4549 0x038092082806c140581206c1504811068090801708c150400e1002b09c250200605c0910c310f8270400a05c110380b0b40f0fc3d0581204c110540a02c0a1b85a024080701407c1e0dc240941a0d4070901b024050400c0f409048100bc240300a0a4280300a184510980e0380a05c1305c1603406060070200506c0d06c1103c0207c1a0300b030080c404024050bc1005411070140200704c0b1b42002809048110801c0601708c1d01c041701b11c110380d0e00a0b82d0d0290400c03c0e0941b020040680e0c02006c0b02c0a0400f0380b11c0a068190a4060c43002c08024060700b0c42e0200606009058150380a1742504c050cc0c02c061742a024080640d05812054060a00f0700c0380d05c0b0b01b0340c0480f05404094170300b0f83c02c0808414058140280204c0f104360581505c16084190280519062020070540b050110340802c0a0e80b08c1c114090a01d0540b020052744c02c0a07c1e04c070c407040070340c0400c01c0202005030020981c2082d03c0506c180400c09421034071842206c060240804c0f0600d03c0e0a01c0a8280e00d08c0503c0d024070380b0941c048030941b05c0d0741b0b0080400d0400f0280908c18024080b41c04811034031582e1843e0540f0400e07c1e0940c1302a08c0b02c0604807080100f0230600c0980a044101f06d0e02f02c090441005c160400305812028080f00a020041ac0c0d8352c4510f43a03c0905c11074190300b0400c054070340c0a8020c4270400a054030400f060091f81009023018040cc100640d064170601708c211084008c150200507c0505c100580d05c0c04c111cc1c0300a0a016070080801702809044101302e028042086005c1011c1107c1e054130340c0ec2f01c0628c5e0541313449154370b00e024080d8070400907c13058050800c0300b034060e80d02809098220d4060500f0bc18034070cc19068190800e0601707c040300a0300a1682e1b42c0400c11c331701403c0e01c040340c0640e2280f0dc1f0680e02c0907c0f030020701403805080191183725823058120b820048100a4280640c0c4300681002c0604c11060170440f14c2502c0507c0f0380b0e42f1604c030080480c0440d0bc070280502c080f81f0340c2007c0380d07c1a0400e0c011020061381a098150400c0941b06c0b044030400b0680209012094212081302007024080ac0a170150c0170600d0740c0b41708c200640d0800f054140700405c16028090380c05401034060300a07c1e0240802c040880f0e8310380b04c040580a03008020040681902c06038090a80308c130b80602c080bc240540a0ac0d04c1102c0a2103001c060740c03c080c004050132248006c110740c060170bc140340702c0a08c040d01503c0e0c4120680e0581202809218120701905c1102c050d40e0380a1a01c0640f0400a048111c41203c0e084110b02802005120150300b038070b01b0400a084170400c05c100280407c1403009034040580316433070140bc1505c16054140781c0b80402c090e00a06c18098070441015806070180b80f0280401c060400e2dc50 = true := by decide +kernel

private theorem low31 : Lower 183 4549 :=
  raise (low30.mono (by decide : 179 ≤ 183)) (by decide) gap4093

private theorem upto31 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 192) : Good n := by
  by_cases h : n < 183
  · exact upto30 n hl (by omega)
  · exact cover w31 (by decide) low31 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w32 : window 193 213 4649 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap4549 : collisions 193 4549 4649 0x06c1a04805058120bc260400f10c2702c080200702c0a0f0270a811120300400c0400a0700807c1e05c0b0981507c0313837034060f03505803048100440f050131844f0780801805020040a8240400a0dc0c0400c0580607c11074190380a0b4040800f0700c0600b04c11028040b00925406048110741c02c09024070300913c060a00207c111b0140941f03c0e1944102c09068100340c02c06114010600909c131304905c1606c02038070b80f0680e0941c02c0a058150d8260680e0801f0801c034040b420044081a0280781a060170640c05c0d0c8241ec2401c0406819044100340c048071001102809084190c0250380d02007304b4 = true := by decide +kernel

private theorem low32 : Lower 193 4649 :=
  raise (low31.mono (by decide : 183 ≤ 193)) (by decide) gap4549

private theorem upto32 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 213) : Good n := by
  by_cases h : n < 193
  · exact upto31 n hl (by omega)
  · exact cover w32 (by decide) low32 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w33 : window 214 235 5939 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap4649 : collisions 214 4649 5939 0x0d0180ec17048100600903c0e09c250cc0c0b41d0740c02c0602408094230dc0306017054061d84b02c050942103c0e09c12034060681902c0a02c0623c790701b1c41708c1805c110801002c0805c10140060781703c0e1a45408c1507c1a058150bc240d42b13432050130842009815060170540b070140300b0380b0600c0400b0882003008114090441006c111c425020051581c1e85e09c0d07c1e04810034060600d120040400a0bc150a80401c0229c0a0800f028090981c0300a0f4081dc6306c180380c0581222052054130740d0e42d0d825024082147b028090a01d03c0e0dc0d05c16028080cc031c44a0640d0501304c1122c2302c0605411048030800c22c460881c0741b02c080380a050130400f0c80f0d82f04c0f02c0a1784a0440e1540b034030340b1343d0c0040540f0bc05024081ec150940c09023060170841902c06354cf1d0420400f0f0230d0150b8071e86a0441005c0b0c4300300b028090400c128020d03107c0a0d00c038050d40e0f00a0600704c0503406078041203604c110400f03c0919819088200781d0580e020071804b0800e0340c0941c08015088190400a05c1604811074190600907c1e0501307c1404c06084140a81705812064170b0090701406012140360701b02c092d84b07c050b804030080c01105c0c20c010340c128080300a1a4250380b1382808c200340c04c1202c061302e06c100500303c0d0ac2a0601706c0d0d03302403068191944a08c0e0200703c0e070172fc9b134490801f1f83005c1102408238090440806c1107c1306c060b01b0640c0380d0c40a2087514848028090580d01c050b8230781b04807024071c4350cc190600b0c02510c1305c16050101fc0b038090300a2689015c210280905815034080280813042024050c8310f8380400c06c060741c020061342e0680e05c0c0c01c0400a0300204406090230340c0801911c380300a098200581202c0a08c1828c7d03c051140d0841e034060d80d20c2910c360901b0601702c090300b1e44302c051e80909401124150e42f0300a05003084200700c0f01405c130540702805070080681905c0d0380d058010780b0240707c1a04c05068160701403009024050540b0c8220400c0600e0200705c160c01504c0507410048110901205c101702605412040091003a0980805c0b170150e00a050030400f0740c1c84b03c0e0400a0640d04c0d02c080c020120471304a1d8041e0420340c06c0b1201c02c060300a0c8310bc260dc1302c040981f05c122501102c0a06c18030090380a0300805c090400a0601702c060680e0b41c0d81807c03058120880d0cc1012047034070441005c1004c110480f048110480f020060b80f0640c060160c004094210400c0841f0a8280400f2140e058120b40423c1705c160681909c082685907c02020070c41204c05054062d80a02c0a0680b0400e0ec2f05c110a01d07c1109023044100280802c0a0680f0300912c3f0a8130400705413180200600907c0c020050400f1a001080170980a03c05050130f0330841703c09034070a005028040481102c0804c0f03404180200c8280380c08821194110601726c120541404c0c028090981503009194210941b0cc0d098070400c100110400d0880310c0a20c0706c0f01c06058140b018030080380b1582e058120300a0400f05c160680e1681708c150800f0800c02c0611c3f1fc6505c0934c3002c0a0340c0c42018c500380b0e02f0240809c0d06c1a0780e040030641804811054131c04d0200407c1e02c0a1383402c060600b33c6803c0e1c82a0640c0300b0b011164180300a0a8110b0241342502c061a8440380a0400f038050d00304c110540b02c09240432304a08c180400c060170300b26035118440d022018050b01b054111a8060801105c0c13c1805806028090a421034060640c1101a0801901c0404810100120c83005c160842005c1004811034070d030110090340c09c2606c110c011134260501304c0f0400f0e00d0400a0240818035058120c4302004703008194470942110430020060e80d05c08070140e8370841f0340607c1a084190740c02c0a068190640d0cc0e03c0e16c480300a07c1b03c0e0781a0c4020440e0500a15844054040d01501c040c8301182806c0d084140dc1f0dc0c028090781b07c1e0501314c3c17c4e0400c038091183702007114370b80f0340c0240306809064021403607008068100700305c16030090340c0340b03c0e0f035080100c4070380b080160bc150580d1d86502c0a0f43202c0a1040a0a0070c83106c181201307c11054060300b07c0506c060980a14814020060440f0c81d0a01c0640704c050480a080170980e05c1609c050400c0400a0581206418020050540a054130380a04c120c01702809058050541110c240882103c0c06c1913c330200707004154130a00a07c1e0e82706012060171580321018048070280909c0d0741a0e00a08c150340c0881c110300400f0640c0200405c160540b0d8290840506c102347b0380d0640d070140bc240d4230480e03c0902406040090f41f07c1e1c46d0540703c0804c1109c0904c1205c10054031844312c14024080a80a0340704c0e0581508c1b03c0501c050881908c210701a0b40f028090941c0941705c101944f02c050980d024081d03803c0e0640f0f015144160400e0b41c03c0e028051b80a050030b4171201511c1102c0202c0a05812060130600b01c0612c1206017028040cc010580d0b00e06819058031281004007090120600d05c160380b04811098220981c02c090c4300841f1b85604c0f04810034070781d05c110c025028041242907c0403c0e080170300b1fc560440d05c160680e024070600905c0f0c80e0340c0681702c0a0741b09c061901f020070d4321ec2410c0a02c0605c070881c08c130501306c0c1003a0540f03002198041043c0801f0380d0280902c06164010640d098061242f1141f0400f04410048110400e074010bc1402c06070140540a070080902306c1506c120601713043078040280916c23084180800c0741603c0d0300b0640c098151483a0581202c091d4740400a0400b0941406819054100a8100681801804118080380704c110a8210380a0600d108400380d03c0e058120741c0800f0681505c0c058150a8281a4220380b06c14054060801705c0b06c1102408048110680e09c1805c10190590180315c0508c051083b0180201c0602c0618c0204c120500705c0d1180102c080941b0bc070380c08c151cc5b0480c0300b0a00505c0903c0e078040f03b0ac08034060380b0441006c18060170c0110600905c160801009c0e0d01517c4807c1e034080400c1442302c09178010942107008024070640e0d40e0380d0380b0340c050131440c048111241e0c80e0640d0f80917c07020050801c13c310681918c2c03c0e05814100390681005413024080541107c143089b0cc1002c051ec0d1dc3d08c221082902c0a0441002c0a038090b8040a4070c4020941b0600d0340c0300a178380b80e038050e82a0d42b01c0606c19028040a0220540b0c01a06c0d0c0150c4300680e06c0313c0903c0e03c0c020050400c05c160300203009034060801204c0f07007058150640c128480340607411070040f40801c0508c1819c461102b050130300a0600b1e4760380a02c09088050841402c0a0a0050cc030a8020b012084191304202c0601c041d01a02007128160200607c1e0bc240dc0b0bc130d82f0440606c120e007020050741c0e00a06c1a084200840a0240806c110701a0680e0581402c06170140481108c040300b0b8070c82b080070380b124050280906c060400c0f8370640d0b82d050130380a1d04e0dc180780405c16024070c81203c0e0781d060171401f0540b080190340c03807134250280906c19048110f40909c100501125c8e040090bc0209c1503c0e0680e070140400f098060e4120681307c050a41c02408188040cc2302c0a02c0a13c1d06c0b0701808017054131083807c1a0ac260b82d0300b03c0e1381604007024030800e0a82808c1519450070170b41c054072000a0340b020070b01d03407054140300a0b01b1fc560801c030090bc1902c091180c060090581207c1e024070740c0340c0840205c1005c16060150400a134320480c15c2104c051f82502c060601702405154260a40701c020580d02c0907817184580680f0ac2204c1102c0603c0d06418084200300a0940d100210380d06c0d03c050c81d03008060120540a10c36028041cc0b0901a08410044100640d0380b034070240105003028030300b02809144030280506c100c8130680e0400c0780b0740d0c43011c080380b020061e84f088160240302808020070300a1102706c15054030901202c0a0800c05c0c0b00e08010044101c00301c0505c1604c0f060060701419c0a06c1a02c0805c1002c050bc05100180200435810 = true := by decide +kernel

private theorem low33 : Lower 214 5939 :=
  raise (low32.mono (by decide : 193 ≤ 214)) (by decide) gap4649

private theorem upto33 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 235) : Good n := by
  by_cases h : n < 214
  · exact upto32 n hl (by omega)
  · exact cover w33 (by decide) low33 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w34 : window 236 258 6473 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap5939 : collisions 236 5939 6473 0x0740d108400b40f0c00d018050c43004c1205c100781b07c1a0981a0400c024081cc1c0940f0bc15034060f0150b4040d8351701412005044100f8310380b0280406c180b41705c100380904c0b07c1e02c0a070140340c084190f83701c061780107c11054130781d06007154370dc182a43802c090e43804c1104009030082fcb5030080882106c040340c0540b098220e80d05010038070982204c0b02c0a04c050902315c4e0340709c1003c0d0681906c1109c100701b0340411c400300a080170580d1682e04410060170400c1080f06813170140440d05c0f01c040540b0dc2f06c0602c0a034050dc1f100111043302c0903c0c30090050130c81d02c08038050c02f1e82f118370501303c0e058120b00a09811044100380a03c090640c08c150380d06810138410c01504c110882105c090340b08015028080400f03407180400380b0e00a0b01b1604c124300280704c0e0540a084190bc071180c0e00d02c080dc2307c1e0340c11440028090300b12c390680e0400e0681606418020062207b13432098150300a0741c04c0518407034080c015060170380a06802068190c02f094210701417c110200515021050130ac0a0680f0a8210c0170300b02c060740c0340c0700808c210d819054110800f1002105814070040440803c050280904c111083f06012054061244703c0e02804368d80240816055084100880f0b80f05c100380c1b42c058120580a050030c025020041a46302c0a02c060300203c0c06c100400f090220b806058152440e0bc240bc070c4300ac0d0cc200942402c0a0400714824020060240303c0e03c080600b0300a0501303406078120540309c1e08019060170800c0640d0340715c1e0801008c0415c182201d0380d07c1e080170680e048011303f02c09054040781b070190600d0240702c0505c0c084140380a044102846f0640f0841704805048110640c05c1303c0e04c0d074190b028020070680e1201513c310a8110cc3207c1a0e80b0400a0701a14c270400c0c02f028090380c2185b13837030090cc100941c058030c4071142008c22050131683805c1605812020050781c1681608420030090ec070540a06c180580602c030441003c0e0380a0d83106c060e82a0280417845060170400e028040a01c0340c0300b04c1206c0d110071704a024071343506c030bc180c01105c1206817020050941f084191344623c2c0240806c12028091d44a02c060700705c0717c0b0c02f06819034060902306c0205c110440e01c0507c1e05c0c0882015023058150300804c01048070640d0380a0c81d0640c0b4202104f02c0a19c240940f0f00e05c100b01202c0605c1615c1b0dc0201c0412c1f06c15058140340c0a828058052a85302c0a0901207c0f03c090380d3809803c0d0e0071304b0400f0540702c0a058120601704c0f06c0d0981e06c11094140a0250400e0a425030080941b018041d45a1885b0300b0f827074160380a08c210380b034070d4180d805058120400c05c100cc2802c0a0640c0280508c06070140300a06009078040e0370b01b2444a0c8300240508c13048110941b054130540b0681911c11018030f01006c0b094190980e0cc2501c060f40905c160340c1941b06810020050b00e0f8110e81803c020680e0400f0bc14058050740f0b41707c1e0a0050780304c110240802c0a05c0b0ac080c42c028091102c0581405c10030020a80d0400a0540a1701b07c0402c0406c0f1104102c0908419138160400c064180600b094200902305812070080340c06c0b0b41c03807160400480c0b024020070f0350a4060d0151241e0300a0b81d080190dc300681501c063b0b0 = true := by decide +kernel

private theorem low34 : Lower 236 6473 :=
  raise (low33.mono (by decide : 214 ≤ 236)) (by decide) gap5939

private theorem upto34 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 258) : Good n := by
  by_cases h : n < 236
  · exact upto33 n hl (by omega)
  · exact cover w34 (by decide) low34 (by omega) hu

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem w35 : window 259 304 8363 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem gap6473 : collisions 259 6473 8363 0x07c1e0bc26024080600702c04070140880f05c120e8311f01c0380b1381604c04030090580a0540b030081083b090230400a068190b01f02c060680e038090b41c0a8030500708c1304c0b0b8060880d02c082443c12047068090540a044100ac0d0300a04c11084190480c04811210302105101c0605c090740c0640c0780d2f44e0c00406009050130400c224800380b06c110300b0740c2140e06017080160bc141cc010340705c1602c0a0b81908c04044070d0150cc2303c0e378b50c412034080680e054060581202c0602c090e00d218120400e0701909c0a05c112bc100440f08c030d40e058010380a078171a01c02c0a0640f1d0040400a0980e048110a8131c41205c0c04c0e0640d08411084200b0280c4300200507c1e15c171d8320300b06819038071504f0b01b050130581403008084170781b0400c0501305c101880a028040c40e07c1402c08030090900c03404044100e8390c828164330881a070141983a0bc150601705c160441005414094210781c028090b8043082503009080190e00a0941b06c18034080980708c220441015051158060740d07018038050b80f20c070700c29c5101c0605c100400e0b0182dc500a0220380d05c08158270581206c0d29c2d0400f0340c04c110680e05013024060a8102605503c0e0800c0c81317c5d11c3f0400c0841905c090380a1b40e02c0a0941c0d4270c4201d44a04c0f0380b0941b17847024080a42807c1a068191fc1117031040031003a09c1e048110bc0501c051c04d0d0150701b0801f1102b06418138340300806c110600b0941708c200400f0801705c0d060151c465084200b01102c0a0681003c0e0b0240f00e0b0240d8240400c02c061f462130420380a0dc0206416038051d01a06c1504c11288830f4190500c034061a0382304a02c0a0dc0b0400c2d09403c090340c044061644c10c380801b08010018050400f07014054111344706c1a080110801505c1106c0d028090400702c0911c3607419034063345b0a4251101a0680e1701404c060981c0580d100120300b16c0b05c160b0090441005c1015c1506006034070681902809110090ac1b074190a4280f8370cc280c0110f42a03c0e05013138310d8110400f0300a0dc180400a0c81d0e83918035024070340c0c43009c25170430300804c1207c1e094210cc100540b0741b02c082284f05c08038071e4130e837094192744304c052304d02007084192803609c1002c0a09424110250801f05c0d0981503c0e0540f0e8180300a0440817c590380c084200400f0c4020740f09c260500a068130e82a054040881c0bc2401c0406c1a2244e118280ac080441008414048071102c0dc0c06c0b0ec2f0300208c180c025050130540a0880f17c4e0800f0ac260380906c110781d0240803c0e068190b80f05815330c9024032648c094200e80b0701408c1507008050120300b070030b41c090120300914c180600c0340b12431114260f0350400a034070c4071241e1a054080160d81c080190580d04c0f07c1b02005130390600d02c0a0ec171180c0a0070801603c0e0c81307c1e1084007c112501f050130300b02c0a0901b06c061701e060171481405c0c0380502c0513432110311843609c1207c0f04c050380c02c0a080171402906017060170dc2205c130400c0a40736c4a058121f46105c10020050640d05c0404c0e08c130680f04c1207c1a1a02c0280902c060d42b054110ec1202405060090600b0b01c0701b0540b10021020071e01c0380b1541305c040701a07c1d048111541e06012044100300b158031901102804050130340a0bc140801c08410028010e00a03406094210380c2100b0400a1103003c0e0d0150640c1a84b1c84005c16028090c0200d8291b4280fc1006c100dc2e06c0b0340c0741c0400c070140541306c120d4230c4300d82506c19060170680e020070640e05c1207c1e0dc0d02403054071805b1082404c110300a29c06048110b417038070540302c060600e12c140800e0800c0a80a02c020581204c0e0980803c0c08c1b0501306c0d01c05068152084f08c2106810060060b40f0480f0480e0941c06c1a1101805c1020c410c00402c0514c500b8070240803c0d048100400f090230801f0f0150480504c0e0400e05c161240303c0e0781d04c111b80a0b807020070b4170340c05c0b11c110a8110842002c0a29c0f2a42a060130d0311042d01c060a01d05c0b0601708c152006e060071383702c0a10c1e078040c015058030740c0400f040071182e0501307c1d2ec150f4030380b020072303f0982205c1003c0e03009080120841904c0b100210580604c0f0781008015034070380a07c1e05c110701a0d40d0280404c0f09c250c413058120d01c080171e86b088211fc56048113a42c0440e0300a1905f0240716c190681905c0f09c260c0110340c0941b0300b02c0a0941f0400e09c061a4250400d028090d01d08c201ec240b02302c0602c0821c820dc2d1043f09c130d021050131582e060171003a0bc2405411030020bc150680e1043c08c0e0941b0380d06c170e83002c060440d17c1f01c030540b06c181242f02c0a0b4200400f09c0a06c11048110781a0e02f0b01b2543e1805e02c060c40a3b88b0540a09c080400909023084200741c06c060340c0ac121304304c11240340280919c180600b08418068160380d0741b150310c4300300b038090380a0d40c2045315c21058120b0241a8660340807c1e068090400b03c0e0400f068190400e0400c0a8100941c0dc2f0180427071098020380705c0c0f8270a82106017054131142004c0d2104f0340c1a03602c08058120300a0b41c0800f22c2b02c0a05c0c1b43b2843809c26070141380604c0e03406084140540616c2f1283305c0b0541404410024080580f138280680e048100701b05c1026072030010180303c090701808c050340c0980e01802018011583d0902205c160501304c120340b0801505c0d31cbe0640c030090780b11c270bc070801f04c0508c150300820c7304c0e23c0405c110a0050c8220e80d03c0e2cc5a020070f43b1b05021445034060280905812044101641d0b80f060170681905412060091b85b1701b080100b01f0300a0d8190e00a39c6d07c1e1103d0d0330400c2cc9608c180300905c0402004094210300a060150240706c0b1304a1800e050120dc1f0380b06c111fc580501302c060a406050130cc290bc260c80e0240602809074191183705c1602c090600c0440813c310600e0380a18c2c10c261d04a0400a0cc0c03c0d068100680e21c72024080801707c0307c140340b054060cc1006c0d0ac121ec0d0441009824090220c0250480f02c0a218160d02102c0a0800c094170d01f06016064180c40202c08058150600d1c8600641603c0e084190300b0b80e0e00906c170e82a06c1a0681902006028051844e0280405c100640d0540b04c050941c06c0d0540702c0a0c4300801909c0506c03114091384c03c0e07c1126031020051604a0280805c161b42e07c1e030090c0170f00d080120400705c100700702c0a088210640c05c0b1303a03406398170981c070040d03305c1001c05110410f03319c46060121382a0340705c130e0290f43b04811024080380a05814088110880503c0e2782c0340c18c2d07c1a0cc0306c1a0781d0b0120982404c0c180420400e1402601c040480306c10020070cc0d0b01b0741b05c11100110bc2409c0a0400f07c0f150050700804406024080800e0e0070c011030080741c1783203c08058120f0350540f0840a05c160501206c110940c0d0330b80e124110701402c060340709421048111983e0f0230340c0f41f0340c0c82b0481007c110380b09816044010280909c0d2a4020400c05c12040030640d02c051d805050130f00a154131d04e07c1e0640f078043ac9702c06024071500a04c0703c0e04c0f08419060170300b0cc0a0540b1201503c0e0340c274541083206c0b194080400a0701b0441019c420f409060090d003050110c81d03809048100d01504c1209c1508c18064170680e1784f0380d0400f1084005c160b417150511e07507c051303a0801c02c090701a05c0c0cc23068190d01e02c0a0441002c08104050640c06c1a080170741c0280410838120071302e09c0e02c0a190050300b05c101f46e13816098150d0300240304c11080100902311c3b020071945013426068170b41c13449044102000a1302008016020070641606017034070c83007c130300a05c07194471fc560300b2944302006094201003a02c09070140800f060092f0530500f0801f1ac2f0b40f0740c0cc1917413084020640d0941b05c162a00216c480400a024080300a0480c38cbd050130941b0440e0cc3202c060942405404024050d02006c110c43006c150640e0580d12c340e00a078170680e0280907c160940d0681904c12164211381f03c0d0400c08019088200600702c0a0940d05812378c90300b094211100503c050e80b09414030080881c068100540a0c02b12c2502005060171600a0901a03c0e04c0b044100380a108050400a0600b0e42f0bc1521c7005812028030480c0941f0280908c151040a028051842e0b02406c18064180340c0400c0540615c210740d07c1a06c0611c081ec3f0481101c060d4020340b088161cc2d0400c028081c8620480a03c0e0440309c260581502c0807c1e090120400a090230800c0ec0f020050b00e238681c05b0380a17015034060380c02c0a10c2004c0f0b80f10c24070140a0050640d03403140011384605c10070040ac080bc0525c0d07c1e044100b01b0b41406017130430300a0581205013028050400f02c040741a02c080801e0d03202c0a0c40d058140a8090400f030080400c06c0d05c160700808c2224c51084050f4040380b07c030380b0842003406034080bc240c41a0fc031241e03c0904c110d01f1844f0f41f0801701c06050120900c0a824118220f83c0801503c0e0c8021140506c110340c074191083b024080b4040e41d0c43006c150680408c0404c1103c0515c260b0090c41208c210501302c0a058140280917c0f178540300905c1005c111344c07c1e0980d1b0140380a0b0290300a0681908c05030091441635c8b0340c0d42b03c0e1442e0540a0340b0500305c0d0540b05c1611c110540b038073388f058120680e1844d08417024082704504c110d826028040500a0882016c151440c034040902303406044080300b088210942107c1e0701a0640c05414048110c824080100dc29024080f4080941b044101b8560980704807300460501302c09070182e06a0c0252082e1403d020070c413130140e02c05c0c0300b06c140e00d0540b058150400f0941f068090600902c0608c15074190380d1002b0601711c3f020061904605c1010c3104009060120400a0d82f10c0a0380b05c1624c390881c0a8150681904c1106c0c0cc100340c0481105413024080a80a294a107c1e240121f03b0e43802c060f83c0901b06c10098060400c060150b8070481006c1a0941c0300a0400e08c090300a2945802c06124250680e04c0f05c13038050881c0340606c060841902c090b41c0780406c111f4330400c07c1a0ec2f044050781d03c0d06c18024050a01611806054110340c33c46024080801f06c0d1b4200440b04811048110680e054100701b0c02e0340601c042c4461c43b11c1104c1105c1611041088210600d0d029034071f82e03c0e0681007c0509c260c81f034040c0201ac180581502c0a05c110600e0380c0400a11c42068190801718c330c4301740302c0a078091d4560942105c1209c2608c1806009028080901d0380a07c0f1083b04c05054141841902c060701702c0a02c090500707c1e0581203c0e0300a0a00f1342e2407601c05254011b4070b01b0700c0500a0480f1c84005c0909417028090781d0f43c03c091744c084140380b02407028020980a06c1a10436084100b82b05c1617c4e0600d028050d01509c250200715c21034080501112c36048100300905c100240508c1c070081a8360a01d1003a0d40e030090c0050800c02c0a06c0b0f03504c0704c111d41604007080160640d0400c144380300a020072402609c090b017068190a00703c050bc240781b0400c07c110b4170501310c360400e06c0607c1408c1504c0f1d02c02c0503c0e028091240908c2104c0506c1108c05044100e8320240728046164280941c05814058120941b1200905c0b1082203c0e0780b0400d06017038050280907c1e2483e020060ec0608821048110a0220d00a1582e02007148500540f1884b06c120680e05812090121302a03c0e158030300905c100400c080100801c100260480c0741c054060441004c0f0740c0e02f304a40640c0441012c3002c08040030d829064160280803c0e0c01102004080191102b0d835118190d4230600b0bc262204a05c1102c09068190500a0641802c0a0540709421094240a8021f008048110400a1484e0bc100400f12c141d01a1f81008c1328466030090300b05c160640d0dc0b044100601740cfc = true := by decide +kernel

private theorem low35 : Lower 259 8363 :=
  raise (low34.mono (by decide : 236 ≤ 259)) (by decide) gap6473

private theorem upto35 (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 304) : Good n := by
  by_cases h : n < 259
  · exact upto34 n hl (by omega)
  · exact cover w35 (by decide) low35 (by omega) hu


theorem both (n : ℕ) (hl : 1 ≤ n) (hu : n ≤ 304) :
    (a n).Prime ∧ (1 < n → a n < n^2) := by
  obtain ⟨q, hp, hb, hq⟩ := upto35 n hl hu
  have he : a n = q := hq.csInf_eq
  rw [he]
  exact ⟨hp, hb⟩

private theorem upper {q r n : ℕ} (h : sweep q r 0 (1 % q) 0 = true)
    (hq : 1 < q) (hr : r ≤ 4098) (hn : n ≤ r) (hs : q < n^2) : a n < n^2 := by
  apply lt_of_le_of_lt _ hs
  unfold a
  apply Nat.sInf_le
  refine ⟨hq, ?_⟩
  intro i j hi hij hj
  exact sweep_sound q (by omega) r 0 _ _ (by omega) (by simp) (by intros; omega)
    h j (by omega) (by omega) i hi hij

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem medium : sweep 48091 1024 0 (1 % 48091) 0 = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
private theorem large : sweep 986819 4096 0 (1 % 986819) 0 = true := by decide +kernel

theorem quadratic (n : ℕ) (hl : 1 < n) (hu : n ≤ 4096) : a n < n^2 := by
  by_cases hs : n ≤ 304
  · exact (both n (by omega) hs).2 hl
  by_cases hm : n ≤ 1024
  · exact upper medium (by decide) (by decide) hm
      (lt_of_lt_of_le (by decide : 48091 < 305^2) (Nat.pow_le_pow_left (by omega) 2))
  · exact upper large (by decide) (by decide) hu
      (lt_of_lt_of_le (by decide : 986819 < 1025^2) (Nat.pow_le_pow_left (by omega) 2))

end OMA.PrimorialSums

theorem OMA.solution : OMA.R_OeisA210186_conjecture_1_R2_H3_R1.H1 := by
  intro n hl hr _ hns _ _
  exact hns (OMA.PrimorialSums.both n (by omega) (by omega)).1.squarefree
