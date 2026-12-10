module

public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw
public import CatalanCore.GNV.Witness.SeedMinusUTData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P5R048

noncomputable def r48Raw : List ℕ := raw_nats% [
  0, 1332, 938, 867, 122, 91, 252, 271, 713, 298, 1152, 738, 1103, 197, 556, 1155, 756, 221, 1250, 405, 1280, 1388, 653, 222,
  1427, 731, 1076, 977, 985, 839, 1111, 246, 1099, 313, 487, 1128, 986, 34, 1087, 951, 943, 827, 1003, 278, 336, 555, 1104, 763,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r48Word : ℕ := 0x1000000032b00000094cd00000da1fe0000d192b000093f10df0051b83fe0024c20b29b0dd674b96f47290c94493d2cf4207dd7cd0b2befc207a9d02fb8f7cd7211487495021719f1e4c3a1ed15d00666df12c84d804da59a8f4d1ec71460a25e4231ed4b916e5ff882b82bdaf2c5e0d03117feec6a601b87033c13e8a007b42a9e911d7db6bae0a4824a812b1c91d89d3e5bc6f3444c014ada6bfdd0590c5eb0f4b4614f0a6bb205d751149c790a28efbca22326c7212effca232bd2cc3b60530da4331f36e807f540b3581fee0ca968db6d021f156c3e004c681c2b0008c89cfd0000ca772e00000d3e6b00000089af
theorem r48Len : r48Raw.length = 211 := by decide +kernel
theorem r48Small : r48Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r48Packed : packNat radix (if false then r48Raw.reverse else r48Raw) = r48Word := by
  decide +kernel
noncomputable def r48 : Vec 211 false := ⟨r48Raw, r48Word, r48Len, r48Small, r48Packed⟩

theorem check48 : UTData.cols.map (dotCheck (radix ^ 210) r48) = TRowsRaw.row48 := by
  decide +kernel

noncomputable def r49Raw : List ℕ := raw_nats% [
  0, 215, 978, 170, 21, 1103, 79, 1060, 69, 14, 412, 1077, 336, 1020, 1184, 528, 1012, 1128, 903, 1262, 41, 600, 1276, 193,
  380, 84, 261, 574, 655, 73, 51, 984, 405, 249, 718, 663, 910, 90, 260, 776, 681, 378, 281, 40, 36, 778, 1248, 450,
  610, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r49Word : ℕ := 0x1000000029300000078ba00000b1f460000ac88400007b3cde000450cd96601f93d86830c1cdba4363f9b10434f2217ee27c28aa063e3bc24bf6bfd3d47ffec5aba78acb1cc3f1605fe2bd7be6837d1a8e2a0b1b8db638ad8c5f19718e681f2f1c28e8148f59a0bd31af5ef760864f10733b3664b4f3735444be37f24f655b4f73326dcfc807a1e04c659a5e38a7741e8ae902dd4307831840b8d1342a8052c030e27e12114237dde07c484b45a3043486d2db94baa4726990bc1bf67ee742cf9dd6100372a899ced09868c485839554c9d910abd20154b01b8394e3f003b2c3d7e0006858e2b0000920fc200000994be00000066cd
theorem r49Len : r49Raw.length = 211 := by decide +kernel
theorem r49Small : r49Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r49Packed : packNat radix (if false then r49Raw.reverse else r49Raw) = r49Word := by
  decide +kernel
noncomputable def r49 : Vec 211 false := ⟨r49Raw, r49Word, r49Len, r49Small, r49Packed⟩

theorem check49 : UTData.cols.map (dotCheck (radix ^ 210) r49) = TRowsRaw.row49 := by
  decide +kernel

noncomputable def r50Raw : List ℕ := raw_nats% [
  0, 507, 1411, 501, 489, 660, 767, 1351, 459, 1281, 143, 1092, 1016, 794, 913, 972, 462, 930, 308, 500, 504, 638, 182, 983,
  781, 1215, 703, 1057, 1385, 661, 621, 971, 446, 88, 407, 1380, 146, 916, 1164, 1088, 75, 199, 733, 325, 598, 595, 922, 1221,
  95, 849, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r50Word : ℕ := 0x10000000383000000a7a900000f9f3d0000f4b771000b06fd980063c8befa02e1249fb811d9924c2d5eba430b41b4eda53878ec69cb8075ef168c184f54d6f53f8cfd0928c21f80bc2c5030b217b369f90bb5693ee04999dfd0e2cd40975d33b50dae9a63831476d98e8401d50ae3fe04c4bb8666984db7030bb700938e34f3c4d8de2390953498c17da672bd721ba43abf2b24130364c617e996c8b5eee09ede05fa24c29b7ac3dafd0ab4a19287468c6b878c5ab181573b92de2015d4998faae87e92d767cc6f31410c39906a84f0937de653143b4a660f6e0065fd0274baf5b60054241e93000937fe250000cba38c00000d07020000008ab1
theorem r50Len : r50Raw.length = 211 := by decide +kernel
theorem r50Small : r50Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r50Packed : packNat radix (if false then r50Raw.reverse else r50Raw) = r50Word := by
  decide +kernel
noncomputable def r50 : Vec 211 false := ⟨r50Raw, r50Word, r50Len, r50Small, r50Packed⟩

theorem check50 : UTData.cols.map (dotCheck (radix ^ 210) r50) = TRowsRaw.row50 := by
  decide +kernel

noncomputable def r51Raw : List ℕ := raw_nats% [
  0, 307, 302, 9, 152, 882, 1179, 46, 295, 317, 419, 1099, 1298, 220, 715, 150, 1259, 490, 801, 939, 1218, 466, 621, 1363,
  65, 757, 1116, 409, 581, 734, 263, 812, 1225, 410, 1258, 221, 929, 555, 716, 1182, 891, 760, 601, 1192, 1032, 996, 633, 545,
  160, 1341, 1372, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r51Word : ℕ := 0x1000000058f000001163000001af7e20001b6544500147555b400bf7a41e305b53ea4862482bd721bc7b5e869d6b478ed63b475b1df709f37a5d9555e47c1220dab3c3d58934590ee0367741c99248ec483227697a45778dfb6ff8b0a6be5051e004bb465b833348b522ed4f160790ceee5e584d32d876e59a4c0734d8e1db4faeeadad4901e4dd7453e9ddca3a91b4974e41e856793723d843f17ee71dfe97a1566d1aa07c66d12f0e13fbe1efb96ef62241e85dbcf8b03752887a52525771465d73ba18fc2a72db079b3346c29bc321e60f7ea813986e83fabe418017ac8fdea103a0e05b9f007722a4da000c6ce59e0001028c2800000f382300000089e8
theorem r51Len : r51Raw.length = 211 := by decide +kernel
theorem r51Small : r51Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r51Packed : packNat radix (if false then r51Raw.reverse else r51Raw) = r51Word := by
  decide +kernel
noncomputable def r51 : Vec 211 false := ⟨r51Raw, r51Word, r51Len, r51Small, r51Packed⟩

theorem check51 : UTData.cols.map (dotCheck (radix ^ 210) r51) = TRowsRaw.row51 := by
  decide +kernel

noncomputable def r52Raw : List ℕ := raw_nats% [
  0, 424, 39, 1247, 234, 1409, 128, 523, 780, 499, 423, 397, 588, 321, 121, 374, 912, 1089, 957, 139, 114, 1159, 744, 895,
  1019, 222, 113, 1185, 1287, 943, 387, 1062, 692, 51, 908, 355, 933, 1090, 123, 982, 1195, 1024, 1345, 139, 316, 948, 1092, 198,
  1291, 860, 1255, 596, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r52Word : ℕ := 0x1000000028800000080d100000ce72a0000d9a3bf000a9006060066ebe6c20332729dfa15535bb80c79bb5a18e35bbcd8995c4898005d74cceafb3df8c80a37e8735a2f77fa15c367497a3d8dd371ec3775319fe577f20532d0ef44c119e85ea99d545d245656db2cc35191d536f2f2fa966440bfc219b8c4b1b80e09e3b9ac1fdb9f27d378969001c8493d133ab285f2913d4e2d11a4b9c511a4df9015b227b0fa666dcd29eda327e4deefaa030e7c1d3ee402df01ec60820b14a647a30e83e981e62a6e2ec0643d36996091cbb8372ded622e87bc9caed162c5ef0c929eaec21019de04d2d903e65c358e007df7889e000cea9d0c0001078caf00000f29310000008938
theorem r52Len : r52Raw.length = 211 := by decide +kernel
theorem r52Small : r52Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r52Packed : packNat radix (if false then r52Raw.reverse else r52Raw) = r52Word := by
  decide +kernel
noncomputable def r52 : Vec 211 false := ⟨r52Raw, r52Word, r52Len, r52Small, r52Packed⟩

theorem check52 : UTData.cols.map (dotCheck (radix ^ 210) r52) = TRowsRaw.row52 := by
  decide +kernel

noncomputable def r53Raw : List ℕ := raw_nats% [
  0, 892, 826, 77, 1026, 72, 1308, 336, 754, 908, 1335, 850, 513, 641, 640, 1278, 170, 412, 190, 912, 852, 1310, 1339, 1169,
  402, 597, 190, 43, 642, 459, 658, 1290, 792, 178, 109, 804, 1127, 121, 453, 92, 260, 1266, 738, 132, 996, 401, 34, 72,
  1035, 329, 767, 727, 1286, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r53Word : ℕ := 0x1000000053b0000010d7100001af46a0001c4ddb50015e1c8cd00d45568dc06927361822bb61c9a63f8fc272f7dd13cce8dc8fefd7968034afcf3f158c7a372f85afe7dccbfa545a34c10359ed82cbdf3c84899e206d7d58db57433108e7ae3fb53f422e5eb4e376df04682f2e62959f034b9d24078497dfd698ae9e37712eacfc432272e4fc5f9d39d6ab7d3601bbac012100f07535a352204fc14b7ed721d8613cbff39ebfdcc29eefcf4648690c43be6b0d7995aa61198f12196fb862489b323cf905720954715727c1605982cc764e0a72f496e0dc881bb824b67c484de7eeb89f066fcb3175b846c7703641cbc84006a1621d4000aa62dc60000d938d100000d03930000008413
theorem r53Len : r53Raw.length = 211 := by decide +kernel
theorem r53Small : r53Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r53Packed : packNat radix (if false then r53Raw.reverse else r53Raw) = r53Word := by
  decide +kernel
noncomputable def r53 : Vec 211 false := ⟨r53Raw, r53Word, r53Len, r53Small, r53Packed⟩

theorem check53 : UTData.cols.map (dotCheck (radix ^ 210) r53) = TRowsRaw.row53 := by
  decide +kernel

noncomputable def r54Raw : List ℕ := raw_nats% [
  0, 867, 167, 1129, 1278, 24, 216, 285, 347, 235, 143, 1271, 647, 563, 83, 196, 663, 1097, 1419, 484, 596, 82, 1422, 1013,
  1283, 211, 79, 531, 650, 155, 843, 386, 1155, 441, 975, 1333, 1124, 992, 775, 747, 175, 639, 215, 1095, 1400, 508, 458, 1076,
  951, 267, 1128, 611, 529, 1347, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r54Word : ℕ := 0x100000005790000011e8700001d21610001f18290001872005900f1512276079a2431c8337d1658f12ad2a9e72fe4ecb9a36634e81468149425c5c044c20a53be0aec3b8488aecd9e99cd87eb53ce0f7ff45ed90274cd471a9036f1871dbc8db3862d2eba7e97ceacb1abe0b39425fd32ffd0e00eb2284280f398e1db4e7a21a03817bc9ebe45ff575e42c69d0907fb45db88a16a255cf498592e078a81b60e9e3feb846e95f6ddb6e114f0ad2388c7353acc2be11fcf080bf12fb7958989bfe7e5cec2a8dbc431c474b9aa3493d1c5bb3ee1358f4b0bea0980a4352c16c49cb31dfb8d44065bc5a3972e2521535e443304cfe1775600952cbb80000eb6b6590001218f2f00001018eb0000008dd3
theorem r54Len : r54Raw.length = 211 := by decide +kernel
theorem r54Small : r54Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r54Packed : packNat radix (if false then r54Raw.reverse else r54Raw) = r54Word := by
  decide +kernel
noncomputable def r54 : Vec 211 false := ⟨r54Raw, r54Word, r54Len, r54Small, r54Packed⟩

theorem check54 : UTData.cols.map (dotCheck (radix ^ 210) r54) = TRowsRaw.row54 := by
  decide +kernel

noncomputable def r55Raw : List ℕ := raw_nats% [
  0, 38, 510, 1099, 500, 18, 454, 849, 282, 400, 1150, 627, 407, 458, 1072, 419, 37, 389, 1348, 399, 469, 983, 1042, 586,
  727, 1331, 309, 904, 296, 1277, 917, 171, 856, 571, 324, 1202, 1155, 1201, 293, 410, 1218, 430, 7, 814, 703, 201, 873, 1220,
  1213, 1314, 1150, 412, 691, 641, 860, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r55Word : ℕ := 0x10000000393000000bdb6000013b527000158ba8900115e8cdb00aff896ba05b162dd76279e7ded9aec640b07f3cbcfac2284f2148cf9e24fd6ef3053cea3b82f74453e51ad68008827d8fb5c866ae28b961ca46321bf63a34d45588595cadc21ee1095db186a51e0ed1f4ef84ac7e17e1c940e0879adbdbf4f47180bfeab64bb956f644e8212b4f51172556af1959ae7fa88931eea306b74843eb79e620ba8be1e5c9a8f2cf3beed9417f91afeebb279427365919af21cdfecba1defbdaa2269f931ccb561c5989442d855eafc5ecd0e8afaf631d755282dca34735100dab2a87c84d64c9a32ac38f53a27e46d56a39625e570e1fd0560dbd1d500a3cb0d43000fe04acf0001339162000010e5ad000000916c
theorem r55Len : r55Raw.length = 211 := by decide +kernel
theorem r55Small : r55Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r55Packed : packNat radix (if false then r55Raw.reverse else r55Raw) = r55Word := by
  decide +kernel
noncomputable def r55 : Vec 211 false := ⟨r55Raw, r55Word, r55Len, r55Small, r55Packed⟩

theorem check55 : UTData.cols.map (dotCheck (radix ^ 210) r55) = TRowsRaw.row55 := by
  decide +kernel

noncomputable def r56Raw : List ℕ := raw_nats% [
  0, 1215, 682, 1068, 1263, 707, 556, 1389, 826, 808, 1126, 81, 132, 234, 910, 20, 1323, 399, 985, 295, 1120, 1256, 527, 1318,
  1220, 1061, 787, 748, 1188, 682, 417, 711, 438, 1173, 93, 132, 74, 1200, 723, 307, 682, 1307, 332, 914, 339, 459, 1362, 539,
  664, 281, 672, 304, 436, 1340, 522, 1183, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r56Word : ℕ := 0x100000004d7000001063700001badf30001ebaa25001928cfe90102fa1419088456222e3c49cf39f26e19b2003c90752ed96444efed82ca59922ce517ac0d051d3addfa410b0e56665e18166a9c600856a80a64c508c71c29494a945f75b9c8dec9a408e127153ae01ffc34639d1657f8c9cf4ebfef69aa82da48e83c9459e0aa853e62214f56522f15abcb5842f5b8e767fd556e1ca54abb9096831fcd8d9e10844be445056f00e7e5d3c4fc232ec7acb85162b0f659fb41ee13cc4923a0a2157a33f41afed0cf7cc76ef8009c4ba08d183cd251f58e9030c3c33c9ce552292fcc7858f530535ec1f85e351b4748d464f166cac24526d3926468055c25d36b009f8b4cce000f3ad8270001263fa900001088c10000009e53
theorem r56Len : r56Raw.length = 211 := by decide +kernel
theorem r56Small : r56Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r56Packed : packNat radix (if false then r56Raw.reverse else r56Raw) = r56Word := by
  decide +kernel
noncomputable def r56 : Vec 211 false := ⟨r56Raw, r56Word, r56Len, r56Small, r56Packed⟩

theorem check56 : UTData.cols.map (dotCheck (radix ^ 210) r56) = TRowsRaw.row56 := by
  decide +kernel

noncomputable def r57Raw : List ℕ := raw_nats% [
  0, 416, 254, 710, 695, 1080, 611, 1339, 1147, 1392, 733, 1281, 631, 190, 841, 957, 791, 841, 727, 1303, 723, 325, 1285, 290,
  669, 1151, 113, 323, 423, 1425, 1377, 1289, 960, 743, 222, 452, 866, 979, 878, 1293, 441, 405, 886, 1020, 170, 161, 565, 1025,
  593, 108, 861, 504, 1144, 1161, 339, 440, 209, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r57Word : ℕ := 0x1000000010a00000035ac000005bb6b000068b22d00058bb4ee003b4adea20207913f200ef991f35c5ee570d2660c5b69d4eafc94cf33756066b775d727e84b41d51d3cae0bf3b713d315827abc04b859f28a79ea077fc07ad3cc93c337b16584c77ca985dfaacbb0f5cd15f17cb634017779c88059967316bc098920339f0764341fb4dee11f7725b5e37a7b6659a78d3cce93a460126e4a8db2f571e00ade2a13b0349b82e4089fd8f10433c22348759afa3067306c3d08ff5f9c2a50e9176ddc2499dec5aa026eae537c9b7586f6ad71ecd664ea839be498ef460f22a78a2558d8417b714fa6ef83e61c8459249c94c4b9f0c913e40d212db725294c09b70534ca7b96009d7d6536000f49945e00012c70ea0000113398000000a31e
theorem r57Len : r57Raw.length = 211 := by decide +kernel
theorem r57Small : r57Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r57Packed : packNat radix (if false then r57Raw.reverse else r57Raw) = r57Word := by
  decide +kernel
noncomputable def r57 : Vec 211 false := ⟨r57Raw, r57Word, r57Len, r57Small, r57Packed⟩

theorem check57 : UTData.cols.map (dotCheck (radix ^ 210) r57) = TRowsRaw.row57 := by
  decide +kernel

noncomputable def r58Raw : List ℕ := raw_nats% [
  0, 934, 499, 1097, 857, 378, 687, 601, 1245, 667, 59, 1168, 692, 670, 339, 1201, 229, 985, 1229, 1417, 1305, 851, 1427, 1035,
  662, 1001, 631, 429, 340, 951, 429, 377, 838, 219, 1140, 337, 696, 389, 1185, 1311, 72, 744, 1229, 871, 1285, 1180, 58, 351,
  364, 876, 863, 929, 817, 763, 515, 1350, 1254, 921, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r58Word : ℕ := 0x100000003d3000000d86c000017fdfa0001c0485f00182690710105e0aa9b0913c6ba4543c188bec1b21405b82a77831f112f9d941837cb6496a77ba1483fd80c23bc15d720ee4ddaeb1a2bf894a91dffa92fe909cb59f03bbca5e5aa1d2bb433426561218023db1b50e4ea177febc41c75101cb3ba116e3298a7a208613367ec4dd7e1c9ecf1f31dd1937a93e98a87812d4622b3e9321c8e01adfac55f68c4cda1aee230ef53da19af8271502478cc9b0a504333ead585456b146a2daf6f13db855777b2a01361c2e5ef8900cb637d23b48c533fd4411ba993993bfe7b321fa654a50a379bebc24614a9b7d9befae31429d0257defaf65885a488a2bc73be03cd2a54d40080b158d9600e4b741fe0014c5d8ce00017c1b350000141a05000000af96
theorem r58Len : r58Raw.length = 211 := by decide +kernel
theorem r58Small : r58Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r58Packed : packNat radix (if false then r58Raw.reverse else r58Raw) = r58Word := by
  decide +kernel
noncomputable def r58 : Vec 211 false := ⟨r58Raw, r58Word, r58Len, r58Small, r58Packed⟩

theorem check58 : UTData.cols.map (dotCheck (radix ^ 210) r58) = TRowsRaw.row58 := by
  decide +kernel

noncomputable def r59Raw : List ℕ := raw_nats% [
  0, 1416, 804, 103, 904, 1328, 613, 546, 561, 490, 276, 1184, 963, 1213, 1198, 856, 727, 874, 1268, 1322, 1134, 242, 1319, 1127,
  668, 783, 112, 245, 768, 241, 762, 661, 495, 1111, 785, 1018, 1275, 1027, 37, 605, 648, 885, 421, 52, 1215, 485, 68, 774,
  1371, 831, 1403, 369, 1231, 587, 1052, 391, 516, 1268, 1354, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r59Word : ℕ := 0x100000005850000013e67000023c2270002a3c4bd0024cc935b01933a93000e1f5738396a83a30e65b18ddc187b32e0af61c8a6d5b9ad1762764699c6be540b9347b97fb490dc1ac1b3841e043e8666638cc2a6869093a70cf0aa57635377ed99f873860a3d55f008b72abd2405c99feb6f6221d13b69faed426c086f2b323162e183cda9edb1f093b1d1db206a953d08388f84abada2434a751fbb8c070fe0297b8cd0e5833eac12493c21e35444b5cbdb7c1a2c3379a6b23d0dd38ca702a2ad1d380ebbdeca76e1c8541a7512ababca62c5985b1ee6a0c2c007f4de58c9cd34ce93fdc867f473f3367dcee3f6d387fe8cf6532ed8215c92ed18445863a37fc81c5fc6de44e34d07ed08ea4383a900f806a6ac00160966e800018ad1020000148a67000000b39f
theorem r59Len : r59Raw.length = 211 := by decide +kernel
theorem r59Small : r59Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r59Packed : packNat radix (if false then r59Raw.reverse else r59Raw) = r59Word := by
  decide +kernel
noncomputable def r59 : Vec 211 false := ⟨r59Raw, r59Word, r59Len, r59Small, r59Packed⟩

theorem check59 : UTData.cols.map (dotCheck (radix ^ 210) r59) = TRowsRaw.row59 := by
  decide +kernel

noncomputable def r60Raw : List ℕ := raw_nats% [
  0, 945, 452, 568, 702, 367, 791, 372, 1339, 439, 526, 218, 1413, 499, 687, 938, 614, 1378, 706, 1053, 1020, 1016, 587, 22,
  1357, 678, 1152, 910, 1251, 632, 983, 1013, 1054, 504, 299, 1290, 482, 160, 1090, 773, 142, 258, 486, 346, 939, 19, 787, 848,
  631, 815, 966, 316, 826, 1401, 1160, 1272, 1029, 996, 569, 898, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r60Word : ℕ := 0x100000003be000000d8190000187c580001d420230019d4b47c011f2cf34a0a3763a2014e5a6f84ba0458e11e7b98f5e835e5e3214ab512995ffbca76adf3717df0025ca10fca63eb9a88de223cda55bbf5bc4fa400ab690d93e614df70bff956668368c1dbb2a25e4f78f19083bf1040a9bc81833168e1b1f6c36c21b1fd79bdfe937be560613683daad5db2195b7f9b2aec018bb7e9de5c2c94cd1adae851d5875a1f164ba3a066e5e1c1b7053b474741407cbd0d458d73f1b2362c53efee1619c024335a4e68a74a358357a46abda06d0343ce5bfd5ba8c2b63448ce8a015685c80cdd3b9801783997477197bdccac623ed0077070bebc1ae67c002629f7efb9bd1cb709e8c93e804d778dab1109d76748f2010cadda0f00177143d100019ce13e0000150d00000000afb9
theorem r60Len : r60Raw.length = 211 := by decide +kernel
theorem r60Small : r60Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r60Packed : packNat radix (if false then r60Raw.reverse else r60Raw) = r60Word := by
  decide +kernel
noncomputable def r60 : Vec 211 false := ⟨r60Raw, r60Word, r60Len, r60Small, r60Packed⟩

theorem check60 : UTData.cols.map (dotCheck (radix ^ 210) r60) = TRowsRaw.row60 := by
  decide +kernel

noncomputable def r61Raw : List ℕ := raw_nats% [
  0, 803, 1083, 353, 35, 918, 643, 1229, 851, 726, 460, 781, 531, 1040, 592, 1119, 392, 976, 253, 1005, 584, 1316, 761, 405,
  551, 1332, 141, 374, 675, 78, 1084, 774, 742, 181, 361, 41, 744, 685, 1052, 477, 297, 1254, 922, 992, 1233, 983, 864, 567,
  473, 1412, 903, 796, 648, 1069, 766, 468, 579, 1334, 1053, 370, 446, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r61Word : ℕ := 0x100000001fb000000712000000cf1a50000fb74dd000e249aa900a0996dc405d84dee8c2dec01efe73665961fd128b007412f5dd305dfa81403c948f186048774ec2a01d4998185bdb597a1ae09b4bff3c401dbdbd1d23b2d2436edde5c83599b84b5bae54c1fc3776035c93034044ee3c53626dddb595f5838b46394c834f7a06ba226b6546bf5c3a32de202565d4a926e8f4d115690960dfa595777a52b1e500adebb0dd2698dfbd76ec8b687d495fbaebeb357d2366fe2809529fe51d8d9f2f0c7ee0b570425593d026a5d9e30a00ef67f6acebeae19cbf18684e55c3e5cd2498e54482aa260cd175bad46b26e5afd6d3d5cc34fdb7444a1bbaa2cf4cfbbd66e36b1f2d624d08b360812d48b494dbd77942909f455dfff01117a44350017e04f7d0001a042ed000014beb1000000aa3a
theorem r61Len : r61Raw.length = 211 := by decide +kernel
theorem r61Small : r61Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r61Packed : packNat radix (if false then r61Raw.reverse else r61Raw) = r61Word := by
  decide +kernel
noncomputable def r61 : Vec 211 false := ⟨r61Raw, r61Word, r61Len, r61Small, r61Packed⟩

theorem check61 : UTData.cols.map (dotCheck (radix ^ 210) r61) = TRowsRaw.row61 := by
  decide +kernel

noncomputable def r62Raw : List ℕ := raw_nats% [
  0, 37, 400, 274, 727, 1372, 1108, 1222, 89, 266, 517, 1165, 912, 1248, 332, 1103, 74, 774, 944, 1265, 1108, 792, 1397, 554,
  1415, 753, 1109, 299, 1195, 1135, 1191, 733, 374, 1157, 873, 938, 188, 580, 1212, 624, 764, 941, 545, 93, 720, 420, 183, 1337,
  1111, 78, 116, 387, 1416, 521, 1136, 1393, 1068, 818, 590, 1120, 576, 240, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r62Word : ℕ := 0x1000000012e00000042d3000007d2bc00009ce2a30009245de8006bbd7dbb0412aa7171213fe69934e988d61dfd98a33226f1577d6f6752c89d97f6f58c7d9611613d45f5ac42335965ef5e61596fddd17cb774b4c9754b1f63bf4232240416ba2310d46537f90e7ae11719a9abbf1457c4622b5218cc2a4408dfc4f35499e4c8203bd48ab109b26c1491f79abd74489e3fb366b1dd87398b2aa4cae84554d991345eb41a42fb8fe609a6d04a2972c806b235c5a782cc18d12a55d0dd367782efafaee0638a6f73a7eaa7706125a6fe7823c7ebd20d0ab5bd8f2a0e13fd548978c68ff6f30da15ed281abd0cf9c42420888ca70173d56a459d4a78039ee6bb2043655594bab3cf453349ae491ee3a46c212542254ee5b2c7a0a9fb2703c011e8e95b80018cd183b0001b331bf00001634a9000000b7b6
theorem r62Len : r62Raw.length = 211 := by decide +kernel
theorem r62Small : r62Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r62Packed : packNat radix (if false then r62Raw.reverse else r62Raw) = r62Word := by
  decide +kernel
noncomputable def r62 : Vec 211 false := ⟨r62Raw, r62Word, r62Len, r62Small, r62Packed⟩

theorem check62 : UTData.cols.map (dotCheck (radix ^ 210) r62) = TRowsRaw.row62 := by
  decide +kernel

noncomputable def r63Raw : List ℕ := raw_nats% [
  0, 655, 339, 229, 308, 418, 463, 461, 238, 1015, 863, 418, 1094, 110, 78, 502, 17, 314, 1082, 1424, 571, 151, 640, 1274,
  613, 531, 1283, 35, 474, 740, 1031, 1233, 270, 791, 79, 201, 1096, 828, 605, 817, 1367, 1125, 493, 1119, 293, 264, 1316, 600,
  825, 1140, 810, 820, 1006, 790, 117, 369, 49, 475, 802, 1307, 31, 184, 306, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r63Word : ℕ := 0x1000000017100000052750000099b6c0000bedd38000aff020a007fff4be504c6f8fbaf2680c066110b0ef5bac152a81f1a63e4ef0054b242ad1b22cc3f6785f0189ebd09a2a8fa3a7737a1b3beac4d87ffd7231d9a7241a019c77492a3d800bbadf63327623e2dd9a865435c02f27f000455e10908ab7bba64c6d376eb7445232fe533e0b59d6c825ddc37ed0b3c8901ba81c2b76905fcfb298771a7f674ae7c5913662df0ee0f2010ba80f7bfccaf8727d4bf65d6ae0eec6f1dc116a612ff95fd670b098ef631785fcf1a6afca13b599dca6039248bca351e9843101eead3ef1b6264cc0e224ec2261bb1454b59de2b283f534e290cb86a739d556d9a40bbc72d1207300a904be682249fa8db37ef8a1dd717da8db7171b4663eedc2908fe4e7b7400f814785d0015e314f6000183171b00001367db00000097f4
theorem r63Len : r63Raw.length = 211 := by decide +kernel
theorem r63Small : r63Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r63Packed : packNat radix (if false then r63Raw.reverse else r63Raw) = r63Word := by
  decide +kernel
noncomputable def r63 : Vec 211 false := ⟨r63Raw, r63Word, r63Len, r63Small, r63Packed⟩

theorem check63 : UTData.cols.map (dotCheck (radix ^ 210) r63) = TRowsRaw.row63 := by
  decide +kernel

noncomputable def r64Raw : List ℕ := raw_nats% [
  0, 1374, 223, 1178, 1326, 977, 145, 1165, 208, 496, 771, 1157, 1425, 598, 33, 1135, 624, 799, 397, 1110, 612, 302, 232, 918,
  1010, 254, 637, 522, 1408, 644, 628, 233, 1209, 1343, 248, 232, 41, 368, 1015, 662, 991, 1064, 618, 1416, 1347, 303, 343, 1146,
  793, 713, 822, 1083, 637, 1308, 496, 407, 284, 952, 427, 124, 1031, 1192, 1024, 844, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r64Word : ℕ := 0x1000000038c000000db9400001ac634000227c8330020dcbb5c018ac757a90f3144f3927e2ddea63385765a8570f99749637c3c9ee2233c117f0403bca7bc284a6d6539b47fef68e8c9102ffe7051ed758cb6e51dd078be240c3da2a978a3914ca12a10606dea6570f9179543c84bd466d31034ea45d96572decc21d361cb972eb96a0c482a9c18f0d799dd85653c0d94be3ada2de34a0572d74db59a077f18be4065aed665fdd035d5050d60857d9cf90f907ff99c4f0568cba954dc9b4c0a84a9150c31dc6c56b80d341426a231edc8b161b287eb7fdf59023e4bbc249fad0f96fb568a9317644ae278f753c96ecde077dcb746dd0242111d5aeb987339c90836ceeea140149dc95710b6f67d4d84165c4ec7c342fea37627a0866b3070ab1057120d856b91ca015de80167001cf01c840001e07809000016e9fd000000b7b1
theorem r64Len : r64Raw.length = 211 := by decide +kernel
theorem r64Small : r64Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r64Packed : packNat radix (if false then r64Raw.reverse else r64Raw) = r64Word := by
  decide +kernel
noncomputable def r64 : Vec 211 false := ⟨r64Raw, r64Word, r64Len, r64Small, r64Packed⟩

theorem check64 : UTData.cols.map (dotCheck (radix ^ 210) r64) = TRowsRaw.row64 := by
  decide +kernel

noncomputable def r65Raw : List ℕ := raw_nats% [
  0, 297, 1242, 900, 127, 893, 936, 804, 124, 1215, 849, 1122, 642, 1115, 1358, 103, 952, 619, 730, 358, 937, 1122, 762, 1254,
  263, 1092, 1157, 466, 808, 687, 418, 355, 918, 306, 1040, 300, 248, 166, 41, 251, 277, 800, 308, 144, 1193, 842, 521, 1364,
  154, 37, 861, 603, 280, 488, 155, 651, 37, 1169, 665, 648, 61, 1090, 828, 1102, 273, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r65Word : ℕ := 0x1000000015200000050ae00000a22ee0000d98748000d8971bd00aa19f37e06d90c1f1d3b79bbaeecbc1cf9fb314efe6924b6212d5161aea271963f991863eded0b37d36ea35f28f99b10b5794175fadfe6081ae82dd6cae8a29677bd38b2544fcb73c7fb7066cd5817caaeecad03df2b59e46541a2e8d9d2917d5014386c5d74922a2d18738fe8a8dbb402b94018c9bfe6ec39ce2aa1da25dfa60595ede0123e3106cf4213bdf0c4a3b3ceabeb8fb4c55a32028ea8022ac8d87cbf4c64281f3ec5f241c582bdca2b4a9e719f2e5e999919e59d5f02e1bccb3dd26025ce32d009b0a56509c35bb0612b1ed55cfc12d6fb6289efca4a08918be141c09c6455826650408ff61760c46f5efb0df93ed780f4e623d94f2c043ee23ed08a55c9d83995cea86304fb6ff70b90b86109012363491600179417e3000184df460000130adc000000a239
theorem r65Len : r65Raw.length = 211 := by decide +kernel
theorem r65Small : r65Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r65Packed : packNat radix (if false then r65Raw.reverse else r65Raw) = r65Word := by
  decide +kernel
noncomputable def r65 : Vec 211 false := ⟨r65Raw, r65Word, r65Len, r65Small, r65Packed⟩

theorem check65 : UTData.cols.map (dotCheck (radix ^ 210) r65) = TRowsRaw.row65 := by
  decide +kernel

noncomputable def r66Raw : List ℕ := raw_nats% [
  0, 240, 1086, 1406, 1095, 738, 735, 321, 5, 615, 1204, 1289, 7, 249, 118, 63, 1106, 873, 592, 1291, 522, 942, 1357, 493,
  1307, 676, 548, 595, 642, 1223, 589, 656, 1199, 1172, 1225, 1033, 640, 361, 1176, 1417, 1055, 215, 1037, 320, 157, 609, 863, 1099,
  1149, 1299, 658, 439, 1389, 137, 587, 1247, 899, 424, 292, 789, 375, 800, 287, 1388, 411, 716, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r66Word : ℕ := 0x1000000030e000000bfc8000017d86c0001f63223001e9c29ee0178ced7c80ee04873297ee31bb0dba3fcd5e17861d0944b16e7b4b218041065ff872166bc2d76b899fddfd2fa7d0aa21b8c29b95f3176e3058751f9109c44441131a14779a91649c8a83b275142847ef96d744e3a0054badeeded452714b99431ed6fc5e91aced26e66385d5a40b5080698735f1f59cbfbce1c7e69f54528b975394c26b934963a35ed29bf56e1ca1cda16f4097d898b2c6d0e5ebdcb2de8394f9d4f0115e9a065d347b47e95d703ccf8cc6a46fb611aa6bcd2291d7e7986a40ed1d6c7aedc4909dc975684c39e153ce15469535892d0a60daf7a6a67c6bbb5559e43adec7422d3aae3fc54c6f9dba23ad2ff61629119f74abf9df7ca345725d64446dd4ab4b95e66a33da5c06e7f5f9e4b620f0837262b0180325e10001f909dc800020bc949000018f1b1000000c128
theorem r66Len : r66Raw.length = 211 := by decide +kernel
theorem r66Small : r66Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r66Packed : packNat radix (if false then r66Raw.reverse else r66Raw) = r66Word := by
  decide +kernel
noncomputable def r66 : Vec 211 false := ⟨r66Raw, r66Word, r66Len, r66Small, r66Packed⟩

theorem check66 : UTData.cols.map (dotCheck (radix ^ 210) r66) = TRowsRaw.row66 := by
  decide +kernel

noncomputable def r67Raw : List ℕ := raw_nats% [
  0, 856, 1113, 1303, 252, 835, 1363, 1141, 1086, 627, 1366, 1406, 599, 1135, 741, 1105, 1403, 1131, 285, 301, 683, 1341, 611, 890,
  379, 1121, 550, 358, 529, 1144, 498, 307, 213, 489, 1182, 784, 830, 759, 186, 1145, 466, 1188, 1147, 386, 1060, 73, 926, 935,
  695, 1361, 1012, 844, 1428, 1133, 1009, 577, 515, 168, 483, 668, 306, 391, 229, 544, 246, 157, 485, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r67Word : ℕ := 0x10000000228000000864a000010c3b900016393100015d9cbe5010f4f5fdd0ace54797c5cfed482a4b133d24c7f729195592113b4d31c35003a70a985dda5f3185641351de6b0c343d156c7532be4d86d36f297c409a25fe07a0fc1a64c43d86a0d6522a1b95967de68887bf1e94de4d6d5d6c0283dd2fa76499695b753b10625c8c407755da74f5a94e1e3f1efed2f12ed98290bff41c3564b97143315174ce409e32b3c55126311b81105a4db7dc82f6752e52f2740a4b566e48c7a0800fae3ad41b031a80728da6aa09f548a4df99d192bc7b5934024f40cc5facd41ddbf5c960c5e4383eb43c98b2c42c0f7aee5385bf694593f7fdbf37b01ca948bb8b8a0482f34fc076ea77848dccb50f2b6da8d5b1e516f5c8b5620171b6dbe45e76f4604562a1edefe12e7d869bee66865364b810ca51f11ed014b23d5ab001bc88ddd0001d64d2100001731e2000000c530
theorem r67Len : r67Raw.length = 211 := by decide +kernel
theorem r67Small : r67Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r67Packed : packNat radix (if false then r67Raw.reverse else r67Raw) = r67Word := by
  decide +kernel
noncomputable def r67 : Vec 211 false := ⟨r67Raw, r67Word, r67Len, r67Small, r67Packed⟩

theorem check67 : UTData.cols.map (dotCheck (radix ^ 210) r67) = TRowsRaw.row67 := by
  decide +kernel

noncomputable def r68Raw : List ℕ := raw_nats% [
  0, 905, 646, 362, 1013, 1063, 1120, 260, 376, 1303, 679, 20, 860, 825, 244, 386, 1191, 510, 1225, 999, 1346, 568, 313, 30,
  1065, 789, 811, 444, 534, 391, 627, 260, 213, 613, 166, 864, 961, 1167, 25, 560, 125, 400, 1233, 939, 252, 520, 60, 1328,
  1344, 922, 1212, 1400, 562, 1005, 937, 290, 123, 771, 1215, 596, 755, 620, 682, 1279, 1283, 570, 940, 1312, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r68Word : ℕ := 0x1000000056400000163f200002dfbb60003ead03a003f33573f0323c9cd2b20c4ff47d8208f342dee8bc1165f6fa71326f2e0628873567ed41eca57417e1260c31f7cbe6bd6b3da3f7b4786d8bbc233245180b5b607e5fd080749c952e91038936ba75a4d4084fccfc767cef7a06f1c1c234dfb7f33c668d64fd81d29441f37e8b3bab22d49caa4ec4016ec4bc53927cd77a5ee0dd57d72e9932394d6142a292c24e3244d66b17ed7aadefbcf0737edf521e8684f890544b9b3518768471f40192c8e1614652a0554dd7010c199cc2bad8e1309f8a902323758ae32015c96f67bcb65845174356bd69963ea9f24d667b5f049a17d0ecd26ea7d13c09f3cab1a12df9b37c124ec8aad316ed68bb62e2c92cdeb3d3527964c73b065bbf5401fe415681c9e2433d7cfc353406614077da1fb05c74025ae111614ccb352020e1fc8860027e8364d00025d059200001a3aaf000000bd1a
theorem r68Len : r68Raw.length = 211 := by decide +kernel
theorem r68Small : r68Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r68Packed : packNat radix (if false then r68Raw.reverse else r68Raw) = r68Word := by
  decide +kernel
noncomputable def r68 : Vec 211 false := ⟨r68Raw, r68Word, r68Len, r68Small, r68Packed⟩

theorem check68 : UTData.cols.map (dotCheck (radix ^ 210) r68) = TRowsRaw.row68 := by
  decide +kernel

noncomputable def r69Raw : List ℕ := raw_nats% [
  0, 1058, 409, 90, 696, 430, 258, 1014, 385, 1426, 309, 239, 1097, 1006, 465, 322, 340, 282, 1342, 74, 154, 1169, 377, 1278,
  523, 833, 917, 1142, 1312, 831, 978, 122, 455, 289, 1128, 656, 290, 966, 1028, 272, 291, 329, 328, 311, 1050, 303, 736, 176,
  794, 1041, 1277, 1356, 164, 487, 1279, 411, 964, 1021, 966, 1369, 756, 198, 426, 141, 569, 1180, 1308, 420, 1178, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r69Word : ℕ := 0x100000004df00000143b600002a320e0003a1861d003b38ef8002f9f8cd6d1f7297fbde188341fccf6bb3b822739e2692bb431e7c15949d068edfbf2a8fffaed7172c4fee391c6667c4dae11692ac425301b8e011a134e9045c48c8c95461cc5bf641e2c4dbb0bf357da07316322da0db820d25803724fff935694cda2c8c3d7d065f0fdd61be7ca39fa8fa5ba75abf0a0a6d8b48700dd7ecbfd605837c0dbfdfdb7a995b35b07cd5c1a42185ed44c6b0055281c126f12d30e20edbccf84fae74ee37cb453fecabfad8ee1347e7a4dd7ef8ff6e13d01e4d3370d06951531d74f6117beb06e9a40b07bd9b0974f59b84888ccba3c0492e129f7820140b1bd8baff0937954494399f35bde288050aa6f80ad5352bd29a0d4ad43a65730daecd7849925d35d22b8ea4b12c22d4384cb3f05a280b2b5804d4c5c9320e8115bc0cd37f0202a2dded0026f001db00024ffe0c000019ce27000000b6c8
theorem r69Len : r69Raw.length = 211 := by decide +kernel
theorem r69Small : r69Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r69Packed : packNat radix (if false then r69Raw.reverse else r69Raw) = r69Word := by
  decide +kernel
noncomputable def r69 : Vec 211 false := ⟨r69Raw, r69Word, r69Len, r69Small, r69Packed⟩

theorem check69 : UTData.cols.map (dotCheck (radix ^ 210) r69) = TRowsRaw.row69 := by
  decide +kernel

noncomputable def r70Raw : List ℕ := raw_nats% [
  0, 1269, 893, 1378, 684, 38, 23, 1054, 1067, 428, 635, 479, 626, 2, 526, 1188, 1069, 1342, 292, 153, 691, 843, 206, 1230,
  1412, 1180, 120, 272, 1253, 77, 1298, 1002, 1164, 1022, 1092, 186, 681, 897, 964, 917, 1159, 46, 1182, 622, 364, 188, 654, 1067,
  1078, 580, 1076, 782, 959, 928, 577, 153, 579, 147, 1349, 1140, 77, 268, 932, 630, 278, 694, 1082, 359, 724, 136, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r70Word : ℕ := 0x100000000ce00000030eb00000675db00009444960009f18c1d00873a1cfa05e87ca86637cec83067c607e777269de9b6c5d66d58880954cb4cd959e0c850e93ea76bd80f03c05cf78f4b476a9def7142057fadbfbdd2fc2b94d1aff68f2f157c1531edd46c208e70e1b6f62a3a2579cb26aa8becfd09143077f54a3091fa98b1798e38f8477abd1a9d8dac10787029ca99550ccf1c5617831925ce33a4162d6010be29e7d6d9e246cc85777c792370a9cdfae33920549bb02defbd6be02455cc1c47a196614cc56326182a8c69e7d926678edcdf55d215a94d87eee032bd4b18b7f9485fdb60f4f635024d94dcea6b83bb3269e5e1fddf9409349c2e2a9824ec8fa8a452d71ac91e2df469ca66b136d19d667fe305032f056e103b327d47333f67568676bc17b411e6ded4a4715bef4f3c5dea3df46012c165c2b1a80aeadd2012c6d4d57001c6df775800237b2870000230b50a00001993fd000000c138
theorem r70Len : r70Raw.length = 211 := by decide +kernel
theorem r70Small : r70Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r70Packed : packNat radix (if false then r70Raw.reverse else r70Raw) = r70Word := by
  decide +kernel
noncomputable def r70 : Vec 211 false := ⟨r70Raw, r70Word, r70Len, r70Small, r70Packed⟩

theorem check70 : UTData.cols.map (dotCheck (radix ^ 210) r70) = TRowsRaw.row70 := by
  decide +kernel

noncomputable def r71Raw : List ℕ := raw_nats% [
  0, 280, 851, 357, 1273, 523, 1178, 836, 1213, 1285, 223, 975, 1290, 63, 956, 242, 415, 156, 1346, 1107, 701, 604, 769, 709,
  1003, 243, 523, 1195, 1201, 1223, 305, 511, 799, 883, 228, 985, 1094, 599, 1113, 203, 731, 642, 46, 1235, 10, 146, 363, 412,
  664, 249, 1147, 90, 98, 1206, 366, 740, 156, 1215, 259, 1227, 41, 1031, 60, 1140, 668, 476, 1192, 534, 687, 827, 1348, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r71Word : ℕ := 0x1000000058b0000017d880000336d550004931703004d1fbf130401b821f02bc30f1b969393da3dc886e76dcc971ab19f039b752ab340271d054f7f41eaa9e507635f132ad33f01e76c2bb37ec38664dbb98c8002070054651dfa917f7321cbb66d121e57d92ada6039cc33dea3b7228269e06f0c7860bc89d0869c4a9c8f91aace598fd20cbe2c2d769199b8e0a8175c3b2114f182bde930c2b7c031a46444ad376a0e025ec1481a838a4b32bae82c88143f567af437bf0d5f2e9cee5358890f2a0cc654b57e9cbaca54e567f4d3024285d6611cc278f0b5ccea6f4908e8fcffd07aa906a5eb3e72c9730532df81608372f264b0bd6bca37b8dda69c773639b73b3ef3db55563fbacffaa6fc9b8015250cfbcab7eabe5878128603b4ad09ef6c03aee7a5715b2ef37390390171cb5df268d5ee21956599bd6919345929df4220e577f787401811fe96ae0221214e3b0027a5678b000249ae2c0000196cfa000000bd53
theorem r71Len : r71Raw.length = 211 := by decide +kernel
theorem r71Small : r71Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r71Packed : packNat radix (if false then r71Raw.reverse else r71Raw) = r71Word := by
  decide +kernel
noncomputable def r71 : Vec 211 false := ⟨r71Raw, r71Word, r71Len, r71Small, r71Packed⟩

theorem check71 : UTData.cols.map (dotCheck (radix ^ 210) r71) = TRowsRaw.row71 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P5R048
