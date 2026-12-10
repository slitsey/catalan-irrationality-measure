module

public import CatalanCore.GNV.Witness.SeedMinusBRows048
public import CatalanCore.GNV.Witness.SeedMinusUBData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P4R048

noncomputable def r48Raw : List ℕ := raw_nats% [
  235, 810, 626, 188, 727, 508, 135, 623, 733, 426, 1067, 1193, 1384, 1224, 1212, 947, 475, 478, 864, 1243, 1095, 251, 621, 916,
  1318, 1120, 831, 1415, 380, 1406, 287, 141, 1217, 1164, 228, 679, 629, 528, 1292, 828, 1318, 628, 1376, 286, 262, 249, 50, 1280,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r48Word : ℕ := 0x10000000530000000ef9a0000156a85000140a205000dc5579c007679663e033e1f644d13052ed8595f479b3a8d9dd32b75f428cd2a9b9bc889f4938a93bb34a55c2e0cf03bddd33f0fe55d28dd6d3f66a9c643a003ca2c14654431b10667859e237b0b2dfa85bef6818706746afb8b94c5ffc8c8df99ed4f5704a1372e26627d11e00f4b356bd0f0e72c6587b133407359ab44dd4f073e598a7b8e669f6f5f70a1941a84b9e794aacb58393e65844561b0bebcfea99c84876340a90136e6ddbc6afbf80078b5bea93a7ad88c0b0b98b5171001f867239d00480473bd00086a39d90000c6199000000d62f7000000901e
theorem r48Len : r48Raw.length = 232 := by decide +kernel
theorem r48Small : r48Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r48Packed : packNat radix (if false then r48Raw.reverse else r48Raw) = r48Word := by
  decide +kernel
noncomputable def r48 : Vec 232 false := ⟨r48Raw, r48Word, r48Len, r48Small, r48Packed⟩

theorem check48 : UBData.cols.map (dotCheck (radix ^ 231) r48) = BRows048.r48Raw := by
  decide +kernel

noncomputable def r49Raw : List ℕ := raw_nats% [
  972, 710, 28, 896, 1111, 1136, 982, 549, 498, 267, 1038, 527, 1269, 1130, 909, 438, 462, 391, 1291, 1364, 945, 170, 524, 928,
  1052, 820, 125, 333, 895, 4, 677, 1046, 90, 84, 852, 799, 1155, 765, 779, 776, 964, 149, 1001, 813, 994, 1032, 573, 579,
  16, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r49Word : ℕ := 0x1000000004100000009db000000fb020000116c8d0000e5a1b20009343cd0004c43f03a020c79cdd50bf08835873bed981bb40667b2c080f4b521035791cfdc576aa860aff4c21c86714fcbae352e1920d7fa3390b5cd861fa2c9d29b8ecfa201b2d2cabf5ac1a514f7fd4eff7d16e414f740af63afc27554d3953f9659cce687be895cf347c95c26ed9eb6ca3cfe296117f3c121b5c9b3a56d6da4896cdad653c50684510e86ee816da84a42dc5bf37d19491301ea68a7b31780551bb64976efbc9f7b7cec13846526da7334314241c311880ce0680eb6022174ccdd004b4fe32c0008729e6e0000bde31700000c54a1000000885d
theorem r49Len : r49Raw.length = 232 := by decide +kernel
theorem r49Small : r49Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r49Packed : packNat radix (if false then r49Raw.reverse else r49Raw) = r49Word := by
  decide +kernel
noncomputable def r49 : Vec 232 false := ⟨r49Raw, r49Word, r49Len, r49Small, r49Packed⟩

theorem check49 : UBData.cols.map (dotCheck (radix ^ 231) r49) = BRows048.r49Raw := by
  decide +kernel

noncomputable def r50Raw : List ℕ := raw_nats% [
  693, 1379, 293, 5, 1181, 326, 281, 476, 1355, 1329, 820, 292, 1357, 837, 1236, 379, 1426, 1163, 921, 875, 1094, 1159, 1185, 969,
  1305, 134, 1003, 857, 234, 150, 1007, 179, 952, 312, 420, 286, 1173, 84, 568, 1203, 3, 163, 1202, 1130, 1173, 470, 1119, 431,
  740, 1358, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r50Word : ℕ := 0x100000005800000010b9b000019374f00018e594c001211e77f00a45d995504c2ff77211d991523e49d50ecced6d5eb357d427eb8ee3f95536915b509c687d10b71a7fcfae44f3f4a718e03868ea931b06bbbd42432417400a73651d5d1089f3beca57946491cb0021c4bb0b4f9877639cab5decdd42072b75476471b253da0d4ed1d291764a0d3c267f6930bc0861f4ec7b6d1535ddd2079620445f510745154dc9d0c3bb316df6e2fe7ce6464130420abae7034c15b27690ce4012bd4f6dc51a8bee7f8e9c4fc6f1b93ef81c2f0effde71d684788d69112f374e4d902f0635a210061c44cab000a6629940000e0759800000e30d20000009720
theorem r50Len : r50Raw.length = 232 := by decide +kernel
theorem r50Small : r50Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r50Packed : packNat radix (if false then r50Raw.reverse else r50Raw) = r50Word := by
  decide +kernel
noncomputable def r50 : Vec 232 false := ⟨r50Raw, r50Word, r50Len, r50Small, r50Packed⟩

theorem check50 : UBData.cols.map (dotCheck (radix ^ 231) r50) = BRows048.r50Raw := by
  decide +kernel

noncomputable def r51Raw : List ℕ := raw_nats% [
  729, 452, 1056, 176, 759, 558, 368, 933, 1273, 263, 245, 1100, 163, 1134, 1372, 471, 1002, 375, 1353, 428, 1267, 25, 1046, 288,
  739, 641, 230, 1053, 317, 991, 378, 840, 167, 1381, 101, 1286, 927, 1038, 1094, 1071, 1340, 1092, 43, 679, 545, 647, 1139, 1135,
  355, 641, 351, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r51Word : ℕ := 0x100000001920000004c0a0000075d0400007891330005b06fec0035f0164801a17ed7f60a974d080e3ade8ea6611c5857ed05b7b059a8a9c968297579fe4734c8412dc5be9b7bb52218392518f17b2b649d4a4ed10600ce82fc7135d23bf0456ab282e7bdd2e6a18b10fec786a4272907954cfa5e3f52704f7f490aca56de91767747935366c84587dafdcce0ddffb578b6ec0c3059f30c9ac1eb937c93ce150b1a263d4ae2a49dc8c62476afc77ed978a5914983a0732cc57cac5688b7006523c2b1a28f05fb80c65270448da2c12926a38fe28cb84694671e70eafe1321cbeb4103084980ed0066e1830c000b12795f0000ed87a700000e7f0d00000090c2
theorem r51Len : r51Raw.length = 232 := by decide +kernel
theorem r51Small : r51Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r51Packed : packNat radix (if false then r51Raw.reverse else r51Raw) = r51Word := by
  decide +kernel
noncomputable def r51 : Vec 232 false := ⟨r51Raw, r51Word, r51Len, r51Small, r51Packed⟩

theorem check51 : UBData.cols.map (dotCheck (radix ^ 231) r51) = BRows048.r51Raw := by
  decide +kernel

noncomputable def r52Raw : List ℕ := raw_nats% [
  88, 970, 1069, 689, 186, 806, 867, 1122, 716, 880, 598, 677, 226, 45, 150, 1170, 112, 410, 172, 942, 533, 1305, 8, 869,
  1350, 1275, 1301, 1419, 732, 1416, 1354, 384, 1405, 1261, 634, 762, 1349, 363, 1218, 527, 1427, 26, 984, 604, 960, 374, 532, 854,
  41, 949, 743, 507, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r52Word : ℕ := 0x1000000022f0000006d1600000ac8400000b3d5f50008a437c20053728d06029220a2bc110476adea607240cb3ddb1d2e747a0a80f1a8fcee74ca070973c65bdb7eda89062e5e19ebef2a00bf7ac5fa7c181ecbb1e52d778ffce977985222e20b00b9c331ed2a059dd0e2311683178aa160b7601ea7cf19b91737c1ecd8f6c858a1baebcd3945804a7494d0b9046f7fdf8532da659a8a02ce4b0ac8db2e5c9c349993c86ac46c1e84483b972f80e7571bc469680297004c1c6720ac11820867628aebceed1d250c6aa2463458eaaf916940c02c8504dc2a29463bd466731ad0e35214eb0a0d690345f92e35006eabc4d9000bf9240c000103105600000fce1200000099c2
theorem r52Len : r52Raw.length = 232 := by decide +kernel
theorem r52Small : r52Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r52Packed : packNat radix (if false then r52Raw.reverse else r52Raw) = r52Word := by
  decide +kernel
noncomputable def r52 : Vec 232 false := ⟨r52Raw, r52Word, r52Len, r52Small, r52Packed⟩

theorem check52 : UBData.cols.map (dotCheck (radix ^ 231) r52) = BRows048.r52Raw := by
  decide +kernel

noncomputable def r53Raw : List ℕ := raw_nats% [
  95, 469, 57, 1137, 1213, 1218, 311, 616, 522, 400, 1407, 1007, 997, 85, 665, 459, 114, 1203, 81, 623, 726, 944, 37, 270,
  409, 1064, 1172, 302, 862, 797, 411, 753, 59, 681, 58, 147, 935, 380, 441, 1088, 10, 454, 46, 368, 1121, 99, 925, 1031,
  171, 669, 260, 870, 191, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r53Word : ℕ := 0x100000000f40000002f94000004e72a00005602ec00045a9d42002c44268f016f170b6e09f7535cea3b386168d931796f3e92684e5c4fb5bc5268fe661b0951c73e8c3f2f87bfc8ef64190340c6d13dce19b82d01c851ca0d502cfcee4a1f989f34643c3750c12d2a25fb859b15c52f7e7add3c14246a21b76d9bc400d7185111f05213f54d66820d152632ad07cbde18e71cce9001b9e167fefea8df85acd73c404b6389d400a3fe160ba9ee416494ac2f6053e112375ee70ef60ba9521bfc690fb08da76a60f0035d9d27a08252cae7d594ecd33f924efda15c01f50db6a2d59c698832f32d1266cca14502bf15855700581f3aba00090a58090000bb7e3800000b63fb00000076df
theorem r53Len : r53Raw.length = 232 := by decide +kernel
theorem r53Small : r53Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r53Packed : packNat radix (if false then r53Raw.reverse else r53Raw) = r53Word := by
  decide +kernel
noncomputable def r53 : Vec 232 false := ⟨r53Raw, r53Word, r53Len, r53Small, r53Packed⟩

theorem check53 : UBData.cols.map (dotCheck (radix ^ 231) r53) = BRows048.r53Raw := by
  decide +kernel

noncomputable def r54Raw : List ℕ := raw_nats% [
  917, 513, 602, 412, 589, 1016, 1397, 819, 1011, 632, 459, 413, 1397, 1118, 126, 315, 1057, 686, 744, 203, 1102, 1308, 619, 1038,
  1299, 1093, 257, 568, 511, 191, 412, 903, 125, 13, 503, 1229, 122, 275, 368, 181, 205, 850, 1187, 716, 604, 582, 528, 415,
  931, 53, 591, 447, 793, 511, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r54Word : ℕ := 0x10000000235000000727b00000bc2550000cbe2b3000a300bd1006656b0db0347fe3703169dffd5bf859037adb5ae13d66d911e15ad9d6db00425449130e83ea06f2b20f40d34b3073b218c5ca3b5635b84fcb0efb12c21f86256cea73100ce179804e43da23217fc6dd6ffce12f6d28e2eb6ff39a298ac0ea378f1675653d2397cac0a8689ab092f2854b96c77a721a910150fb87a8e711ce665198febfdd39d4e3bfc2835da7c55df6ed1db4831d890da07175eccf000c221a05643b027e07d0da7c036bf017b1076d9511aea3a9ab17fcc8eeb8d2b5ab13788c39b2a67dc34ceb3624092c8870bb1ee4716eea0b8fa0355e558c600686d6459000a7c03ef0000d62d4900000ced32000000888d
theorem r54Len : r54Raw.length = 232 := by decide +kernel
theorem r54Small : r54Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r54Packed : packNat radix (if false then r54Raw.reverse else r54Raw) = r54Word := by
  decide +kernel
noncomputable def r54 : Vec 232 false := ⟨r54Raw, r54Word, r54Len, r54Small, r54Packed⟩

theorem check54 : UBData.cols.map (dotCheck (radix ^ 231) r54) = BRows048.r54Raw := by
  decide +kernel

noncomputable def r55Raw : List ℕ := raw_nats% [
  258, 931, 1208, 88, 14, 617, 480, 507, 429, 989, 32, 1339, 124, 1165, 155, 549, 406, 1087, 1267, 271, 1278, 1097, 403, 496,
  999, 320, 1338, 364, 1204, 131, 552, 9, 245, 785, 711, 170, 21, 1097, 569, 464, 483, 129, 302, 647, 172, 99, 129, 1170,
  622, 288, 286, 357, 1311, 306, 664, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r55Word : ℕ := 0x100000002cf000000930f00000f2a9c000107fe74000d4179240085fce5cc04543acd531e1d40031cb3be8c9b88a699659309bbd1c2f54c41ea140b5cb2bff0e5306eef4bd42ce9dc6f556558b1fbc01426c09e266981340040b94a227fd2ca29a029bc1536fcf9decad712230f19fcb2536a60751e9a63ddefa00ba3b77012c0d4660eb3778c5a8c03dbbfab10413363f79837e784be510273681cdebba64e1c518c51e6ec4724b0318ec4da8fedcd98902aa3a85daf0b64bac951a7452a65e9bed9ca1245761446d18b3287e43b99075448e29b48818e9738fad9053f0077147ac081bfcd5227e51872de9814b52dbc18e8974f88038034093a006a3c78c0000a62d4640000cf8b1800000c3571000000799f
theorem r55Len : r55Raw.length = 232 := by decide +kernel
theorem r55Small : r55Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r55Packed : packNat radix (if false then r55Raw.reverse else r55Raw) = r55Word := by
  decide +kernel
noncomputable def r55 : Vec 232 false := ⟨r55Raw, r55Word, r55Len, r55Small, r55Packed⟩

theorem check55 : UBData.cols.map (dotCheck (radix ^ 231) r55) = BRows048.r55Raw := by
  decide +kernel

noncomputable def r56Raw : List ℕ := raw_nats% [
  1409, 601, 295, 404, 1053, 984, 887, 196, 313, 908, 1218, 746, 1072, 598, 633, 1428, 348, 252, 1041, 1284, 1107, 211, 978, 1125,
  1077, 520, 1174, 807, 1369, 285, 186, 1025, 993, 559, 1357, 934, 198, 809, 654, 1408, 716, 888, 1071, 1094, 1103, 1261, 383, 1172,
  1139, 656, 334, 1292, 1104, 304, 852, 1130, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r56Word : ℕ := 0x100000004a2000000fc1e00001abc120001dcd37400187ca7ba00fcd1289c0855d573be3b1f89958f679b0712b770728206c1b79e852dcf256479e4d5a9bac8d7ff41fe1b72924f6ca1a65bfb064dae9d9d94ca4d40afece402d238800b960a64246756c7b1f5184d4b2b0c27e1b3e4ddc4f9f7137ec00db78837f291370ad15a79a49eeddaaa691fb09c7e9914fd0f27b904301d47613fec129d3d0240fd2501b8b361ad44995b9bcae9a13819e8d3d71baef77e50ce9d841f6f6e4c5137ab978987244a773c83a049435661f541402fa77b8f11bf385777c98234c946776a787d8452de4aad97347e3830168b530d05248932d6802fcef3404706b24e49e600c9916009001355aa9100017374300000145c45000000b762
theorem r56Len : r56Raw.length = 232 := by decide +kernel
theorem r56Small : r56Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r56Packed : packNat radix (if false then r56Raw.reverse else r56Raw) = r56Word := by
  decide +kernel
noncomputable def r56 : Vec 232 false := ⟨r56Raw, r56Word, r56Len, r56Small, r56Packed⟩

theorem check56 : UBData.cols.map (dotCheck (radix ^ 231) r56) = BRows048.r56Raw := by
  decide +kernel

noncomputable def r57Raw : List ℕ := raw_nats% [
  1393, 1022, 477, 1104, 183, 53, 255, 1285, 893, 155, 274, 1070, 218, 8, 991, 1134, 947, 1069, 766, 846, 372, 808, 216, 1292,
  1062, 290, 210, 59, 496, 47, 1366, 414, 612, 1248, 194, 25, 428, 207, 111, 742, 593, 372, 912, 750, 274, 1, 593, 538,
  1281, 415, 432, 1364, 390, 1049, 432, 451, 1025, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r57Word : ℕ := 0x1000000043a000000e837000018eae50001c22aaa00176f3ad000f56d8eff083691603d3b2b14b4d16dbc7e74a3b1a90649f0893a3d55ef752d7be32ae5c18984af262b545fbfcd62723807aa2496f4c9f71b5345283b981c200a5d8c5a48c0c4cf272f0314d7ce6e0c56eb0e9b7b58fa72c7bce5f7e8f7622b8897f2e5391a63aeff45dc457b68dc9a398c177c13f30330fbdd7ad78c20a82d19560b59137b6e27cc725c85b59888984cfa48237994e8a22ef9a1e5dd60c35b0de3959ff70e46d5ddcd28fddc25b501945ab144de3d672433d5e0b753bb05b388d2fa024d931c1671362d89000d4bf96bb49228739740abfee3c6e306aba80ea2294454e57a058aed7f8b009fb27106000eabc60400010fa23300000e9c31000000898f
theorem r57Len : r57Raw.length = 232 := by decide +kernel
theorem r57Small : r57Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r57Packed : packNat radix (if false then r57Raw.reverse else r57Raw) = r57Word := by
  decide +kernel
noncomputable def r57 : Vec 232 false := ⟨r57Raw, r57Word, r57Len, r57Small, r57Packed⟩

theorem check57 : UBData.cols.map (dotCheck (radix ^ 231) r57) = BRows048.r57Raw := by
  decide +kernel

noncomputable def r58Raw : List ℕ := raw_nats% [
  1289, 1403, 1419, 990, 1098, 636, 326, 754, 1003, 768, 164, 347, 1247, 1296, 698, 72, 351, 811, 422, 1242, 1377, 277, 1331, 505,
  316, 886, 285, 468, 590, 770, 1304, 865, 1298, 1199, 773, 248, 1315, 199, 1368, 826, 1229, 1241, 670, 222, 288, 601, 904, 198,
  501, 469, 302, 372, 1209, 396, 1405, 75, 261, 258, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r58Word : ℕ := 0x1000000013c00000040ec000006fa6300007fe1940006ca3d490048c10ebd027f0648511277c3fa4d75685e795a8b39daaf99757b15327e66864707c771af6633f67961b52f41cadac54001e6930cfbe6587ec0ae5c88b01fde93546690cf990df26786ac661451601b448a2ebb865b47c7ec4a1be5d872887f3525cbb6f7ab9ba2bc0a67593ef6cbb5dfacd21d3276efc97572b2e1c00a0173be10a436da3d79970df8948226c57164ad2dee3f62732a99cc8e684e902a37082bd90c0d60ac50b836247a1d59f922794c2756b0336f576a1da6000eee25abafe810574a75914c2c04ef48703f5921353f25466ec32f6fbb06bfaca4f5ee85d58ceac620b69b25f716a0a9054b34d2aa009fcc4ee8000f7f49b400012f6aa00000111f4a000000a882
theorem r58Len : r58Raw.length = 232 := by decide +kernel
theorem r58Small : r58Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r58Packed : packNat radix (if false then r58Raw.reverse else r58Raw) = r58Word := by
  decide +kernel
noncomputable def r58 : Vec 232 false := ⟨r58Raw, r58Word, r58Len, r58Small, r58Packed⟩

theorem check58 : UBData.cols.map (dotCheck (radix ^ 231) r58) = BRows048.r58Raw := by
  decide +kernel

noncomputable def r59Raw : List ℕ := raw_nats% [
  69, 562, 1080, 894, 26, 453, 76, 1303, 1266, 399, 1023, 993, 160, 4, 605, 803, 204, 109, 879, 512, 946, 1283, 199, 948,
  500, 106, 597, 343, 570, 642, 218, 720, 873, 631, 782, 1166, 531, 635, 1096, 584, 385, 800, 531, 1399, 1019, 268, 849, 1291,
  330, 892, 1212, 1307, 742, 29, 1413, 798, 1375, 255, 327, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r59Word : ℕ := 0x1000000018200000051c4000008fc960000a84d3800092430fb0064585fe5038856ba801adb73a65eafb460e0d9ec2c4e4dd5d10cbbf816568ed0b2d932b2c1ae65064b5dcaac5250aabe68a87ea7061bca8e439a1f291bd6ca10663f5a526cebf1fddf2791dc385f7e345e36d1fddb7ff05c94454f4ce95a792974bef86c00cb7975b97657faac5f3e5040505158d9ddf419281566220fac86943a37921deb9957ef75038d27b5217cb16e118420608a9b6b88a8ff58cc38bdfcb1899d45b3ba9d37a04b0e6a775d2507566e0ae5bac81b1cc2f46c97a8edfc9713551e5a227d8544b8662b332ef3cf82cf7b441d17fe96801eab8085de5bacea9f76f37c3a8a4fc7569f3d42e7e0d50824b0e5d100e7f22d1b0014f2e840000177e0fb0000130cc00000009c4d
theorem r59Len : r59Raw.length = 232 := by decide +kernel
theorem r59Small : r59Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r59Packed : packNat radix (if false then r59Raw.reverse else r59Raw) = r59Word := by
  decide +kernel
noncomputable def r59 : Vec 232 false := ⟨r59Raw, r59Word, r59Len, r59Small, r59Packed⟩

theorem check59 : UBData.cols.map (dotCheck (radix ^ 231) r59) = BRows048.r59Raw := by
  decide +kernel

noncomputable def r60Raw : List ℕ := raw_nats% [
  148, 166, 162, 995, 32, 723, 1198, 1223, 1307, 526, 558, 762, 873, 128, 568, 135, 120, 1398, 179, 885, 962, 610, 684, 721,
  795, 1068, 1094, 169, 46, 919, 1253, 416, 904, 448, 68, 586, 1381, 1371, 215, 204, 435, 574, 1035, 1202, 266, 1004, 1316, 329,
  1337, 1285, 1394, 1253, 827, 366, 1290, 1036, 834, 1400, 135, 36, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r60Word : ℕ := 0x100000000600000000fbd0000019a5600001def140001afba740013a9856400bf025af2062b9c9e262c23bee0e2148c648689fcc290e299992398771967e1e2ab7403d29b573dfd49f71e4ca525e8f5dc57d0c9f2b6b153286178c99f6dc7ef2559ca5d5ace22cf779ff7fbeb32072a73080aeded656c0b567271f3aac4a2f4bb17559e7fbe48c747c3c0473755967f75ce7b5abbc9ba5f43788395a340a603a2331367686be3d30c41982737607e7609754b2a51ed22c4d58b2e55cf2223fcd239ce7f199558906e7fdb57c2bd26f3cd927cc136a57aeaf9c425299fdf55e190816cae870468a0c4d9c4f505d0cac9b6719941631c47797725b8fd66f99a404308a650c7d14545c6464796500b740969703dd50108d916f100179eca2a0001a2dd2f0000150ba0000000a95b
theorem r60Len : r60Raw.length = 232 := by decide +kernel
theorem r60Small : r60Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r60Packed : packNat radix (if false then r60Raw.reverse else r60Raw) = r60Word := by
  decide +kernel
noncomputable def r60 : Vec 232 false := ⟨r60Raw, r60Word, r60Len, r60Small, r60Packed⟩

theorem check60 : UBData.cols.map (dotCheck (radix ^ 231) r60) = BRows048.r60Raw := by
  decide +kernel

noncomputable def r61Raw : List ℕ := raw_nats% [
  765, 369, 105, 155, 667, 60, 777, 375, 367, 108, 1315, 352, 1124, 1290, 109, 163, 747, 519, 784, 235, 3, 1082, 851, 80,
  654, 737, 665, 1282, 1044, 1117, 487, 289, 1186, 339, 372, 82, 551, 163, 1154, 271, 1333, 807, 550, 1370, 1236, 572, 1120, 824,
  420, 445, 969, 1281, 111, 304, 58, 1099, 1012, 491, 201, 1038, 1122, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r61Word : ℕ := 0x1000000049f000001122c00001fca2d00026d1b5e0022ffac9b018d225a470e69dfc30970bb92bd98f55b26effa5601bb3f1bae4d52bc4b88d72afda43c38afb170fd2bdb82ec6ead7359ce9f960f09bafb0ae458e1d7faf52a89c66fc7982097950de3c10b9b082dcb6f3fde151503d6690cec87fc26f44b9842cdb486509390374dcec7f9cb97d38d20f802bf5c7137e22a84d1b38e4fe8e1bba0a044e2151081cb05372e9bb80b6b0ccdc07550c8cb21bff959ac77222a98064ad97b3b2139902d5ef2eafa07ebc29c1fba51c45d80ba67b2edf4cbe34437b31efab0839774e49266ec3505c4196e40e0503cd3e90287f69fa0fb8e77334ce5b2a72d84cfaabde184de94d919ad4df4710b5e3549c9108d91095ac43a4800ffa2e8e200164ffde000018636b500001361ee00000098f7
theorem r61Len : r61Raw.length = 232 := by decide +kernel
theorem r61Small : r61Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r61Packed : packNat radix (if false then r61Raw.reverse else r61Raw) = r61Word := by
  decide +kernel
noncomputable def r61 : Vec 232 false := ⟨r61Raw, r61Word, r61Len, r61Small, r61Packed⟩

theorem check61 : UBData.cols.map (dotCheck (radix ^ 231) r61) = BRows048.r61Raw := by
  decide +kernel

noncomputable def r62Raw : List ℕ := raw_nats% [
  1012, 120, 404, 867, 1290, 10, 63, 72, 1024, 1181, 661, 719, 600, 201, 471, 468, 719, 1175, 513, 64, 208, 771, 1089, 531,
  645, 9, 109, 265, 480, 163, 1146, 654, 109, 429, 867, 36, 221, 536, 124, 999, 396, 776, 58, 299, 12, 1173, 215, 978,
  837, 301, 102, 278, 579, 791, 1117, 135, 149, 962, 790, 1212, 694, 1089, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r62Word : ℕ := 0x1000000047f0000010d9600001fa3c600027265f10023cd0b23019c6bc6150f35c712d378fde3201e3b71b3a16a4c2e83abf7cd0da9281e1d536bf166a93664ab6b449590dc3f34dd08c3b12f014c65f4ea2dbd12800908667d56b5090805488ce5e1b7723931e62481f5dd6854f120b0942c4974489de05b89c97070d5dcae39a27158b509198631e0501942275ece667696175815fd501cd716be19b53dee6d431c3edffd2398862ea888cefe959ca016b8bb8e088d396ae7d70129918d141bab64e018de314f9394845119a76c082c5e32cf27f1ae55fc0b136d1c0587687c493c5e4dc49f903ba454447057d095890e0b2fec3bb525d660975d8a52e560a22c6e2fde5d88cc9496aeb535147837a450f6a750018bfb1509a66e6aad00f9ab591700148c8cb3000152f78f000010248a00000084b1
theorem r62Len : r62Raw.length = 232 := by decide +kernel
theorem r62Small : r62Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r62Packed : packNat radix (if false then r62Raw.reverse else r62Raw) = r62Word := by
  decide +kernel
noncomputable def r62 : Vec 232 false := ⟨r62Raw, r62Word, r62Len, r62Small, r62Packed⟩

theorem check62 : UBData.cols.map (dotCheck (radix ^ 231) r62) = BRows048.r62Raw := by
  decide +kernel

noncomputable def r63Raw : List ℕ := raw_nats% [
  737, 482, 41, 658, 560, 1204, 1099, 587, 371, 375, 648, 1154, 436, 3, 935, 133, 47, 554, 824, 455, 86, 747, 344, 1034,
  1081, 690, 1020, 1290, 1020, 150, 13, 719, 41, 1080, 1054, 1280, 653, 569, 1359, 1159, 1171, 123, 700, 474, 0, 1415, 171, 494,
  267, 1301, 1214, 553, 292, 395, 363, 833, 745, 563, 1244, 421, 1221, 802, 395, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r63Word : ℕ := 0x100000001ca0000006a6d00000cc4bf0001048ec2000f674fb700b7e2cf1f0709239aa23a1b1faa6d9cc7665f2400f563e165db1467e8e06d6b568e2362b8d5b2e12352e12c741fb338b015e06275b526a1f9d32fc30b40ea7df270555252e96807904f306912aa21e6ad94d92cf5d0ca68a8233c821bfb822297fc57a8334d02404f90b57018de46df71efc2b15885476c59f41e13a646e7a66d7baf2dff3cccbe799cc2b8563eef5d7097a8c0dcba6888a48d4951a32f1dcce43fc283493ccff183d5b45373412fba873abdfc0a7b6427cfe12bab0d23479b95321da04f4710d3715735abfc149272eb61619b8407f335a56bd9b5810748499abd0f13556bc56cdd4851dcb5def99ac86721ef04486d0d64247e0bad34e05ad95bb6db0b20775c4901262d3b920018e8415f0001a7ed2300001498ec000000a37a
theorem r63Len : r63Raw.length = 232 := by decide +kernel
theorem r63Small : r63Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r63Packed : packNat radix (if false then r63Raw.reverse else r63Raw) = r63Word := by
  decide +kernel
noncomputable def r63 : Vec 232 false := ⟨r63Raw, r63Word, r63Len, r63Small, r63Packed⟩

theorem check63 : UBData.cols.map (dotCheck (radix ^ 231) r63) = BRows048.r63Raw := by
  decide +kernel

noncomputable def r64Raw : List ℕ := raw_nats% [
  212, 540, 1282, 1052, 425, 1001, 292, 1285, 83, 1152, 1297, 1018, 1127, 570, 308, 154, 752, 228, 939, 737, 679, 199, 1025, 1317,
  879, 958, 1206, 1371, 451, 1237, 1378, 820, 68, 1337, 546, 1004, 577, 604, 366, 485, 382, 1396, 607, 531, 0, 146, 350, 1406,
  1117, 688, 515, 278, 860, 934, 582, 18, 1304, 743, 1124, 488, 761, 63, 1261, 624, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r64Word : ℕ := 0x100000002b0000000a65d0000146cd50001a84223001976205a01340a5d010bee14b23663a3d013b8cb5300bfeb8280ccd0a5efade0b051bbfa6e9e58fc9498a23beebab8d5c6fe69fbb6f51738c5d7a2835d7dd47223e0a8055f38ac5a3193efd8e1fb088170813f4eef0744316ecaf14f7f17a6a46daa7b865778b888271ba987028e61628092e9712c722abe5e24f460fbf6d660bdd566935bb8860cb7a3ed53e9466a4e4e6f7b14f07683ef4cdf328a488797a1f4b23b3ac50fe4fd81d3a20f36b52e8db240ee51fc238834514efda8dfcd7113eec856c083757d57b3ac8cb94c30edfefd59f582cac9667fc545dbe5fd8c9b04942750103385885449dec579a463d88d9c05c5e6e9a61bbe10b43a8b434ab4dc2416a9d5afed50cd656bc0fa070c3141838d013cb45a75001a7091ae0001bfdc3000001619e0000000b824
theorem r64Len : r64Raw.length = 232 := by decide +kernel
theorem r64Small : r64Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r64Packed : packNat radix (if false then r64Raw.reverse else r64Raw) = r64Word := by
  decide +kernel
noncomputable def r64 : Vec 232 false := ⟨r64Raw, r64Word, r64Len, r64Small, r64Packed⟩

theorem check64 : UBData.cols.map (dotCheck (radix ^ 231) r64) = BRows048.r64Raw := by
  decide +kernel

noncomputable def r65Raw : List ℕ := raw_nats% [
  1114, 282, 1293, 1408, 953, 1359, 674, 675, 668, 1174, 500, 539, 302, 1076, 166, 971, 78, 1096, 360, 503, 352, 497, 519, 710,
  482, 775, 92, 0, 609, 389, 872, 1152, 316, 575, 554, 290, 1274, 165, 1061, 864, 1009, 361, 205, 427, 845, 993, 1163, 1097,
  1276, 647, 571, 1098, 1012, 1178, 923, 245, 776, 1196, 508, 434, 1281, 1328, 1092, 866, 1098, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r65Word : ℕ := 0x1000000048b0000011e020000234ac20002df3c7a002c40bb2b021946346014e65e42beaf813d3254f4288fd0ae47291c08d9aa6aef9ec71307a7b101837ebe39e0fa10262bb10e54ce7ca3af86f53ffcade60ea375d538fc77fb29d73fec3be43aa83dd5b35110c1ec8789150deda7f107199459ab8a5c659fa92ac475b72725532bdfa6b3e6d1ed322f3fa933f019096135bdb579625d120c7a1fea1b1715157feb05cb41d12d1f389785b124d8bdedce46b11a1c8b9c61eebcc0d50881c5e1ed87dce6f3bbcd12b2165dc02e8bd43bbf9e3a8374575a665a9165bd4161bca18a4fe3c258c7dfc8820a2d4dac862209b9b7bda09ac0387065c3fedcd43eb658aaedf39014590489541b48bbdb693989ec50781e5404a7bd9e18e5961e5067e84a5896658a9ece118f4f131501b806e1830022fe10f10002289eec000018b2cf000000bcf1
theorem r65Len : r65Raw.length = 232 := by decide +kernel
theorem r65Small : r65Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r65Packed : packNat radix (if false then r65Raw.reverse else r65Raw) = r65Word := by
  decide +kernel
noncomputable def r65 : Vec 232 false := ⟨r65Raw, r65Word, r65Len, r65Small, r65Packed⟩

theorem check65 : UBData.cols.map (dotCheck (radix ^ 231) r65) = BRows048.r65Raw := by
  decide +kernel

noncomputable def r66Raw : List ℕ := raw_nats% [
  1198, 888, 436, 1118, 1015, 1299, 249, 856, 1008, 431, 1053, 1322, 99, 136, 671, 1419, 179, 1160, 1129, 625, 430, 4, 1192, 1264,
  716, 852, 945, 853, 445, 419, 354, 352, 1222, 173, 640, 1250, 996, 860, 6, 135, 163, 125, 266, 789, 1103, 935, 199, 736,
  535, 891, 283, 851, 667, 681, 188, 175, 654, 804, 121, 850, 466, 1015, 1169, 169, 438, 621, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r66Word : ℕ := 0x100000002af000000a7c4000014d6890001b68cd8001ab469ae01484635570cef92fdc96e14b93274265259cfec2a79152eec39ef3b146202953697b4d6c07d26ed97635b039974ee2be7b6f2e04604a65b1fb677446195df923c3c12c11bb4f8f3104cd4a99cbccb3601264e8a0cdc7cc73d011ea76b4ea9d735c7f0afa965490ac235bd8588a859a2d8d3551258c7abc5c952ab599ce12ce027b91b637088239f6ee5910768fbcb8730346a153d38569f988f5f877082185604d44b8328486c03f3f0b655cd48db56b603074ff65f9644b2f454ad428c9624cdc15988c685426dd0081b69c0257a230f07a8011f8fe98dc914fcfb903fa269d2f96b0d4d81f908dcef5ade3ad5fe3728fde9a2c5d1a89cc0b10ffc6ede0e71bad3a8c70d07711f341af7d1282e6b8886766e0c838f2a35013a910a62001966fb4a0001a0c5e20000141c16000000ad06
theorem r66Len : r66Raw.length = 232 := by decide +kernel
theorem r66Small : r66Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r66Packed : packNat radix (if false then r66Raw.reverse else r66Raw) = r66Word := by
  decide +kernel
noncomputable def r66 : Vec 232 false := ⟨r66Raw, r66Word, r66Len, r66Small, r66Packed⟩

theorem check66 : UBData.cols.map (dotCheck (radix ^ 231) r66) = BRows048.r66Raw := by
  decide +kernel

noncomputable def r67Raw : List ℕ := raw_nats% [
  958, 1243, 508, 642, 278, 1192, 845, 43, 887, 864, 1362, 1312, 545, 762, 592, 467, 405, 919, 858, 610, 432, 893, 1259, 593,
  981, 898, 871, 298, 1311, 734, 0, 788, 48, 674, 705, 1103, 51, 243, 814, 439, 328, 1381, 843, 1078, 1089, 873, 898, 33,
  1223, 603, 307, 503, 1380, 328, 1423, 1191, 419, 624, 160, 1278, 1301, 102, 744, 671, 729, 724, 116, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r67Word : ℕ := 0x100000000b7000000295f00000541c2000074646f000788aed90062d8f6850429c56e1c25deb05dd6285ba3f5a8e97751645ecab565ee049da785517b17d5450951207d871723af099a734c2281cbdc6cdf733aa23ce23794d92fe524f9806df5f4efb6d9c033e6acdb1150dc74d13a94484176473121b14de5df81ee5f3a67724d28fa3661d2d578200c3fc2cfca46f841bda2fee63019fc93f58cffce24727916f60a495270d2d0971b51bf32f586b689558176236809afe437299f1a0f52c9baa9cb306f46b40f872021d640333904df2ac53995e221bbd8a2740cfff585b2cd879012a93e0c146a0c3af23d74ae6249a75013774164eed5a1c113c3c800b51e63d7dc4d9a1f51d964811aa6cb7d1b573471747b48a271dfaba8533aa1ff1eebc43774539697ea6d18964387f83e05140fda99decc018e4e2336001ff89e86000203f3a30000180309000000be89
theorem r67Len : r67Raw.length = 232 := by decide +kernel
theorem r67Small : r67Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r67Packed : packNat radix (if false then r67Raw.reverse else r67Raw) = r67Word := by
  decide +kernel
noncomputable def r67 : Vec 232 false := ⟨r67Raw, r67Word, r67Len, r67Small, r67Packed⟩

theorem check67 : UBData.cols.map (dotCheck (radix ^ 231) r67) = BRows048.r67Raw := by
  decide +kernel

noncomputable def r68Raw : List ℕ := raw_nats% [
  206, 1059, 1109, 187, 155, 144, 298, 1140, 352, 1303, 271, 1168, 296, 1244, 1096, 1066, 1069, 1164, 1045, 162, 1118, 1241, 708, 438,
  91, 927, 338, 158, 15, 1264, 1341, 1084, 169, 371, 1127, 848, 784, 1107, 742, 11, 1161, 373, 657, 586, 159, 781, 1026, 756,
  1420, 101, 1065, 1413, 556, 1256, 1303, 1231, 310, 457, 1091, 1086, 1212, 1299, 810, 67, 1217, 522, 480, 500, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r68Word : ℕ := 0x100000002380000008da20000121fea00018a28d00018d7c043013c7845a70cefb67502724cf6b8d966078fe201a15376515b6be4fe5a5c44f68674e0ac4a2b52220ce7d235e04ac1f9fd1f9576eb9b0130b1d4fe420be5005b744267aef43fb79f00fdcb1a95e14a69878d8b112aa28ecefaaba5ee4fa3b335faf41fe233731b8cd6d72789d6c551a1f8070caa4c7684a6f918ba4d776f01506e21bdf129b21600492ef73df52aa6bb484da55cba26a25afb34fdacb6986134877df2911732445388a822237faee7c454ca7efe555801d529c9355ed554667e0faa18ee64fa5cb5e1de97884e92f8ac5c23380aa39bbad0f39a47a411aa6ba3185fc593ff5a51b5417e3e68adaa880ca8f58e4f36579cb6fb1e1a77500c008858e8f326a818b1c02385790f709ce5af7bce3e2b3c07b35bb019c160a9141eb01db701ee62f1d90026b62a7b00025f357000001b45be000000c870
theorem r68Len : r68Raw.length = 232 := by decide +kernel
theorem r68Small : r68Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r68Packed : packNat radix (if false then r68Raw.reverse else r68Raw) = r68Word := by
  decide +kernel
noncomputable def r68 : Vec 232 false := ⟨r68Raw, r68Word, r68Len, r68Small, r68Packed⟩

theorem check68 : UBData.cols.map (dotCheck (radix ^ 231) r68) = BRows048.r68Raw := by
  decide +kernel

noncomputable def r69Raw : List ℕ := raw_nats% [
  651, 274, 616, 409, 586, 9, 758, 591, 36, 839, 1144, 73, 455, 944, 34, 1406, 1005, 1258, 1278, 360, 346, 1170, 905, 336,
  546, 1363, 674, 352, 416, 999, 117, 769, 663, 1297, 607, 848, 562, 153, 298, 437, 1225, 762, 1021, 202, 647, 928, 1327, 59,
  479, 836, 310, 1224, 1189, 17, 924, 391, 40, 1391, 394, 120, 258, 1408, 0, 310, 824, 1330, 360, 1021, 1333, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r69Word : ℕ := 0x1000000057a0000016f3b0000302ee700042b60a20044577c8503732b24e6249775ba7b47845218b7dc6f2ceb8e78bfc672daa3c4936adba059d8e70117d1f4651a72faf6b997d0f7e7d608357cce7b13ea7cdc3128fee585933fd7dc9d84db579f9c4d58115b80334b8d02a6cd71bd49856da6b59be4b5f6ff5ed622cd7822d992da7f9d5cf33daf793956150d700ace6ce75df9f8d57e392f864e11051505814739342e94f320ed34661ffdddeb038fd69ea3d2a8687a9c63cd0a69e58e7287669a3b5facff869e725c7519a603ace56c08554823be2130d9cd63eaeeacac6f9345880893dd489c0b957dac57963b36fa865379e25f8c0b05640c3e96244f433d6c262fba4259e180ddaaade6b29687b36506d74d461fecf3f599225be6d7199ba5d549b872274ac04998be65958c812cb1d30b1c71b85af930d414176cdce801d9a4b3450023e19384000226c7390000188419000000b35b
theorem r69Len : r69Raw.length = 232 := by decide +kernel
theorem r69Small : r69Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r69Packed : packNat radix (if false then r69Raw.reverse else r69Raw) = r69Word := by
  decide +kernel
noncomputable def r69 : Vec 232 false := ⟨r69Raw, r69Word, r69Len, r69Small, r69Packed⟩

theorem check69 : UBData.cols.map (dotCheck (radix ^ 231) r69) = BRows048.r69Raw := by
  decide +kernel

noncomputable def r70Raw : List ℕ := raw_nats% [
  660, 849, 987, 979, 970, 94, 1076, 173, 1058, 778, 1213, 962, 253, 1134, 53, 162, 185, 192, 988, 742, 504, 1239, 1147, 128,
  65, 1121, 162, 373, 995, 936, 1399, 1180, 1405, 409, 1017, 786, 1350, 125, 1185, 347, 778, 343, 1089, 794, 791, 96, 922, 1209,
  294, 976, 373, 488, 679, 522, 672, 1287, 964, 1052, 449, 1315, 295, 26, 1195, 1022, 865, 116, 380, 878, 1351, 1358, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r70Word : ℕ := 0x100000005940000017cbc000032dcea00047b887b004ad981de03d9a164d5299f49365f7bcbf526e0a90fa1a1122a88e3ae33fc0b208aa4c6cb4687574084d03bd8369791d7dfb3e15e83400a24d46b0d556de06b429b214b57b40d889b4e19157fb44d5439c273d0af8538161af05adb39c6582f8f8d7f503430e626478c1f9b42bece9fb9af33db675d7151c068118075f99aecd7bf0604930c79d40838f33d63a746aa70e90b524176e29c2284d57ea63de0bc9cbe6744b40f432da45f3472657c288aefd35b515274aac9e0a3c1e55a08ae403d2aa34921f3bc74749c917348c2cc497eec37a410ad4fd4233ef7e055734e53fb97204948310bd98776b6bc75b40a1ca6f1f706f51969867e9a645ab05f0fc1bc922381b28ef49d1a1cb9ae92c5af03e6950b32beb34b7aea7ece87a709faef98052754cd3272e509182ffc18adc04578023ed94550002af4b079000287342f00001c02f9000000caf9
theorem r70Len : r70Raw.length = 232 := by decide +kernel
theorem r70Small : r70Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r70Packed : packNat radix (if false then r70Raw.reverse else r70Raw) = r70Word := by
  decide +kernel
noncomputable def r70 : Vec 232 false := ⟨r70Raw, r70Word, r70Len, r70Small, r70Packed⟩

theorem check70 : UBData.cols.map (dotCheck (radix ^ 231) r70) = BRows048.r70Raw := by
  decide +kernel

noncomputable def r71Raw : List ℕ := raw_nats% [
  1324, 1046, 859, 505, 160, 108, 693, 1327, 917, 574, 1084, 656, 299, 609, 750, 609, 665, 1151, 1396, 36, 1045, 601, 398, 640,
  124, 1001, 746, 683, 1209, 206, 387, 587, 480, 1, 1060, 1359, 1021, 546, 89, 143, 1149, 1193, 173, 264, 339, 301, 329, 831,
  326, 808, 157, 887, 516, 451, 976, 956, 501, 256, 639, 198, 1361, 1354, 997, 546, 644, 996, 827, 457, 136, 487, 1248, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r71Word : ℕ := 0x1000000052700000160dc00002f602e000432d1c20046859e9103a66710bf27b6c7fc1d6cd2697ea5476cbc47091bc3a9d5510fbb4bcbf3cafaec700f0f30db89caee2e05a83f452a85f7529e56e39124f4395965edc889ef9b42864b63e8026a6cc403144dcc92a3a61d4d8043e22a4ba058d38fd5240ac2643f2b775f2fb5f884c66036808f6bcfea558ee809befeb270cf17f4ad6078ac458f3996a5409a6d9f144cb326b11471f916c8e25171a99b932dc200df6d063cd0f7e0aaebb9b97900d05554797dac50d39b7e6694d1d9533127d594caa059624121a20f1d5cb44e5d03cb917da5cea37a552dc1b533daed5e7bc60de01017a6f6d1e9072749390eb5b82c5b45716a98eddf710c944e62aaf7a1c029cda5b7bd012fd166d73be97b9eff579bc179026280c2598b900713406a429ff9015264131b0e32df88a7fd98da30c16979173eea93f1021581652a002725642f000242f743000018d690000000b926
theorem r71Len : r71Raw.length = 232 := by decide +kernel
theorem r71Small : r71Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r71Packed : packNat radix (if false then r71Raw.reverse else r71Raw) = r71Word := by
  decide +kernel
noncomputable def r71 : Vec 232 false := ⟨r71Raw, r71Word, r71Len, r71Small, r71Packed⟩

theorem check71 : UBData.cols.map (dotCheck (radix ^ 231) r71) = BRows048.r71Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P4R048
