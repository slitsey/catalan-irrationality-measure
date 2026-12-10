module

public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw
public import CatalanCore.GNV.Witness.SeedMinusUTData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P5R072

noncomputable def r72Raw : List ℕ := raw_nats% [
  0, 1354, 1272, 626, 878, 200, 932, 561, 520, 433, 1409, 661, 1, 1408, 560, 904, 811, 929, 1229, 126, 881, 622, 53, 27,
  846, 428, 442, 989, 1296, 258, 108, 1374, 1357, 1345, 987, 613, 724, 173, 222, 26, 90, 1261, 891, 1316, 1352, 855, 900, 802,
  645, 866, 1252, 275, 187, 681, 914, 931, 833, 399, 344, 1322, 1175, 1067, 480, 585, 751, 946, 1372, 1322, 745, 299, 1295, 1364,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r72Word : ℕ := 0x1000000059c000001895700003604a10004e54fb300541949bc0473a7816f318ba24182d19b7dcff5ba747d29d1600e8a9e1e3785c3a5db490682c1db3fd44b22ad4a79fd7462e7398a5236b0861ca76a2105ec9fb741bebf44c11b82b2bf7bc1c803f106b7741f4a46fd09e2934c1bc885031b7ee8da6d7355edd8cff07357e44190114e6a983324d374a805d0f14697ae5c2c86887d7580f73e2f9ff395cb36beec08f26512e59a39ea13c8d304c1c28bde5e115c15a5113b5a8eb8e9e627f12fdc54354e7198409f9611efb7745c7f66e2a4abeec2f59c0dc39147956d8421f79c0e75e36fbadf6724d71e3f34c75e246fb9031201dfa48125613ceaff460f21d70cb892641b3d11b8a98ca17dcfcb3d66a0580a45aed21c6781c64524ace5bdb8c936bb898fe10714a889e1cf23bec86b78c2d096efd4ea6c354e256e05b82924156a493b100baa6c20d2a825f102e13fa9cc0034ea73960002fa118a00001f6760000000d73f
theorem r72Len : r72Raw.length = 211 := by decide +kernel
theorem r72Small : r72Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r72Packed : packNat radix (if false then r72Raw.reverse else r72Raw) = r72Word := by
  decide +kernel
noncomputable def r72 : Vec 211 false := ⟨r72Raw, r72Word, r72Len, r72Small, r72Packed⟩

theorem check72 : UTData.cols.map (dotCheck (radix ^ 210) r72) = TRowsRaw.row72 := by
  decide +kernel

noncomputable def r73Raw : List ℕ := raw_nats% [
  0, 755, 733, 245, 270, 67, 945, 1163, 293, 241, 164, 1419, 1218, 1149, 1357, 879, 1089, 1250, 1203, 784, 916, 797, 756, 1209,
  839, 1192, 953, 1115, 1283, 249, 1007, 107, 849, 636, 585, 835, 829, 305, 613, 390, 808, 249, 506, 1137, 672, 294, 1178, 1307,
  989, 85, 342, 399, 641, 788, 178, 435, 150, 440, 1233, 155, 60, 1134, 736, 970, 826, 57, 879, 839, 871, 382, 6, 257,
  1245, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r73Word : ℕ := 0x10000000526000001696d000031c8cd0004875b9d004e1e158604276371062e7458a7cab6d207f2aff50c0faa067bf3ad0e765436959b5cf4dbd4e51594a04be91961a315117d6e5c7ab784e978d80a5dc87e724bf70b11623629b6aeb06135c32f535a56c070f5c8e23fc115560c6cce7f5ac8d009c0a0b2491a95a78fc0d5a53d08de0b28e6e3684f8166b475dcfc136440a2f39614593831fc9a2f2b50a55f9cfbfeabc4c177a631673f06a70e0e5cd259199a1083c588ed73f8036f49ecfcbad6e31f32b740be78ad59c8a49025f0ab483fa604d03d9a605c01cb7639a9a449d29abc97c86f652ee5d2fc0312cfe3454132a5564052b613385a14a3d574578ba65b1f8112951f4766e1404772be0868a6ecc2ba4e05e145df7596c10ccdb207158c1bde2698819afd2aee76cc0f800016d87ffda6328ebdb8513d27aeb7edef64b1cac7725d312793e68bdace09181071e8160220bef6e40027d701890002554d1100001a94c2000000c6fa
theorem r73Len : r73Raw.length = 211 := by decide +kernel
theorem r73Small : r73Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r73Packed : packNat radix (if false then r73Raw.reverse else r73Raw) = r73Word := by
  decide +kernel
noncomputable def r73 : Vec 211 false := ⟨r73Raw, r73Word, r73Len, r73Small, r73Packed⟩

theorem check73 : UTData.cols.map (dotCheck (radix ^ 210) r73) = TRowsRaw.row73 := by
  decide +kernel

noncomputable def r74Raw : List ℕ := raw_nats% [
  0, 447, 1424, 1016, 767, 939, 1334, 1426, 1046, 22, 446, 604, 539, 442, 960, 308, 611, 418, 566, 741, 896, 82, 1187, 74,
  782, 783, 1140, 1048, 856, 736, 886, 407, 691, 847, 631, 82, 470, 149, 711, 743, 1201, 608, 1202, 200, 1018, 197, 35, 285,
  171, 776, 1354, 542, 158, 129, 1137, 1208, 1062, 1376, 999, 367, 489, 13, 58, 150, 802, 508, 1279, 864, 364, 325, 225, 104,
  702, 851, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r74Word : ℕ := 0x1000000039d000000fff6000023e31c000354ae7f003aae58a903305c95ac2476338b9360402c7b847616bdc481974ac45e5553d5831b0bdb2ff374c6bc7bc9dbb1db9c33128290b865900cb0e60e6c283f8328700dd6970a359964ef3071424265f408e52bc680de9772f9077d47afb136683294906809b516654af38d94a7234fd7266eac441ac36ec6271b4a5701cf562758187a4811e252257d19feafe9f4615c398a4e75195f9e3e36083d781ef9f2f787c4354701b558a9154989c04c66cc5725a48a86d28511896290705d6c7ae6f806d5e49d7fa1df16dd7f641df7b6505a79e97d21ac4f1970db684a818ba357c40e1dab1ddfe875d9177f4efb767145bcdf72d769ca1abf86d0239a9cef8f026fe968e4226d92a131daca2efc0d4745d07db32705263cfa2e9feb2b285248269320c71e66f097608678c1a1950e0e958783236cc9518d27a4a9d600697fec6603c36c189a6325a9022ad0ff7900283e7c8f00024f7bfc000019539d000000bb91
theorem r74Len : r74Raw.length = 211 := by decide +kernel
theorem r74Small : r74Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r74Packed : packNat radix (if false then r74Raw.reverse else r74Raw) = r74Word := by
  decide +kernel
noncomputable def r74 : Vec 211 false := ⟨r74Raw, r74Word, r74Len, r74Small, r74Packed⟩

theorem check74 : UTData.cols.map (dotCheck (radix ^ 210) r74) = TRowsRaw.row74 := by
  decide +kernel

noncomputable def r75Raw : List ℕ := raw_nats% [
  0, 206, 719, 1101, 271, 699, 342, 103, 378, 689, 1348, 305, 663, 684, 1015, 943, 1319, 760, 550, 102, 1278, 300, 1204, 1162,
  1283, 249, 403, 1234, 1065, 1350, 745, 958, 343, 623, 941, 237, 587, 683, 1098, 537, 1159, 1240, 1220, 11, 1009, 353, 690, 188,
  1373, 268, 886, 173, 1273, 501, 1406, 1123, 997, 1341, 327, 43, 230, 1322, 1057, 508, 839, 767, 1072, 355, 214, 1070, 455, 25,
  150, 590, 824, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r75Word : ℕ := 0x10000000383000000fb55000023a6710003596b1b003bc045a40349fca477261a52dac3751127d0df4e35518bf101a81ad8e4ab3f58ea8016f85b45f9de5bc94de6a87818febd0edf3ab67dc5597a8d58fb2c5262a786bf699d83058f18e8f469bbbdb9fb21bad980b793db12ec058c5618b7ec5c9fbf8445859e1d59a1fd9ee793604a8007556982363eb01f978db81b60eed0f24b2c91917052274eb55f6319e7d86e7934d152392d4ca6c13a4836c23ce6e35a29939682fbef9475dedabe1272fb13cbbcafeed861e7b6a70eef12f61b36e60a6f2431df2486515adb673d72cdcaeff55ccf4e76cff2de687240c9dd0f9b63b82c5ec6d24add9314d49730f05e0453904a3e437016daf19e716b81a41f790274bd95343a7229fd90e662ffcd6e547720e6ab7c5ddae58c653dc945e052bfe0851c73236a5e766ff770070dd6ca6f4658c55627347748782d2861053fc3db531e1ced35ca911da267990b029c4c0cb500308244930002c99d9b00001e5ed6000000d121
theorem r75Len : r75Raw.length = 211 := by decide +kernel
theorem r75Small : r75Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r75Packed : packNat radix (if false then r75Raw.reverse else r75Raw) = r75Word := by
  decide +kernel
noncomputable def r75 : Vec 211 false := ⟨r75Raw, r75Word, r75Len, r75Small, r75Packed⟩

theorem check75 : UTData.cols.map (dotCheck (radix ^ 210) r75) = TRowsRaw.row75 := by
  decide +kernel

noncomputable def r76Raw : List ℕ := raw_nats% [
  0, 3, 424, 288, 654, 1189, 122, 930, 5, 207, 458, 647, 1020, 681, 1377, 20, 467, 792, 37, 1394, 77, 1123, 917, 702,
  1124, 382, 102, 163, 1055, 1168, 761, 1079, 274, 678, 1256, 389, 326, 638, 0, 556, 428, 882, 1100, 1407, 613, 1039, 824, 219,
  1352, 43, 566, 193, 833, 735, 1254, 27, 603, 976, 480, 5, 954, 352, 520, 517, 805, 1317, 1042, 787, 300, 1032, 290, 1007,
  1299, 38, 612, 78, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r76Word : ℕ := 0x1000000009a0000002460000005112c00007d3aa2000920d5030087968a3f067d4f52b7434a6ee66259f55bcfbc6b869ad76fdf6c8da8955478bb6be2e28d9b04e5b307f9021b294864c60630d74b02a767c34bc85dd5b45b1e3ec88cd13d8b89236c77dcd606d24a00d5a085957999f51eb3fad4b398e54f9330e9834cdcf70245135e5c24b30b788accf930682bcf96be03a1438f2bd03a5b9d66d5de590098b6efba4a4e44d7839be51dfafffb22f75c89d4aa7705d19ccf3f93690fcdf4f76f7d172f322be70a6afe4527f2e6064ccfe4be0ccfb700bee94a6af79fabdef7435b5c5ccb9bcef96732f50f6fe70b4677369d78bae291caac92791943bb85aba67dc8f786fb144a8b7182faf166679e5218511c4b05c6f9fc88df6476dd80581db23ea8c0b67bbb50ff6d2ebf6ddb0db906e45eea0089a65f6dcda8f87cfa545dc19017cc0352fc86b1bfc07b8399b99b3c4a2cb0047870c440ef1e8a3e206fc2167402c4aef1840031adefcc0002bf274600001ca8bf000000bb8f
theorem r76Len : r76Raw.length = 211 := by decide +kernel
theorem r76Small : r76Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r76Packed : packNat radix (if false then r76Raw.reverse else r76Raw) = r76Word := by
  decide +kernel
noncomputable def r76 : Vec 211 false := ⟨r76Raw, r76Word, r76Len, r76Small, r76Packed⟩

theorem check76 : UTData.cols.map (dotCheck (radix ^ 210) r76) = TRowsRaw.row76 := by
  decide +kernel

noncomputable def r77Raw : List ℕ := raw_nats% [
  0, 790, 439, 499, 204, 461, 1215, 703, 917, 1281, 639, 1408, 702, 949, 204, 380, 607, 668, 1302, 238, 885, 862, 198, 432,
  828, 426, 144, 206, 664, 874, 1029, 908, 163, 785, 1119, 75, 376, 830, 1024, 17, 1281, 702, 153, 935, 486, 616, 644, 293,
  677, 791, 1187, 337, 851, 339, 418, 107, 703, 1384, 969, 218, 983, 898, 588, 1269, 384, 1192, 579, 1121, 159, 65, 795, 705,
  1188, 359, 255, 928, 1246, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r77Word : ℕ := 0x1000000052b00000180f60000385e19000574d00000643d126f05ae7ca92943c944eefaabb3108ad43d30542c2a2c61155bcdfc2791906bf4eaef0899ad3490055d86015c574609fd2bce767fec4d75d127618abd1082b338bf9124e5e914d4483bd62cbe621ce8a3759b11bf639867a891fb954aba648225883e579af7ae074625daaa6f6118ffcff7b4c306f06df77924a8cbb2102cdd877f88e0995d9639302914a950043dccea7ce597690676b4f03a4f3e53c692e1cd1161af1f620201adad3930d8ce17c81f249dab8580b69d4fe2f9602a17b2d80218439c9e297f629cb50dd4147a0878cc80ce6a403cfdc729efd2c344b645ca6cb42214bfe7370293fc77bc159ac315ac215188c5eeb125e9259510aca93017d652315c3c4f7a27e84ccd333fd9fd4b58ba3695d07e9d756896a7463bd500f0c78717a8d5fe92465f4ff049d97764d90a20f6369c3666c969dae05c3cff952e15dbfd7a8638dd965835f3b527bc735fe903476e436a0038c850b50003054afa00001e675c000000c839
theorem r77Len : r77Raw.length = 211 := by decide +kernel
theorem r77Small : r77Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r77Packed : packNat radix (if false then r77Raw.reverse else r77Raw) = r77Word := by
  decide +kernel
noncomputable def r77 : Vec 211 false := ⟨r77Raw, r77Word, r77Len, r77Small, r77Packed⟩

theorem check77 : UTData.cols.map (dotCheck (radix ^ 210) r77) = TRowsRaw.row77 := by
  decide +kernel

noncomputable def r78Raw : List ℕ := raw_nats% [
  0, 1371, 2, 47, 446, 1039, 905, 191, 863, 399, 553, 254, 210, 1115, 1209, 1271, 739, 1114, 488, 221, 1171, 12, 306, 1266,
  998, 52, 981, 953, 1390, 724, 532, 942, 504, 1329, 428, 558, 1393, 291, 1001, 635, 298, 173, 504, 1064, 794, 1010, 1204, 477,
  789, 662, 288, 166, 901, 917, 744, 252, 79, 102, 134, 664, 1380, 500, 962, 581, 415, 127, 1231, 1395, 131, 710, 193, 71,
  1107, 882, 396, 765, 1091, 1402, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r78Word : ℕ := 0x100000005c8000001b5b00000410879000662fa1600770ba98906d8f6538052ecde71b4512f255668501d76c74c04f6bb74b8c3babfeaf9d005c552039ea9ce453afe4d1f6032d497ed70f053acfdd6ff3248e93592ed78ea3d8660be3b54f32ed8804f2fcd282b02a0ee176247674b7ca8d9758ccd1d9b2836f4724df8fec6a3f01e9758972ae37a46a225ef541c9b6a2527b16e47062d68b095a95100610cb6bffc4285e30397486abae14f0e8579a951726b7b2ba0be7a196acb109755a094df6512e011004b813eb3e34f41048e364df70b264e7ce409d4876768357da7e1bc9244e82a5d8fca6432f9b4d3976a7ea9ef3cf3635c6cef56d2247be21eccdce204d08d0075011608ef3b0ca02add01eb3b39efaa53eff93f3efbe0a6fc355aa2ac05c1a92424a5af229234c878bfc53125d874ab7d5796056c99c24acc43d100f7e41ba83d4e364a54965a5f0b3ca67424603e5650299802d0d859d6f1f5a696a6cdc2665923712ad8cd34a8037348f398003aaccff1000319173100001f4b66000000ccf1
theorem r78Len : r78Raw.length = 211 := by decide +kernel
theorem r78Small : r78Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r78Packed : packNat radix (if false then r78Raw.reverse else r78Raw) = r78Word := by
  decide +kernel
noncomputable def r78 : Vec 211 false := ⟨r78Raw, r78Word, r78Len, r78Small, r78Packed⟩

theorem check78 : UTData.cols.map (dotCheck (radix ^ 210) r78) = TRowsRaw.row78 := by
  decide +kernel

noncomputable def r79Raw : List ℕ := raw_nats% [
  0, 91, 287, 1313, 694, 1050, 86, 159, 804, 254, 965, 190, 59, 665, 982, 1307, 1313, 316, 18, 941, 841, 196, 1168, 40,
  398, 226, 262, 528, 314, 73, 1240, 261, 525, 1342, 242, 478, 4, 1042, 136, 50, 95, 1130, 229, 712, 880, 575, 405, 928,
  1321, 1418, 1064, 619, 1215, 983, 463, 1407, 566, 627, 48, 409, 1079, 44, 109, 828, 499, 708, 463, 17, 1420, 84, 855, 61,
  601, 316, 1423, 908, 1253, 1374, 581, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r79Word : ℕ := 0x10000000294000000c26d00001d76790002f82ded0038f2d809035fe30b932a216e7e0cbcf93529e7d8d250010aa61474ed541a111ce8ad7bb8b72321f9283a5ab4a9563f398a6dfd606e5020637510fc9a0c84e83be91374ff687411c0ebfc280efee59e99f8116d5eaed3c38d20fb232246f92772a4192efe5a9d6f90bbbdb347f3af59a0aa741c10cad0bb33e2a86890292dcaf9e2883a5b035ae7dff357cba730eff7b56afa74712e8f16a5e7b7e2dc0563925ff1d82642a17fe7510ba64db20fe476a5b3a7dbee171a3148013b843f9675458ca5d71bbe047373f4316aef91509c2f074be57b5cbcf18246623aaee50c8b492314220003c45bbdbd4ea07d7df6861bdb7e7fff466ed862f857b75cfb2112554f3374277a033a35cd5e25a04121d26a20722382d06a17da29c3c78868b4f8e2b3d6e3071d4677b30d642d5c3ae82d35998f85cf5ace9f6f24bc9e28d866915741339d4293d038379510dd4de2533101fd821547f65e16522f2f4233eef603c2353224003ed0c37d00033887bd00001ef79d000000bdc2
theorem r79Len : r79Raw.length = 211 := by decide +kernel
theorem r79Small : r79Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r79Packed : packNat radix (if false then r79Raw.reverse else r79Raw) = r79Word := by
  decide +kernel
noncomputable def r79 : Vec 211 false := ⟨r79Raw, r79Word, r79Len, r79Small, r79Packed⟩

theorem check79 : UTData.cols.map (dotCheck (radix ^ 210) r79) = TRowsRaw.row79 := by
  decide +kernel

noncomputable def r80Raw : List ℕ := raw_nats% [
  0, 923, 931, 920, 276, 716, 975, 779, 187, 557, 321, 1344, 945, 645, 794, 293, 1385, 166, 859, 1341, 1396, 704, 391, 962,
  47, 51, 1301, 1129, 386, 1152, 1290, 286, 1349, 159, 1337, 301, 69, 1112, 1408, 371, 837, 1055, 721, 487, 141, 44, 1201, 109,
  513, 1058, 1414, 736, 212, 573, 827, 311, 196, 577, 883, 363, 1132, 897, 437, 910, 20, 844, 136, 28, 6, 509, 1169, 69,
  665, 365, 841, 939, 275, 1086, 965, 588, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r80Word : ℕ := 0x1000000029c000000c59100001e0fe000030b2440003aa8881b037ea095352be270c309d2678c7f42b8a9616ab996026502b08cdde79855e672f9043fb522a5d43a92ab21cf4b88f01a96685de535418ef187b7d1ecab72ce32af8b7250e87c555cb6294c3dec2a373a87ee0ca2d80d1e17938fd150a09daa23a0f925c9e75554bf5fe276c77fe07b7c260d179613881e9f99a36a3fc1419e590301d34dd271bf171179349eed60648e0b1d9c296e740e73ee7f592726e9e1862079268b2c97d007bb06a24875531d7273b215db12eeee78e09ea6bdc8bed21754c7623817d9e8f9d2795e95540e87a3ffb662a797c9c07ce75477f673dfcf7448b3857567a058718876f0652d5fcd15105849e726c5e58a670ef0e13d3485c007cf5f6d1957c2231992d06ab79393f7db02715dcf20c4be0eaf9c36b17b9d92eea9b8c65f119be9e7f99109d1fc490b7e086b597dcf76da70f44c91b03a2836fbce801bf7979f51fda767f38c725e93b0f74c3bcb67de23cf2b07533200036c2ca8310039b9e37a00030a207100001ee955000000d1c2
theorem r80Len : r80Raw.length = 211 := by decide +kernel
theorem r80Small : r80Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r80Packed : packNat radix (if false then r80Raw.reverse else r80Raw) = r80Word := by
  decide +kernel
noncomputable def r80 : Vec 211 false := ⟨r80Raw, r80Word, r80Len, r80Small, r80Packed⟩

theorem check80 : UTData.cols.map (dotCheck (radix ^ 210) r80) = TRowsRaw.row80 := by
  decide +kernel

noncomputable def r81Raw : List ℕ := raw_nats% [
  0, 446, 397, 993, 506, 682, 225, 307, 866, 364, 312, 705, 304, 51, 759, 917, 287, 150, 844, 775, 833, 878, 382, 432,
  390, 31, 134, 1350, 34, 915, 1176, 165, 405, 369, 272, 583, 1206, 495, 1422, 1376, 1171, 626, 671, 1127, 379, 729, 1274, 528,
  469, 800, 474, 944, 822, 1157, 514, 851, 561, 1246, 1411, 1159, 1260, 199, 403, 653, 730, 1365, 188, 791, 1002, 21, 878, 1246,
  1164, 1387, 994, 297, 117, 749, 19, 904, 798, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r81Word : ℕ := 0x1000000036f0000010990000028dea300042c579b005105a61b04dbf8ba3f3d67af2a32908e4e5adcad57aa7f46aceeb183a94cbdad1ffe11e4994983757abdcc8fdbb20d5b305c8d5e582072e1618caee22b3bf9c21dc9990bce95f2bea6b2869df81dc8351c4a72aa21efd4a5163bde2224da142e28702fb353d7d0e4675e0789b70b953a29e73a92a08dfb6434fb2168f8b24fd2015d9711e41c1ccfaafe3af7a6534b83aa3daa4859e5f1d9d274f5d79ecbaad481dd0c87859cfbe1239e6b5a542df71644b2060e041cfbeae07f800757a92784c75f44f5ed167dd02792ae3830fd4b7703487c27f757b577272e7594b5e696649515516bd28992bef905b4edf0d391dbb2ec34ee4a619b04e0625e1c8a4b7c3ade271c82db4f28f621acd93d2af4d1e8adcd8a112b16728c81f472a4ee409c17a0aa7af26b28cc1543368103959b21020c83d9a3ccac1eb63ca5e4d547dc04899cefa9d754a7e57bcfc1677b6871dfbfa090ae479b96e17800b7be0fff4ce2be0fb137b5310c230474aa94be004ad7ff810003d8af2e000024a2d4000000d621
theorem r81Len : r81Raw.length = 211 := by decide +kernel
theorem r81Small : r81Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r81Packed : packNat radix (if false then r81Raw.reverse else r81Raw) = r81Word := by
  decide +kernel
noncomputable def r81 : Vec 211 false := ⟨r81Raw, r81Word, r81Len, r81Small, r81Packed⟩

theorem check81 : UTData.cols.map (dotCheck (radix ^ 210) r81) = TRowsRaw.row81 := by
  decide +kernel

noncomputable def r82Raw : List ℕ := raw_nats% [
  0, 1179, 754, 669, 1328, 887, 1303, 998, 1022, 276, 850, 90, 23, 573, 531, 891, 1191, 518, 526, 228, 1180, 1324, 838, 267,
  730, 1059, 929, 953, 278, 944, 193, 733, 405, 525, 218, 976, 51, 1037, 857, 892, 471, 373, 1335, 435, 623, 585, 187, 1153,
  345, 462, 806, 172, 298, 363, 702, 1181, 1395, 980, 1291, 1390, 263, 1188, 403, 1114, 562, 345, 296, 1048, 1232, 593, 992, 257,
  1139, 665, 692, 96, 343, 452, 780, 679, 1335, 1199, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r82Word : ℕ := 0x100000005010000018d8f00003e449f000674d7f9007f31707707bd22aacc633586b6ab343efcee8062ac1dd0f59dd49d9a08bfa768db7a7c49546575a3a51f4ebdbc1bf86673e8bda95c4e54eab9d2a1474eb9155317e19da5a9821534f38a34fc1272bd692fcaadb5696afeb76de3b00ed23087e388d7f37cca542414f833d7979617632cd430977f895175997332810848006910aa6e5990b205d795fd6500dae0feb01e114be17164b38268ed4131bae0a79980701709cff3d4bf1f8644dc5345b6ba2b6632cf31e796861c329fee973bfca3bede6241bddf9fcd41d4f71192eb8383b5a8dd42e3e05de892ef88643f238713d09b63951df92113ddd73fac1998fd4b2ac04c8ae23595f11e99afb66c4623bc818fd294e1bf77f74c345bb45325494f85a06cfaab630c55dcc753982de01a6a77abe0b4549c9d69cab5ff5dbd250ff053515cf6bdc3751915b8322dd8db7313e3d8fec423cb6bbeff860cdec72caf535cd2ed08cee72179c30f9deee4dddbb5dcf377a1aff80fe33d966662cd04c266df84004d4bbf7c0003dc05ee0000246c11000000e44f
theorem r82Len : r82Raw.length = 211 := by decide +kernel
theorem r82Small : r82Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r82Packed : packNat radix (if false then r82Raw.reverse else r82Raw) = r82Word := by
  decide +kernel
noncomputable def r82 : Vec 211 false := ⟨r82Raw, r82Word, r82Len, r82Small, r82Packed⟩

theorem check82 : UTData.cols.map (dotCheck (radix ^ 210) r82) = TRowsRaw.row82 := by
  decide +kernel

noncomputable def r83Raw : List ℕ := raw_nats% [
  0, 1074, 602, 841, 362, 1151, 417, 1365, 236, 719, 897, 275, 17, 628, 526, 1398, 88, 744, 14, 1409, 1393, 91, 446, 39,
  1060, 213, 319, 1376, 233, 404, 680, 685, 994, 793, 457, 314, 881, 596, 277, 764, 122, 566, 1340, 4, 1154, 225, 882, 79,
  89, 876, 1012, 1324, 1378, 586, 1306, 510, 1352, 971, 1048, 463, 740, 771, 136, 731, 1252, 843, 1253, 180, 641, 1032, 1111, 1355,
  184, 614, 692, 1228, 643, 963, 836, 972, 747, 1139, 416, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r83Word : ℕ := 0x100000001f300000096fe000017e6d70002876ce80033098174032fd7ea1729f884eee7d403e6e7a59c78d567f6d43cc1c1e3cdf833f944a61c4abe8a087ce04bfd01c7a87c69e3ead5f7ce552f668abf29f23d76fbfe9ab7662a9f96a1338db0891043a83463cef9bf3a64050f4f7a9b0e08026c6dece043bb91c7f5cb9cc38b0c419f08cfe81b73cb3a761604bee64e2dabc6c90f1a71009f90592b76d511abd1806998645769364c12e159ec05a6cfc2170edd8768746a82a492ffbf3c43e645dd97a94f59aa3161881dbe5fd96533f3e90647ca7d6239c6438798a2266f232da94a56de15dc2b41cca31e09f7842026dbbd96ceb42a46b460db39a11ee1db4920547b392f48c587bc22594928471e87a2bbe45338a091ba69aecde02a551cbf7adecbd9c2078bc7c94c04f4ad6b8c5b0f32443ec21e707fb5727cb754925d29ed18d48f911deed89887f451a0f54f502a38b212c72e1b9ab2be10761fdadb4593571629cd09437d358276f21c720e9fed7a2354c40d5a4418d14b169b1ba8a947b6afd731057c976a520057e8e0eb00044d3c020000273660000000e4b1
theorem r83Len : r83Raw.length = 211 := by decide +kernel
theorem r83Small : r83Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r83Packed : packNat radix (if false then r83Raw.reverse else r83Raw) = r83Word := by
  decide +kernel
noncomputable def r83 : Vec 211 false := ⟨r83Raw, r83Word, r83Len, r83Small, r83Packed⟩

theorem check83 : UTData.cols.map (dotCheck (radix ^ 210) r83) = TRowsRaw.row83 := by
  decide +kernel

noncomputable def r84Raw : List ℕ := raw_nats% [
  0, 30, 692, 63, 712, 850, 1325, 697, 641, 1162, 650, 1102, 1224, 1243, 1233, 1095, 1290, 184, 128, 9, 1424, 47, 1348, 1015,
  815, 105, 935, 636, 1196, 988, 68, 865, 907, 353, 544, 1048, 702, 507, 1181, 208, 1056, 537, 1416, 44, 336, 892, 480, 331,
  925, 681, 1116, 1131, 1321, 104, 1245, 370, 680, 1374, 870, 347, 721, 958, 769, 1309, 1081, 1009, 1424, 1025, 1153, 936, 725, 672,
  1210, 652, 1278, 717, 825, 565, 749, 1322, 938, 377, 811, 1205, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r84Word : ℕ := 0x1000000050900000197780000410b7a0006e06ba0008a2ed19608943b479b7044c3b919dbc156849b80064acee1817cf76360d44b9cdc170fe60617d3b60461c056813bcbea225a130baa376580449f70638cb9ebc0adffe4d4a105ef6b07daa5149702ac1b83f58a1a5b0ce90126b85f2867790ef17633e827ec93ad8a57507a2514b926d793c78425ada659cf3a03e0e06abf7739e0d3107757685e9ba463f979ebf4c1c5413545b50884f5646ba677c33834dcdfb0bb97e9f1869163103f28b717e9bf182f78994c0e8f4c5a44b32341f62a18d06bd91c707f986a057c50dbde889879b4bf208e2cc77916c216a1b99f5e13d6436cd010afcd160054b1a32c116cf548b5c63ded0b4dfaf9ce6100b8a152779fd6c161383fca3bc0252f7bc32d47308594cec9546dc5608a9dd98ac4cce593504bafd30e66b6be2267de9dad6c38cc85aa06e254597f0728e63d501c5f5f72e1c6f03374596faa3d92835502dd1e95dbc749c2ad6f091710efd3e0c88b85d40807b0090245ae5e7170b0d8d8dbae955a794b546ef2df54066151a892006508b1570004e6917c00002cb5a9000001055e
theorem r84Len : r84Raw.length = 211 := by decide +kernel
theorem r84Small : r84Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r84Packed : packNat radix (if false then r84Raw.reverse else r84Raw) = r84Word := by
  decide +kernel
noncomputable def r84 : Vec 211 false := ⟨r84Raw, r84Word, r84Len, r84Small, r84Packed⟩

theorem check84 : UTData.cols.map (dotCheck (radix ^ 210) r84) = TRowsRaw.row84 := by
  decide +kernel

noncomputable def r85Raw : List ℕ := raw_nats% [
  0, 692, 1142, 113, 968, 158, 1285, 742, 1341, 1151, 636, 1196, 427, 356, 1263, 1183, 660, 945, 577, 487, 803, 740, 1336, 1396,
  1297, 1340, 1413, 1341, 1045, 906, 556, 1395, 835, 348, 20, 996, 1342, 399, 678, 1382, 365, 753, 1183, 480, 1027, 983, 17, 1010,
  1104, 829, 779, 44, 710, 1330, 539, 281, 331, 335, 556, 418, 386, 1342, 132, 174, 302, 1094, 189, 836, 107, 50, 308, 575,
  749, 678, 487, 1226, 1251, 981, 1398, 62, 218, 113, 381, 1320, 1316, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r85Word : ℕ := 0x10000000579000001c2ea0000492f7f0007dd45d400a09c10990a22465e6e86c733faa1ed7f5aa76ea97ea4a1d62cf56c50f970bb8fcb939e509e110cbf1d8459dfce1f5b06225cf067b9e680b9f8807acb3bb47d9708cb58e163140b5e538c760fe0e625c79ed57c37bf3b3b0e32d39bc6bdd7d0e02f544997c6b9b5ec81b98cb6a3c6fa8850239c9e2f9f6afc49d30973060318643344d534d4b0b890f086582aeb17b0470219f5bfae7fb31430e60761b4e1af286d9661371c78d4f05ab0354f0c5c7a05dbb2619cea65f2b34321184d74596b2478ad19cb090d248c85b03b381d8b9da9a53217c36b27b6a0e405501c8435f4d1175a3c7afd7a759f6fdd6578f0ba209cbd1f961849c8a28ba84b1e0883c81b158eeb2466b2ddf762d31cd13aaf006f6f7578d969e8bfb8056d878a3124cabaf8dfcfa01c079abf5ed3dcb6cc45ce69815b0535928771689557a536d372631f24391ccf53dbdfa174f98749df169d6ae49696cc7ed9279c71701f85d8cbe019d886e45c10c81270d2bd4a31d4db0314b1c11b243c7c8445313057f2051cb3950800503994250003f448b600002627ad000000f898
theorem r85Len : r85Raw.length = 211 := by decide +kernel
theorem r85Small : r85Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r85Packed : packNat radix (if false then r85Raw.reverse else r85Raw) = r85Word := by
  decide +kernel
noncomputable def r85 : Vec 211 false := ⟨r85Raw, r85Word, r85Len, r85Small, r85Packed⟩

theorem check85 : UTData.cols.map (dotCheck (radix ^ 210) r85) = TRowsRaw.row85 := by
  decide +kernel

noncomputable def r86Raw : List ℕ := raw_nats% [
  0, 1058, 170, 731, 381, 1327, 1207, 1222, 58, 424, 1135, 883, 707, 1128, 1334, 920, 510, 1363, 1200, 123, 413, 1225, 978, 1308,
  372, 348, 455, 176, 199, 413, 903, 1234, 604, 316, 174, 976, 915, 1343, 143, 1257, 1160, 280, 241, 419, 1041, 46, 168, 149,
  237, 1068, 1022, 1039, 837, 680, 799, 334, 1154, 1219, 623, 1004, 1383, 659, 1141, 332, 739, 1283, 881, 305, 838, 213, 1345, 1357,
  1202, 890, 246, 756, 183, 418, 125, 135, 579, 20, 1333, 421, 1227, 396, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r86Word : ℕ := 0x100000001e2000000968e000018b65d0002b709f90038ed9e2b03b1ef7e31329a4b0acd4af55be79efba4829cb92ce3935feccd4a9b5ca29acbf0ad798996c1dd39ad7835c33aee837997f0da0e51770ce32193fbbf6c4faa4f1b6729af91c81760b8ba60162f63ac0c85c2ed2a72def09a24b1ea017e09e1eda930c55aa8da45b45e3941323756308a809b6c7a3d7eaf86e8a7e703c6c8bebbc0071f6969bf75b56f7082bbc4e8eae1506834bf7cdb1165be1e2d7a8a4420a98da9372c191949dae1814b5ce2f3ee528d10f3b77a246f7ea50bb0e57400f54b33832b6a4b5f3d0de9b83b9379e5a39742ee750f3064be7032c39dd0ec238ebb7c9c909246d88b3473e9f2343c89374b6907a1d5ada86733a9238620b88d5286bbc270ddd50bf2ba0da606b36569b64820437c09656e8636eab5dd07f1880d467de161e51baa2f52cd493a740690dd1cabe9dcaf1165727783a26bd01e7d0358f6d6528be0c13c89a59347569c0a192f2e2aafb92fda5f0a9131462d6e42bfc959fa1d88cb035922f4a6fde5c9d705f53cc32b8b862b364836ae0d92057198951a00566593bd0004393dd70000273188000000f079
theorem r86Len : r86Raw.length = 211 := by decide +kernel
theorem r86Small : r86Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r86Packed : packNat radix (if false then r86Raw.reverse else r86Raw) = r86Word := by
  decide +kernel
noncomputable def r86 : Vec 211 false := ⟨r86Raw, r86Word, r86Len, r86Small, r86Packed⟩

theorem check86 : UTData.cols.map (dotCheck (radix ^ 210) r86) = TRowsRaw.row86 := by
  decide +kernel

noncomputable def r87Raw : List ℕ := raw_nats% [
  0, 177, 1260, 137, 512, 1372, 494, 297, 108, 559, 91, 119, 1342, 1031, 1202, 478, 1197, 574, 1222, 10, 642, 1129, 1043, 1339,
  323, 1285, 1192, 252, 916, 266, 1269, 348, 550, 857, 1124, 1189, 305, 1127, 1369, 417, 1243, 218, 868, 1414, 317, 1147, 1005, 459,
  743, 670, 242, 227, 569, 1060, 902, 906, 743, 467, 1065, 1030, 923, 1216, 293, 366, 971, 455, 386, 1412, 1040, 1314, 749, 581,
  128, 870, 194, 43, 1245, 1040, 382, 1182, 1363, 844, 1172, 778, 657, 607, 1176, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r87Word : ℕ := 0x100000004ef0000019c0c000044004f0007704eb3009ac45c6709f4671978870aa81e000fb9bfb77c3553793cdb0ea1eb61ef5ffbd9952645e0849b0e86265f4e6f30af02d5ca602329c88548e4d44c5d35fe0a774b6a6d42e22b683f5734203a697550f99146cdab16abed8bdecd025c45cecc64ba757ece4181000b57230e70149f68d7812cb92ad5fee5d7c3bb74670cb7bc985413dd306a1bd40ba09a874bacc479dc42982a74c06fc95bfb1ac2b9cca88bd226f9168841fa2dee48480a4aa36a80ef05d29bdb545d9dae4b69282d19704f72e70c121e90d9b6977c1af79004b7e32e3f8ff803e0852cb72f61117ff59b04ac67250c8314406aa1a21c817350776c4b95a393a1b81687c5ed7cd36dcadfa06eae683a2d5289166e20f12ac939b6f231d8d5dee0db9841b94c1cdb8d915656611ce81ad716f6faacb187550d1e156e5a8218adefc318f98a111d7da51e0bcbea6bdc9b95b8a020273a04130c6da1dee5f3937ae1e2fe3d887bffc98641960b573e56c897d9391d36b4ee5dfdb370467f8b0a7b21fc30fb55ae9a7a0864a843da7a6042798f9f06f96248e1006a89b21f000508326100002d1744000001010f
theorem r87Len : r87Raw.length = 211 := by decide +kernel
theorem r87Small : r87Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r87Packed : packNat radix (if false then r87Raw.reverse else r87Raw) = r87Word := by
  decide +kernel
noncomputable def r87 : Vec 211 false := ⟨r87Raw, r87Word, r87Len, r87Small, r87Packed⟩

theorem check87 : UTData.cols.map (dotCheck (radix ^ 210) r87) = TRowsRaw.row87 := by
  decide +kernel

noncomputable def r88Raw : List ℕ := raw_nats% [
  0, 709, 1094, 371, 537, 191, 263, 572, 1361, 978, 836, 672, 1396, 1288, 499, 339, 496, 213, 14, 1311, 75, 763, 624, 1340,
  802, 547, 974, 898, 785, 1155, 615, 251, 463, 1390, 447, 198, 1257, 1251, 1231, 771, 598, 156, 108, 1003, 998, 490, 1003, 741,
  303, 604, 1236, 538, 364, 908, 884, 138, 959, 543, 132, 602, 709, 74, 577, 876, 268, 947, 466, 741, 497, 940, 426, 1005,
  1109, 491, 988, 3, 1221, 1320, 1344, 365, 215, 648, 1153, 735, 124, 36, 1359, 1076, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r88Word : ℕ := 0x1000000048c00000181ef000040e13a00073bb287009963dc470a0e522a438b07658b3f5bfd399d455d352ba7dcdd8c3c3bb40fdd9f3b144c7fcc6c1866d3e3b730720bd054fc5cd27862e85ddc2c84e6e0686c4ca58a2bb1db8bf10b4f091cbcfc06ade2b87dd850ea9e1b96f280fe7353c91822e6461a32f57839624e8f999d8427a3e0166709c7e28596927b9427b8afee41a0aeae92f4bb9c2155a3bb4472a19a090b9abe4981147610791acf1673138124a0b6ea16b8972fc1fc35747e3f8dcddbe82bf293dc14ab84d1a1f748af9ac7abf35140d05df0fbbd63f7f8ae2237cae9067efe7fef3046962eddd5bcb99448ebf00ff212e7041057e19dd2105ee9d3106083e040846c8aa57472f873663619aae7a731f01d49d49800a93f9fd2693d8f5f312115a66a78421b7f51f4dca9a8c88da2aead05e9f26a2b710aa85b4280b1b8dcabb7ef069fc82b8825fa1bbff869d52b4dc524444d0c197b274d534640a0bb93e6b198850c2c354a9a39c9be81d5dea4eee1d71e5b74ce65548143ecb2f35a5562655f6c7961937934679fe257827ee6344b9d00735b1652d568068568209e0062653fbe000497e007000028e3d2000000ee47
theorem r88Len : r88Raw.length = 211 := by decide +kernel
theorem r88Small : r88Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r88Packed : packNat radix (if false then r88Raw.reverse else r88Raw) = r88Word := by
  decide +kernel
noncomputable def r88 : Vec 211 false := ⟨r88Raw, r88Word, r88Len, r88Small, r88Packed⟩

theorem check88 : UTData.cols.map (dotCheck (radix ^ 210) r88) = TRowsRaw.row88 := by
  decide +kernel

noncomputable def r89Raw : List ℕ := raw_nats% [
  0, 754, 135, 665, 648, 611, 1246, 520, 1357, 960, 553, 296, 233, 310, 1156, 84, 1286, 150, 773, 415, 353, 83, 13, 1026,
  680, 606, 168, 95, 332, 521, 498, 570, 540, 368, 1385, 923, 357, 949, 413, 231, 736, 1364, 691, 619, 1008, 1130, 314, 26,
  318, 134, 1260, 1241, 1091, 398, 640, 760, 1330, 998, 908, 1242, 245, 51, 714, 1283, 1394, 609, 85, 484, 358, 790, 317, 1311,
  1237, 783, 618, 1078, 946, 201, 69, 116, 1414, 878, 697, 93, 120, 997, 314, 909, 1304, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r89Word : ℕ := 0x10000000571000001d31900004f1ca10008e10a3400bd8907900c82477bc6ae239bb72905c3b3ab87cdee6870d17a9eb835580f57d4652477a709b093a5eecf6763a118426a22b048ebe5eb7e52f5cb01f82fc9dab335791aecfa85335e7def2ec80ab30edc8484cd75ea1455bba081ea8a0816790b36d041e83271e35c1abe5bceceaf9da43633e56e3543914c5b136dce725945f04c043e3b96fedc9b745a435dadc138b74c3b2f91f03def1c566340aefd8ac095214b19e3b0ce22a34b7c545785d85639439b061bf8b4aecf969df7ff60e51d9de6b2d261c0d8422b21783fe3692668c59bafeb1988e55ff1cd2db805e89101c128ccd56790fc3683e4f6b07e982d8f8658b047cc8c5b48154c3b155d682bcb75d4b9ca9908f9f24c71aed1be17b2edf3166d84f4eb3b3b6b6319386488ac7cf6a883c27b44f5177dd7e851890b1dac81fc577f1b5b964c048f7e36f67f7429b99448237fdd934745979cdc8eb10987000ef8b5be7febe4f540219b961d5d7599aca678d10e28ff2a6311e0ac235cfeecbf484e647f69bf72aaa4e09aea9c6867d8e1f0b62e5f40b5b54a5e7a6312b506c2f8fdbc0065f1f3710004b8d764000028ebc5000000e21f
theorem r89Len : r89Raw.length = 211 := by decide +kernel
theorem r89Small : r89Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r89Packed : packNat radix (if false then r89Raw.reverse else r89Raw) = r89Word := by
  decide +kernel
noncomputable def r89 : Vec 211 false := ⟨r89Raw, r89Word, r89Len, r89Small, r89Packed⟩

theorem check89 : UTData.cols.map (dotCheck (radix ^ 210) r89) = TRowsRaw.row89 := by
  decide +kernel

noncomputable def r90Raw : List ℕ := raw_nats% [
  0, 418, 1420, 85, 190, 1251, 1293, 1284, 983, 1090, 94, 1195, 879, 484, 7, 1097, 960, 1328, 1077, 713, 507, 1135, 401, 644,
  519, 157, 200, 527, 1256, 915, 261, 339, 121, 1008, 710, 1324, 355, 725, 12, 1346, 1173, 643, 1060, 408, 1408, 1100, 831, 124,
  787, 941, 549, 287, 1271, 260, 707, 85, 1080, 623, 796, 340, 1302, 499, 590, 345, 727, 556, 3, 894, 878, 1195, 575, 506,
  1224, 868, 807, 767, 1176, 177, 1149, 1244, 647, 588, 822, 205, 993, 617, 322, 684, 330, 79, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r90Word : ℕ := 0x100000000a90000002c66000006f7780000c4129800106de5fb011ad28ab00fcd0b46cbc07b83c48df29b0d7fb4f517226698e0c1471d9d847086bfa00b2b569b109fcb89b13f962bb5bd0348b667dbeb3a3cf87243fc4e2b7badfa965b5b6e48bdaedb5f490221e55764dc28ea06e5c922ccb32fde4c7312dda07b7afbdafa17e26620933e283fd6fc3a7e904390cc39e5cd1227da3dde7ee6a22e423de9638a660504eedddff0a2861203a9d35c8805730b5310e3ff61dfd1d0f28481645c1ceba89f2e4b5e1ce66189a87b97947a566fedad450ef80537af0a8ede9a9ee3660ede7610250672fcfd9f6319fbb92559855ba14b75a83cfad49cf2beedb9870a82999afc888536eedebc1c3899ec7162c732d9dc448cc37316a7feb1b04bdd5dcd03ea15462ec40c418eb6fa83a296cf1b02eb8b78fb23b0010b4aaf669ce67e7fd050e6fee29d4ed81cd36a22ef7f25471f4630477a08dec76453ca1824bb2665d6b4e7bd7c0b0c9c1b4f42c11f6201f7c3e758ff38a005a08aa96f3ef3a36b089aa19fb6a250fa8e5fef8238952e7a4eac513a8dd176941a3a75b2b470ba488f60d2365d53292f8206b7d8b6950065ce3b030004c208fe00002a41b4000000f841
theorem r90Len : r90Raw.length = 211 := by decide +kernel
theorem r90Small : r90Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r90Packed : packNat radix (if false then r90Raw.reverse else r90Raw) = r90Word := by
  decide +kernel
noncomputable def r90 : Vec 211 false := ⟨r90Raw, r90Word, r90Len, r90Small, r90Packed⟩

theorem check90 : UTData.cols.map (dotCheck (radix ^ 210) r90) = TRowsRaw.row90 := by
  decide +kernel

noncomputable def r91Raw : List ℕ := raw_nats% [
  0, 1240, 374, 1147, 435, 1129, 355, 708, 735, 324, 268, 391, 1191, 1245, 768, 562, 1162, 88, 188, 1204, 124, 843, 319, 730,
  613, 1061, 1398, 1068, 823, 814, 279, 808, 1347, 686, 133, 26, 278, 192, 1191, 127, 944, 328, 1009, 825, 760, 390, 636, 789,
  1094, 171, 964, 1142, 775, 1241, 593, 185, 717, 1248, 1001, 927, 344, 542, 454, 100, 312, 245, 1135, 118, 1050, 841, 791, 974,
  894, 1110, 594, 875, 1416, 74, 655, 390, 672, 1129, 1258, 606, 652, 849, 1322, 137, 576, 1345, 243, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r91Word : ℕ := 0x1000000014e0000006aae0000128a0500022d872b0031047ba1036bd58802326d283d3675d63af628906a2e472ec20def8d6ce1f5e7e66ba6038e5b92e2264a5b1a0db544e87a5dc0b25b18e4954f48eabd8a4b5e86fb56921b2dfa54be19342b59c08ff71eda37f2bac5ae67da7af46cc651e9756469896731c2b75711e08289c42b513bf6fca8fc8727ef0df9d45467ab7488096aa4057c15a42a2da85b58d8b34c802c8b04243df3196c24d90c2f2665b3726e9428fc445fc1c933bf0982038d64df74b3dc70ce6f759ea49307bd078733d0326739fcd0a320760d85b520c89d28e7b093dddce7484c695c629697652930cbaa347fa25fb3d4fa5f8383376142eeedd4a6837b7e063893593a95f4832313e5ec9d55513c81bb490a0f96f47f964aacd2aaa8391e5f56265a1d0a64fd4813259d6520ffdfdd16fa5bb1432d0c76bd757c1f868ec3e9dc35fc2de7730d06cd8ebf6b64eb1addc6a3ad0b4d3454595f6ba14d3c2ee18d0dc7293105d6332493f2bef87f3459804e01ff7008a7248a5bdac252320e34acd564c26751ae3f7f8fb705477d0834b2fd6528ce6b74c2f65ea2f77f2f84f65b739aeec526080785133d00754c43b4000546d11a00002ce14b000000f949
theorem r91Len : r91Raw.length = 211 := by decide +kernel
theorem r91Small : r91Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r91Packed : packNat radix (if false then r91Raw.reverse else r91Raw) = r91Word := by
  decide +kernel
noncomputable def r91 : Vec 211 false := ⟨r91Raw, r91Word, r91Len, r91Small, r91Packed⟩

theorem check91 : UTData.cols.map (dotCheck (radix ^ 210) r91) = TRowsRaw.row91 := by
  decide +kernel

noncomputable def r92Raw : List ℕ := raw_nats% [
  0, 469, 981, 986, 632, 893, 636, 1283, 926, 818, 453, 912, 1211, 287, 456, 1216, 1217, 1063, 396, 342, 1363, 8, 836, 1009,
  511, 145, 35, 473, 473, 810, 1183, 968, 393, 1352, 426, 395, 554, 284, 380, 1371, 510, 461, 396, 168, 943, 297, 369, 1039,
  1020, 450, 837, 1422, 1262, 1069, 1174, 235, 90, 593, 154, 808, 1203, 482, 736, 202, 1088, 1121, 776, 325, 1236, 888, 1212, 171,
  1140, 308, 1017, 1177, 1192, 41, 952, 1191, 73, 599, 1044, 1326, 1102, 228, 842, 624, 262, 1271, 1287, 462, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r92Word : ℕ := 0x1000000022a000000b99b000020922b0003d36e890055d6eb7805f7ca206057a3cc90da43559ece86eda467e0f2bcab098d008872c80abf5b0160c0ae4b1ccf63dd54d9bc651f33aede85551778d91221f3d55d3d9f9ce2fa094b69d2ae7d63a197bf2ff09259e7112315521102e97042f138f567ee25d49a11accc2964928e8916305ce51610bb0ecb24f336a684270fed39a598de241d44daa7b23e1f782909fbc77f6953e5cccab4beb2d33c1747a912a205f17fdd30ddb4736260f3e09f059d01012dbfe45d562e17dc7629b6dc6ebc5b577d55b7062e607712cfacf4aba2c7ae2ce7ae76c552cf38943cf02cbbc1f12b4c35755eb87424cca0b8e393f64e5608ec48966de3189a1fc1a511729290fc21a99224a5cd3ef55b0818f8e1a5989b284d9e835b116fc57b8adb49888cdacc61eb4953b58efe1442095aaf9250217b4e74a69b3df4ec02b6ec4c7ba05dcaedd5e4ee2c25b5e8b629e994eec188464aefb7150791d1233be94aad288645ae532bb6fab8ab1f7e1fec93db2f6b765e8e5dc53720b36b48569277f5602d10d59d0654232187e23b561f3daeef1475268b42c640327fd244034f3ec7170782fccd491208face7afc00815517150005b8648900002fb7c800000105ce
theorem r92Len : r92Raw.length = 211 := by decide +kernel
theorem r92Small : r92Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r92Packed : packNat radix (if false then r92Raw.reverse else r92Raw) = r92Word := by
  decide +kernel
noncomputable def r92 : Vec 211 false := ⟨r92Raw, r92Word, r92Len, r92Small, r92Packed⟩

theorem check92 : UTData.cols.map (dotCheck (radix ^ 210) r92) = TRowsRaw.row92 := by
  decide +kernel

noncomputable def r93Raw : List ℕ := raw_nats% [
  0, 1318, 508, 1039, 411, 561, 410, 718, 33, 447, 713, 1257, 1039, 904, 1194, 17, 912, 597, 669, 73, 443, 1387, 1124, 1027,
  573, 1240, 280, 859, 1122, 1210, 204, 526, 590, 1386, 1010, 32, 938, 661, 21, 994, 243, 810, 48, 743, 229, 394, 583, 1263,
  157, 91, 1369, 1277, 653, 1380, 747, 289, 1265, 296, 1206, 913, 87, 1336, 626, 180, 1279, 1278, 410, 1305, 505, 630, 828, 840,
  951, 1101, 59, 76, 1337, 397, 488, 736, 756, 191, 1083, 628, 794, 1156, 578, 497, 962, 347, 636, 73, 642, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r93Word : ℕ := 0x100000002df000000f7b700002b190900050030f9006eb3a22f07976c4b4f6df8db71c047467367c62314058652cb1bb535314353c8eaa4e3d031b7d205300230dc8aa6d7f7bbd543d33cbc587d55a7c046f26f826f07dc07c431f4d18f801de66ae06179d1db759661bf5f280ca8bd1cc4e88904962fc6c71281aa137df9200e02b2789686ff68cc32bc6c1768a523b7ccd730a5e0a871f8766f88ca6fb0c422eb4458d67a3260cfa150b8d06449665318272c9a39f1b5343e13285f27951e612d9cb0bc23db49f2ee5a7002cc3d390924bbc9449558981234cb948a561ea1cf8c7c59a1ff2e3e6fc5940fb47ca6efe52644ef95db8941417d287947de057c2b56a4868cf20639caf753d40e07cae47cdc71a678554cee9919951f12cc860f1983825ae6fa9b3b1efccf4f108a2d0ec829692630399dbbccfe34ebc3f680fc46236d9d0774d29e6017aef60ef736ba984f3536f04c30c3451b50319aefc9bb2fbafee5b18521fce0603f6a0d74f430438678d4ea9ed34cc2ac0e2d77bc88ce0a2b066e476f5dd979b52e33dd60b4cadff3522f7b2dd607f0ac5593a513194de05475b942e8e166b286fa846b9dbe929c2c3f6074aeffec360817243f9300764a05ee000556d0ba00002daf65000000feac
theorem r93Len : r93Raw.length = 211 := by decide +kernel
theorem r93Small : r93Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r93Packed : packNat radix (if false then r93Raw.reverse else r93Raw) = r93Word := by
  decide +kernel
noncomputable def r93 : Vec 211 false := ⟨r93Raw, r93Word, r93Len, r93Small, r93Packed⟩

theorem check93 : UTData.cols.map (dotCheck (radix ^ 210) r93) = TRowsRaw.row93 := by
  decide +kernel

noncomputable def r94Raw : List ℕ := raw_nats% [
  0, 1059, 1230, 522, 1008, 1266, 822, 402, 613, 38, 373, 1262, 869, 1390, 270, 229, 619, 596, 476, 958, 1201, 277, 31, 633,
  479, 884, 441, 210, 340, 640, 963, 472, 657, 1331, 69, 925, 992, 1254, 491, 56, 1305, 85, 1355, 445, 542, 1205, 521, 905,
  251, 142, 1023, 712, 938, 102, 701, 189, 979, 1214, 333, 159, 1054, 441, 792, 613, 243, 657, 986, 1010, 469, 576, 522, 619,
  983, 885, 813, 634, 914, 498, 343, 174, 1310, 307, 1340, 557, 1182, 386, 770, 350, 1230, 1416, 292, 393, 795, 719, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r94Word : ℕ := 0x1000000032d00000119610000321a030005f1886c0086728aee096b1ff7a48b57fabee6d44eeb024d26d871b53e9c0cddb0de72d7f75c23798e6a37edb1ac3b43924f5f80d591a695c14b0567a5b1ddb6214cd33f2e0a9527a3d8510cf577135c5277e67a2de9abcb48ce4bee924eee17a32cfe18f96ae12fd8db6ef83341265f1ba51a1d0010084204997e5eb398056953de91573fd475acc290c3f1d9bbb97ea0fa397c860f97b8a7a446c4b41ad1f8fd603c7da1a33ec29d76bd7610aece460042c3d858dc1acdc0deebbc9d98a14c8a3cfbc9e245f46349d499b1b0e13f41a93dbc5c0317fb5ca4bcb29707f5e4256d76d4b3a555c51631a8675cf39aaeef72df43517cac79d7856cd3ba260c6070c3f1c543d2e52fefbd66ba7538f9b1667e351736ee29a689e7288a1b0189326476776d22322edc14b87a7457c92e09425c0982233a57114c1319b1a18bc7c8b3cb045e0cde747d66496fd156b489ee4e1b1aacca3e7e66a6ba5a77dee33bc59350838c4ccd1b1dacbc797be1939adf242445fec9430d9c67a5104936268befeb924622d39636cc6bc3000c23fb20a3e615c79bfdaa658acef77f26e673a653e4ddb854b797f3bb97881064d6e4091bb550af008058520d00059299fb00002dc63f000000f8f0
theorem r94Len : r94Raw.length = 211 := by decide +kernel
theorem r94Small : r94Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r94Packed : packNat radix (if false then r94Raw.reverse else r94Raw) = r94Word := by
  decide +kernel
noncomputable def r94 : Vec 211 false := ⟨r94Raw, r94Word, r94Len, r94Small, r94Packed⟩

theorem check94 : UTData.cols.map (dotCheck (radix ^ 210) r94) = TRowsRaw.row94 := by
  decide +kernel

noncomputable def r95Raw : List ℕ := raw_nats% [
  0, 247, 475, 691, 871, 1085, 1400, 1034, 1428, 1296, 42, 1152, 600, 423, 766, 1099, 16, 730, 1097, 166, 1324, 1049, 9, 463,
  469, 887, 981, 14, 953, 1145, 52, 1224, 43, 1274, 384, 161, 414, 2, 1088, 919, 1142, 343, 864, 116, 762, 855, 212, 963,
  1240, 453, 1375, 788, 1405, 436, 508, 272, 1068, 694, 459, 82, 617, 697, 167, 608, 992, 676, 658, 271, 317, 426, 1069, 1016,
  238, 777, 1249, 862, 26, 482, 556, 989, 687, 171, 801, 119, 193, 130, 962, 916, 903, 278, 246, 934, 106, 1024, 1341, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r95Word : ℕ := 0x1000000059c00000201d700005d01a0000b2a65a300ff26c44c120a7634900d4765435e4fbd3aaf7ec392b93798c114bd23c6ce87453898b82e3e7d732217d5417108b2a0f84794106146730ece90e852627bf219aee54320aec52c2236dfbc3fc7d311d70d2222bfc9e0bcbfdccf78b84005f1fde09226bb8e26f67bc377eeccd7b1969a0c046d10a041af2278c28faebb709848f3ced3c6e4e55efd15d9b79f36f6a85982f2ded8cc96b56926d63386e48c80ef58832fce0e432fbad2c852f1924f659be7ed125fb86c7b375638cf16fec87dfbc4ea788d67a85dc72582c06331f3ec9850ca672504e4fa328715cf0868979238fb3dbf823d4cc49a2f4bf948ead3a58cc944c320f3f23c49c2a443c9fda38acb49654ed52237b82b854956de47ceac57ec86c08e3db824da054a79238bed40277d88915217c9fce7a235086caa8ae334afcbd67ba0684b77314412a9c7bbc81e680f5f8059ecc141f9adb1b87c4a87573c9a73088126f09b533f019bffcaaa973ab0af611286b187a7e048b7d5698b2e8fe5c88d30ccd0aac806503ac555cfbedeabeb63f400d98bfca0bc105725892048efe6c2ca506403eaf8cbe75e777f9135cc493e70c638b6e0809dc9d13c0886d93cf00077b25ccc0005383cad00002bafd2000000f627
theorem r95Len : r95Raw.length = 211 := by decide +kernel
theorem r95Small : r95Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r95Packed : packNat radix (if false then r95Raw.reverse else r95Raw) = r95Word := by
  decide +kernel
noncomputable def r95 : Vec 211 false := ⟨r95Raw, r95Word, r95Len, r95Small, r95Packed⟩

theorem check95 : UTData.cols.map (dotCheck (radix ^ 210) r95) = TRowsRaw.row95 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P5R072
