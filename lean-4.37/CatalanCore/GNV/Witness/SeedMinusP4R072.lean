module

public import CatalanCore.GNV.Witness.SeedMinusBRows072
public import CatalanCore.GNV.Witness.SeedMinusUBData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P4R072

noncomputable def r72Raw : List ℕ := raw_nats% [
  604, 1041, 1354, 306, 514, 961, 1330, 1126, 979, 31, 803, 1187, 433, 1362, 634, 1349, 843, 1179, 1069, 547, 110, 1052, 529, 402,
  1313, 1125, 106, 407, 400, 1298, 768, 1390, 788, 618, 52, 1063, 84, 1161, 286, 338, 19, 321, 792, 540, 1427, 142, 1046, 720,
  415, 96, 495, 353, 1134, 535, 1154, 1178, 40, 931, 113, 634, 1087, 1035, 1186, 366, 231, 801, 1230, 168, 737, 479, 996, 1117,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r72Word : ℕ := 0x100000004a500000143ab00002c55f000040311e50044d7f21103a42fb8ab288083e1807c7488027407f352c52b3e50936e830f6f4466417d40eb832c170c7224c2ecf7ec7996847c91a40de56b46eea6bb30d0b0b7995a2b9afa70fc168bed480de9268e7fb3157ae50f6763b8eb4fac427c2767cc6241ebda17ed7803923e04e036656dd7ef56fdcef231a539a7793573441cb73a3ff50f1264f9acf1d91de6e97864e708c62689b6dfad05dd02ce8ac34c4eb2ce483bf7ebf0ba6714d8358c9e4d47c031e22e3e05906c1657f664cfe292e0a95b7ffce35cb639d25206c0e7dd892a1429a8b684c998c9265db6af198006fa0824b566aceaf3b9a652d5ef328062f38d3b7913a4e0a6e9f24d2bcf8c4908d4ca55174bbd223af3ecce8e9d997ddd387d5a54891fe72c3891948c52b9cf02ff568cc0ac26af52626da0e3569f215c77f30cfd2a0aacb91a7e1405ad025628bc52002b44bb110002793ca800001b254b000000cced
theorem r72Len : r72Raw.length = 232 := by decide +kernel
theorem r72Small : r72Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r72Packed : packNat radix (if false then r72Raw.reverse else r72Raw) = r72Word := by
  decide +kernel
noncomputable def r72 : Vec 232 false := ⟨r72Raw, r72Word, r72Len, r72Small, r72Packed⟩

theorem check72 : UBData.cols.map (dotCheck (radix ^ 231) r72) = BRows072.r72Raw := by
  decide +kernel

noncomputable def r73Raw : List ℕ := raw_nats% [
  1106, 1326, 1109, 298, 781, 460, 1308, 613, 1014, 1112, 2, 1149, 507, 13, 1332, 1316, 1255, 328, 667, 992, 745, 837, 984, 394,
  1056, 1025, 497, 660, 2, 128, 209, 50, 1084, 591, 1200, 312, 136, 279, 85, 192, 1343, 913, 536, 873, 835, 1364, 1070, 1378,
  1118, 159, 695, 1296, 837, 48, 1091, 520, 744, 533, 808, 915, 1368, 1091, 1221, 849, 108, 736, 1042, 1099, 346, 245, 782, 774,
  713, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r73Word : ℕ := 0x10000000312000000d5d200001d9b880002b7a66d002f5e071b028c2c5f9b1cd530843213becc0a75e1cfeaa436218fd1960b60fdaa75f2270c39408fa4adf640dca7b184636f233816002ce42877731d2f8069a3df52f3011b97246ac9be3b2f54918371c535992b59223f8df5cb2eb2b656d3934df9cbb49e3e83426f8dd2cadcc656c64bd59c0d8584dfcc72e7fe274ab4807737766e069355c263957c55c9bd417a92cc934e10a912d4b2bc5f702013654ccf0c6b67b98e15c51fe53801b5d346916ac0344148ede787b99d27ec01704726a8a2e3f70125c21c87645e2690be8e9f6cee673ff9b43f5110cfe27676f7e45a245ae88a59000ac398feaf4b1a865cbeb7bcb438351b3d6dcdae401c645f32f3a2eb8bb2b7eb58a29d3d9b8cff285b5837df692f576a2c2ad59eb8d4eac5105346250d42d89c689594522e73a90afe51570216d4241c731c94087d9e1df6b5707702a82d37d8003146386a0002cb100200001dc491000000d54d
theorem r73Len : r73Raw.length = 232 := by decide +kernel
theorem r73Small : r73Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r73Packed : packNat radix (if false then r73Raw.reverse else r73Raw) = r73Word := by
  decide +kernel
noncomputable def r73 : Vec 232 false := ⟨r73Raw, r73Word, r73Len, r73Small, r73Packed⟩

theorem check73 : UBData.cols.map (dotCheck (radix ^ 231) r73) = BRows072.r73Raw := by
  decide +kernel

noncomputable def r74Raw : List ℕ := raw_nats% [
  1278, 676, 322, 396, 998, 1269, 1010, 213, 761, 981, 583, 232, 1334, 1245, 197, 1200, 1191, 1107, 1302, 786, 74, 759, 1160, 281,
  266, 924, 919, 644, 536, 837, 5, 1064, 499, 911, 147, 586, 1352, 417, 304, 511, 550, 186, 59, 1303, 365, 1087, 514, 221,
  447, 1194, 545, 1119, 1237, 1346, 363, 1409, 843, 1191, 853, 579, 1173, 638, 102, 1281, 906, 1202, 1290, 22, 496, 396, 1424, 947,
  1220, 171, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r74Word : ℕ := 0x100000000f5000000401400000933770000e478c3001089777100f26103e90b674cb64b73f0aa8cd7f7098bc29c5a2a5b4e68a2d749adb62b5d6197666e880a7dd0c0dcd95c39dd4bc4dab6a5ae80d9a417da2ad2d511d8942560bc0e7dd93600b216b4c73ec7004ad06ae8c1e6521042659be6932ce5c662d21c7b8d149c8f449a04a0447795d3c14c2dc0f3464b7775fa9ffaab667e8f31ff3d1309df7c4f820c8b93390609ef17fea4e7c7d7a70fdbf199d196a09c85c5704d4d4a4a051d938969cc704ba8bb1dc59ee392ca82da6b23b6cdf57e81b7f5fd50c2717f7d5807531529bb2a1b950b3dd670fd71b87a77072542b7b9fbd6ff8327c54bb093811cb1b47e1e48218915e79e571aa0f936fd485b9a5ede33a0fda4de3a08897b0dd5f596f76cd08cb02f153ceb5473e75a86c1dd91dcbbbbc682e3ed116e1ef5bf113cd9e160fe2d7e33aa7ffca0d8109c50fc7bac3222b7c3d29f03022fe69b00367b412c0003044bc000001f7a4b000000da95
theorem r74Len : r74Raw.length = 232 := by decide +kernel
theorem r74Small : r74Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r74Packed : packNat radix (if false then r74Raw.reverse else r74Raw) = r74Word := by
  decide +kernel
noncomputable def r74 : Vec 232 false := ⟨r74Raw, r74Word, r74Len, r74Small, r74Packed⟩

theorem check74 : UBData.cols.map (dotCheck (radix ^ 231) r74) = BRows072.r74Raw := by
  decide +kernel

noncomputable def r75Raw : List ℕ := raw_nats% [
  545, 384, 882, 224, 1180, 1167, 360, 480, 9, 1428, 856, 290, 489, 965, 396, 1336, 381, 453, 678, 885, 576, 625, 152, 534,
  1094, 595, 736, 978, 496, 1226, 447, 796, 100, 894, 1251, 612, 501, 1359, 1036, 154, 1213, 996, 435, 280, 818, 122, 30, 267,
  756, 1330, 75, 1243, 497, 273, 183, 359, 1255, 489, 343, 1139, 1124, 1179, 313, 480, 873, 123, 395, 1289, 607, 603, 677, 1210,
  426, 1076, 1292, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r75Word : ℕ := 0x1000000055700000184830000377bdf00053c24d4005db24e39052c0708113c11fce4874d970a29f57e830fc7de84a8ff2bb7d35d9951c8dd920ba8df7c258343c5edc966fa48fad1fd611a26cd90677c79088db0ebb5f347974b2bfb88999bf20686dcab06e860d1ca8390e970326b65ec1eddf711db77479b167804ec7a23992c9e893ff5779a460a58f79b0ef8f50318514fda75f15c605a9f933f68464bf397fbe10aecc639cf82a45d2cc5cfd237d13429c6b018fd6fd2fc763090498fddfafde1616fc5d599e862c4dbeb9de53a22c581493e9afb6d8a524d55d2afbda284bf0c0c11cbca7253b4eff8633a46e0b35aa7b3d0e74e2073936435c5499863d49c9e9d7c2c0cf6e2f33899d4334be881669417459aacf9d2561a0b5504048cd58e99fbf60aea849956f479ac2c27195065ce5cecd6335161b1fc352114a80a85b153c65e61d1a8737b8a1e2225bb33d65ef2f7683fbd347023c601498502ff778a170034d1f7970002ded30e00001d9bec000000c879
theorem r75Len : r75Raw.length = 232 := by decide +kernel
theorem r75Small : r75Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r75Packed : packNat radix (if false then r75Raw.reverse else r75Raw) = r75Word := by
  decide +kernel
noncomputable def r75 : Vec 232 false := ⟨r75Raw, r75Word, r75Len, r75Small, r75Packed⟩

theorem check75 : UBData.cols.map (dotCheck (radix ^ 231) r75) = BRows072.r75Raw := by
  decide +kernel

noncomputable def r76Raw : List ℕ := raw_nats% [
  326, 431, 1398, 184, 905, 417, 879, 663, 863, 86, 599, 772, 254, 774, 281, 1409, 430, 151, 1358, 1092, 1106, 1241, 535, 1084,
  432, 153, 764, 119, 817, 22, 407, 1075, 226, 456, 99, 982, 1372, 6, 305, 286, 436, 1369, 1165, 947, 1042, 992, 101, 697,
  262, 584, 219, 1061, 1370, 287, 133, 1274, 347, 794, 634, 908, 675, 1410, 868, 780, 837, 1181, 136, 510, 466, 1248, 1166, 1357,
  1157, 961, 1132, 109, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r76Word : ℕ := 0x100000000b90000002f7d000006fb200000b3a08a000d86fac300ce8b28030a201551396b3e96534bd1d1a08f147103438548aa0b33509aacc36654d42dafdf23bdb625962703aeb8dd2a9b54422027d2c80bc5e2fb8c386a53c8c0c4574df9d956d3503efb0edc13c4885be4b13d55c014df054bff1fb3957d00748856fe3bf8eadfc47a202821c1487ac420f7f0b3908c718e1700e6a046c46ca603eeae52beb833cb3c2eff6fdfb99cebb0fb62236680760f6c7514a803f818bb470ed8c0757e70383f58b9e755e182829fd83d18dee638880435b72e34abdde1c70ba4e8de5a8afd85ac3e90fb9320b2da6c7d187ac7b485c657e302ba8a8aaa22ca3d4c2d0c931be60c895a2b160aa8477f836d2ecdd82dadf5d320c7de3727b553234a686d168bd7a9fc3baa96077ee4805646348659dd2798df1a4c38fca654e9f1cecce4bd6a2a06f08885e6a2131d49062109f970f1247ecd17d5b2ab029be8202a3a7bf73a038324f3bd003d0f914100033e91400000205264000000d07f
theorem r76Len : r76Raw.length = 232 := by decide +kernel
theorem r76Small : r76Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r76Packed : packNat radix (if false then r76Raw.reverse else r76Raw) = r76Word := by
  decide +kernel
noncomputable def r76 : Vec 232 false := ⟨r76Raw, r76Word, r76Len, r76Small, r76Packed⟩

theorem check76 : UBData.cols.map (dotCheck (radix ^ 231) r76) = BRows072.r76Raw := by
  decide +kernel

noncomputable def r77Raw : List ℕ := raw_nats% [
  355, 428, 1182, 388, 1173, 127, 1387, 554, 733, 809, 1076, 1150, 529, 68, 173, 136, 339, 781, 68, 281, 1364, 528, 1401, 1068,
  953, 126, 1161, 400, 842, 627, 1122, 1025, 360, 477, 224, 807, 1413, 944, 1376, 42, 837, 1269, 33, 934, 535, 302, 733, 1181,
  707, 74, 1193, 539, 1391, 617, 495, 1040, 741, 61, 232, 320, 1051, 123, 826, 64, 204, 339, 1396, 478, 669, 1037, 400, 517,
  225, 1187, 291, 1188, 363, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r77Word : ℕ := 0x100000001b80000007bd600001244230001ccafec0021c52d4301f53d7e4517e8054f51f6c3495de394fc8de3ddecc166a073b357175aee019dd6264a79d9eb609aac7b81cd7cc529c70354e606813d8ce2c327d0d3b01870d2ac78dc95865049e54483b51ed3e382ac8b27a7558622b9869f85334b4020d55bdccd5ec4b59a68d056c63848419224baa7939e461d487a58dffe094ba9d6a0aa9cdbe8d42b9ea1d9e53d8a88e33dbc5b4f83093687dc77266c72572023f1c3175a13974519a2913823a413832e697f4db99a39b8999161601bcbf0450bc89668662facf9a30c0d5248a9b850badb5016df689eaa97842caa87b94b9feebbec3f8ae090c0ebe4d261be681c7e1e400cd4a6333c286d52b653ed4d2b73bd73c7d4298837c6c86a5a2c9fdee3e53f6068afbf18f9f8fee43fecf265f4d85fc2b04d67fbea9e6abc1c5684d103ad560643c7fb97d35cc087ab081f738ec45845f1bced035574005c18435c0c2251fbf5e902df0ac3760032d505ea0002cb33f900001d44bf000000c986
theorem r77Len : r77Raw.length = 232 := by decide +kernel
theorem r77Small : r77Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r77Packed : packNat radix (if false then r77Raw.reverse else r77Raw) = r77Word := by
  decide +kernel
noncomputable def r77 : Vec 232 false := ⟨r77Raw, r77Word, r77Len, r77Small, r77Packed⟩

theorem check77 : UBData.cols.map (dotCheck (radix ^ 231) r77) = BRows072.r77Raw := by
  decide +kernel

noncomputable def r78Raw : List ℕ := raw_nats% [
  965, 226, 429, 1332, 129, 932, 830, 574, 933, 726, 422, 149, 649, 1034, 1163, 749, 818, 1198, 971, 381, 846, 79, 1025, 861,
  101, 236, 418, 623, 1277, 130, 782, 531, 37, 535, 244, 548, 1290, 279, 439, 443, 813, 951, 724, 599, 122, 837, 980, 633,
  581, 530, 503, 808, 560, 1113, 1418, 1205, 517, 1212, 545, 810, 1255, 22, 1069, 473, 197, 777, 1301, 408, 643, 451, 234, 1302,
  29, 485, 834, 1323, 1392, 1406, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r78Word : ℕ := 0x100000005cc000001b81100004191bb0006752d380078b9419206f7015888549ae77fa365192f1f1b189cf1dbfad7cb9ca226f62b39e7ca72375547d2bd818331d8bce14712092f51b4525d822fc7ede87ff4d9aa0f37c2fde3aad641a9698a687f1a3cf4e4ee693dc0c88c9958b78263936bcf3a804fbabbc4da221f1ec19e4ba795f6fa818758c99a8c24ec7aaa37668ca86d701cdd4d31f7b3c090a4ce3110848953a008e0fb20f94211a273e67a807cbf4f6cfcb9d19afe4687da0c3e2aaed0958ef8fe04a7235c8789c3c1f0c63bb0af75b3e41cd19ce2657d90e037afc90f62745897c3079de93b31e67ade8cb9de17e3beb0a9835782fc76805d07a7c8b191d0372c6515af3484a80121511a59004359a7c49efe592f593a11d7afd445b0e4c6a6e22237b0a5974f3d0582607dad5c81d5f6903fd18a42f7616086c7868080b3983c806b77fb5485689f39f1094a680616bcc3556d3ed41fe8f5b31f7bdae09d00502f800a30ca799c2e03ec2abf98004224f4c000036b3b9c0000213f37000000d47d
theorem r78Len : r78Raw.length = 232 := by decide +kernel
theorem r78Small : r78Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r78Packed : packNat radix (if false then r78Raw.reverse else r78Raw) = r78Word := by
  decide +kernel
noncomputable def r78 : Vec 232 false := ⟨r78Raw, r78Word, r78Len, r78Small, r78Packed⟩

theorem check78 : UBData.cols.map (dotCheck (radix ^ 231) r78) = BRows072.r78Raw := by
  decide +kernel

noncomputable def r79Raw : List ℕ := raw_nats% [
  1187, 927, 1348, 635, 462, 815, 568, 132, 1175, 653, 707, 956, 952, 376, 656, 343, 1127, 1136, 895, 827, 1088, 482, 117, 1264,
  324, 446, 708, 310, 806, 154, 1141, 1174, 738, 879, 118, 1302, 699, 780, 418, 202, 169, 932, 467, 356, 1359, 883, 287, 907,
  942, 1095, 680, 1071, 909, 405, 231, 1054, 1111, 44, 989, 572, 145, 415, 479, 986, 903, 169, 942, 39, 972, 525, 978, 789,
  737, 728, 478, 350, 554, 463, 1287, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r79Word : ℕ := 0x1000000055600000195fa00003cbb710006023b210070e16898068bc08b5e4ff146e56739c6e100f4c2d53f41bfce49c409df423d80dddaac08ebc58e25754e0e78b9a3b39ba24adf64edceee22aa7006bd1d6e1f2487843ee13c4350fa4e17c489e220d26e87a4ad0e27e8c2aca2abf1d0ad383bad64382fbe66b80a9d9235d0da3f4783b481e0478e6660ded588edab02609cf2c6b92bad94255dfd54023d14c90b273ad7ae8ad9c4195cc95a4e51f6af33765bbeb1071c59be7c23d913d92a60ec4c3d233e3e50b20e4625d236b8883e3da02472b9ded3a8b47b523b0db7243276dfdff677cc6d5d1a2bc6e6b2fa8a33b0939e48f379bfaee1af4f45f89cec3b5ecd5fdffff8b267302a3b7f0de6a8352a331f75fa23a6d4076b49ea87e5853b485e8424bf9936cfde106e05aa7fd4b0a69366db2bed4b6f6ec880702432a5c128f9376502f2914a76fefaadc29bbb65296d8d425dd141f61d383f7a05af821ed7ddf9681d43cbc46ebdcbfe2b416037b00380b5099a003bd576760003294c5c00001fd1d9000000d886
theorem r79Len : r79Raw.length = 232 := by decide +kernel
theorem r79Small : r79Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r79Packed : packNat radix (if false then r79Raw.reverse else r79Raw) = r79Word := by
  decide +kernel
noncomputable def r79 : Vec 232 false := ⟨r79Raw, r79Word, r79Len, r79Small, r79Packed⟩

theorem check79 : UBData.cols.map (dotCheck (radix ^ 231) r79) = BRows072.r79Raw := by
  decide +kernel

noncomputable def r80Raw : List ℕ := raw_nats% [
  623, 813, 995, 864, 870, 1271, 501, 370, 1411, 1340, 236, 23, 214, 664, 1322, 1428, 1423, 661, 478, 210, 821, 1013, 848, 868,
  978, 1195, 1073, 1238, 1371, 982, 1306, 907, 1090, 294, 1084, 36, 761, 1147, 468, 757, 190, 738, 1062, 1248, 586, 1306, 1359, 266,
  1307, 313, 769, 1181, 452, 464, 585, 368, 1011, 1107, 257, 617, 329, 713, 745, 649, 886, 409, 790, 1209, 16, 33, 930, 981,
  32, 608, 1069, 1315, 1144, 913, 1069, 1166, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r80Word : ℕ := 0x100000004de00000178570000395b350005c92922006eddf9a3068f50bd8351c3486c655e32617f7ca9dbd0d195cc049622f8a33509ce88cd0933ccb8ef385075e41a03928d6ce8e09a3bb79549c300ace7ffb1eaacf5b0bb75b068fc547cf5857612f0066dc7379ebd4a87a5b73fa6d13df1528ce0849e50a7c09ae68b193c69267ffee023ba2ace24becd6ccf732973f174a57ddd7f5aa08c871178d865973a61c0a7cd911143febe4af1378d41346f9cc91157f34c514b7b9580dbe8cdaf8aa225b750ade9e6f20cb20118661251c6caf9261fcc1c412f425a619bff9d0efedd9e8053fbf05d58dde5c17f66c59c78f38680e88076ac1343bb7ac2ce4e891ce12f1c318c861253a89d6f05cf1e49a8ebdd3f41bb030f0521d9c4a44f160265e8ec47026c82233c33d2759ecb82040282128e704b3e7c8b3d83a9d5a8f0d317438f146d9f3abe271f4db5135e18695d5cff424917146c37ac612d32034c48bd271b9a41c967213f2f248146ec6129da5f33386dc37502046e010daf00498dfcd90003cd246f000025c3f7000000fa93
theorem r80Len : r80Raw.length = 232 := by decide +kernel
theorem r80Small : r80Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r80Packed : packNat radix (if false then r80Raw.reverse else r80Raw) = r80Word := by
  decide +kernel
noncomputable def r80 : Vec 232 false := ⟨r80Raw, r80Word, r80Len, r80Small, r80Packed⟩

theorem check80 : UBData.cols.map (dotCheck (radix ^ 231) r80) = BRows072.r80Raw := by
  decide +kernel

noncomputable def r81Raw : List ℕ := raw_nats% [
  443, 1015, 298, 845, 664, 852, 1209, 1014, 1136, 66, 52, 1404, 1183, 853, 1018, 1173, 84, 1394, 701, 664, 375, 866, 786, 264,
  91, 153, 497, 766, 1319, 600, 1017, 784, 712, 415, 1361, 1261, 1228, 1072, 629, 940, 578, 779, 1070, 341, 348, 480, 1251, 9,
  1375, 847, 282, 806, 843, 298, 1162, 28, 281, 297, 600, 852, 86, 1230, 176, 1241, 852, 1330, 251, 384, 1212, 1023, 307, 733,
  85, 7, 1386, 1182, 140, 269, 499, 924, 1418, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r81Word : ℕ := 0x100000005db000001cb64000046cbcf0007371def008ba5ab8e085840696c690a39a6ed5ea25b25442ddae28bedf77f66ab33aef05b2c6b2326fae6ca0fba2709ff6f8d46659290fa2c66707fcb2d389f891a116032c14b73b09b8ceaa8c8cbd6b5c1a108e19fc8b6b5f13d8c2b07cd5648687d70fd44fb8524f19868c7bfa024d253a5cb91c203343fda2cd2612a740d6583b407bb119f8c8fee8e35c8357fb94ca1b1cba86a758d17af629121714324668ff20cc4e2daca1af7a91fc78d3d7e4a8ab7cb1180e417dff7327a98ee7478ff13a6c17d0c915bdd35d07d7e3564ca6e69eb521e2d3a326d4742e3ddb60dce39be49941cada6f14e86f2ebf4d6d3ea5e63d7d0de9185253669f45d977575ddab45605226c391c5b6b7f30e9d418fb6abc4152ac99af2d09f5906991d28151cd1fde9bc8cf936018df30244517c1f55277483bc34877b8d52f518dd1bb05d7a2546ae07be5bfdaed2d50e9369d155adf72944d1e2732d80c21864c607d56ac8031c3aedc4246834d203fd09042449607700449ee4490003870643000022b7a0000000e463
theorem r81Len : r81Raw.length = 232 := by decide +kernel
theorem r81Small : r81Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r81Packed : packNat radix (if false then r81Raw.reverse else r81Raw) = r81Word := by
  decide +kernel
noncomputable def r81 : Vec 232 false := ⟨r81Raw, r81Word, r81Len, r81Small, r81Packed⟩

theorem check81 : UBData.cols.map (dotCheck (radix ^ 231) r81) = BRows072.r81Raw := by
  decide +kernel

noncomputable def r82Raw : List ℕ := raw_nats% [
  438, 418, 566, 847, 459, 89, 1282, 141, 276, 1303, 47, 777, 256, 1278, 482, 164, 382, 1394, 1158, 1369, 807, 690, 1076, 1327,
  781, 373, 76, 1266, 88, 654, 760, 606, 1226, 321, 680, 1353, 384, 1174, 416, 875, 1258, 408, 1138, 689, 295, 531, 812, 112,
  710, 687, 223, 1300, 878, 346, 208, 1238, 1115, 1392, 1309, 918, 753, 1078, 388, 699, 674, 1113, 1210, 658, 695, 1402, 352, 909,
  931, 1356, 1104, 1116, 316, 1338, 1126, 539, 191, 1232, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r82Word : ℕ := 0x10000000522000001938800003e803b0006687b27007cd6da69078317fbd55f41d55f4afe514d448a0494129ff2038e72620d8b13e54708619970e4dbbac0a14809a33a5ae420ccb46b59f5ecc0c260151b5516e6bb0dafcd1bca435e3bc5349421c9225cc77a5f02251c1fd93fd340a8a38bb7bb8debbfdbbc1ab90dee76e2b18aad89c30f8e55795d1c59a8bbd97d4cc70b54e989865ebaede2f8e7171784b2a89a992986c019fbd8b10722c3f063bf5a8b1eed0abd19ddc27a22c4eec477c56acc9bc99ff858d091ec1782904c3c8abead3717aa6f93bad7ea8e925c8465636cfc7751930214d3e30c26cc0849ccfdd87ea87cce27962e9eb2b8847481c36fc5420b5ea4e2ce5f537863b3fb73e29c29a5ca16d762512c9eb4932f1d9e099ee7f93c67054e346dcc00bc76d311b480b023d565e0c97b037d6b6b682578ef3732262ba71ff3e8d12c4942be410ca81d83d40ae1d8042457c8b2eb2644a0653e070bb1725d1971c55e37b61e76cd567958b07616e41bf108a121e1fc474f4b62cc05853253db00599106fb00047457b50000298d2e000000f557
theorem r82Len : r82Raw.length = 232 := by decide +kernel
theorem r82Small : r82Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r82Packed : packNat radix (if false then r82Raw.reverse else r82Raw) = r82Word := by
  decide +kernel
noncomputable def r82 : Vec 232 false := ⟨r82Raw, r82Word, r82Len, r82Small, r82Packed⟩

theorem check82 : UBData.cols.map (dotCheck (radix ^ 231) r82) = BRows072.r82Raw := by
  decide +kernel

noncomputable def r83Raw : List ℕ := raw_nats% [
  1323, 130, 664, 312, 498, 524, 1112, 852, 1083, 82, 82, 1198, 331, 754, 451, 814, 504, 547, 212, 257, 977, 1416, 99, 91,
  178, 111, 9, 735, 1009, 96, 874, 790, 1029, 240, 271, 1326, 1303, 1346, 410, 892, 1247, 824, 285, 1233, 277, 878, 83, 107,
  689, 609, 715, 896, 888, 991, 374, 162, 262, 1208, 1256, 430, 1094, 193, 716, 687, 1338, 995, 326, 685, 542, 133, 844, 271,
  186, 971, 452, 430, 881, 366, 1352, 625, 329, 13, 221, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r83Word : ℕ := 0x10000000130000000542200000c9f44000147bc2d0018e6c2370180f04477133214f616cfdf307e889bc2ddac55a16770756666f9358c6f59438a7b1a504880e7ed9d6f3e79089bd4f47b6570ac26d9ae436d4b938979855ec142c49c7654e8c961cf28810c84bb66e62a10e013782cdbb8844c0863b03e8efb2e5067a34fe2b9c91425aebd25f22aeea1c960775c5006b0caa07411c80463f1bdd08db9d1b7f394a59307514e00a714163f67a9aa2b57477d2ca30e6aaee909aeb15c960407ead5425e272154d80ef0fad3403e23099c8e7968c814f4e248c302eb7903da0eeeaae2f1fece175577faf8822a21231c5218484295dc901a02de0f0bd27c1b59f1eccdb0ba1cbe19640be5e3ecd2ad74fb8a819c7c1da44f8c7f8674dce629f2deff186151cdde88892759f63a16706faa22bf6bd0ab457aa2eb62bc544b2c636353a477649b76a2b6b72fa6e3160d26975d63dff831dd582522f9f19de45e6e32c0a713806795bd58e08420a8eb8c0f5c0877fb8f21b56529b8c2f2d71151f5813e316640903603e85160fb00412de2ae000359cbe80000206595000000cb1d
theorem r83Len : r83Raw.length = 232 := by decide +kernel
theorem r83Small : r83Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r83Packed : packNat radix (if false then r83Raw.reverse else r83Raw) = r83Word := by
  decide +kernel
noncomputable def r83 : Vec 232 false := ⟨r83Raw, r83Word, r83Len, r83Small, r83Packed⟩

theorem check83 : UBData.cols.map (dotCheck (radix ^ 231) r83) = BRows072.r83Raw := by
  decide +kernel

noncomputable def r84Raw : List ℕ := raw_nats% [
  516, 886, 700, 1358, 1077, 1072, 1220, 998, 434, 1278, 805, 1036, 1382, 1326, 1240, 86, 160, 1309, 897, 1356, 35, 1055, 568, 302,
  978, 1356, 316, 753, 407, 932, 892, 722, 854, 402, 1123, 465, 169, 1343, 1199, 73, 805, 370, 1158, 938, 468, 1356, 238, 952,
  903, 1367, 451, 120, 938, 307, 429, 745, 1035, 387, 438, 552, 1280, 1133, 397, 57, 613, 1207, 744, 1142, 666, 1337, 705, 94,
  876, 720, 1402, 752, 386, 1287, 585, 418, 1417, 484, 627, 332, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r84Word : ℕ := 0x100000001a00000007bb50000137c3200020f4bd100299d3e22029ae0f1e3226de6cc8081a0d0d22e965376bf5c034d24d235d386b863ef398f80c3d7e55eaee8a307c138c9b332b98aa714b47be5d4e44ec2e272409e291299e2399a8603a63547cae67a87e6a89ba9feb96e4c52724def97358437479b6ed7dfaf669942483506299f96a8ee9b7a7872a1ce580636bfb6e091cdceff12d3b8d01fa0ee521c086bc0c6ed086222b435790ae11e7c1230802dc1503cd01434fd972642eea4b65bda39617e7240942333906055f6df22a251f05277ba2009d5e824a44aad367cdb160c607eda44aa09056bb0e05a4eda126dbc6a81a6304f8f898fd9e0fee1394c93e9ed0ff5ab5905fe5fbbf0ee3f0272bed6944371fbe0bcc0de37651f7e910fab51c03947e47f4be712fa75b23cfe0f6caa55b59e147098ef26e0713a6d7118586d8cdd5d7a6dd83c3ca0f8ebcf4ca0db6fa2aa542db4aa1ef372744f3c6b42b1e13f374a8ebffeba921012083facb6b79799ab73f8677e4f657801e96dedc57e0548ac8a9c45b040a107054e97117b0055066e650004345ead000027bce300000100a3
theorem r84Len : r84Raw.length = 232 := by decide +kernel
theorem r84Small : r84Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r84Packed : packNat radix (if false then r84Raw.reverse else r84Raw) = r84Word := by
  decide +kernel
noncomputable def r84 : Vec 232 false := ⟨r84Raw, r84Word, r84Len, r84Small, r84Packed⟩

theorem check84 : UBData.cols.map (dotCheck (radix ^ 231) r84) = BRows072.r84Raw := by
  decide +kernel

noncomputable def r85Raw : List ℕ := raw_nats% [
  1121, 1164, 1272, 1346, 755, 907, 1320, 526, 921, 744, 438, 305, 704, 415, 1357, 61, 1315, 353, 647, 733, 461, 677, 192, 266,
  59, 1113, 360, 650, 691, 56, 552, 1026, 425, 449, 352, 616, 1101, 251, 902, 610, 937, 1216, 1098, 1044, 573, 1374, 597, 1371,
  1306, 1168, 439, 354, 857, 989, 168, 253, 901, 469, 1276, 1244, 136, 555, 577, 428, 935, 1211, 1313, 692, 115, 231, 886, 276,
  652, 805, 895, 1268, 180, 834, 455, 1173, 1045, 526, 1208, 890, 55, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r85Word : ℕ := 0x1000000008c0000002378000005940a00009e9839000d6577ad00e73d79a50cdfc8bef29b51d6055150849aca4b8b7fee3a2db5be03454750219ecef60a6f64b804533fc14997a53e820538a47ee221dcc308e969ebd115a6b47e6935b6e98bb3abac8ff9fc2c55e03b6d9860d990d5da6a27b8e5be8fee98b01e1d9e454b79aafabc1734f75523e3def1cbe143c49dec4f34a00bf3dc0b25209c3ebe5064559ad50e5cc1f754df7ba6377e86c62aa66fcb59a37584142e1bc9213d29512622fa8dde90b89a15a3f8adaf6597057735332a0ff6811aa841befb9ecc2f6b1331ae24f2b44529b6d191a83c37b38ce4cdd7e8c9b7801b0c24fd24a3f243e7deb13525a4f5ed71cafe4b698eb6570d380eac9db71ddf17d19a2858f31a4c4c286ee66c915b5de60b0768958d1c4c6f0c9140bd7332d1940857ebaae398652ec40899eb47c9ee1929487bf4a799fa4413936f798964a0096d6d480a90565aa457cb82713440d6adbf2b091f0eb647138102cf162681eda4e734392b6a8effecf0060783b7c5011f6942371056ce4a1397145e059228e21a005842369000044d4c700000276c80000000f2ed
theorem r85Len : r85Raw.length = 232 := by decide +kernel
theorem r85Small : r85Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r85Packed : packNat radix (if false then r85Raw.reverse else r85Raw) = r85Word := by
  decide +kernel
noncomputable def r85 : Vec 232 false := ⟨r85Raw, r85Word, r85Len, r85Small, r85Packed⟩

theorem check85 : UBData.cols.map (dotCheck (radix ^ 231) r85) = BRows072.r85Raw := by
  decide +kernel

noncomputable def r86Raw : List ℕ := raw_nats% [
  516, 1329, 804, 1232, 823, 1324, 574, 568, 1331, 860, 376, 950, 945, 350, 1107, 526, 807, 752, 951, 501, 1096, 901, 5, 845,
  1297, 521, 1308, 119, 959, 1408, 71, 410, 1090, 1051, 316, 903, 558, 864, 415, 662, 734, 309, 860, 1392, 1034, 1167, 583, 626,
  801, 289, 500, 1048, 1191, 557, 1287, 516, 299, 1347, 551, 78, 280, 710, 1149, 832, 399, 1417, 296, 686, 1232, 1266, 403, 699,
  1155, 842, 1291, 374, 406, 345, 1339, 810, 1207, 1271, 765, 57, 1382, 322, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r86Word : ℕ := 0x100000001980000007e97000014dfd900024f49b30030cd188c0330fb94c12c03d573b801eb4e55173ed78b442815c8b1246675c7fb248fd4ec9510e523e9822e1bca055229f5bec40838a948883ccf42978e7fa75b3e3469988fd68973b42416315c1a7058278c3652ec69fcab9d4bc6ca450ef17b6ba13ce6c52f0468b612dbe75c4d255e4f2629af458d6890789c845fd979beebdc28692919b9d5aff87412f05bf8fdd938a1f980906e9d3ad2345d9434c351e7847728127d83c61190ba50e987a3e37979ccd9394f77a7beb2d445e5d7c021511967b57f11cc25f4a4b4973fa3fb25ce4abf100cf606a19ea9078b368eb8779324b5f6b5aa373df38817bcc83c16b1754de5db427a12f0890749933d1695f871ebb1bd81699ab28c613e5aab03839eea85084b942b36a807767306fe4e73cf8897f52c79ccdbc8afd3bc77dafec580b53cff97718414b78a6ca662b929438cb8dec7aa8aef42f9d6306e4058bac62f6b0a262a23ecda9d11ef856eb61d9c4c1d376da78dbd931ee7b6bb4fb85c010b615d67a7bdeaa7e3db910298570886c674066d98fc420063d8b2ea0004c7185a00002b5a6800000107ca
theorem r86Len : r86Raw.length = 232 := by decide +kernel
theorem r86Small : r86Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r86Packed : packNat radix (if false then r86Raw.reverse else r86Raw) = r86Word := by
  decide +kernel
noncomputable def r86 : Vec 232 false := ⟨r86Raw, r86Word, r86Len, r86Small, r86Packed⟩

theorem check86 : UBData.cols.map (dotCheck (radix ^ 231) r86) = BRows072.r86Raw := by
  decide +kernel

noncomputable def r87Raw : List ℕ := raw_nats% [
  1075, 230, 350, 1178, 118, 280, 953, 353, 80, 1273, 754, 1086, 1218, 400, 723, 2, 617, 36, 1374, 351, 1171, 403, 340, 886,
  915, 609, 295, 435, 765, 264, 1168, 1055, 1301, 661, 1129, 964, 179, 979, 334, 594, 885, 618, 315, 946, 157, 7, 374, 208,
  1217, 83, 645, 588, 1171, 1405, 259, 468, 884, 727, 1336, 602, 1226, 444, 939, 724, 581, 1150, 537, 903, 939, 1161, 546, 1385,
  393, 454, 1079, 1401, 1416, 1002, 649, 1045, 104, 573, 912, 405, 363, 247, 1064, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r87Word : ℕ := 0x1000000047f000001750400003d48910006ad6ab6008a68906008deb7de1a77e447f22e5cabe4e880117e410f331c95ed8755b8f2f28ce7e18dae6c716f525a2b8d9d3efbae9525251e7ecc049e589a2bd7e75906010a3a12c505cb5a7afd7ec625a55887d4189cbeb404a1baa4bec437670f8414a1601edea43425c7ed7044c4bda956fdf8c21157840f366b27ecd19766d3a715a2379dd5bea2cafbd263bf9a066041e40a0a5c00546495622716d2673d1b4c68c4b7f40983b47acd3854b00f10a4c7fa27192a57081321d54467952feeea0d2af1b78d4ad07f68701780dd84d40dd6e19a6e3ef97dfa78a05ea275ac8a5ad57cc3550e59ae4ef0aef4d2df8ef20cf97c5cfd3dbb57407ee26d1f6646acdde4e05e695bf2db5c9f903b18df3ef9da24dd535d026236146665973a551c9b21463b95b5aba3de5bf6e7e4956869094b6d183e1129b6fd3260a9ade01fe2bd6c0212f9e849f2e54eb1c6046d61494d9f2bbd6af74feb9e62a6413180d07084d7b7c535bad88b0a1bf6bb960edf2a00b00102fdf119a40d7e0defc19fee88f1951a02ec583000f39f067fdd1f6b006469282e0004c060ed00002a21f4000000effc
theorem r87Len : r87Raw.length = 232 := by decide +kernel
theorem r87Small : r87Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r87Packed : packNat radix (if false then r87Raw.reverse else r87Raw) = r87Word := by
  decide +kernel
noncomputable def r87 : Vec 232 false := ⟨r87Raw, r87Word, r87Len, r87Small, r87Packed⟩

theorem check87 : UBData.cols.map (dotCheck (radix ^ 231) r87) = BRows072.r87Raw := by
  decide +kernel

noncomputable def r88Raw : List ℕ := raw_nats% [
  124, 1103, 462, 655, 901, 447, 1009, 536, 79, 1272, 876, 719, 1370, 203, 146, 1085, 977, 782, 386, 662, 1189, 363, 960, 1145,
  739, 674, 442, 476, 723, 348, 269, 823, 595, 359, 1303, 741, 480, 873, 1222, 1286, 1147, 899, 1253, 523, 265, 777, 209, 655,
  634, 1252, 158, 705, 682, 825, 64, 1070, 208, 554, 200, 737, 1167, 53, 940, 1018, 135, 1309, 624, 484, 494, 131, 716, 305,
  1028, 817, 548, 667, 665, 422, 442, 498, 403, 76, 1332, 1395, 1075, 27, 841, 1414, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r88Word : ℕ := 0x100000005de000001f2c70000537e770009417a1d00c313afcb0cb54f23c2ae961e628bef82ec86a5d1e70e0de2df3587535e096837917710c27cb77edbd0de20eb8523bf72b43d45ae2c37cfd1b6f0f810685465368c01953b335f0e952282f6dbd98dcc5cc2534548347dc73b3d4ea17aeb0fa2715cd4e7c1d6bdb13b3e2e278c2b8dd62b93e7ebd21c3c2e45da941a462614e781845b60586e45063aba963cb8541e44e3adc4dbcafea621829e1cdf77458a54775f52ca9708d8d1958f49df5db8b6b2b69f622427e1a233303356f01fb8a99043b2a72bb22d628ccebf90d62b3468c70ce195ffa2a7a4abe6b20711a9b9bde4e911fdc9a8e8ad8c696a7a570dffb6b0fec886517b01f2a0425442c9c1bed1762c3a612df56dbc3d46274993f856ef11aa178e4495a50f62633bb18d559f3fe2a76c42f73fe243c1cc17c5afddfaf6a634b2766e578fbd833f551bd694d5779edacdb991cbb827bb4ca65647c52cb3c65047750d37271db33f75ded278f79445feb7fd2c07f124466b33f87d85a1253bdc21810e720db24d3f24896de80c3c79912940cd5e17595191ce3806599b8e2d005f73143b000474dd89000027e0eb000000ece8
theorem r88Len : r88Raw.length = 232 := by decide +kernel
theorem r88Small : r88Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r88Packed : packNat radix (if false then r88Raw.reverse else r88Raw) = r88Word := by
  decide +kernel
noncomputable def r88 : Vec 232 false := ⟨r88Raw, r88Word, r88Len, r88Small, r88Packed⟩

theorem check88 : UBData.cols.map (dotCheck (radix ^ 231) r88) = BRows072.r88Raw := by
  decide +kernel

noncomputable def r89Raw : List ℕ := raw_nats% [
  1173, 1064, 632, 1317, 1046, 659, 1117, 465, 969, 1370, 994, 141, 1298, 656, 1116, 677, 397, 1065, 1314, 1291, 1189, 1021, 767, 330,
  543, 1315, 1041, 487, 6, 333, 1058, 1156, 803, 389, 1408, 1295, 394, 1095, 1380, 360, 797, 676, 446, 530, 51, 1427, 962, 1299,
  1259, 1174, 634, 926, 960, 1060, 1371, 1030, 650, 528, 18, 1051, 130, 562, 474, 804, 194, 501, 1210, 7, 466, 790, 877, 621,
  1316, 200, 668, 1127, 277, 877, 1275, 368, 536, 698, 191, 1198, 325, 96, 804, 557, 545, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r89Word : ℕ := 0x1000000027a000000ccd1000022517f0003d6ad530051eb487c056a117eb14b9034a07b7e1041e1dfbefc7fb62c68a9601bd3bed39064866a2825638f301b95b9ac622b124ab8eed0c3e89a8476d26cd5fe3f4052b0075c10d8e490c575fcb5e5216767451f2a4e814e8395a6ce03c4981845051ab3019f009920eda8f01eb5fe10eb53da0a46c3562d8e2dd97935ae317a3cf622a78cd653f58b8c2b230b747802c812021d91c222e8fbcc8099e83534faf68ea99c66b3c4fd7e9170878f1ec4b0ba32801b1f373eb94bdc311afcd6145d5eea882960b066c682725a3725b892026e0e12712abadcd2bbf1c8e979ef2ec1fe3f61535d0437cbb70460ee41522d358976eb5cc92b36607c6527ba90c1c9344c4ff6ed4fa2a285a6adbe4ac37b567300cc40b874424b2fcb0021436e41dd83a4f627d8c5e272c8983f5cc4ece03d5e3839f6a8e205a4f8a50cff927d36907ac802f9128d0f9a5d502d87d3ebd20e8435c32ea09e5c00f0d228025be061714ef70cf4dfc8607ea82f837d86e633c0d7536ee57f7990bd599009cb12784a03dab986f3e868a85ff2c2e4c1650b22555d73dc9f0637ca230c006015819b0004a0f8d000002af4c6000001102b
theorem r89Len : r89Raw.length = 232 := by decide +kernel
theorem r89Small : r89Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r89Packed : packNat radix (if false then r89Raw.reverse else r89Raw) = r89Word := by
  decide +kernel
noncomputable def r89 : Vec 232 false := ⟨r89Raw, r89Word, r89Len, r89Small, r89Packed⟩

theorem check89 : UBData.cols.map (dotCheck (radix ^ 231) r89) = BRows072.r89Raw := by
  decide +kernel

noncomputable def r90Raw : List ℕ := raw_nats% [
  1271, 913, 1376, 419, 814, 559, 921, 306, 271, 318, 1263, 809, 263, 740, 682, 1180, 1105, 1162, 1254, 379, 651, 796, 344, 334,
  1035, 713, 1338, 831, 77, 1413, 322, 1014, 1182, 1348, 378, 559, 19, 1120, 1368, 1293, 1336, 644, 1101, 1306, 517, 29, 228, 238,
  1297, 232, 1130, 1395, 1374, 777, 169, 346, 1309, 902, 936, 382, 978, 780, 361, 1016, 480, 476, 996, 425, 307, 951, 1411, 1254,
  569, 1096, 80, 1001, 384, 474, 345, 590, 637, 954, 818, 1383, 1182, 310, 143, 16, 1160, 976, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r90Word : ℕ := 0x1000000042a000001677d00003dab7800070607950098402c440a352553fb906274fc05c264fb23c50b4e7fc14e6617d703b221bdf2c1aea083aeb14fe075b1778385182a56857d28c376b767c46f4118606baf4c40cdf75f36c012dcd352bdafdd3d88b3e2969e7d2ff019acb286512f89db3b2e6b10cf41c0fbb68740cfd8819a3cb9dce80a0a0f4ae0c88980591ac8dbf1ec3eda443e3f823f3d73d49dd4d05cc8c2b1a220eef771a36d7bf148a5150dce9ac67151f975c23efcbccca7069ba06037cff2dc6f77fd34f2bedd6d966f8892ccce3d15e6f83164d27eef595f75a7fda9c60cb66d96d675429dc465b01cab37d9921c75d4036b5b2f748c37cd687911367d748f1654baee2d09a397ddbf8e46634562282b8db6303b33e759122651010f8ab91d6890481e7dba8c867a53633924fb798ecf69b1ed529d665ff4e19bb12e501db43c17271b5b9cf5771454b7fbfb998455ec3d0d1211c3bd040be1c63534b7fbc5f224dabc0a6f41c30f8620bc9e614aa754068de6fefe794469f4d46b366bfbc1d2c5cb94ad4d1431df7ab173a74d377157090378482cca6d81dbdc90b717681359b0a8076474a922006f11aeec00052d85d900002e00a10000010ede
theorem r90Len : r90Raw.length = 232 := by decide +kernel
theorem r90Small : r90Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r90Packed : packNat radix (if false then r90Raw.reverse else r90Raw) = r90Word := by
  decide +kernel
noncomputable def r90 : Vec 232 false := ⟨r90Raw, r90Word, r90Len, r90Small, r90Packed⟩

theorem check90 : UBData.cols.map (dotCheck (radix ^ 231) r90) = BRows072.r90Raw := by
  decide +kernel

noncomputable def r91Raw : List ℕ := raw_nats% [
  355, 115, 1383, 42, 1193, 388, 910, 162, 991, 857, 532, 431, 1119, 733, 928, 123, 378, 425, 22, 97, 41, 175, 744, 1174,
  886, 479, 1326, 320, 409, 1401, 776, 1269, 509, 86, 766, 1138, 305, 235, 1282, 992, 975, 19, 1146, 565, 829, 183, 673, 1281,
  428, 1297, 1120, 266, 1349, 17, 1009, 556, 1336, 744, 372, 1301, 289, 3, 150, 223, 1359, 943, 356, 332, 657, 43, 774, 1259,
  168, 174, 733, 243, 441, 398, 698, 264, 1288, 676, 791, 129, 835, 488, 175, 742, 1001, 441, 960, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r91Word : ℕ := 0x1000000041b000001633800003d22870006fd6308009832c9330a416bc72c91dfa60496def4f01151acd264e248f046bb07b45132577b25d42911bbc5bcc81ae4cd20d22eca4db0a405daebe0c7bb945fbbb3f220670664ca80ecf3d2111deaa30ef8fd7461b90e06d9da1889156cf6e85dc3a5992d1c791e485a5af42442e88dc95dfe0d3ec80a95e6dca3484c6b95009e29689eb879fd6cbda4ffe99c5128f4f11cb4d80c1594ce6bbd3920c152d1515e0eee6fd36d3e7b5d8cc20088cdadd98a5431a2e602432d078f3d1443bce8b793b14e9d2411aaf965d1a9e2e368893d8c6a4642e9bb446bb60a126256bc542386885cec746dfa329cf773c9709965693b2cd9a970ffb98a5c02ada2a4f116b1905669648cfa89dc19326434e237d4b4003bb93b3c95764fd533c648efeb247c6d65854390c98a0e28983823667ee120515ebae16b2d99626b5b2495b3fa2971e3ed8dd45f38508a645b4d6348ed427c67ada31563bbb3b412c3369991bd1806765d76f3246678cdcf9d4b6c2f93304c55f13c7262f3447e07ee9864b40e848cda327dd3a903dc1cd2284cc3356fe0e45674993b87cd1451585f1da5075106a2d4024500623978d4000485e566000027b012000000e28d
theorem r91Len : r91Raw.length = 232 := by decide +kernel
theorem r91Small : r91Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r91Packed : packNat radix (if false then r91Raw.reverse else r91Raw) = r91Word := by
  decide +kernel
noncomputable def r91 : Vec 232 false := ⟨r91Raw, r91Word, r91Len, r91Small, r91Packed⟩

theorem check91 : UBData.cols.map (dotCheck (radix ^ 231) r91) = BRows072.r91Raw := by
  decide +kernel

noncomputable def r92Raw : List ℕ := raw_nats% [
  661, 22, 1058, 258, 379, 360, 668, 1017, 953, 206, 51, 408, 785, 288, 904, 1101, 1387, 1201, 1152, 1305, 130, 788, 1363, 349,
  197, 302, 389, 284, 683, 175, 654, 918, 27, 414, 736, 514, 1262, 318, 509, 408, 334, 524, 458, 1292, 793, 14, 709, 629,
  1173, 1107, 303, 1024, 398, 250, 742, 589, 285, 949, 717, 172, 1330, 546, 740, 147, 249, 1336, 1107, 520, 186, 253, 233, 187,
  284, 607, 719, 662, 1274, 309, 414, 327, 259, 122, 194, 272, 599, 118, 721, 794, 650, 965, 919, 601, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r92Word : ℕ := 0x100000002b5000000e994000028bf0e0004be330a0069562374073f0d68d369485916531131de749f062cbcee9f27e7c58f574cdcb458de2dd5386065fcd7c1a801d7904dc9e40434981c772ed30918d4c2d8b20f09204d4f090800c70564b8546e834edb69573a30b244ee29c91855b23e182ddabb505e63dfa2540f15f06a64ef22f99426b71daa55b0c42df96b83d8d1456a107bcb498ed99558a50cc86b2936e01019145841c95aedffae9d0543b78cfb29b39505fdaf00a5732a11c6c42421f91e55bb3169d7b4db4dcf12882de5e0752fcd57b131e9b4ad0d0ff8afdb443514d43d0dcc41c086c0883077e23d368a80c3d73f601020f64c176988146dfa84f37bbaf5553c5d114c01a253054a7415efccf78a4e7c4f851aef038d84b93eaacfa6aeaa2ee64c89c4d90e1a1517bf35043f180936c1f65f77522934fd4c793d619ae1bbc8839efc782d52047f4a01274847f968338252a5e2704b184e6683847e002d35fd76fc92786d17f46d382364fa7b43753bb07f5f293a5a0c588cd6f6251db8b04893cbba5c8c19db48fa8bfa6a1d1adc321d237cd7c4ee944524981ec2b41f48612e96607e8b6c69355ce72d44870661fa06ca005cff314800043809ee000024cb34000000d5a3
theorem r92Len : r92Raw.length = 232 := by decide +kernel
theorem r92Small : r92Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r92Packed : packNat radix (if false then r92Raw.reverse else r92Raw) = r92Word := by
  decide +kernel
noncomputable def r92 : Vec 232 false := ⟨r92Raw, r92Word, r92Len, r92Small, r92Packed⟩

theorem check92 : UBData.cols.map (dotCheck (radix ^ 231) r92) = BRows072.r92Raw := by
  decide +kernel

noncomputable def r93Raw : List ℕ := raw_nats% [
  726, 513, 419, 1270, 790, 114, 429, 333, 780, 1354, 807, 364, 942, 1380, 965, 316, 1021, 384, 1366, 757, 630, 504, 1109, 467,
  1252, 682, 1229, 953, 699, 1220, 1319, 178, 774, 1299, 1290, 1214, 7, 31, 1177, 818, 703, 712, 176, 451, 167, 554, 45, 742,
  873, 725, 727, 1425, 1353, 111, 1387, 196, 1314, 1397, 1375, 812, 1004, 1200, 163, 715, 1172, 1366, 1204, 1397, 895, 618, 1138, 1240,
  395, 783, 1217, 1159, 494, 890, 789, 108, 241, 654, 1407, 111, 1284, 1184, 1159, 1248, 1397, 61, 1286, 1050, 1233, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r93Word : ℕ := 0x1000000052e000001cfec00005236a40009aa99c200d85b96480efbe152c4db0cf0ccd99ae1615402b82e8058c68f266ee110ca0836c5262393245b0e609e7ade1b7d21fa7f60576a465768411a2dc3a5edc3032a734de73a4996935e78cb00bbd60b767905e26ea4eebb0a694add429d9dab519823a309082517dec6bac9756e9116d38b9ac2f7568ee93606e92402bdddd2da86f199fa25147f83522cef7f73729262a6958b4243098e71644f469a4cbb8d5fd1d83e61da713556180d4739b90caa32ac22f66fdcb4b22e02c0c10681d33813536e42b1eb9f65fa968e2212bb7bfd37155eb2d03a9123f220a6563954e1d164332b5591d03957c812571d208137e7fadd827555e8e9aae1b539d409bb1c29c978c6366c2055cd9ba188f0abd39a64bd59241ef1de531422a5d2494c7f6babb670d994009c778a7b95ab98090f2f101b42f739fcffd4b449b421fd735863e140d6f9ec7cfda4f004007574197270819e85a4d86b9233f2062c7662c8b41e7aa2236fa4814373e2b6b77211a7522cf0644e152d46e62f361d7c2609456c6aacf8f99204ea983f53c15813b49f56f7950ad8b177b04f7aa5db475ab915e8972e71a5191197b80b254fa65e009e4fbaa40006eadd63000038f7fb0000012e4e
theorem r93Len : r93Raw.length = 232 := by decide +kernel
theorem r93Small : r93Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r93Packed : packNat radix (if false then r93Raw.reverse else r93Raw) = r93Word := by
  decide +kernel
noncomputable def r93 : Vec 232 false := ⟨r93Raw, r93Word, r93Len, r93Small, r93Packed⟩

theorem check93 : UBData.cols.map (dotCheck (radix ^ 231) r93) = BRows072.r93Raw := by
  decide +kernel

noncomputable def r94Raw : List ℕ := raw_nats% [
  1379, 784, 198, 295, 518, 782, 252, 156, 17, 1411, 141, 110, 1268, 312, 1365, 673, 862, 986, 779, 1366, 576, 1197, 731, 810,
  1168, 1176, 457, 1365, 22, 454, 1381, 123, 359, 612, 193, 836, 15, 107, 590, 899, 411, 226, 97, 1389, 871, 1322, 785, 1397,
  961, 1362, 1235, 1279, 1029, 495, 23, 758, 484, 58, 925, 834, 500, 689, 348, 1031, 869, 780, 200, 417, 194, 639, 464, 70,
  837, 991, 507, 682, 457, 1206, 587, 354, 519, 934, 1171, 357, 783, 1215, 283, 243, 485, 570, 804, 1248, 887, 92, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r94Word : ℕ := 0x100000000ba00000035f600000950a800011f195f001a3b14e401ea7aaa331daa835844861de0a1c658a0e57c93755dfd5d85eadc2be7466bf462ffbb3155e72d1b6bcbba242e05ad82aeb9bbfcf3594bfe152ae9744d076b6be240b7928a423526ec43d5d3241aa74a830523e9b61dbe32dda6dd98524794cb3ab40c0ef2fc4e5fe703579f36dea0a16e45a04403d326df457a158a67614f745216e16ba73a0aafcaf48a1ff5dd9c47457314e210542d24c864e2824bf0457f80bc5002a11b8cdb6d63780899e49e7da8f1d31dc17b684d7c90f546d560c8b8cf2ac85e7a9a8b72e45121ca2a7ff0016792a9fc38178d2343024a26842cbf5277969025f6241abed89e9e81b962d0266233e23ebc6494f0d2269d4e6e6b26d3939cff367f5cf5a72b1aca6cfc7e096722d8f89766743d01ebf522a540ceaa76bdd59330bf140efaef7938fe27dd3752610e118129859be78a3cad9a7f5ed9e3591237bdb4e7a175042de83d00b9f3429755f17fe63346e509c444aad2ddcde21d54eea889d2d36dc10038b18edbdd9c9c414e8963a97ac626eba881c268591b64f5280e7a6d467e9e219d159ac5f3908fb770e9b2489d15b5a817dfc64fa87c1cbe9ec2086176bbb60077b19d6800054ea15500002cf52e000000fa50
theorem r94Len : r94Raw.length = 232 := by decide +kernel
theorem r94Small : r94Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r94Packed : packNat radix (if false then r94Raw.reverse else r94Raw) = r94Word := by
  decide +kernel
noncomputable def r94 : Vec 232 false := ⟨r94Raw, r94Word, r94Len, r94Small, r94Packed⟩

theorem check94 : UBData.cols.map (dotCheck (radix ^ 231) r94) = BRows072.r94Raw := by
  decide +kernel

noncomputable def r95Raw : List ℕ := raw_nats% [
  1008, 472, 495, 1335, 660, 901, 620, 618, 16, 908, 881, 462, 1002, 824, 1092, 448, 426, 176, 860, 542, 1013, 979, 1147, 64,
  949, 1383, 979, 157, 1177, 824, 1172, 1361, 151, 943, 720, 411, 667, 952, 692, 351, 967, 1213, 317, 496, 270, 743, 663, 463,
  878, 917, 1391, 886, 883, 59, 969, 1157, 590, 643, 734, 53, 533, 575, 1330, 1213, 469, 372, 463, 989, 910, 840, 1165, 92,
  1074, 376, 166, 950, 183, 1296, 410, 253, 1382, 685, 22, 512, 612, 627, 1406, 911, 1014, 1117, 512, 101, 318, 430, 1054, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r95Word : ℕ := 0x1000000047d0000019623000049065d0008b8e46200c67065940df97a61b7cfcc42f7833c405d37a5b160802b3549261f4fd3303f9293bf7f7d677a538aeac762d7e96f99b458f6038528c8231db2f5a73c03c53731f40a49493d67299723e52134928abfab2fdeed9eff514c3e2fa83167ec9a730a0a62dc10f1b9187917624f8e04360c7892976320b56361bd1bbe7a3ff77aa4ccf22f1ae3556ffc27f63c242da72879298cc378dd738456f9a91bedb64d79ee6889422d7ce5994a210c5542be6a05adb3b9d8524443fd9319ed6102f96b24b10f595c0613e19e39dd2eefe23874a40fc50a2839f876c5807c56bba9e0ad170843239544448643a4868374a5b93064d558427a29cca289a05a6a4c57117f45759640081c88b85f95756cd94f051ec3a16d7bc74eaad857c8dc3cdd865daecd9f15b63ffbe0a5beccc00fbe612eace61e99feb0011dca6c70d81da7c4d28be17d7a602000c4e717c2753e64dc5b28dde0cd0c9ba900d22e7d60965fb0f433d23a7c610c23171a473e3c963a223ce2595998ba6d214027aca1c351ce792f286fbbe5181bdc2d05a064dfafbd4d7abd279955e43e01f698e7b7a5b90658cf8f65f7f5178b76d5521909488a0876f5a6093df9ce100082d1ae360005be6102000030251d0000010b8d
theorem r95Len : r95Raw.length = 232 := by decide +kernel
theorem r95Small : r95Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r95Packed : packNat radix (if false then r95Raw.reverse else r95Raw) = r95Word := by
  decide +kernel
noncomputable def r95 : Vec 232 false := ⟨r95Raw, r95Word, r95Len, r95Small, r95Packed⟩

theorem check95 : UBData.cols.map (dotCheck (radix ^ 231) r95) = BRows072.r95Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P4R072
