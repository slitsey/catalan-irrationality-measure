module

public import CatalanCore.GNV.Witness.TablesChain
public import CatalanCore.Krisman.PrimeDilation.KrismanResidueRing
public import OAI.NumberTheory.Catalan.Polynomial.CentralCoefficients
public import Mathlib.Tactic.NormNum.Prime

/-!
# Scalar tables mod 1429 and their bridge to the rational recurrences (shared stage A)

Small literal tables (inverses, central coefficients, moment scalars, boundary values,
harmonic numbers: a few hundred entries each) are checked against the recurrences that define
`centralCoeff`, `momentScalar`, `boundaryMinus`, `boundaryPlus`, `harmonicRat` and `zetaRat`.
`Gd x a` says the rational `x` is `1429`-integral and reduces to `a`; the bridge theorems are
`gd_Mt` (`momentRat i j`) and `gd_Zt` (`zetaRat i j`) for `i < 315`, `j < 279`.
-/

@[expose] public section

open CatalanCore.Krisman.PrimeDilation.Carry OAI.InternalCatalan

namespace CatalanCore.GNV.Witness

instance fact_prime_1429 : Fact (Nat.Prime 1429) := ⟨by norm_num⟩

/-- The radix of every word of stage A: odd, not a power of two. -/
def wR : ℕ := 2147483659

/-! ### Data -/

def invL : List ℕ := [
  1, 715, 953, 1072, 286, 1191, 1225, 536, 794, 143, 130, 1310, 110, 1327, 1048, 268, 1345, 397,
  1053, 786, 1361, 65, 932, 655, 343, 55, 741, 1378, 887, 524, 461, 134, 996, 1387, 245, 913, 309,
  1241, 513, 393, 244, 1395, 997, 747, 1302, 466, 1277, 1042, 175, 886, 1401, 742, 728, 1085, 26,
  689, 351, 1158, 218, 262, 164, 945, 930, 67, 22, 498, 64, 1408, 787, 837, 1268, 1171, 646, 869,
  1067, 1335, 631, 971, 814, 911, 247, 122, 396, 1412, 269, 1213, 772, 1088, 1140, 651, 424, 233,
  630, 1353, 1068, 521, 825, 802, 332, 443, 1047, 1415, 111, 371, 558, 364, 1015, 1257, 118, 13,
  103, 1059, 822, 890, 758, 579, 171, 109, 1417, 131, 1181, 82, 1034, 1187, 926, 465, 1384, 748,
  1285, 11, 120, 249, 967, 32, 434, 704, 678, 1108, 586, 1133, 902, 634, 10, 1300, 749, 323, 1011,
  1149, 211, 1248, 1041, 1382, 467, 1030, 378, 1200, 446, 407, 719, 1170, 1358, 838, 1166, 61, 485,
  198, 676, 706, 668, 849, 117, 1321, 1016, 386, 49, 544, 549, 570, 479, 1040, 1279, 212, 531, 831,
  1205, 315, 512, 1391, 310, 534, 1227, 975, 348, 1127, 960, 401, 943, 166, 754, 936, 974, 1238,
  535, 1422, 1192, 770, 1215, 900, 1135, 279, 149, 182, 899, 1222, 771, 1343, 270, 59, 1168, 721,
  763, 766, 314, 1244, 832, 411, 1045, 445, 1273, 379, 1163, 1004, 92, 800, 827, 769, 1224, 1423,
  287, 780, 925, 1305, 1035, 41, 35, 517, 81, 1308, 132, 463, 928, 947, 1124, 692, 566, 374, 645,
  1357, 1269, 720, 1210, 60, 1266, 839, 1003, 1198, 380, 16, 85, 217, 1371, 352, 1094, 339, 291,
  554, 552, 293, 210, 1281, 1012, 451, 510, 317, 356, 5, 239, 650, 1340, 1089, 275, 876, 278, 1220,
  901, 1289, 587, 820, 1061, 624, 959, 1235, 349, 691, 1176, 948, 391, 515, 37, 189, 896, 600, 662,
  223, 186, 918]

def ccL : List ℕ := [
  1, 715, 179, 1340, 458, 698, 878, 407, 1364, 18, 160, 1192, 666, 1190, 433, 752, 14, 602, 1141,
  1299, 945, 208, 593, 52, 170, 1024, 15, 888, 668, 213, 138, 1196, 1088, 855, 233, 985, 753, 878,
  528, 851, 108, 1222, 561, 272, 139, 1106, 628, 1199, 993, 560, 1126, 1171, 1146, 1270, 1073,
  1414, 151, 87, 1158, 688, 587, 1039, 973, 92, 1297, 1320, 1310, 831, 268, 556, 797, 1365, 254,
  1094, 179, 1140, 418, 7, 181, 822, 799, 9, 889, 634, 307, 1171, 458, 866, 1332, 891, 243, 171,
  970, 1226, 657, 1353, 1145, 1117, 477, 1319, 1391, 1278, 221, 102, 1187, 113, 982, 1338, 657,
  477, 949, 1376, 145, 568, 741, 1415, 1181, 950, 619, 46, 1320, 665, 551, 55, 994, 910, 827, 143,
  963, 278, 178, 930, 894, 203, 1242, 380, 946, 348, 471, 1081, 1021, 688, 1229, 800, 956, 184,
  477, 140, 1163, 646, 520, 1370, 698, 621, 902, 475, 1275, 1321]

def msL : List ℕ := [
  2, 0, 954, 0, 1049, 0, 695, 0, 459, 0, 807, 0, 635, 0, 1069, 0, 838, 0, 117, 0, 928, 0, 577, 0,
  1297, 0, 508, 0, 47, 0, 1244, 0, 1163, 0, 599, 0, 1278, 0, 146, 0, 247, 0, 1205, 0, 1337, 0, 214,
  0, 1347, 0, 480, 0, 1145, 0, 1384, 0, 31, 0, 418, 0, 458, 0, 360, 0, 1014, 0, 423, 0, 479, 0,
  432, 0, 15, 0, 1158, 0, 679, 0, 996, 0, 772, 0, 866, 0, 839, 0, 468, 0, 1394, 0, 515, 0, 448, 0,
  699, 0, 1340, 0, 879, 0, 842, 0, 265, 0, 1011, 0, 868, 0, 1332, 0, 1320, 0, 891, 0, 1, 0, 1259,
  0, 648, 0, 1304, 0, 515, 0, 911, 0, 465, 0, 262, 0, 260, 0, 344, 0, 1093, 0, 261, 0, 218, 0, 784,
  0, 89, 0, 591, 0, 412, 0, 649, 0, 957, 0, 1315, 0, 108, 0, 526, 0, 1017, 0, 345, 0, 1053, 0, 501,
  0, 498, 0, 791, 0, 1129, 0, 123, 0, 1241, 0, 136, 0, 726, 0, 1022, 0, 1360, 0, 194, 0, 896, 0,
  362, 0, 607, 0, 863, 0, 1203, 0, 1400, 0, 402, 0, 400, 0, 750, 0, 1304, 0, 276, 0, 1396, 0, 597,
  0, 1198, 0, 674, 0, 177, 0, 646, 0, 753, 0, 96, 0, 248, 0, 1166, 0, 150, 0, 38, 0, 829, 0, 1166,
  0, 124, 0, 261, 0, 337, 0, 218, 0, 1162, 0, 1354, 0, 1251, 0, 671, 0, 979, 0, 1317, 0, 678, 0,
  554, 0, 415, 0, 897, 0, 47, 0, 764, 0, 129, 0, 466, 0, 815, 0, 864, 0, 1222, 0, 393, 0, 1368, 0,
  1040, 0, 911, 0, 390, 0, 804, 0, 1199, 0, 834, 0, 1054, 0, 1113, 0, 574, 0, 273, 0, 739, 0, 507,
  0, 901, 0, 431, 0, 85, 0, 975, 0, 1108]

def bML : List ℕ := [
  0, 2, 1, 1272, 1311, 370, 791, 1233, 779, 1147, 747, 1246, 752, 1199, 1254, 714, 260, 301, 1086,
  893, 1109, 1371, 776, 156, 470, 1402, 227, 575, 186, 951, 229, 269, 484, 426, 546, 1370, 349, 93,
  35, 131, 788, 1284, 605, 1116, 99, 200, 1120, 930, 208, 1026, 488, 595, 268, 875, 99, 1248, 913,
  1352, 1292, 658, 944, 725, 383, 1377, 271, 536, 174, 449, 661, 1195, 1230, 1144, 1338, 600, 567,
  93, 744, 1177, 505, 1030, 529, 180, 166, 326, 1127, 1139, 459, 425, 248, 468, 356, 390, 249,
  1205, 844, 959, 1036, 904, 485, 1178, 689, 920, 1405, 1094, 20, 508, 636, 84, 744, 161, 1243,
  931, 1333, 918, 928, 326, 70, 1250, 1061, 1329, 1260, 384, 581, 83, 834, 867, 914, 380, 877, 224,
  1257, 257, 221, 75, 1299, 326, 604, 555, 674, 275, 1324, 684, 495, 450, 1425, 313, 695, 372,
  1340, 230, 659, 1096, 943, 481, 1131, 958, 1042, 1201, 1093, 373, 771, 932, 1033, 547, 824, 1101,
  1175, 738, 499, 417, 1190, 839, 633, 744, 975, 804, 1350, 1325, 1006, 204, 1322, 398, 598, 1067,
  773, 846, 1300, 724, 933, 1395, 396, 523, 345, 236, 1099, 1135, 1362, 955, 525, 1261, 1146, 41,
  732, 671, 606, 695, 762, 334, 636, 1057, 1184, 1109, 96, 1096, 622, 117, 437, 598, 816, 931,
  1140, 872, 501, 138, 1118, 202, 798, 137, 223, 967, 1136, 864, 503, 502, 1225, 894, 153, 125,
  327, 574, 291, 1415, 303, 34, 1105, 931, 565, 898, 839, 337, 109, 196, 735, 24, 961, 214, 1208,
  833, 785, 1174, 229, 202, 1386, 1237, 1238, 882, 562, 341, 936, 898, 155, 232, 1023, 700, 532,
  1267, 119, 720, 344, 642, 237, 848, 165, 167, 314, 666, 441, 436, 158, 551, 584, 126, 591, 1177,
  1248, 387, 1257, 707, 355, 1065, 1256, 336, 472, 941, 628, 710, 240, 1083, 553, 1252, 359, 219,
  294, 541, 683]

def bPL : List ℕ := [
  0, 0, 2, 715, 1113, 715, 719, 1231, 558, 318, 990, 29, 404, 364, 170, 1140, 870, 745, 893, 192,
  656, 261, 210, 320, 1276, 4, 395, 118, 1335, 1335, 611, 992, 1082, 1148, 27, 19, 571, 744, 804,
  1241, 370, 1051, 582, 514, 781, 926, 758, 864, 705, 294, 27, 838, 922, 26, 986, 1283, 995, 1004,
  1040, 1273, 836, 808, 406, 134, 792, 134, 55, 710, 440, 783, 1202, 612, 778, 120, 1294, 26, 162,
  136, 1197, 379, 497, 272, 1185, 1143, 1318, 1146, 132, 463, 1298, 791, 442, 495, 1106, 883, 954,
  948, 94, 1336, 552, 493, 582, 254, 314, 1344, 105, 926, 1217, 304, 450, 298, 920, 1049, 257,
  1352, 29, 729, 1123, 474, 469, 1150, 669, 571, 931, 64, 522, 1212, 304, 121, 886, 1170, 1320,
  1403, 330, 411, 933, 739, 1303, 145, 83, 1268, 903, 234, 504, 1308, 1380, 404, 1164, 1404, 1199,
  1159, 158, 663, 1013, 517, 1274, 759, 1243, 797, 458, 571, 581, 1109, 470, 398, 911, 710, 946,
  1414, 1034, 2, 1281, 903, 247, 290, 406, 572, 1033, 1192, 993, 132, 1376, 1159, 1272, 1100, 1224,
  839, 1354, 738, 1016, 232, 1150, 808, 678, 1067, 1226, 1272, 123, 1, 705, 645, 271, 201, 322, 92,
  382, 834, 336, 5, 926, 735, 194, 1367, 1400, 304, 523, 314, 222, 669, 342, 1027, 64, 152, 950,
  1201, 1301, 320, 369, 866, 1132, 114, 614, 1260, 1073, 598, 738, 529, 900, 503, 798, 735, 815,
  1185, 760, 252, 489, 427, 114, 1295, 1144, 73, 733, 608, 1136, 942, 649, 1000, 1088, 1066, 1339,
  1017, 985, 1200, 1100, 705, 611, 1093, 805, 190, 853, 520, 1387, 435, 1392, 809, 526, 699, 1103,
  74, 226]

def H1L : List ℕ := [
  0, 1, 716, 240, 1312, 169, 1360, 1156, 263, 1057, 1200, 1330, 1211, 1321, 1219, 838, 1106, 1022,
  1419, 1043, 400, 332, 397, 1329, 555, 898, 953, 265, 214, 1101, 196, 657, 791, 358, 316, 561, 45,
  354, 166, 679, 1072, 1316, 1282, 850, 168, 41, 507, 355, 1397, 143, 1029, 1001, 314, 1042, 698,
  724, 1413, 335, 64, 282, 544, 708, 224, 1154, 1221, 1243, 312, 376, 355, 1142, 550, 389, 131,
  777, 217, 1284, 1190, 392, 1363, 748, 230, 477, 599, 995, 978, 1247, 1031, 374, 33, 1173, 395,
  819, 1052, 253, 177, 1245, 337, 1162, 535, 867, 1310, 928, 914, 1025, 1396, 525, 889, 475, 303,
  421, 434, 537, 167, 989, 450, 1208, 358, 529, 638, 626, 757, 509, 591, 196, 1383, 880, 1345,
  1300, 619, 475, 486, 606, 855, 393, 425, 859, 134, 812, 491, 1077, 781, 254, 888, 898, 769, 89,
  412, 1423, 1143, 1354, 1173, 785, 738, 1205, 806, 1184, 955, 1401, 379, 1098, 839, 768, 177,
  1343, 1404, 460, 658, 1334, 611, 1279, 699, 816, 708, 295, 681, 730, 1274, 394, 964, 14, 1054,
  904, 1116, 218, 1049, 825, 1140, 223, 185, 495, 1029, 827, 373, 721, 419, 1379, 351, 1294, 31,
  785, 292, 1266, 1075, 181, 174, 1366, 707, 493, 1393, 1099, 1378, 98, 280, 1179, 972, 314, 228,
  498, 557, 296, 1017, 351, 1117, 2, 1246, 649, 1060, 676, 1121, 965, 1344, 1078, 653, 745, 116,
  943, 283, 78, 72, 359, 1139, 635, 511, 117, 158, 193, 710, 791, 670, 802, 1265, 764, 282, 1406,
  669, 1235, 180, 825, 753, 593, 1313, 1094, 1154, 991, 401, 1404, 1173, 124, 140, 225, 442, 384,
  736, 401, 740, 1031, 156, 708, 1001, 1211, 1063, 646, 1097, 178, 495, 851, 856, 1095, 316, 227,
  1316, 162, 1038, 1316, 1107, 579, 439, 1026, 417, 49, 673, 203, 9, 358, 1049, 796, 315, 706,
  1221, 1258, 18, 914, 85, 747, 970]

def zbL : List ℕ := [
  0, 1, 358, 80, 328, 1177, 703, 1390, 926, 435, 120, 1420, 220, 981, 1414, 818, 605, 1321, 317,
  807, 20, 288, 83, 1114, 559, 779, 971, 592, 518, 580, 1245, 1358, 248, 747, 1018, 261, 1073, 782,
  230, 1080, 1170, 1008, 711, 53, 1173, 509, 477, 342, 952, 732, 1421, 552, 61, 1206, 1389, 247,
  408, 407, 1233, 29, 1057, 363, 188, 41, 354, 195, 1044, 1200, 1119, 1342, 212, 247, 498, 363,
  1374, 1046, 1031, 135, 219, 118, 896, 641, 199, 1045, 522, 1057, 228, 70, 179, 1105, 1354, 9,
  757, 771, 838, 690, 1239, 1220, 370, 615, 156, 1325, 65, 884, 618, 5, 642, 552, 757, 1092, 1355,
  1009, 1086, 1286, 380, 1104, 77, 432, 950, 1062, 566, 949, 1305, 1175, 1129, 350, 952, 89, 16,
  192, 1059, 1270, 1403, 1346, 739, 1266, 22, 371, 1008, 933, 322, 468, 1395, 406, 829, 927, 179,
  1079, 56, 1323, 608, 1226, 1039, 1138, 1360, 275, 1371, 373, 1350, 654, 1336, 1203, 1139, 1183,
  1333, 176, 245, 85, 1237, 1259, 416, 1158, 702, 1059, 1359, 45, 1420, 527, 744, 990, 117, 155,
  807, 9, 29, 970, 421, 1285, 115, 547, 750, 139, 709, 833, 643, 586, 709, 1305, 859, 284, 373,
  1286, 451, 1092, 211, 641, 1370, 244, 467, 1277, 61, 312, 945, 1032, 285, 593, 398, 134, 1425,
  1339, 180, 590, 1080, 628, 988, 1235, 1244, 494, 124, 934, 652, 481, 1130, 1377, 1344, 1056, 419,
  1158, 997, 145, 1011, 56, 941, 1059, 762, 1039, 1246, 1195, 383, 118, 1234, 208, 1260, 1299,
  1381, 229, 157, 537, 86, 863, 791, 486, 648, 1373, 624, 647, 547, 1392, 811, 548, 171, 592, 423,
  1420, 785, 1360, 684, 699, 348, 1377, 1295, 699, 313, 753, 1154, 8, 1422, 198, 1053, 1232, 1266,
  251, 444, 24, 135, 94, 1416, 653, 409, 545, 1255, 333, 1112, 619, 356, 101, 1388, 249, 55, 818,
  544, 127, 985, 80, 531]


/-! ### Local checks (kernel) -/

theorem chk_lt : (∀ x ∈ invL, x < 1429) ∧ (∀ x ∈ ccL, x < 1429) ∧ (∀ x ∈ msL, x < 1429) ∧
    (∀ x ∈ bML, x < 1429) ∧ (∀ x ∈ bPL, x < 1429) ∧ (∀ x ∈ H1L, x < 1429) ∧
    (∀ x ∈ zbL, x < 1429) := by decide +kernel

theorem chk_inv : ∀ k < 316, (k + 1) * invL.getD k 0 % 1429 = 1 := by decide +kernel

theorem chk_cc0 : ccL.getD 0 0 = 1 := by decide +kernel

theorem chk_cc : ∀ l < 157, (2 * l + 2) * ccL.getD (l + 1) 0 % 1429 =
    (2 * l + 1) * ccL.getD l 0 % 1429 := by decide +kernel

theorem chk_ms : ∀ i < 315, (i % 2 = 0 → (i + 1) * ccL.getD (i / 2) 0 * msL.getD i 0 % 1429 = 2) ∧
    (i % 2 = 1 → msL.getD i 0 = 0) := by decide +kernel

theorem chk_bM01 : bML.getD 0 0 = 0 ∧ bML.getD 1 0 = 2 := by decide +kernel

theorem chk_bM : ∀ d < 313, (d + 2) * bML.getD (d + 2) 0 % 1429 =
    ((d + 1) * bML.getD d 0 + msL.getD d 0 + msL.getD (d + 1) 0) % 1429 := by decide +kernel

theorem chk_bP01 : bPL.getD 0 0 = 0 ∧ bPL.getD 1 0 = 0 := by decide +kernel

theorem chk_bP : ∀ d < 277, (d + 1) * bPL.getD (d + 2) 0 % 1429 =
    (d * bPL.getD d 0 + 2 * invL.getD d 0) % 1429 := by decide +kernel

theorem chk_H0 : H1L.getD 0 0 = 0 := by decide +kernel

theorem chk_H : ∀ n < 314, H1L.getD (n + 1) 0 = (H1L.getD n 0 + invL.getD n 0) % 1429 := by
  decide +kernel

theorem chk_zb : ∀ i < 314, zbL.getD (i + 1) 0 = H1L.getD (i + 1) 0 * invL.getD i 0 % 1429 := by
  decide +kernel

theorem chk_zb0 : zbL.getD 0 0 = 0 := by decide +kernel

theorem chk_len : invL.length = 316 ∧ ccL.length = 158 ∧ msL.length = 315 ∧ bML.length = 315 ∧
    bPL.length = 279 ∧ H1L.length = 315 ∧ zbL.length = 315 := by decide +kernel

/-! ### `Gd` calculus -/

/-- `x` is `1429`-integral and reduces to `a`. -/
def Gd (x : ℚ) (a : ZMod 1429) : Prop := x ∈ Zl 1429 ∧ red 1429 x = a

theorem Gd.congr {x : ℚ} {a b : ZMod 1429} (h : Gd x a) (e : a = b) : Gd x b := e ▸ h

theorem Gd.add {x y : ℚ} {a b : ZMod 1429} (hx : Gd x a) (hy : Gd y b) : Gd (x + y) (a + b) :=
  ⟨add_mem hx.1 hy.1, by rw [red_add hx.1 hy.1, hx.2, hy.2]⟩

theorem Gd.mul {x y : ℚ} {a b : ZMod 1429} (hx : Gd x a) (hy : Gd y b) : Gd (x * y) (a * b) :=
  ⟨mul_mem hx.1 hy.1, by rw [red_mul hx.1 hy.1, hx.2, hy.2]⟩

theorem Gd.neg {x : ℚ} {a : ZMod 1429} (hx : Gd x a) : Gd (-x) (-a) :=
  ⟨neg_mem hx.1, by rw [red_neg hx.1, hx.2]⟩

theorem Gd.sub {x y : ℚ} {a b : ZMod 1429} (hx : Gd x a) (hy : Gd y b) : Gd (x - y) (a - b) :=
  ⟨sub_mem hx.1 hy.1, by rw [red_sub hx.1 hy.1, hx.2, hy.2]⟩

theorem gd_natCast (n : ℕ) : Gd (n : ℚ) (n : ZMod 1429) := ⟨natCast_mem_Zl n, red_natCast n⟩

theorem gd_intCast (n : ℤ) : Gd (n : ℚ) (n : ZMod 1429) := ⟨intCast_mem_Zl n, red_intCast n⟩

theorem Gd.div {x y : ℚ} {a b : ZMod 1429} (hx : Gd x a) (hy : Gd y b) (hb : b ≠ 0) :
    Gd (x / y) (a / b) := by
  have hy1 : padicNorm 1429 y = 1 := by
    apply le_antisymm (mem_Zl.mp hy.1)
    by_contra h
    push_neg at h
    exact hb (by rw [← hy.2]; exact (red_eq_zero_iff hy.1).mpr h)
  refine ⟨?_, ?_⟩
  · rw [div_eq_mul_inv]; exact mul_mem hx.1 (inv_mem_Zl hy1)
  · rw [red_div hx.1 hy1, hx.2, hy.2]

theorem Gd.sum {ι : Type*} (s : Finset ι) (f : ι → ℚ) (g : ι → ZMod 1429)
    (h : ∀ i ∈ s, Gd (f i) (g i)) : Gd (∑ i ∈ s, f i) (∑ i ∈ s, g i) :=
  ⟨sum_mem (fun i hi => (h i hi).1), by
    rw [red_sum s f (fun i hi => (h i hi).1)]
    exact Finset.sum_congr rfl (fun i hi => (h i hi).2)⟩

/-- `x = z / y` where `y` reduces to the nonzero `c`, `z` to `b`, and `c * a = b`. -/
theorem gd_of_mul {x y z : ℚ} {a b c : ZMod 1429} (hy : Gd y c) (hc : c ≠ 0) (hz : Gd z b)
    (hxz : y * x = z) (hab : c * a = b) : Gd x a := by
  have hy0 : y ≠ 0 := by
    intro h; apply hc; rw [← hy.2, h, red_zero]
  have hx : x = z / y := by
    rw [eq_div_iff hy0, mul_comm]; exact hxz
  have e : b / c = a := by
    rw [div_eq_iff hc, mul_comm]; exact hab.symm
  rw [hx]
  exact (Gd.div hz hy hc).congr e

theorem zmod_of_mod {a b : ℕ} (h : a % 1429 = b % 1429) : (a : ZMod 1429) = (b : ZMod 1429) :=
  (ZMod.natCast_eq_natCast_iff' a b 1429).mpr h

theorem natCast_ne_zero_of_lt {n : ℕ} (h0 : 0 < n) (h : n < 1429) : (n : ZMod 1429) ≠ 0 := by
  intro e
  rw [ZMod.natCast_eq_zero_iff] at e
  exact absurd (Nat.le_of_dvd h0 e) (by omega)

/-! ### The tables as functions into `ZMod 1429` -/

def ivz (k : ℕ) : ZMod 1429 := (invL.getD k 0 : ℕ)
def ccz (l : ℕ) : ZMod 1429 := (ccL.getD l 0 : ℕ)
def msz (i : ℕ) : ZMod 1429 := (msL.getD i 0 : ℕ)
def bMz (d : ℕ) : ZMod 1429 := (bML.getD d 0 : ℕ)
def bPz (d : ℕ) : ZMod 1429 := (bPL.getD d 0 : ℕ)
def H1z (n : ℕ) : ZMod 1429 := (H1L.getD n 0 : ℕ)
def zbz (i : ℕ) : ZMod 1429 := (zbL.getD i 0 : ℕ)

theorem gd_inv {k : ℕ} (hk : k < 316) : Gd (1 / ((k + 1 : ℕ) : ℚ)) (ivz k) := by
  have hne : ((k + 1 : ℕ) : ZMod 1429) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
  have hprod : ((k + 1 : ℕ) : ZMod 1429) * ivz k = 1 := by
    have := zmod_of_mod (a := (k + 1) * invL.getD k 0) (b := 1) (by rw [chk_inv k hk])
    simpa [ivz] using this
  have h1 : Gd (1 : ℚ) 1 := by simpa using gd_natCast 1
  refine (Gd.div h1 (gd_natCast (k + 1)) hne).congr ?_
  rw [one_div]
  exact (eq_inv_of_mul_eq_one_right hprod).symm

theorem gd_cc (l : ℕ) (hl : l ≤ 157) : Gd (centralCoeff l) (ccz l) := by
  induction l with
  | zero =>
    refine ⟨?_, ?_⟩
    · rw [centralCoeff_zero]; exact one_mem _
    · rw [centralCoeff_zero, red_one]; unfold ccz; rw [chk_cc0]; simp
  | succ l ih =>
    have ih := ih (by omega)
    have hc : ((2 * l + 2 : ℕ) : ZMod 1429) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
    refine gd_of_mul (y := ((2 * l + 2 : ℕ) : ℚ)) (z := ((2 * l + 1 : ℕ) : ℚ) * centralCoeff l)
      (b := ((2 * l + 1 : ℕ) : ZMod 1429) * ccz l) (c := ((2 * l + 2 : ℕ) : ZMod 1429))
      (gd_natCast _) hc ((gd_natCast _).mul ih) (centralCoeff_step l) ?_
    have := zmod_of_mod (a := (2 * l + 2) * ccL.getD (l + 1) 0) (b := (2 * l + 1) * ccL.getD l 0)
      (chk_cc l (by omega))
    simpa [ccz, Nat.cast_mul] using this

theorem gd_ms (i : ℕ) (hi : i < 315) : Gd (momentScalar i) (msz i) := by
  have h := chk_ms i hi
  unfold momentScalar
  by_cases he : i % 2 = 0
  · rw [if_pos he]
    have hcc := gd_cc (i / 2) (by omega)
    have hy := (gd_natCast (i + 1)).mul hcc
    have hab : ((i + 1 : ℕ) : ZMod 1429) * ccz (i / 2) * msz i = 2 := by
      have := zmod_of_mod (a := (i + 1) * ccL.getD (i / 2) 0 * msL.getD i 0) (b := 2)
        (by rw [(h.1 he)])
      simpa [ccz, msz, Nat.cast_mul] using this
    have hc : ((i + 1 : ℕ) : ZMod 1429) * ccz (i / 2) ≠ 0 := by
      intro h0; rw [h0, zero_mul] at hab
      exact absurd hab.symm (by decide)
    have h2 : Gd (2 : ℚ) 2 := by simpa using gd_natCast 2
    refine gd_of_mul hy hc h2 ?_ hab
    have hne : (((i + 1 : ℕ) : ℚ) * centralCoeff (i / 2)) ≠ 0 :=
      mul_ne_zero (by positivity) (centralCoeff_ne_zero _)
    exact mul_div_cancel₀ _ hne
  · rw [if_neg he]
    have h0 : msL.getD i 0 = 0 := h.2 (by omega)
    refine ⟨zero_mem _, ?_⟩
    rw [red_zero]; unfold msz; rw [h0]; simp

theorem gd_two : Gd (2 : ℚ) 2 := by simpa using gd_natCast 2

theorem gd_bM : ∀ n, n + 1 ≤ 314 → Gd (boundaryMinus n) (bMz n) ∧
    Gd (boundaryMinus (n + 1)) (bMz (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [boundaryMinus_zero]; exact zero_mem _
    · rw [boundaryMinus_zero, red_zero]; unfold bMz; rw [chk_bM01.1]; simp
    · rw [boundaryMinus_one]; exact gd_two.1
    · rw [boundaryMinus_one, gd_two.2]; unfold bMz; rw [chk_bM01.2]; simp
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    have hc : ((n + 2 : ℕ) : ZMod 1429) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
    have hz : Gd ((((n + 1 : ℕ) : ℚ)) * boundaryMinus n + momentScalar n + momentScalar (n + 1))
        ((((n + 1 : ℕ) : ZMod 1429)) * bMz n + msz n + msz (n + 1)) :=
      (((gd_natCast _).mul h1).add (gd_ms n (by omega))).add (gd_ms (n + 1) (by omega))
    refine gd_of_mul (y := ((n + 2 : ℕ) : ℚ)) (gd_natCast _) hc hz (boundaryMinus_step n) ?_
    have := zmod_of_mod (a := (n + 2) * bML.getD (n + 2) 0)
      (b := (n + 1) * bML.getD n 0 + msL.getD n 0 + msL.getD (n + 1) 0) (chk_bM n (by omega))
    simpa [bMz, msz, Nat.cast_mul, Nat.cast_add] using this

theorem gd_bP : ∀ n, n + 1 ≤ 278 → Gd (boundaryPlus n) (bPz n) ∧
    Gd (boundaryPlus (n + 1)) (bPz (n + 1)) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
    · rw [boundaryPlus_zero]; exact zero_mem _
    · rw [boundaryPlus_zero, red_zero]; unfold bPz; rw [chk_bP01.1]; simp
    · rw [boundaryPlus_one]; exact zero_mem _
    · rw [boundaryPlus_one, red_zero]; unfold bPz; rw [chk_bP01.2]; simp
  | succ n ih =>
    intro hn
    obtain ⟨h1, h2⟩ := ih (by omega)
    refine ⟨h2, ?_⟩
    have hc : ((n + 1 : ℕ) : ZMod 1429) ≠ 0 := natCast_ne_zero_of_lt (by omega) (by omega)
    have h2' : Gd (2 : ℚ) 2 := by simpa using gd_natCast 2
    have hz : Gd ((n : ℚ) * boundaryPlus n + 2 / ((n + 1 : ℕ) : ℚ))
        ((n : ZMod 1429) * bPz n + 2 * ivz n) := by
      have hh : Gd (2 / ((n + 1 : ℕ) : ℚ)) (2 * ivz n) := by
        have := h2'.mul (gd_inv (k := n) (by omega))
        rw [mul_one_div] at this
        exact this
      exact ((gd_natCast n).mul h1).add hh
    refine gd_of_mul (y := ((n + 1 : ℕ) : ℚ)) (gd_natCast _) hc hz (boundaryPlus_step n) ?_
    have := zmod_of_mod (a := (n + 1) * bPL.getD (n + 2) 0)
      (b := n * bPL.getD n 0 + 2 * invL.getD n 0) (chk_bP n (by omega))
    simpa [bPz, ivz, Nat.cast_mul, Nat.cast_add] using this

theorem gd_H1 : ∀ n, n ≤ 314 → Gd (harmonicRat 1 n) (H1z n) := by
  intro n
  induction n with
  | zero =>
    intro _
    refine ⟨?_, ?_⟩
    · rw [harmonicRat_zero]; exact zero_mem _
    · rw [harmonicRat_zero, red_zero]; unfold H1z; rw [chk_H0]; simp
  | succ n ih =>
    intro hn
    have ih := ih (by omega)
    have hi := gd_inv (k := n) (by omega)
    rw [harmonicRat_succ, pow_one]
    refine (ih.add hi).congr ?_
    have := zmod_of_mod (a := H1L.getD (n + 1) 0) (b := H1L.getD n 0 + invL.getD n 0)
      (by rw [chk_H n (by omega)]; simp)
    simpa [H1z, ivz, Nat.cast_add] using this.symm

theorem gd_zeta_col (i : ℕ) (hi : i < 315) : Gd (zetaRat i 0) (zbz i) := by
  cases i with
  | zero =>
    rw [zetaRat_diagonal, harmonicRat_zero, neg_zero]
    refine ⟨zero_mem _, ?_⟩
    rw [red_zero]; unfold zbz; rw [chk_zb0]; simp
  | succ i =>
    have hne : (i + 1 : ℕ) ≠ 0 := by omega
    rw [zetaRat_of_ne hne]
    simp only [harmonicRat_zero, sub_zero, Nat.cast_zero]
    have hh := (gd_H1 (i + 1) (by omega)).mul (gd_inv (k := i) (by omega))
    rw [← div_eq_mul_one_div] at hh
    refine hh.congr ?_
    have := zmod_of_mod (a := zbL.getD (i + 1) 0) (b := H1L.getD (i + 1) 0 * invL.getD i 0)
      (by rw [chk_zb i (by omega)]; simp)
    simpa [zbz, H1z, ivz, Nat.cast_mul] using this.symm

theorem gd_zeta_row (j : ℕ) (hj : j < 315) : Gd (zetaRat 0 j) (zbz j) := by
  rw [zetaRat_symm]; exact gd_zeta_col j hj

theorem gd_bM' (n : ℕ) (hn : n ≤ 314) : Gd (boundaryMinus n) (bMz n) := by
  cases n with
  | zero => exact (gd_bM 0 (by omega)).1
  | succ n => exact (gd_bM n (by omega)).2

theorem gd_bP' (n : ℕ) (hn : n ≤ 278) : Gd (boundaryPlus n) (bPz n) := by
  cases n with
  | zero => exact (gd_bP 0 (by omega)).1
  | succ n => exact (gd_bP n (by omega)).2

/-! ### The two diagonal tables -/

/-- `momentRat i j` mod `1429` by the recurrence `M(i+1,j+1) = M(i,j) - ms_i / (j+1)`. -/
def Mt : ℕ → ℕ → ZMod 1429 := Tab bPz bMz msz ivz
/-- `zetaRat i j` mod `1429` by `Z(i+1,j+1) = Z(i,j) - 1/((i+1)(j+1))`. -/
def Zt : ℕ → ℕ → ZMod 1429 := Tab zbz zbz ivz ivz

theorem gd_Mt : ∀ i, i < 315 → ∀ j, j < 279 → Gd (momentRat i j) (Mt i j) := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    rw [momentRat_zero_left]
    exact gd_bP' j (by omega)
  | succ i ih =>
    intro hi j hj
    cases j with
    | zero =>
      rw [momentRat_zero_right]
      exact gd_bM' (i + 1) (by omega)
    | succ j =>
      have hs := momentRat_step i j
      have e : momentRat (i + 1) (j + 1) = momentRat i j - momentScalar i / ((j + 1 : ℕ) : ℚ) := by
        linarith
      rw [e, div_eq_mul_one_div]
      exact (ih (by omega) j (by omega)).sub ((gd_ms i (by omega)).mul (gd_inv (k := j) (by omega)))

theorem gd_Zt : ∀ i, i < 315 → ∀ j, j < 279 → Gd (zetaRat i j) (Zt i j) := by
  intro i
  induction i with
  | zero =>
    intro _ j hj
    exact gd_zeta_row j (by omega)
  | succ i ih =>
    intro hi j hj
    cases j with
    | zero => exact gd_zeta_col (i + 1) hi
    | succ j =>
      have hs := zetaRat_step i j
      have e : zetaRat (i + 1) (j + 1) = zetaRat i j - 1 / (((i + 1 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) := by
        linarith
      rw [e, ← one_div_mul_one_div]
      exact (ih (by omega) j (by omega)).sub
        ((gd_inv (k := i) (by omega)).mul (gd_inv (k := j) (by omega)))

end CatalanCore.GNV.Witness
