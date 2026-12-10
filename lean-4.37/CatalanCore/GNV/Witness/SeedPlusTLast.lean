module

public import CatalanCore.GNV.Witness.SeedPlusBridge
public import CatalanCore.GNV.Witness.SeedPlusTR000
public import CatalanCore.GNV.Witness.SeedPlusTR024
public import CatalanCore.GNV.Witness.SeedPlusTR048
public import CatalanCore.GNV.Witness.SeedPlusTR072
public import CatalanCore.GNV.Witness.SeedPlusTR096
public import CatalanCore.GNV.Witness.SeedPlusTR120
public import CatalanCore.GNV.Witness.SeedPlusTR144
public import CatalanCore.GNV.Witness.SeedPlusTR168
public import CatalanCore.GNV.Witness.SeedPlusTR192
public import CatalanCore.GNV.Witness.SeedPlusTCols
public import CatalanCore.GNV.Witness.SeedPlusCoef
public import CatalanCore.GNV.Witness.SeedPlusAlg

@[expose] public section

open CatalanCore.GNV.Witness.SeedMinus CatalanCore.GNV.Witness.SeedPlus
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option profiler true
set_option profiler.threshold 1

namespace CatalanCore.GNV.Witness.SeedPlus.TLast

noncomputable def TRall : List (Vec 211 false) := TR000.vecs ++ TR024.vecs ++ TR048.vecs ++ TR072.vecs ++ TR096.vecs ++ TR120.vecs ++ TR144.vecs ++ TR168.vecs ++ TR192.vecs
noncomputable def xs : List Nat := [331, 971, 680, 9, 599, 1177, 1273, 289, 215, 581, 670, 1272, 1133, 322, 364, 91, 186, 791, 911, 1030, 605, 1040, 1341, 795, 1101, 462, 877, 976, 93, 411, 463, 1138, 340, 1095, 579, 441, 203, 517, 1264, 1351, 519, 784, 720, 1045, 499, 915, 256, 481, 723, 668, 1311, 327, 1160, 409, 540, 872, 1304, 243, 1076, 916, 280, 400, 70, 1333, 749, 322, 1104, 542, 698, 1241, 879, 1075, 1292, 1088, 696, 810, 47, 383, 1145, 710, 161, 579, 1136, 406, 621, 1318, 512, 410, 126, 1199, 308, 768, 1061, 1141, 1088, 511, 47, 68, 177, 1235, 806, 1022, 1083, 78, 724, 150, 772, 966, 465, 78, 1094, 502, 318, 834, 732, 533, 1206, 569, 725, 728, 356, 1036, 1093, 208, 1071, 507, 99, 358, 485, 1037, 1386, 651, 1360, 124, 593, 1366, 1074, 46, 883, 572, 777, 483, 323, 1014, 1160, 534, 1394, 421, 340, 1134, 1135, 1079, 1239, 17, 841, 347, 445, 298, 599, 256, 1303, 769, 513, 935, 336, 535, 809, 1405, 613, 1194, 720, 559, 1404, 18, 1346, 163, 762, 1349, 39, 958, 44, 816, 470, 67, 1138, 1403, 669, 508, 230, 727, 836, 285, 1039, 831, 1344, 327, 1167, 1089, 1221, 258, 527, 1427, 811, 233, 508, 122, 352, 842, 1383, 763, 487]
theorem xs_eq : TRall.map (fun t => dotCheck TCols.denom t Coef.negc) = xs := by decide +kernel
theorem tr_eq : TRall.map Vec.raw = transposeN 211 (TCols.cols.map Vec.raw) := by decide +kernel
theorem trLen : TRall.length = 211 := by decide +kernel

end CatalanCore.GNV.Witness.SeedPlus.TLast
