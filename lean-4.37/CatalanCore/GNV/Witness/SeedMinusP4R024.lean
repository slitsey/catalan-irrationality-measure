module

public import CatalanCore.GNV.Witness.SeedMinusBRows024
public import CatalanCore.GNV.Witness.SeedMinusUBData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P4R024

noncomputable def r24Raw : List ℕ := raw_nats% [
  1337, 338, 1294, 676, 1278, 18, 296, 1131, 97, 1192, 1002, 331, 1379, 579, 1347, 952, 383, 1207, 707, 1050, 933, 586, 399, 409,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r24Word : ℕ := 0x100000001b10000002762000001c0b100000cd2b5000043773500010f80050003644d2e0008d7e565001321b0120022c50a1b003589a76300463ab131004eb80d8f004b743914003dc418f4002b0790e400195c9cea000c894c0e000521a2270001b5222f000073045b000016e79a000003372500000049ea
theorem r24Len : r24Raw.length = 232 := by decide +kernel
theorem r24Small : r24Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r24Packed : packNat radix (if false then r24Raw.reverse else r24Raw) = r24Word := by
  decide +kernel
noncomputable def r24 : Vec 232 false := ⟨r24Raw, r24Word, r24Len, r24Small, r24Packed⟩

theorem check24 : UBData.cols.map (dotCheck (radix ^ 231) r24) = BRows024.r24Raw := by
  decide +kernel

noncomputable def r25Raw : List ℕ := raw_nats% [
  86, 748, 1428, 665, 1185, 551, 418, 1277, 405, 414, 824, 1235, 499, 317, 994, 110, 1181, 1194, 438, 1203, 1172, 274, 919, 1001,
  141, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r25Word : ℕ := 0x100000000a6000000124d000000fe86000008b98300003611560000fc400600039ac399000aa0f9e50019c3373800340f0d7c0058995134007fe9c529009d673c2800a5853d4b0094d3ac8f007240a75f004a9c520000292fcf5e001309d89100074520ce00023fefa300008c84a7000019f7dc0000036e1200000048f8
theorem r25Len : r25Raw.length = 232 := by decide +kernel
theorem r25Small : r25Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r25Packed : packNat radix (if false then r25Raw.reverse else r25Raw) = r25Word := by
  decide +kernel
noncomputable def r25 : Vec 232 false := ⟨r25Raw, r25Word, r25Len, r25Small, r25Packed⟩

theorem check25 : UBData.cols.map (dotCheck (radix ^ 231) r25) = BRows024.r25Raw := by
  decide +kernel

noncomputable def r26Raw : List ℕ := raw_nats% [
  1047, 1257, 422, 1322, 782, 571, 828, 512, 412, 1019, 746, 738, 285, 502, 368, 891, 897, 690, 415, 750, 662, 903, 1211, 620,
  232, 635, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r26Word : ℕ := 0x1000000029500000040300000030a78000017ba090000858d770002413efe0007c7d1d00015fff29f0033ea502a0067974e4800b06c0fab01021a816b0145b759870163515984014f2c7fa90111045fc200bf6c82b30072efed99003aa963c900193017940008f877e70002994c55000098906300001aa224000003595e000000491e
theorem r26Len : r26Raw.length = 232 := by decide +kernel
theorem r26Small : r26Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r26Packed : packNat radix (if false then r26Raw.reverse else r26Raw) = r26Word := by
  decide +kernel
noncomputable def r26 : Vec 232 false := ⟨r26Raw, r26Word, r26Len, r26Small, r26Packed⟩

theorem check26 : UBData.cols.map (dotCheck (radix ^ 231) r26) = BRows024.r26Raw := by
  decide +kernel

noncomputable def r27Raw : List ℕ := raw_nats% [
  306, 894, 1309, 1313, 968, 194, 1138, 797, 422, 404, 672, 692, 276, 347, 968, 442, 1142, 358, 992, 407, 436, 941, 1232, 1070,
  402, 322, 251, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r27Word : ℕ := 0x100000001160000001c1f0000016b1800000bdcfc000047e0ae00014f942d0004e71cb7000f14c59e0026ddce2f00550ad347009f7e04be010213f6de0169d7211601b897823301d231d0db01ac3e36890154ab01fc00e9bde954008987116d0044d78087001d016cd5000a2373570002e1aa110000a5b9c800001c48860000037c5a0000004908
theorem r27Len : r27Raw.length = 232 := by decide +kernel
theorem r27Small : r27Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r27Packed : packNat radix (if false then r27Raw.reverse else r27Raw) = r27Word := by
  decide +kernel
noncomputable def r27 : Vec 232 false := ⟨r27Raw, r27Word, r27Len, r27Small, r27Packed⟩

theorem check27 : UBData.cols.map (dotCheck (radix ^ 231) r27) = BRows024.r27Raw := by
  decide +kernel

noncomputable def r28Raw : List ℕ := raw_nats% [
  442, 1411, 102, 1349, 494, 992, 169, 921, 215, 531, 483, 323, 277, 633, 237, 109, 1399, 672, 345, 569, 605, 116, 1210, 577,
  865, 722, 220, 590, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r28Word : ℕ := 0x1000000026a00000040900000034ee800001c06600000abdafd00032bec95000c007bed0025586d6d006157445200d76a9c750198c73424029df81d0b03b9367313049d38cb7204fd26e2fa04b535aba303df946d6402c582955a01b7c1c4a400eabd3f42006b101263002946d329000d417a5800037964f70000b8c6ca00001d2f66000003506700000040c3
theorem r28Len : r28Raw.length = 232 := by decide +kernel
theorem r28Small : r28Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r28Packed : packNat radix (if false then r28Raw.reverse else r28Raw) = r28Word := by
  decide +kernel
noncomputable def r28 : Vec 232 false := ⟨r28Raw, r28Word, r28Len, r28Small, r28Packed⟩

theorem check28 : UBData.cols.map (dotCheck (radix ^ 231) r28) = BRows024.r28Raw := by
  decide +kernel

noncomputable def r29Raw : List ℕ := raw_nats% [
  655, 274, 1163, 321, 912, 895, 1076, 935, 445, 486, 1318, 1085, 85, 1068, 1301, 1206, 668, 36, 935, 970, 454, 925, 367, 541,
  1366, 667, 958, 1158, 761, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r29Word : ℕ := 0x100000003160000005958000004efd000002cfed400012846c30005dc24090017b8dd76004ed39edb00db0f108f02041d0937041169820907153b67a00ab31e50a50e13a56710102ac343571039e578870e3aafbb320ae3220e31073f9eaa0c042e95702902142966cb00e22601f8005153d25600186b51510006032e2900012f145200002dfeb80000050ee800000059f8
theorem r29Len : r29Raw.length = 232 := by decide +kernel
theorem r29Small : r29Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r29Packed : packNat radix (if false then r29Raw.reverse else r29Raw) = r29Word := by
  decide +kernel
noncomputable def r29 : Vec 232 false := ⟨r29Raw, r29Word, r29Len, r29Small, r29Packed⟩

theorem check29 : UBData.cols.map (dotCheck (radix ^ 231) r29) = BRows024.r29Raw := by
  decide +kernel

noncomputable def r30Raw : List ℕ := raw_nats% [
  814, 1211, 449, 361, 802, 262, 1399, 72, 865, 1107, 1306, 751, 1004, 314, 733, 61, 1044, 1094, 188, 40, 1024, 913, 558, 629,
  626, 701, 1424, 849, 360, 435, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r30Word : ℕ := 0x100000001d10000003462000002ec6f00001b1eaa0000b6f11b0003bb0254000fab358b00365cbcc0009eb92933018b52e97803505c0fae062c41c9090a08c288f90e498726ce11dc6e680b13a0ada74112f5f5bdc41015d33e9a0bf53f407b07c3a5b9430461e0b1e60222f71b7900e46cb2b00050d2739b0017e203b00005c8a65700011e861300002abb51000004a04e0000005395
theorem r30Len : r30Raw.length = 232 := by decide +kernel
theorem r30Small : r30Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r30Packed : packNat radix (if false then r30Raw.reverse else r30Raw) = r30Word := by
  decide +kernel
noncomputable def r30 : Vec 232 false := ⟨r30Raw, r30Word, r30Len, r30Small, r30Packed⟩

theorem check30 : UBData.cols.map (dotCheck (radix ^ 231) r30) = BRows024.r30Raw := by
  decide +kernel

noncomputable def r31Raw : List ℕ := raw_nats% [
  1367, 952, 811, 1211, 624, 1252, 676, 420, 510, 814, 1286, 298, 359, 560, 367, 1075, 611, 319, 1310, 772, 219, 342, 367, 962,
  995, 548, 1328, 1101, 1386, 118, 368, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r31Word : ℕ := 0x1000000018f0000002d6700000295a70000189e320000ab867e0003a1eb42000fed1a070039f40fdd00b241ed2601d5a60d27042e3fa61f084cb78ade0e6dfa921b160d064fad1db0d56bcd234518deb624f965e71f222ec244161bd298638613e23b1c0f0c6dbc71d606c2777869032d5f2fa4014783fa58006fb2fd30001fc97350000765d0b800015e8e480000319c81000005139b0000005b21
theorem r31Len : r31Raw.length = 232 := by decide +kernel
theorem r31Small : r31Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r31Packed : packNat radix (if false then r31Raw.reverse else r31Raw) = r31Word := by
  decide +kernel
noncomputable def r31 : Vec 232 false := ⟨r31Raw, r31Word, r31Len, r31Small, r31Packed⟩

theorem check31 : UBData.cols.map (dotCheck (radix ^ 231) r31) = BRows024.r31Raw := by
  decide +kernel

noncomputable def r32Raw : List ℕ := raw_nats% [
  444, 571, 1351, 910, 412, 1008, 1046, 260, 1239, 111, 1271, 970, 1198, 606, 457, 1139, 814, 1073, 332, 1395, 505, 546, 166, 1341,
  903, 1297, 704, 827, 383, 574, 379, 528, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r32Word : ℕ := 0x10000000230000000435b000004011800002789ee00011bc957000627c9f2001b7f54fa00657c936f013b6c55c3034553cb9a077f0bb07f0ef4c7a1301a24b1657f283c19fb8a36b842b25541eff5522f4684231f6d42fad2d911387f314c052a45392c5a1bfdce9b021059903d11086228588a03bfd0b7f401733cc1d8007ad125ee00224182d20007e6db60000177c08e0000360b38000005a73c00000060b9
theorem r32Len : r32Raw.length = 232 := by decide +kernel
theorem r32Small : r32Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r32Packed : packNat radix (if false then r32Raw.reverse else r32Raw) = r32Word := by
  decide +kernel
noncomputable def r32 : Vec 232 false := ⟨r32Raw, r32Word, r32Len, r32Small, r32Packed⟩

theorem check32 : UBData.cols.map (dotCheck (radix ^ 231) r32) = BRows024.r32Raw := by
  decide +kernel

noncomputable def r33Raw : List ℕ := raw_nats% [
  856, 1364, 792, 588, 827, 1294, 289, 1224, 437, 1265, 453, 1003, 2, 845, 334, 849, 547, 290, 195, 1034, 1269, 151, 53, 451,
  53, 1126, 783, 1148, 722, 927, 365, 258, 178, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r33Word : ℕ := 0x100000000d300000019520000018edb0000101b9f000079d4b20002cc66cc000d4c53f8003470823100aee8cbea01f4869c9904da2beb130a87a859eb141bc26d0221f3c1a5ed32dcadf2e943c25ecfa3506213e9ba54f242abcd4fec6bb1aa42da959c673199177b22208669d49c12c4d0a0070979cfdae30427bcc01601916f955a0080dd380d0022a97d230007a8fdf200015adba900002f68ad000004c73000000055d5
theorem r33Len : r33Raw.length = 232 := by decide +kernel
theorem r33Small : r33Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r33Packed : packNat radix (if false then r33Raw.reverse else r33Raw) = r33Word := by
  decide +kernel
noncomputable def r33 : Vec 232 false := ⟨r33Raw, r33Word, r33Len, r33Small, r33Packed⟩

theorem check33 : UBData.cols.map (dotCheck (radix ^ 231) r33) = BRows024.r33Raw := by
  decide +kernel

noncomputable def r34Raw : List ℕ := raw_nats% [
  932, 486, 1348, 156, 55, 393, 1401, 1404, 1222, 800, 270, 889, 98, 1343, 1011, 700, 563, 1419, 1211, 927, 840, 1335, 1242, 123,
  503, 517, 210, 151, 978, 1149, 284, 1115, 346, 353, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r34Word : ℕ := 0x10000000183000000310c0000031f0b0000213ef9000102e69800061fa234001df779800079af64f601a1d5fa5404ce5fc4570c443c36c41b5bf9cf8235aa6ed69e5d06fd4ca08f07b2720cc38f9793adee2f258f0102a42217e9fa6c57b123d80ca17414a5d96230f171080e497e442fd9a7872444a8809a10ed14042206e3b08256026d79e9f000bbd51d5800301bbb92000a45376b0001c8adf100003e20b70000062fae00000064af
theorem r34Len : r34Raw.length = 232 := by decide +kernel
theorem r34Small : r34Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r34Packed : packNat radix (if false then r34Raw.reverse else r34Raw) = r34Word := by
  decide +kernel
noncomputable def r34 : Vec 232 false := ⟨r34Raw, r34Word, r34Len, r34Small, r34Packed⟩

theorem check34 : UBData.cols.map (dotCheck (radix ^ 231) r34) = BRows024.r34Raw := by
  decide +kernel

noncomputable def r35Raw : List ℕ := raw_nats% [
  958, 782, 168, 650, 900, 427, 180, 848, 1351, 1120, 707, 142, 110, 62, 994, 1010, 46, 1294, 517, 580, 1387, 1378, 1336, 698,
  789, 144, 84, 726, 1230, 1266, 510, 975, 806, 1137, 1210, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r35Word : ℕ := 0x100000004dd000000a77800000b0ae2000078d9e70003c26d27001734592500737c725301dc1be6150679ba920913519dc1db31ee86148a70c423e4c1e006052daa898b15f5db65ce85ce035493b6842520ec657ffc9305d1b1b788559b82b8042ec831d62e1e1e326f3f225b52ac69a9c5485fc9ca1274cf637a3fc5fe2b19095f89104c6d6d1a05559ed481017e9b041d005a70a5f20011ae62190002c72c06000055f53e0000076f24000000679b
theorem r35Len : r35Raw.length = 232 := by decide +kernel
theorem r35Small : r35Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r35Packed : packNat radix (if false then r35Raw.reverse else r35Raw) = r35Word := by
  decide +kernel
noncomputable def r35 : Vec 232 false := ⟨r35Raw, r35Word, r35Len, r35Small, r35Packed⟩

theorem check35 : UBData.cols.map (dotCheck (radix ^ 231) r35) = BRows024.r35Raw := by
  decide +kernel

noncomputable def r36Raw : List ℕ := raw_nats% [
  337, 1023, 346, 92, 873, 554, 604, 868, 762, 1017, 1062, 162, 943, 921, 699, 770, 310, 1360, 69, 1148, 706, 346, 1412, 1071,
  762, 1391, 1243, 185, 959, 40, 457, 209, 1027, 1405, 603, 375, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r36Word : ℕ := 0x1000000019b0000003816000003d90c00002c3c0b0001743df9000986d5e80032841b2700de975995033e9d68f60a660a1f581cee6012234675617114972d5826171f3870f6a2e515c6a266da6e70d609d6bb5fd0f39f125674f8fb6ba9de7ccf88768df628ae8f0282374a80ba51388ba6a6dd5ddc81f5a4bf487ab82a5c925777c5277777ab4d0ebbb8017204c749cd3a01552c7e000050b2dc99000fe173d9000287938a00005019410000072b9b0000006600
theorem r36Len : r36Raw.length = 232 := by decide +kernel
theorem r36Small : r36Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r36Packed : packNat radix (if false then r36Raw.reverse else r36Raw) = r36Word := by
  decide +kernel
noncomputable def r36 : Vec 232 false := ⟨r36Raw, r36Word, r36Len, r36Small, r36Packed⟩

theorem check36 : UBData.cols.map (dotCheck (radix ^ 231) r36) = BRows024.r36Raw := by
  decide +kernel

noncomputable def r37Raw : List ℕ := raw_nats% [
  563, 924, 751, 547, 575, 315, 1290, 1381, 729, 18, 448, 95, 378, 156, 1052, 1176, 748, 1124, 1418, 556, 1427, 1073, 951, 44,
  586, 1046, 863, 250, 109, 8, 300, 128, 1123, 573, 1072, 29, 1359, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r37Word : ℕ := 0x10000000574000000c1d300000d36eb000095e55d0004d8864d001f2b42a800a2225fe402bcce05540a06b288b11f92a981fa56734c83bfcfa1ba23f3b87196c4873db3cace4d71f21312b92f86a4ab4409bbe2d4315fc551d53c9352022f9c4b1f25bfdb9c222944baffe75298ef1e0a8fbee6898b186c089559612fac4f1c3a93719672455a843b858c4e83149e5ec2b606349c0043019b8bdde4005ab65ec20010c000ef000288112200004d234d000006c20e0000006262
theorem r37Len : r37Raw.length = 232 := by decide +kernel
theorem r37Small : r37Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r37Packed : packNat radix (if false then r37Raw.reverse else r37Raw) = r37Word := by
  decide +kernel
noncomputable def r37 : Vec 232 false := ⟨r37Raw, r37Word, r37Len, r37Small, r37Packed⟩

theorem check37 : UBData.cols.map (dotCheck (radix ^ 231) r37) = BRows024.r37Raw := by
  decide +kernel

noncomputable def r38Raw : List ℕ := raw_nats% [
  836, 1287, 574, 612, 302, 797, 832, 199, 636, 267, 996, 1272, 882, 32, 653, 301, 1177, 1178, 811, 586, 1297, 652, 607, 879,
  247, 220, 282, 719, 790, 1096, 449, 924, 571, 215, 293, 346, 620, 435, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r38Word : ℕ := 0x100000001d9000000440a000004e52c00003ad980000204e1bc000dc9ded1004c27390c015d6e0e71054e4988de11baade1b533808a0ebf83383faba5274d3d3d314e4c0a51951cdd83c27391a6087b3e6c0d6d8f0b29a309ac4a26f5666ca6dbd7a21df3158d0e52ba0d6fbaeb0b4e85156bd17a5190fbb70eac0148b5480510c5d225d7e6e07483bd6a63263458ec7b99124f65f0600596f7576b01792b64930054a7bc55000fe33cf200026e2e7c00004a9a900000068f010000006129
theorem r38Len : r38Raw.length = 232 := by decide +kernel
theorem r38Small : r38Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r38Packed : packNat radix (if false then r38Raw.reverse else r38Raw) = r38Word := by
  decide +kernel
noncomputable def r38 : Vec 232 false := ⟨r38Raw, r38Word, r38Len, r38Small, r38Packed⟩

theorem check38 : UBData.cols.map (dotCheck (radix ^ 231) r38) = BRows024.r38Raw := by
  decide +kernel

noncomputable def r39Raw : List ℕ := raw_nats% [
  21, 1075, 1156, 376, 753, 1125, 839, 531, 8, 170, 996, 995, 200, 902, 0, 101, 891, 1119, 170, 666, 644, 1198, 303, 153,
  1311, 82, 144, 226, 1187, 234, 1262, 676, 251, 203, 1304, 898, 940, 941, 696, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r39Word : ℕ := 0x100000002df0000006de200000826a8000064f06f000391cf8d00192804b9008f96207202aa016bd80abd05f5862546a751c270b4404fbc2b746d49dcc0286a00ebc1afb273e0c55902793214e89aea924f889a231330fc58ed28bb2605a5d1d2236909e8102c8c35cc6219dd271a10bec9040a3102250659cf379b57a44790a6903d0f9e3b079ce837d366413d16b0cc46774af9385027550a9b7a0b4259882e02c3e4d2be0092e3adda00193b8f3e00037d082300005f5c2700000766ea00000060ac
theorem r39Len : r39Raw.length = 232 := by decide +kernel
theorem r39Small : r39Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r39Packed : packNat radix (if false then r39Raw.reverse else r39Raw) = r39Word := by
  decide +kernel
noncomputable def r39 : Vec 232 false := ⟨r39Raw, r39Word, r39Len, r39Small, r39Packed⟩

theorem check39 : UBData.cols.map (dotCheck (radix ^ 231) r39) = BRows024.r39Raw := by
  decide +kernel

noncomputable def r40Raw : List ℕ := raw_nats% [
  783, 641, 379, 1023, 415, 1149, 582, 554, 935, 948, 563, 176, 626, 1352, 1332, 1045, 558, 465, 1117, 90, 636, 1352, 1130, 1160,
  1247, 1393, 200, 1184, 1126, 768, 345, 1325, 714, 1087, 550, 1124, 333, 641, 80, 813, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r40Word : ℕ := 0x100000003550000007f37000009663a000073fe170004176899001ccaf9cf00a4501803030d5e55a30c55dfbb012b007b4b2882cbf1f10c5e47fdf05b3ff3f69533e2bd4cd86d13b975834258c9663f2877acdb051b19c62a3204d940cbeeb6dec0dbf550e2cbae12861966f116c287f2af6b7f94ce01a7271194eb08dd43dfb2d4a35c27a8eb747991cc31600bce0d30dd47faafa4487aa33ef531287c0b09d40bb2138f8502ec728614009f80a7df001c65fe7800041ab4fc00007604a400000994da0000007cc6
theorem r40Len : r40Raw.length = 232 := by decide +kernel
theorem r40Small : r40Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r40Packed : packNat radix (if false then r40Raw.reverse else r40Raw) = r40Word := by
  decide +kernel
noncomputable def r40 : Vec 232 false := ⟨r40Raw, r40Word, r40Len, r40Small, r40Packed⟩

theorem check40 : UBData.cols.map (dotCheck (radix ^ 231) r40) = BRows024.r40Raw := by
  decide +kernel

noncomputable def r41Raw : List ℕ := raw_nats% [
  855, 899, 1171, 1390, 1128, 1287, 627, 507, 539, 862, 743, 1141, 1219, 735, 531, 849, 115, 1302, 372, 67, 61, 946, 130, 895,
  883, 363, 908, 1361, 565, 164, 384, 33, 900, 385, 1222, 1068, 1060, 115, 913, 227, 1278, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r41Word : ℕ := 0x10000000527000000cbc700000f85b20000c54f6e00072b23050033f86f730131a14b5a05da445360186495ec7d57bab54f7e136902ebd9f9913ff2cc4c78891d83fb5beec49961ec70c4b77a1cbfd78190c532e337012921443fd0d5cb14bfd96f237e5664d693878324adc490d4fc3a1b88199d3eb1a0ec31f4c0ee825da9e5eced0c95f0e816d7ab0217a3c75ac8cb0faa711f30b43dc23394e4c94225a5bd3e20dbc02110b85cefd303e056fc6a00c327873a001fe71a2e0004380e6a00006f60db0000088ae300000075f9
theorem r41Len : r41Raw.length = 232 := by decide +kernel
theorem r41Small : r41Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r41Packed : packNat radix (if false then r41Raw.reverse else r41Raw) = r41Word := by
  decide +kernel
noncomputable def r41 : Vec 232 false := ⟨r41Raw, r41Word, r41Len, r41Small, r41Packed⟩

theorem check41 : UBData.cols.map (dotCheck (radix ^ 231) r41) = BRows024.r41Raw := by
  decide +kernel

noncomputable def r42Raw : List ℕ := raw_nats% [
  153, 1286, 616, 675, 856, 812, 181, 120, 1338, 221, 381, 262, 183, 355, 476, 1051, 1352, 1009, 554, 238, 356, 33, 577, 781,
  956, 27, 717, 723, 141, 887, 663, 1206, 846, 1023, 303, 384, 1070, 580, 847, 252, 1307, 429, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r42Word : ℕ := 0x100000001d70000004d2d0000065830000057350500036c48bc001ac4cd6900a987b414037d9d21810f9f46e6e23c42a48176cab2dfdb2858180adef327507bdd2569139d668940cafa897c2ae2599fca8d29846d0bb75a7a3e5f431f312bb2167ff7e076c8a0b50127d810e44c09cd8686d32c1a06d958b6a3a0c03b0ed2f278ad0c3fad078900fe30f4b36950fb3a18a7218b4fd20d025b9418c8b856e2931aefe62356f348d281f610134b036b520468375c9200dab7c6b300233b78eb0004945b02000075bd4600000889ae0000006674
theorem r42Len : r42Raw.length = 232 := by decide +kernel
theorem r42Small : r42Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r42Packed : packNat radix (if false then r42Raw.reverse else r42Raw) = r42Word := by
  decide +kernel
noncomputable def r42 : Vec 232 false := ⟨r42Raw, r42Word, r42Len, r42Small, r42Packed⟩

theorem check42 : UBData.cols.map (dotCheck (radix ^ 231) r42) = BRows024.r42Raw := by
  decide +kernel

noncomputable def r43Raw : List ℕ := raw_nats% [
  21, 419, 137, 369, 866, 318, 1227, 179, 838, 1105, 1115, 1293, 1256, 695, 1020, 575, 607, 155, 31, 680, 1246, 395, 988, 336,
  719, 1277, 78, 680, 788, 784, 1158, 624, 1379, 1153, 887, 1068, 198, 514, 1169, 1152, 1195, 1214, 226, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r43Word : ℕ := 0x1000000010d0000002d59000003ef68000039689200026512270013e859820085ff9b2302ee8ad55d0df0ac58f3391fb1448ccc1fba1e86820697795efed83b1c4b693aa8debadc2cc349d81895339ebfca8f658dcf34097dc84f2ff7624908b70eff72f845d6311591f7ce0c7e205e57957bd4e114b29eb6ae6f50584d22657d02ca2f2a68de533a3ba0d80ced2eca9a50b853212d9b4e64d2308f97be9c374f652c552a297aaa6b5dc270452d87a11d0c4a16f0067aa68e880139e2ce60003155832600064148e500009d305700000b32540000007d87
theorem r43Len : r43Raw.length = 232 := by decide +kernel
theorem r43Small : r43Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r43Packed : packNat radix (if false then r43Raw.reverse else r43Raw) = r43Word := by
  decide +kernel
noncomputable def r43 : Vec 232 false := ⟨r43Raw, r43Word, r43Len, r43Small, r43Packed⟩

theorem check43 : UBData.cols.map (dotCheck (radix ^ 231) r43) = BRows024.r43Raw := by
  decide +kernel

noncomputable def r44Raw : List ℕ := raw_nats% [
  506, 1047, 1028, 1366, 776, 1, 1404, 473, 1043, 835, 1403, 264, 864, 1086, 922, 344, 1092, 324, 1012, 1268, 325, 222, 497, 873,
  998, 550, 341, 471, 1177, 1029, 871, 348, 980, 691, 1315, 54, 1403, 1337, 1245, 1226, 184, 1257, 598, 1187, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r44Word : ℕ := 0x100000004cf000000cd69000010f5b60000ea3d4d000944681c00495332a101d7afaf1109e74b45742d5e1b8d81b3cb87eec56f9fdfefb976a3cd98ae59203ea4bdaaace81c04127937782764c5c4d0a6264f141033193d70725e2e29338bad12ff9a100b256f30d8820532b343c776566dda22c68273a8a2cf0e572940d8342f7aaf42120c132d377791be98a302332c12b98f93f5a32c837ec23a2a8b8d704a51f9d495e2a67e887d672592c7431d9c84ba7d5126f165b5d0085c1c929101860a76cf003b148c60000739b5780000af56ba00000c20c10000008d8e
theorem r44Len : r44Raw.length = 232 := by decide +kernel
theorem r44Small : r44Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r44Packed : packNat radix (if false then r44Raw.reverse else r44Raw) = r44Word := by
  decide +kernel
noncomputable def r44 : Vec 232 false := ⟨r44Raw, r44Word, r44Len, r44Small, r44Packed⟩

theorem check44 : UBData.cols.map (dotCheck (radix ^ 231) r44) = BRows024.r44Raw := by
  decide +kernel

noncomputable def r45Raw : List ℕ := raw_nats% [
  946, 962, 982, 515, 92, 1258, 28, 108, 928, 564, 1033, 9, 427, 1360, 706, 771, 455, 1172, 1182, 351, 400, 10, 205, 33,
  565, 387, 1164, 148, 840, 489, 1388, 150, 1031, 495, 623, 1327, 1119, 265, 1327, 211, 1045, 313, 840, 469, 887, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r45Word : ℕ := 0x100000003a40000009e2700000d573b0000bc87c30007a388f7003df1c7150198ac5b1a08ce5cc371296e4a1a20a8c1cf42af5a14dcdfb26af8401f3bd671df9a9974074350e8e9255b9a01c692d676ae7c0d4f2142a350643d1f208d14dd81cb50c6ef87e1d856a03e4449231b49db93634c3d848c1ef283b14110c3ae9679128550e69243662e96cb1a20d24e99f29daecc6c18c74664f6a928c8f2e971473a3553996c9d9b75123bf593a4956454124d8d6db793b1092250240377435f07979ed8e1015c79cc9a0033fd83c10006441e5c000095bae400000a2288000000738d
theorem r45Len : r45Raw.length = 232 := by decide +kernel
theorem r45Small : r45Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r45Packed : packNat radix (if false then r45Raw.reverse else r45Raw) = r45Word := by
  decide +kernel
noncomputable def r45 : Vec 232 false := ⟨r45Raw, r45Word, r45Len, r45Small, r45Packed⟩

theorem check45 : UBData.cols.map (dotCheck (radix ^ 231) r45) = BRows024.r45Raw := by
  decide +kernel

noncomputable def r46Raw : List ℕ := raw_nats% [
  1266, 617, 822, 367, 499, 1150, 719, 601, 577, 231, 224, 988, 694, 1366, 1291, 1092, 374, 812, 1132, 1242, 552, 639, 1199, 1176,
  669, 982, 243, 42, 51, 1309, 786, 1074, 1376, 71, 125, 616, 734, 1008, 790, 1221, 604, 979, 1004, 843, 916, 1317, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r46Word : ℕ := 0x10000000553000000ef20000014c11d00012d70c4000c8c7ab900688d22f402c4cd90430fb2f320a24bf23898433e377ddb2f9071f0950ed2ebdc803ce844ac88f65d030212617e15d83ec574cbd8610239b83dcfd588d09a6493e1818c16cfa16e807011993b34cf44d33c265a050a22c742ffc81c375e7114aae487d8a0905f7a1adbb9a3b74098888a73cb7a8e178ef6a49239a8c0981ed84858c107f5adc1f07b63d0f7f24b8ccfd07cb0aeab6b01885bf70f9d5d76d457f5ff707db1392ffcc6da0b7ca4ebfe01f6ab4e3b0047b474d300085074c40000c1165000000cd8570000008e27
theorem r46Len : r46Raw.length = 232 := by decide +kernel
theorem r46Small : r46Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r46Packed : packNat radix (if false then r46Raw.reverse else r46Raw) = r46Word := by
  decide +kernel
noncomputable def r46 : Vec 232 false := ⟨r46Raw, r46Word, r46Len, r46Small, r46Packed⟩

theorem check46 : UBData.cols.map (dotCheck (radix ^ 231) r46) = BRows024.r46Raw := by
  decide +kernel

noncomputable def r47Raw : List ℕ := raw_nats% [
  348, 1120, 134, 706, 1123, 1076, 716, 135, 1292, 1141, 218, 665, 517, 305, 134, 1032, 421, 828, 954, 1138, 44, 295, 119, 1049,
  428, 1282, 1322, 503, 1202, 814, 195, 758, 1243, 1079, 1104, 175, 723, 861, 1253, 400, 1161, 875, 725, 578, 611, 1081, 16, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r47Word : ℕ := 0x1000000003f0000000b52000001406f0000172d310001328442000c100d4f0060cfa28e027ef098530dddaef2cc42005372b810e489fdf9ded3b53fe8730049ac73ba903520c208dab6a303d4bb5edde9ef47c185c35403fe736122212a709f17117dcb868ad24d2a63c2a645778a4419df4bce96ba51bc7d0739c5575dd254225e087c4d3f059c666a4350e1527be7712a1ac21e8fe8aa40ea1a1ecb70235f3094004496b0dc200a09596e4fd6037f20e505de26f5ec7910a409924510f9d1da0b899831a75f3e590a2d87e31001c7787c17004279f0240007dc60f20000b8647200000c3775000000846c
theorem r47Len : r47Raw.length = 232 := by decide +kernel
theorem r47Small : r47Raw.sum ≤ 232 * 1428 := by decide +kernel
theorem r47Packed : packNat radix (if false then r47Raw.reverse else r47Raw) = r47Word := by
  decide +kernel
noncomputable def r47 : Vec 232 false := ⟨r47Raw, r47Word, r47Len, r47Small, r47Packed⟩

theorem check47 : UBData.cols.map (dotCheck (radix ^ 231) r47) = BRows024.r47Raw := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P4R024
