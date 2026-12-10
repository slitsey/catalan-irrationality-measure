module

public import CatalanCore.GNV.Witness.SeedMinusTRowsRaw
public import CatalanCore.GNV.Witness.SeedMinusUTData

@[expose] public section
set_option maxRecDepth 8000

open CatalanCore.GNV.Witness.SeedMinus

namespace CatalanCore.GNV.Witness.SeedMinus.P5R024

noncomputable def r24Raw : List ℕ := raw_nats% [
  0, 34, 1422, 504, 1370, 756, 449, 289, 411, 831, 460, 22, 486, 694, 1342, 970, 568, 846, 1064, 430, 635, 1399, 421, 997,
  1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r24Word : ℕ := 0x100000003fd0000005c4c0000040ade00001d0bda000095ef9700024f523200073a647800126683d70026c3dbbc004465dcf40065e7c2b80080e3f750008ace926a007f65b8d600638a0ec10041ff44a70024ec4b4800114717240006ac6f1f00021614be00008333860000183e2a00000329980000004011
theorem r24Len : r24Raw.length = 211 := by decide +kernel
theorem r24Small : r24Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r24Packed : packNat radix (if false then r24Raw.reverse else r24Raw) = r24Word := by
  decide +kernel
noncomputable def r24 : Vec 211 false := ⟨r24Raw, r24Word, r24Len, r24Small, r24Packed⟩

theorem check24 : UTData.cols.map (dotCheck (radix ^ 210) r24) = TRowsRaw.row24 := by
  decide +kernel

noncomputable def r25Raw : List ℕ := raw_nats% [
  0, 425, 1034, 1333, 654, 1078, 741, 445, 1237, 410, 1269, 630, 1086, 203, 285, 456, 1013, 145, 1170, 1234, 744, 163, 651, 541,
  600, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r25Word : ℕ := 0x100000002710000003b89000002c3020000150868000073128d0001e1007b00063bdfe80010d775160025b831d80046f126fa00711876610099d654dd00b354423e00b39378fa009a8aec6200721ebb1a004807bf0500269bef0200116807af00068326d40001fc40bf00007b2ae7000016ee010000031e96000000448c
theorem r25Len : r25Raw.length = 211 := by decide +kernel
theorem r25Small : r25Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r25Packed : packNat radix (if false then r25Raw.reverse else r25Raw) = r25Word := by
  decide +kernel
noncomputable def r25 : Vec 211 false := ⟨r25Raw, r25Word, r25Len, r25Small, r25Packed⟩

theorem check25 : UTData.cols.map (dotCheck (radix ^ 210) r25) = TRowsRaw.row25 := by
  decide +kernel

noncomputable def r26Raw : List ℕ := raw_nats% [
  0, 0, 1403, 464, 732, 555, 292, 114, 1279, 390, 1268, 833, 1232, 1267, 716, 1339, 686, 395, 280, 1233, 423, 356, 1081, 1097,
  507, 1048, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r26Word : ℕ := 0x1000000043200000069980000050a190000278b6a0000df8dcb0003c8e809000d11d0580024e4cb780056ac2f9500ab9fa31701210d17d101a0affd4902043f060c0226e4e14a01fa9800e60190ff8c63011077de29009e354b06004e00243200205f0899000b2db88400032949ce0000b7054c00001fd019000003f3550000004a2f
theorem r26Len : r26Raw.length = 211 := by decide +kernel
theorem r26Small : r26Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r26Packed : packNat radix (if false then r26Raw.reverse else r26Raw) = r26Word := by
  decide +kernel
noncomputable def r26 : Vec 211 false := ⟨r26Raw, r26Word, r26Len, r26Small, r26Packed⟩

theorem check26 : UTData.cols.map (dotCheck (radix ^ 210) r26) = TRowsRaw.row26 := by
  decide +kernel

noncomputable def r27Raw : List ℕ := raw_nats% [
  0, 457, 1407, 490, 756, 1011, 292, 1224, 1236, 1, 624, 550, 585, 1254, 475, 141, 1131, 5, 715, 1133, 700, 910, 1013, 136,
  134, 1088, 1274, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r27Word : ℕ := 0x100000005150000008703000006c795000037d7b600014aaa9b0005da498600151877b3003e15add00097f4fa8c01397781cf02265ca402033c50524d04321283dc04b3f8a6690490c5af5103d6f3989002cb626edf01c155fa8900f2757ce5006fa071d9002b6ca211000e14c0420003bc1a9d0000c9fe43000020ba63000003d8b30000004937
theorem r27Len : r27Raw.length = 211 := by decide +kernel
theorem r27Small : r27Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r27Packed : packNat radix (if false then r27Raw.reverse else r27Raw) = r27Word := by
  decide +kernel
noncomputable def r27 : Vec 211 false := ⟨r27Raw, r27Word, r27Len, r27Small, r27Packed⟩

theorem check27 : UTData.cols.map (dotCheck (radix ^ 210) r27) = TRowsRaw.row27 := by
  decide +kernel

noncomputable def r28Raw : List ℕ := raw_nats% [
  0, 912, 804, 713, 178, 395, 381, 660, 316, 1167, 591, 226, 560, 169, 286, 1149, 1060, 1135, 675, 90, 179, 144, 773, 878,
  251, 877, 406, 1368, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r28Word : ℕ := 0x1000000057400000093580000078d1d00003fb88100018410da000717ae27001a812ede005134a7f500cfc873ac01c2004db003410e8eb2052fc18fb307274ef59108912289cb08ecb26cfa081749095d0660acc7c5045c645db40293bfb9a8014f30271f00915c296900354caa1d0010508dcb0004187f9d0000d2643200002069f600000396d70000003fd8
theorem r28Len : r28Raw.length = 211 := by decide +kernel
theorem r28Small : r28Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r28Packed : packNat radix (if false then r28Raw.reverse else r28Raw) = r28Word := by
  decide +kernel
noncomputable def r28 : Vec 211 false := ⟨r28Raw, r28Word, r28Len, r28Small, r28Packed⟩

theorem check28 : UTData.cols.map (dotCheck (radix ^ 210) r28) = TRowsRaw.row28 := by
  decide +kernel

noncomputable def r29Raw : List ℕ := raw_nats% [
  0, 10, 513, 1065, 47, 1203, 260, 815, 933, 865, 523, 519, 369, 760, 1375, 604, 83, 1229, 719, 859, 474, 300, 1393, 51,
  406, 686, 416, 742, 428, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r29Word : ℕ := 0x100000001c9000000334c000002d620000019e81f0000aafa29000363962b000dbef69e002dc0c752007f532f93012c5208f8025e83e6620420bdf22e063d49f3c10836ce120e0971503a8f097dceff7308580650d10668b9475b044ae08c19027f8cf7690141dfcf1b008b238a080033300e18000fd3628400040a3ede0000d484c7000021d038000003e57100000044f0
theorem r29Len : r29Raw.length = 211 := by decide +kernel
theorem r29Small : r29Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r29Packed : packNat radix (if false then r29Raw.reverse else r29Raw) = r29Word := by
  decide +kernel
noncomputable def r29 : Vec 211 false := ⟨r29Raw, r29Word, r29Len, r29Small, r29Packed⟩

theorem check29 : UTData.cols.map (dotCheck (radix ^ 210) r29) = TRowsRaw.row29 := by
  decide +kernel

noncomputable def r30Raw : List ℕ := raw_nats% [
  0, 1073, 590, 458, 612, 674, 188, 878, 1165, 859, 1318, 981, 657, 422, 656, 37, 337, 203, 1315, 913, 1103, 516, 192, 1125,
  1086, 1128, 1187, 904, 968, 560, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r30Word : ℕ := 0x1000000024e00000044eb000003f5640000259d78000102d7c800055ceb540016cc78d5004fc39d2a00ea0979ff0247ed64a704e3c7b63c0913a11c470eac73136714beb7227219b7e1a0c31c00477a781ac8762bef167cfa2f93108af8efee0aa0a7dcb805ef4c5c5702dccbca17012eaa34380069d38845001ed8c170000757b0c900016345300000333b3100000549f5000000565a
theorem r30Len : r30Raw.length = 211 := by decide +kernel
theorem r30Small : r30Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r30Packed : packNat radix (if false then r30Raw.reverse else r30Raw) = r30Word := by
  decide +kernel
noncomputable def r30 : Vec 211 false := ⟨r30Raw, r30Word, r30Len, r30Small, r30Packed⟩

theorem check30 : UTData.cols.map (dotCheck (radix ^ 210) r30) = TRowsRaw.row30 := by
  decide +kernel

noncomputable def r31Raw : List ℕ := raw_nats% [
  0, 1328, 1270, 479, 593, 332, 421, 153, 828, 706, 407, 714, 293, 1015, 332, 672, 1053, 372, 533, 68, 207, 586, 582, 186,
  72, 775, 465, 347, 1257, 112, 970, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r31Word : ℕ := 0x100000003e900000073ed000006936600003dcef80001a5dc0d0008b1f2ff0024e25c2b00812816fd017c6f583503bbbd7bd1081525a1010f32a4aca018f6e90c1023fa0be9ad2d9e923a0032fd15de3b3244c5804b2bb33f76fe21743c8214167f7b05880d3e5f18fe06ca60041803035e951e0125c23918005f00359d0019bd7e270005bdf4e6000107acd2000024ba0c000003c4d600000042e9
theorem r31Len : r31Raw.length = 211 := by decide +kernel
theorem r31Small : r31Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r31Packed : packNat radix (if false then r31Raw.reverse else r31Raw) = r31Word := by
  decide +kernel
noncomputable def r31 : Vec 211 false := ⟨r31Raw, r31Word, r31Len, r31Small, r31Packed⟩

theorem check31 : UTData.cols.map (dotCheck (radix ^ 210) r31) = TRowsRaw.row31 := by
  decide +kernel

noncomputable def r32Raw : List ℕ := raw_nats% [
  0, 292, 141, 635, 1181, 827, 848, 846, 40, 184, 884, 908, 262, 1403, 1343, 758, 728, 1225, 858, 1126, 479, 955, 779, 248,
  616, 1351, 766, 870, 815, 680, 1176, 1299, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r32Word : ℕ := 0x10000000533000000a3d5000009d75b000061c3940002c02c85000f4c6933004456a5a400fbd29e11030c3f95d7080da7b71c12578401ee244d8372a93ed4d2e0c55f8afcadac801608f61697be01a0f39f134d03d793a1a633de793bdc68fe57f790f27638430b6d9f1f9b2b9a720f853a4aed069ec3657d026ed2afc100c322fc130033692e2a000b2dfbdf0001f4234a000043612f00000682550000005fcc
theorem r32Len : r32Raw.length = 211 := by decide +kernel
theorem r32Small : r32Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r32Packed : packNat radix (if false then r32Raw.reverse else r32Raw) = r32Word := by
  decide +kernel
noncomputable def r32 : Vec 211 false := ⟨r32Raw, r32Word, r32Len, r32Small, r32Packed⟩

theorem check32 : UTData.cols.map (dotCheck (radix ^ 210) r32) = TRowsRaw.row32 := by
  decide +kernel

noncomputable def r33Raw : List ℕ := raw_nats% [
  0, 226, 447, 604, 128, 1095, 1355, 421, 550, 1077, 17, 1126, 65, 225, 1394, 342, 144, 610, 1352, 919, 205, 536, 1273, 1033,
  1137, 1067, 1314, 563, 181, 90, 1064, 637, 1240, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r33Word : ℕ := 0x100000004f90000009f8d000009c91b0000637aef0002ded00a0010678250004b71e7f4011ec4447f03962f17a909cfa5feb0172cbba48d2fa87aeb2a55de0f290b883469fedcbee7140ff1ed0c1cbad6053bea7105ffc0f75077de7e07172dabe814560275d0f89c9a4778e1602a26427fa25911feafd23b07648d00e702a1c2cdd500cd9e34a30034fe787d000b4b8a600001ee885b000040e8e7000006167e00000057a6
theorem r33Len : r33Raw.length = 211 := by decide +kernel
theorem r33Small : r33Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r33Packed : packNat radix (if false then r33Raw.reverse else r33Raw) = r33Word := by
  decide +kernel
noncomputable def r33 : Vec 211 false := ⟨r33Raw, r33Word, r33Len, r33Small, r33Packed⟩

theorem check33 : UTData.cols.map (dotCheck (radix ^ 210) r33) = TRowsRaw.row33 := by
  decide +kernel

noncomputable def r34Raw : List ℕ := raw_nats% [
  0, 1159, 1082, 1001, 666, 986, 1326, 321, 784, 117, 76, 559, 212, 408, 543, 755, 1408, 287, 1211, 1122, 245, 140, 1406, 870,
  1084, 1223, 1304, 1005, 594, 1181, 1050, 605, 1016, 1288, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r34Word : ℕ := 0x1000000052a000000ac3100000af93d000073ed8500037a25460014ab71c40062f67f8001880aed92051e22937e0ea2e2b7862437b3fe4d4e341657ab94532d99e0f85f8bbce270a23f83ffe6575143773b7ee6097156defa28072fe19ba4fbd2d8654a5c5ad25f485fe521959ba4863ec877f6457bc68b851f9bd2cd730c8d967e1a045066d5fb0144a5a28800505d1a0a00106487bc0002ab83c6000054c1f9000007733d000000699b
theorem r34Len : r34Raw.length = 211 := by decide +kernel
theorem r34Small : r34Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r34Packed : packNat radix (if false then r34Raw.reverse else r34Raw) = r34Word := by
  decide +kernel
noncomputable def r34 : Vec 211 false := ⟨r34Raw, r34Word, r34Len, r34Small, r34Packed⟩

theorem check34 : UTData.cols.map (dotCheck (radix ^ 210) r34) = TRowsRaw.row34 := by
  decide +kernel

noncomputable def r35Raw : List ℕ := raw_nats% [
  0, 472, 1085, 794, 207, 985, 1230, 135, 1346, 9, 84, 391, 489, 719, 246, 556, 868, 565, 249, 22, 13, 101, 158, 371,
  365, 151, 289, 893, 492, 491, 545, 929, 774, 804, 225, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r35Word : ℕ := 0x100000001040000002359000002714c00001c36890000ed69c000060b8542001fbbe1ed0089cda95001f8a6fafe062d376f2010be091d1527990d1e065244a707cf96ed94690af57e49c413631b0364dac9c83bb0c40eaaaf6c5b1d13677a59f0577b4a1296333d9f152819040e29bfc6b38d0b6dfbba9d6f37989f1bcd189fd8050d097bc5562503251692f500e306f40a0035922dc3000a5c34a1000199269e000030a5dd0000044a5f000000429e
theorem r35Len : r35Raw.length = 211 := by decide +kernel
theorem r35Small : r35Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r35Packed : packNat radix (if false then r35Raw.reverse else r35Raw) = r35Word := by
  decide +kernel
noncomputable def r35 : Vec 211 false := ⟨r35Raw, r35Word, r35Len, r35Small, r35Packed⟩

theorem check35 : UTData.cols.map (dotCheck (radix ^ 210) r35) = TRowsRaw.row35 := by
  decide +kernel

noncomputable def r36Raw : List ℕ := raw_nats% [
  0, 1389, 1083, 1237, 496, 1398, 433, 1204, 1413, 18, 340, 140, 654, 1148, 1286, 927, 1288, 496, 910, 986, 682, 1349, 1421, 803,
  565, 1283, 587, 754, 184, 1107, 1309, 507, 375, 764, 179, 417, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r36Word : ℕ := 0x100000001c50000003c2c000003ffd900002c77800001699ae30008f0b272002dcd0a4c00c3132b3702c039dc8f088a22da99170ccb30653691372bda721320577ed3bbf059275e6aa845ea06ccfdc820b0d20db0b13591ca5006712aa073165229e65db1e1a667d4b03f067cd886921162ecdbfb9167117c8c66b81296459bc8d6fe1e7f89c2680bbb5fa83403ee031ac9012254b9180047300329000e8c005d000268b55500004f4c83000007690100000071cd
theorem r36Len : r36Raw.length = 211 := by decide +kernel
theorem r36Small : r36Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r36Packed : packNat radix (if false then r36Raw.reverse else r36Raw) = r36Word := by
  decide +kernel
noncomputable def r36 : Vec 211 false := ⟨r36Raw, r36Word, r36Len, r36Small, r36Packed⟩

theorem check36 : UTData.cols.map (dotCheck (radix ^ 210) r36) = TRowsRaw.row36 := by
  decide +kernel

noncomputable def r37Raw : List ℕ := raw_nats% [
  0, 815, 268, 104, 367, 681, 1341, 282, 393, 550, 1058, 539, 27, 1185, 683, 394, 1419, 1134, 478, 257, 844, 107, 26, 227,
  871, 816, 0, 922, 33, 1115, 342, 362, 199, 1179, 1336, 1020, 1039, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r37Word : ℕ := 0x1000000043400000098b200000aabf000007c2d1800041e6c66001b2ec76a00910ef7ac02830d7675096e8da6281e6f485952555680cd7ed1bba725bec6dfac09106b41a031cadc6ff392abfb00541e85540cb2d41b3053967932cfb42ebc0eb92aead6dcf2dc986cbeff7502a9baa2551e1f048f40c9c70731b3bed100a1a42cb1a5bcbed926464b088602531a0b6cd14e07d1fe8d0b0201ecdd23006f1d95c40013d9220e0002daf613000051aef5000006ad18000000578e
theorem r37Len : r37Raw.length = 211 := by decide +kernel
theorem r37Small : r37Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r37Packed : packNat radix (if false then r37Raw.reverse else r37Raw) = r37Word := by
  decide +kernel
noncomputable def r37 : Vec 211 false := ⟨r37Raw, r37Word, r37Len, r37Small, r37Packed⟩

theorem check37 : UTData.cols.map (dotCheck (radix ^ 210) r37) = TRowsRaw.row37 := by
  decide +kernel

noncomputable def r38Raw : List ℕ := raw_nats% [
  0, 197, 989, 18, 720, 991, 33, 402, 373, 1416, 1039, 599, 1341, 847, 1331, 800, 1059, 949, 236, 661, 869, 933, 1139, 158,
  1372, 91, 368, 3, 1415, 219, 862, 771, 655, 1042, 1277, 1416, 516, 1180, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r38Word : ℕ := 0x100000004c2000000af4f00000c6ce4000092c39c0004f2933600213b485f00b4c411c3033239e5770c46d38ffa289ae54a1974f4acf0ed27f4f82e9e968ea2cc3d277d0dd9702bdf3c9105a18d005798fb1bb50be6189725f80f8e26d0069828f3e11f3f72681eb077e6965529e5bc66b288136127c82782f33793524dfc1e951f4c798a8cfc0816ffddedeb6c54802ae024cf165e290ad7ea694d02bcc086e900955f7b6d001a61f97c0003c3e98a00006b2d57000008b38b0000006e80
theorem r38Len : r38Raw.length = 211 := by decide +kernel
theorem r38Small : r38Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r38Packed : packNat radix (if false then r38Raw.reverse else r38Raw) = r38Word := by
  decide +kernel
noncomputable def r38 : Vec 211 false := ⟨r38Raw, r38Word, r38Len, r38Small, r38Packed⟩

theorem check38 : UTData.cols.map (dotCheck (radix ^ 210) r38) = TRowsRaw.row38 := by
  decide +kernel

noncomputable def r39Raw : List ℕ := raw_nats% [
  0, 150, 742, 121, 1144, 806, 774, 498, 80, 449, 50, 449, 1063, 1262, 733, 50, 768, 1271, 329, 666, 212, 1345, 742, 567,
  807, 1212, 1393, 513, 392, 470, 556, 450, 329, 219, 1226, 770, 40, 417, 207, 1, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r39Word : ℕ := 0x100000000f6000000234000000298910000202c1300012430800008136ddb002e4b88c100dce84cd6037eeb63f20c34244aa82523a01bfc636ed6bad3ebe8d410dbf2e4a06f10b0cbc0e0eb482edcfa6ea3640ed5fe5b8cd7fe7ebf2ddb1a9b02af8c58138bd70b91a23321db294d55ead5069cae2b336e96071502839ff7a676aa60c2742c309b5f20c306369b7a407ec83d03d833171515fac58b065d93c22601a94da67e005ea5144c00119e042f0002aac7910000507979000006dbcc0000005ae9
theorem r39Len : r39Raw.length = 211 := by decide +kernel
theorem r39Small : r39Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r39Packed : packNat radix (if false then r39Raw.reverse else r39Raw) = r39Word := by
  decide +kernel
noncomputable def r39 : Vec 211 false := ⟨r39Raw, r39Word, r39Len, r39Small, r39Packed⟩

theorem check39 : UTData.cols.map (dotCheck (radix ^ 210) r39) = TRowsRaw.row39 := by
  decide +kernel

noncomputable def r40Raw : List ℕ := raw_nats% [
  0, 1117, 946, 1228, 673, 162, 565, 1037, 658, 1067, 613, 115, 140, 231, 1383, 924, 284, 236, 339, 1136, 297, 1096, 1132, 627,
  1080, 801, 1346, 1231, 1407, 11, 611, 271, 820, 1371, 1014, 671, 711, 1254, 136, 1304, 1, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r40Word : ℕ := 0x10000000540000000ca3c00000efe260000b96a4300068d46f7002e2fbc65010807dc1e04e9d0274613e4bdf677457a43fa7cd3b4fdfb2e37ebf5d33946e5103b8f31c618668047300d28a85feaa41d58175fc2fb06342eb97b9dc0aeb6637c13fcdea00d7ecbcdfb8bcec0fc854dd2af3b6744932b58f290b2bd70171bd680dd8cf3cf77e68148b01994b3e0781ad76d48d68c1ee4acab8cab1d43370c3d6efc0f68d02eb903b85eaeac00c351fced002153b95c000497336200007cd4a9000009842c000000755e
theorem r40Len : r40Raw.length = 211 := by decide +kernel
theorem r40Small : r40Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r40Packed : packNat radix (if false then r40Raw.reverse else r40Raw) = r40Word := by
  decide +kernel
noncomputable def r40 : Vec 211 false := ⟨r40Raw, r40Word, r40Len, r40Small, r40Packed⟩

theorem check40 : UTData.cols.map (dotCheck (radix ^ 210) r40) = TRowsRaw.row40 := by
  decide +kernel

noncomputable def r41Raw : List ℕ := raw_nats% [
  0, 242, 816, 1333, 924, 735, 37, 1333, 368, 85, 1328, 113, 693, 1199, 752, 499, 872, 931, 474, 387, 647, 28, 1336, 1257,
  867, 523, 1222, 31, 57, 144, 913, 1031, 939, 369, 491, 1072, 211, 1374, 1209, 616, 162, 1, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r41Word : ℕ := 0x100000000cb0000001eec00000279cd000021a7a2000150fe3a000a4dfce80041823fdc015b37924c061c04c88017ba2dc1e750580efe46ef4ea1f267776f03ee1acc675f03f2338028c9121114437ffa4c576d28387a4c430a3639c52105c74a34e2dbcba613fc30ff51b2353a21014a6c62d0abb08c3cbab2a3df2c0f1d1d26809cda9bdf1360daa1df534d279d4ddd30a523cfaaade41afe8c8dae59cc7052372429e7a40f2cbe39ac03979f2f0100b88796ea001ec85141000428009c00006fce6400000898d70000006be5
theorem r41Len : r41Raw.length = 211 := by decide +kernel
theorem r41Small : r41Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r41Packed : packNat radix (if false then r41Raw.reverse else r41Raw) = r41Word := by
  decide +kernel
noncomputable def r41 : Vec 211 false := ⟨r41Raw, r41Word, r41Len, r41Small, r41Packed⟩

theorem check41 : UTData.cols.map (dotCheck (radix ^ 210) r41) = TRowsRaw.row41 := by
  decide +kernel

noncomputable def r42Raw : List ℕ := raw_nats% [
  0, 1013, 560, 471, 516, 1179, 637, 805, 908, 369, 1407, 136, 916, 45, 1080, 1385, 1413, 691, 679, 961, 703, 142, 224, 442,
  789, 1056, 28, 1320, 928, 684, 918, 1087, 380, 202, 1156, 476, 1197, 189, 1337, 420, 1127, 1065, 1, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r42Word : ℕ := 0x10000000453000000b25500000e31e80000bc9f8700072a1c0100364edb83014dfa0d6606b06f7a4c1d2b33023c6dcb8f689368e65a6193156d3eea2d8057808cfb1d8b50142cb186ab78933fd81ab7bbc35436458c3d9e1226b29bad07d9a43d9d46a067fa6a3e1494762c6b0b63d84a06cd30d2ee347ca6d77d140e18096414570c2005580a39f31065e6307d3ceacf3c3bf1690878177911477579a6c1458f2dc7eef0835a2d2b9b391784ae5577054a760f4d0102e2bb3400293568de000550fe3f000088e1b000000a16ae0000007942
theorem r42Len : r42Raw.length = 211 := by decide +kernel
theorem r42Small : r42Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r42Packed : packNat radix (if false then r42Raw.reverse else r42Raw) = r42Word := by
  decide +kernel
noncomputable def r42 : Vec 211 false := ⟨r42Raw, r42Word, r42Len, r42Small, r42Packed⟩

theorem check42 : UTData.cols.map (dotCheck (radix ^ 210) r42) = TRowsRaw.row42 := by
  decide +kernel

noncomputable def r43Raw : List ℕ := raw_nats% [
  0, 156, 1084, 765, 794, 1251, 637, 493, 643, 341, 1242, 642, 1249, 179, 387, 220, 1269, 719, 248, 391, 498, 1218, 781, 737,
  267, 615, 597, 243, 1189, 341, 513, 425, 41, 1135, 1234, 461, 463, 399, 1232, 1131, 689, 763, 83, 1, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r43Word : ℕ := 0x1000000007e0000001420000001c44000001a682900012172290009a2ca1a004260310b017bcd5b9507320a87861e09cd5f526d3d7f30295d680d3708de856c2ecdc85fc7799a2c339182d13d3ea3edb75fc0240c512c89fe727ae24b5db8188bca991cca6b86c83ba67088aa0a12bf6d1fe26bc6d1d637d02c169ab83f797844624fd5d4ffccd18d1c3af9d9dfb6341757e49f2db80a95c4c0fbd168f90c144238b765004e1810e7d14c53ac3bea2d15c8f4b21804e2627ab200edc1cb4e00259441470004cdddfd00007a5977000008f2640000006c76
theorem r43Len : r43Raw.length = 211 := by decide +kernel
theorem r43Small : r43Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r43Packed : packNat radix (if false then r43Raw.reverse else r43Raw) = r43Word := by
  decide +kernel
noncomputable def r43 : Vec 211 false := ⟨r43Raw, r43Word, r43Len, r43Small, r43Packed⟩

theorem check43 : UTData.cols.map (dotCheck (radix ^ 210) r43) = TRowsRaw.row43 := by
  decide +kernel

noncomputable def r44Raw : List ℕ := raw_nats% [
  0, 95, 1323, 1204, 151, 1046, 502, 1040, 13, 307, 307, 754, 1190, 1164, 80, 1420, 132, 1221, 1251, 1334, 1137, 280, 815, 486,
  445, 1254, 908, 29, 969, 1027, 1200, 127, 339, 519, 1413, 1240, 819, 311, 268, 654, 1321, 880, 605, 14, 1, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r44Word : ℕ := 0x1000000003a0000000869000000cbd000000d3a0f0000a0bd620005e1e3ec002c2a994501117e1c93059321718e18ebfb6e0460b0c5e41b48ed15b827dd463d67515845da4811c8fb8d7f23636fba79dac75db8dacc9915e6bc5986e22569302934c0f91647f67a8490cb3667eba0770a2ab7b086d9984c1a6d844c71b7115ace64d761cf0430c2c38fd8ed05155bd015f468a7c1afa87f5034077bdc7d79b7f8d360269e260d18d84a0758e2a242dc652cbb9aa119f1e3b71f05bfe915ce0115ccd8c5002bcd929900059e6d7c0000902fbc00000a8c960000007b6b
theorem r44Len : r44Raw.length = 211 := by decide +kernel
theorem r44Small : r44Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r44Packed : packNat radix (if false then r44Raw.reverse else r44Raw) = r44Word := by
  decide +kernel
noncomputable def r44 : Vec 211 false := ⟨r44Raw, r44Word, r44Len, r44Small, r44Packed⟩

theorem check44 : UTData.cols.map (dotCheck (radix ^ 210) r44) = TRowsRaw.row44 := by
  decide +kernel

noncomputable def r45Raw : List ℕ := raw_nats% [
  0, 147, 723, 359, 1388, 1410, 1228, 1085, 667, 570, 67, 480, 519, 1234, 1100, 665, 148, 146, 18, 192, 837, 740, 142, 553,
  10, 502, 1188, 1258, 403, 255, 1115, 478, 522, 743, 75, 764, 888, 380, 562, 487, 970, 267, 1096, 453, 1136, 1, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r45Word : ℕ := 0x1000000049d000000c8e3000010edad0000eecb010009a7a20d004e1e1871020232c8d90b0df4395633e3aa736ed2de829fc2ee951fdce239ce3cc4cedadc0d808cecc7d13614d0ef4a4cc533e7176391ef1fe4d62309f909556ad4145702ff323c47b58f2fd2bfb3d9e23e7251d13651fd7e0f494a63e82f3db69a8d409dcce126293871f9bf2afc7f886059a3c53237f70394a812ad8d92bdfc887d136d352ef181d0418c2695ac2282ffbda6e46e29ca33fb15972cf2c488241c36857007754b3a97014fbade0c0031383ff00005d82e5200008a3ba80000096e190000006d43
theorem r45Len : r45Raw.length = 211 := by decide +kernel
theorem r45Small : r45Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r45Packed : packNat radix (if false then r45Raw.reverse else r45Raw) = r45Word := by
  decide +kernel
noncomputable def r45 : Vec 211 false := ⟨r45Raw, r45Word, r45Len, r45Small, r45Packed⟩

theorem check45 : UTData.cols.map (dotCheck (radix ^ 210) r45) = TRowsRaw.row45 := by
  decide +kernel

noncomputable def r46Raw : List ℕ := raw_nats% [
  0, 618, 546, 1124, 617, 314, 858, 52, 1146, 1346, 688, 1110, 1411, 1191, 1258, 891, 450, 122, 1366, 1357, 500, 943, 57, 853,
  1294, 24, 459, 292, 137, 1163, 778, 87, 276, 679, 1192, 561, 1066, 182, 1428, 766, 563, 1180, 1168, 373, 1382, 333, 1, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r46Word : ℕ := 0x1000000017b00000043fa000006320f00005ecdaa0004272d40002453e6580101eaaccc05f7b6cc431e16e6137b8321037a55f3d5301ec492571a2a84ae87fed768c852a7b30d697bf0df8508cf40c7ab706f07add395d4f752485ce0e9fe79f7b29f3b01daed6419dbf74ef17475378a41491d2230c22161766a1eaacca7fd8e17f0f1013e52e4b60d4c5f16a63b5a804f14c8fe234a07a6075b64fde6dde27ef563c1267fbea0fff4360647ce6496aa5afd410df702222e30cd6b079fc3309062f72309e7c2facd01b73fea63003f561a8c0007687a540000add92500000bd853000000859a
theorem r46Len : r46Raw.length = 211 := by decide +kernel
theorem r46Small : r46Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r46Packed : packNat radix (if false then r46Raw.reverse else r46Raw) = r46Word := by
  decide +kernel
noncomputable def r46 : Vec 211 false := ⟨r46Raw, r46Word, r46Len, r46Small, r46Packed⟩

theorem check46 : UTData.cols.map (dotCheck (radix ^ 210) r46) = TRowsRaw.row46 := by
  decide +kernel

noncomputable def r47Raw : List ℕ := raw_nats% [
  0, 1251, 1342, 50, 907, 1222, 1331, 738, 642, 688, 1258, 1120, 915, 1130, 948, 239, 263, 1206, 825, 378, 1239, 581, 1104, 1215,
  464, 1213, 987, 441, 285, 641, 1332, 253, 121, 120, 577, 667, 689, 885, 923, 422, 528, 1262, 894, 953, 718, 964, 361, 1,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
  0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
noncomputable def r47Word : ℕ := 0x1000000019800000048db0000069f1c00006566020004760751002750feb4011a0ebde5069c9dc00f21dad103b7962790cd5e47ae64ba2ed73bd9f2e709327992b0177ea5a3a5da44558408d24c6b4e4d51b7f0d9c5f96e55c3a983ab9e55999c323ca42592fb0e38f7c158d71dd927765172167886303c81c068840031632e44287db29a7025527b66c98d14ffdb6684a25807ad7041e312ca829f021ea8be83bf10b8e5dba2940770aaf3f4f837cdcb8f008792aac330c5d87b43e5f92bead662b2a9361de9c5a60ac78f624101d433714b004266f32f0007ad960f0000b2f6c300000c2d1a0000008dc5
theorem r47Len : r47Raw.length = 211 := by decide +kernel
theorem r47Small : r47Raw.sum ≤ 211 * 1428 := by decide +kernel
theorem r47Packed : packNat radix (if false then r47Raw.reverse else r47Raw) = r47Word := by
  decide +kernel
noncomputable def r47 : Vec 211 false := ⟨r47Raw, r47Word, r47Len, r47Small, r47Packed⟩

theorem check47 : UTData.cols.map (dotCheck (radix ^ 210) r47) = TRowsRaw.row47 := by
  decide +kernel

end CatalanCore.GNV.Witness.SeedMinus.P5R024
