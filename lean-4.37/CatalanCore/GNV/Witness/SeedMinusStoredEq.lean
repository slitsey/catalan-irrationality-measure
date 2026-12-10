module

public import CatalanCore.GNV.Witness.SeedMinusBridge
public import CatalanCore.GNV.Witness.Stored
public import Mathlib.Algebra.Polynomial.Reverse
public import Mathlib.Algebra.Polynomial.Degree.Operations

/-!
# The stored seed minus polynomial is `491 · (companion charpoly).reverse`

The 211 low coefficients of the monic characteristic polynomial of the reduced matrix `V S`
(sigma = -1), and the kernel-checked comparison with the stored list `G239Stored.ints2`.
-/

@[expose] public section
open Polynomial

namespace CatalanCore.GNV.Witness.SeedMinus

noncomputable def coefList : List ℕ := raw_nats% [
  482, 1009, 1241, 1082, 61, 351, 741, 64, 754, 181, 269, 801, 985, 1286, 726, 2, 822, 301, 1175, 764, 909, 1062, 571, 526,
  224, 924, 460, 543, 684, 1117, 740, 833, 1123, 67, 198, 326, 367, 146, 291, 1333, 909, 278, 1163, 74, 742, 720, 633, 435,
  714, 808, 405, 228, 683, 530, 1215, 355, 973, 294, 364, 639, 343, 654, 336, 962, 933, 290, 23, 586, 1260, 539, 1410, 492,
  516, 471, 351, 448, 1218, 1169, 703, 1168, 144, 404, 78, 457, 862, 568, 1083, 98, 276, 832, 1356, 778, 38, 518, 690, 1303,
  370, 597, 876, 1246, 559, 1203, 673, 367, 716, 469, 970, 670, 1338, 1159, 540, 1408, 1306, 224, 701, 1409, 630, 37, 236, 1325,
  765, 676, 0, 140, 91, 816, 352, 309, 745, 859, 757, 1271, 549, 210, 1325, 399, 385, 809, 474, 161, 1069, 706, 1133, 916,
  132, 28, 491, 1147, 390, 1275, 80, 905, 843, 470, 361, 719, 570, 484, 614, 1147, 192, 1339, 34, 823, 1294, 1262, 694, 1242,
  955, 888, 1095, 1189, 3, 206, 1288, 1271, 1329, 554, 927, 895, 328, 1255, 162, 341, 888, 283, 486, 1244, 1269, 825, 1292, 1327,
  760, 775, 1255, 993, 25, 978, 579, 499, 100, 1180, 1190, 676, 889, 479, 79, 1219, 689, 596, 1260]

theorem coefList_length : coefList.length = 211 := by decide +kernel

noncomputable def coeffF (i : Fin 211) : F := ((coefList.getD i.val 0 : ℕ) : F)

/-- Coefficient `m` of the monic polynomial. -/
noncomputable def Qc (m : ℕ) : F := if m = 211 then 1 else ((coefList.getD m 0 : ℕ) : F)

theorem stored_vs_data : ∀ n : Fin 212,
    (((G239Stored.ints2.getD n.val 0 : ℤ)) : F) = 491 * Qc (211 - n.val) := by
  decide +kernel

theorem ints2_length : G239Stored.ints2.length = 212 := by decide +kernel

theorem Q_coeff (m : ℕ) :
    ((X : F[X]) ^ (210 + 1) + ∑ i : Fin (210 + 1), C (coeffF i) * X ^ i.val).coeff m = Qc m := by
  rw [coeff_add, coeff_X_pow, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  unfold Qc
  by_cases h211 : m = 210 + 1
  · subst h211
    rw [if_pos rfl, if_pos rfl, Finset.sum_eq_zero]
    · simp
    · intro i _
      have := i.isLt
      rw [if_neg (by omega)]
  · rw [if_neg h211, if_neg h211, zero_add]
    by_cases hm : m < 211
    · rw [Finset.sum_eq_single (⟨m, hm⟩ : Fin (210 + 1))]
      · simp [coeffF]
      · intro i _ hi
        rw [if_neg]
        intro e; apply hi; exact Fin.ext e.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [Finset.sum_eq_zero, List.getD_eq_default _ _ (by rw [coefList_length]; omega)]
      · simp
      · intro i _
        have := i.isLt
        rw [if_neg (by omega)]

theorem Q_natDegree :
    ((X : F[X]) ^ (210 + 1) + ∑ i : Fin (210 + 1), C (coeffF i) * X ^ i.val).natDegree = 211 := by
  apply natDegree_eq_of_le_of_coeff_ne_zero
  · rw [natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [Q_coeff]
    unfold Qc
    rw [if_neg (by omega), List.getD_eq_default _ _ (by rw [coefList_length]; omega)]
    simp
  · rw [Q_coeff]
    unfold Qc
    rw [if_pos rfl]
    decide

/-- The binding statement `hstored` of the certificate, for `sigma = -1`. -/
theorem stored_eq :
    G239Stored.stored 2 = C (491 : F) *
      ((X : F[X]) ^ (210 + 1) + ∑ i : Fin (210 + 1), C (coeffF i) * X ^ i.val).reverse := by
  ext n
  rw [coeff_C_mul, coeff_reverse, Q_natDegree, Q_coeff, G239Stored.stored_coeff]
  by_cases hn : n ≤ 211
  · rw [revAt_le hn]
    have h := stored_vs_data ⟨n, by omega⟩
    simpa [G239Stored.storedInts] using h
  · rw [revAt_eq_self_of_lt (by omega)]
    have h1 : (G239Stored.storedInts 2).getD n 0 = 0 := by
      show G239Stored.ints2.getD n 0 = 0
      exact List.getD_eq_default _ _ (by rw [ints2_length]; omega)
    rw [h1]
    unfold Qc
    rw [if_neg (by omega), List.getD_eq_default _ _ (by rw [coefList_length]; omega)]
    simp

end CatalanCore.GNV.Witness.SeedMinus
