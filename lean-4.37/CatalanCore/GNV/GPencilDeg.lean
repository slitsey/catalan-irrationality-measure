module

public import CatalanCore.GNV.GPencilZp

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric

variable {P : Parameters} {p : ℕ} [hp : Fact p.Prime]

/-- The integral pencil has degree at most `n - g` (dependent displacement rows). -/
theorem pencilZp_natDegree_le (hP : Admissible P) (hp2 : p ≠ 2) (hpH : P.H 1 < p) :
    (pencilZp P p).natDegree ≤ P.n p - P.g p := by
  have hN : 0 < p := hp.out.pos
  let ψ := algebraMap ℤ_[p] ℚ_[p]
  let η := algebraMap ℚ ℚ_[p]
  have hinj : Function.Injective ψ := IsFractionRing.injective ℤ_[p] ℚ_[p]
  rw [← natDegree_map_eq_of_injective hinj]
  have h1 := RingHom.map_det (Polynomial.mapRingHom ψ) (pencilZpMatrix P p)
  unfold pencilZp
  rw [Polynomial.coe_mapRingHom] at h1
  rw [h1]
  let Af : Matrix (Fin (P.n p)) (Fin (P.n p)) ℚ :=
    Matrix.of fun i j => (p : ℚ) ^ 2 * filteredEntryRat P 0 p i.val j.val
  let Lf : Matrix (Fin (P.n p)) (Fin (P.n p)) ℚ := measureCatalanMatrix P p
  let Mf : Matrix (Fin (P.n p)) (Fin (P.n p)) ℚ_[p][X] :=
    (X : ℚ_[p][X]) • (Lf.map η).map C + (Af.map η).map C
  have hsub : (RingHom.mapMatrix (Polynomial.mapRingHom ψ)) (pencilZpMatrix P p) =
      Mf.submatrix (residueIndexEquiv P p) (residueIndexEquiv P p) := by
    refine Matrix.ext fun r k => ?_
    have e := pencil_entry_den hP hp2 hpH r k
    simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pencilZpMatrix, Matrix.of_apply,
      Polynomial.coe_mapRingHom, Matrix.submatrix_apply, Mf, Af, Lf, measureCatalanMatrix,
      Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, residueIndexEquiv_val, smul_eq_mul]
    rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
      liftZ_map (mem_Zl_of_den e.1), liftZ_map (mem_Zl_of_den e.2),
      Nat.add_comm (p * r.2.val) r.1.val]
    ring
  rw [hsub, Matrix.det_submatrix_equiv_self]
  let E : Matrix (Fin (P.n p)) (Fin (P.n p)) ℚ := 1 - reflectMatrix P p
  have hdetE : (E.map η).det = 1 := by
    have h := RingHom.map_det η E
    rw [RingHom.mapMatrix_apply] at h
    rw [← h]
    change η (1 - reflectMatrix P p).det = 1
    rw [det_one_sub_reflectMatrix, map_one]
  have hdetEC : ((E.map η).map C).det = 1 := by
    have h := RingHom.map_det (C : ℚ_[p] →+* ℚ_[p][X]) (E.map η)
    rw [RingHom.mapMatrix_apply] at h
    rw [← h, hdetE, map_one]
  have hM : ((E.map η).map C) * Mf =
      (X : ℚ_[p][X]) • ((E * Lf).map η).map C + ((E * Af).map η).map C := by
    simp only [Mf, Matrix.mul_add, Matrix.mul_smul, Matrix.map_mul]
  have hdet : Mf.det = ((X : ℚ_[p][X]) • ((E * Lf).map η).map C + ((E * Af).map η).map C).det := by
    rw [← hM, Matrix.det_mul, hdetEC, one_mul]
  rw [hdet, ← keptRows_card hP hN]
  apply OAI.InternalCatalan.natDegree_det_X_smul_add_le_of_rows
  intro i hi j
  have h0 := reflect_mul_catalan_row_eq_zero hP hN i hi j
  change η ((E * Lf) i j) = 0
  have : (E * Lf) i j = 0 := h0
  rw [this, map_zero]

end CatalanCore.GNV
