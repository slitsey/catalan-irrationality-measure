module

public import CatalanCore.GNV.GSeedModel
public import CatalanMeasure.Parametric.Degree

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric CatalanCore.Krisman.PrimeDilation.Carry
open OAI.InternalCatalan (palindromicRatResidue)

variable (P : Parameters) (p : ℕ) [hp : Fact p.Prime]

/-- The integral pencil `p² 𝒜⁰_p + Y 𝓛_p` over `ℤ_[p]`, rows ordered by `(i, r₀)`. -/
noncomputable def pencilZpMatrix : Matrix (Fin p × Fin P.n0) (Fin p × Fin P.n0) ℤ_[p][X] :=
  Matrix.of fun r k =>
    C (liftZ p ((p : ℚ) ^ 2 *
      filteredEntryRat P 0 p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val))) +
    X * C (liftZ p (filteredCatalanCoeffRat P p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val)))

noncomputable def pencilZp : ℤ_[p][X] := (pencilZpMatrix P p).det

variable {P p}

theorem pencil_entry_den (hP : Admissible P) (hp2 : p ≠ 2) (hpH : P.H 1 < p)
    (r k : Fin p × Fin P.n0) :
    (((p : ℚ) ^ 2 * filteredEntryRat P 0 p (p * r.2.val + r.1.val)
      (k.1.val + p * k.2.val)).den : ZMod p) ≠ 0 ∧
    ((filteredCatalanCoeffRat P p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val)).den : ZMod p) ≠ 0 := by
  have hz : (((p : ℚ) * 0).den : ZMod p) ≠ 0 := by simp
  exact ⟨scaledRatMatrix_entry_den P hP hp2 hpH 0 hz r k,
    (filtered_disp_block P hP hp2 r.2.isLt r.1 k.1 k.2.val).1⟩

theorem pencilZp_map_residue (hP : Admissible P) (hp2 : p ≠ 2) (hpH : P.H 1 < p) :
    (pencilZp P p).map PadicInt.toZMod = (pencilRes P p).det := by
  have h1 := RingHom.map_det (Polynomial.mapRingHom (PadicInt.toZMod (p := p))) (pencilZpMatrix P p)
  unfold pencilZp
  rw [Polynomial.coe_mapRingHom] at h1
  rw [h1]
  refine congrArg Matrix.det (Matrix.ext fun r k => ?_)
  have e := pencil_entry_den hP hp2 hpH r k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pencilZpMatrix, pencilRes, Matrix.of_apply,
    Polynomial.coe_mapRingHom]
  rw [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, Polynomial.map_C, Polynomial.map_X,
    liftZ_res e.1, liftZ_res e.2]

theorem pencilZp_eval (hP : Admissible P) (hp2 : p ≠ 2) (hpH : P.H 1 < p) (x : ℚ) :
    (pencilZp P p).eval₂ (algebraMap ℤ_[p] ℚ_[p]) (algebraMap ℚ ℚ_[p] ((p : ℚ) ^ 2 * x)) =
      algebraMap ℚ ℚ_[p] ((p : ℚ) ^ (2 * P.n p) * determinantRat P x p) := by
  have h1 := RingHom.map_det (Polynomial.eval₂RingHom (algebraMap ℤ_[p] ℚ_[p])
    (algebraMap ℚ ℚ_[p] ((p : ℚ) ^ 2 * x))) (pencilZpMatrix P p)
  have h2 := RingHom.map_det (algebraMap ℚ ℚ_[p]) (scaledRatMatrix P x p)
  rw [det_scaledRatMatrix] at h2
  unfold pencilZp
  rw [Polynomial.coe_eval₂RingHom] at h1
  rw [h1, h2]
  congr 1
  refine Matrix.ext fun r k => ?_
  have e := pencil_entry_den hP hp2 hpH r k
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, pencilZpMatrix, scaledRatMatrix,
    Matrix.of_apply, Polynomial.coe_eval₂RingHom, eval₂_add, eval₂_mul, eval₂_C, eval₂_X,
    liftZ_map (mem_Zl_of_den e.1), liftZ_map (mem_Zl_of_den e.2)]
  rw [filteredEntryRat_affine P x p]
  simp only [map_add, map_mul]
  ring

end CatalanCore.GNV
