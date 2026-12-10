module

public import CatalanCore.GNV.GLemmaL
public import CatalanCore.GNV.GKronecker
public import CatalanMeasure.Parametric.PrimeNonvanishing

@[expose] public section

namespace CatalanCore.GNV

open Polynomial Matrix CatalanMeasure.Parametric
open OAI.InternalCatalan (palindromicRatResidue palindromicTransitionMatrix palindromicReversedTransitionMatrix)

variable (P : Parameters) (p : ℕ) [hp : Fact p.Prime]

/-- Residues of the `N = 1` rational base matrix (auxiliary row `n0` included). -/
noncomputable def bres (r : ℕ) (k : Fin P.n0) : ZMod p :=
  palindromicRatResidue p (filteredEntryRat P 0 1 r k.val)

/-- Residues of the `N = 1` displacement matrix. -/
noncomputable def lres (r : ℕ) (k : Fin P.n0) : ZMod p :=
  palindromicRatResidue p (filteredCatalanCoeffRat P 1 r k.val)

/-- The reduced fixed pencil for the sign `σ`. -/
noncomputable def resSeedMatrix (σ : ZMod p) : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)[X] :=
  Matrix.of fun r k => C (bres P p r.val k + σ * bres P p (r.val + 1) k) +
    X * C (lres P p r.val k + σ * lres P p (r.val + 1) k)

noncomputable def resSeed (σ : ZMod p) : (ZMod p)[X] := (resSeedMatrix P p σ).det

/-- The reduction mod `p` of `p² 𝒜⁰_p + Y 𝓛_p`, rows ordered by `(i, r₀)`. -/
noncomputable def pencilRes : Matrix (Fin p × Fin P.n0) (Fin p × Fin P.n0) (ZMod p)[X] :=
  Matrix.of fun r k =>
    C (palindromicRatResidue p ((p : ℚ) ^ 2 *
      filteredEntryRat P 0 p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val))) +
    X * C (palindromicRatResidue p
      (filteredCatalanCoeffRat P p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val)))

noncomputable def pencilX : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)[X] :=
  Matrix.of fun r k => C (bres P p r.val k) + (C (eps p) * X) * C (lres P p r.val k)

noncomputable def pencilZ : Matrix (Fin P.n0) (Fin P.n0) (ZMod p)[X] :=
  Matrix.of fun r k => C (bres P p (r.val + 1) k) + (C (eps p) * X) * C (lres P p (r.val + 1) k)

variable {P p}

theorem pencilRes_eq_blockPencil (hP : Admissible P) (hp2 : p ≠ 2) (hpH : P.H 1 < p) :
    pencilRes P p = blockPencil (C : ZMod p →+* (ZMod p)[X]) (pencilX P p) (pencilZ P p) := by
  have hz : (((p : ℚ) * 0).den : ZMod p) ≠ 0 := by simp
  ext r k
  have h1 := congrFun (congrFun (scaledRatMatrix_residue_eq_blocks P hP hp2 hpH 0 hz) r) k
  have h2 := (filtered_disp_block P hP hp2 r.2.isLt r.1 k.1 k.2.val).2
  have e1 : palindromicRatResidue p ((p : ℚ) ^ 2 *
      filteredEntryRat P 0 p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val)) =
      palindromicTransitionMatrix p k.1 r.1 * bres P p r.2.val k.2 +
        palindromicReversedTransitionMatrix p k.1 r.1 * bres P p (r.2.val + 1) k.2 := by
    have h1' : palindromicRatResidue p ((p : ℚ) ^ 2 *
      filteredEntryRat P 0 p (p * r.2.val + r.1.val) (k.1.val + p * k.2.val)) =
        ResidueBlockMatrix P p r k := h1
    rw [h1']
    unfold ResidueBlockMatrix baseB0Residue baseB1Residue
    rw [baseFilteredContraction_eq_residue hp2 hpH.le r.2.val k.2,
      baseFilteredContraction_eq_residue hp2 hpH.le (r.2.val + 1) k.2]
    rfl
  simp only [pencilRes, blockPencil, pencilX, pencilZ, Matrix.of_apply]
  rw [e1, h2]
  simp only [bres, lres, map_add, map_mul]
  ring

theorem pencil_comb (σ : ZMod p) :
    pencilX P p + C σ • pencilZ P p =
      (Polynomial.compRingHom (C (eps p) * X)).mapMatrix (resSeedMatrix P p σ) := by
  ext r k
  simp only [pencilX, pencilZ, resSeedMatrix, Matrix.add_apply, Matrix.smul_apply,
    Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply, smul_eq_mul,
    Polynomial.coe_compRingHom_apply, add_comp, mul_comp, C_comp, X_comp]
  simp only [map_add, map_mul]
  ring

theorem det_pencilX_comb (σ : ZMod p) :
    (pencilX P p + C σ • pencilZ P p).det = (resSeed P p σ).comp (C (eps p) * X) := by
  rw [pencil_comb, ← RingHom.map_det]
  rfl

theorem det_pencilRes (hP : Admissible P) (hp2 : p ≠ 2) (hpH : P.H 1 < p) :
    (pencilRes P p).det = C (palindromicTransitionMatrix p).det ^ P.n0 *
      ((resSeed P p 0).comp (C (eps p) * X) *
        ((resSeed P p 1).comp (C (eps p) * X)) ^ ((p - 1) / 2) *
        ((resSeed P p (-1)).comp (C (eps p) * X)) ^ ((p - 1) / 2)) := by
  rw [pencilRes_eq_blockPencil hP hp2 hpH, det_blockPencil C hp2]
  have h0 : (pencilX P p).det = (resSeed P p 0).comp (C (eps p) * X) := by
    simpa using det_pencilX_comb (P := P) (p := p) 0
  have h1 : (pencilX P p + pencilZ P p).det = (resSeed P p 1).comp (C (eps p) * X) := by
    simpa using det_pencilX_comb (P := P) (p := p) 1
  have h2 : (pencilX P p - pencilZ P p).det = (resSeed P p (-1)).comp (C (eps p) * X) := by
    have := det_pencilX_comb (P := P) (p := p) (-1)
    rw [map_neg, map_one, neg_smul, one_smul, ← sub_eq_add_neg] at this
    exact this
  rw [h0, h1, h2]

end CatalanCore.GNV
