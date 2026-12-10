module

public import CatalanCore.Uniform.Content.Generic.UR.RowBetaDescriptor
public import CatalanMeasure.GenD.Interface

@[expose] public section

namespace CatalanCore.Uniform.Content.Generic.UR

open Matrix CatalanCore.Uniform.Content.Generic.HOL
open CatalanMeasure.Parametric CatalanMeasure.GenD OAI.InternalCatalan

section

variable {p : ℕ} [Fact p.Prime]

theorem betaRawMatrix_scaled_den (S : BetaScheme) (N : ℕ) (z : ℚ) (hp : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p ^ 2) (hz : (z.den : ZMod p) ≠ 0)
    (i j : Fin ((betaParametersAt S N).n 1)) :
    (((p : ℚ) ^ 2 * betaRawMatrix S N z i j).den : ZMod p) ≠ 0 := by
  let P := betaParametersAt S N
  change (((p : ℚ) ^ 2 * filteredEntryRat P z 1 i.val j.val).den : ZMod p) ≠ 0
  rw [CatalanMeasure.Parametric.filteredEntryRat_affine, mul_add]
  have hB : (((p : ℚ) ^ 2 * filteredEntryRat P 0 1 i.val j.val).den : ZMod p) ≠ 0 :=
    scaled_base_den P hp hH i j
  have hC : ((filteredCatalanCoeffRat P 1 i.val j.val).den : ZMod p) ≠ 0 :=
    catalan_matrix_den P hp i j
  have hZ := (rational_residue_mul hz hC).1
  have hp' : ((((p : ℚ) ^ 2).den : ℕ) : ZMod p) ≠ 0 := by
    rw [← Nat.cast_pow, Rat.den_natCast, Nat.cast_one]
    exact one_ne_zero
  exact (rational_residue_add hB ((rational_residue_mul hp' hZ).1)).1

theorem betaRawMatrix_scaled_residue (S : BetaScheme) (N : ℕ) (z : ℚ) (hp : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p ^ 2) (hz : (z.den : ZMod p) ≠ 0) :
    scaledResidueMatrix (p := p) (betaRawMatrix S N z) =
      scaledResidueMatrix (p := p) (betaRawMatrix S N 0) := by
  ext i j
  exact scaledResidue_affine (betaParametersAt S N) hp hH z hz i j

/-- The exact first-digit rank of the normalized raw matrix. -/
noncomputable def betaFiniteRank (S : BetaScheme) (N p : ℕ) [Fact p.Prime] : ℕ :=
  (scaledResidueMatrix (p := p) (betaRawMatrix S N 0)).rank

/-- The retained size only changes how far the first-digit rank can
consume the two initial rungs. -/
def betaMinorRead (size rankCap : ℕ) : ℤ :=
  -((2 * size - (size - rankCap) : ℕ) : ℤ)

/-- Every square minor pays the finite first-digit cost of the same
compiled matrix. -/
theorem betaMinorRead_sound (S : BetaScheme) (N : ℕ) (z : ℚ) (hp : p ≠ 2)
    (hH : (betaParametersAt S N).H 1 < p ^ 2) (hz : (z.den : ZMod p) ≠ 0)
    {size : ℕ} (i j : Fin size ↪ Fin ((betaParametersAt S N).n 1)) :
    betaMinorRead size (betaFiniteRank S N p) ≤
      padicValRat p ((betaRawMatrix S N z).submatrix i j).det := by
  let M := (betaRawMatrix S N z).submatrix i j
  let r := betaFiniteRank S N p
  have hInt (a b : Fin size) : (((p : ℚ) ^ 2 * M a b).den : ZMod p) ≠ 0 :=
    betaRawMatrix_scaled_den S N z hp hH hz (i a) (j b)
  have hMap : scaledResidueMatrix (p := p) M =
      (scaledResidueMatrix (p := p) (betaRawMatrix S N z)).submatrix i j := by
    ext a b
    rfl
  have hg : (scaledResidueMatrix (p := p) M).rank ≤ r := by
    rw [hMap, betaRawMatrix_scaled_residue S N z hp hH hz]
    exact Matrix.rank_submatrix_le _ _ _
  have hw : (scaledResidueMatrix (p := p) M).rank ≤ size := Matrix.rank_le_width _
  have he : size - r ≤ size := Nat.sub_le _ _
  have hr : (scaledResidueMatrix (p := p) M).rank ≤ size - (size - r) := by omega
  exact residue_rank_valuation_lower M hInt he hr

end
end CatalanCore.Uniform.Content.Generic.UR
