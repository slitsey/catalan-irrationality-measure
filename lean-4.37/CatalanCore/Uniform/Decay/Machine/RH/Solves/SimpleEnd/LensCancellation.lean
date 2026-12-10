module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LensNeighborhood
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FirstCorrection
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.UpperLens

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def rawOpeningWeight (P : Parameters) (k : Fin 6) (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : ℂ :=
  if k = 0 then rawRowWeight (Beta.tuple P j o) t false z
  else if k = 4 ∨ k = 5 then rawRowWeight (Beta.tuple P j o) t true z
  else Seams.columnProduct (Beta.tuple P j o) z

def rawActiveOpening (P : Parameters) (D : Lenses) (k : Fin 6) (j : ℕ)
    (t : ℂ) (o : Offset P) (z : ℂ) : ℂ := by
  classical
  exact if k = 1 then if z ∈ D.left then Beta.z₂ z^(2*(Beta.tuple P j o).g) else 0
  else if z ∈ bandOpening D k then -(rawOpeningWeight P k j t o z)⁻¹ else 0

theorem inverse_first_mul (c : ℂ) (J : Mat) :
    (1+Matrix.single (1 : Fin 4) 0 c)⁻¹*((1+Matrix.single 1 0 c)*J) = J := by
  rw [← Matrix.mul_assoc,Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (unit_elementary 1 0 (by norm_num) c)),Matrix.one_mul]

set_option maxHeartbeats 1600000 in
theorem firstCorrection_lens {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (j : ℕ) (t χ : ℂ) (o : Offset P) {z : ℂ}
    (him : 0 < z.im) (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → z ∉ closure (openingSet D i)) :
    firstCorrection P k j χ o z*lensMatrix P D j t χ o z =
      1+Matrix.single (activeFirst k) (activeSecond k) (rawActiveOpening P D k j t o z) := by
  classical
  have hn (i : Fin 3) (hi : openingIndex k ≠ some i) : z ∉ openingSet D i :=
    fun h => hinactive i hi (subset_closure h)
  fin_cases k
  · have hL : z ∈ D.left := hfirst.1
    have hR : z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    have hC : z ∉ D.column := hn 2 (by norm_num [openingIndex])
    rw [ContourProof.upper_lens_row_left C D hD j t χ o him hL hR hC]
    simp only [firstCorrection,firstCoupling,ite_true,mul_one]
    change (1+Matrix.single (1 : Fin 4) 0 _)⁻¹*((1+Matrix.single 1 0 _)*_) = _
    simpa [rawActiveOpening,rawOpeningWeight,bandOpening,activeFirst,activeSecond] using inverse_first_mul
      (Beta.z₂ z^(2*(Beta.tuple P j o).g))
      (1+Matrix.single (2 : Fin 4) 0 (if z ∈ D.rowLeft then -(rawRowWeight (Beta.tuple P j o) t false z)⁻¹ else 0))
  · have hR : z ∉ D.right := fun h => hfirst (subset_closure h)
    have hRL : z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hRR : z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    have hC : z ∉ D.column := hn 2 (by norm_num [openingIndex])
    have hh := ContourProof.upper_lens_first_left C D hD j t χ o him hR hRL hRR hC
    simpa [firstCorrection,firstCoupling,rawActiveOpening,activeFirst,activeSecond] using hh
  · have hL : z ∉ D.left := fun h => hfirst.1 (subset_closure h)
    have hR : z ∉ D.right := fun h => hfirst.2 (subset_closure h)
    have hRL : z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hRR : z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    have hh := ContourProof.upper_lens_column C D hD j t χ o him hL hR hRL hRR
    simpa [firstCorrection,firstCoupling,rawActiveOpening,rawOpeningWeight,bandOpening,activeFirst,activeSecond] using hh
  · have hL : z ∉ D.left := fun h => hfirst.1 (subset_closure h)
    have hR : z ∉ D.right := fun h => hfirst.2 (subset_closure h)
    have hRL : z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hRR : z ∉ D.rowRight := hn 1 (by norm_num [openingIndex])
    have hh := ContourProof.upper_lens_column C D hD j t χ o him hL hR hRL hRR
    simpa [firstCorrection,firstCoupling,rawActiveOpening,rawOpeningWeight,bandOpening,activeFirst,activeSecond] using hh
  · have hL : z ∉ D.left := fun h => hfirst.2 (subset_closure h)
    have hR : z ∈ D.right := hfirst.1
    have hRL : z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hC : z ∉ D.column := hn 2 (by norm_num [openingIndex])
    rw [ContourProof.upper_lens_row_right C D hD j t χ o him hL hR hRL hC]
    simp only [firstCorrection,firstCoupling,ite_true,mul_one]
    change (1+Matrix.single (1 : Fin 4) 0 _)⁻¹*((1+Matrix.single 1 0 _)*_) = _
    simpa [rawActiveOpening,rawOpeningWeight,bandOpening,activeFirst,activeSecond] using inverse_first_mul
      (Beta.z₂ z^(2*(Beta.tuple P j o).g)*χ)
      (1+Matrix.single (2 : Fin 4) 0 (if z ∈ D.rowRight then -(rawRowWeight (Beta.tuple P j o) t true z)⁻¹ else 0))
  · have hL : z ∉ D.left := fun h => hfirst.2 (subset_closure h)
    have hR : z ∈ D.right := hfirst.1
    have hRL : z ∉ D.rowLeft := hn 0 (by norm_num [openingIndex])
    have hC : z ∉ D.column := hn 2 (by norm_num [openingIndex])
    rw [ContourProof.upper_lens_row_right C D hD j t χ o him hL hR hRL hC]
    simp only [firstCorrection,firstCoupling,ite_true,mul_one]
    change (1+Matrix.single (1 : Fin 4) 0 _)⁻¹*((1+Matrix.single 1 0 _)*_) = _
    simpa [rawActiveOpening,rawOpeningWeight,bandOpening,activeFirst,activeSecond] using inverse_first_mul
      (Beta.z₂ z^(2*(Beta.tuple P j o).g)*χ)
      (1+Matrix.single (2 : Fin 4) 0 (if z ∈ D.rowRight then -(rawRowWeight (Beta.tuple P j o) t true z)⁻¹ else 0))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
