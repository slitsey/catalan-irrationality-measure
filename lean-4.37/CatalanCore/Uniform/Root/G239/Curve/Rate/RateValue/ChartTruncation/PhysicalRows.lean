module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.PhysicalCoefficients

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def physicalRows {P : Parameters} (d : AlgebraicData P) (i : ℕ) : ℂ[X] :=
  (List.ofFn (Fields.Sheets.physicalCoefficients d)).getD i 0

theorem physicalRows_fin {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    physicalRows d i=Fields.Sheets.physicalCoefficients d i := by
  fin_cases i <;> simp [physicalRows]

theorem physicalRows_degree {P : Parameters} (d : AlgebraicData P) :
    ∀ i, i<5 → (physicalRows d i).natDegree ≤ i+3 := by
  intro i hi
  have hh := physical_coeff_degree d ⟨i,hi⟩
  simpa only [← physicalRows_fin] using hh

theorem scalar_rawOrdinaryRow_source {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x m : ℂ) (j : ℕ) (hj : j<5) :
    hornerPolynomial (rawOrdinaryRow (scalarOperations bases x)
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) m j)=ordinaryPolynomial (physicalRows d) m j := by
  rw [scalar_rawOrdinaryRow bases x _ m j hj]
  unfold ordinaryPolynomial
  congr 1
  apply List.map_congr_left
  intro r hr
  have hrr : r<5-j := List.mem_range.mp hr
  have hell : j+r<5 := by omega
  have hh := physical_source_row d bases ha x ⟨j+r,hell⟩
  have he := physicalRows_fin d ⟨j+r,hell⟩
  rw [show hornerPolynomial
    ((Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
      (d.v 0) (d.v 1) (d.v 2) (d.v 3)).getD (j+r) [])=physicalRows d (j+r) from hh.trans he.symm]

#print axioms scalar_rawOrdinaryRow_source

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
