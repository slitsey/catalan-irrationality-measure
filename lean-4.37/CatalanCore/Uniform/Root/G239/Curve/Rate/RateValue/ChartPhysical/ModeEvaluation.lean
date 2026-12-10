module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.OrdinaryModes
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.CorrectedMode
public import CatalanCore.Uniform.Root.G239.Curve.GeometryLocal.Proof
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_mode_physical_evaluation {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (hn : P.n0 ≠ 0)
    (hnode : AlgebraicData.OrdinaryLocalNode d.infinityPolynomial (-(AlgebraicData.beta P : ℂ)) 0)
    (x z V : ℂ) (k : Fin 4) (hz : z ≠ 0) (hm : z-1 ≠ 0) (hi : z+Complex.I ≠ 0) :
    Program.horner (scalarOperations bases x) V
      ((chartRows (scalarOperations bases x) (algebraicNormalized P)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3)) k).map (fun row => (hornerPolynomial row).eval z))=
      (z+Complex.I)^8*d.G (chartModeReference P k z+V/(z+Complex.I)^2) z := by
  by_cases hk : k=3
  · subst k
    simpa only [chartRows,ite_true] using scalar_corrected_mode_evaluation d bases ha hnode x z V hz hm hi
  · exact scalar_ordinary_mode_evaluation d bases ha hn hnode x z V k hk hi

theorem family_chart_rows_evaluation (t : NodeParameter) (bases : Powers) (ha : bases.a=2)
    (x z V : ℂ) (k : Fin 4) (hz : z ≠ 0) (hm : z-1 ≠ 0) (hi : z+Complex.I ≠ 0) :
    Program.horner (scalarOperations bases x) V
      ((chartRows (scalarOperations bases x) (algebraicNormalized CatalanCore.GNV.g239)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized CatalanCore.GNV.g239)
          ((familyData t).v 0) ((familyData t).v 1) ((familyData t).v 2) ((familyData t).v 3)) k).map
            (fun row => (hornerPolynomial row).eval z))=
      (z+Complex.I)^8*(familyData t).G (chartModeReference CatalanCore.GNV.g239 k z+V/(z+Complex.I)^2) z := by
  apply scalar_mode_physical_evaluation (familyData t) bases ha
    (by norm_num [CatalanCore.GNV.g239]) _ x z V k hz hm hi
  simpa only [Complex.ofReal_neg] using (GeometryLocalProof.family_local_geometry_proof t).local_infinity

#print axioms scalar_mode_physical_evaluation
#print axioms family_chart_rows_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source