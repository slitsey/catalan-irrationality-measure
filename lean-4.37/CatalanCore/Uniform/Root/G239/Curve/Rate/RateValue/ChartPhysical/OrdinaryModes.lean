module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.OrdinaryPhysical
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Rows
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Reference
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Ordinary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_ordinary_mode_evaluation {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (hn : P.n0 ≠ 0)
    (hnode : AlgebraicData.OrdinaryLocalNode d.infinityPolynomial (-(AlgebraicData.beta P : ℂ)) 0)
    (x z V : ℂ) (k : Fin 4) (hk : k ≠ 3) (hzi : z+Complex.I ≠ 0) :
    Program.horner (scalarOperations bases x) V
      ((chartRows (scalarOperations bases x) (algebraicNormalized P)
        (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
          (d.v 0) (d.v 1) (d.v 2) (d.v 3)) k).map (fun row => (hornerPolynomial row).eval z))=
      (z+Complex.I)^8*d.G (chartModeReference P k z+V/(z+Complex.I)^2) z := by
  let o := scalarOperations bases x
  let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  let H (rows : List (List ℂ)) := Program.horner o V (rows.map (fun row => (hornerPolynomial row).eval z))
  let F (ref : ℂ) := (z+Complex.I)^8*d.G (ref+V/(z+Complex.I)^2) z
  change H (chartRows o (algebraicNormalized P) cs k)=F (chartModeReference P k z)
  fin_cases k
  · change H (ordinary o cs (-(AlgebraicData.a1 P : ℂ)) 10)=F (-(AlgebraicData.a1 P : ℂ)/(z+Complex.I))
    exact scalar_ordinary_physical_evaluation d bases ha x z (-(AlgebraicData.a1 P : ℂ)) V hzi 10
      (fun j => ChartTruncation.scalar_ordinary_ten d bases ha hn x _ (Or.inl rfl) j j.isLt)
  · have hm : chartMark o (algebraicNormalized P) 1= -(AlgebraicData.beta P : ℂ) := by
      change -(o.integer 1+(AlgebraicData.b1 P : ℂ)+(AlgebraicData.b2 P : ℂ))= -(AlgebraicData.beta P : ℂ)
      rw [scalar_integer bases x 1]
      simp [AlgebraicData.beta,Complex.ofReal_add,Complex.ofReal_one]
    change H (ordinary o cs (chartMark o (algebraicNormalized P) 1) 9)=F (-(AlgebraicData.beta P : ℂ)/(z+Complex.I))
    rw [hm]
    exact scalar_ordinary_physical_evaluation d bases ha x z (-(AlgebraicData.beta P : ℂ)) V hzi 9
      (fun j => ChartTruncation.scalar_ordinary_nine d bases ha x hnode j j.isLt)
  · change H (ordinary o cs (o.integer 0) 10)=F ((0 : ℂ)/(z+Complex.I))
    rw [scalar_integer bases x 0]
    norm_num only [Int.cast_zero]
    exact scalar_ordinary_physical_evaluation d bases ha x z 0 V hzi 10
      (fun j => ChartTruncation.scalar_ordinary_ten d bases ha hn x 0 (Or.inr rfl) j j.isLt)
  · exact (hk rfl).elim

#print axioms scalar_ordinary_mode_evaluation
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source