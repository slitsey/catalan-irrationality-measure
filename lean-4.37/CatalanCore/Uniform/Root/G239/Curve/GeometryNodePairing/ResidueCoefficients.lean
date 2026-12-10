module
public import CatalanCore.Uniform.Root.G239.Curve.LocalPolynomials
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.InfinityResidues
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.SimpleRootMatch
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Polynomial CatalanMeasure.Parametric RateIntegrals

noncomputable def zeroCoefficients {P : Parameters} (d : AlgebraicData P) (z : ℂ) : Fin 5 → ℂ :=
  ![z*d.N4 z,-d.N3 z,(z-1)*d.N2 z,
    -(((AlgebraicData.a2 P-AlgebraicData.b2 P : ℝ):ℂ)*z*(z-1)^2*(z+1)-
      ((2*AlgebraicData.a3 P+AlgebraicData.b1 P : ℝ):ℂ)*(z-1)^3*(z+1)),
    (z-1)^3*(z+1)]

noncomputable def infinityCoefficients {P : Parameters} (d : AlgebraicData P) (u : ℂ) : Fin 5 → ℂ :=
  ![(d.C0:ℂ)*u^3+(d.v 3:ℂ)*u^2+(d.C2:ℂ)*u,
    -((AlgebraicData.B0 P:ℂ)*u^4+(d.B1:ℂ)*u^3+(d.v 1:ℂ)*u^2+(d.v 2:ℂ)*u+AlgebraicData.B4 P),
    (1-u)*((AlgebraicData.A0 P:ℂ)*u^3+(d.A1:ℂ)*u^2+(d.v 0:ℂ)*u+AlgebraicData.A3 P),
    -(((AlgebraicData.a2 P-AlgebraicData.b2 P:ℝ):ℂ)*(1-u)^2*(1+u)-
      ((2*AlgebraicData.a3 P+AlgebraicData.b1 P:ℝ):ℂ)*(1-u)^3*(1+u)),
    (1-u)^3*(1+u)]

theorem zeroCoefficients_continuous {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    Continuous (fun z => zeroCoefficients d z i) := by
  fin_cases i <;> simp only [zeroCoefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one]
  all_goals unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4; fun_prop

theorem infinityCoefficients_continuous {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    Continuous (fun z => infinityCoefficients d z i) := by
  fin_cases i <;> simp only [infinityCoefficients,Matrix.cons_val_zero,Matrix.cons_val_succ,
    Matrix.cons_val_fin_one] <;> fun_prop

theorem zeroCoefficients_rescaling {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    quarticValue (zeroCoefficients d z) (z*y)=z*d.G y z := by
  norm_num [quarticValue,zeroCoefficients,AlgebraicData.G,AlgebraicData.GPolynomial] <;> ring

theorem infinityCoefficients_eval {P : Parameters} (d : AlgebraicData P) (y u : ℂ) :
    quarticValue (infinityCoefficients d u) y=(d.infinityPolynomial u).eval y := by
  norm_num [quarticValue,infinityCoefficients,AlgebraicData.infinityPolynomial] <;> ring

theorem zero_simple_b1 (d : AlgebraicData CatalanCore.GNV.g239) :
    let c : ℂ := -(AlgebraicData.b1 CatalanCore.GNV.g239:ℂ)
    let a := zeroCoefficients d 0
    a 1+2*a 2*c+3*a 3*c^2+4*a 4*c^3≠0 := by
  norm_num [zeroCoefficients,AlgebraicData.N2,AlgebraicData.N3,
    AlgebraicData.A0,AlgebraicData.B0,AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,
    AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]

theorem infinity_simple_residue (d : AlgebraicData CatalanCore.GNV.g239) (k : Fin 2) :
    let c : ℂ := if k=0 then -(AlgebraicData.a1 CatalanCore.GNV.g239:ℂ) else 0
    let a := infinityCoefficients d 0
    a 1+2*a 2*c+3*a 3*c^2+4*a 4*c^3≠0 := by
  fin_cases k <;> norm_num [infinityCoefficients,AlgebraicData.A3,AlgebraicData.B4,
    AlgebraicData.a1,AlgebraicData.a2,AlgebraicData.a3,AlgebraicData.beta,
    AlgebraicData.b1,AlgebraicData.b2,CatalanCore.GNV.g239]
#print axioms zero_simple_b1
#print axioms infinity_simple_residue
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
