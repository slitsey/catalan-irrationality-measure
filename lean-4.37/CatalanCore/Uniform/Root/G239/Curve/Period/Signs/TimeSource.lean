module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeGeneric
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.PhysicalSource
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HighPath

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def timePhysicalQuantities (bases : Powers) {P : Parameters}
    (d : AlgebraicData P) (U J : ℝ → ℂ) : RootQuantities (ℝ → ℂ) :=
  programRootQuantities (timeOperations bases) (physicalTimeNormalized P)
    (fun i _ => (d.v i : ℂ)) (fun _ => 0) (fun _ => 3) (fun _ => 1+2*Complex.I) U J

theorem timePhysicalQuantities_taylor (bases : Powers) (ha : bases.a = 2)
    {P : Parameters} (d : AlgebraicData P) (U J : ℝ → ℂ) (s : ℝ) (h : ℂ) :
    let q := timePhysicalQuantities bases d U J
    q.residual s+(1-q.inverseDefect s)*h+q.quadratic s*h^2+q.cubic s*h^3+q.quartic s*h^4 =
      J s*d.G (U s+h) (highPath s) := by
  let q := timePhysicalQuantities bases d U J
  let q' := programRootQuantities (scalarOperations bases ((s : ℂ)-1/2))
    (physicalNormalized P) (fun i => (d.v i : ℂ)) 0 3 (1+2*Complex.I) (U s) (J s)
  have hr := programRootQuantities_rel (time_scalar_rel bases s)
    (d := physicalTimeNormalized P) (e := physicalNormalized P)
    (coords := fun i _ => (d.v i : ℂ)) (vals := fun i => (d.v i : ℂ))
    (m := fun _ => 0) (l := fun _ => 3) (b := fun _ => 1+2*Complex.I)
    (U := U) (J := J)
    rfl rfl rfl rfl rfl (fun _ => rfl) rfl rfl rfl rfl rfl
  change q.residual s=q'.residual ∧ q.inverseDefect s=q'.inverseDefect ∧
    q.quadratic s=q'.quadratic ∧ q.cubic s=q'.cubic ∧ q.quartic s=q'.quartic at hr
  have ht := programRootQuantities_taylor bases ha d ((s : ℂ)-1/2) 0 3 (1+2*Complex.I) (U s) (J s) h
  change q'.residual+(1-q'.inverseDefect)*h+q'.quadratic*h^2+q'.cubic*h^3+q'.quartic*h^4 = _ at ht
  rw [← hr.1,← hr.2.1,← hr.2.2.1,← hr.2.2.2.1,← hr.2.2.2.2] at ht
  have hp : (0 : ℂ)+3*(2*((s : ℂ)-1/2))+
      (1+2*Complex.I)*(1-(2*((s : ℂ)-1/2))^2) = highPath s := by
    unfold highPath
    ring
  rw [hp] at ht
  exact ht

theorem timePhysicalQuantities_continuous (bases : Powers) {P : Parameters}
    (d : AlgebraicData P) (U J : ℝ → ℂ) (hU : Continuous U) (hJ : Continuous J) :
    let q := timePhysicalQuantities bases d U J
    Continuous q.residual ∧ Continuous q.inverseDefect ∧ Continuous q.quadratic ∧
      Continuous q.cubic ∧ Continuous q.quartic := by
  exact programRootQuantities_rel (time_continuous_rel bases)
    (d := physicalTimeNormalized P) (e := ⟨(),(),(),(),()⟩)
    (m' := ()) (l' := ()) (b' := ()) (U' := ()) (J' := ())
    (coords := fun i _ => (d.v i : ℂ)) (vals := fun _ => ())
    (m := fun _ => 0) (l := fun _ => 3) (b := fun _ => 1+2*Complex.I)
    (U := U) (J := J)
    continuous_const continuous_const continuous_const continuous_const continuous_const
    (fun _ => continuous_const) continuous_const continuous_const continuous_const hU hJ

#print axioms timePhysicalQuantities_taylor
#print axioms timePhysicalQuantities_continuous
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
