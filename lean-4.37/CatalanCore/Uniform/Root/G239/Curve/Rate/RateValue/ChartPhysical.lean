module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartProgram
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.InfinityPath
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactUnitData
public import CatalanCore.Uniform.Root.G239.Curve.FamilyBase
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.RootEquivalence

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

noncomputable def physicalReference (k : Fin 4) (z : ℂ) : ℂ :=
  let P := CatalanCore.GNV.g239
  (![(-AlgebraicData.a1 P:ℂ)/(z+Complex.I),
    (-AlgebraicData.beta P:ℂ)/(z+Complex.I),0,
    -(AlgebraicData.b1 P:ℂ)/z-(AlgebraicData.b2 P:ℂ)/(z-1)-1/(z+Complex.I)] : Fin 4 → ℂ) k

/-- Scalar chart roots are exactly physical roots at every interior path point. -/
theorem scalar_chart_root_iff (t : NodeParameter) (k : Fin 4)
    (anchor height : ℝ) (hh : 0<height) (power : ℕ) (hp : 0<power)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (u : ℂ) :
    Program.horner (scalarOperations unitBases ((s:ℂ)-1/2)) u
      (chartCoefficients (scalarOperations unitBases ((s:ℂ)-1/2))
        (algebraicNormalized CatalanCore.GNV.g239)
        (List.ofFn (fun j : Fin 4 => ((familyData t).v j:ℂ)))
        k (anchor:ℂ) (height:ℂ) power)=0 ↔
    (familyData t).G
      (physicalReference k (infinityPath anchor height power s)+(s:ℂ)^(2*power)*u)
      (infinityPath anchor height power s)=0 := by
  have hRef : physicalReference k (infinityPath anchor height power s)=
      chartModeReference CatalanCore.GNV.g239 k (infinityPath anchor height power s) := by
    fin_cases k <;> simp [physicalReference,chartModeReference]
  rw [hRef]
  exact family_scalar_chart_root_iff t k anchor height hh power hp s hs u

#print axioms scalar_chart_root_iff

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
