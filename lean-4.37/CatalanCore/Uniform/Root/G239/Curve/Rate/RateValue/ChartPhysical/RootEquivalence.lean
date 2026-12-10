module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.ModeEvaluation
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.ZeroEquivalence
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.Path
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactUnitData
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Set
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem family_scalar_chart_root_iff (t : NodeParameter) (k : Fin 4)
    (anchor height : ℝ) (hh : 0<height) (power : ℕ) (hp : 0<power)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (u : ℂ) :
    Program.horner (scalarOperations unitBases ((s:ℂ)-1/2)) u
      (chartCoefficients (scalarOperations unitBases ((s:ℂ)-1/2))
        (algebraicNormalized CatalanCore.GNV.g239)
        (List.ofFn (fun j : Fin 4 => ((familyData t).v j:ℂ)))
        k (anchor:ℂ) (height:ℂ) power)=0 ↔
    (familyData t).G
      (chartModeReference CatalanCore.GNV.g239 k (infinityPath anchor height power s)+(s:ℂ)^(2*power)*u)
      (infinityPath anchor height power s)=0 := by
  let z := infinityPath anchor height power s
  have hsc : (s : ℂ) ≠ 0 := by exact_mod_cast ne_of_gt hs.1
  have hn := chart_path_nonzero anchor height hh power s hs
  have hz : z=((anchor : ℂ)*(s : ℂ)^power+Complex.I*(height : ℂ)*(1-(s : ℂ))^power)/(s : ℂ)^power :=
    (chart_path_quotient anchor height power s (ne_of_gt hs.1)).symm
  refine scalar_chart_zero_iff_of_rows unitBases rfl (s : ℂ) anchor height u hsc power
    (algebraicNormalized CatalanCore.GNV.g239)
    (List.ofFn (fun j : Fin 4 => ((familyData t).v j : ℂ))) k z hz hn.2.2.2
    (fun y => (familyData t).G y z) (chartModeReference CatalanCore.GNV.g239 k z) ?_
  intro V
  have he := family_chart_rows_evaluation t unitBases rfl ((s : ℂ)-1/2) z V k hn.2.1 hn.2.2.1 hn.2.2.2
  simpa [List.getD,List.getElem?_ofFn] using he

#print axioms family_scalar_chart_root_iff
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source