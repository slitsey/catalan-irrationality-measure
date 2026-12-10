module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.G239RootMeaning
public import CatalanCore.Uniform.Root.G239.Curve.Loop.LaurentAlgebra

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

theorem exists_path_coordinate (s : ℝ) (hs : s∈Set.Icc (0:ℝ) 1) :
    ∃ z : ℂ, ‖z‖=1 ∧ (z+z⁻¹)/4=((s-1/2:ℝ):ℂ) := by
  obtain ⟨z,hz,hc⟩ := Laurent.exists_unit_symmetric_coordinate
    (x:=2*s-1) (by constructor <;> linarith [hs.1,hs.2])
  refine ⟨z,hz,?_⟩
  have hh := congrArg (fun a : ℂ => a/2) hc
  push_cast at hh ⊢
  convert hh using 1 <;> ring

theorem circleInput_coordinate (p : Kernel.Poly) (hp : p.valid=true) (hbits : p.bits=0)
    (s : ℝ) (z : ℂ) (hz : ‖z‖=1) (hc : (z+z⁻¹)/4=((s-1/2:ℝ):ℂ)) :
    circleInput p z=inputFunction p s := by
  have he : (s:ℂ)=((0:ℚ):ℂ)+((1:ℚ):ℂ)/2+((1:ℚ):ℂ)*(z+z⁻¹)/4 := by
    norm_num only [Rat.cast_zero,Rat.cast_one,zero_add,one_mul]
    rw [hc]
    push_cast
    ring
  have hh := Packed.kernelFunction_coordinate p hp 0 1 (by norm_num) s z hz he
  rw [inputFunction,← hh]
  simp only [circleInput,Packed.polyValue,hbits,pow_zero,div_one]
  ring

#print axioms circleInput_coordinate
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
