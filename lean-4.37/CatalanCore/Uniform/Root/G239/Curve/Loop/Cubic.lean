module

public import CatalanCore.Uniform.Root.G239.Curve.Path

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Complex

noncomputable def cubicFactor (w : ℂ) (s : ℝ) : ℂ :=
  (-8/5-(11/10:ℂ)*Complex.I)+((s-1/2:ℝ):ℂ)*(-4*w-9/10)+
    ((s-1/2:ℝ):ℂ)^2*((3/5:ℂ)+(22/5:ℂ)*Complex.I)

noncomputable def cubicDerivative (w : ℂ) (s : ℝ) : ℂ :=
  (-8/5-(11/10:ℂ)*Complex.I)+2*((s-1/2:ℝ):ℂ)*(-4*w-9/10)+
    3*((s-1/2:ℝ):ℂ)^2*((3/5:ℂ)+(22/5:ℂ)*Complex.I)

theorem cubicPath_factor (w : ℂ) (s : ℝ) :
    CatalanCore.Uniform.Root.G239.Curve.cubicPath w s-w = ((s-1/2:ℝ):ℂ)*cubicFactor w s := by
  dsimp [CatalanCore.Uniform.Root.G239.Curve.cubicPath,cubicFactor]
  push_cast
  ring

theorem cubicPath_hasDerivAt (w : ℂ) (s : ℝ) :
    HasDerivAt (CatalanCore.Uniform.Root.G239.Curve.cubicPath w) (cubicDerivative w s) s := by
  have hfun : CatalanCore.Uniform.Root.G239.Curve.cubicPath w =
      fun s => w+((s-1/2:ℝ):ℂ)*cubicFactor w s := by
    funext r
    have hh := cubicPath_factor w r
    linear_combination hh
  rw [hfun]
  have hs : HasDerivAt (fun r : ℝ => ((r-1/2:ℝ):ℂ)) 1 s := by
    simpa using ((hasDerivAt_id s).sub_const (1/2)).ofReal_comp
  have hf := ((hasDerivAt_const s (-8/5-(11/10:ℂ)*Complex.I)).add
    (hs.mul_const (-4*w-9/10))).add
      ((hs.pow 2).mul_const ((3/5:ℂ)+(22/5:ℂ)*Complex.I))
  have hd := (hs.mul hf).const_add w
  convert hd using 1
  · rfl
  · dsimp [cubicDerivative,cubicFactor]
    ring

theorem cubicFactor_continuous (w : ℂ) : Continuous (cubicFactor w) := by
  unfold cubicFactor
  fun_prop

theorem cubicDerivative_continuous (w : ℂ) : Continuous (cubicDerivative w) := by
  unfold cubicDerivative
  fun_prop

#print axioms cubicPath_factor
#print axioms cubicPath_hasDerivAt
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
