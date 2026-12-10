module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.ActiveNodeIdentification
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.NodeFactorTransfer
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open Set
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve

theorem active_node_input_bound (oldInput newInput : Kernel.Poly)
    (hold : oldInput.valid=true) (hnew : newInput.valid=true)
    (holdBits : oldInput.bits=0) (hnewBits : newInput.bits=0)
    (hcheck : activeNodeLabelCheck unitScale 200 10 (-16,-11) 25 oldInput newInput=true) :
    ‖(-8/5-(11/10 : ℂ)*Complex.I)*inputFunction newInput (1/2)-
      (5/2 : ℂ)*inputFunction oldInput (1/2)‖≤1/200 := by
  have hh := activeNodeLabel_sound unitScale 200 10 (-16,-11) 25 oldInput newInput
    unitScale_pos (by decide) (by decide) hcheck
  rw [←inputFunction_half_point oldInput hold holdBits,
    ←inputFunction_half_point newInput hnew hnewBits] at hh
  convert hh using 1 <;> congr 1 <;> norm_num [KernelPoint.complexPair] <;> ring <;> simp

theorem active_quadratic_node_label (f : ℂ → ℂ) (u : ℝ → ℂ) (w d : ℂ)
    (hf : HasDerivAt f d w) (hu : ContinuousAt u (1/2))
    (he : ∀ s ∈ Ioo (0 : ℝ) 1,f (cubicPath w s)=f w+((s-1/2 : ℝ) : ℂ)*u s)
    (oldInput newInput : Kernel.Poly)
    (hold : oldInput.valid=true) (hnew : newInput.valid=true)
    (holdBits : oldInput.bits=0) (hnewBits : newInput.bits=0)
    (hclose : ‖u (1/2)-inputFunction oldInput (1/2)‖≤1/1000)
    (hcheck : activeNodeLabelCheck unitScale 200 10 (-16,-11) 25 oldInput newInput=true) :
    ‖nodeSheetQuotient f (-2) (1/2) w (1/2)-inputFunction newInput (1/2)‖<1/100 := by
  have htransfer := cubic_factor_to_quadratic f u (-2) (1/2) w d hf hu he
  have hF : 1≤‖(-8/5-(11/10 : ℂ)*Complex.I)‖ := by
    have hh := Complex.abs_re_le_norm (-8/5-(11/10 : ℂ)*Complex.I)
    norm_num at hh
    linarith
  apply active_node_label_bound _ (5/2 : ℂ) _ _ _ _ hF (by norm_num) _ hclose
    (active_node_input_bound oldInput newInput hold hnew holdBits hnewBits hcheck)
  convert htransfer using 1 <;> norm_num

#print axioms active_quadratic_node_label
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
