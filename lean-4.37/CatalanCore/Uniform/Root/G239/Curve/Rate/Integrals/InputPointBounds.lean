module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.InputPointMeaning
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.Direct
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239

theorem pointPair_norm_le (p : ℤ×ℤ) : ‖KernelPoint.complexPair p‖≤(pointPairMass p : ℝ) := by
  have hh := Complex.norm_le_abs_re_add_abs_im (KernelPoint.complexPair p)
  simpa [KernelPoint.complexPair,pointPairMass,Nat.cast_natAbs,Int.cast_abs] using hh

theorem pointPair_mul (p q : ℤ×ℤ) :
    KernelPoint.complexPair (Kernel.cmul p q)=KernelPoint.complexPair p*KernelPoint.complexPair q := by
  apply Complex.ext <;> simp [KernelPoint.complexPair,Kernel.cmul,Complex.mul_re,Complex.mul_im] <;> ring

theorem pointPair_sub (p q : ℤ×ℤ) :
    KernelPoint.complexPair (pointPairSub p q)=KernelPoint.complexPair p-KernelPoint.complexPair q := by
  simp [KernelPoint.complexPair,pointPairSub]
  ring

theorem pointPair_scale (k : ℤ) (p : ℤ×ℤ) :
    KernelPoint.complexPair (pointPairScale k p)=(k : ℂ)*KernelPoint.complexPair p := by
  simp [KernelPoint.complexPair,pointPairScale]
  ring

theorem activeNodeLabel_sound (S εden factorDen : ℕ) (factor : ℤ×ℤ) (newFactor : ℤ)
    (oldInput newInput : Kernel.Poly) (hS : 0<S) (hε : 0<εden) (hF : 0<factorDen)
    (hcheck : activeNodeLabelCheck S εden factorDen factor newFactor oldInput newInput=true) :
    ‖(KernelPoint.complexPair factor/(factorDen : ℂ))*
        (KernelPoint.complexPair (inputPointInteger newInput)/(2*(S : ℂ)))-
      ((newFactor : ℂ)/(factorDen : ℂ))*
        (KernelPoint.complexPair (inputPointInteger oldInput)/(2*(S : ℂ)))‖≤1/(εden : ℝ) := by
  let delta := pointPairSub (Kernel.cmul factor (inputPointInteger newInput))
    (pointPairScale newFactor (inputPointInteger oldInput))
  have hmass : (εden : ℝ)*(pointPairMass delta : ℝ)≤2*(factorDen : ℝ)*(S : ℝ) := by
    have hc : εden*pointPairMass delta≤2*factorDen*S := by
      simpa only [activeNodeLabelCheck,decide_eq_true_eq,delta] using hcheck
    exact_mod_cast hc
  have he : (KernelPoint.complexPair factor/(factorDen : ℂ))*
        (KernelPoint.complexPair (inputPointInteger newInput)/(2*(S : ℂ)))-
      ((newFactor : ℂ)/(factorDen : ℂ))*
        (KernelPoint.complexPair (inputPointInteger oldInput)/(2*(S : ℂ))) =
      KernelPoint.complexPair delta/((2*factorDen*S : ℕ) : ℂ) := by
    dsimp [delta]
    rw [pointPair_sub,pointPair_mul,pointPair_scale]
    push_cast
    ring
  rw [he,norm_div,Complex.norm_natCast]
  have hSr : 0<(S : ℝ) := by exact_mod_cast hS
  have hFr : 0<(factorDen : ℝ) := by exact_mod_cast hF
  have hεr : 0<(εden : ℝ) := by exact_mod_cast hε
  calc
    _ ≤ (pointPairMass delta : ℝ)/((2*factorDen*S : ℕ) : ℝ) :=
      div_le_div_of_nonneg_right (pointPair_norm_le delta) (by positivity)
    _ ≤ _ := by
      push_cast
      apply (div_le_div_iff₀ (by positivity) hεr).2
      nlinarith

#print axioms activeNodeLabel_sound
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
