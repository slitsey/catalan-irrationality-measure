module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.PayloadData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Meaning
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Fast.Packing Polynomial

theorem payload_eval (p : Kernel.Poly) (u : ℂ) :
    (payload p).1.poly.eval u=Packed.polyValue p u := by
  simp only [payload,CoefficientData.poly,Laurent.eval,coefficientCircuit_value]
  rw [Packed.foldr_zip_complex _ _ (by simp only [Packed.offsetDigits_length])]
  simp only [Packed.polyValue,Packed.kernelPolynomial,eval₂_add,eval₂_mul,eval₂_C,
    Packed.scalarPolynomial_complex]
  have hI : GaussianInt.toComplex (⟨0,1⟩:GaussianInt)=Complex.I := by
    simp [GaussianInt.toComplex_def']
  rw [hI]

theorem payload_encloses {a h : ℚ} (p : Kernel.Poly) (f : ℝ → ℂ)
    (hf : ∀t∈Set.Icc (a : ℝ) ((a+h : ℚ):ℝ),∀u : ℂ,‖u‖=1 →
      (t : ℂ)=(a : ℂ)+(h : ℂ)/2+(h : ℂ)*(u+u⁻¹)/4 →
      ‖f t-Packed.polyValue p u‖≤(p.radius:ℝ)) :
    Ball.Encloses a h (factorPayloadBall (payload p)) f := by
  intro t ht u hu he
  change ‖f t-(payload p).1.poly.eval u‖≤((max p.radius 0:ℚ):ℝ)
  rw [payload_eval]
  exact (hf t ht u hu he).trans (Rat.cast_le.mpr (le_max_left _ _))

#print axioms payload_eval
#print axioms payload_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
