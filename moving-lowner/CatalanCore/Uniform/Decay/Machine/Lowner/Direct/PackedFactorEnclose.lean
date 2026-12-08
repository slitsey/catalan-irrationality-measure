module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.PackedInputs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Meaning
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint

theorem packedFactor_polyValue (p : CoefficientData×ℚ) (hv : (packedFactor p).valid=true) (u : ℂ) :
    Packed.polyValue (packedFactor p) u=(factorPayloadBall p).eval u := by
  rw [←packedFactor_meaning]
  unfold meaning Packed.polyValue
  rw [Packed.loadPolynomial_valid _ hv]

theorem packedFactor_encloses {a h : ℚ} (p : CoefficientData×ℚ) (f : ℝ→ℂ)
    (hv : (packedFactor p).valid=true) (hr : 0≤p.2)
    (hf : Ball.Encloses a h (factorPayloadBall p) f) :
    ∀t∈Set.Icc (a:ℝ) ((a+h:ℚ):ℝ),∀u:ℂ,‖u‖=1 →
      (t:ℂ)=(a:ℂ)+(h:ℂ)/2+(h:ℂ)*(u+u⁻¹)/4 →
      ‖f t-Packed.polyValue (packedFactor p) u‖≤((packedFactor p).radius:ℝ) := by
  intro t ht u hu he
  rw [packedFactor_polyValue p hv u]
  have hh := hf t ht u hu he
  simpa only [Ball.Contains,factorPayloadBall,max_eq_left hr,packedFactor] using hh

#print axioms packedFactor_polyValue
#print axioms packedFactor_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelPoint

