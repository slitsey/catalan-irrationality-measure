module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FactorPayload
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PackedV
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
/-- Direct digit readout; no polynomial circuit evaluation or rounding. -/
def payload (p : Kernel.Poly) : CoefficientData×ℚ :=
  (⟨p.pole,p.bits,(offsetDigits p.width p.count p.packed.1).zip
    (offsetDigits p.width p.count p.packed.2)⟩,p.radius)
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
