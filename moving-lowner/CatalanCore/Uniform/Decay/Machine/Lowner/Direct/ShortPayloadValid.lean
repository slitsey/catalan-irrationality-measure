module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.PackedFactorEnclose
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box Lowner.Numbers.Enclosures.Sheet
set_option maxHeartbeats 800000

private theorem short_radius_nonneg (p : Short.Polynomial) (bits : ℕ) (r : ℚ) :
    0≤(p.payload bits r).2 := add_nonneg (le_max_right _ _) (Short.error_nonneg _ _)

theorem finiteAffinePayload_valid (p : FiniteDiskInput) (bits : ℕ) (a h : ℚ) (r : Disk) :
    (packedFactor (p.affineFactor bits a h r)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [FiniteDiskInput.affineFactor,Short.affinePayload,Short.Polynomial.payload,
      Short.Polynomial.affine,Short.affineCoefficients,Short.beta4]
  · intro i hi
    simp only [FiniteDiskInput.affineFactor,Short.affinePayload,Short.Polynomial.payload,
      Short.Polynomial.affine,Short.affineCoefficients,Short.beta4,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact short_radius_nonneg _ _ _

theorem finitePathPayload_valid (bits : ℕ) (g : GeometryFormat) (q : SolveAux.Scalar g.unknownCount)
    (lo hi : Fin g.unknownCount→ℚ) (a h : ℚ) :
    (packedFactor (KernelCache.finitePathPayload bits g q lo hi a h)).valid=true :=
  finiteAffinePayload_valid _ _ _ _ _

#print axioms finiteAffinePayload_valid
#print axioms finitePathPayload_valid
end CatalanCore.Uniform.Decay.Machine.Direct

