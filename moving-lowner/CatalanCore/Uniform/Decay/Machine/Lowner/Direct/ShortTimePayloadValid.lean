module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortPayloadValid
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Short
open Lowner.Numbers.Enclosures.Sheet

private theorem radius_nonneg (p : Polynomial) (bits : ℕ) (r : ℚ) :
    0≤(p.payload bits r).2 := add_nonneg (le_max_right _ _) (error_nonneg _ _)

theorem diskPayload_valid (bits : ℕ) (p : Disk) :
    (packedFactor (diskPayload bits p)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [diskPayload,constant,Polynomial.payload]
  · intro i hi
    simp only [diskPayload,constant,Polynomial.payload,List.length_map,List.length_cons,List.length_nil] at hi
    have hz : i=0 := by omega
    subst i
    rfl
  · exact radius_nonneg _ _ _

theorem beta4_payload_valid (bits : ℕ) (a h : ℚ) (r : ℚ) :
    (packedFactor ((beta4 a h).payload bits r)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [beta4,Polynomial.payload]
  · intro i hi
    simp only [beta4,Polynomial.payload,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

theorem tip4_payload_valid (bits : ℕ) (a h : ℚ) (r : ℚ) :
    (packedFactor ((tip4 a h).payload bits r)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [tip4,Polynomial.payload]
  · intro i hi
    simp only [tip4,Polynomial.payload,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

theorem endpoint4_payload_valid (bits : ℕ) (a h : ℚ) (r : ℚ) :
    (packedFactor ((endpoint4 a h).payload bits r)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [endpoint4,Polynomial.payload]
  · intro i hi
    simp only [endpoint4,Polynomial.payload,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

#print axioms diskPayload_valid
#print axioms beta4_payload_valid
#print axioms tip4_payload_valid
#print axioms endpoint4_payload_valid
end CatalanCore.Uniform.Decay.Machine.Direct.Short
