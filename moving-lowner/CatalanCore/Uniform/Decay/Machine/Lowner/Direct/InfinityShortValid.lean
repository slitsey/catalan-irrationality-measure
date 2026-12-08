module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortTimePayloadValid
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner.Numbers.Enclosures.Sheet
namespace Short
private theorem radius_nonneg (p : Polynomial) (bits : ℕ) (r : ℚ) :
    0≤(p.payload bits r).2 := add_nonneg (le_max_right _ _) (error_nonneg _ _)

theorem affineBeta2_valid (bits : ℕ) (a h : ℚ) (c0 c1 : Disk) :
    (packedFactor (affinePayload bits (beta2 a h) c0 c1)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [affinePayload,Polynomial.payload,Polynomial.affine,affineCoefficients,beta2]
  · intro i hi
    simp only [affinePayload,Polynomial.payload,Polynomial.affine,affineCoefficients,beta2,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

theorem affineDen2_valid (bits : ℕ) (a h : ℚ) (c0 c1 : Disk) :
    (packedFactor (affinePayload bits (den2 a h) c0 c1)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [affinePayload,Polynomial.payload,Polynomial.affine,affineCoefficients,den2,beta2]
  · intro i hi
    simp only [affinePayload,Polynomial.payload,den2,Polynomial.affine,affineCoefficients,beta2,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

theorem den2_payload_valid (bits : ℕ) (a h : ℚ) :
    (packedFactor ((den2 a h).payload bits 0)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [Polynomial.payload,den2,Polynomial.affine,affineCoefficients,beta2]
  · intro i hi
    simp only [Polynomial.payload,den2,Polynomial.affine,affineCoefficients,beta2,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

theorem affineTime_valid (bits : ℕ) (a h : ℚ) (c0 c1 : Disk) :
    (packedFactor (affinePayload bits (time a h) c0 c1)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [affinePayload,Polynomial.payload,Polynomial.affine,affineCoefficients,time]
  · intro i hi
    simp only [affinePayload,Polynomial.payload,Polynomial.affine,affineCoefficients,time,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _

theorem tip2_payload_valid (bits : ℕ) (a h : ℚ) :
    (packedFactor ((tip2 a h).payload bits 0)).valid=true := by
  apply KernelPoint.packedFactor_valid
  · simp [Polynomial.payload,tip2]
  · intro i hi
    simp only [Polynomial.payload,tip2,List.length_map,List.length_cons,List.length_nil] at hi
    interval_cases i <;> rfl
  · exact radius_nonneg _ _ _
end Short
namespace InfinityDiskInput

theorem numPayload_valid (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) :
    (packedFactor (p.numPayload bits a h)).valid=true := Short.affineDen2_valid _ _ _ _ _
theorem denPayload_valid (bits : ℕ) (a h : ℚ) :
    (packedFactor (denPayload bits a h)).valid=true := Short.den2_payload_valid _ _ _
theorem affineFactor_valid (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) (r : Disk) :
    (packedFactor (p.affineFactor bits a h r)).valid=true := Short.affineDen2_valid _ _ _ _ _
theorem linearPayload_valid (bits : ℕ) (a h c0 c1 : ℚ) :
    (packedFactor (linearPayload bits a h c0 c1)).valid=true := Short.affineTime_valid _ _ _ _ _

theorem shortDenominatorFactors_valid (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) :
    (p.shortDenominatorFactors bits a h).all (fun q=>(packedFactor q).valid)=true := by
  simp [shortDenominatorFactors,Short.diskPayload_valid,affineFactor_valid,List.all_eq_true]
theorem shortRadicandFactors_valid (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) :
    (p.shortRadicandFactors bits a h).all (fun q=>(packedFactor q).valid)=true := by
  simp [shortRadicandFactors,Short.diskPayload_valid,Short.tip2_payload_valid,affineFactor_valid,List.all_eq_true]
end InfinityDiskInput

#print axioms InfinityDiskInput.numPayload_valid
#print axioms InfinityDiskInput.denPayload_valid
#print axioms InfinityDiskInput.shortRadicandFactors_valid
end CatalanCore.Uniform.Decay.Machine.Direct
