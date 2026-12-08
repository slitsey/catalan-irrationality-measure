module
public import CatalanCore.Uniform.Content.Generic.UR.TranslatedAffineTemplateUniform
public import CatalanCore.Uniform.Content.Generic.UR.LownerJointMomentsKernel
import all CatalanCore.Uniform.Content.Generic.UR.LownerJointMoments
@[expose] public section
set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false
namespace CatalanCore.Uniform.Content.Generic.UR
open HOL Matrix

private theorem au_scaled_ker {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (a : ℚ) (ha : a≠0) : B.mulVecLin.ker=(a • B).mulVecLin.ker := by
  ext x
  change B *ᵥ x=0 ↔ (a • B) *ᵥ x=0
  rw [Matrix.smul_mulVec]
  simp only [smul_eq_zero,or_iff_right ha]

private noncomputable def au_scaled_basis {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (a : ℚ) (ha : a≠0) (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) :
    (Fin d → ℚ) ≃ₗ[ℚ] (a • B).mulVecLin.ker :=
  e.trans ((LinearEquiv.smulOfNeZero ℚ B.mulVecLin.ker a⁻¹ (inv_ne_zero ha)).trans
    (LinearEquiv.ofEq _ _ (au_scaled_ker B a ha)))

private theorem au_scaled_moments {r c d : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (load : Fin c → ℚ × ℚ) (a : ℚ) (ha : a≠0)
    (e : (Fin d → ℚ) ≃ₗ[ℚ] B.mulVecLin.ker) :
    lownerJointKernelMoments (a • B) (fun j => (a*(load j).1,a*(load j).2))
      (au_scaled_basis B a ha e)=lownerJointKernelMoments B load e := by
  have hv (x : Fin d → ℚ) : (au_scaled_basis B a ha e x).val=a⁻¹ • (e x).val := rfl
  unfold lownerJointKernelMoments
  congr 1
  funext i
  dsimp only
  rw [hv]
  apply Prod.ext <;> simp only [dotProduct,Pi.smul_apply,smul_eq_mul]
  · apply Finset.sum_congr rfl
    intro j hj
    field_simp [ha]
    <;> ring
  · apply Finset.sum_congr rfl
    intro j hj
    field_simp [ha]
    <;> ring

private theorem au_meaning_scale {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (R : Fin r → ℚ × ℚ) (C : Fin c → ℚ × ℚ)
    (mom : List (ℚ × ℚ) × List (ℚ × ℚ))
    (hm : LownerJointKernelMeaning B R C mom) (a : ℚ) (ha : a≠0) :
    LownerJointKernelMeaning (a • B)
      (fun i => (a*(R i).1,a*(R i).2)) (fun j => (a*(C j).1,a*(C j).2)) mom := by
  obtain ⟨dc,dr,ec,er,he⟩ := hm
  refine ⟨dc,dr,au_scaled_basis B a ha ec,au_scaled_basis B.transpose a ha er,?_⟩
  exact he.trans (congrArg₂ Prod.mk (au_scaled_moments B C a ha ec).symm
    (au_scaled_moments B.transpose R a ha er).symm)

private theorem au_frame_scale {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (R : Fin r → ℚ × ℚ) (C : Fin c → ℚ × ℚ) (a : ℚ) :
    (lownerJointFrameOfMatrix B R C).mapValues (a * ·)=
      lownerJointFrameOfMatrix (a • B)
        (fun i => (a*(R i).1,a*(R i).2)) (fun j => (a*(C j).1,a*(C j).2)) := by
  simp only [lownerJointFrameOfMatrix,LownerJointFrame.mapValues,LownerJointRow.mapValues,
    pairMap,List.map_ofFn,Matrix.smul_apply,smul_eq_mul,Function.comp_def]
  rfl

private theorem au_frame_scale_cancel (F : LownerJointFrame ℚ) (a : ℚ) (ha : a≠0) :
    (F.mapValues (a * ·)).mapValues (a⁻¹ * ·)=F := by
  cases F
  simp [LownerJointFrame.mapValues,LownerJointRow.mapValues,pairMap,List.map_map,
    Function.comp_def,mul_assoc,ha]

private theorem au_kernel_of_scaled_frame {r c : ℕ} (B : Matrix (Fin r) (Fin c) ℚ)
    (R : Fin r → ℚ × ℚ) (C : Fin c → ℚ × ℚ) (F : LownerJointFrame ℚ)
    (a : ℚ) (ha : a≠0)
    (heq : lownerJointFrameOfMatrix B R C=F.mapValues (a * ·)) :
    LownerJointKernelMeaning B R C (lownerJointMoments F) := by
  let B0 := a⁻¹ • B
  let R0 := fun i => (a⁻¹*(R i).1,a⁻¹*(R i).2)
  let C0 := fun j => (a⁻¹*(C j).1,a⁻¹*(C j).2)
  have h := congrArg (fun f : LownerJointFrame ℚ => f.mapValues (a⁻¹ * ·)) heq
  rw [au_frame_scale,au_frame_scale_cancel F a ha] at h
  have hF : lownerJointFrameOfMatrix B0 R0 C0=F := h
  have hm := lownerJointMoments_kernel B0 R0 C0
  rw [hF] at hm
  have hs := au_meaning_scale B0 R0 C0 (lownerJointMoments F) hm a ha
  simpa [B0,R0,C0,smul_smul,mul_assoc,ha] using hs

#print axioms au_kernel_of_scaled_frame
end CatalanCore.Uniform.Content.Generic.UR
