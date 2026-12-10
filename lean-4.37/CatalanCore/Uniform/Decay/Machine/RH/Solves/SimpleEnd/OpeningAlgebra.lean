module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

def lowerShear (c : ℂ) : Mat2 := !![1,0;c,1]
def airyLens (right : Bool) : Mat2 := lowerShear (if right then 1 else -1)

theorem lowerShear_mul (c d : ℂ) : lowerShear c*lowerShear d = lowerShear (c+d) := by
  ext r a
  fin_cases r <;> fin_cases a <;> simp [lowerShear,Matrix.mul_apply,Fin.sum_univ_two]

theorem lowerShear_zero : lowerShear 0 = 1 := by
  ext r a
  fin_cases r <;> fin_cases a <;> simp [lowerShear,Matrix.one_apply]

theorem exponential_opening (right : Bool) (φ a b : ℂ) (hb : b ≠ 0) :
    expPair φ (-φ)*!![a,0;0,b]*
      lowerShear ((if right then 1 else -1)*Complex.exp (2*φ)*a/b) =
      airyLens right*expPair φ (-φ)*!![a,0;0,b] := by
  have he : Complex.exp (-φ)*Complex.exp (2*φ) = Complex.exp φ := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have he' : Complex.exp (φ*2) = Complex.exp (2*φ) := congrArg Complex.exp (mul_comm φ 2)
  cases right <;> ext r c <;> fin_cases r <;> fin_cases c <;>
    simp [expPair,lowerShear,airyLens,Matrix.mul_apply,Fin.sum_univ_two]
  all_goals field_simp [hb]
  all_goals try rw [he']
  all_goals first | linear_combination a*he | linear_combination -a*he

set_option maxHeartbeats 1000000 in
theorem placed_active_opening (k : Fin 6) (c : ℂ) :
    place (sheetPlacement k) (lowerShear c) 1 = 1+Matrix.single (activeFirst k) (activeSecond k) c := by
  ext r a
  change Matrix.fromBlocks _ 0 0 _ (sheetPlacement k r) (sheetPlacement k a) = _
  fin_cases k <;> fin_cases r <;> fin_cases a <;>
    norm_num [sheetPlacement,activeFirst,activeSecond,lowerShear,Matrix.fromBlocks,Matrix.one_apply,
      Matrix.single_apply,finSumFinEquiv,Fin.addCases,Equiv.swap_apply_def]

theorem baseAiry_plain (k : Fin 6) (z : ℂ) :
    baseAiry k z = sectorAiry (if k = 1 then 3 else upperSector k false) z := by
  by_cases hk : k = 1
  · subst k; rfl
  · cases hr : bandRight k <;> simp [baseAiry,hk,upperSector,hr,sectorAiry]

theorem baseAiry_opened (k : Fin 6) (z : ℂ) :
    baseAiry k z*airyLens (if k = 1 then false else bandRight k) =
      sectorAiry (if k = 1 then 1 else upperSector k true) z := by
  by_cases hk : k = 1
  · subst k
    change (AiryProof.lower z*lowerShear 1)*lowerShear (-1) = AiryProof.lower z
    rw [Matrix.mul_assoc,lowerShear_mul]
    norm_num [lowerShear_zero]
  · cases hr : bandRight k <;> simp [baseAiry,hk,upperSector,hr,sectorAiry,airyLens,lowerShear]

theorem upper_opening_factor (k : Fin 6) (T : Mat2) (f φ κ w d₀ d₁ : ℂ)
    (hb : (upperCoefficients κ w d₀ d₁ k).2 ≠ 0) :
    T*baseAiry k f*expPair φ (-φ)*upperGauge k κ w d₀ d₁*
      lowerShear ((if (if k = 1 then false else bandRight k) then 1 else -1)*Complex.exp (2*φ)*
        (upperCoefficients κ w d₀ d₁ k).1/(upperCoefficients κ w d₀ d₁ k).2) =
      T*sectorAiry (if k = 1 then 1 else upperSector k true) f*expPair φ (-φ)*upperGauge k κ w d₀ d₁ := by
  have he := exponential_opening (if k = 1 then false else bandRight k) φ
    (upperCoefficients κ w d₀ d₁ k).1 (upperCoefficients κ w d₀ d₁ k).2 hb
  change expPair φ (-φ)*upperGauge k κ w d₀ d₁*
    lowerShear ((if (if k = 1 then false else bandRight k) then 1 else -1)*Complex.exp (2*φ)*
      (upperCoefficients κ w d₀ d₁ k).1/(upperCoefficients κ w d₀ d₁ k).2) =
    airyLens (if k = 1 then false else bandRight k)*expPair φ (-φ)*upperGauge k κ w d₀ d₁ at he
  have hh := congrArg (fun M : Mat2 => T*baseAiry k f*M) he
  calc
    _ = T*(baseAiry k f*airyLens (if k = 1 then false else bandRight k))*expPair φ (-φ)*upperGauge k κ w d₀ d₁ := by
      simpa only [Matrix.mul_assoc] using hh
    _ = _ := by rw [baseAiry_opened]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
