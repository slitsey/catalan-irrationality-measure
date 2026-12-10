module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.NormalizedCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

def modelCore (z : ℂ) : Mat2 := quarterGauge z * AiryProof.normalization

def bandSwap (right : Bool) : Mat2 :=
  if right then !![0, -1; 1, 0] else !![0, 1; -1, 0]

def quarterTurn (right : Bool) : Mat2 :=
  if right then !![I, 0; 0, -I] else !![-I, 0; 0, I]

theorem quarterTurn_connection (right : Bool) :
    quarterTurn right * AiryProof.normalization = AiryProof.normalization * bandSwap right := by
  cases right <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [quarterTurn, bandSwap, AiryProof.normalization, Matrix.mul_apply, Fin.sum_univ_two]
  all_goals ring_nf <;> simp [Complex.I_sq]

theorem quarterGauge_unit {z : ℂ} (hz : z ≠ 0) : IsUnit (quarterGauge z) := by
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp only [quarterGauge, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  exact (isUnit_iff_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hz))).mul
    (isUnit_iff_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hz)))

theorem modelCore_unit {z : ℂ} (hz : z ≠ 0) : IsUnit (modelCore z) :=
  (quarterGauge_unit hz).mul AiryProof.normalization_isUnit

theorem quarterGauge_analytic {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hslit : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z => quarterGauge (f z)) x := by
  have he : (fun z => quarterGauge (f z)) = fun z =>
      (f z ^ (-1/4 : ℂ)) • (Matrix.single 0 0 1 : Mat2) +
        (f z ^ (1/4 : ℂ)) • (Matrix.single 1 1 1 : Mat2) := by
    funext z
    ext a b
    fin_cases a <;> fin_cases b <;> simp [quarterGauge, Matrix.single_apply]
  rw [he]
  exact ((hf.cpow analyticAt_const hslit).smul analyticAt_const).add
    ((hf.cpow analyticAt_const hslit).smul analyticAt_const)

theorem modelCore_analytic {f : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hslit : f x ∈ Complex.slitPlane) :
    AnalyticAt ℂ (fun z => modelCore (f z)) x :=
  (quarterGauge_analytic hf hslit).mul analyticAt_const

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
