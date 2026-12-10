module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeAnalytic

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

def expPair (a b : ℂ) : Mat2 := !![exp a,0; 0,exp b]

def exponentialGauge (N G A : ℂ) : Mat2 :=
  expPair (N/2*(G-A)) (N/2*(G+A))

theorem expPair_unit (a b : ℂ) : IsUnit (expPair a b) :=
  diagonal_unit (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)

theorem expPair_mul (a b c d : ℂ) : expPair a b * expPair c d = expPair (a+c) (b+d) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [expPair, Matrix.mul_apply, Fin.sum_univ_two, Complex.exp_add]

theorem exponentialGauge_analytic (N : ℂ) {G A : ℂ → ℂ} {x : ℂ}
    (hG : AnalyticAt ℂ G x) (hA : AnalyticAt ℂ A x) :
    AnalyticAt ℂ (fun z => exponentialGauge N (G z) (A z)) x := by
  exact twoDiagonal_analytic ((analyticAt_const.mul (hG.sub hA)).cexp)
    ((analyticAt_const.mul (hG.add hA)).cexp)

theorem expPair_diagonal_commute (a b c d : ℂ) :
    expPair a b * !![c,0; 0,d] = !![c,0; 0,d] * expPair a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [expPair, Matrix.mul_apply, Fin.sum_univ_two, mul_comm]

theorem exponentialGauge_split (N g₀ g₁ A φ : ℂ) (hφ : φ = N/2*(g₁-g₀-A)) :
    exponentialGauge N (g₀+g₁) A = expPair φ (-φ) * expPair (N*g₀) (N*g₁) := by
  unfold exponentialGauge
  rw [expPair_mul]
  congr 1 <;> rw [hφ] <;> ring

theorem exponentialGauge_match (B : Mat2) (N g₀ g₁ A φ c d : ℂ)
    (hφ : φ = N/2*(g₁-g₀-A)) :
    B * exponentialGauge N (g₀+g₁) A * !![c,0; 0,d] * (expPair (N*g₀) (N*g₁))⁻¹ =
      B * expPair φ (-φ) * !![c,0; 0,d] := by
  rw [exponentialGauge_split N g₀ g₁ A φ hφ]
  have hi := Matrix.mul_nonsing_inv (expPair (N*g₀) (N*g₁))
    ((Matrix.isUnit_iff_isUnit_det _).mp (expPair_unit _ _))
  calc
    _ = B * expPair φ (-φ) * (expPair (N*g₀) (N*g₁) * !![c,0; 0,d]) *
        (expPair (N*g₀) (N*g₁))⁻¹ := by noncomm_ring
    _ = B * expPair φ (-φ) * (!![c,0; 0,d] * expPair (N*g₀) (N*g₁)) *
        (expPair (N*g₀) (N*g₁))⁻¹ := by rw [expPair_diagonal_commute]
    _ = B * expPair φ (-φ) * !![c,0; 0,d] *
        (expPair (N*g₀) (N*g₁) * (expPair (N*g₀) (N*g₁))⁻¹) := by noncomm_ring
    _ = _ := by rw [hi, Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
