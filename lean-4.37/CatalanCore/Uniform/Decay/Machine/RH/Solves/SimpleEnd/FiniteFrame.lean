module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.PhasesAtEnd
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ExponentialGauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.AiryFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.NormalizedCore

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix
open scoped Matrix.Norms.Operator

def baseAiry (k : Fin 6) (z : ℂ) : Mat2 :=
  if k = 1 then AiryProof.lower z * !![1,0; 1,1]
  else if bandRight k then AiryProof.lower z else AiryProof.upper z

theorem baseAiry_unit (k : Fin 6) (z : ℂ) : IsUnit (baseAiry k z) := by
  unfold baseAiry
  split_ifs
  · apply (lower_unit z).mul
    apply (Matrix.isUnit_iff_isUnit_det _).mpr
    simp [Matrix.det_fin_two]
  · exact lower_unit z
  · exact AiryProof.upper_isUnit z

theorem baseAiry_differentiable (k : Fin 6) : Differentiable ℂ (baseAiry k) := by
  change Differentiable ℂ (fun z => baseAiry k z)
  by_cases hk : k = 1
  · have hd : Differentiable ℂ (fun z => AiryProof.lower z * (!![1,0; 1,1] : Mat2)) := by
      apply differentiable_pi.mpr
      intro r
      apply differentiable_pi.mpr
      intro a
      have h₀ := differentiable_pi.mp (differentiable_pi.mp AiryProof.lower_differentiable r) 0
      have h₁ := differentiable_pi.mp (differentiable_pi.mp AiryProof.lower_differentiable r) 1
      simpa only [Matrix.mul_apply, Fin.sum_univ_two, Pi.add_def] using
        (h₀.mul_const ((!![1,0; 1,1] : Mat2) 0 a)).add (h₁.mul_const ((!![1,0; 1,1] : Mat2) 1 a))
    simpa only [baseAiry, hk, ite_true] using hd
  by_cases hr : bandRight k = true
  · simpa only [baseAiry, hk, ite_false, hr, ite_true] using AiryProof.lower_differentiable
  · simpa [baseAiry, hk, hr] using AiryProof.upper_differentiable

def activeFree (k : Fin 6) (κ : ℂ) : Mat2 := if k = 1 then !![1,0; 0,κ⁻¹] else 1

def spectatorFree (k : Fin 6) (κ : ℂ) : Mat2 :=
  ![!![κ⁻¹,0; 0,1], 1, !![1,0; 0,κ⁻¹], !![1,0; 0,κ⁻¹], !![κ⁻¹,0; 0,1], !![κ⁻¹,0; 0,1]] k

theorem free_blocks_unit (k : Fin 6) {κ : ℂ} (hκ : κ ≠ 0) :
    IsUnit (activeFree k κ) ∧ IsUnit (spectatorFree k κ) := by
  constructor <;> apply (Matrix.isUnit_iff_isUnit_det _).mpr <;>
    fin_cases k <;> simp [activeFree, spectatorFree, Matrix.det_fin_two, hκ]

theorem rowDilation_unit {j : ℕ} (hj : 0 < j) : IsUnit (rowDilation j) := by
  have hs : (airyScale j : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (airyScale_pos hj).ne'
  apply (Matrix.isUnit_iff_isUnit_det _).mpr
  simp only [rowDilation, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
  exact (isUnit_iff_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hs))).mul
    (isUnit_iff_ne_zero.mpr (Complex.cpow_ne_zero_iff.mpr (Or.inl hs)))

def finiteActive (k : Fin 6) (j : ℕ) (N κ : ℂ)
    (f G A w d₀ d₁ : ℂ → ℂ) (z : ℂ) : Mat2 :=
  rowDilation j * baseAiry k ((airyScale j : ℂ)*f z) * exponentialGauge N (G z) (A z) *
    upperGauge k κ (w z) (d₀ z) (d₁ z) * activeFree k κ

def finiteSpectators (k : Fin 6) (N κ : ℂ) (H : Fin 2 → ℂ → ℂ) (z : ℂ) : Mat2 :=
  spectatorUpper κ k * expPair (N*H 0 z) (N*H 1 z) * spectatorFree k κ

theorem finiteActive_analytic (k : Fin 6) (j : ℕ) (N κ : ℂ)
    {f G A w d₀ d₁ : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hG : AnalyticAt ℂ G x) (hA : AnalyticAt ℂ A x)
    (hw : AnalyticAt ℂ w x) (h₀ : AnalyticAt ℂ d₀ x) (h₁ : AnalyticAt ℂ d₁ x) :
    AnalyticAt ℂ (finiteActive k j N κ f G A w d₀ d₁) x := by
  have hs : AnalyticAt ℂ (fun z => (airyScale j : ℂ)*f z) x := analyticAt_const.mul hf
  have hb : AnalyticAt ℂ (fun z => baseAiry k ((airyScale j : ℂ)*f z)) x :=
    ((baseAiry_differentiable k).analyticAt _).comp hs
  exact ((((analyticAt_const.mul hb).mul (exponentialGauge_analytic N hG hA)).mul
    (endpoint_gauge_analytic k κ hw h₀ h₁).1).mul analyticAt_const)

theorem finiteActive_unit (k : Fin 6) {j : ℕ} (N : ℂ) {κ : ℂ}
    {f G A w d₀ d₁ : ℂ → ℂ} {z : ℂ} (hj : 0 < j) (hκ : κ ≠ 0)
    (hw : w z ≠ 0) (h₀ : d₀ z ≠ 0) (h₁ : d₁ z ≠ 0) :
    IsUnit (finiteActive k j N κ f G A w d₀ d₁ z) := by
  exact ((((rowDilation_unit hj).mul (baseAiry_unit k _)).mul (expPair_unit _ _)).mul
    (endpoint_gauge_unit k hκ hw h₀ h₁).1).mul (free_blocks_unit k hκ).1

theorem finiteSpectators_analytic (k : Fin 6) (N κ : ℂ) {H : Fin 2 → ℂ → ℂ} {x : ℂ}
    (hH : ∀ a, AnalyticAt ℂ (H a) x) :
    AnalyticAt ℂ (finiteSpectators k N κ H) x := by
  have he : AnalyticAt ℂ (fun z => expPair (N*H 0 z) (N*H 1 z)) x :=
    twoDiagonal_analytic (analyticAt_const.mul (hH 0)).cexp (analyticAt_const.mul (hH 1)).cexp
  exact (analyticAt_const.mul he).mul analyticAt_const

theorem finiteSpectators_unit (k : Fin 6) (N : ℂ) {κ : ℂ} (H : Fin 2 → ℂ → ℂ) (z : ℂ)
    (hκ : κ ≠ 0) : IsUnit (finiteSpectators k N κ H z) :=
  (((spectator_unit k hκ).1).mul (expPair_unit _ _)).mul (free_blocks_unit k hκ).2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
