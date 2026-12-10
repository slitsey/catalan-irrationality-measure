module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteBand
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerPhase
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteExact
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem openedMatrix_differentiable (right upper : Bool) :
    Differentiable ℂ (fun z => openedMatrix right upper (AiryProof.upper z) (AiryProof.lower z)) := by
  cases right <;> cases upper <;> simp only [openedMatrix,Bool.false_eq_true,ite_true,ite_false]
  all_goals first | exact AiryProof.upper_differentiable.mul_const _ | exact AiryProof.lower_differentiable.mul_const _

def openedActive (k : Fin 6) (upper : Bool) (j : ℕ) (N κ : ℂ)
    (f G A w d₀ d₁ : ℂ → ℂ) (z : ℂ) : Mat2 :=
  rowDilation j*openedMatrix (bandRight k) upper
    (AiryProof.upper ((airyScale j : ℂ)*f z)) (AiryProof.lower ((airyScale j : ℂ)*f z))*
      exponentialGauge N (G z) (A z)*
      (if upper then upperGauge k κ (w z) (d₀ z) (d₁ z) else lowerGauge k κ (w z) (d₀ z) (d₁ z))*activeFree k κ

def openedSpectators (k : Fin 6) (upper : Bool) (N κ : ℂ) (H : Fin 2 → ℂ → ℂ) (z : ℂ) : Mat2 :=
  (if upper then spectatorUpper κ k else spectatorLower κ k)*expPair (N*H 0 z) (N*H 1 z)*spectatorFree k κ

theorem openedActive_analytic (k : Fin 6) (upper : Bool) (j : ℕ) (N κ : ℂ)
    {f G A w d₀ d₁ : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hG : AnalyticAt ℂ G x) (hA : AnalyticAt ℂ A x)
    (hw : AnalyticAt ℂ w x) (h₀ : AnalyticAt ℂ d₀ x) (h₁ : AnalyticAt ℂ d₁ x) :
    AnalyticAt ℂ (openedActive k upper j N κ f G A w d₀ d₁) x := by
  have hs : AnalyticAt ℂ (fun z => (airyScale j : ℂ)*f z) x := analyticAt_const.mul hf
  have hb := ((openedMatrix_differentiable (bandRight k) upper).analyticAt _).comp hs
  have hU : AnalyticAt ℂ (fun z => if upper then upperGauge k κ (w z) (d₀ z) (d₁ z)
      else lowerGauge k κ (w z) (d₀ z) (d₁ z)) x := by
    cases upper
    · exact (endpoint_gauge_analytic k κ hw h₀ h₁).2
    · exact (endpoint_gauge_analytic k κ hw h₀ h₁).1
  exact ((((analyticAt_const.mul hb).mul (exponentialGauge_analytic N hG hA)).mul hU).mul analyticAt_const)

theorem openedSpectators_analytic (k : Fin 6) (upper : Bool) (N κ : ℂ) {H : Fin 2 → ℂ → ℂ} {x : ℂ}
    (hH : ∀ a, AnalyticAt ℂ (H a) x) :
    AnalyticAt ℂ (openedSpectators k upper N κ H) x := by
  have he : AnalyticAt ℂ (fun z => expPair (N*H 0 z) (N*H 1 z)) x :=
    twoDiagonal_analytic (analyticAt_const.mul (hH 0)).cexp (analyticAt_const.mul (hH 1)).cexp
  exact (analyticAt_const.mul he).mul analyticAt_const

def finiteOpenedLower {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  place (sheetPlacement k)
    (openedActive k false j (P.n0*j : ℝ) (gapPhase C j) E.f
      (reflectedScalar E.G) (reflectedScalar E.A)
      (fun w => physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t w k)
      (endpointD k P o 0) (endpointD k P o 1) z)
    (openedSpectators k false (P.n0*j : ℝ) (gapPhase C j) (fun a => reflectedScalar (E.H a)) z)

theorem EndDisc.finiteOpenedLower_analytic {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {t : ℂ} (ht : t ≠ 0)
    (o : Offset P) {z : ℂ} (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) :
    AnalyticAt ℂ (finiteOpenedLower E j t o) z := by
  have hp := B.phases z hz
  obtain ⟨hA,hG,hH⟩ := B.reflected_phases_analytic hz
  have hs := B.scalars z hz
  exact place_analytic (sheetPlacement k)
    (openedActive_analytic k false j _ _ hp.f_analytic hG hA
      (hs.actual_weight o _ ht).1 (hs.offset_weight o 0).1 (hs.offset_weight o 1).1)
    (openedSpectators_analytic k false _ _ hH)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
