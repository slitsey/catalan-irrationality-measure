module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Placement
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Weights.AnalyticFactors

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def endpointD (k : Fin 6) (P : Parameters) (o : Offset P) (a : Fin 2) (z : ℂ) : ℂ :=
  if k = 1 then intervalOffsetRow P o 2 a z else 1

theorem twoDiagonal_analytic {a b : ℂ → ℂ} {x : ℂ}
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x) :
    AnalyticAt ℂ (fun z => (!![a z,0; 0,b z] : Mat2)) x := by
  have he : (fun z => (!![a z,0; 0,b z] : Mat2)) = fun z =>
      a z • (Matrix.single 0 0 1 : Mat2) + b z • (Matrix.single 1 1 1 : Mat2) := by
    funext z
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  rw [he]
  exact (ha.smul analyticAt_const).add (hb.smul analyticAt_const)

theorem endpoint_gauge_analytic (k : Fin 6) (κ : ℂ) {w d₀ d₁ : ℂ → ℂ} {x : ℂ}
    (hw : AnalyticAt ℂ w x) (h₀ : AnalyticAt ℂ d₀ x) (h₁ : AnalyticAt ℂ d₁ x) :
    AnalyticAt ℂ (fun z => upperGauge k κ (w z) (d₀ z) (d₁ z)) x ∧
      AnalyticAt ℂ (fun z => lowerGauge k κ (w z) (d₀ z) (d₁ z)) x := by
  fin_cases k <;> constructor <;>
    dsimp [upperGauge, lowerGauge, upperCoefficients, lowerCoefficients] <;>
    apply twoDiagonal_analytic
  all_goals first | exact analyticAt_const | exact hw | exact hw.neg |
    exact analyticAt_const.mul hw | exact analyticAt_const.mul h₀ | exact analyticAt_const.mul h₁

theorem physicalBandWeight_germ {P : Parameters} (C : Curve P) (o : Offset P)
    (parity : Fin 2) {t : ℂ} (ht : t ≠ 0) (k : Fin 6) :
    AnalyticAt ℂ (fun z => physicalBandWeight P o parity t z k) (endpointCentre C k : ℂ) ∧
      physicalBandWeight P o parity t (endpointCentre C k) k ≠ 0 := by
  obtain ⟨hem, he0, he1⟩ := endpointCentre_regular C k
  have hx0 : (endpointCentre C k : ℂ) ≠ 0 := by exact_mod_cast he0
  have hx1 : (endpointCentre C k : ℂ) ≠ 1 := by exact_mod_cast he1
  have hxm : (endpointCentre C k : ℂ) ≠ -1 := by exact_mod_cast hem
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  fin_cases k <;> dsimp [endpointCentre, physicalBandWeight]
  · exact (Weights.rowBand_analytic_ne P o parity t ht C.uL (Or.inl h0) hx0 hx1 hxm).1
  · exact ⟨analyticAt_const, one_ne_zero⟩
  · exact Weights.offsetColumn_analytic_ne P o hx0 hx1
  · exact Weights.offsetColumn_analytic_ne P o hx0 hx1
  · exact (Weights.rowBand_analytic_ne P o parity t ht C.m₁ (Or.inr h6) hx0 hx1 hxm).2
  · exact (Weights.rowBand_analytic_ne P o parity t ht C.m₂ (Or.inr (lt_trans h6 h7)) hx0 hx1 hxm).2

theorem endpointD_germ {P : Parameters} (C : Curve P) (o : Offset P) (a : Fin 2) (k : Fin 6) :
    AnalyticAt ℂ (endpointD k P o a) (endpointCentre C k : ℂ) ∧
      endpointD k P o a (endpointCentre C k) ≠ 0 := by
  by_cases hk : k = 1
  · subst k
    obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
    have hx0 : (C.cb : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt h2)
    have hx1 : (C.cb : ℂ) ≠ 1 := by exact_mod_cast (by linarith : C.cb ≠ 1)
    change AnalyticAt ℂ (intervalOffsetRow P o 2 a) (C.cb : ℂ) ∧
      intervalOffsetRow P o 2 a C.cb ≠ 0
    exact Weights.intervalOffsetRow_two_analytic_ne P o a C.cb h1 (by linarith) hx0 hx1
  · change AnalyticAt ℂ (fun z => endpointD k P o a z) _ ∧ _
    simp only [endpointD, hk, ite_false]
    exact ⟨analyticAt_const, one_ne_zero⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
