module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.GaugeAnalytic

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

theorem twoDiagonal_continuousOn {α : Type*} [TopologicalSpace α] {S : Set α}
    {a b : α → ℂ} (ha : ContinuousOn a S) (hb : ContinuousOn b S) :
    ContinuousOn (fun z => (!![a z,0;0,b z] : Mat2)) S := by
  have he : (fun z => (!![a z,0;0,b z] : Mat2)) =
      fun z => a z • (Matrix.single 0 0 1 : Mat2)+b z • (Matrix.single 1 1 1 : Mat2) := by
    funext z
    ext r c
    fin_cases r <;> fin_cases c <;> simp [Matrix.single_apply]
  rw [he]
  exact (ha.smul continuousOn_const).add (hb.smul continuousOn_const)

theorem endpoint_gauge_continuousOn {α : Type*} [TopologicalSpace α] {S : Set α}
    (k : Fin 6) {κ w d₀ d₁ : α → ℂ}
    (hκ : ContinuousOn κ S) (hw : ContinuousOn w S)
    (h₀ : ContinuousOn d₀ S) (h₁ : ContinuousOn d₁ S) (hκ0 : ∀ z ∈ S, κ z ≠ 0) :
    ContinuousOn (fun z => upperGauge k (κ z) (w z) (d₀ z) (d₁ z)) S ∧
      ContinuousOn (fun z => lowerGauge k (κ z) (w z) (d₀ z) (d₁ z)) S := by
  have hki : ContinuousOn (fun z => (κ z)⁻¹) S := hκ.inv₀ hκ0
  constructor
  · unfold upperGauge
    apply twoDiagonal_continuousOn
    all_goals fin_cases k <;> dsimp [upperCoefficients] <;> fun_prop
  · unfold lowerGauge
    apply twoDiagonal_continuousOn
    all_goals fin_cases k <;> dsimp [lowerCoefficients] <;> fun_prop

theorem spectator_continuousOn {α : Type*} [TopologicalSpace α] {S : Set α}
    (k : Fin 6) {κ : α → ℂ} (hκ : ContinuousOn κ S) (hκ0 : ∀ z ∈ S, κ z ≠ 0) :
    ContinuousOn (fun z => spectatorUpper (κ z) k) S ∧
      ContinuousOn (fun z => spectatorLower (κ z) k) S := by
  have hki : ContinuousOn (fun z => (κ z)⁻¹) S := hκ.inv₀ hκ0
  constructor
  · fin_cases k <;> dsimp [spectatorUpper] <;>
      first | exact continuousOn_const | apply twoDiagonal_continuousOn <;> fun_prop
  · fin_cases k <;> dsimp [spectatorLower]
    all_goals first
      | exact continuousOn_const
      | apply twoDiagonal_continuousOn <;> fun_prop
      | have he : (fun z => (!![0,(κ z)^2;1,0] : Mat2)) =
            fun z => (κ z)^2 • (Matrix.single 0 1 1 : Mat2)+(Matrix.single 1 0 1 : Mat2) := by
          funext z
          ext r c
          fin_cases r <;> fin_cases c <;> simp [Matrix.single_apply]
        rw [he]
        exact ((hκ.pow 2).smul continuousOn_const).add continuousOn_const

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
