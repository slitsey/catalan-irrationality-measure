module

public import CatalanCore.Uniform.Root.G239.Curve.Family

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Bornology CatalanMeasure.Parametric CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH

/-! The sheets of the curve. Generic statements have no design constants. -/

structure SheetFields (P : Parameters) (d : AlgebraicData P) (e : Ends)
    (y : Fin 4 → ℂ → ℂ) : Prop where
  quartic : ∀ k z, 0<z.im → d.G (y k z) z=0
  node : y 0 d.w=d.yw ∧ y 3 d.w=d.yw
  mark_infty : ∀ k, Tendsto (fun z : ℂ => z*y k z)
    (cobounded ℂ ⊓ 𝓟 {z | 0<z.im})
    (𝓝 (( ![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] : Fin 4 → ℝ) k : ℂ))
  mark_zero : ∀ k, Tendsto (fun z : ℂ => z*y k z) (𝓝[{z : ℂ | 0<z.im}] (0 : ℂ))
    (𝓝 ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] : Fin 4 → ℝ) k : ℂ))
  mark_one : ∀ k, Tendsto (fun z : ℂ => (z-1)*y k z) (𝓝[{z : ℂ | 0<z.im}] (1 : ℂ))
    (𝓝 ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] : Fin 4 → ℝ) k : ℂ))
  y_holo : ∀ k, DifferentiableOn ℂ (y k) {z | 0 < z.im}
  y_real : ∀ I, ∀ x ∈ e.interval I, x ≠ 0 → ∀ k, (∃ F : ℂ → ℂ, AnalyticAt ℂ F x ∧ ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → y k z = F z) ∧
    (starRingEnd ℂ) (y k x) = y (Ends.sheet I k) x

structure SignFields (P : Parameters) (e : Ends) (y : Fin 4 → ℂ → ℂ) : Prop where
  row_band : ∀ x ∈ e.interval 1 ∪ e.interval 7, 0 < (y 2 x).im
  col_band : ∀ x ∈ e.interval 4, 0 < (y 3 x).im
  saturated : ∀ x ∈ e.interval 2, (y 1 x).re < (y 0 x).re
  gap_left : ∀ x ∈ e.interval 0, (y 2 x).re < (y 0 x).re
  gap_one : ∀ x ∈ e.interval 6, (y 2 x).re < (y 0 x).re
  gap_right : ∀ x ∈ e.interval 8, (y 0 x).re < (y 2 x).re
  col_left : ∀ x ∈ Ioo 0 e.s₁, (y 3 x).re < (y 2 x).re
  col_right : ∀ x ∈ e.interval 5, (y 2 x).re < (y 3 x).re

structure EndFields (P : Parameters) (e : Ends) (y : Fin 4 → ℂ → ℂ) : Prop where
  end_uL : MeetAt (1 / 2) e.uL (y 0) (y 2) ∧ PoleAt 0 e.uL (y 1) ∧ PoleAt 0 e.uL (y 3)
  end_cb : MeetAt (1 / 2) e.cb (y 0) (y 1) ∧ PoleAt 0 e.cb (y 2) ∧ PoleAt 0 e.cb (y 3)
  end_s₁ : MeetAt (1 / 2) e.s₁ (y 2) (y 3) ∧ PoleAt 0 e.s₁ (y 0) ∧ PoleAt 0 e.s₁ (y 1)
  end_s₂ : MeetAt (1 / 2) e.s₂ (y 2) (y 3) ∧ PoleAt 0 e.s₂ (y 0) ∧ PoleAt 0 e.s₂ (y 1)
  end_m₁ : MeetAt (1 / 2) e.m₁ (y 0) (y 2) ∧ PoleAt 0 e.m₁ (y 1) ∧ PoleAt 0 e.m₁ (y 3)
  end_m₂ : MeetAt (1 / 2) e.m₂ (y 0) (y 2) ∧ PoleAt 0 e.m₂ (y 1) ∧ PoleAt 0 e.m₂ (y 3)
  end_neg_one : MeetAt (-1 / 2) (-1) (y 0) (y 2) ∧ PoleAt 0 (-1) (y 1) ∧ PoleAt 0 (-1) (y 3)
  end_zero : PoleAt (-(P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0) 0 (y 0) ∧ PoleAt (-(P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0) 0 (y 1) ∧
    PoleAt 0 0 (y 2) ∧ PoleAt (-P.b0 / P.n0) 0 (y 3)
  end_one : PoleAt 0 1 (y 2) ∧ PoleAt (-P.q0 / P.n0) 1 (y 3) ∧ ∃ a b : ℂ → ℂ, AnalyticAt ℂ a 1 ∧ AnalyticAt ℂ b 1 ∧ ∀ᶠ z in 𝓝[≠] (1 : ℂ), 0 ≤ z.im →
    y 0 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z + b z * (z - 1) ^ (-1 / 2 : ℂ) ∧ y 1 z = (P.h0 / P.n0 : ℝ) / (z - 1) + a z - b z * (z - 1) ^ (-1 / 2 : ℂ)

structure IntegralFields (P : Parameters) (e : Ends) (y : Fin 4 → ℂ → ℂ)
    (g : Fin 4 → ℂ → ℂ) (l : Fin 4 → ℝ) : Prop where
  g_cont : ∀ k, ContinuousOn (g k) {z | 0 ≤ z.im}
  g_deriv : ∀ k, ∀ z : ℂ, 0 < z.im → HasDerivAt (g k) (y k z + (![
      (P.g0 / P.n0 : ℝ) / Beta.sq z - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
      -((P.g0 / P.n0 : ℝ) / Beta.sq z) - (P.h0 / P.n0 : ℝ) / (z - 1) + ((P.n0 + P.b0 + P.q0 + P.g0 + P.h0) / P.n0 : ℝ) / z,
      0, (P.b0 / P.n0 : ℝ) / z + (P.q0 / P.n0 : ℝ) / (z - 1)] : Fin 4 → ℂ) k) z
  g_infty : ∀ k, Tendsto (fun z => g k z - (![1, 0, 0, -1] : Fin 4 → ℂ) k * Complex.log z) (cobounded ℂ ⊓ 𝓟 {z | 0 ≤ z.im}) (𝓝 (l k : ℂ))
  g_sum : ∀ z : ℂ, 0 ≤ z.im → ∑ k, g k z = 0
  g_cb : (g 0 e.cb - g 1 e.cb).re = 0
  g_col : (g 2 e.s₁ - g 3 e.s₁).re + P.b0 / P.n0 * Real.log e.s₁ + P.q0 / P.n0 * Real.log (1 - e.s₁) = 0
  g_row_left : (g 0 e.uL - g 2 e.uL).re - P.g0 / P.n0 * Real.log ‖Beta.z₂ e.uL‖ + P.h0 / P.n0 * Real.log |1 - 1 / e.uL| -
    (P.n0 + P.b0 + P.q0 + P.g0) / P.n0 * Real.log |e.uL| = 0

structure PreparedCurve (P : Parameters) where
  data : AlgebraicData P
  ends : Ends
  y : Fin 4 → ℂ → ℂ
  g : Fin 4 → ℂ → ℂ
  l : Fin 4 → ℝ
  regular : QuarticRegular data ends
  sheets : SheetFields P data ends y
  signs : SignFields P ends y
  localEnds : EndFields P ends y
  integrals : IntegralFields P ends y g l

noncomputable def PreparedCurve.period {P : Parameters} (S : PreparedCurve P) : ℝ :=
  -((S.g 0 S.ends.m₂-S.g 2 S.ends.m₂).re-
    P.g0/P.n0*Real.log ‖Beta.z₂ S.ends.m₂‖+
    P.h0/P.n0*Real.log |1-1/S.ends.m₂|-
    (P.n0+P.b0+P.q0+P.g0)/P.n0*Real.log |S.ends.m₂|)


end CatalanCore.Uniform.Root.G239.Curve

