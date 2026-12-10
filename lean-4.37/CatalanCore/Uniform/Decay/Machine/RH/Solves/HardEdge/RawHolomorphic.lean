module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RawFrame
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Roots

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Matrix Set
open scoped Matrix.Norms.Operator

theorem embed02_differentiableOn {U : Set ℂ} {A : ℂ → Mat2} (hA : DifferentiableOn ℂ A U) :
    DifferentiableOn ℂ (fun z => embed02 (A z)) U := by
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [embed02]
  all_goals first
    | exact differentiableOn_const _
    | exact differentiableOn_pi.mp (differentiableOn_pi.mp hA _) _

theorem decoupleInverse_differentiableOn {U : Set ℂ} {c : ℂ → ℂ}
    (hc : DifferentiableOn ℂ c U) (hc0 : ∀ z ∈ U, c z ≠ 0) :
    DifferentiableOn ℂ (fun z => decoupleInverse (c z)) U := by
  have hinv : DifferentiableOn ℂ (fun z => (2 * c z)⁻¹) U :=
    ((differentiableOn_const (2 : ℂ)).mul hc).inv (fun z hz => mul_ne_zero (by norm_num) (hc0 z hz))
  apply differentiableOn_pi.mpr
  intro i
  apply differentiableOn_pi.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [decoupleInverse]
  all_goals first
    | exact differentiableOn_const _
    | exact hc.neg
    | exact hinv

/-- All raw frame factors are holomorphic away from the physical real contour. -/
theorem rawFrame_differentiableOn (p : Beta.Tuple) {U : Set ℂ} (hU : U ⊆ {z : ℂ | z.im ≠ 0})
    {m : ℂ} (hm : m ≠ 0) {w d : ℂ → ℂ} {E : ℂ → Mat}
    (hw : DifferentiableOn ℂ w U) (hw0 : ∀ z ∈ U, w z ≠ 0)
    (hd : DifferentiableOn ℂ d U) (hE : DifferentiableOn ℂ E U) :
    DifferentiableOn ℂ (fun z => rawFrame p m (w z) (d z) (E z) z) U := by
  have hz : DifferentiableOn ℂ Beta.z₂ U := Beta.differentiableOn_z₂.mono hU
  have hsq : DifferentiableOn ℂ Beta.sq U := Beta.differentiableOn_sq.mono hU
  have hzg : DifferentiableOn ℂ (fun z => Beta.z₂ z ^ p.g) U :=
    hz.zpow (Or.inl fun z _ => Solves.z₂_ne_zero z)
  have hzng : DifferentiableOn ℂ (fun z => Beta.z₂ z ^ (-p.g)) U :=
    hz.zpow (Or.inl fun z _ => Solves.z₂_ne_zero z)
  have hzc : DifferentiableOn ℂ (fun z => Beta.z₂ z ^ (2 * p.g)) U :=
    hz.zpow (Or.inl fun z _ => Solves.z₂_ne_zero z)
  have hscaled : DifferentiableOn ℂ (fun z => scaledEdge m (w z)) U :=
    ((differentiableOn_const _).mul
      (edge_differentiableOn.comp (hw.const_mul m) (fun z hz => mul_ne_zero hm (hw0 z hz)))).mul
      (differentiableOn_const _)
  have hactive : DifferentiableOn ℂ (fun z => activeWeight p (d z) z) U := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> dsimp [activeWeight]
    all_goals first | exact differentiableOn_const _ | exact hzg | exact hd
  have hspec : DifferentiableOn ℂ (fun z => spectatorWeight p z) U := by
    apply differentiableOn_pi.mpr
    intro i
    apply differentiableOn_pi.mpr
    intro j
    fin_cases i <;> fin_cases j <;> simp [spectatorWeight, Matrix.diagonal]
    all_goals first | exact differentiableOn_const _ | simpa only [_root_.zpow_neg, Pi.mul_def] using hsq.mul hzng
  have hdec := decoupleInverse_differentiableOn hzc
    (fun z _ => zpow_ne_zero _ (Solves.z₂_ne_zero z))
  exact ((hE.mul (embed02_differentiableOn (hscaled.mul hactive))).mul hspec).mul hdec

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


