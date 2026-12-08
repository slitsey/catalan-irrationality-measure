module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealGapJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealVariableTransform
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Complex MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Uniform.Decay.Machine.Lowner
 theorem realGapDensity_transform (a b k : ℝ) (hab : a<b) (z : ℂ) :
    legTransform (realSmoothLeg a b hab) (realGapDensity a b k) z=
      ∫ x in a..b, (k:ℂ)/(z-(x:ℂ)) := by
  have he : realGapDensity a b k=(fun τ => deriv (realSmoothLeg a b hab).γ τ*(k:ℂ)) := by
    funext τ
    rw [show (realSmoothLeg a b hab).γ=realParameter a b from rfl,(realParameter_hasDerivAt a b τ).deriv]
    rfl
  rw [he]
  exact realSmooth_leg_transform a b hab (fun _ => (k:ℂ)) z
 theorem realGapDensity_signed_cauchy (a b w v : ℝ) (hab : a<b) (hw : 0≤w) (hv : 0≤v)
    {z : ℂ} (hz : z∉Complex.ofReal '' Icc a b) :
    legTransform (realSmoothLeg a b hab) (realGapDensity a b (w-2*v)) z=
      cauchyTransform (intervalPieceMeasure ⟨w,a,b⟩) z-
      cauchyTransform (intervalPieceMeasure ⟨2*v,a,b⟩) z := by
  have h₂ : 0≤2*v := mul_nonneg (by norm_num) hv
  haveI := SolvesAux.finite_of_ball (SolvesAux.interval_piece_ball (⟨w,a,b⟩:Piece) hw)
  haveI := SolvesAux.finite_of_ball (SolvesAux.interval_piece_ball (⟨2*v,a,b⟩:Piece) h₂)
  rw [intervalPiece_eq_realDensityMeasure,intervalPiece_eq_realDensityMeasure]
  haveI : IsFiniteMeasure (realDensityMeasure (fun _ => Real.toNNReal w) a b) := by
    rw [←intervalPiece_eq_realDensityMeasure (⟨w,a,b⟩:Piece)]
    infer_instance
  haveI : IsFiniteMeasure (realDensityMeasure (fun _ => Real.toNNReal (2*v)) a b) := by
    rw [←intervalPiece_eq_realDensityMeasure (⟨2*v,a,b⟩:Piece)]
    infer_instance
  have hh := realSmooth_signed_cauchy a b hab (f := fun _ => Real.toNNReal w)
    (g := fun _ => Real.toNNReal (2*v)) measurable_const measurable_const (fun _ => ((w-2*v:ℝ):ℂ))
    (by intro x hx; rw [Real.coe_toNNReal _ hw,Real.coe_toNNReal _ h₂]) hz
  convert hh using 1
  congr 1
  funext τ
  rw [show (realSmoothLeg a b hab).γ=realParameter a b from rfl,(realParameter_hasDerivAt a b τ).deriv]
  rfl
#print axioms realGapDensity_transform
#print axioms realGapDensity_signed_cauchy
end CatalanCore.Uniform.Decay.Machine.LownerSheet

