module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueSound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
/-- One implementation and its universal residual bound, never row evidence. -/
structure PackedResidualKernel where
  check : PieceCertificate → RowFactorTriple → Bool
  approximation : PieceCertificate → ℝ → ℂ
  bound : PieceCertificate → RowFactorTriple → ℝ
  sound : ∀ p factors,check p factors=true → (p.delta:ℝ)<1 ∧
    ∀ I : IntegralData,FactorsEnclose p.a p.h factors I →
      ∀ t∈Set.Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ),
        ‖1-(approximation p t)^2*(I.denominator t)^2*I.radicand t‖ ≤ (p.delta:ℝ) ∧
        ‖I.numerator t*approximation p t‖ ≤ bound p factors

end CatalanCore.Uniform.Decay.Machine.Direct
