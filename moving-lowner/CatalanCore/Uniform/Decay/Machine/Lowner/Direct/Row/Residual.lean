module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ResidualType
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Bounds
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Function
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
namespace ResidualKernel

def residualFactors (p : PieceCertificate) (f : RowFactorTriple) : List Kernel.Poly :=
  p.v.kernel::p.v.kernel::f.2.1.map packedFactor++f.2.1.map packedFactor++f.2.2.map packedFactor

def kvFactors (p : PieceCertificate) (f : RowFactorTriple) : List Kernel.Poly :=
  p.v.kernel::f.1.map packedFactor

def metadata (p : PieceCertificate) (f : RowFactorTriple) : Kernel.Piece := kernelPiece p f false false

def residualError (p : PieceCertificate) (f : RowFactorTriple) : ℚ :=
  let ps := residualFactors p f
  (Kernel.signedMass (metadata p f).residualWidth (metadata p f).residualDepth
    (Packed.packedResidual ps (metadata p f).residualWidth) : ℚ)/2^((ps.map Kernel.Poly.bits).sum)+
    Kernel.radiusProduct ps

def kvBound (p : PieceCertificate) (f : RowFactorTriple) : ℚ :=
  let ps := kvFactors p f
  (Kernel.signedMass (metadata p f).integralWidth (metadata p f).integralDepth
    (Kernel.cprod (ps.map (fun q => q.load (metadata p f).integralWidth))) : ℚ)/
      2^((ps.map Kernel.Poly.bits).sum)+Kernel.radiusProduct ps

noncomputable def approximation (p : PieceCertificate) : ℝ → ℂ :=
  Packed.kernelFunction p.v.kernel p.a p.h

def Conditions (p : PieceCertificate) (f : RowFactorTriple) : Prop :=
  0<p.h ∧ 0≤p.delta ∧ p.delta<1 ∧ residualError p f≤p.delta ∧
    ((residualFactors p f).map (fun q => q.count-1)).sum<2^(metadata p f).residualDepth ∧
    Kernel.productNat ((residualFactors p f).map Kernel.Poly.integerMass)+
      2^(((residualFactors p f).map Kernel.Poly.bits).sum)<2^((metadata p f).residualWidth-2) ∧
    ((kvFactors p f).map (fun q => q.count-1)).sum<2^(metadata p f).integralDepth ∧
    Kernel.productNat ((kvFactors p f).map Kernel.Poly.integerMass)<2^((metadata p f).integralWidth-2)

instance (p : PieceCertificate) (f : RowFactorTriple) : Decidable (Conditions p f) := by
  unfold Conditions
  infer_instance

/-- Residual-only frozen integer arithmetic: no target, integral rounding,
sign or principal-root point check is required for a uniform dominator. -/
def check (p : PieceCertificate) (f : RowFactorTriple) : Bool :=
  decide (Conditions p f) && (residualFactors p f++kvFactors p f).all Kernel.Poly.valid

theorem check_spec (p : PieceCertificate) (f : RowFactorTriple) (hc : check p f=true) :
    Conditions p f ∧ (residualFactors p f++kvFactors p f).all Kernel.Poly.valid=true := by
  simpa only [check,Bool.and_eq_true,decide_eq_true_eq] using hc

/-- Function-level forms of Packed.residual_actual_bound/kv_actual_bound.
Source transport is universal; no row is asked for either theorem. -/
def ResidualEstimate : Prop := ∀ p f,check p f=true → ∀ I : IntegralData,
  FactorsEnclose p.a p.h f I → ∀ t∈Set.Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ),
    ‖1-(approximation p t)^2*(I.denominator t)^2*I.radicand t‖ ≤ (residualError p f:ℝ)

def KvEstimate : Prop := ∀ p f,check p f=true → ∀ I : IntegralData,
  FactorsEnclose p.a p.h f I → ∀ t∈Set.Icc (p.a:ℝ) ((p.a+p.h:ℚ):ℝ),
    ‖I.numerator t*approximation p t‖ ≤ (kvBound p f:ℝ)

noncomputable def ofEstimates (hResidual : ResidualEstimate) (hKv : KvEstimate) : PackedResidualKernel where
  check := check
  approximation := approximation
  bound := fun p f => (kvBound p f : ℝ)
  sound := by
    intro p f hc
    have hs := (check_spec p f hc).1
    exact ⟨by exact_mod_cast hs.2.2.1,fun I hf t ht =>
      ⟨(hResidual p f hc I hf t ht).trans (by exact_mod_cast hs.2.2.2.1),hKv p f hc I hf t ht⟩⟩

#print axioms check_spec
#print axioms ofEstimates
end ResidualKernel
end CatalanCore.Uniform.Decay.Machine.Direct
