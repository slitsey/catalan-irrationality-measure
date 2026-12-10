module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.SeedBounds
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.FamilyCandidate
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic
def NormalizedRep (P : Parameters) (bases : Powers) (width : ℕ) (d : Normalized) : Prop :=
  CurveRealizes bases width d.a1 (fun _ => (AlgebraicData.a1 P : ℂ)) ∧
  CurveRealizes bases width d.a2 (fun _ => (AlgebraicData.a2 P : ℂ)) ∧
  CurveRealizes bases width d.a3 (fun _ => (AlgebraicData.a3 P : ℂ)) ∧
  CurveRealizes bases width d.b1 (fun _ => (AlgebraicData.b1 P : ℂ)) ∧
  CurveRealizes bases width d.b2 (fun _ => (AlgebraicData.b2 P : ℂ))

theorem curveRealizes_constant (bases : Powers) (width : ℕ) (a : ℤ × ℤ) (den : Powers) :
    CurveRealizes bases width (Poly.constant a den)
      (fun _ => GaussianInt.toComplex (⟨a.1,a.2⟩ : GaussianInt)/(den.value bases : ℂ)) :=
  ⟨_,realizes_constant bases width a den,fun _ _ _ _ _ => rfl⟩

theorem candidateCoordinate_realizes {P : Parameters} (bases : Powers) (width scale : ℕ)
    (hd : bases.d = scale) (coords : List ℤ) (i : Fin 4) :
    CurveRealizes bases width (Poly.constant (coords.getD i.val 0,0) ⟨0,0,0,1⟩)
      (fun _ => ((coefficientCandidate P scale coords).v i : ℂ)) := by
  apply (curveRealizes_constant bases width (coords.getD i.val 0,0) ⟨0,0,0,1⟩).congr
  dsimp only
  intro s hs
  simp [coefficientCandidate,GaussianInt.toComplex_def',Powers.value,hd]

end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
