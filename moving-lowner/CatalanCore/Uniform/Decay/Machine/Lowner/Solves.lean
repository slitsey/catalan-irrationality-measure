module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.AllRates
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Derived

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy
open SolvesAux

/-- A compact symmetric charge with the physical signs and zero-level free-arc
support gives solving curves at every lowered level. Continuity, harmonicity,
the neutral expansion, vertical escape, and reflected field symmetry are derived. -/
theorem exists_solving_charge_of_support (D : ClassDRationalDesign) (σ : Measure ℂ)
    {b A : ℝ} (hball : BallMajA σ b A 1) (hmass : σ.real univ = (D.blocks.totalMass : ℝ))
    (L J dd ρ : ℝ) (hJ : J < 0)
    (hsym : Measure.map (star : ℂ → ℂ) σ = σ)
    (hboundary : ∀ x : ℝ, idealGap D σ L (x : ℂ) ≤ 0)
    {K : Set ℂ} (hK : FreeArcHypotheses (idealGap D σ L) J K)
    (hsupport : ∀ z ∈ σ.support, 0 < z.im → z ∈ K)
    (hzero : ∀ z ∈ K, idealGap D σ L z = 0)
    (hprobe : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ idealGap D σ L (t : ℂ))
    (hdd : helperDeficit D (fun t : ℝ => idealGap D σ L (t : ℂ)) J ≤ dd) :
    ∀ δ > 0, ∃ (x : ℝ) (C : Curve (ep D)),
      x < 0 ∧ C.σ = (fun _ => σ) ∧ C.ℓ = (fun _ => 2*L-δ) ∧ C.dd = (fun _ => dd) ∧
      C.pt = resolve D x ∧ AllowedContour D C.pt (C.Γ 0) ∧ C.Solves ρ 1 (countError D) ∧
      C.D = idealRate D σ L dd - (D.blocks.totalMass : ℝ)*δ := by
  exact exists_solving_charge D σ hball hmass L J dd ρ hJ
    (upperEscape_of_charge D σ hball hmass L hboundary hsupport hzero)
    (idealGap_symmetric D σ hsym L) hK hprobe hdd

#print axioms exists_solving_charge
#print axioms exists_solving_charge_of_support
#print axioms SolvesAux.upperEscape_of_charge
#print axioms SolvesAux.neutral_expansion
#print axioms SolvesAux.neutral_vertical
#print axioms chargeCurve_energy

end CatalanCore.Uniform.Decay.Machine.Lowner
