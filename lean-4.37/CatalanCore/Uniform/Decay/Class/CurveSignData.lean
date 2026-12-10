module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Analytic.Order
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex
public import Mathlib.Topology.OpenPartialHomeomorph.Basic

@[expose] public section

/-! # Local coordinates for a solved effective field on one normalized bank -/

namespace CatalanCore.Uniform.Decay.Class.CurveSign

structure InteriorChart (X : Type*) [TopologicalSpace X] where
  coordinate : OpenPartialHomeomorph X ℂ
  primitive : ℂ → ℂ

structure SolvedMarkedCurve (X : Type*) [TopologicalSpace X] where
  interior : Set X
  isOpen_interior : IsOpen interior
  connected_interior : IsConnected interior
  compactification : Set X
  compact_compactification : IsCompact compactification
  closure_interior : closure interior ⊆ compactification
  projection : X → ℂ
  phase : X → ℂ
  u : X → ℝ
  continuous_interior : ContinuousOn u interior
  nonconstant : ∃ x ∈ interior, ∃ y ∈ interior, u x ≠ u y
  chartCount : ℕ
  chart : Fin chartCount → InteriorChart X
  chart_cover : (⋃ i, (chart i).coordinate.source) = interior
  transition_analytic : ∀ i j, AnalyticOnNhd ℂ
    (fun z => (chart j).coordinate ((chart i).coordinate.symm z))
    {z ∈ (chart i).coordinate.target |
      (chart i).coordinate.symm z ∈ (chart j).coordinate.source}
  projection_analytic : ∀ i, AnalyticOnNhd ℂ
    (fun z => projection ((chart i).coordinate.symm z)) (chart i).coordinate.target
  phase_analytic : ∀ i, AnalyticOnNhd ℂ
    (fun z => phase ((chart i).coordinate.symm z)) (chart i).coordinate.target
  primitive_analytic : ∀ i, AnalyticOnNhd ℂ (chart i).primitive
    (chart i).coordinate.target
  primitive_real : ∀ i x, x ∈ (chart i).coordinate.source →
    u x = ((chart i).primitive ((chart i).coordinate x)).re
  differential : ∀ i z, z ∈ (chart i).coordinate.target →
    deriv (chart i).primitive z = phase ((chart i).coordinate.symm z) *
      deriv (fun t => projection ((chart i).coordinate.symm t)) z

def SolvedMarkedCurve.levelSet {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) : Set X := {x ∈ s.interior | s.u x = 0}

def SolvedMarkedCurve.phaseZeros {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) : Set X := {x ∈ s.interior | s.phase x = 0}

noncomputable def SolvedMarkedCurve.phaseOrderInChart {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) (i : Fin s.chartCount) (x : X) : ℕ∞ :=
  analyticOrderAt (fun z => s.phase ((s.chart i).coordinate.symm z))
    ((s.chart i).coordinate x)

noncomputable def SolvedMarkedCurve.differentialOrderInChart {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) (i : Fin s.chartCount) (x : X) : ℕ∞ :=
  analyticOrderAt (deriv (s.chart i).primitive) ((s.chart i).coordinate x)

/-- Every interior point admits a marked normalized coordinate. -/
theorem SolvedMarkedCurve.exists_chart {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) {x : X} (hx : x ∈ s.interior) :
    ∃ i, x ∈ (s.chart i).coordinate.source := by
  rw [← s.chart_cover] at hx
  exact Set.mem_iUnion.mp hx

/-- The phase order can be read in a chosen normalized coordinate; its invariance is local. -/
noncomputable def SolvedMarkedCurve.phaseOrder {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) (x : X) : ℕ := by
  classical
  exact if hx : x ∈ s.interior then
    (s.phaseOrderInChart (Classical.choose (s.exists_chart hx)) x).toNat
  else 0

/-- The analytic phase or its derivative is described by one marked algebraic relation. -/
inductive PhaseForm where
  | characteristic (numerator piSquared : Polynomial ℂ)
  | algebraic (relation : Polynomial (Polynomial ℂ))
  | integral (derivativeRelation : Polynomial (Polynomial ℂ))

noncomputable def evalPhaseRelation (p : Polynomial (Polynomial ℂ)) (z v : ℂ) : ℂ :=
  (p.map (Polynomial.evalRingHom z)).eval v

def PhaseForm.HoldsAt (form : PhaseForm) (z F Fz Pi : ℂ) : Prop :=
  match form with
  | .characteristic N E =>
    Pi ≠ 0 ∧ N.eval z = Complex.cosh F * Pi ∧ Pi ^ 2 = E.eval z
  | .algebraic p => p ≠ 0 ∧ evalPhaseRelation p z F = 0
  | .integral p => p ≠ 0 ∧ evalPhaseRelation p z Fz = 0

/-- The exact normal form is used only where the projected coordinate is regular. -/
structure AlgebraicMarking {X : Type*} [TopologicalSpace X]
    (s : SolvedMarkedCurve X) where
  form : Fin s.chartCount → PhaseForm
  Pi : Fin s.chartCount → ℂ → ℂ
  equation : ∀ i t, t ∈ (s.chart i).coordinate.target →
    let z := fun w => s.projection ((s.chart i).coordinate.symm w)
    let F := fun w => s.phase ((s.chart i).coordinate.symm w)
    deriv z t ≠ 0 → (form i).HoldsAt (z t) (F t)
      (deriv F t / deriv z t) (Pi i t)

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.SolvedMarkedCurve.exists_chart

