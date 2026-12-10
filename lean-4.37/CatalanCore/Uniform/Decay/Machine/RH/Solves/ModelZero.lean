module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.GluedInfinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

theorem modelRow_limit {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ t o parity z * ((X.chart j).M κ t o parity z)⁻¹)
    {h : Fin X.count → ℂ → Fin 4 → ℂ} (hh : T.IsRow 0 h) :
    C.toEnds.LimitRow ((offset P o).n : ℤ) (weights P o parity κ t) (modelRow X κ t o parity h) where
  holo := modelRow_holo X hκ ht o parity T hT hh
  jump := modelRow_jump X hκ ht o parity T hT hh
  ends := modelRow_ends X hκ ht o parity T hT hh
  infty := modelRow_infty X hκ ht o parity T hT hh

/-- A regular arc excludes nonzero homogeneous rows of every limiting chart transition system. -/
theorem Charts.model_zero {P : Parameters} {C : Curve P} {δ θ L : ℝ} {D : Lenses}
    (X : Charts P C δ D) (hregular : Regular C θ L) {κ : ℂ} (hκ : ‖κ‖ = 1)
    {φ : ℝ} (hφ : φ ∈ Icc θ (θ + L)) (o : Offset P) (parity : Fin 2)
    (T : Transition X.cover 4)
    (hT : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      T.Q i j z = (X.chart i).M κ (Complex.exp (φ * Complex.I)) o parity z *
        ((X.chart j).M κ (Complex.exp (φ * Complex.I)) o parity z)⁻¹) :
    ∀ h, T.IsRow 0 h → ∀ i, ∀ z ∈ X.cover.U i, h i z = 0 := by
  intro h hh
  have ht : ‖Complex.exp (φ * Complex.I)‖ = 1 := by simp [Complex.norm_exp]
  have hf := hregular o parity κ hκ φ hφ (modelRow X κ (Complex.exp (φ * Complex.I)) o parity h)
    (modelRow_limit X hκ ht o parity T hT hh)
  intro i
  apply eqOn_of_nonreal (X.cover.isOpen i) (hh.holo i).continuousOn continuousOn_const
  intro z hz him
  have hu := (X.chart i).model_unit κ (Complex.exp (φ * Complex.I)) hκ ht o parity z
    (X.U_subset_large i hz) him
  apply Matrix.vecMul_injective_of_isUnit hu
  dsimp only
  rw [Matrix.zero_vecMul]
  calc
    _ = (fun a => modelRow X κ (Complex.exp (φ * Complex.I)) o parity h a z) :=
      (modelRow_eq X hκ ht o parity T hT hh i hz him).symm
    _ = 0 := funext fun a => hf z a him

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

