module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.MatrixLimit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology MeasureTheory Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- The monomial matrix in the row convention of Ends.LimitRow. -/
noncomputable def monomial (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ) : Mat :=
  fun r a => if r = Ends.sheet I a then w I a z else 0

theorem mul_monomial (A : Mat) (w : Fin 9 → Fin 4 → ℂ → ℂ) (I : Fin 9) (z : ℂ)
    (r a : Fin 4) : (A * monomial w I z) r a = A r (Ends.sheet I a) * w I a z := by
  simp [monomial, Matrix.mul_apply]

/-- The four scalar sheet continuation germs form one analytic matrix germ. -/
theorem Local.model_germ {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses} {U : Set ℂ}
    (A : Local P C δ D U) {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1)
    (o : Offset P) (parity : Fin 2) (I : Fin 9) (x : ℝ) (hx : x ∈ C.interval I)
    (hxU : (x : ℂ) ∈ U) :
    ∃ G : ℂ → Mat, (∀ r a, AnalyticAt ℂ (fun z => G z r a) x) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → A.M κ t o parity z = G z) ∧
      (z.im < 0 → A.M κ t o parity z * monomial (weights P o parity κ t) I z = G z) := by
  classical
  have hg : ∀ r a : Fin 4, ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → A.M κ t o parity z r a = g z) ∧
      (z.im < 0 → A.M κ t o parity z r (Ends.sheet I a) * weights P o parity κ t I a z = g z) := by
    intro r a
    exact (A.model_type κ t hκ ht o parity r).jump I x hx hxU a
  choose g hgA hgE using hg
  have he : ∀ᶠ z in 𝓝 (x : ℂ), ∀ r a : Fin 4,
      (0 < z.im → A.M κ t o parity z r a = g r a z) ∧
      (z.im < 0 → A.M κ t o parity z r (Ends.sheet I a) * weights P o parity κ t I a z = g r a z) := by
    rw [Filter.eventually_all]
    intro r
    rw [Filter.eventually_all]
    intro a
    exact hgE r a
  refine ⟨fun z r a => g r a z, hgA, ?_⟩
  filter_upwards [he] with z hz
  constructor
  · intro him
    ext r a
    exact (hz r a).1 him
  · intro him
    ext r a
    rw [mul_monomial]
    exact (hz r a).2 him

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

