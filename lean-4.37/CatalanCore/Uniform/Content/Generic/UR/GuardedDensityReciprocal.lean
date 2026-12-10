module

public import CatalanCore.Uniform.Content.Generic.UR.GuardedDensityEmit

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Content.Generic.UR
namespace GuardedDensity

/-- Swapping affine guard coefficients changes x to its reciprocal by positive scaling. -/
theorem reciprocalAtom_holds (g : RootAtom) (x : ℝ) (hx : 0 < x) :
    (reciprocalAtom g).holds x⁻¹ ↔ g.holds x := by
  have hxne : x ≠ 0 := hx.ne'
  have heq : (g.intercept : ℝ) * x⁻¹ + g.slope =
      x⁻¹ * ((g.slope : ℝ) * x + g.intercept) := by
    field_simp
    <;> ring
  cases ht : g.strict
  · simp only [reciprocalAtom, RootAtom.holds, ht]
    change (0 ≤ (g.intercept : ℝ) * x⁻¹ + g.slope) ↔
      0 ≤ (g.slope : ℝ) * x + g.intercept
    rw [heq]
    exact mul_nonneg_iff_of_pos_left (inv_pos.mpr hx)
  · simp only [reciprocalAtom, RootAtom.holds, ht]
    change (0 < (g.intercept : ℝ) * x⁻¹ + g.slope) ↔
      0 < (g.slope : ℝ) * x + g.intercept
    rw [heq]
    exact mul_pos_iff_of_pos_left (inv_pos.mpr hx)

theorem reciprocal_rootGuard (gs : List RootAtom) (x : ℝ) (hx : 0 < x) :
    rootGuard (gs.map reciprocalAtom) x⁻¹ ↔ rootGuard gs x := by
  constructor
  · intro h g hg
    exact (reciprocalAtom_holds g x hx).mp (h (reciprocalAtom g) (List.mem_map.mpr ⟨g, hg, rfl⟩))
  · intro h a ha
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp ha
    exact (reciprocalAtom_holds g x hx).mpr (h g hg)

theorem reciprocalTerm_value (p : Piece Form) (x : ℝ) (hx : 0 < x) :
    guardedTermValue ⟨p.guards.map reciprocalAtom, p.value⟩ x⁻¹ x =
      guardedTermValue ⟨p.guards, p.value⟩ x x := by
  classical
  unfold guardedTermValue
  rw [reciprocal_rootGuard p.guards x hx]

theorem active_formValue_sum (ps : List (Piece Form)) (u x : ℝ) :
    (ps.map fun p => guardedTermValue ⟨p.guards, p.value⟩ u x).sum =
      ((Piece.active u ps).map fun f => formValue f x).sum := by
  classical
  unfold guardedTermValue
  induction ps with
  | nil => rfl
  | cons p ps ih =>
      by_cases hp : rootGuard p.guards u <;>
        simp [Piece.active, hp, ih]

end GuardedDensity

open GuardedDensity

/-- The reciprocal guard-coordinate output has the same physical continuum value. -/
theorem GExpr.compileReciprocal_value (E : GExpr) (B : ℕ) (x : ℝ) (hx : 0 < x)
    (hB : E.FloorBound B [] x) :
    ((E.compileReciprocal B).map fun t => guardedTermValue t x⁻¹ x).sum = E.cont x := by
  classical
  simp only [GExpr.compileReciprocal, GExpr.compile, List.map_map, Function.comp_def]
  have hr : ∀ p : Piece Form, guardedTermValue ⟨p.guards.map reciprocalAtom, p.value⟩ x⁻¹ x =
      guardedTermValue ⟨p.guards, p.value⟩ x x := fun p => reciprocalTerm_value p x hx
  simp only [hr]
  rw [active_formValue_sum]
  obtain ⟨f, hf, hv⟩ := E.compile_active B [] x hx hB
  rw [hf]
  simpa only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, GExpr.cont] using hv

#print axioms GExpr.compileReciprocal_value

end CatalanCore.Uniform.Content.Generic.UR
