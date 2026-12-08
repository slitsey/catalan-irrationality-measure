module

public import CatalanCore.Uniform.Decay.Machine.Eval.ChartTailF

@[expose] public section

/-!# DF05 D2, S1: leg reversal and its transfer lemmas (density, integral, lift)

`LegSpec.rev` (swap start and finish, `u = 1 - t`), `SheetLift.refl` (`u ↦ s (1 - u)`), the points and
velocities under reversal and the admissibility of the reflected lift already exist (`ChartStart`,
`ChartTailF`). What the start chart needs besides is the signs of the densities and integrals:
every density is `(·) * velocity`, and `velocity ↦ -velocity` under reversal, so
`density (l.rev) s.refl u = - density l s (1 - u)` for all four differentials, and
`∫_ε^{t₀} density l s = - ∫_{1-t₀}^{1-ε} density l.rev s.refl` (the start tail is the NEGATIVE of the reversed tail).
-/
namespace CatalanCore.Uniform.Decay.Machine

open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class.CurveSign
  (ClosedFormComplexExpr ClosedFormComplexPolynomial ClosedFormDifferential)
open Filter Topology MeasureTheory

theorem SheetLift.refl_y (s : SheetLift) (u : ℝ) : s.refl.y u = s.y (1 - u) := rfl
theorem SheetLift.refl_value (s : SheetLift) (u : ℝ) : s.refl.value u = s.value (1 - u) := rfl
theorem SheetLift.refl_phase (s : SheetLift) (u : ℝ) : s.refl.phase u = s.phase (1 - u) := rfl

theorem SheetLift.refl_refl (s : SheetLift) : s.refl.refl = s := by
  obtain ⟨y, v, p⟩ := s
  simp only [SheetLift.refl, sub_sub_cancel]

/-- The reversed leg at the parameter `x`: the same shape, start and finish swapped. -/
theorem LegSpec.rev_at {n : ℕ} (l : LegSpec n) (x : Fin n → ℝ) :
    (l.rev).at x = ⟨l.shape, cpt x l.finish, cpt x l.start⟩ := rfl

/-- Every density is `(·) * velocity` and the velocity changes sign: the density of the reflected lift along
the reversed leg is the negative reflected density. -/
theorem CurveForm.density_refl {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (l : LegSpec n) (hsh : l.shape ≠ LegShape.ray) (s : SheetLift) (u : ℝ) :
    f.density x d ((l.rev).at x) s.refl u = -f.density x d (l.at x) s (1 - u) := by
  have hv : ((l.rev).at x).velocity = -(l.at x).velocity := LegSpec.rev_velocity hsh x
  have hp : ((l.rev).at x).point u = (l.at x).point (1 - u) := LegSpec.rev_point hsh x u
  cases d with
  | phase =>
    simp only [CurveForm.density, SheetLift.refl_phase, hv]; ring
  | phaseDerivative =>
    simp only [CurveForm.density, SheetLift.refl_value, hv]; ring
  | phaseDerivativeMoment k =>
    simp only [CurveForm.density, SheetLift.refl_value, hv, hp]; ring
  | logarithmicPhaseDerivative =>
    simp only [CurveForm.density, SheetLift.refl_value, SheetLift.refl_phase, hv]; ring

/-- The start tail integral is the negative of the reversed tail integral (`∫_ε^{t₀}` along `l` is
`-∫_{1-t₀}^{1-ε}` along `l.rev`, the cut `t = ε` being `u = 1 - ε`). -/
theorem CurveForm.integral_refl {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (l : LegSpec n) (hsh : l.shape ≠ LegShape.ray) (s : SheetLift) (ε t₀ : ℝ) :
    ∫ t in ε..t₀, f.density x d (l.at x) s t =
      -∫ u in (1 - t₀)..(1 - ε), f.density x d ((l.rev).at x) s.refl u := by
  have hk : (fun u : ℝ => f.density x d ((l.rev).at x) s.refl u) =
      fun u => (fun t : ℝ => -f.density x d (l.at x) s t) (1 - u) := by
    funext u
    rw [CurveForm.density_refl f x d l hsh s u]
  rw [hk, intervalIntegral.integral_comp_sub_left
    (fun t : ℝ => -f.density x d (l.at x) s t) 1, intervalIntegral.integral_neg]
  have e1 : (1 : ℝ) - (1 - ε) = ε := by ring
  have e2 : (1 : ℝ) - (1 - t₀) = t₀ := by ring
  rw [e1, e2]; ring

/-- The same for the integral from the start cut to the first node, as a finite part statement is a
consequence: the integrals agree up to sign for every `ε`. -/
theorem CurveForm.integral_refl_fun {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ) (d : ClosedFormDifferential)
    (l : LegSpec n) (hsh : l.shape ≠ LegShape.ray) (s : SheetLift) (t₀ : ℝ) :
    (fun ε : ℝ => ∫ t in ε..t₀, f.density x d (l.at x) s t) =
      fun ε => -∫ u in (1 - t₀)..(1 - ε), f.density x d ((l.rev).at x) s.refl u :=
  funext fun ε => CurveForm.integral_refl f x d l hsh s ε t₀

/-- Under reversal the finite part of the start cut integral is the negative of the finite part of the end cut
integral of the reversed leg (`HasFinitePartE` transported with the sign). -/
theorem CurveForm.hasFinitePartE_start_of_rev {n : ℕ} (f : CurveForm n) (x : Fin n → ℝ)
    (d : ClosedFormDifferential) (l : LegSpec n) (hsh : l.shape ≠ LegShape.ray) (s : SheetLift) (t₀ : ℝ)
    {e : ℕ} {P : Polynomial ℂ} {r L : ℂ}
    (h : HasFinitePartE e (fun ε : ℝ => ∫ u in (1 - t₀)..(1 - ε),
      f.density x d ((l.rev).at x) s.refl u) P r L) :
    HasFinitePartE e (fun ε : ℝ => ∫ t in ε..t₀, f.density x d (l.at x) s t) (-P) (-r) (-L) := by
  rw [CurveForm.integral_refl_fun f x d l hsh s t₀]
  exact hasFinitePartE_neg h

#print axioms CatalanCore.Uniform.Decay.Machine.CurveForm.density_refl
#print axioms CatalanCore.Uniform.Decay.Machine.CurveForm.integral_refl
#print axioms CatalanCore.Uniform.Decay.Machine.CurveForm.hasFinitePartE_start_of_rev

end CatalanCore.Uniform.Decay.Machine
