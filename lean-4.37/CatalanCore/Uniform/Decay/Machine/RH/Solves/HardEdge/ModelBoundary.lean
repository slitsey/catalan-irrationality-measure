module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelJumps
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ContourRoot
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightGerms

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable def physicalModel (p : Beta.Tuple) (sign κ : ℂ) (H : ℂ → ℂ) (z : ℂ) : Mat :=
  modelFrame p sign κ (decide (0 ≤ z.im)) (phaseRoot H z)
    (rowCoefficient p H rootCoefficient z) (Beta.z₂ z) (Beta.sq z)

noncomputable def modelJump (left : Bool) (p : Beta.Tuple) (sign κ w d q : ℂ) : Mat :=
  if left then Seams.rowSwap (2 * sign * d / (w * q ^ p.g)) else
    Matrix.diagonal (![κ⁻¹ ^ 2 * q ^ (2 * p.g), -q ^ (-(2 * p.g)), κ ^ 2, 1] : Fin 4 → ℂ)

/-- The two limiting boundary expressions have one analytic germ after their band or gap jump. -/
theorem physicalModel_boundary_germ (p : Beta.Tuple) {sign κ : ℂ}
    (hsign : sign ≠ 0) (hκ : κ ≠ 0) (left : Bool) {x : ℝ}
    (hx : if left then x < -1 else -1 < x ∧ x < 0)
    {H : ℂ → ℂ} (hH : AnalyticAt ℂ H (x : ℂ)) (hH0 : H x ≠ 0) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G (x : ℂ) ∧ IsUnit (G x) ∧
      ∀ᶠ z in 𝓝 (x : ℂ),
        (0 < z.im → physicalModel p sign κ H z = G z) ∧
        (z.im < 0 → physicalModel p sign κ H z *
          modelJump left p sign κ (contourPhaseRoot left H z)
            (rowCoefficient p H rootCoefficient z) (z + contourRoot left z) = G z) := by
  have hx0 : x < 0 := by cases left; exact hx.2; exact lt_trans hx (by norm_num)
  have hxm : x ≠ -1 := by cases left; exact ne_of_gt hx.1; exact ne_of_lt hx
  have hxmc : (x : ℂ) ≠ -1 := by exact_mod_cast hxm
  have hxzc : (x : ℂ) ≠ 0 := by exact_mod_cast (ne_of_lt hx0)
  have hxpc : (x : ℂ) ≠ 1 := by exact_mod_cast (ne_of_lt (lt_trans hx0 (by norm_num : (0 : ℝ) < 1)))
  let S := contourRoot left
  let Q : ℂ → ℂ := fun z => z + S z
  let W := contourPhaseRoot left H
  let d := rowCoefficient p H rootCoefficient
  have hS : AnalyticAt ℂ S (x : ℂ) := contourRoot_analyticAt left hx
  have hS0 : S x ≠ 0 := continued_sq_ne (contourRoot_square left (x : ℂ)) hxmc hxpc
  have hQ : AnalyticAt ℂ Q (x : ℂ) := analyticAt_id.fun_add hS
  have hQ0 : Q x ≠ 0 := contourRoot_sum_ne left (x : ℂ)
  have hR := rootCoefficient_analyticAt_real hx0
  have hR0 := rootCoefficient_ne_of_ne_one hxpc
  obtain ⟨hW, hW0⟩ := contourPhaseRoot_germ left hx hH hH0
  obtain ⟨hd, hd0⟩ := rowCoefficient_germ p hH hR hxzc hxpc hH0 hR0
  let G : ℂ → Mat := fun z => modelFrame p sign κ true (W z) (d z) (Q z) (S z)
  refine ⟨G, modelFrame_analyticAt p sign κ true hW hd hQ hS hW0 hQ0,
    modelFrame_unit p sign κ true hsign hκ hW0 hd0 hQ0 hS0, ?_⟩
  filter_upwards [hR.continuousAt.eventually_ne hR0, hW.continuousAt.eventually_ne hW0,
    hd.continuousAt.eventually_ne hd0] with z hRz hWz hdz
  have hfaces := contourPhaseRoot_faces left H hRz
  have hsides := contourRoot_faces left z
  constructor
  · intro him
    have hsz : Beta.sq z = S z := hsides.1 him
    have hqz : Beta.z₂ z = Q z := by simp only [Beta.z₂, hsz, Q]
    simp only [physicalModel, show decide (0 ≤ z.im) = true by simp [him.le],
      hfaces.1 him, hsz, hqz]
    rfl
  · intro him
    have hbool : decide (0 ≤ z.im) = false := by simp [not_le.mpr him]
    cases left
    · have hsz : Beta.sq z = -S z := hsides.2 him
      have hqz : Beta.z₂ z = (Q z)⁻¹ := by
        rw [Beta.z₂, hsz]
        exact contourRoot_reciprocal false z
      have hwz : phaseRoot H z = W z := hfaces.2 him
      simp only [physicalModel, hbool, hwz, hsz, hqz, modelJump, Bool.false_eq_true, ite_false]
      exact (modelFrame_gap p sign hκ hWz (contourRoot_sum_ne false z) (d z) (S z)).symm
    · have hsz : Beta.sq z = S z := hsides.2 him
      have hqz : Beta.z₂ z = Q z := by simp only [Beta.z₂, hsz, Q]
      have hwz : phaseRoot H z = -W z := hfaces.2 him
      simp only [physicalModel, hbool, hwz, hsz, hqz, modelJump, ite_true]
      exact (modelFrame_band p hsign hκ hWz hdz (contourRoot_sum_ne true z) (S z)).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
