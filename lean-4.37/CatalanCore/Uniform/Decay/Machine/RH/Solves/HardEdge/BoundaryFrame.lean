module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ContourRoot
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.WeightGerms
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Weight
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootGauges
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootJumps
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.PhysicalJump
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyBranches

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix
open scoped Matrix.Norms.Operator

noncomputable def physicalFrame (p : Beta.Tuple) (m : ℂ) (H : ℂ → ℂ) (E : ℂ → Mat) (z : ℂ) : Mat :=
  rawFrame p m (phaseRoot H z) (rowCoefficient p H rootCoefficient z) (E z) z

/-- A single analytic frame germ handles both ordinary sides of the hard edge. -/
theorem physicalFrame_boundary_germ (p : Beta.Tuple) (t k : ℂ) {m : ℂ} (hm : m ≠ 0)
    (left : Bool) {x : ℝ} (hx : if left then x < -1 else -1 < x ∧ x < 0)
    {H : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticAt ℂ H (x : ℂ)) (hH0 : H x ≠ 0)
    (hE : AnalyticAt ℂ E (x : ℂ)) (hE0 : IsUnit (E x)) :
    ∃ G : ℂ → Mat, AnalyticAt ℂ G (x : ℂ) ∧ IsUnit (G x) ∧
      ∀ᶠ z in 𝓝 (x : ℂ),
        (0 < z.im → physicalFrame p m H E z = G z) ∧
        (z.im < 0 → physicalFrame p m H E z * Beta.jump p t k x z = G z) := by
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
  let G : ℂ → Mat := fun z => rootFrame p m (W z) (d z) (E z) (Q z) (S z)
  refine ⟨G, rootFrame_analyticAt p hm hW hd hQ hS hE hW0 hQ0,
    rootFrame_unit p hm hW0 hd0 hQ0 hS0 hE0, ?_⟩
  filter_upwards [hR.continuousAt.eventually_ne hR0, hW.continuousAt.eventually_ne hW0] with z hRz hWz
  have hfaces := contourPhaseRoot_faces left H hRz
  have hsides := contourRoot_faces left z
  constructor
  · intro him
    have hsz : Beta.sq z = S z := hsides.1 him
    have hqz : Beta.z₂ z = Q z := by simp only [Beta.z₂, hsz, Q]
    dsimp only [physicalFrame, G]
    rw [rawFrame_eq_rootFrame, hfaces.1 him, hsz, hqz]
  · intro him
    cases left
    · have hsz : Beta.sq z = -S z := hsides.2 him
      have hqz : Beta.z₂ z = (Q z)⁻¹ := by
        rw [Beta.z₂, hsz]
        exact contourRoot_reciprocal false z
      have hwz : phaseRoot H z = W z := hfaces.2 him
      dsimp only [physicalFrame, G]
      rw [rawFrame_eq_rootFrame, hwz, hsz, hqz, physical_first_gap_jump p t k hx]
      exact (rootFrame_gap_jump p m (W z) (d z) (S z) (E z) (contourRoot_sum_ne false z)).symm
    · have hsz : Beta.sq z = S z := hsides.2 him
      have hqz : Beta.z₂ z = Q z := by simp only [Beta.z₂, hsz, Q]
      have hwz : phaseRoot H z = -W z := hfaces.2 him
      have hrel : W z * rootCoefficient z = Beta.sq z * H z / 4 := by
        rw [hsz]
        dsimp [W, contourPhaseRoot, S]
        field_simp [hRz] <;> ring
      have hell : 2 * d z / (W z * Q z ^ p.g) = rawRowWeight p t false z := by
        simpa only [d, hqz] using rowCoefficient_matches p H rootCoefficient
          hWz hRz (Beta.sq_ne_zero_offReal (ne_of_lt him)) hrel
      have hjump := physical_left_jump p t k hx z
      rw [hqz, ← hell] at hjump
      dsimp only [physicalFrame, G]
      rw [rawFrame_eq_rootFrame, hwz, hsz, hqz, hjump]
      exact (rootFrame_band_jump p (d z) (S z) (E z) hm hWz (contourRoot_sum_ne true z)).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge

