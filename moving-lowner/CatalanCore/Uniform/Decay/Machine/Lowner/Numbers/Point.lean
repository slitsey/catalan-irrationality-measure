module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Bank
public import Mathlib.Analysis.Calculus.Deriv.Slope

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

/-- The empty-old-band format gives an actual uncharged regular crossing,
including a strictly positive derivative, from the same finite sign checks. -/
theorem point_crossing (hb : n.oldBand=false) :
    n.J<0 ∧ n.J ∈ baseUncharged n.data ∧
    (∀ r ∈ n.data.roots, n.J≠r) ∧
    HasDerivAt n.toNumbersAlgebra.U (rawPhase n.data n.toNumbersAlgebra.phase n.J).re n.J ∧
    0<(rawPhase n.data n.toNumbersAlgebra.phase n.J).re := by
  have hE := (n.point_regular hb).1
  have hΔ := (n.point_regular hb).2
  obtain ⟨hp,h1,he⟩ := positive_E_denominator_regular n.data hE
  have hr : ∀ r ∈ n.data.roots, n.J≠r := by
    intro r hroot hJr
    have hbr : CoverAux.eval (branches n.data.roots) (n.J : ℂ)=0 := by
      rw [CoverAux.eval_branches]
      exact List.prod_eq_zero (List.mem_map.mpr ⟨r,hroot,by simp [hJr]⟩)
    have hc := congrArg (fun p : Polynomial ℝ => CoverAux.eval p (n.J : ℂ)) n.admissible.characteristic
    simp only [CoverAux.eval_sub,CoverAux.eval_pow,CoverAux.eval_mul,CoverAux.eval_C,hbr,mul_zero] at hc
    rw [eval_real,eval_real] at hc
    have hc' : n.data.N.eval n.J^2-n.data.E.eval n.J=0 := by exact_mod_cast hc
    linarith
  have hd : HasDerivAt n.toNumbersAlgebra.U (rawPhase n.data n.toNumbersAlgebra.phase n.J).re n.J :=
    rawTrace_hasDerivAt n.data n.admissible n.toNumbersAlgebra.phase_spec.1
      n.toNumbersAlgebra.potential_differentiable n.toNumbersAlgebra.phase_spec.2.1
      n.toNumbersAlgebra.potential_derivative hp h1 he hr
  let j := rawLift n.data n.J
  have hj : j≠0 := ne_of_gt (rawLift_pos n.data n.admissible.η_pos n.J)
  have hjx : n.data.realProjection j=n.J := rawLift_projection n.data n.admissible.η_pos n.J
  have hF := phaseTrace_exponential n.data n.admissible n.toNumbersAlgebra.phase_spec.1.continuousOn
    n.toNumbersAlgebra.phase_spec.2.1
    (show j ∈ unchargedBoundary n.data from ⟨hj,by simpa only [hjx] using hp,
      by simpa only [hjx] using h1,by simpa only [hjx] using he⟩)
  have hzero : (rawPhase n.data n.toNumbersAlgebra.phase n.J).re≠0 := by
    intro hz
    have hh := (boundary_real_zero_iff n.data n.admissible
      (θ := fun _ => rawPhase n.data n.toNumbersAlgebra.phase n.J) hj hF
      (by simpa only [hjx] using hE)).mp hz
    rw [hjx] at hh
    linarith
  have hright : ∀ x, n.J<x → 0<n.toNumbersAlgebra.U x := by
    simpa only [(n.old_point hb).2] using n.real_signs.2.2
  have ht : Tendsto (slope n.toNumbersAlgebra.U n.J) (𝓝[>] n.J)
      (𝓝 (rawPhase n.data n.toNumbersAlgebra.phase n.J).re) :=
    hd.tendsto_slope.mono_left (nhdsWithin_mono _ (fun y hy => ne_of_gt hy))
  have hnonneg : 0≤(rawPhase n.data n.toNumbersAlgebra.phase n.J).re := by
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with y hy
    simp only [slope,vsub_eq_sub,smul_eq_mul,n.U_J_zero,sub_zero]
    exact mul_nonneg (inv_nonneg.mpr (sub_pos.mpr hy).le) (hright y hy).le
  exact ⟨n.toNumbersAlgebra.J_negative,⟨hp,h1,he⟩,hr,hd,lt_of_le_of_ne hnonneg hzero.symm⟩

#print axioms point_crossing
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
