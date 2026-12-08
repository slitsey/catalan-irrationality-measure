module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Infinity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Raw
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux Band Polynomial
open CatalanCore.Uniform.Decay.Class
 theorem numbers_regular_inputs {D : ClassDRationalDesign} (n : Numbers D) (hb : n.oldBand=false) :
    CoverAux.eval n.data.P (n.J:ℂ) ≠ 0 ∧ n.J ≠ 1 ∧ n.J ≠ n.data.e ∧
    (∀ r ∈ n.data.roots,n.J ≠ r) ∧ n.toNumbersAlgebra.U n.J=0 ∧
    0<deriv n.toNumbersAlgebra.U n.J := by
  have hE := (n.point_regular hb).1
  have hΔ := (n.point_regular hb).2
  have hEf : n.data.E.eval n.J=(n.data.P.eval n.J)^2*(n.J-1)*(n.J-n.data.e) := by
    simp only [Data.E,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_sub,Polynomial.eval_X,Polynomial.eval_C]
  have hPr : n.data.P.eval n.J ≠ 0 := by intro hz; rw [hEf,hz] at hE; norm_num at hE
  have hp : CoverAux.eval n.data.P (n.J:ℂ) ≠ 0 := by rw [eval_real]; exact Complex.ofReal_ne_zero.mpr hPr
  have h1 : n.J ≠ 1 := by intro hz; rw [hEf,hz] at hE; norm_num at hE
  have he : n.J ≠ n.data.e := by intro hz; rw [hEf,hz] at hE; norm_num at hE
  have hr : ∀ r ∈ n.data.roots,n.J ≠ r := by
    intro r hr hJ
    have hm : n.J ∈ n.data.roots := hJ.symm ▸ hr
    have hz : CoverAux.eval (branches n.data.roots) (n.J:ℂ)=0 := by
      rw [eval_branches]
      apply List.prod_eq_zero_iff.mpr
      exact List.mem_map.mpr ⟨n.J,hm,by simp⟩
    have hc := congrArg (fun p : Polynomial ℝ => CoverAux.eval p (n.J:ℂ)) n.admissible.characteristic
    simp only [CoverAux.eval_sub,CoverAux.eval_pow,CoverAux.eval_mul,CoverAux.eval_C,hz,mul_zero] at hc
    simp only [eval_real] at hc
    have hh : n.data.N.eval n.J^2-n.data.E.eval n.J=0 := by exact_mod_cast hc
    linarith
  have hU0 : n.toNumbersAlgebra.U n.J=0 := by
    rw [←(n.old_point hb).1]
    exact n.old_zero
  have hD : HasDerivAt n.toNumbersAlgebra.U (rawPhase n.data n.toNumbersAlgebra.phase n.J).re n.J :=
    rawTrace_hasDerivAt n.data n.admissible n.toNumbersAlgebra.phase_spec.1
      n.toNumbersAlgebra.potential_differentiable n.toNumbersAlgebra.phase_spec.2.1
      n.toNumbersAlgebra.potential_derivative hp h1 he hr
  have hnonneg : 0≤(rawPhase n.data n.toNumbersAlgebra.phase n.J).re := by
    have hl := hD.tendsto_slope_zero_right
    simp only [hU0,sub_zero,smul_eq_mul] at hl
    apply ge_of_tendsto hl
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    have hδ0 : 0<δ := hδ
    have hh : 0<n.toNumbersAlgebra.U (n.J+δ) := by
      apply n.real_signs.2.2
      rw [(n.old_point hb).2]
      linarith
    exact mul_nonneg (inv_nonneg.mpr hδ0.le) hh.le
  have hn : (rawPhase n.data n.toNumbersAlgebra.phase n.J).re ≠ 0 := by
    let j := rawLift n.data n.J
    have hj : j ≠ 0 := (rawLift_pos n.data n.admissible.η_pos n.J).ne'
    have hjx : n.data.realProjection j=n.J := rawLift_projection n.data n.admissible.η_pos n.J
    have hF := phaseTrace_exponential n.data n.admissible n.toNumbersAlgebra.phase_spec.1.continuousOn
      n.toNumbersAlgebra.phase_spec.2.1
      (show j ∈ unchargedBoundary n.data from ⟨hj,by simpa only [hjx] using hp,
        by simpa only [hjx] using h1,by simpa only [hjx] using he⟩)
    have hh := boundary_real_zero_iff n.data n.admissible
      (θ := fun _ => rawPhase n.data n.toNumbersAlgebra.phase n.J) hj hF (by simpa only [hjx] using hE)
    intro hz
    have hle := hh.mp hz
    rw [hjx] at hle
    linarith
  refine ⟨hp,h1,he,hr,hU0,?_⟩
  rw [hD.deriv]
  exact lt_of_le_of_ne hnonneg (Ne.symm hn)
#print axioms numbers_regular_inputs
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc

