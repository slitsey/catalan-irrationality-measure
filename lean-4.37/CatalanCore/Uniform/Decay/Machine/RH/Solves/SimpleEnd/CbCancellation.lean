module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawCancellation
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SlitOffset
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set CatalanMeasure.Parametric

theorem cb_root_germ {P : Parameters} (C : Curve P) :
    intervalSq 2 =ᶠ[𝓝 (C.cb : ℂ)] Beta.sqUpper := by
  have hm : -1 < C.cb := C.order.2.1
  have hp : C.cb < 1 := C.order.2.2.1.trans (C.order.2.2.2.1.trans
    (C.order.2.2.2.2.1.trans C.order.2.2.2.2.2.1))
  apply Weights.eventuallyEq_of_sq_eq
    (Weights.intervalSq_two_analytic C.cb hm hp).continuousAt
    (Beta.analyticAt_sqUpper_real (ne_of_gt hm) (ne_of_lt hp)).continuousAt
  · rw [Seams.intervalSq_two_eq_sq hp,Beta.sqUpper_eq_sq (by simp)]
  · rw [Seams.intervalSq_two_eq_sq hp]
    exact Weights.sq_ne_zero (by exact_mod_cast ne_of_lt hp) (by exact_mod_cast ne_of_gt hm)
  · intro z
    rw [Weights.intervalSq_squared,Beta.sqUpper_sq]

theorem cb_offset_ratio (P : Parameters) (o : Offset P) {z : ℂ}
    (hs : intervalSq 2 z = Beta.sq z) :
    endpointD 1 P o 1 z = Beta.z₂ z^(2*(offset P o).g)*endpointD 1 P o 0 z := by
  simp only [endpointD,ite_true,intervalOffsetRow,hs,show (1 : Fin 2) ≠ 0 by norm_num,ite_false]
  change Beta.z₁ z^(-(offset P o).g)*(1-1/z)^(offset P o).h*z^(-(offset P o).C) =
    Beta.z₂ z^(2*(offset P o).g)*(Beta.z₂ z^(-(offset P o).g)*(1-1/z)^(offset P o).h*z^(-(offset P o).C))
  rw [← Seams.preimage_ratio (offset P o).g z]
  ring

theorem EndDisc.cb_raw_cancellation {P : Parameters} (hP : Admissible P) {C : Curve P}
    {E : EndpointPhases C 1} (B : EndDisc E) (j : ℕ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (C.cb : ℂ) B.radius) (him : 0 < z.im)
    (hs : intervalSq 2 z = Beta.sq z) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z)*Beta.z₂ z^(2*(Beta.tuple P j o).g)*endpointD 1 P o 0 z =
      (gapPhase C j)⁻¹*endpointD 1 P o 1 z := by
  have he := B.nominal_cancellation hP j hz him
  simp only [nominalCharacter,nominalScalar,Matrix.cons_val_one,Matrix.cons_val_zero,
    Matrix.cons_val_succ,Fin.reduceFinMk,show (1 : Fin 6) ≠ 0 by norm_num,
    show (1 : Fin 6) ≠ 4 by norm_num,show (1 : Fin 6) ≠ 5 by norm_num,
    or_self,ite_false,ite_true,Beta.sqUpper_eq_sq him.le] at he
  change Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z) =
    (gapPhase C j)⁻¹*Beta.z₂ z^(-2*(Beta.nominal P j).g) at he
  rw [he,cb_offset_ratio P o hs]
  have hg : (Beta.tuple P j o).g = (Beta.nominal P j).g+(offset P o).g := by
    rw [StepsProof.tuple_add_offset]
    rfl
  have hzpow : Beta.z₂ z^(-2*(Beta.nominal P j).g)*Beta.z₂ z^(2*(Beta.tuple P j o).g) =
      Beta.z₂ z^(2*(offset P o).g) := by
    rw [← zpow_add₀ (Beta.z₂_ne_zero z),hg]
    congr 1
    ring
  calc
    _ = (gapPhase C j)⁻¹*(Beta.z₂ z^(-2*(Beta.nominal P j).g)*Beta.z₂ z^(2*(Beta.tuple P j o).g))*endpointD 1 P o 0 z := by ring
    _ = _ := by rw [hzpow]; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
