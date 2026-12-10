module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpeningCoefficient
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.conjugated_opening_cb {P : Parameters} (hP : Admissible P) {C : Curve P}
    {E : EndpointPhases C 1} (B : EndDisc E) (j : ℕ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (C.cb : ℂ) B.radius) (him : 0 < z.im)
    (hs : intervalSq 2 z = Beta.sq z) :
    outer C j z 1 1*Beta.z₂ z^(2*(Beta.tuple P j o).g)*(outer C j z 0 0)⁻¹ =
      (-1 : ℂ)*Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))*
        (upperCoefficients (gapPhase C j) 1 (endpointD 1 P o 0 z) (endpointD 1 P o 1 z) 1).1/
        (upperCoefficients (gapPhase C j) 1 (endpointD 1 P o 0 z) (endpointD 1 P o 1 z) 1).2 := by
  have he := B.cb_raw_cancellation hP j o hz him hs
  have hd : endpointD 1 P o 0 z ≠ 0 := (B.scalars z hz).offset_weight o 0 |>.2
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  change outer C j z (activeFirst 1) (activeFirst 1)*Beta.z₂ z^(2*(Beta.tuple P j o).g)*
    (outer C j z (activeSecond 1) (activeSecond 1))⁻¹ = _
  rw [outer_active_ratio_upper C 1 j him.le,if_pos rfl,B.upper_phase_exponential j hz him]
  let q := Complex.exp (2*AiryProof.phase ((airyScale j : ℂ)*E.f z))
  let a := Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A z)
  let R := Beta.z₂ z^(2*(Beta.tuple P j o).g)
  change a*R*endpointD 1 P o 0 z = _ at he
  change (q*a)*(gapPhase C j)⁻¹*R = _
  calc
    _ = q*(a*R*endpointD 1 P o 0 z)*(gapPhase C j)⁻¹/endpointD 1 P o 0 z := by
      field_simp
    _ = q*((gapPhase C j)⁻¹*endpointD 1 P o 1 z)*(gapPhase C j)⁻¹/endpointD 1 P o 0 z := by rw [he]
    _ = _ := by
      simp only [upperCoefficients,Matrix.cons_val_one,Matrix.cons_val_zero]
      dsimp only [q]
      field_simp <;> ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
