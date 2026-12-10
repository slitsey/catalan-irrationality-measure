module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.PhaseGrowth.RatioBound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace
open Complex Set

 theorem log_ratio_bound_of_coordinate (ξ η x B : ℝ) (hη : 0<η) (hB : 0≤B) :
    ∃ C : ℝ, 0≤C ∧ ∀ w ∈ CoverAux.upper, ‖CoverAux.projection ξ η w‖≤B →
      ‖Complex.log (ratio ξ η x w)‖≤C+|Real.log ‖CoverAux.projection ξ η w-(x:ℂ)‖| := by
  let K := 2*(B+|ξ|)/η+1
  let M := K+|Primitive.w ξ η x|+|(Primitive.w ξ η x)⁻¹|+1
  have hK : 0<K := by dsimp [K]; positivity
  have hM : 0<M := by dsimp [M]; positivity
  refine ⟨|Real.log ((η/2)*M^2*K)|+Real.pi,by positivity,?_⟩
  intro w hw hz
  obtain ⟨hwn,hwi⟩ := cover_coordinate_bound ξ η B hη hB (CoverAux.upper_ne_zero hw) hz
  have hn : ‖w-(Primitive.w ξ η x:ℂ)‖≤M := by
    apply (norm_sub_le _ _).trans
    rw [Complex.norm_real,Real.norm_eq_abs]
    dsimp [M]
    linarith [abs_nonneg ((Primitive.w ξ η x)⁻¹)]
  have hd : ‖w+(Primitive.w ξ η x:ℂ)⁻¹‖≤M := by
    apply (norm_add_le _ _).trans
    rw [←Complex.ofReal_inv,Complex.norm_real,Real.norm_eq_abs]
    dsimp [M]
    linarith [abs_nonneg (Primitive.w ξ η x)]
  have h := log_ratio_bound_of_annulus ξ η x K M hη hK hM hw hwi hn hd
  linarith

/-- Uniform control on both upper-cover sheets over a bounded physical set. -/
 theorem phase_bound_of_coordinate (ξ η B : ℝ) (charges : List (ℝ × ℝ))
    (hη : 0<η) (hB : 0≤B) :
    ∃ C : ℝ, 0≤C ∧ ∀ w ∈ CoverAux.upper, ‖CoverAux.projection ξ η w‖≤B →
      ‖phase ξ η charges w‖≤C+
        (charges.map fun q => |q.2| *|Real.log ‖CoverAux.projection ξ η w-(q.1:ℂ)‖|).sum := by
  induction charges with
  | nil =>
    refine ⟨Real.pi,Real.pi_pos.le,?_⟩
    intro w hw hz
    simp [phase,Real.pi_pos.le]
  | cons q qs ih =>
    obtain ⟨Cq,hCq,hq⟩ := log_ratio_bound_of_coordinate ξ η q.1 B hη hB
    obtain ⟨Cs,hCs,hs⟩ := ih
    refine ⟨|q.2| *Cq+Cs,by positivity,?_⟩
    intro w hw hz
    have he : phase ξ η (q::qs) w = (q.2:ℂ)*Complex.log (ratio ξ η q.1 w)+phase ξ η qs w := by
      simp only [phase,List.map_cons,List.sum_cons]
      ring
    rw [he]
    apply (norm_add_le _ _).trans
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    have ha := mul_le_mul_of_nonneg_left (hq w hw hz) (abs_nonneg q.2)
    have hb := hs w hw hz
    simp only [List.map_cons,List.sum_cons]
    linarith

#print axioms phase_bound_of_coordinate
end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

