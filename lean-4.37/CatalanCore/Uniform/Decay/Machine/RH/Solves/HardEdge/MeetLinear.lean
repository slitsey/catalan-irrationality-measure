module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set

/-- Multiplication by the endpoint factor converts the hard-edge meeting to a square-root meeting. -/
theorem meet_mul_linear {y y' : ℂ → ℂ} {e : ℝ} (hm : MeetAt (-1 / 2) e y y') :
    MeetAt (1 / 2) e (fun z => (z - e) * y z) (fun z => (z - e) * y' z) := by
  obtain ⟨a, b, ha, hb, hb0, he⟩ := hm
  refine ⟨fun z => (z - e) * a z, b, (analyticAt_id.sub analyticAt_const).mul ha, hb, hb0, ?_⟩
  filter_upwards [he, self_mem_nhdsWithin] with z hz hzne
  intro him
  obtain ⟨hy, hy'⟩ := hz him
  have h0 : z - (e : ℂ) ≠ 0 := sub_ne_zero.mpr hzne
  have hp : (z - e) * (z - e) ^ (-1 / 2 : ℂ) = (z - e) ^ (1 / 2 : ℂ) := by
    calc
      _ = (z - e) ^ ((1 : ℂ) + (-1 / 2 : ℂ)) := by
        rw [Complex.cpow_add _ _ h0, Complex.cpow_one]
      _ = _ := by congr 1; norm_num
  have hprod : (z - e) * (b z * (z - e) ^ (-1 / 2 : ℂ)) =
      b z * (z - e) ^ (1 / 2 : ℂ) := by
    rw [← mul_assoc, mul_comm (z - e) (b z), mul_assoc, hp]
  rw [hy, hy']
  constructor
  · rw [mul_add, hprod]
  · rw [mul_sub, hprod]
end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


