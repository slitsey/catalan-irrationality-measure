module

public import CatalanCore.Uniform.Decay.Machine.RH.Curve

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

theorem meet_reverse {s : ℂ} {e : ℝ} {y y' : ℂ → ℂ}
    (hm : MeetAt s e y y') : MeetAt s e y' y := by
  obtain ⟨a, b, ha, hb, hb0, hmeet⟩ := hm
  refine ⟨a, -b, ha, hb.neg, neg_ne_zero.mpr hb0, ?_⟩
  filter_upwards [hmeet] with z hz
  intro hzim
  obtain ⟨hy, hy'⟩ := hz hzim
  constructor <;> simp only [Pi.neg_apply]
  · rw [hy']; ring
  · rw [hy]; ring

theorem meet_scale {s c : ℂ} {e : ℝ} {y y' : ℂ → ℂ}
    (hm : MeetAt s e y y') (hc : c ≠ 0) :
    MeetAt s e (fun z => c * y z) (fun z => c * y' z) := by
  obtain ⟨a, b, ha, hb, hb0, hmeet⟩ := hm
  refine ⟨fun z => c * a z, fun z => c * b z,
    analyticAt_const.mul ha, analyticAt_const.mul hb, mul_ne_zero hc hb0, ?_⟩
  filter_upwards [hmeet] with z hz
  intro hzim
  obtain ⟨hy, hy'⟩ := hz hzim
  constructor
  · rw [hy]; ring
  · rw [hy']; ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
