module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilySheetPath
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set Filter Topology

theorem sheet_path_continuousOn (t : NodeParameter) (k : Fin 4) :
    ContinuousOn (fun s : ℝ => (familyPrepared t).y k (cubicPath (familyData t).w s)) (Ioo (0:ℝ) 1) :=
  ((familyPrepared t).sheets.y_holo k).continuousOn.comp
    (cubicPath_continuous (familyData t).w).continuousOn
    (fun s hs => cubicPath_im_pos (familyData t).w (familyData_im t) s hs)

theorem cubicPath_tendsto_zero_upper (t : NodeParameter) :
    Tendsto (cubicPath (familyData t).w) (𝓝[>] (0:ℝ))
      (𝓝[{z : ℂ | 0≤z.im}] (((1/2:ℝ):ℂ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : cubicPath (familyData t).w 0=((1/2:ℝ):ℂ) := by
      rw [cubicPath_zero]
      norm_num
    simpa only [he] using ((cubicPath_continuous (familyData t).w).tendsto 0).mono_left
      (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ)≤𝓝 0)
  · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with s hs
    exact (cubicPath_im_pos (familyData t).w (familyData_im t) s hs).le

theorem sheet_path_limit_zero (t : NodeParameter) (k : Fin 4) :
    Tendsto (fun s : ℝ => (familyPrepared t).y k (cubicPath (familyData t).w s))
      (𝓝[>] (0:ℝ)) (𝓝 ((familyPrepared t).y k (cubicPath (familyData t).w 0))) := by
  have hx := family_positive_endpoint t
  rw [← familyPrepared_ends_endpoint t] at hx
  have ht := ((familyPrepared t).sheets.upper_continuousWithinAt 4 hx (by norm_num) k).tendsto.comp
    (cubicPath_tendsto_zero_upper t)
  have he : cubicPath (familyData t).w 0=((1/2:ℝ):ℂ) := by rw [cubicPath_zero]; norm_num
  rw [he]
  exact ht

theorem sheet_path_limit_one_path (t : NodeParameter) (k : Fin 4) :
    Tendsto (fun s : ℝ => (familyPrepared t).y k (cubicPath (familyData t).w s))
      (𝓝[<] (1:ℝ)) (𝓝 ((familyPrepared t).y k (cubicPath (familyData t).w 1))) := by
  have he : cubicPath (familyData t).w 1=((-19/20:ℝ):ℂ) := by
    rw [cubicPath_one]
    push_cast
    ring
  rw [he]
  exact sheet_path_limit_one t k

#print axioms sheet_path_limit_zero
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
