module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEndpoint
public import CatalanCore.Uniform.Root.G239.Curve.Loop.DividedDifferenceLimit
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Cubic
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.BoundaryLimit
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set Filter Topology

noncomputable def sheetDivided (t : NodeParameter) (k : Fin 4) (s : ℝ) : ℂ :=
  dividedDifference ((familyPrepared t).y k) (familyData t).w (cubicPath (familyData t).w s)*
    cubicFactor (familyData t).w s

theorem sheetDivided_identity (t : NodeParameter) (k : Fin 4) (hk : k=0 ∨ k=3) (s : ℝ) :
    (familyPrepared t).y k (cubicPath (familyData t).w s)=
      (familyData t).yw+((s-1/2:ℝ):ℂ)*sheetDivided t k s := by
  have hn := (familyPrepared t).sheets.node
  rw [familyPrepared_data] at hn
  have hkval : (familyPrepared t).y k (familyData t).w=(familyData t).yw := by
    rcases hk with rfl | rfl
    · exact hn.1
    · exact hn.2
  have he := path_dividedDifference_identity ((familyPrepared t).y k) (familyData t).w
    (cubicPath (familyData t).w) (cubicFactor (familyData t).w) (1/2) s
    (cubicPath_factor (familyData t).w s)
  rw [hkval] at he
  exact he

theorem sheetDivided_continuousAt (t : NodeParameter) (k : Fin 4) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    ContinuousAt (sheetDivided t k) s := by
  have hU : IsOpen {z : ℂ | 0<z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hw : (familyData t).w∈{z : ℂ | 0<z.im} := by
    have hh := familyData_im t
    change 0<(familyData t).w.im
    linarith
  have hd := dividedDifference_continuousOn hU ((familyPrepared t).sheets.y_holo k) hw
  have hz := cubicPath_im_pos (familyData t).w (familyData_im t) s hs
  have hc := (hd.continuousAt (hU.mem_nhds hz)).comp (cubicPath_continuous (familyData t).w).continuousAt
  exact hc.mul (cubicFactor_continuous (familyData t).w).continuousAt

theorem sheetDivided_continuousOn (t : NodeParameter) (k : Fin 4) :
    ContinuousOn (sheetDivided t k) (Ioo (0:ℝ) 1) :=
  fun s hs => (sheetDivided_continuousAt t k s hs).continuousWithinAt

theorem cubicPath_tendsto_one_upper (t : NodeParameter) :
    Tendsto (cubicPath (familyData t).w) (𝓝[<] (1:ℝ))
      (𝓝[{z : ℂ | 0≤z.im}] (((-19/20:ℝ):ℂ))) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have he : cubicPath (familyData t).w 1=((-19/20:ℝ):ℂ) := by
      rw [cubicPath_one]
      push_cast
      ring
    simpa only [he] using ((cubicPath_continuous (familyData t).w).tendsto 1).mono_left
      (nhdsWithin_le_nhds : 𝓝[<] (1:ℝ)≤𝓝 1)
  · filter_upwards [Ioo_mem_nhdsLT (by norm_num : (0:ℝ)<1)] with s hs
    exact (cubicPath_im_pos (familyData t).w (familyData_im t) s hs).le

theorem sheet_path_limit_one (t : NodeParameter) (k : Fin 4) :
    Tendsto (fun s : ℝ => (familyPrepared t).y k (cubicPath (familyData t).w s))
      (𝓝[<] (1:ℝ)) (𝓝 ((familyPrepared t).y k (((-19/20:ℝ):ℂ)))) := by
  have hx := family_negative_endpoint t
  rw [← familyPrepared_ends_endpoint t] at hx
  exact ((familyPrepared t).sheets.upper_continuousWithinAt 2 hx (by norm_num) k).tendsto.comp
    (cubicPath_tendsto_one_upper t)

theorem sheetDivided_limit_one (t : NodeParameter) (k : Fin 4) :
    Tendsto (sheetDivided t k) (𝓝[<] (1:ℝ)) (𝓝 (sheetDivided t k 1)) := by
  have hz : ((-19/20:ℝ):ℂ)≠(familyData t).w := by
    intro he
    have hi := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hi
    linarith [familyData_im t]
  have ht : Tendsto (cubicPath (familyData t).w) (𝓝[<] (1:ℝ)) (𝓝 (((-19/20:ℝ):ℂ))) :=
    (cubicPath_tendsto_one_upper t).mono_right nhdsWithin_le_nhds
  have hd := dividedDifference_tendsto_of_ne ((familyPrepared t).y k)
    (cubicPath (familyData t).w) hz (sheet_path_limit_one t k) ht
  have hm := hd.mul (((cubicFactor_continuous (familyData t).w).tendsto 1).mono_left nhdsWithin_le_nhds)
  change Tendsto (fun s : ℝ => dividedDifference ((familyPrepared t).y k) (familyData t).w
    (cubicPath (familyData t).w s)*cubicFactor (familyData t).w s) (𝓝[<] (1:ℝ))
      (𝓝 (dividedDifference ((familyPrepared t).y k) (familyData t).w
        (cubicPath (familyData t).w 1)*cubicFactor (familyData t).w 1))
  simpa only [cubicPath_one,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat] using hm

#print axioms sheetDivided_identity
#print axioms sheetDivided_continuousOn
#print axioms sheetDivided_limit_one
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
