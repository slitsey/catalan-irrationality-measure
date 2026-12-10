module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyBox
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelPoint
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def nodeYwCentre : ℂ :=
  KernelPoint.complexPair (unitCentre[8]!,unitCentre[9]!)/(unitScale:ℂ)

theorem nodeYwCentre_parts : nodeYwCentre.re=(unitCentre[8]!:ℝ)/(unitScale:ℝ) ∧
    nodeYwCentre.im=(unitCentre[9]!:ℝ)/(unitScale:ℝ) := by
  have hs : (unitScale:ℂ)=((unitScale:ℝ):ℂ) := by simp
  constructor <;> simp only [nodeYwCentre,hs,Complex.div_ofReal_re,Complex.div_ofReal_im,
    KernelPoint.complexPair,Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,
    Complex.intCast_re,Complex.intCast_im,Complex.I_re,Complex.I_im,
    mul_zero,mul_one,zero_mul,zero_add,add_zero,sub_zero]

theorem family_yw_centre_bound (t : NodeParameter) :
    ‖(familyData t).yw-nodeYwCentre‖≤10*(familyDelta:ℝ)/(unitScale:ℝ) := by
  have h6 := familyCoordinate_bound t 6
  have h7 := familyCoordinate_bound t 7
  change |(familyData t).yw.re-(unitCentre[8]!:ℝ)/(unitScale:ℝ)|≤boxRadius 6 at h6
  change |(familyData t).yw.im-(unitCentre[9]!:ℝ)/(unitScale:ℝ)|≤boxRadius 7 at h7
  have hh := Complex.norm_le_abs_re_add_abs_im ((familyData t).yw-nodeYwCentre)
  simp only [Complex.sub_re,Complex.sub_im,nodeYwCentre_parts.1,nodeYwCentre_parts.2] at hh
  have hb := hh.trans (add_le_add h6 h7)
  convert hb using 1
  simp only [boxRadius,show (6:Fin 8)≠0 by decide,show (7:Fin 8)≠0 by decide,ite_false]
  ring

theorem family_yw_centre_small (t : NodeParameter) : ‖(familyData t).yw-nodeYwCentre‖≤1/1000000 := by
  apply (family_yw_centre_bound t).trans
  norm_num [familyDelta,unitScale]

#print axioms family_yw_centre_small
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
