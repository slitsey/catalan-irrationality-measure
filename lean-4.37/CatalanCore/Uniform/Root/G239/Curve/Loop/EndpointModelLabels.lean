module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootModel
public import CatalanCore.Uniform.Root.G239.Curve.Loop.EndpointSizes
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEndpointLabels
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set

theorem models_endpoint_labels (t : NodeParameter) (M0 : PathRootModel t zeroRoot)
    (M1 : PathRootModel t oneRoot) (M3 : PathRootModel t threeRoot) :
    (familyPrepared t).y 0 (cubicPath (familyData t).w 1)=
      (familyData t).yw+((1-1/2:ℝ):ℂ)*M0.value 1 ∧
    (familyPrepared t).y 1 (cubicPath (familyData t).w 1)=M1.value 1 ∧
    (familyPrepared t).y 3 (cubicPath (familyData t).w 1)=
      (familyData t).yw+((1-1/2:ℝ):ℂ)*M3.value 1 := by
  have hI : (1:ℝ)∈Icc (0:ℝ) 1 := by norm_num
  have hc0 := M0.close 1 hI
  have hc1 := M1.close 1 hI
  have hc3 := M3.close 1 hI
  change ‖M0.value 1-zeroApprox 1‖<1/1000 at hc0
  change ‖M1.value 1-oneApprox 1‖<1/10000 at hc1
  change ‖M3.value 1-threeApprox 1‖<1/1000 at hc3
  have hsize := endpoint_root_sizes t (M0.value 1) (M1.value 1) (M3.value 1) hc0.le hc1.le hc3.le
  have htau : cubicPath (familyData t).w 1=((-19/20:ℝ):ℂ) := by
    rw [cubicPath_one]
    push_cast
    ring
  have hsigma : ((1-1/2:ℝ):ℂ)=(1/2:ℂ) := by norm_num
  have hp0 := M0.physical 1 hI
  have hp1 := M1.physical 1 hI
  have hp3 := M3.physical 1 hI
  change (familyData t).G ((familyData t).yw+((1-1/2:ℝ):ℂ)*M0.value 1)
    (cubicPath (familyData t).w 1)=0 at hp0
  change (familyData t).G (M1.value 1) (cubicPath (familyData t).w 1)=0 at hp1
  change (familyData t).G ((familyData t).yw+((1-1/2:ℝ):ℂ)*M3.value 1)
    (cubicPath (familyData t).w 1)=0 at hp3
  rw [htau,hsigma] at hp0 hp3
  rw [htau] at hp1
  have he := family_negative_labels t _ _ _ hp0 hp1 hp3 hsize.1 hsize.2.1 hsize.2.2.1 hsize.2.2.2
  rw [htau,hsigma]
  exact ⟨he.1.symm,he.2.1.symm,he.2.2.symm⟩

#print axioms models_endpoint_labels
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
