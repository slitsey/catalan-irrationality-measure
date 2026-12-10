module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ModelIdentification
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set
open CatalanCore.Uniform.Root.G239.Curve

theorem family_sheet_enclosures_proof (t : NodeParameter) :
    ∃ u0 u3 : ℝ → ℂ, ContinuousOn u0 (Icc 0 1) ∧ ContinuousOn u3 (Icc 0 1) ∧
      (∀ s∈Icc (0:ℝ) 1, ‖u0 s-zeroApprox s‖≤1/1000 ∧
        ‖(familyPrepared t).y 1 (cubicPath (familyData t).w s)-oneApprox s‖≤1/10000 ∧
        ‖u3 s-threeApprox s‖≤1/1000) ∧
      (∀ s∈Ioo (0:ℝ) 1,
        (familyPrepared t).y 0 (cubicPath (familyData t).w s)=
          (familyData t).yw+((s-1/2:ℝ):ℂ)*u0 s ∧
        (familyPrepared t).y 3 (cubicPath (familyData t).w s)=
          (familyData t).yw+((s-1/2:ℝ):ℂ)*u3 s) := by
  let M0 := zeroModel t
  let M1 := oneModel t
  let M3 := threeModel t
  refine ⟨M0.value,M3.value,M0.continuous.continuousOn,M3.continuous.continuousOn,?_,?_⟩
  · intro s hs
    have h0 := M0.close s hs
    have h1 := M1.close s hs
    have h3 := M3.close s hs
    change ‖M0.value s-zeroApprox s‖<1/1000 at h0
    change ‖M1.value s-oneApprox s‖<1/10000 at h1
    change ‖M3.value s-threeApprox s‖<1/1000 at h3
    rw [models_one_closed t M0 M1 M3 s hs]
    exact ⟨h0.le,h1.le,h3.le⟩
  · intro s hs
    have hh := models_sheet_identification t M0 M1 M3 s hs
    exact ⟨hh.1,hh.2.2⟩

#print axioms family_sheet_enclosures_proof
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
