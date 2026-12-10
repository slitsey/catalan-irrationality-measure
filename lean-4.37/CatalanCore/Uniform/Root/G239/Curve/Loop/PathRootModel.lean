module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRoots
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set

noncomputable def extendPathRoot (u : Icc (0:ℝ) 1 → ℂ) (s : ℝ) : ℂ :=
  u (projIcc 0 1 (by norm_num) s)

theorem extendPathRoot_apply (u : Icc (0:ℝ) 1 → ℂ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    extendPathRoot u s=u ⟨s,hs⟩ := by rw [extendPathRoot,projIcc_of_mem _ hs]

structure PathRootModel (t : NodeParameter) (input : RootInput) where
  value : ℝ → ℂ
  continuous : Continuous value
  close : ∀ s∈Icc (0:ℝ) 1, ‖value s-inputFunction input.approximation s‖<1/(input.radiusDenominator:ℝ)
  physical : ∀ s∈Icc (0:ℝ) 1,
    (familyData t).G (if input.transformed then (familyData t).yw+((s-1/2:ℝ):ℂ)*value s else value s)
      (cubicPath (familyData t).w s)=0
  unique : ∀ s∈Icc (0:ℝ) 1, ∀ z : ℂ,
    Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) z
      (pathRootCoefficients input (familyData t) s)=0 →
    ‖z-inputFunction input.approximation s‖≤1/(input.radiusDenominator:ℝ) → z=value s

noncomputable def pathRootModel (t : NodeParameter) (input : RootInput)
    (hcheck : rootCheck unitBases 2048 unitScale unitNormalized familyParameterJets input=true)
    (hbU : input.approximation.bits=0) (hbJ : input.inverse.bits=0) : PathRootModel t input := by
  let hex := exists_path_root input hcheck hbU hbJ t
  let u := Classical.choose hex
  have hu := (Classical.choose_spec hex).1
  have hp := (Classical.choose_spec hex).2
  refine ⟨extendPathRoot u,hu.comp continuous_projIcc,?_,?_,?_⟩
  · intro s hs
    rw [extendPathRoot_apply u s hs]
    exact (hp ⟨s,hs⟩).1
  · intro s hs
    rw [extendPathRoot_apply u s hs]
    exact (hp ⟨s,hs⟩).2.1
  · intro s hs z hz hd
    rw [extendPathRoot_apply u s hs]
    exact (hp ⟨s,hs⟩).2.2 z hd hz

noncomputable def zeroModel (t : NodeParameter) : PathRootModel t zeroRoot :=
  pathRootModel t zeroRoot zeroRoot_checked rfl rfl
noncomputable def oneModel (t : NodeParameter) : PathRootModel t oneRoot :=
  pathRootModel t oneRoot oneRoot_checked rfl rfl
noncomputable def threeModel (t : NodeParameter) : PathRootModel t threeRoot :=
  pathRootModel t threeRoot threeRoot_checked rfl rfl

#print axioms pathRootModel
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
