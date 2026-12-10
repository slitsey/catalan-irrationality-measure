module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootBounds
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PointwiseProgram

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def realPathOperations : Operations (ℝ → ℂ) :=
  pointwiseOperations unitBases (fun s => ((s-1/2:ℝ):ℂ))

noncomputable def realPathTaylorTerms (input : RootInput) (d : AlgebraicData g239) : List (ℝ → ℂ) :=
  rootTaylorTerms realPathOperations (constantNormalized (algebraicNormalized g239))
    (fun _ => (d.v 0:ℂ)) (fun _ => (d.v 1:ℂ)) (fun _ => (d.v 2:ℂ)) (fun _ => (d.v 3:ℂ))
    (fun _ => d.w) (fun _ => d.yw) (inputFunction input.approximation) input.transformed

theorem realPathTaylorTerms_evaluate (input : RootInput) (d : AlgebraicData g239) (s : ℝ) (i : ℕ) :
    ((realPathTaylorTerms input d).getD i (realPathOperations.integer 0)) s=pathRootTaylor input d s i := by
  have H := pointwiseOperations_evaluate unitBases (fun s => ((s-1/2:ℝ):ℂ)) s
  have hh := H.rootTaylorTerms
    (d:=constantNormalized (algebraicNormalized g239)) (e:=algebraicNormalized g239)
    (a0:=fun _ => (d.v 0:ℂ)) (a1:=fun _ => (d.v 1:ℂ)) (a2:=fun _ => (d.v 2:ℂ)) (a3:=fun _ => (d.v 3:ℂ))
    (w:=fun _ => d.w) (yw:=fun _ => d.yw) (U:=inputFunction input.approximation)
    (b0:=(d.v 0:ℂ)) (b1:=(d.v 1:ℂ)) (b2:=(d.v 2:ℂ)) (b3:=(d.v 3:ℂ))
    (z:=d.w) (zw:=d.yw) (V:=inputFunction input.approximation s)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl input.transformed
  exact H.getD hh (H.integer 0) i

theorem inputFunction_continuous (p : Kernel.Poly) : Continuous (inputFunction p) :=
  (Packed.kernelFunction_continuous p 0 1).div_const _

theorem pathRootTaylor_continuous (input : RootInput) (d : AlgebraicData g239) (i : ℕ) :
    Continuous (fun s : ℝ => pathRootTaylor input d s i) := by
  have hcoord : Continuous (fun s : ℝ => ((s-1/2:ℝ):ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  have H := continuous_pointwiseOperations unitBases (fun s => ((s-1/2:ℝ):ℂ)) hcoord
  have hh := H.rootTaylorTerms
    (d:=constantNormalized (algebraicNormalized g239)) (e:=⟨(),(),(),(),()⟩)
    (a0:=fun _ => (d.v 0:ℂ)) (a1:=fun _ => (d.v 1:ℂ)) (a2:=fun _ => (d.v 2:ℂ)) (a3:=fun _ => (d.v 3:ℂ))
    (w:=fun _ => d.w) (yw:=fun _ => d.yw) (U:=inputFunction input.approximation)
    (b0:=()) (b1:=()) (b2:=()) (b3:=()) (z:=()) (zw:=()) (V:=())
    continuous_const continuous_const continuous_const continuous_const continuous_const
    continuous_const continuous_const continuous_const continuous_const continuous_const continuous_const
    (inputFunction_continuous input.approximation) input.transformed
  have hc := H.getD (b:=()) hh (H.integer 0) i
  have heq : (fun s : ℝ => pathRootTaylor input d s i)=
      (realPathTaylorTerms input d).getD i (realPathOperations.integer 0) :=
    funext (fun s => (realPathTaylorTerms_evaluate input d s i).symm)
  rw [heq]
  exact hc

#print axioms pathRootTaylor_continuous
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
