module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.QuadraticTaylorRelation
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PathRootContinuity
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve
open CatalanCore.GNV

noncomputable def heightPathRootTaylor (active : Bool) (input : RootInput)
    (d : AlgebraicData g239) (s : ℝ) (i : ℕ) : ℂ :=
  let o := scalarOperations unitBases ((s-1/2 : ℝ) : ℂ)
  (quadraticRootTaylorTerms o (algebraicNormalized g239)
    (d.v 0) (d.v 1) (d.v 2) (d.v 3) (-2) (1/2) d.w d.yw
    (inputFunction input.approximation s) active).getD i (o.integer 0)

noncomputable def heightPointwiseRootTaylor (active : Bool) (input : RootInput)
    (d : AlgebraicData g239) : List (ℝ → ℂ) :=
  quadraticRootTaylorTerms realPathOperations (constantNormalized (algebraicNormalized g239))
    (fun _ => (d.v 0 : ℂ)) (fun _ => (d.v 1 : ℂ))
    (fun _ => (d.v 2 : ℂ)) (fun _ => (d.v 3 : ℂ))
    (fun _ => -2) (fun _ => 1/2) (fun _ => d.w) (fun _ => d.yw)
    (inputFunction input.approximation) active

theorem heightPointwiseRootTaylor_evaluate (active : Bool) (input : RootInput)
    (d : AlgebraicData g239) (s : ℝ) (i : ℕ) :
    ((heightPointwiseRootTaylor active input d).getD i (realPathOperations.integer 0)) s =
      heightPathRootTaylor active input d s i := by
  have H := pointwiseOperations_evaluate unitBases (fun s => ((s-1/2 : ℝ) : ℂ)) s
  have hh := quadraticRootTaylorTerms_relates H
    (d:=constantNormalized (algebraicNormalized g239)) (e:=algebraicNormalized g239)
    (v0:=fun _ => (d.v 0 : ℂ)) (v1:=fun _ => (d.v 1 : ℂ))
    (v2:=fun _ => (d.v 2 : ℂ)) (v3:=fun _ => (d.v 3 : ℂ))
    (a:=fun _ => -2) (b:=fun _ => 1/2) (w:=fun _ => d.w) (yw:=fun _ => d.yw)
    (U:=inputFunction input.approximation)
    (v0':=(d.v 0 : ℂ)) (v1':=(d.v 1 : ℂ)) (v2':=(d.v 2 : ℂ)) (v3':=(d.v 3 : ℂ))
    (a':=(-2 : ℂ)) (b':=(1/2 : ℂ)) (w':=d.w) (yw':=d.yw)
    (U':=inputFunction input.approximation s)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl active
  exact H.getD hh (H.integer 0) i

theorem heightPathRootTaylor_continuous (active : Bool) (input : RootInput)
    (d : AlgebraicData g239) (i : ℕ) : Continuous (fun s => heightPathRootTaylor active input d s i) := by
  have hcoord : Continuous (fun s : ℝ => ((s-1/2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp (continuous_id.sub continuous_const)
  have H := continuous_pointwiseOperations unitBases (fun s => ((s-1/2 : ℝ) : ℂ)) hcoord
  have hh := quadraticRootTaylorTerms_relates H
    (d:=constantNormalized (algebraicNormalized g239)) (e:=⟨(),(),(),(),()⟩)
    (v0:=fun _ => (d.v 0 : ℂ)) (v1:=fun _ => (d.v 1 : ℂ))
    (v2:=fun _ => (d.v 2 : ℂ)) (v3:=fun _ => (d.v 3 : ℂ))
    (a:=fun _ => -2) (b:=fun _ => 1/2) (w:=fun _ => d.w) (yw:=fun _ => d.yw)
    (U:=inputFunction input.approximation)
    (v0':=()) (v1':=()) (v2':=()) (v3':=()) (a':=()) (b':=()) (w':=()) (yw':=()) (U':=())
    continuous_const continuous_const continuous_const continuous_const continuous_const
    continuous_const continuous_const continuous_const continuous_const continuous_const
    continuous_const continuous_const continuous_const (inputFunction_continuous input.approximation) active
  have hc := H.getD (b:=()) hh (H.integer 0) i
  have heq : (fun s => heightPathRootTaylor active input d s i)=
      (heightPointwiseRootTaylor active input d).getD i (realPathOperations.integer 0) :=
    funext (fun s => (heightPointwiseRootTaylor_evaluate active input d s i).symm)
  rw [heq]
  exact hc

#print axioms heightPathRootTaylor_continuous
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
