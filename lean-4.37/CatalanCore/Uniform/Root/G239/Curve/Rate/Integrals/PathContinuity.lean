module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.CorrectionTerms
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarProgram

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def pathOperations (bases : Powers) (x : ℝ → ℂ) : Operations (ℝ → ℂ) where
  constant := fun a den _ => GaussianInt.toComplex (⟨a.1,a.2⟩:GaussianInt)/(den.value bases:ℂ)
  add := fun f g s => f s+g s
  neg := fun f s => -f s
  mul := fun f g s => f s*g s
  coordinate := x
  normalize := id

 theorem pathOperations_continuous (bases : Powers) (x : ℝ → ℂ) (hx : Continuous x) :
    (pathOperations bases x).Relates (pathOperations bases x) (fun f _ => Continuous f) where
  constant := fun _ _ => continuous_const
  add := fun hf hg => hf.add hg
  neg := fun hf => hf.neg
  mul := fun hf hg => hf.mul hg
  coordinate := hx
  normalize := fun hf => hf

 theorem pathOperations_evaluate (bases : Powers) (x : ℝ → ℂ) (s : ℝ) :
    (pathOperations bases x).Relates (scalarOperations bases (x s)) (fun f c => f s=c) where
  constant := fun _ _ => rfl
  add := fun h₁ h₂ => by simp only [pathOperations,scalarOperations]; rw [h₁,h₂]
  neg := fun h₁ => by simp only [pathOperations,scalarOperations]; rw [h₁]
  mul := fun h₁ h₂ => by simp only [pathOperations,scalarOperations]; rw [h₁,h₂]
  coordinate := rfl
  normalize := fun hf => hf

 theorem correctionTerms_path_continuous (bases : Powers) (x : ℝ → ℂ)
    (d : NormalizedData (ℝ → ℂ)) (v0 v1 v2 v3 w yw U J : ℝ → ℂ) (transformed : Bool)
    (hx : Continuous x) (hd1 : Continuous d.a1) (hd2 : Continuous d.a2)
    (hd3 : Continuous d.a3) (hb1 : Continuous d.b1) (hb2 : Continuous d.b2)
    (h0 : Continuous v0) (h1 : Continuous v1) (h2 : Continuous v2) (h3 : Continuous v3)
    (hw : Continuous w) (hy : Continuous yw) (hU : Continuous U) (hJ : Continuous J) (i : ℕ) :
    Continuous (fun s => (correctionTerms (scalarOperations bases (x s))
      (⟨d.a1 s,d.a2 s,d.a3 s,d.b1 s,d.b2 s⟩)
      (v0 s) (v1 s) (v2 s) (v3 s) (w s) (yw s) (U s) (J s) transformed).getD i 0) := by
  let H := pathOperations_continuous bases x hx
  have hroot := H.rootTerms (d:=d) (e:=d) (b0:=v0) (b1:=v1) (b2:=v2) (b3:=v3)
    (z:=w) (zw:=yw) (V:=U) (K:=J) hd1 hd2 hd3 hb1 hb2 h0 h1 h2 h3 hw hy hU hJ transformed
  have hcor := correctionTerms_relates H transformed hroot hw hy hU
  have hCont := H.getD (a:=fun _ : ℝ => (0:ℂ)) (b:=fun _ : ℝ => (0:ℂ))
    hcor (show Continuous (fun _ : ℝ => (0:ℂ)) from continuous_const) i
  have hvalue (s : ℝ) :
      ((correctionTerms (pathOperations bases x) d v0 v1 v2 v3 w yw U J transformed).getD i (fun _ => 0)) s=
      (correctionTerms (scalarOperations bases (x s)) (⟨d.a1 s,d.a2 s,d.a3 s,d.b1 s,d.b2 s⟩)
        (v0 s) (v1 s) (v2 s) (v3 s) (w s) (yw s) (U s) (J s) transformed).getD i 0 := by
    let E := pathOperations_evaluate bases x s
    have he : List.Forall₂ (fun f c => f s=c)
        (correctionTerms (pathOperations bases x) d v0 v1 v2 v3 w yw U J transformed)
        (correctionTerms (scalarOperations bases (x s)) (⟨d.a1 s,d.a2 s,d.a3 s,d.b1 s,d.b2 s⟩)
          (v0 s) (v1 s) (v2 s) (v3 s) (w s) (yw s) (U s) (J s) transformed) := by
      apply correctionTerms_relates E transformed
      · exact E.rootTerms rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl transformed
      · rfl
      · rfl
      · rfl
    exact E.getD he (show (fun _ : ℝ => (0:ℂ)) s=0 from rfl) i
  have heq : (fun s => (correctionTerms (scalarOperations bases (x s))
      (⟨d.a1 s,d.a2 s,d.a3 s,d.b1 s,d.b2 s⟩)
      (v0 s) (v1 s) (v2 s) (v3 s) (w s) (yw s) (U s) (J s) transformed).getD i 0)=
      (correctionTerms (pathOperations bases x) d v0 v1 v2 v3 w yw U J transformed).getD i (fun _ => 0) :=
    funext (fun s => (hvalue s).symm)
  rw [heq]
  exact hCont

#print axioms correctionTerms_path_continuous
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

