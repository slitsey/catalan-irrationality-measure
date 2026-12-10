module
public import CatalanCore.Uniform.Root.G239.Curve.Loop.FamilyEnclosures
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CertificateEstimates
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SheetCertificates
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CubicBounds
public import CatalanCore.Uniform.Root.G239.Curve.Rate.Integrals.GapPathFacts
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Root.G239.Curve Set

theorem family_reaches_of_node_bounds (t : NodeParameter)
    (C : CatalanCore.Uniform.Decay.Machine.RH.Curve CatalanCore.GNV.g239)
    (hCy : C.y=(familyPrepared t).y) {ρ : ℝ}
    (hnode : height₀ C (familyData t).w<ρ)
    (hgap : height₁ C (familyData t).w-height₀ C (familyData t).w≤-65.6) : C.Reaches ρ := by
  let M0 := zeroModel t
  let M1 := oneModel t
  let M3 := threeModel t
  let τ := cubicPath (familyData t).w
  let d := cubicDerivative (familyData t).w
  have hτ : Continuous τ := cubicPath_continuous _
  have hd : ContinuousOn d (Icc (0:ℝ) 1) := (cubicDerivative_continuous _).continuousOn
  have hτd : ∀ s∈Ioo (0:ℝ) 1, HasDerivAt τ (d s) s := fun s hs => cubicPath_hasDerivAt _ s
  have h0 : (τ 0).im=0 ∧ 0<(τ 0).re ∧ (τ 0).re<1 := by
    norm_num [τ,cubicPath_zero]
  have h1 : (τ 1).im=0 ∧ -1<(τ 1).re ∧ (τ 1).re<0 := by
    norm_num [τ,cubicPath_one]
  have hi : ∀ s∈Ioo (0:ℝ) 1, 0<(τ s).im :=
    fun s hs => cubicPath_im_pos _ (familyData_im t) s hs
  have hys0 : ∀ s∈Ioo (0:ℝ) 1, C.y 0 (τ s)=(familyData t).yw+((s-1/2:ℝ):ℂ)*M0.value s := by
    intro s hs
    rw [hCy]
    exact (models_sheet_identification t M0 M1 M3 s hs).1
  have hys3 : ∀ s∈Ioo (0:ℝ) 1, C.y 3 (τ s)=(familyData t).yw+((s-1/2:ℝ):ℂ)*M3.value s := by
    intro s hs
    rw [hCy]
    exact (models_sheet_identification t M0 M1 M3 s hs).2.2
  have hys1 : ∀ s∈Ioo (0:ℝ) 1, C.y 1 (τ s)=M1.value s := by
    intro s hs
    rw [hCy]
    exact (models_sheet_identification t M0 M1 M3 s hs).2.1
  have he0 : ∀ s∈Icc (0:ℝ) 1, ‖M0.value s-(inputPolynomial unitU).eval (s:ℂ)‖≤1/1000 := by
    intro s hs
    rw [inputPolynomial_eval]
    exact (M0.close s hs).le
  have he3 : ∀ s∈Icc (0:ℝ) 1, ‖M3.value s-(inputPolynomial threeU).eval (s:ℂ)‖≤1/1000 := by
    intro s hs
    rw [inputPolynomial_eval]
    exact (M3.close s hs).le
  have he1 : ∀ s∈Icc (0:ℝ) 1, ‖M1.value s-(inputPolynomial oneU).eval (s:ℂ)‖≤1/10000 := by
    intro s hs
    rw [inputPolynomial_eval]
    exact (M1.close s hs).le
  have hTd : ∀ s∈Icc (0:ℝ) 1, ‖d s‖≤16 :=
    fun s hs => cubicDerivative_norm_le_sixteen (RateIntegrals.familyData_w_norm_le_two t) hs
  have hnode' : height₀ C (τ (1/2))<ρ := by simpa only [τ,cubicPath_half] using hnode
  have hanchor : height₁ C (τ (1/2))-height₀ C (τ (1/2))≤ inactiveCertificate.eval (1/2) := by
    apply inactive_certificate_anchor
    simpa only [τ,cubicPath_half] using hgap
  exact reaches_of_sheet_approximations C CatalanCore.GNV.g239_admissible
    τ d hτ hd hτd h0 h1 hi (1/2) (by norm_num) (familyData t).yw
    M0.value M3.value M1.value M0.continuous.continuousOn M3.continuous.continuousOn M1.continuous.continuousOn
    hys0 hys3 hys1 (inputPolynomial unitU) (inputPolynomial threeU) (inputPolynomial oneU)
    (1/1000) (1/1000) (1/10000) 16 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    he0 he3 he1 hTd activeCertificate inactiveCertificate 32 4 (by norm_num)
    (active_certificate_residual t) (inactive_certificate_residual t)
    active_certificate_anchor hanchor hnode' active_certificate_sign inactive_certificate_sign

#print axioms family_reaches_of_node_bounds
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
