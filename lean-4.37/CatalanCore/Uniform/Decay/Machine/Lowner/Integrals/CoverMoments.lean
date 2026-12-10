module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.Cubic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set CoverAux

/-- The general second primitive of Cover's actual marked potential. -/
noncomputable def coverSecond (d : Data) (Θ : ℂ→ℂ) : ℂ→ℂ :=
  primitive (fun w=>d.potential Θ w*zPrime d.η w)

 theorem coverSecond_hasDerivAt (d : Data) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    {w : ℂ} (hw : w∈upper) : HasDerivAt (coverSecond d Θ) (d.potential Θ w*zPrime d.η w) w := by
  apply hasDerivAt_primitive _ hw
  intro v hv
  exact ((d.potential_hasDerivAt hΘ hv).differentiableAt.mul (zPrime_differentiable d.η hv)).differentiableWithinAt

@[simp] theorem coverSecond_tip (d : Data) (Θ : ℂ→ℂ) : coverSecond d Θ I=0 := primitive_I _

noncomputable def firstMomentPrimitive (d : Data) (Θ : ℂ→ℂ) (q : ℂ) (w : ℂ) : ℂ :=
  (q-d.z w)*Θ w+d.potential Θ w
noncomputable def secondMomentPrimitive (d : Data) (Θ : ℂ→ℂ) (q : ℂ) (w : ℂ) : ℂ :=
  (q-d.z w)^2*Θ w/2+(q-d.z w)*d.potential Θ w+coverSecond d Θ w

 theorem firstMomentPrimitive_hasDerivAt (d : Data) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (q : ℂ) {w : ℂ} (hw : w∈upper) :
    HasDerivAt (firstMomentPrimitive d Θ q) ((q-d.z w)*deriv Θ w) w := by
  have hz : HasDerivAt d.z (zPrime d.η w) w := hasDerivAt_projection d.ξ d.η hw
  have ht := (hΘ.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt
  have hp := ((hz.const_sub q).fun_mul ht).fun_add (d.potential_hasDerivAt hΘ hw)
  convert hp using 1
  · rfl
  · ring

 theorem secondMomentPrimitive_hasDerivAt (d : Data) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (q : ℂ) {w : ℂ} (hw : w∈upper) :
    HasDerivAt (secondMomentPrimitive d Θ q) ((q-d.z w)^2*deriv Θ w/2) w := by
  have hz : HasDerivAt d.z (zPrime d.η w) w := hasDerivAt_projection d.ξ d.η hw
  have ht := (hΘ.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt
  have hW := d.potential_hasDerivAt hΘ hw
  have hp := ((((hz.const_sub q).pow 2).fun_mul ht).div_const 2).fun_add
    ((hz.const_sub q).fun_mul hW)
  have hs := hp.fun_add (coverSecond_hasDerivAt d hΘ hw)
  convert hs using 1
  · rfl
  · simp only [Pi.pow_apply]
    ring

 theorem firstMomentPrimitive_tip (d : Data) {Θ : ℂ→ℂ} (hΘ0 : Θ I=0) (q : ℂ) :
    firstMomentPrimitive d Θ q I=0 := by simp [firstMomentPrimitive,hΘ0]
 theorem secondMomentPrimitive_tip (d : Data) {Θ : ℂ→ℂ} (hΘ0 : Θ I=0) (q : ℂ) :
    secondMomentPrimitive d Θ q I=0 := by simp [secondMomentPrimitive,hΘ0]

 theorem firstMomentPrimitive_comp_hasDerivAt (d : Data) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (q : ℂ) {δ : ℝ→ℂ} {v : ℂ} {t : ℝ}
    (hδ : HasDerivAt δ v t) (hu : δ t∈upper) :
    HasDerivAt (fun s=>firstMomentPrimitive d Θ q (δ s)) ((q-d.z (δ t))*deriv Θ (δ t)*v) t := by
  simpa only [Function.comp_def,smul_eq_mul,mul_comm] using
    (firstMomentPrimitive_hasDerivAt d hΘ q hu).scomp t hδ

 theorem secondMomentPrimitive_comp_hasDerivAt (d : Data) {Θ : ℂ→ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (q : ℂ) {δ : ℝ→ℂ} {v : ℂ} {t : ℝ}
    (hδ : HasDerivAt δ v t) (hu : δ t∈upper) :
    HasDerivAt (fun s=>secondMomentPrimitive d Θ q (δ s)) ((q-d.z (δ t))^2*deriv Θ (δ t)*v/2) t := by
  convert (secondMomentPrimitive_hasDerivAt d hΘ q hu).scomp t hδ using 1
  · rfl
  · simp only [smul_eq_mul]
    ring

#print axioms coverSecond_hasDerivAt
#print axioms firstMomentPrimitive_hasDerivAt
#print axioms secondMomentPrimitive_hasDerivAt
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
