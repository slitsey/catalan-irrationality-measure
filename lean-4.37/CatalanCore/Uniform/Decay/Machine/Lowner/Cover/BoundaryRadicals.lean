module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover.RealRadical

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

open Complex Set Polynomial

namespace Data

noncomputable def realProjection (d : Data) (j : ℝ) : ℝ := d.ξ + (d.η/2)*(j-j⁻¹)

@[simp] theorem z_ofReal (d : Data) (j : ℝ) : d.z (j : ℂ) = (d.realProjection j : ℂ) := by
  simp [z, projection, realProjection]

noncomputable def piExtension (d : Data) (J : ℝ) (z : ℂ) : ℂ :=
  eval d.P z * realRadicalExtension 1 J z * realRadicalExtension d.e J z

noncomputable def rootsExtension (d : Data) (J : ℝ) (z : ℂ) : ℂ :=
  (d.roots.map fun r : ℝ => realRadicalExtension r J z).prod

noncomputable def yExtension (d : Data) (J : ℝ) (w : ℂ) : ℂ :=
  (Real.sqrt d.A : ℂ) * eval d.H (d.z w) * tipRoot d.η w * d.rootsExtension J (d.z w)

noncomputable def phaseExpExtension (d : Data) (J : ℝ) (w : ℂ) : ℂ :=
  (eval d.N (d.z w) + d.yExtension J w) / d.piExtension J (d.z w)

theorem piExtension_analyticAt (d : Data) (J : ℝ) (h1 : J ≠ 1) (he : J ≠ d.e) :
    AnalyticAt ℂ (d.piExtension J) (J : ℂ) := by
  have hp : AnalyticAt ℂ (fun z => eval d.P z) (J : ℂ) :=
    (Polynomial.differentiable (d.P.map (algebraMap ℝ ℂ))).analyticAt _
  exact (hp.mul (realRadicalExtension_analyticAt 1 J h1)).mul
    (realRadicalExtension_analyticAt d.e J he)

theorem rootsExtension_analyticAt (d : Data) (J : ℝ)
    (hr : ∀ r ∈ d.roots, J ≠ r) : AnalyticAt ℂ (d.rootsExtension J) (J : ℂ) := by
  unfold rootsExtension
  generalize d.roots = rs at *
  revert hr
  induction rs with
  | nil => intro hr; simp only [List.map_nil, List.prod_nil]; exact analyticAt_const
  | cons r rs ih =>
    intro hr
    simp only [List.map_cons, List.prod_cons]
    exact (realRadicalExtension_analyticAt r J (hr r (by simp))).mul
      (ih (fun s hs => hr s (by simp [hs])))

theorem piExtension_ne_zero (d : Data) (J : ℝ)
    (hp : eval d.P (J : ℂ) ≠ 0) (h1 : J ≠ 1) (he : J ≠ d.e) :
    d.piExtension J (J : ℂ) ≠ 0 := by
  exact mul_ne_zero (mul_ne_zero hp (realRadicalExtension_ne_zero 1 J (by exact_mod_cast h1)))
    (realRadicalExtension_ne_zero d.e J (by exact_mod_cast he))

theorem piExtension_eq (d : Data) (J : ℝ) {z : ℂ} (hz : 0 < z.im) :
    d.piExtension J z = eval d.P z * Complex.sqrt (z-1) * Complex.sqrt (z-d.e) := by
  simp only [piExtension, realRadicalExtension_eq 1 J hz, realRadicalExtension_eq d.e J hz,
    Complex.ofReal_one]

theorem rootsExtension_eq (d : Data) (J : ℝ) {z : ℂ} (hz : 0 < z.im) :
    d.rootsExtension J z = (d.roots.map fun r : ℝ => Complex.sqrt (z-(r : ℂ))).prod := by
  unfold rootsExtension
  congr 1
  apply List.map_congr_left
  intro r hr
  exact realRadicalExtension_eq r J hz

theorem phaseExpExtension_eq (d : Data) (hη : 0 < d.η) (J : ℝ) {w : ℂ} (hw : w ∈ upper) :
    d.phaseExpExtension J w = d.phaseExp w := by
  have hz := projection_mem_upper d.ξ hη hw
  change 0 < (d.z w).im at hz
  simp only [phaseExpExtension, phaseExp, yExtension, y, rootsExtension_eq d J hz,
    realRoots, piExtension_eq d J hz, piValue]

#print axioms piExtension_analyticAt
#print axioms rootsExtension_analyticAt
#print axioms phaseExpExtension_eq

end Data

end CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

