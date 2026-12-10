module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryGerm

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

def HasUpperGerm (r : ℂ → ℂ) (x : ℝ) : Prop :=
  ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧ ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z

noncomputable def boundaryValue (r : ℂ → ℂ) (x : ℝ) : ℂ := by
  classical
  exact if hx : HasUpperGerm r x then (Classical.choose hx) x else 0

theorem boundaryValue_eq {r F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x : ℂ))
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z) : boundaryValue r x = F x := by
  have hx : HasUpperGerm r x := ⟨F,hF,he⟩
  rw [boundaryValue, dif_pos hx]
  obtain ⟨hG,heG⟩ := Classical.choose_spec hx
  have hFG : F =ᶠ[𝓝 (x : ℂ)] Classical.choose hx := by
    apply analytic_upper_germ_unique hF hG
    filter_upwards [he,heG] with z hzF hzG
    intro hz
    exact (hzF hz).symm.trans (hzG hz)
  exact hFG.self_of_nhds.symm

noncomputable def upperExtension (r : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if 0 < z.im then r z else boundaryValue r z.re

theorem upperExtension_upper (r : ℂ → ℂ) {z : ℂ} (hz : 0 < z.im) : upperExtension r z = r z :=
  if_pos hz

theorem upperExtension_germ {r F : ℂ → ℂ} {x : ℝ} (hF : AnalyticAt ℂ F (x : ℂ))
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z) :
    ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → upperExtension r z = F z := by
  filter_upwards [hF.eventually_analyticAt,he.eventually_nhds,he] with z hFz hez he0
  intro hz
  by_cases hp : 0 < z.im
  · rw [upperExtension_upper r hp]
    exact he0 hp
  · have hzi : z.im = 0 := le_antisymm (le_of_not_gt hp) hz
    have hcoe : ((z.re : ℝ) : ℂ) = z := Complex.ext (by simp) (by simp [hzi])
    rw [upperExtension,if_neg hp]
    have hb := boundaryValue_eq (r := r) (F := F) (x := z.re)
      (by simpa only [hcoe] using hFz) (by simpa only [hcoe] using hez)
    simpa only [hcoe] using hb

theorem upperExtension_real_germ {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0)
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrr : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∃ F : ℂ → ℂ, AnalyticAt ℂ F (x : ℂ) ∧
      ∀ᶠ z in 𝓝 (x : ℂ), 0 ≤ z.im → upperExtension r z = F z := by
  obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I hx hx0 r hr hrr
  exact ⟨F,hF,upperExtension_germ hF he⟩

#print axioms boundaryValue_eq
#print axioms upperExtension_real_germ

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

