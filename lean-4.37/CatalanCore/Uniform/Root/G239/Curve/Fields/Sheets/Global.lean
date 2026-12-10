module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.RootCovering

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem continuousRoot_analytic {P : Parameters} (d : AlgebraicData P) {U : Set ℂ}
    (hU : IsOpen U) {r : ℂ → ℂ} (hr : ContinuousOn r U)
    (hroot : ∀ z ∈ U, d.G (r z) z = 0) (hs : ∀ z ∈ U, d.Gy (r z) z ≠ 0) :
    AnalyticOnNhd ℂ r U := by
  intro z hz
  obtain ⟨g, hga, _, _, huniq⟩ := quartic_local_root d (hroot z hz) (hs z hz)
  have hc := hr.continuousAt (hU.mem_nhds hz)
  have he := (tendsto_id.prodMk_nhds hc).eventually huniq
  apply hga.congr
  filter_upwards [he, hU.mem_nhds hz] with t ht htU
  exact ht.mp (hroot t htU)

noncomputable def extendRoot (U : Set ℂ) (r : U → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if hz : z ∈ U then r ⟨z, hz⟩ else 0

theorem extendRoot_coe (U : Set ℂ) (r : U → ℂ) (z : U) : extendRoot U r z = r z := by
  simp only [extendRoot, dif_pos z.property]

theorem extendRoot_continuousOn {U : Set ℂ} {r : U → ℂ} (hr : Continuous r) :
    ContinuousOn (extendRoot U r) U := by
  rw [continuousOn_iff_continuous_restrict]
  have he : U.domRestrict (extendRoot U r) = r := by
    funext z
    exact extendRoot_coe U r z
  rw [he]
  exact hr

theorem exists_regular_branch {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {U : Set ℂ} [SimplyConnectedSpace U] (hU : IsOpen U)
    (hReg : ∀ z ∈ U, 0 < z.im ∧ z ≠ d.w) (z₀ : U) {y₀ : ℂ} (hy₀ : d.G y₀ z₀ = 0) :
    ∃ r : ℂ → ℂ, AnalyticOnNhd ℂ r U ∧ r z₀ = y₀ ∧ ∀ z ∈ U, d.G (r z) z = 0 := by
  letI : LocallyPathConnectedSpace U := hU.locallyPathConnectedSpace
  let E := {q : U × ℂ // d.G q.2 q.1 = 0}
  let p : E → U := fun q => q.val.1
  have hcov : IsCoveringMap p := quartic_root_covering h hReg
  let e₀ : E := ⟨(z₀, y₀), hy₀⟩
  obtain ⟨F, hF, _⟩ := hcov.existsUnique_continuousMap_lifts (ContinuousMap.id U) z₀ e₀ rfl
  let r : U → ℂ := fun z => (F z).val.2
  have hrc : Continuous r := continuous_snd.comp (continuous_subtypeVal.comp F.continuous)
  have hrr : ∀ z : U, d.G (r z) z = 0 := by
    intro z
    have hp : (F z).val.1 = z := congrFun hF.2 z
    have hh := (F z).property
    simpa only [hp] using hh
  have hr₀ : r z₀ = y₀ := congrArg (fun q : E => q.val.2) hF.1
  have hroot : ∀ z ∈ U, d.G (extendRoot U r z) z = 0 := by
    intro z hz
    simpa only [extendRoot, dif_pos hz] using hrr ⟨z, hz⟩
  refine ⟨extendRoot U r, continuousRoot_analytic d hU (extendRoot_continuousOn hrc) hroot ?_, ?_, hroot⟩
  · intro z hz
    exact upper_simple h (hReg z hz).1 (hReg z hz).2 (hroot z hz)
  · simpa only [extendRoot_coe] using hr₀

#print axioms exists_regular_branch

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
