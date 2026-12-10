module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Blowup
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Quadratic

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric

theorem nodeBlowup_deriv {P : Parameters} (d : AlgebraicData P) (z y r : ℂ) :
    deriv (fun v : ℂ => nodeBlowup d z y (0, v)) r = d.Gyt y z + d.Gyy y z * r := by
  have he : (fun v : ℂ => nodeBlowup d z y (0, v)) =
      fun v => (d.Gtt y z + 2 * d.Gyt y z * v + d.Gyy y z * v ^ 2) / 2 := by
    funext v
    have hh := nodeBlowup_tangent d z y v
    linear_combination hh / 2
  rw [he]
  have hd := (((hasDerivAt_const r (d.Gtt y z)).add
    ((hasDerivAt_id r).const_mul (2 * d.Gyt y z))).add
      (((hasDerivAt_id r).pow 2).const_mul (d.Gyy y z))).div_const 2
  have hd' : HasDerivAt
      (fun v : ℂ => (d.Gtt y z + 2 * d.Gyt y z * v + d.Gyy y z * v ^ 2) / 2)
      (d.Gyt y z + d.Gyy y z * r) r := by
    convert hd using 1
    · funext v
      simp only [Pi.add_apply, Pi.pow_apply, id_eq]
    · norm_num [id_eq] <;> ring
  exact hd'.deriv

theorem node_branch {P : Parameters} (d : AlgebraicData P) {z y r : ℂ}
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0)
    (hr : d.Gyy y z * r ^ 2 + 2 * d.Gyt y z * r + d.Gtt y z = 0)
    (hs : d.Gyy y z * r + d.Gyt y z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ f 0 = y ∧ HasDerivAt f r 0 ∧
      ∀ᶠ t in 𝓝 (0 : ℂ), d.G (f t) (z + t) = 0 := by
  have hB0 : nodeBlowup d z y (0, r) = 0 := by
    have hh := nodeBlowup_tangent d z y r
    linear_combination (hh + hr) / 2
  have hBs : deriv (fun v : ℂ => nodeBlowup d z y (0, v)) r ≠ 0 := by
    rw [nodeBlowup_deriv, add_comm]
    exact hs
  obtain ⟨v, hva, hv0, hroot, _⟩ := exists_analytic_root (nodeBlowup_analytic d z y (0, r)) hB0 hBs
  refine ⟨fun t => y + t * v t, analyticAt_const.add (analyticAt_id.mul hva), by simp, ?_, ?_⟩
  · simpa only [hv0, id_eq, Pi.mul_apply, one_mul, zero_mul, add_zero] using
      (((hasDerivAt_id (0 : ℂ)).mul hva.differentiableAt.hasDerivAt).const_add y)
  · filter_upwards [hroot] with t ht
    rw [nodeBlowup_identity d hG hGy hGt t (v t), ht, mul_zero]

theorem ordinary_node_branches {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0)
    (hyy : d.Gyy y z ≠ 0) (hH : d.Gyy y z * d.Gtt y z - (d.Gyt y z) ^ 2 ≠ 0) :
    ∃ f g : ℂ → ℂ, AnalyticAt ℂ f 0 ∧ AnalyticAt ℂ g 0 ∧ f 0 = y ∧ g 0 = y ∧
      deriv f 0 ≠ deriv g 0 ∧ ∀ᶠ t in 𝓝 (0 : ℂ), d.G (f t) (z + t) = 0 ∧ d.G (g t) (z + t) = 0 := by
  obtain ⟨r, s, hrs, hr, hs, hrd, hsd⟩ := two_simple_tangents (d.Gyy y z) (d.Gyt y z) (d.Gtt y z) hyy hH
  obtain ⟨f, hfa, hf0, hfd, hfr⟩ := node_branch d hG hGy hGt hr hrd
  obtain ⟨g, hga, hg0, hgd, hgr⟩ := node_branch d hG hGy hGt hs hsd
  exact ⟨f, g, hfa, hga, hf0, hg0, by simpa only [hfd.deriv, hgd.deriv] using hrs, hfr.and hgr⟩

#print axioms ordinary_node_branches

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
