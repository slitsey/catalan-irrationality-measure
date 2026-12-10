module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.PhysicalNode
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.ResidualRoots
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.LocalNodeBranches

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open CatalanCore.Uniform.Decay.Machine.RH

open Filter Topology Polynomial CatalanMeasure.Parametric

theorem ordinary_node_local_enumeration {P : Parameters} (d : AlgebraicData P) (z y : ℂ)
    (hd : (d.GPolynomial z).natDegree = 4)
    (hG : d.G y z = 0) (hGy : d.Gy y z = 0) (hGt : d.Gt y z = 0)
    (hyy : d.Gyy y z ≠ 0) (hH : d.Gyy y z*d.Gtt y z-(d.Gyt y z)^2 ≠ 0)
    (hsecond : (familyDiscriminant (physicalCoefficients d)).derivative.derivative.eval z ≠ 0) :
    ∃ r : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (r i) z) ∧
      r 0 z = y ∧ r 3 z = y ∧
      (∀ᶠ t in 𝓝 z, ∀ i, d.G (r i t) t = 0) ∧
      ∀ᶠ t in 𝓝[≠] z, Function.Injective (fun i => r i t) := by
  have hF : quarticFamily (physicalCoefficients d) = d.GPolynomial := funext (physicalFamily_eq d)
  obtain ⟨v,u,hvu,hvy,huy,hvroot,huroot⟩ := quartic_node_two_other_roots
    (physicalCoefficients d) z y (by rw [hF]; exact hd)
    (by rw [hF]; exact hG) (by rw [hF]; exact hGy)
    (by rw [hF]; exact hGt) hsecond
  have hvr : d.G v z = 0 := by rw [hF] at hvroot; exact hvroot
  have hur : d.G u z = 0 := by rw [hF] at huroot; exact huroot
  obtain ⟨f,g,hfa,hga,hfw,hgw,hfgder,hfgroot⟩ := ordinary_node_branches_at d
    hG hGy hGt hyy hH
  obtain ⟨F,hFa,hFw,hFroot,_⟩ := quartic_local_root d hvr (physical_node_other_roots_simple d hG hGy hGt hsecond hvy hvr)
  obtain ⟨G,hGa,hGw,hGroot,_⟩ := quartic_local_root d hur (physical_node_other_roots_simple d hG hGy hGt hsecond huy hur)
  let r : Fin 4 → ℂ → ℂ := ![f,F,G,g]
  refine ⟨r,?_,hfw,hgw,?_,?_⟩
  · intro i; fin_cases i
    · exact hfa
    · exact hFa
    · exact hGa
    · exact hga
  · filter_upwards [hfgroot,hFroot,hGroot] with z hfg hFz hGz
    intro i; fin_cases i
    · exact hfg.1
    · exact hFz
    · exact hGz
    · exact hfg.2
  · have h01 : ∀ᶠ z in 𝓝 z, f z ≠ F z :=
      (hfa.continuousAt.ne_iff_eventually_ne hFa.continuousAt).mp (by simpa only [hfw,hFw] using hvy.symm)
    have h02 : ∀ᶠ z in 𝓝 z, f z ≠ G z :=
      (hfa.continuousAt.ne_iff_eventually_ne hGa.continuousAt).mp (by simpa only [hfw,hGw] using huy.symm)
    have h12 : ∀ᶠ z in 𝓝 z, F z ≠ G z :=
      (hFa.continuousAt.ne_iff_eventually_ne hGa.continuousAt).mp (by simpa only [hFw,hGw] using hvu)
    have h13 : ∀ᶠ z in 𝓝 z, F z ≠ g z :=
      (hFa.continuousAt.ne_iff_eventually_ne hga.continuousAt).mp (by simpa only [hFw,hgw] using hvy)
    have h23 : ∀ᶠ z in 𝓝 z, G z ≠ g z :=
      (hGa.continuousAt.ne_iff_eventually_ne hga.continuousAt).mp (by simpa only [hGw,hgw] using huy)
    have h03 := analytic_distinct_derivatives hfa hga hfgder
    filter_upwards [h01.filter_mono nhdsWithin_le_nhds,h02.filter_mono nhdsWithin_le_nhds,
      h12.filter_mono nhdsWithin_le_nhds,h13.filter_mono nhdsWithin_le_nhds,
      h23.filter_mono nhdsWithin_le_nhds,h03] with z hz01 hz02 hz12 hz13 hz23 hz03
    intro i j heq
    fin_cases i <;> fin_cases j <;> simp_all [r]

theorem complex_node_local_enumeration {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) :
    ∃ r : Fin 4 → ℂ → ℂ, (∀ i, AnalyticAt ℂ (r i) d.w) ∧
      r 0 d.w = d.yw ∧ r 3 d.w = d.yw ∧
      (∀ᶠ z in 𝓝 d.w, ∀ i, d.G (r i z) z = 0) ∧
      ∀ᶠ z in 𝓝[≠] d.w, Function.Injective (fun i => r i z) := by
  have hd := h.degree d.w (upper_ne_real h.w_im 0) (upper_ne_real h.w_im 1)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using upper_ne_real h.w_im (-1))
  exact ordinary_node_local_enumeration d d.w d.yw hd h.nodes.2.2.2.1 h.nodes.2.2.2.2.1
    h.nodes.2.2.2.2.2 h.complex_ordinary.1 h.complex_ordinary.2 (physical_discriminant_second_nonzero h)

#print axioms complex_node_local_enumeration

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
