module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.BoundaryTransfer

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Metric Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_germ_quartic {P : Parameters} (d : AlgebraicData P) {r F : ℂ → ℂ} {x : ℝ}
    (hF : AnalyticAt ℂ F (x : ℂ))
    (he : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → r z = F z)
    (hroot : ∀ z, 0 < z.im → d.G (r z) z = 0) :
    ∀ᶠ z in 𝓝 (x : ℂ), d.G (F z) z = 0 := by
  have hpair : AnalyticAt ℂ (fun z => (z,F z)) (x : ℂ) := analyticAt_id.prod hF
  have hGF : AnalyticAt ℂ (fun z => d.G (F z) z) (x : ℂ) :=
    (quartic_analytic d (x,F x)).comp (f := fun z => (z,F z)) hpair
  apply analytic_upper_germ_unique hGF analyticAt_const
  filter_upwards [he] with z hz
  intro hzim
  rw [← hz hzim]
  exact hroot z hzim

theorem boundaryValue_quartic {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0)
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrr : ∀ z, 0 < z.im → d.G (r z) z = 0) : d.G (boundaryValue r x) x = 0 := by
  obtain ⟨F,hF,he⟩ := exists_upper_boundary_germ h I hx hx0 r hr hrr
  rw [boundaryValue_eq hF he]
  exact (boundary_germ_quartic d hF he hrr).self_of_nhds

theorem boundaryValue_conjugate_root {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0)
    (r : ℂ → ℂ) (hr : AnalyticOnNhd ℂ r {z | 0 < z.im})
    (hrr : ∀ z, 0 < z.im → d.G (r z) z = 0) : d.G (star (boundaryValue r x)) x = 0 := by
  have he := congrArg star (boundaryValue_quartic h I hx hx0 r hr hrr)
  rw [quartic_conjugation] at he
  simpa only [Complex.star_def,Complex.conj_ofReal,map_zero] using he

#print axioms boundaryValue_quartic
#print axioms boundaryValue_conjugate_root

theorem boundaryValue_injective_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ)
    (hya : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hyquartic : ∀ k z, 0 < z.im → d.G (y k z) z = 0)
    (hyinjective : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca) :
    Function.Injective (fun k => boundaryValue (y k) x) := by
  choose F hF he using fun k => exists_upper_boundary_germ h I hx hx0 (y k) (hya k) (hyquartic k)
  have hroot (k : Fin 4) : ∀ᶠ z in 𝓝 (x : ℂ), d.G (F k z) z = 0 :=
    boundary_germ_quartic d (hF k) (he k) (hyquartic k)
  have hsep := real_interval_separable h I hx hx0 hxca
  intro i j hij
  have heq : F i x = F j x := by
    simpa only [boundaryValue_eq (hF i) (he i),boundaryValue_eq (hF j) (he j)] using hij
  have hGy : d.Gy (F i x) x ≠ 0 := by
    have ha : Polynomial.aeval (F i x) (d.GPolynomial x) = 0 := by
      simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.G] using (hroot i).self_of_nhds
    have hb := hsep.aeval_derivative_ne_zero ha
    simpa only [Polynomial.coe_aeval_eq_eval,AlgebraicData.Gy] using hb
  have hFG := root_germ_unique d (hF i).continuousAt (hF j).continuousAt heq (hroot i) (hroot j) hGy
  have hall : ∀ᶠ z in 𝓝 (x : ℂ), 0 < z.im → y i z = y j z := by
    filter_upwards [he i,he j,hFG] with z hi hj hfg
    intro hz
    exact (hi hz).trans (hfg.trans (hj hz).symm)
  obtain ⟨R,hR,hball⟩ := Metric.eventually_nhds_iff_ball.mp hall
  obtain ⟨z,hz,hzim,hzw⟩ := real_ball_upper_point x h.w_im hR
  exact hyinjective z hzim hzw (hball z hz hzim)

theorem boundary_conjugate_index_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (y : Fin 4 → ℂ → ℂ)
    (hya : ∀ k, AnalyticOnNhd ℂ (y k) {z : ℂ | 0 < z.im})
    (hyquartic : ∀ k z, 0 < z.im → d.G (y k z) z = 0)
    (hyinjective : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun k => y k z))
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca) (i : Fin 4) :
    ∃! j : Fin 4, star (boundaryValue (y i) x) = boundaryValue (y j) x := by
  have hinj := boundaryValue_injective_core h y hya hyquartic hyinjective I hx hx0 hxca
  obtain ⟨_,_,_,_,_,_,h1,hm⟩ := interval_away_ends e I hx
  have hex := quartic_roots_exhaust d x (fun k => boundaryValue (y k) x)
    (h.degree x (by exact_mod_cast hx0) (by exact_mod_cast h1) (by exact_mod_cast hm)) hinj
    (fun k => boundaryValue_quartic h I hx hx0 (y k) (hya k) (hyquartic k))
  obtain ⟨j,hj⟩ := (hex _).mp (boundaryValue_conjugate_root h I hx hx0 (y i) (hya i) (hyquartic i))
  refine ⟨j,hj.symm,?_⟩
  intro j' hj'
  exact hinj (hj'.symm.trans hj.symm)

theorem boundaryValue_injective {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca) :
    Function.Injective (fun k => boundaryValue (y k) x) :=
  boundaryValue_injective_core h y hy.analytic hy.quartic hy.injective I hx hx0 hxca

theorem boundary_conjugate_index {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : UpperFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca) (i : Fin 4) :
    ∃! j : Fin 4, star (boundaryValue (y i) x) = boundaryValue (y j) x :=
  boundary_conjugate_index_core h y hy.analytic hy.quartic hy.injective I hx hx0 hxca i

#print axioms boundaryValue_injective_core
#print axioms boundary_conjugate_index_core
#print axioms boundaryValue_injective
#print axioms boundary_conjugate_index

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

