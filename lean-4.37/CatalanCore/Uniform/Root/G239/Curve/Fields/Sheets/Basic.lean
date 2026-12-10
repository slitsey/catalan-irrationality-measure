module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Implicit

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets

open Filter Topology Set Complex Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

attribute [local fun_prop] analyticAt_fst analyticAt_snd

theorem quartic_analytic {P : Parameters} (d : AlgebraicData P) (p : ℂ × ℂ) :
    AnalyticAt ℂ (fun v : ℂ × ℂ => d.G v.2 v.1) p := by
  simp only [AlgebraicData.G, AlgebraicData.GPolynomial, AlgebraicData.N2,
    AlgebraicData.N3, AlgebraicData.N4, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X]
  fun_prop

theorem quartic_conjugation {P : Parameters} (d : AlgebraicData P) (y z : ℂ) :
    star (d.G y z) = d.G (star y) (star z) := by
  simp [AlgebraicData.G, AlgebraicData.GPolynomial, AlgebraicData.N2,
    AlgebraicData.N3, AlgebraicData.N4, map_add, map_sub, map_mul, map_pow]

theorem upper_ne_real {z : ℂ} (hz : 0 < z.im) (x : ℝ) : z ≠ (x : ℂ) := by
  intro he
  simp only [he, Complex.ofReal_im, lt_self_iff_false] at hz

theorem upper_simple {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {z y : ℂ} (hz : 0 < z.im) (hw : z ≠ d.w)
    (hy : d.G y z = 0) : d.Gy y z ≠ 0 := by
  intro hGy
  have hb := (h.branch_locus z (upper_ne_real hz 0) (upper_ne_real hz 1)
    (by simpa only [Complex.ofReal_neg, Complex.ofReal_one] using upper_ne_real hz (-1))).mp ⟨y, hy, hGy⟩
  rcases hb with heq | heq | heq | heq | heq | heq | heq | heq | heq
  · exact upper_ne_real hz e.uL heq
  · exact upper_ne_real hz e.cb heq
  · exact upper_ne_real hz e.s₁ heq
  · exact upper_ne_real hz e.s₂ heq
  · exact upper_ne_real hz e.m₁ heq
  · exact upper_ne_real hz e.m₂ heq
  · exact upper_ne_real hz d.ca heq
  · exact hw heq
  · have hi : z.im = -d.w.im := by rw [heq]; rfl
    linarith [h.w_im]

theorem quartic_local_root {P : Parameters} (d : AlgebraicData P) {z y : ℂ}
    (hy : d.G y z = 0) (hs : d.Gy y z ≠ 0) :
    ∃ f : ℂ → ℂ, AnalyticAt ℂ f z ∧ f z = y ∧
      (∀ᶠ t in 𝓝 z, d.G (f t) t = 0) ∧
      ∀ᶠ v : ℂ × ℂ in 𝓝 (z, y), d.G v.2 v.1 = 0 ↔ f v.1 = v.2 := by
  apply exists_analytic_root (quartic_analytic d (z, y)) hy
  simpa only [AlgebraicData.G, AlgebraicData.Gy, Polynomial.deriv] using hs

#print axioms quartic_local_root
#print axioms upper_simple

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets
