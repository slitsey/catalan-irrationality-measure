module
public import CatalanCore.Uniform.Root.G239.Curve.RealRootRank
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Filter Topology Set Complex CatalanMeasure.Parametric

theorem roots_eventually_equal {P : Parameters} (d : AlgebraicData P) {α : Type*} {l : Filter α}
    {b r s : α → ℂ} {z y : ℂ} (hb : Tendsto b l (𝓝 z))
    (hr : Tendsto r l (𝓝 y)) (hs : Tendsto s l (𝓝 y))
    (hroot : d.G y z = 0) (hsimple : d.Gy y z ≠ 0)
    (hrr : ∀ᶠ a in l, d.G (r a) (b a) = 0)
    (hss : ∀ᶠ a in l, d.G (s a) (b a) = 0) : ∀ᶠ a in l, r a = s a := by
  exact RealRootRankCore.roots_eventually_equal d hb hr hs hroot hsimple hrr hss

theorem real_root_germ_real {P : Parameters} (d : AlgebraicData P) {x : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f (x : ℂ)) (hroot : ∀ᶠ z in 𝓝 (x : ℂ), d.G (f z) z = 0)
    (hs : d.Gy (f x) x ≠ 0) (hreal : (f x).im = 0) :
    ∀ᶠ t : ℝ in 𝓝 x, (f t).im = 0 := by
  exact RealRootRankCore.real_root_germ_real d hf hroot hs hreal

theorem real_root_germ_reality_stable {P : Parameters} (d : AlgebraicData P) {x : ℝ} {f : ℂ → ℂ}
    (hf : ContinuousAt f (x : ℂ)) (hroot : ∀ᶠ z in 𝓝 (x : ℂ), d.G (f z) z = 0)
    (hs : d.Gy (f x) x ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝 x, (f t).im = 0 ↔ (f x).im = 0 := by
  exact RealRootRankCore.real_root_germ_reality_stable d hf hroot hs

theorem order_eventually_stable {α : Type*} {l : Filter α} {f g : α → ℝ} {a b : ℝ}
    (hf : Tendsto f l (𝓝 a)) (hg : Tendsto g l (𝓝 b)) (hne : a ≠ b) :
    ∀ᶠ t in l, f t < g t ↔ a < b := by
  exact RealRootRankCore.order_eventually_stable hf hg hne

end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
