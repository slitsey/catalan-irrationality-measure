module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.QuarticBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_sheets_bounded {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {a : ℝ} (ha0 : a ≠ 0) (ha1 : a ≠ 1) (ham : a ≠ -1) :
    ∃ A > (0 : ℝ), ∀ᶠ z : ℂ in 𝓝[{z : ℂ | 0 < z.im}] (a : ℂ), ∀ k : Fin 4, ‖y k z‖ ≤ A := by
  have ha0C : (a : ℂ) ≠ 0 := by exact_mod_cast ha0
  have ha1C : (a : ℂ) ≠ 1 := by exact_mod_cast ha1
  have hamC : (a : ℂ) ≠ -1 := by exact_mod_cast ham
  obtain ⟨A,hA,hb⟩ := quartic_roots_bounded h ha0C ha1C hamC
  refine ⟨A,hA,?_⟩
  filter_upwards [hb.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with z hz him k
  exact hz (y k z) (hy.quartic k z him)

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
