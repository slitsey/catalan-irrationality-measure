module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Collision

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

 theorem SheetFields.simple_upper_ne {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {x : ℂ} (hx : 0 < x.im) {i j : Fin 4} (hne : i ≠ j) (hGy : d.Gy (y i x) x ≠ 0) :
    y i x ≠ y j x := by
  intro heq
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hi := (hy.y_holo i).differentiableAt (hopen.mem_nhds hx)
  have hj := (hy.y_holo j).differentiableAt (hopen.mem_nhds hx)
  have hR : ContinuousAt (fun z : ℂ => d.dividedQuartic (y i z) (y j z) z) x := by
    simpa only [Function.comp_def,id_eq] using d.continuous_dividedQuartic.continuousAt.comp
      (hi.continuousAt.prodMk (hj.continuousAt.prodMk continuousAt_id))
  have hR0 : d.dividedQuartic (y i x) (y j x) x ≠ 0 := by
    rw [← heq,d.divided_same]; exact hGy
  have hlocal : y i =ᶠ[𝓝 x] y j := by
    filter_upwards [hR.eventually (isOpen_ne.mem_nhds hR0),hopen.mem_nhds hx] with z hRz hz
    have hd := d.sub_G_eq_divided (y i z) (y j z) z
    rw [hy.quartic i z hz,hy.quartic j z hz,sub_self] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hRz)
  have hall := ((hy.y_holo i).analyticOnNhd hopen).eqOn_of_preconnected_of_eventuallyEq
    ((hy.y_holo j).analyticOnNhd hopen) (convex_halfSpace_im_gt 0).isPreconnected hx hlocal
  exact SheetFields.not_identically_equal h hy hne (fun z hz => hall hz)

 theorem QuarticRegular.not_branch_upper {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {x : ℂ} (hx : 0 < x.im) (hxw : x ≠ d.w) : ¬ IsBranchValue d x := by
  have hreal (r : ℝ) : x ≠ (r : ℂ) := by
    intro he; have hi := congrArg Complex.im he
    simp only [Complex.ofReal_im] at hi
    linarith
  intro hb
  rcases (h.branch_locus x (by simpa using hreal 0) (by simpa using hreal 1)
    (by simpa using hreal (-1))).mp hb with he | he | he | he | he | he | he | he | he
  · exact hreal e.uL he
  · exact hreal e.cb he
  · exact hreal e.s₁ he
  · exact hreal e.s₂ he
  · exact hreal e.m₁ he
  · exact hreal e.m₂ he
  · exact hreal d.ca he
  · exact hxw he
  · have hi := congrArg Complex.im he
    have hc : (star d.w).im = -d.w.im := by
      rw [← starRingEnd_apply]; exact Complex.conj_im _
    rw [hc] at hi
    linarith [h.w_im]

 theorem SheetFields.upper_injective {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    {x : ℂ} (hx : 0 < x.im) (hxw : x ≠ d.w) : Function.Injective (fun k => y k x) := by
  intro i j heq
  by_contra hne
  have hGy : d.Gy (y i x) x ≠ 0 := by
    intro hg
    exact h.not_branch_upper hx hxw ⟨y i x,hy.quartic i x hx,hg⟩
  exact SheetFields.simple_upper_ne h hy hx hne hGy heq

#print axioms SheetFields.upper_injective
end CatalanCore.Uniform.Root.G239.Curve
