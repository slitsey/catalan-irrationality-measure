module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Marking
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Divided

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set Metric CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem SheetFields.simple_trace_ne {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) {i j : Fin 4}
    (hne : i ≠ j) (hGy : d.Gy (y i x) x ≠ 0) : y i x ≠ y j x := by
  intro heq
  obtain ⟨F,hF,hFi⟩ := (hy.y_real I x hx hx0 i).1
  obtain ⟨G,hG,hGj⟩ := (hy.y_real I x hx hx0 j).1
  have hFx : F x = y i x := ((mem_of_mem_nhds hFi) (by simp)).symm
  have hGx : G x = y j x := ((mem_of_mem_nhds hGj) (by simp)).symm
  have hR : ContinuousAt (fun z : ℂ => d.dividedQuartic (F z) (G z) z) (x : ℂ) := by
    simpa only [Function.comp_def,id_eq] using d.continuous_dividedQuartic.continuousAt.comp
      (hF.continuousAt.prodMk (hG.continuousAt.prodMk continuousAt_id))
  have hR0 : d.dividedQuartic (F x) (G x) x ≠ 0 := by
    rw [hFx,hGx,← heq,AlgebraicData.divided_same]
    exact hGy
  have hRn := hR.eventually (isOpen_ne.mem_nhds hR0)
  have hlocal : ∀ᶠ z : ℂ in 𝓝 (x : ℂ), 0 < z.im → y i z = y j z := by
    filter_upwards [hFi,hGj,hRn] with z hFz hGz hRz hz
    have hf : d.G (F z) z = 0 := by rw [← hFz hz.le]; exact hy.quartic i z hz
    have hg : d.G (G z) z = 0 := by rw [← hGz hz.le]; exact hy.quartic j z hz
    have hd := d.sub_G_eq_divided (F z) (G z) z
    rw [hf,hg,sub_self] at hd
    have he : F z = G z := sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hRz)
    rw [hFz hz.le,hGz hz.le]
    exact he
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hlocal
  let z0 : ℂ := (x : ℂ)+(r/2 : ℝ)*Complex.I
  have hz0 : 0 < z0.im := by
    have hh : z0.im = r/2 := by simp [z0]
    rw [hh]
    linarith
  have hz0b : z0 ∈ Metric.ball (x : ℂ) r := by
    change dist z0 (x : ℂ) < r
    have he : z0-(x : ℂ) = (r/2 : ℝ)*Complex.I := by dsimp [z0]; ring
    rw [dist_eq_norm,he,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos (by linarith : 0 < r/2)]
    linarith
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  have hU : Metric.ball (x : ℂ) r ∩ {z : ℂ | 0 < z.im} ∈ 𝓝 z0 :=
    (isOpen_ball.inter hopen).mem_nhds ⟨hz0b,hz0⟩
  have hEq : y i =ᶠ[𝓝 z0] y j := by
    filter_upwards [hU] with z hz
    exact hball hz.1 hz.2
  have hiA := (hy.y_holo i).analyticOnNhd hopen
  have hjA := (hy.y_holo j).analyticOnNhd hopen
  have hall := hiA.eqOn_of_preconnected_of_eventuallyEq hjA
    (convex_halfSpace_im_gt 0).isPreconnected hz0 hEq
  exact SheetFields.not_identically_equal h hy hne (fun z hz => hall hz)

theorem SheetFields.trace_collision_is_branch {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) {i j : Fin 4}
    (hne : i ≠ j) (heq : y i x = y j x) : IsBranchValue d x := by
  refine ⟨y i x,hy.quartic_real I hx hx0 i,?_⟩
  by_contra hGy
  exact SheetFields.simple_trace_ne h hy I hx hx0 hne hGy heq

theorem SheetFields.trace_ne_of_not_branch {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) {i j : Fin 4}
    (hne : i ≠ j) (hnb : ¬ IsBranchValue d x) : y i x ≠ y j x :=
  fun he => hnb (SheetFields.trace_collision_is_branch h hy I hx hx0 hne he)

#print axioms SheetFields.trace_collision_is_branch
end CatalanCore.Uniform.Root.G239.Curve
