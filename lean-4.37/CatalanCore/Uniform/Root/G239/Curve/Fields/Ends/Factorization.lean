module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Marking
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Divided
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Ends.QuarticBounds

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.EndsProof

open Filter Topology Set Polynomial CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem upper_sheets_injective {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {z : ℂ} (hz : 0 < z.im) (hnb : ¬ IsBranchValue d z) :
    Function.Injective (fun k : Fin 4 => y k z) := by
  have hopen : IsOpen {z : ℂ | 0 < z.im} := isOpen_lt continuous_const Complex.continuous_im
  intro i j hij
  change y i z = y j z at hij
  by_contra hne
  have hGy : d.Gy (y i z) z ≠ 0 := fun hh => hnb ⟨y i z,hy.quartic i z hz,hh⟩
  have hiA := (hy.y_holo i).analyticOnNhd hopen
  have hjA := (hy.y_holo j).analyticOnNhd hopen
  have hR : ContinuousAt (fun w : ℂ => d.dividedQuartic (y i w) (y j w) w) z := by
    simpa only [Function.comp_def,id_eq] using d.continuous_dividedQuartic.continuousAt.comp
      ((hiA z hz).continuousAt.prodMk ((hjA z hz).continuousAt.prodMk continuousAt_id))
  have hR0 : d.dividedQuartic (y i z) (y j z) z ≠ 0 := by
    rw [← hij,AlgebraicData.divided_same]
    exact hGy
  have hRn := hR.eventually (isOpen_ne.mem_nhds hR0)
  have hEq : y i =ᶠ[𝓝 z] y j := by
    filter_upwards [hopen.mem_nhds hz,hRn] with w hw hRw
    have hd := d.sub_G_eq_divided (y i w) (y j w) w
    rw [hy.quartic i w hw,hy.quartic j w hw,sub_self] at hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp hd.symm).resolve_right hRw)
  have hall := hiA.eqOn_of_preconnected_of_eventuallyEq hjA
    (convex_halfSpace_im_gt 0).isPreconnected hz hEq
  exact SheetFields.not_identically_equal h hy hne (fun w hw => hall hw)

theorem not_branch_below_node {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {z : ℂ} (hz : 0 < z.im) (hw : z.im < d.w.im) :
    ¬ IsBranchValue d z := by
  have hn (x : ℝ) : z ≠ (x : ℂ) := by intro he; have hh := congrArg Complex.im he; simp at hh; linarith
  have hz0 : z ≠ 0 := by simpa using hn 0
  have hz1 : z ≠ 1 := by simpa using hn 1
  have hzm : z ≠ -1 := by simpa using hn (-1)
  intro hb
  rcases (h.branch_locus z hz0 hz1 hzm).mp hb with he | he | he | he | he | he | he | he | he
  all_goals have hh := congrArg Complex.im he
  all_goals (try simp only [Complex.ofReal_im,Complex.star_def,Complex.conj_im] at hh)
  all_goals linarith [h.w_im]

theorem upper_quartic_factorization {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    {z : ℂ} (hz : 0 < z.im) (hw : z.im < d.w.im) :
    d.GPolynomial z = C (z ^ 3 * (z - 1) ^ 3 * (z + 1)) *
      ∏ k : Fin 4, (X - C (y k z)) := by
  have hi := upper_sheets_injective h hy hz (not_branch_below_node h hz hw)
  have hn (x : ℝ) : z ≠ (x : ℂ) := by intro he; have hh := congrArg Complex.im he; simp at hh; linarith
  have hdeg := h.degree z (by simpa using hn 0) (by simpa using hn 1) (by simpa using hn (-1))
  have hdvd : (∏ k : Fin 4, (X - C (y k z))) ∣ d.GPolynomial z := by
    apply Finset.prod_dvd_of_coprime
    · intro i hi' j hj' hij
      exact pairwise_coprime_X_sub_C hi hij
    · intro k hk
      exact dvd_iff_isRoot.mpr (hy.quartic k z hz)
  have he := eq_leadingCoeff_mul_of_monic_of_dvd_of_natDegree_le
    (monic_prod_X_sub_C (fun k : Fin 4 => y k z) Finset.univ) hdvd (by simpa [hdeg])
  rw [← Polynomial.coeff_natDegree,hdeg,quartic_coefficient_four] at he
  exact he

end CatalanCore.Uniform.Root.G239.Curve.EndsProof
