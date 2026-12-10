module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Collision

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem interval_ne_endpoints (e : Ends) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) :
    x ≠ e.uL ∧ x ≠ e.cb ∧ x ≠ e.s₁ ∧ x ≠ e.s₂ ∧ x ≠ e.m₁ ∧ x ≠ e.m₂ ∧ x ≠ -1 ∧ x ≠ 1 := by
  rcases e.order with ⟨hu,hcb,hc0,hs0,hs,hs1,hm1,hm⟩
  fin_cases I <;> simp [Ends.interval] at hx

  all_goals refine ⟨?_,?_,?_,?_,?_,?_,?_,?_⟩ <;> intro he <;> subst x <;> linarith

theorem QuarticRegular.not_branch_real {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I)
    (hx0 : x ≠ 0) (hxca : x ≠ d.ca) : ¬ IsBranchValue d x := by
  obtain ⟨hu,hcb,hs1,hs2,hm1,hm2,hn1,hp1⟩ := interval_ne_endpoints e I hx
  have hz0 : (x : ℂ) ≠ 0 := by exact_mod_cast hx0
  have hz1 : (x : ℂ) ≠ 1 := by exact_mod_cast hp1
  have hzn1 : (x : ℂ) ≠ -1 := by exact_mod_cast hn1
  intro hb
  rcases (h.branch_locus x hz0 hz1 hzn1).mp hb with he | he | he | he | he | he | he | he | he
  · exact hu (Complex.ofReal_inj.mp he)
  · exact hcb (Complex.ofReal_inj.mp he)
  · exact hs1 (Complex.ofReal_inj.mp he)
  · exact hs2 (Complex.ofReal_inj.mp he)
  · exact hm1 (Complex.ofReal_inj.mp he)
  · exact hm2 (Complex.ofReal_inj.mp he)
  · exact hxca (Complex.ofReal_inj.mp he)
  · have hi := congrArg Complex.im he
    have hw : d.w.im=0 := by simpa only [Complex.ofReal_im] using hi.symm
    linarith [h.w_im]
  · have hi := congrArg Complex.im he
    have hw : (star d.w).im=0 := by simpa only [Complex.ofReal_im] using hi.symm
    have hc : (star d.w).im = -d.w.im := by
      rw [← starRingEnd_apply]
      exact Complex.conj_im _
    rw [hc] at hw
    linarith [h.w_im]

theorem SheetFields.interval_ne {P : Parameters} {d : AlgebraicData P} {e : Ends}
    {y : Fin 4 → ℂ → ℂ} (h : QuarticRegular d e) (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    {i j : Fin 4} (hne : i ≠ j) : y i x ≠ y j x :=
  SheetFields.trace_ne_of_not_branch h hy I hx hx0 hne (h.not_branch_real I hx hx0 hxca)

#print axioms SheetFields.interval_ne
end CatalanCore.Uniform.Root.G239.Curve
