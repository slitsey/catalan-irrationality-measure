module

public import CatalanCore.Uniform.Root.G239.Curve.FamilyBranchChoice
public import CatalanCore.Uniform.Root.G239.Curve.PhysicalReality

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open Polynomial AlgebraicData

noncomputable def nodeTriple (a : ℝ) (w : ℂ) : Fin 3 → ℂ := ![(a : ℂ),w,star w]

theorem upper_ne_real (w : ℂ) (hw : 0<w.im) (a : ℝ) : w≠(a : ℂ) := by
  intro he
  have hi := congrArg Complex.im he
  simp only [Complex.ofReal_im] at hi
  linarith

theorem lower_conj_ne_real (w : ℂ) (hw : 0<w.im) (a : ℝ) : star w≠(a : ℂ) := by
  intro he
  have hi := congrArg Complex.im he
  change -w.im=0 at hi
  linarith

theorem nodeTriple_injective (a : ℝ) (w : ℂ) (hw : 0<w.im) : Function.Injective (nodeTriple a w) := by
  have h1 : (a : ℂ)≠w := (upper_ne_real w hw a).symm
  have h2 : (a : ℂ)≠star w := (lower_conj_ne_real w hw a).symm
  have h3 : w≠star w := by
    intro he
    have hi := congrArg Complex.im he
    change w.im= -w.im at hi
    linarith
  intro i j he
  fin_cases i <;> fin_cases j <;> simp_all [nodeTriple]

theorem branchRoot_ne_nodeTriple (t : NodeParameter) (i : Fin 6) (j : Fin 3) :
    (branchRoot t i : ℂ)≠nodeTriple (familyData t).ca (familyData t).w j := by
  have hw : 0<(familyData t).w.im := by linarith [familyData_im t]
  fin_cases j
  · intro he
    apply branchRoot_ne_ca t i
    exact Complex.ofReal_injective he
  · exact (upper_ne_real (familyData t).w hw (branchRoot t i)).symm
  · exact (lower_conj_ne_real (familyData t).w hw (branchRoot t i)).symm

theorem nonreal_nopole (z : ℂ) (hz : z.im≠0) : z≠0 ∧ z≠1 ∧ z≠-1 := by
  refine ⟨?_,?_,?_⟩
  all_goals
    intro he
    apply hz
    simp [he]

theorem nodeTriple_nopole (t : NodeParameter) (j : Fin 3) :
    nodeTriple (familyData t).ca (familyData t).w j≠0 ∧
      nodeTriple (familyData t).ca (familyData t).w j≠1 ∧
      nodeTriple (familyData t).ca (familyData t).w j≠-1 := by
  have hw : 0<(familyData t).w.im := by linarith [familyData_im t]
  fin_cases j
  · obtain ⟨hl,hh⟩ := familyData_ca_bounds t
    refine ⟨?_,?_,?_⟩
    all_goals
      intro he
      have hr := congrArg Complex.re he
      norm_num [nodeTriple] at hr
      linarith
  · exact nonreal_nopole _ hw.ne'
  · apply nonreal_nopole
    change -(familyData t).w.im≠0
    exact neg_ne_zero.mpr hw.ne'

theorem nodeTriple_double (t : NodeParameter) (j : Fin 3) :
    (X-C (nodeTriple (familyData t).ca (familyData t).w j))^2 ∣ (familyData t).branchPolynomial := by
  obtain ⟨hr,hry,hrt,hw,hwy,hwt⟩ := familyData_nodes t
  have hp := nodeTriple_nopole t j
  fin_cases j
  · exact (familyData t).branchPolynomial_double_of_node (familyData t).ya _ hp.1 hp.2.1 hp.2.2 hr hry hrt
  · exact (familyData t).branchPolynomial_double_of_node (familyData t).yw _ hp.1 hp.2.1 hp.2.2 hw hwy hwt
  · apply (familyData t).branchPolynomial_double_of_node (star (familyData t).yw) _ hp.1 hp.2.1 hp.2.2
    · change (familyData t).G (star (familyData t).yw) (star (familyData t).w)=0
      rw [G_conj,hw,star_zero]
    · change (familyData t).Gy (star (familyData t).yw) (star (familyData t).w)=0
      rw [Gy_conj,hwy,star_zero]
    · change (familyData t).Gt (star (familyData t).yw) (star (familyData t).w)=0
      rw [Gt_conj,hwt,star_zero]

#print axioms nodeTriple_double

end CatalanCore.Uniform.Root.G239.Curve
