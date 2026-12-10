module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelGerm
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.ModelOrders

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Matrix Set Bornology CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem CurveData.domain_end_order {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {p : ℝ × (Fin 4 → ℝ)} (hp : p ∈ C.toEnds.endOrder)
    (hpU : (p.1 : ℂ) ∈ X.domain) : p = (-1, ![0, 1/2, -1/2, 0]) := by
  have hlow : C.uL < p.1 := by simpa using hpU.2.1
  have hhigh : p.1 < C.cb := by simpa using hpU.2.2
  obtain ⟨hu, hc, hc0, hs, hs12, hs21, hm, hm12⟩ := C.order
  simp only [Ends.endOrder, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first | rfl | (simp only [Prod.fst] at hlow hhigh; linarith)

/-- Each row of the explicit limiting model satisfies the full local limiting problem. -/
theorem CurveData.model_type {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {κ : ℂ} (hκ : ‖κ‖ = 1) (t : ℂ) (o : Offset P)
    (parity : Fin 2) (r : Fin 4) :
    ModelRowOn C.toEnds ((offset P o).n : ℤ) X.domain (weights P o parity κ t)
      (fun a z => physicalModel (offset P o) (sign P o parity) κ X.H z r a) := by
  have hsign : ‖sign P o parity‖ = 1 := by simp [sign, norm_zpow]
  constructor
  · intro a z hz
    have ha := physicalModel_analyticAt (offset P o) (sign P o parity) κ
      (X.analytic z (X.domain_subset hz.1)).2.1 (X.coefficient_ne z (X.domain_subset hz.1))
      (X.negative_re z (X.domain_subset hz.1)) hz.2
    exact (analyticAt_matrix_entry ha r a).differentiableAt.differentiableWithinAt
  · intro I x hx hxU a
    exact X.model_jump hκ t o parity hx hxU r a
  · intro p hp hpU a
    have he := X.domain_end_order hp hpU
    subst p
    simp only [Prod.fst, Prod.snd, Complex.ofReal_neg, Complex.ofReal_one]
    obtain ⟨B, hB, horders⟩ := physicalModel_orders (offset P o)
      (X.analytic (-1) X.center).2.1 (X.coefficient_ne (-1) X.center)
    refine ⟨B, ?_⟩
    filter_upwards [horders] with z hz
    intro him
    have hh := hz him (sign P o parity) κ hsign hκ r a
    fin_cases a <;> simpa [sub_neg_eq_add] using hh
  · intro hz
    have hh := X.negative_re 0 (X.domain_subset hz)
    norm_num at hh
  · intro hU
    have hcompl := isBounded_def.mp X.domain_bounded
    have he : (∅ : Set ℂ) ∈ cobounded ℂ := by
      simpa only [inter_compl_self] using inter_mem hU hcompl
    exact False.elim (Filter.empty_notMem (cobounded ℂ) he)

#print axioms CurveData.model_type

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
