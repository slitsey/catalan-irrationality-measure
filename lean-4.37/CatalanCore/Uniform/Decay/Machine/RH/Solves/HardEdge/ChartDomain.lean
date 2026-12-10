module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.CurveData

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Set Topology Bornology CatalanMeasure.Parametric

/-- A symmetric restriction lying only over the two real intervals adjacent to minus one. -/
def CurveData.domain {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) : Set ℂ :=
  X.U ∩ (star ⁻¹' X.U) ∩ {z : ℂ | C.uL < z.re ∧ z.re < C.cb}

theorem CurveData.domain_open {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    IsOpen X.domain := by
  exact (X.open_set.inter (X.open_set.preimage continuous_star)).inter
    ((isOpen_lt continuous_const Complex.continuous_re).inter
      (isOpen_lt Complex.continuous_re continuous_const))

theorem CurveData.domain_center {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    (-1 : ℂ) ∈ X.domain := by
  refine ⟨⟨X.center, ?_⟩, ?_⟩
  · simpa using X.center
  · simpa using And.intro C.order.1 C.order.2.1

theorem CurveData.domain_subset {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    X.domain ⊆ X.U := fun _ hz => hz.1.1

theorem CurveData.domain_reflected {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {z : ℂ} (hz : z ∈ X.domain) : star z ∈ X.domain := by
  refine ⟨⟨hz.1.2, ?_⟩, ?_⟩
  · simpa using hz.1.1
  · simpa [Complex.star_def] using hz.2

theorem CurveData.domain_bounded {P : Parameters} {C : Curve P} {D : Lenses} (X : CurveData C D) :
    IsBounded X.domain := X.bounded.subset X.domain_subset

theorem CurveData.domain_intervals {P : Parameters} {C : Curve P} {D : Lenses}
    (X : CurveData C D) {I : Fin 9} {x : ℝ} (hx : x ∈ C.interval I)
    (hxd : (x : ℂ) ∈ X.domain) : I = 1 ∨ I = 2 := by
  have hlow : C.uL < x := by simpa using hxd.2.1
  have hhigh : x < C.cb := by simpa using hxd.2.2
  obtain ⟨hu, hc, hc0, hs, hs12, hs21, hm, hm12⟩ := C.order
  fin_cases I <;> simp_all [Ends.interval] <;> linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
