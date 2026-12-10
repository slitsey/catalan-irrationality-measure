module
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.BoundaryCounting
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
open Set Complex CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH

theorem boundary_all_real_of_count_four_core {P : Parameters} {d : AlgebraicData P} {e : Ends}
    (h : QuarticRegular d e) (r : Fin 4 → ℂ → ℂ)
    (hra : ∀ i, AnalyticOnNhd ℂ (r i) {z | 0 < z.im})
    (hrq : ∀ i z, 0 < z.im → d.G (r i z) z=0)
    (hri : ∀ z, 0 < z.im → z ≠ d.w → Function.Injective (fun i => r i z))
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (hxca : x ≠ d.ca)
    (hfour : (![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I=4) :
    ∀ i, (boundaryValue (r i) x).im=0 := by
  have hc := boundary_real_index_count h r hra hrq hri I hx hx0 hxca
  rw [hfour] at hc
  have hA : {i : Fin 4 | (boundaryValue (r i) x).im=0}=Set.univ :=
    (Set.eq_univ_iff_ncard _).mpr (by simpa using hc)
  intro i
  change i ∈ {i : Fin 4 | (boundaryValue (r i) x).im=0}
  rw [hA]
  trivial

#print axioms boundary_all_real_of_count_four_core
end CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked
