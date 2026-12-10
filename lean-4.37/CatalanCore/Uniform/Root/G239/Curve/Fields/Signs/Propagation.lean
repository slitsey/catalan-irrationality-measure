module

public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Boundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.PhaseSign

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve
open Filter Topology Set
open CatalanCore.Uniform.Decay.Machine.RH

theorem SheetFields.trace_im_eq_zero {P : CatalanMeasure.Parametric.Parameters}
    {d : AlgebraicData P} {e : Ends} {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4)
    (hk : Ends.sheet I k = k) : (y k x).im = 0 := by
  have hh := (hy.y_real I x hx hx0 k).2
  rw [hk] at hh
  have hi := congrArg Complex.im hh
  simp only [Complex.conj_im] at hi
  linarith

theorem SheetFields.trace_im_ne_zero {P : CatalanMeasure.Parametric.Parameters}
    {d : AlgebraicData P} {e : Ends} {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {x : ℝ} (hx : x ∈ e.interval I) (hx0 : x ≠ 0) (k : Fin 4)
    (hne : y k x ≠ y (Ends.sheet I k) x) : (y k x).im ≠ 0 := by
  intro hi
  apply hne
  have hs : (starRingEnd ℂ) (y k x) = y k x := by
    apply Complex.ext <;> simp [hi]
  exact hs.symm.trans (hy.y_real I x hx hx0 k).2

theorem SheetFields.positive_trace_im {P : CatalanMeasure.Parametric.Parameters}
    {d : AlgebraicData P} {e : Ends} {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J) (hJI : J ⊆ e.interval I)
    (hJ0 : ∀ x ∈ J, x ≠ 0) (k : Fin 4)
    (hne : ∀ x ∈ J, y k x ≠ y (Ends.sheet I k) x)
    {q : ℝ} (hq : q ∈ J) (hp : 0 < (y k q).im) : ∀ x ∈ J, 0 < (y k x).im := by
  apply CatalanCore.Uniform.Decay.Machine.Lowner.Band.positive_on_preconnected_of_nonzero hJ
    (fun x hx => (Complex.continuous_im.continuousAt.comp (hy.trace_continuousAt I (hJI hx) (hJ0 x hx) k)).continuousWithinAt)
    (fun x hx => hy.trace_im_ne_zero I (hJI hx) (hJ0 x hx) k (hne x hx)) hq hp

theorem SheetFields.positive_trace_gap {P : CatalanMeasure.Parametric.Parameters}
    {d : AlgebraicData P} {e : Ends} {y : Fin 4 → ℂ → ℂ} (hy : SheetFields P d e y)
    (I : Fin 9) {J : Set ℝ} (hJ : IsPreconnected J) (hJI : J ⊆ e.interval I)
    (hJ0 : ∀ x ∈ J, x ≠ 0) (j k : Fin 4) (hj : Ends.sheet I j = j) (hk : Ends.sheet I k = k)
    (hne : ∀ x ∈ J, y k x ≠ y j x)
    {q : ℝ} (hq : q ∈ J) (hp : (y j q).re < (y k q).re) :
    ∀ x ∈ J, (y j x).re < (y k x).re := by
  have hc : ContinuousOn (fun x : ℝ => (y k x).re-(y j x).re) J := by
    intro x hx
    exact ((Complex.continuous_re.continuousAt.comp (hy.trace_continuousAt I (hJI hx) (hJ0 x hx) k)).sub
      (Complex.continuous_re.continuousAt.comp (hy.trace_continuousAt I (hJI hx) (hJ0 x hx) j))).continuousWithinAt
  have hn : ∀ x ∈ J, (y k x).re-(y j x).re ≠ 0 := by
    intro x hx he
    apply hne x hx
    apply Complex.ext
    · exact sub_eq_zero.mp he
    · rw [hy.trace_im_eq_zero I (hJI hx) (hJ0 x hx) k hk,
        hy.trace_im_eq_zero I (hJI hx) (hJ0 x hx) j hj]
  have hh := CatalanCore.Uniform.Decay.Machine.Lowner.Band.positive_on_preconnected_of_nonzero
    hJ hc hn hq (sub_pos.mpr hp)
  intro x hx
  exact sub_pos.mp (hh x hx)

#print axioms SheetFields.positive_trace_im
#print axioms SheetFields.positive_trace_gap
end CatalanCore.Uniform.Root.G239.Curve

