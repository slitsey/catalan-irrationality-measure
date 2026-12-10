module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Component
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Integral
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open MeasureTheory Set Complex
open CatalanCore.Uniform.Decay.CurveSign

theorem component_disk_bounds (component : Component) {z centre : ℂ} {error : ℝ}
    (h : ‖z-centre‖ ≤ error) :
    component.value centre-error ≤ component.value z ∧
      component.value z ≤ component.value centre+error := by
  cases component with
  | realPart =>
    have hs := abs_le.mp ((Complex.abs_re_le_norm (z-centre)).trans h)
    simp only [Complex.sub_re] at hs
    simpa only [Component.value] using
      (show centre.re-error ≤ z.re ∧ z.re ≤ centre.re+error by constructor <;> linarith [hs.1,hs.2])
  | imaginaryPart =>
    have hs := abs_le.mp ((Complex.abs_im_le_norm (z-centre)).trans h)
    simp only [Complex.sub_im] at hs
    simpa only [Component.value] using
      (show centre.im-error ≤ z.im ∧ z.im ≤ centre.im+error by constructor <;> linarith [hs.1,hs.2])
  | negativeRealPart =>
    have hs := abs_le.mp ((Complex.abs_re_le_norm (z-centre)).trans h)
    simp only [Complex.sub_re] at hs
    change -centre.re-error ≤ -z.re ∧ -z.re ≤ -centre.re+error
    constructor <;> linarith [hs.1,hs.2]

/-- One partition-to-leaf enclosure theorem for real, imaginary and L leaves.
The packed arithmetic soundness supplies the piece disks and rational target
inclusion; the finite/infinity factory supplies the actual integrand. -/
theorem partition_leaf_contains {n : ℕ} (leaf : Lowner.Numbers.Box.ValueLeaf n)
    (d : Lowner.CoverAux.Data) (x : Fin n → ℝ) (target : RatInterval)
    (a : ℕ → ℝ) (N : ℕ) (centres : ℕ → ℂ) (errors : ℕ → ℝ)
    (ha0 : a 0=0) (haN : a N=1)
    (hint : ∀ k < N,IntervalIntegrable
      (fun t => (leafData leaf d x).numerator t/
        ((leafData leaf d x).denominator t*(leafData leaf d x).radical t)) volume (a k) (a (k+1)))
    (herr : ∀ k < N,‖(∫ t in a k..a (k+1),(leafData leaf d x).numerator t/
        ((leafData leaf d x).denominator t*(leafData leaf d x).radical t))-centres k‖ ≤ errors k)
    (hlow : (target.lo : ℝ) ≤ (leafComponent leaf).value (∑ k ∈ Finset.range N,centres k)-
      ∑ k ∈ Finset.range N,errors k)
    (hhigh : (leafComponent leaf).value (∑ k ∈ Finset.range N,centres k)+
      (∑ k ∈ Finset.range N,errors k) ≤ (target.hi : ℝ)) :
    target.Contains (leafIntegral leaf d x) := by
  have hp := partition_error_Ioo a N centres errors ha0 haN hint herr
  have hb := component_disk_bounds (leafComponent leaf) hp
  exact ⟨hlow.trans hb.1,hb.2.trans hhigh⟩

#print axioms component_disk_bounds
#print axioms partition_leaf_contains
end CatalanCore.Uniform.Decay.Machine.Direct
