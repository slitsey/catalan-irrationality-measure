module

public import CatalanCore.Uniform.Decay.Machine.Lowner.ChargeField.Vertical
public import Mathlib.Analysis.Complex.RealDeriv

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerField
open MeasureTheory Set Filter Topology Complex

def vertical (x y : ℝ) : ℂ := (x : ℂ) + (y : ℂ) * I
@[simp] theorem vertical_re (x y : ℝ) : (vertical x y).re = x := by simp [vertical]
@[simp] theorem vertical_im (x y : ℝ) : (vertical x y).im = y := by simp [vertical]
theorem continuous_vertical (x : ℝ) : Continuous (vertical x) := by unfold vertical; fun_prop
theorem hasDerivAt_vertical (x y : ℝ) : HasDerivAt (vertical x) I y := by
  change HasDerivAt (fun t : ℝ => (x : ℂ) + (t : ℂ) * I) I y
  simpa only [one_mul] using! ((show HasDerivAt (fun t : ℝ => (t : ℂ)) 1 y from by simpa using! ofRealCLM.hasFDerivAt.hasDerivAt).mul_const I).const_add (x : ℂ)

/-- A continuous function vanishing at the top of each vertical line and with zero
real derivative off a closed carrier is zero above the axis. Only a dense set of
countable vertical intersections is required. -/
theorem upper_zero_of_vertical {K : Set ℂ} (hK : IsClosed K) {g : ℂ → ℝ}
    (hg : Continuous g)
    (hd : ∀ z : ℂ, 0 < z.im → z ∉ K → HasFDerivAt g (0 : ℂ →L[ℝ] ℝ) z)
    (hc : Dense {x : ℝ | {y : ℝ | vertical x y ∈ K}.Countable})
    (hinf : ∀ x : ℝ, Tendsto (fun y => g (vertical x y)) atTop (𝓝 0)) :
    ∀ z : ℂ, 0 < z.im → g z = 0 := by
  have hgood : ∀ x : ℝ, {y : ℝ | vertical x y ∈ K}.Countable →
      ∀ y > (0 : ℝ), g (vertical x y) = 0 := by
    intro x hx y hy
    have hec : IsClosed {y : ℝ | vertical x y ∈ K} := hK.preimage (continuous_vertical x)
    have hconst := vertical_constant hec hx (hg.comp (continuous_vertical x)).continuousOn
      (fun t ht htk => by
        have h := (hd (vertical x t) (by simpa using ht) htk).comp_hasDerivAt t
          (hasDerivAt_vertical x t)
        simpa using h)
    have he : (fun t => g (vertical x t)) =ᶠ[atTop] (fun _ => g (vertical x y)) := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      exact (hconst y hy t ht).symm
    have hl : Tendsto (fun t : ℝ => g (vertical x t)) atTop (𝓝 (g (vertical x y))) :=
      tendsto_const_nhds.congr' he.symm
    exact tendsto_nhds_unique hl (hinf x)
  have hall (x y : ℝ) (hy : 0 < y) : g (vertical x y) = 0 := by
    have hclosed : IsClosed {x : ℝ | g (vertical x y) = 0} := by
      apply isClosed_eq _ continuous_const
      apply hg.comp
      unfold vertical
      fun_prop
    exact hc.induction (fun x hx => hgood x hx y hy) hclosed x
  intro z hz
  have he : vertical z.re z.im = z := by apply Complex.ext <;> simp
  simpa only [he] using hall z.re z.im hz

/-- Reflection and continuity extend the upper-half-plane conclusion to the axis
and the lower half-plane. -/
theorem global_zero_of_upper {g : ℂ → ℝ} (hg : Continuous g)
    (hupper : ∀ z : ℂ, 0 < z.im → g z = 0)
    (href : ∀ z : ℂ, g ((starRingEnd ℂ) z) = g z) : ∀ z, g z = 0 := by
  intro z
  rcases lt_trichotomy 0 z.im with hp | hz | hn
  · exact hupper z hp
  · have hclosed : IsClosed {y : ℝ | g (vertical z.re y) = 0} :=
      isClosed_eq (hg.comp (continuous_vertical z.re)) continuous_const
    have hsub : Ioi (0 : ℝ) ⊆ {y : ℝ | g (vertical z.re y) = 0} :=
      fun y hy => hupper _ (by simpa using hy)
    have hzero : (0 : ℝ) ∈ closure (Ioi (0 : ℝ)) := by rw [closure_Ioi]; exact le_rfl
    have he := closure_minimal hsub hclosed hzero
    have heq : vertical z.re 0 = z := by apply Complex.ext <;> simp [← hz]
    change g (vertical z.re 0) = 0 at he
    simpa only [heq] using he
  · rw [← href z]
    exact hupper _ (by simpa using neg_pos.mpr hn)

end CatalanCore.Uniform.Decay.Machine.LownerField
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.upper_zero_of_vertical
#print axioms CatalanCore.Uniform.Decay.Machine.LownerField.global_zero_of_upper
