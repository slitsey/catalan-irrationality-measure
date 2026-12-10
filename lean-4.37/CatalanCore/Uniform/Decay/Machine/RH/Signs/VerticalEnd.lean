module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Vertical
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.OneSided
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.EndLimit

@[expose] public section

set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH

open Set Filter Topology Complex
open CatalanMeasure.Parametric

theorem eventually_add_mem_Ioo {a b : ℝ} (hab : a < b) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), a + t ∈ Ioo a b := by
  filter_upwards [Ioo_mem_nhdsGT (sub_pos.mpr hab)] with t ht
  exact ⟨lt_add_of_pos_right a ht.1, by linarith [ht.2]⟩
namespace Curve
variable {P : Parameters} (C : Curve P)

theorem hasDerivAt_vertical_lensPhase_inside (e : ℝ) {t : ℝ} (ht : 0 < t)
    (hsl : ((e : ℂ) + (t : ℂ) * I + Beta.sqUpper ((e : ℂ) + (t : ℂ) * I)) /
      ((e : ℂ) + Beta.sqUpper e) ∈ slitPlane) :
    HasDerivAt (fun s : ℝ => C.lensPhase ((e : ℂ) + (s : ℂ) * I))
      (-(C.y 1 ((e : ℂ) + (t : ℂ) * I) - C.y 0 ((e : ℂ) + (t : ℂ) * I)).im) t := by
  let q : ℝ → ℂ := fun s => (e : ℂ) + (s : ℂ) * I
  have hq : HasDerivAt q I t := by
    convert (Complex.ofRealCLM.hasDerivAt.const_mul I).const_add (e : ℂ) using 1
    · ext s
      simp [q, mul_comm]
    · simp
  have hd := C.hasDerivAt_lensPrimitive e (show 0 < (q t).im by simpa [q] using ht) hsl
  have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt t (hd.scomp t hq)
  have hreal : HasDerivAt (fun s : ℝ => (C.lensPrimitive e (q s)).re)
      (-(C.y 1 (q t) - C.y 0 (q t)).im) t := by
    convert hh using 1
    · rfl
    · simp [Complex.mul_re]
  apply hreal.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioi.mem_nhds ht] with s hs
  exact (C.re_lensPrimitive e (show 0 ≤ (q s).im by simpa [q] using hs.le)).symm

theorem eventually_hasDerivAt_vertical_lensPhase (e : ℝ) :
    ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      HasDerivAt (fun s : ℝ => C.lensPhase ((e : ℂ) + (s : ℂ) * I))
        (-(C.y 1 ((e : ℂ) + (t : ℂ) * I) - C.y 0 ((e : ℂ) + (t : ℂ) * I)).im) t := by
  have hT : Tendsto (fun t : ℝ => (e : ℂ) + (t : ℂ) * I) (𝓝[>] (0 : ℝ)) (𝓝 (e : ℂ)) := by
    have h0 : Tendsto (fun t : ℝ => (e : ℂ) + (t : ℂ) * I) (𝓝 (0 : ℝ)) (𝓝 (e : ℂ)) := by
      have hc : ContinuousAt (fun t : ℝ => (e : ℂ) + (t : ℂ) * I) 0 := by fun_prop
      simpa using hc.tendsto
    exact h0.mono_left nhdsWithin_le_nhds
  filter_upwards [hT.eventually (eventually_lensPrimitive_log_ratio e), self_mem_nhdsWithin] with t ht hpos
  exact C.hasDerivAt_vertical_lensPhase_inside e hpos ht

/-- The lens phase has zero inward derivative at a simple row end. -/
theorem hasDerivWithinAt_vertical_lensPhase_simple_end {e : ℝ}
    (hmeet : MeetAt (1 / 2) e (C.y 0) (C.y 2)) (hpole : PoleAt 0 e (C.y 1))
    (hreal : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (C.y 0 ((e : ℂ) + t) + C.y 2 ((e : ℂ) + t)).im = 0 ∧
      (C.y 1 ((e : ℂ) + t)).im = 0) :
    HasDerivWithinAt (fun t : ℝ => C.lensPhase ((e : ℂ) + (t : ℂ) * I)) 0 (Ici 0) 0 := by
  let q : ℝ → ℂ := fun t => (e : ℂ) + (t : ℂ) * I
  have hqC : Continuous q := by dsimp [q]; fun_prop
  have hmap : MapsTo q (Ici (0 : ℝ)) {z | 0 ≤ z.im} := by
    intro t ht
    simpa [q] using ht
  have hf : ContinuousWithinAt (fun t : ℝ => C.lensPhase (q t)) (Ici 0) 0 := by
    simpa only [Function.comp_def] using
      (C.continuousOn_lensPhase (q 0) (by simp [q])).comp (f := q) hqC.continuousAt.continuousWithinAt hmap
  exact hasDerivWithinAt_endpoint_of_tendsto hf (C.eventually_hasDerivAt_vertical_lensPhase e)
    (simple_end_vertical_im_limit hmeet hpole hreal)

/-- Reality of the sum of the meeting row sheets and of their spectator on every exterior interval. -/
theorem real_trace_row_sheets {J : Fin 9} {x : ℝ} (hx : x ∈ C.interval J) (hx0 : x ≠ 0)
    (hJ : J = 0 ∨ J = 1 ∨ J = 6 ∨ J = 7 ∨ J = 8) :
    (C.y 0 x + C.y 2 x).im = 0 ∧ (C.y 1 x).im = 0 := by
  have h₀ := congrArg Complex.im (C.y_real J x hx hx0 0).2
  have h₁ := congrArg Complex.im (C.y_real J x hx hx0 1).2
  have h₂ := congrArg Complex.im (C.y_real J x hx hx0 2).2
  rcases hJ with rfl | rfl | rfl | rfl | rfl <;>
    simp [Ends.sheet, Equiv.swap_apply_def] at h₀ h₁ h₂ <;>
    constructor <;> (try simp only [Complex.add_im]) <;> linarith

theorem hasDerivWithinAt_vertical_lensPhase_uL :
    HasDerivWithinAt (fun t : ℝ => C.lensPhase ((C.uL : ℂ) + (t : ℂ) * I)) 0 (Ici 0) 0 := by
  apply C.hasDerivWithinAt_vertical_lensPhase_simple_end C.end_uL.1 C.end_uL.2.1
  filter_upwards [eventually_add_mem_Ioo C.order.1] with t ht
  have hx : C.uL + t ∈ C.interval 1 := by simpa [Ends.interval] using ht
  simpa only [Complex.ofReal_add] using C.real_trace_row_sheets hx (by linarith [ht.2]) (Or.inr (Or.inl rfl))

theorem hasDerivWithinAt_vertical_lensPhase_m₁ :
    HasDerivWithinAt (fun t : ℝ => C.lensPhase ((C.m₁ : ℂ) + (t : ℂ) * I)) 0 (Ici 0) 0 := by
  apply C.hasDerivWithinAt_vertical_lensPhase_simple_end C.end_m₁.1 C.end_m₁.2.1
  filter_upwards [eventually_add_mem_Ioo C.order.2.2.2.2.2.2.2] with t ht
  have hx : C.m₁ + t ∈ C.interval 7 := by simpa [Ends.interval] using ht
  simpa only [Complex.ofReal_add] using C.real_trace_row_sheets hx
    (by linarith [ht.1, C.order.2.2.2.2.2.2.1]) (Or.inr (Or.inr (Or.inr (Or.inl rfl))))

theorem hasDerivWithinAt_vertical_lensPhase_m₂ :
    HasDerivWithinAt (fun t : ℝ => C.lensPhase ((C.m₂ : ℂ) + (t : ℂ) * I)) 0 (Ici 0) 0 := by
  apply C.hasDerivWithinAt_vertical_lensPhase_simple_end C.end_m₂.1 C.end_m₂.2.1
  filter_upwards [self_mem_nhdsWithin] with t ht
  have htpos : 0 < t := ht
  have hx : C.m₂ + t ∈ C.interval 8 := by simpa [Ends.interval] using (show C.m₂ < C.m₂ + t by linarith)
  simpa only [Complex.ofReal_add] using C.real_trace_row_sheets hx
    (by linarith [C.order.2.2.2.2.2.2.1, C.order.2.2.2.2.2.2.2]) (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

end Curve
end CatalanCore.Uniform.Decay.Machine.RH



