module
public import CatalanCore.Uniform.Decay.Machine.Lowner.CurveIntegrability
public import CatalanCore.Uniform.Decay.Polygon.Path
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory Filter
open CatalanCore.Uniform.Decay.Polygon
open scoped Topology

theorem deriv_affine_tail {γ : ℝ → ℂ} {T : ℝ} {b d : ℂ}
    (htail : ∀ t ≥ T, γ t = b + ((t - T : ℝ) : ℂ) * d) {t : ℝ} (ht : T < t) :
    deriv γ t = d := by
  have he : γ =ᶠ[𝓝 t] (fun u : ℝ => b + ((u - T : ℝ) : ℂ) * d) :=
    (eventually_gt_nhds ht).mono fun u hu => htail u hu.le
  have hd : HasDerivAt (fun u : ℝ => b + ((u - T : ℝ) : ℂ) * d) d t := by
    simpa using (((hasDerivAt_id t).sub_const T).ofReal_comp.mul_const d).const_add b
  exact (hd.congr_of_eventuallyEq he).deriv

/-- Joining a finite arc to an eventual affine ray preserves its exact oriented integral. -/
theorem integral_path_tail {γ : ℝ → ℂ} {f : ℂ → ℂ} {T : ℝ} {b d : ℂ}
    (hT : 0 ≤ T) (htail : ∀ t ≥ T, γ t = b + ((t - T : ℝ) : ℂ) * d)
    (hi : IntervalIntegrable (fun t => f (γ t) * deriv γ t) volume 0 T)
    (hray : IntegrableOn (fun t : ℝ => f (b + (t : ℂ) * d) * d) (Ioi 0)) :
    IntegrableOn (fun t => f (γ t) * deriv γ t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), f (γ t) * deriv γ t) =
      (∫ t in (0 : ℝ)..T, f (γ t) * deriv γ t) + rayInt f b d := by
  have he : EqOn (fun t => f (γ t) * deriv γ t)
      (fun t => f (b + ((t - T : ℝ) : ℂ) * d) * d) (Ioi T) := by
    intro t ht
    exact congrArg₂ (· * ·) (congrArg f (htail t ht.le)) (deriv_affine_tail htail ht)
  have hleft : IntegrableOn (fun t => f (γ t) * deriv γ t) (Ioc 0 T) := hi.1
  have hright : IntegrableOn (fun t => f (γ t) * deriv γ t) (Ioi T) :=
    (integrableOn_Ioi_shift T hray).congr_fun he.symm measurableSet_Ioi
  have hU : Ioi (0 : ℝ) = Ioc 0 T ∪ Ioi T := (Ioc_union_Ioi_eq_Ioi hT).symm
  constructor
  · rw [hU]
    exact hleft.union hright
  · rw [hU, setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi hleft hright,
      setIntegral_congr_fun measurableSet_Ioi he, setIntegral_Ioi_shift (fun u : ℝ => f (b + (u : ℂ) * d) * d) T,
      ← intervalIntegral.integral_of_le hT]
    rfl

end CatalanCore.Uniform.Decay.Machine.Lowner

