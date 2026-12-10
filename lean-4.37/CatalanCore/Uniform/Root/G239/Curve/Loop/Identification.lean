module

public import CatalanCore.Uniform.Root.G239.Curve.Sheet

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set

/-- One interior label identifies a whole-path approximation with the given sheet. -/
theorem sheet_eq_of_one_interior_label
    (Q : ℝ → ℂ → ℂ) (v u y : ℝ → ℂ) (r : ℝ) (s₀ : ℝ)
    (hs₀ : s₀ ∈ Ioo (0:ℝ) 1)
    (hv : ContinuousOn v (Icc (0:ℝ) 1)) (hu : ContinuousOn u (Icc (0:ℝ) 1))
    (hy : ContinuousOn y (Ioo (0:ℝ) 1))
    (hinterior : ∀ s ∈ Icc (0:ℝ) 1, ‖u s-v s‖ < r)
    (hroot : ∀ s ∈ Ioo (0:ℝ) 1, Q s (y s) = 0)
    (hunique : ∀ s ∈ Icc (0:ℝ) 1, ∀ z, Q s z = 0 → ‖z-v s‖ ≤ r → z=u s)
    (hlabel : ‖y s₀-v s₀‖ ≤ r) : ∀ s ∈ Ioo (0:ℝ) 1, y s=u s := by
  let S := Ioo (0:ℝ) 1
  letI : PreconnectedSpace S := Subtype.preconnectedSpace isPreconnected_Ioo
  have hv' : Continuous (fun s : S => v s) :=
    continuousOn_iff_continuous_domRestrict.mp (hv.mono Ioo_subset_Icc_self)
  have hu' : Continuous (fun s : S => u s) :=
    continuousOn_iff_continuous_domRestrict.mp (hu.mono Ioo_subset_Icc_self)
  have hy' : Continuous (fun s : S => y s) := continuousOn_iff_continuous_domRestrict.mp hy
  have hstart : y s₀=u s₀ := hunique s₀ (Ioo_subset_Icc_self hs₀) _ (hroot s₀ hs₀) hlabel
  have hh := CatalanCore.Uniform.Root.G239.Curve.sheet_eq_of_one_point
    (fun (s : S) z => Q s z) (fun (s : S) => v s) (fun (s : S) => u s)
    (fun (s : S) => y s) r (⟨s₀,hs₀⟩ : S) hv' hu' hy'
    (fun s => hinterior s (Ioo_subset_Icc_self s.property))
    (fun s => hroot s s.property)
    (fun s z hz hd => hunique s (Ioo_subset_Icc_self s.property) z hz hd) hstart
  intro s hs
  exact hh ⟨s,hs⟩

#print axioms sheet_eq_of_one_interior_label
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
