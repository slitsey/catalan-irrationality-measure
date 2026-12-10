module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ReferencePhase
public import CatalanCore.Uniform.Decay.Machine.RH.Signs.Adapted

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set MeasureTheory CatalanMeasure.Parametric

set_option maxHeartbeats 1200000 in
theorem row_band_reference {P : Parameters} (hP : Admissible P) (C : Curve P) :
    ∀ᶠ z : ℂ in 𝓝 (C.m₂ : ℂ), 0 < z.im →
      bandPhase C 0 2 C.m₁ z = bandPhase C 0 2 C.m₂ z := by
  obtain ⟨η,hη,_,hsep,_⟩ := C.exists_band_radius
  have hab := C.order.2.2.2.2.2.2.2.le
  have he (x : ℝ) (hx : x ∈ Icc C.m₁ C.m₂) : C.rowBandPotential η x = 0 := by
    have hx1 : 1 < x := lt_of_lt_of_le C.order.2.2.2.2.2.2.1 hx.1
    rw [C.rowBandPotential_real (by linarith) (by linarith)
      (hsep x hx).1.le (hsep x hx).2.le]
    exact C.rowPhase_eq_zero_right_closed hP x hx
  have hbase : C.rowBandPotential η C.m₁ = C.rowBandPotential η C.m₂ := by
    rw [he C.m₁ ⟨le_rfl,hab⟩,he C.m₂ ⟨hab,le_rfl⟩]
  exact correctedPotential_reference_germ
    ((C.g_cont 0).sub (C.g_cont 2)) hη hab C.end_m₁.1 C.end_m₂.1
    (C.y_holo 0) (C.y_holo 2) (fun _ hz => by simpa only [Pi.sub_def,Complex.ofReal_neg] using C.hasDerivAt_row_difference hz) hsep hbase

set_option maxHeartbeats 1200000 in
theorem column_band_reference {P : Parameters} (C : Curve P) :
    ∀ᶠ z : ℂ in 𝓝 (C.s₂ : ℂ), 0 < z.im →
      bandPhase C 2 3 C.s₁ z = bandPhase C 2 3 C.s₂ z := by
  obtain ⟨η,hη,_,_,hsep⟩ := C.exists_band_radius
  have hab := C.order.2.2.2.2.1.le
  have he (x : ℝ) (hx : x ∈ Icc C.s₁ C.s₂) : C.columnBandPotential η x = 0 := by
    rw [C.columnBandPotential_real
      ⟨lt_of_lt_of_le C.order.2.2.2.1 hx.1,lt_of_le_of_lt hx.2 C.order.2.2.2.2.2.1⟩
      (hsep x hx).1.le (hsep x hx).2.le]
    exact C.colPhase_eq_zero_on_band x hx
  have hbase : C.columnBandPotential η C.s₁ = C.columnBandPotential η C.s₂ := by
    rw [he C.s₁ ⟨le_rfl,hab⟩,he C.s₂ ⟨hab,le_rfl⟩]
  exact correctedPotential_reference_germ
    ((C.g_cont 2).sub (C.g_cont 3)) hη hab C.end_s₁.1 C.end_s₂.1
    (C.y_holo 2) (C.y_holo 3) (fun _ hz => by simpa only [Pi.sub_def,Complex.ofReal_zero] using C.hasDerivAt_column_difference hz) hsep hbase

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd



