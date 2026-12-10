module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.CurveCoordinate

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

def endpointCentre {P : Parameters} (C : Curve P) : Fin 6 → ℝ :=
  ![C.uL, C.cb, C.s₁, C.s₂, C.m₁, C.m₂]

def activeFirst : Fin 6 → Fin 4 := ![2, 1, 3, 3, 2, 2]
def activeSecond : Fin 6 → Fin 4 := ![0, 0, 2, 2, 0, 0]
def bandRight : Fin 6 → Bool := ![true, true, true, false, true, false]

theorem endpointCentre_regular {P : Parameters} (C : Curve P) (k : Fin 6) :
    endpointCentre C k ≠ -1 ∧ endpointCentre C k ≠ 0 ∧ endpointCentre C k ≠ 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  fin_cases k <;> dsimp [endpointCentre] <;> refine ⟨?_, ?_, ?_⟩ <;> intro h <;> linarith

theorem endpointCentre_meet {P : Parameters} (C : Curve P) (k : Fin 6) :
    MeetAt (1 / 2) (endpointCentre C k) (C.y (activeFirst k)) (C.y (activeSecond k)) := by
  fin_cases k <;> simp only [endpointCentre, activeFirst, activeSecond, Matrix.cons_val_zero,
    Matrix.cons_val_succ, Matrix.head_cons]
  · exact meet_reverse C.end_uL.1
  · exact meet_reverse C.end_cb.1
  · exact meet_reverse C.end_s₁.1
  · exact meet_reverse C.end_s₂.1
  · exact meet_reverse C.end_m₁.1
  · exact meet_reverse C.end_m₂.1

theorem interval_trace {P : Parameters} (C : Curve P) (I : Fin 9) (i j : Fin 4)
    (hsheet : Ends.sheet I i = j) {x : ℝ} (hx : x ∈ C.toEnds.interval I) (hx0 : x ≠ 0) :
    star (C.y i x) = C.y j x := by
  simpa only [Complex.star_def, hsheet] using (C.y_real I x hx hx0 i).2

set_option maxHeartbeats 600000 in
theorem endpointCentre_band {P : Parameters} (C : Curve P) (k : Fin 6) :
    if bandRight k then
      (∀ᶠ x : ℝ in 𝓝[>] (endpointCentre C k), star (C.y (activeFirst k) x) = C.y (activeSecond k) x)
    else (∀ᶠ x : ℝ in 𝓝[<] (endpointCentre C k), star (C.y (activeFirst k) x) = C.y (activeSecond k) x) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  fin_cases k <;> norm_num only [endpointCentre, bandRight, activeFirst, activeSecond,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, ite_true, ite_false]
  · filter_upwards [Ioo_mem_nhdsGT h0] with x hx
    change x ∈ Ioo C.uL (-1) at hx
    exact interval_trace C 1 2 0 (by simp [Ends.sheet]) (by simpa [Ends.interval] using hx) (by linarith [hx.2])
  · filter_upwards [Ioo_mem_nhdsGT h2] with x hx
    change x ∈ Ioo C.cb 0 at hx
    exact interval_trace C 3 1 0 (by simp [Ends.sheet]) (by simp [Ends.interval]; exact ⟨hx.1, lt_trans hx.2 h3⟩) (by linarith [hx.2])
  · filter_upwards [Ioo_mem_nhdsGT h4] with x hx
    change x ∈ Ioo C.s₁ C.s₂ at hx
    exact interval_trace C 4 3 2 (by norm_num [Ends.sheet, Equiv.swap_apply_def]) (by simpa [Ends.interval] using hx) (by linarith [hx.1])
  · filter_upwards [Ioo_mem_nhdsLT h4] with x hx
    change x ∈ Ioo C.s₁ C.s₂ at hx
    exact interval_trace C 4 3 2 (by norm_num [Ends.sheet, Equiv.swap_apply_def]) (by simpa [Ends.interval] using hx) (by linarith [hx.1])
  · filter_upwards [Ioo_mem_nhdsGT h7] with x hx
    change x ∈ Ioo C.m₁ C.m₂ at hx
    exact interval_trace C 7 2 0 (by simp [Ends.sheet]) (by simpa [Ends.interval] using hx) (by linarith [hx.1])
  · filter_upwards [Ioo_mem_nhdsLT h7] with x hx
    change x ∈ Ioo C.m₁ C.m₂ at hx
    exact interval_trace C 7 2 0 (by simp [Ends.sheet]) (by simpa [Ends.interval] using hx) (by linarith [hx.1])

set_option maxHeartbeats 600000 in
theorem endpointCentre_gap {P : Parameters} (C : Curve P) (k : Fin 6) :
    if bandRight k then
      (∀ᶠ x : ℝ in 𝓝[<] (endpointCentre C k), (C.y (activeFirst k) x).re < (C.y (activeSecond k) x).re)
    else (∀ᶠ x : ℝ in 𝓝[>] (endpointCentre C k), (C.y (activeSecond k) x).re < (C.y (activeFirst k) x).re) := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  fin_cases k <;> norm_num only [endpointCentre, bandRight, activeFirst, activeSecond,
    Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.head_cons, ite_true, ite_false]
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact C.gap_left x (by simpa [Ends.interval] using hx)
  · filter_upwards [Ioo_mem_nhdsLT h1] with x hx
    exact C.saturated x (by simpa [Ends.interval] using hx)
  · filter_upwards [Ioo_mem_nhdsLT h3] with x hx
    exact C.col_left x hx
  · filter_upwards [Ioo_mem_nhdsGT h5] with x hx
    exact C.col_right x (by simpa [Ends.interval] using hx)
  · filter_upwards [Ioo_mem_nhdsLT h6] with x hx
    exact C.gap_one x (by simpa [Ends.interval] using hx)
  · filter_upwards [self_mem_nhdsWithin] with x hx
    exact C.gap_right x (by simpa [Ends.interval] using hx)

theorem six_airy_coordinates_reflection {P : Parameters} (C : Curve P) (k : Fin 6) {scale : ℝ}
    (hscale : 0 < scale) :
    ∃ A f : ℂ → ℂ, AnalyticAt ℂ A (endpointCentre C k) ∧
      A (endpointCentre C k) = C.g (activeFirst k) (endpointCentre C k) - C.g (activeSecond k) (endpointCentre C k) ∧
      AnalyticAt ℂ f (endpointCentre C k) ∧ f (endpointCentre C k) = 0 ∧ deriv f (endpointCentre C k) ≠ 0 ∧
      (∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), f (star z) = star (f z)) ∧
      (∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
        HasDerivAt (fun w => C.g (activeFirst k) w-C.g (activeSecond k) w-A w)
          (C.y (activeFirst k) z-C.y (activeSecond k) z) z) ∧
      ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
        (if bandRight k then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = scale * (C.g (activeFirst k) z - C.g (activeSecond k) z - A z) := by
  obtain ⟨hem, he0, he1⟩ := endpointCentre_regular C k
  exact curve_endpoint_coordinate_reflection C (bandRight k) (activeFirst k) (activeSecond k)
    hscale hem he0 he1 (endpointCentre_meet C k) (endpointCentre_band C k) (endpointCentre_gap C k)

theorem six_airy_coordinates {P : Parameters} (C : Curve P) (k : Fin 6) {scale : ℝ}
    (hscale : 0 < scale) :
    ∃ A f : ℂ → ℂ, AnalyticAt ℂ A (endpointCentre C k) ∧
      A (endpointCentre C k) = C.g (activeFirst k) (endpointCentre C k) - C.g (activeSecond k) (endpointCentre C k) ∧
      AnalyticAt ℂ f (endpointCentre C k) ∧ f (endpointCentre C k) = 0 ∧ deriv f (endpointCentre C k) ≠ 0 ∧
      ∀ᶠ z in 𝓝 (endpointCentre C k : ℂ), 0 < z.im →
        (if bandRight k then (f z).im < 0 else 0 < (f z).im) ∧
        (2 / 3 : ℂ) * f z ^ (3 / 2 : ℂ) = scale * (C.g (activeFirst k) z - C.g (activeSecond k) z - A z) := by
  obtain ⟨A, f, hA, hAe, hf, hfe, hdf, _, _, hside⟩ := six_airy_coordinates_reflection C k hscale
  exact ⟨A, f, hA, hAe, hf, hfe, hdf, hside⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
