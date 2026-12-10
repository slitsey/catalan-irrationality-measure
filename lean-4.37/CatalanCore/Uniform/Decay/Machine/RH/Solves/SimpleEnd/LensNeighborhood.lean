module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.EndpointLenses

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

def openingSet (D : Lenses) : Fin 3 → Set ℂ := ![D.rowLeft,D.rowRight,D.column]
def openingIndex : Fin 6 → Option (Fin 3) := ![some 0,none,some 2,some 2,some 1,some 1]

theorem endpoint_inactive_opening {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (i : Fin 3) (hi : openingIndex k ≠ some i) :
    (endpointCentre C k : ℂ) ∉ closure (openingSet D i) := by
  intro hm
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  fin_cases i
  · have hh := (hD.rowLeft_trace (endpointCentre C k)).mp hm
    fin_cases k <;> norm_num [endpointCentre,openingIndex] at hi <;> norm_num [endpointCentre,openingIndex] at hh <;> linarith
  · have hh := (hD.rowRight_trace (endpointCentre C k)).mp hm
    fin_cases k <;> norm_num [endpointCentre,openingIndex] at hi <;> norm_num [endpointCentre,openingIndex] at hh <;> linarith
  · have hh := (hD.column_trace (endpointCentre C k)).mp hm
    fin_cases k <;> norm_num [endpointCentre,openingIndex] at hi <;> norm_num [endpointCentre,openingIndex] at hh <;> linarith

theorem endpoint_inactive_openings_eventually {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), ∀ i : Fin 3,
      openingIndex k ≠ some i → z ∉ closure (openingSet D i) := by
  rw [Filter.eventually_all]
  intro i
  by_cases hi : openingIndex k ≠ some i
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (endpoint_inactive_opening hD k i hi)] with z hz _
    exact hz
  · exact Eventually.of_forall (fun _ h => False.elim (hi h))

theorem endpoint_lens_neighborhood {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) :
    ∃ r > (0 : ℝ), ∀ z ∈ ball (endpointCentre C k : ℂ) r,
      firstLensRegion D k z ∧ ∀ i : Fin 3, openingIndex k ≠ some i → z ∉ closure (openingSet D i) := by
  have hn := (endpoint_first_lenses hD k).and (endpoint_inactive_openings_eventually hD k)
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  exact ⟨r,hr,fun z hz => hsub hz⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

