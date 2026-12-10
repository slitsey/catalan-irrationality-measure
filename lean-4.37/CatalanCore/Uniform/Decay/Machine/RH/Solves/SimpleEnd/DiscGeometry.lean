module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Placement
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.BoundaryValues

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric CatalanMeasure.Parametric

set_option maxHeartbeats 800000 in
theorem endpoint_interval_closure {P : Parameters} (C : Curve P) (k : Fin 6) (I : Fin 9)
    (hx : endpointCentre C k ∈ closure (C.interval I)) : I = bandInterval k ∨ I = gapInterval k := by
  rw [Seams.interval_closure] at hx
  obtain ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩ := C.order
  fin_cases k <;> fin_cases I <;>
    norm_num [endpointCentre, bandInterval, gapInterval] at * <;> linarith

theorem endpoint_adjacent_eventually {P : Parameters} (C : Curve P) (k : Fin 6) :
    ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), ∀ I : Fin 9,
      z.re ∈ C.interval I → I = bandInterval k ∨ I = gapInterval k := by
  have hi (I : Fin 9) : ∀ᶠ x : ℝ in 𝓝 (endpointCentre C k),
      x ∈ C.interval I → I = bandInterval k ∨ I = gapInterval k := by
    by_cases hc : endpointCentre C k ∈ closure (C.interval I)
    · exact Eventually.of_forall (fun _ _ => endpoint_interval_closure C k I hc)
    · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hc] with x hx
      intro hxi
      exact False.elim (hx (subset_closure hxi))
  have hall : ∀ᶠ x : ℝ in 𝓝 (endpointCentre C k), ∀ I : Fin 9,
      x ∈ C.interval I → I = bandInterval k ∨ I = gapInterval k := by
    rw [Filter.eventually_all]
    exact hi
  exact (Complex.continuous_re.tendsto (endpointCentre C k : ℂ)).eventually hall

theorem simple_disc_geometry {P : Parameters} (C : Curve P) (k : Fin 6) :
    ∃ r > (0 : ℝ),
      ((-1 : ℂ) ∉ ball (endpointCentre C k : ℂ) r ∧ (0 : ℂ) ∉ ball (endpointCentre C k : ℂ) r ∧
        (1 : ℂ) ∉ ball (endpointCentre C k : ℂ) r) ∧
      (∀ p ∈ marked C, p ∈ ball (endpointCentre C k : ℂ) r → p = (endpointCentre C k : ℂ)) ∧
      (∀ I : Fin 9, ∀ x : ℝ, (x : ℂ) ∈ ball (endpointCentre C k : ℂ) r →
        x ∈ C.interval I → I = bandInterval k ∨ I = gapInterval k) := by
  obtain ⟨hem,he0,he1⟩ := endpointCentre_regular C k
  have hm : (endpointCentre C k : ℂ) ≠ -1 := by exact_mod_cast hem
  have h0 : (endpointCentre C k : ℂ) ≠ 0 := by exact_mod_cast he0
  have h1 : (endpointCentre C k : ℂ) ≠ 1 := by exact_mod_cast he1
  have hreg : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ), z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1 := by
    filter_upwards [isOpen_ne.mem_nhds hm, isOpen_ne.mem_nhds h0, isOpen_ne.mem_nhds h1] with z hzneg hz₀ hz₁
    exact ⟨hzneg,hz₀,hz₁⟩
  have hfinite : (marked C).Finite := by simp [marked]
  have hfinite' : (marked C \ {(endpointCentre C k : ℂ)}).Finite := hfinite.subset Set.diff_subset
  have hmark : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ),
      z ∉ marked C \ {(endpointCentre C k : ℂ)} :=
    hfinite'.isClosed.isOpen_compl.mem_nhds (by simp)
  have hn : ∀ᶠ z : ℂ in 𝓝 (endpointCentre C k : ℂ),
      (z ≠ -1 ∧ z ≠ 0 ∧ z ≠ 1) ∧ z ∉ marked C \ {(endpointCentre C k : ℂ)} ∧
      (∀ I : Fin 9, z.re ∈ C.interval I → I = bandInterval k ∨ I = gapInterval k) :=
    hreg.and (hmark.and (endpoint_adjacent_eventually C k))
  obtain ⟨r,hr,hsub⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨r,hr,⟨?_,?_,?_⟩,?_,?_⟩
  · intro hz; exact (hsub hz).1.1 rfl
  · intro hz; exact (hsub hz).1.2.1 rfl
  · intro hz; exact (hsub hz).1.2.2 rfl
  · intro p hpm hp
    by_contra he
    exact (hsub hp).2.1 ⟨hpm,by simpa only [Set.mem_singleton_iff] using he⟩
  · intro I x hx hxi
    simpa only [Complex.ofReal_re] using (hsub hx).2.2 I hxi

theorem band_side {P : Parameters} (C : Curve P) (k : Fin 6) {x : ℝ}
    (hx : x ∈ C.interval (bandInterval k)) :
    if bandRight k then endpointCentre C k < x else x < endpointCentre C k := by
  fin_cases k <;> norm_num [bandInterval, bandRight, endpointCentre, Ends.interval] at hx ⊢
  all_goals first | exact hx.1 | exact hx.2

theorem gap_side {P : Parameters} (C : Curve P) (k : Fin 6) {x : ℝ}
    (hx : x ∈ C.interval (gapInterval k)) :
    if bandRight k then x < endpointCentre C k else endpointCentre C k < x := by
  fin_cases k <;> norm_num [gapInterval, bandRight, endpointCentre, Ends.interval] at hx ⊢
  all_goals first | exact hx | exact hx.1 | exact hx.2

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
