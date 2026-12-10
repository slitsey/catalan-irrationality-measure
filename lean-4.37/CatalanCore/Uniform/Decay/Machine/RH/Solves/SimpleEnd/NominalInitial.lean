module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BandCentres
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.SaturatedPhases

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

def nominalCharacter {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ) : ℂ :=
  ![(sign P 0 ⟨j%2,Nat.mod_lt j (by norm_num)⟩)⁻¹,(gapPhase C j)⁻¹,
    gapPhase C j,gapPhase C j,(gapPhase C j)⁻¹^2,1] k

theorem saturated_centre_nominal {P : Parameters} (hP : Admissible P) (C : Curve P) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 C.cb)-C.g 0 C.cb))*
      ((C.cb : ℂ)+Beta.sqUpper C.cb)^(2*(Beta.nominal P j).g) = (gapPhase C j)⁻¹^2 := by
  obtain ⟨hm,_,h1⟩ := endpointCentre_regular C 1
  have hZ : AnalyticAt ℂ (fun z : ℂ => z+Beta.sqUpper z) (C.cb : ℂ) :=
    analyticAt_id.add (Beta.analyticAt_sqUpper_real hm h1)
  have hRc : ContinuousAt (fun x : ℝ => ((x : ℂ)+Beta.sqUpper x)^(2*(Beta.nominal P j).g)) C.cb :=
    (hZ.zpow (Beta.add_sqUpper_ne_zero (C.cb : ℂ))).continuousAt.comp Complex.continuous_ofReal.continuousAt
  apply boundary_value_of_constant (endpoint_gap_closure C 1)
    (((((curve_real_g_continuous C 0).star.sub (curve_real_g_continuous C 0)).const_mul
      ((P.n0*j : ℝ) : ℂ)).cexp.continuousAt).mul hRc).continuousWithinAt
  intro x hx
  dsimp only [Pi.mul_apply,Pi.sub_apply,Pi.star_apply]
  rw [Beta.sqUpper_eq_sq (by simp)]
  exact Seams.saturated_nominal_first hP C j hx

theorem EndpointPhases.nominal_initial_row {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} (E : EndpointPhases C k) (hk : k = 0 ∨ k = 4 ∨ k = 5) (j : ℕ) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A (endpointCentre C k)) =
      nominalCharacter C k j*nominalScalar P k j (endpointCentre C k) := by
  let N : ℂ := (P.n0*j : ℝ)
  let d : ℂ := if k = 4 then (gapPhase C j)⁻¹^2 else 1
  let b : ℂ := if k = 0 then sign P 0 ⟨j%2,Nat.mod_lt j (by norm_num)⟩ else 1
  have hb : b ≠ 0 := by
    dsimp only [b]
    split_ifs
    · exact Weights.sign_ne_zero P 0 _
    · exact one_ne_zero
  have hAe : E.A (endpointCentre C k) = C.g 2 (endpointCentre C k)-C.g 0 (endpointCentre C k) := by
    rw [E.A_centre]
    rcases hk with rfl|rfl|rfl <;> rfl
  have hsplit : Complex.exp (N*(star (C.g 0 (endpointCentre C k))-C.g 2 (endpointCentre C k))) =
      Complex.exp (-(N*E.A (endpointCentre C k)))*d := by
    change _ = Complex.exp (-(N*E.A (endpointCentre C k)))*(if k = 4 then (gapPhase C j)⁻¹^2 else 1)
    rw [← row_centre_diagonal C k hk j,← Complex.exp_add]
    congr 1
    rw [hAe]
    ring
  have h := row_band_centre hP C k hk j
  rw [hsplit] at h
  have he := exp_eq_of_boundary_factor hb h
  convert he using 1
  rcases hk with rfl|rfl|rfl <;> simp [nominalScalar,nominalCharacter,d,b]

theorem EndpointPhases.nominal_initial_column {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} (E : EndpointPhases C k) (hk : k = 2 ∨ k = 3) (j : ℕ) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A (endpointCentre C k)) =
      nominalCharacter C k j*nominalScalar P k j (endpointCentre C k) := by
  let N : ℂ := (P.n0*j : ℝ)
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hAe : E.A (endpointCentre C k) = C.g 3 (endpointCentre C k)-C.g 2 (endpointCentre C k) := by
    rw [E.A_centre]
    rcases hk with rfl|rfl <;> rfl
  have hsplit : Complex.exp (N*(star (C.g 2 (endpointCentre C k))-C.g 3 (endpointCentre C k))) =
      Complex.exp (-(N*E.A (endpointCentre C k)))*(gapPhase C j)^2 := by
    rw [← column_centre_diagonal C k hk j,← Complex.exp_add]
    congr 1
    rw [hAe]
    ring
  have h := column_band_centre hP C k hk j
  rw [hsplit] at h
  have he := exp_eq_of_boundary_factor hκ h
  have hdiv : (gapPhase C j)^2/gapPhase C j = gapPhase C j := by field_simp
  rw [hdiv] at he
  convert he using 1
  rcases hk with rfl|rfl <;> simp [nominalScalar,nominalCharacter]

theorem EndpointPhases.nominal_initial_cb {P : Parameters} (hP : Admissible P) {C : Curve P}
    (E : EndpointPhases C 1) (j : ℕ) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A C.cb) =
      (gapPhase C j)⁻¹*((C.cb : ℂ)+Beta.sqUpper C.cb)^(-2*(Beta.nominal P j).g) := by
  let N : ℂ := (P.n0*j : ℝ)
  let Z : ℂ := (C.cb : ℂ)+Beta.sqUpper C.cb
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hZ : Z ≠ 0 := Beta.add_sqUpper_ne_zero _
  have hAe : E.A C.cb = C.g 1 C.cb-C.g 0 C.cb := E.A_centre
  have he : Complex.exp (N*E.A C.cb)*(gapPhase C j)⁻¹ =
      Complex.exp (N*(star (C.g 0 C.cb)-C.g 0 C.cb)) := by
    rw [← Seams.freePhase_eq_gapPhase_inv C j,freePhase,← Complex.exp_add]
    congr 1
    rw [hAe]
    ring
  have hs := saturated_centre_nominal hP C j
  rw [← he] at hs
  have hp : Z^(-2*(Beta.nominal P j).g) = (Z^(2*(Beta.nominal P j).g))⁻¹ := by
    rw [show -2*(Beta.nominal P j).g = -(2*(Beta.nominal P j).g) by ring,zpow_neg]
  rw [hp]
  have hzp := zpow_ne_zero (2*(Beta.nominal P j).g) hZ
  field_simp [hκ,hzp] at hs ⊢
  dsimp only [N,Z] at hs ⊢
  simpa only [mul_comm,mul_left_comm,mul_assoc] using hs

theorem EndpointPhases.nominal_initial {P : Parameters} (hP : Admissible P) {C : Curve P}
    {k : Fin 6} (E : EndpointPhases C k) (j : ℕ) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A (endpointCentre C k)) =
      nominalCharacter C k j*nominalScalar P k j (endpointCentre C k) := by
  by_cases hr : k = 0 ∨ k = 4 ∨ k = 5
  · exact E.nominal_initial_row hP hr j
  by_cases hc : k = 1
  · subst k
    simpa [nominalCharacter,nominalScalar,endpointCentre] using E.nominal_initial_cb hP j
  · have hcol : k = 2 ∨ k = 3 := by fin_cases k <;> simp_all
    exact E.nominal_initial_column hP hcol j

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
