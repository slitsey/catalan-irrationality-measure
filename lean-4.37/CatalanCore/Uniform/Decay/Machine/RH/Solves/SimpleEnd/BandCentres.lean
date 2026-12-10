module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ScalarProducts
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowBandLeft
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ColumnBand
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExteriorPhases

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set CatalanMeasure.Parametric

theorem row_band_centre {P : Parameters} (hP : Admissible P) (C : Curve P) (k : Fin 6)
    (hk : k = 0 ∨ k = 4 ∨ k = 5) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 (endpointCentre C k))-C.g 2 (endpointCentre C k)))*
      Seams.rowProduct (Beta.nominal P j) (endpointCentre C k) =
      if k = 0 then sign P 0 ⟨j%2,Nat.mod_lt j (by norm_num)⟩ else 1 := by
  have hR : AnalyticAt ℂ (Seams.rowProduct (Beta.nominal P j)) (endpointCentre C k : ℂ) := by
    have hh := (nominalScalar_germ C k j).1
    change AnalyticAt ℂ (fun z => nominalScalar P k j z) _ at hh
    simpa only [nominalScalar,hk,ite_true] using hh
  have hRc : ContinuousAt (fun x : ℝ => Seams.rowProduct (Beta.nominal P j) x) (endpointCentre C k) :=
    hR.continuousAt.comp Complex.continuous_ofReal.continuousAt
  apply boundary_value_of_constant (endpoint_band_closure C k)
    (((((curve_real_g_continuous C 0).star.sub (curve_real_g_continuous C 2)).const_mul
      ((P.n0*j : ℝ) : ℂ)).cexp.continuousAt).mul hRc).continuousWithinAt
  intro x hx
  rcases hk with rfl|rfl|rfl
  · simpa [bandInterval] using Seams.nominal_row_band_left hP C j (0 : Offset P) hx
  · simpa [bandInterval] using Seams.nominal_row_band_right hP C j hx
  · simpa [bandInterval] using Seams.nominal_row_band_right hP C j hx

theorem column_band_centre {P : Parameters} (hP : Admissible P) (C : Curve P) (k : Fin 6)
    (hk : k = 2 ∨ k = 3) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 (endpointCentre C k))-C.g 3 (endpointCentre C k)))*
      Seams.columnProduct (Beta.nominal P j) (endpointCentre C k) = gapPhase C j := by
  obtain ⟨_,h0,h1⟩ := endpointCentre_regular C k
  have h0C : (endpointCentre C k : ℂ) ≠ 0 := by exact_mod_cast h0
  have h1C : (endpointCentre C k : ℂ) ≠ 1 := by exact_mod_cast h1
  have hRc : ContinuousAt (fun x : ℝ => Seams.columnProduct (Beta.nominal P j) x) (endpointCentre C k) :=
    (columnProduct_analytic_ne (p := Beta.nominal P j) h0C h1C).1.continuousAt.comp Complex.continuous_ofReal.continuousAt
  apply boundary_value_of_constant (endpoint_band_closure C k)
    (((((curve_real_g_continuous C 2).star.sub (curve_real_g_continuous C 3)).const_mul
      ((P.n0*j : ℝ) : ℂ)).cexp.continuousAt).mul hRc).continuousWithinAt
  intro x hx
  rcases hk with rfl|rfl
  · exact Seams.nominal_column_band hP C j hx
  · exact Seams.nominal_column_band hP C j hx

theorem row_centre_diagonal {P : Parameters} (C : Curve P) (k : Fin 6)
    (hk : k = 0 ∨ k = 4 ∨ k = 5) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 0 (endpointCentre C k))-C.g 0 (endpointCentre C k))) =
      if k = 4 then (gapPhase C j)⁻¹^2 else 1 := by
  apply boundary_value_of_constant (endpoint_gap_closure C k)
    (((((curve_real_g_continuous C 0).star.sub (curve_real_g_continuous C 0)).const_mul
      ((P.n0*j : ℝ) : ℂ)).cexp.continuousAt).continuousWithinAt)
  intro x hx
  rcases hk with rfl|rfl|rfl
  · simpa [gapInterval] using Seams.left_exterior_phase C j hx 0
  · simpa [gapInterval] using Seams.positive_gap_first_phase C j hx
  · simpa [gapInterval] using Seams.right_exterior_phase C j hx 0

theorem column_centre_diagonal {P : Parameters} (C : Curve P) (k : Fin 6)
    (hk : k = 2 ∨ k = 3) (j : ℕ) :
    Complex.exp ((P.n0*j : ℝ)*(star (C.g 2 (endpointCentre C k))-C.g 2 (endpointCentre C k))) =
      gapPhase C j^2 := by
  apply boundary_value_of_constant (endpoint_gap_closure C k)
    (((((curve_real_g_continuous C 2).star.sub (curve_real_g_continuous C 2)).const_mul
      ((P.n0*j : ℝ) : ℂ)).cexp.continuousAt).continuousWithinAt)
  intro x hx
  rcases hk with rfl|rfl
  · exact Seams.second_diagonal_phase C j 3 (Or.inr (Or.inl rfl)) hx
  · exact Seams.second_diagonal_phase C j 5 (Or.inr (Or.inr (Or.inl rfl))) hx

theorem exp_eq_of_boundary_factor {a d R b : ℂ} (hb : b ≠ 0)
    (h : Complex.exp (-a)*d*R = b) : Complex.exp a = d/b*R := by
  have he : Complex.exp a*b = d*R := by
    rw [← h]
    calc
      _ = (Complex.exp a*Complex.exp (-a))*(d*R) := by ring
      _ = _ := by rw [← Complex.exp_add]; simp
  calc
    Complex.exp a = (d*R)/b := (eq_div_iff hb).mpr he
    _ = d/b*R := by ring

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
