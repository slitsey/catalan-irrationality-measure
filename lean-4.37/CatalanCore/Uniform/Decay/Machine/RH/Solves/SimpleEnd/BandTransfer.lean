module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpenedUpper
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenBoundary
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.ExactRows
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.FreeError
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem endpoint_band_jump_exact {P : Parameters} (hP : Admissible P) {C : Curve P} {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (k : Fin 6) (j : ℕ) {t : ℂ} (ht : ‖t‖ = 1) (χ : ℂ) (o : Offset P) {x : ℝ}
    (hx : x ∈ C.interval (bandInterval k)) (hneg : k = 1 → x < 0) :
    Seams.jump C D j t χ o (bandInterval k) x = Seams.model P C j t o (bandInterval k) x := by
  fin_cases k
  · exact Seams.left_band_jump_eq hP C D hD j t χ ht o hx
  · change Seams.jump C D j t χ o 3 x = Seams.model P C j t o 3 x
    apply sub_eq_zero.mp
    rw [Seams.free_gap_error C D hD j t χ o 3 (Or.inl rfl) hx,if_neg (not_le.mpr (hneg rfl))]
  · exact Seams.column_band_jump_eq hP C D hD j t χ o hx
  · exact Seams.column_band_jump_eq hP C D hD j t χ o hx
  · exact Seams.right_band_jump_eq hP C D hD j t χ ht o hx
  · exact Seams.right_band_jump_eq hP C D hD j t χ ht o hx

theorem transfer_opened_frames (U L Q M Ou Ol Lu Ll J : Mat) (hOu : IsUnit Ou)
    (hU : U = Q*M*Ou) (hL : L = Q*Ol) (hM : M = Ol*Ll⁻¹*J*Lu*Ou⁻¹) :
    U = (L*Ll⁻¹)*J*Lu := by
  have hi := Matrix.nonsing_inv_mul Ou ((Matrix.isUnit_iff_isUnit_det _).mp hOu)
  rw [hU,hM,hL]
  calc
    _ = (Q*Ol*Ll⁻¹*J*Lu)*(Ou⁻¹*Ou) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [hi,Matrix.mul_one]

theorem EndDisc.opened_frame_band_transfer {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses} (hD : D.Adapted C δ)
    (j : ℕ) {t : ℂ} (ht : ‖t‖ = 1) (χ : ℂ) (o : Offset P) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius)
    (hband : x ∈ C.interval (bandInterval k)) (hfirst : firstLensRegion D k x)
    (hneg : k = 1 → x < 0) :
    finiteOpenedUpper E j t o x = expectedLowerRaw E j t χ o x*
      Beta.jump (Beta.tuple P j o) t χ x x*frozenUpperLens P k j t χ o x := by
  have ht0 : t ≠ 0 := by intro he; simp [he] at ht
  obtain ⟨hLu,hLl⟩ := frozenLens_boundary hD k j t χ o hband hfirst
  have hU := B.opened_band_boundary j ht0 o hx hband
  have hL := B.openedLower_factor_boundary j t o hx
  rw [reflected_boundaryPhase,B.boundaryPhase_star j hx hband,neg_neg] at hL
  have hM := endpoint_band_jump_exact hP hD k j ht χ o hband hneg
  have ho : IsUnit (Seams.outerSide C j true x) := by
    simpa [outer,phase,Seams.outerSide] using outer_unit C j (x : ℂ)
  have hh := transfer_opened_frames _ _ _ _ _ _ _ _ _ ho hU hL hM.symm
  rw [← hLu,← hLl] at hh
  exact hh

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
