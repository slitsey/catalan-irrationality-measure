module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.OpenedNormalization
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.BoundaryPhase
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

def finiteOpenedUpper {P : Parameters} {C : Curve P} {k : Fin 6} (E : EndpointPhases C k)
    (j : ℕ) (t : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  place (sheetPlacement k)
    (openedActive k true j (P.n0*j : ℝ) (gapPhase C j) E.f E.G E.A
      (fun w => physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t w k)
      (endpointD k P o 0) (endpointD k P o 1) z)
    (openedSpectators k true (P.n0*j : ℝ) (gapPhase C j) E.H z)

theorem EndDisc.finiteOpenedUpper_analytic {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {t : ℂ} (ht : t ≠ 0)
    (o : Offset P) {z : ℂ} (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) :
    AnalyticAt ℂ (finiteOpenedUpper E j t o) z := by
  have hp := B.phases z hz
  have hs := B.scalars z hz
  exact place_analytic (sheetPlacement k)
    (openedActive_analytic k true j _ _ hp.f_analytic hp.G_analytic hp.A_analytic
      (hs.actual_weight o _ ht).1 (hs.offset_weight o 0).1 (hs.offset_weight o 1).1)
    (openedSpectators_analytic k true _ _ hp.H_analytic)

theorem EndDisc.openedUpper_factor_boundary {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) (t : ℂ) (o : Offset P) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius) :
    finiteOpenedUpper E j t o x =
      place (sheetPlacement k)
        (rowDilation j*openedMatrix (bandRight k) true
          (AiryProof.upper ((airyScale j : ℂ)*E.f x)) (AiryProof.lower ((airyScale j : ℂ)*E.f x))*
          expPair (boundaryPhase E j x) (-boundaryPhase E j x)*
          upperGauge k (gapPhase C j) (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t x k)
            (endpointD k P o 0 x) (endpointD k P o 1 x)) (spectatorUpper (gapPhase C j) k)*
      Seams.outerSide C j true x := by
  have hp := B.phases (x : ℂ) hx
  rw [outer_placed_side C k j true x,place_mul]
  unfold finiteOpenedUpper
  simp only [ite_true]
  apply congrArg₂ (place (sheetPlacement k))
  · exact openedActive_factor k true j _ _ _ _ _ _ _ _ x _ _ _
      (by simpa only [add_comm] using (hp.sum_eq (by simp)).symm) rfl
  · unfold openedSpectators
    rw [← hp.passive_eq 0 (by simp),← hp.passive_eq 1 (by simp)]
    exact Matrix.mul_assoc _ _ _

theorem EndDisc.opened_band_boundary {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {t : ℂ} (ht : t ≠ 0) (o : Offset P) {x : ℝ}
    (hx : (x : ℂ) ∈ ball (endpointCentre C k : ℂ) B.radius)
    (hband : x ∈ C.interval (bandInterval k)) :
    finiteOpenedUpper E j t o x =
      place (sheetPlacement k)
        (rowDilation j*openedMatrix (bandRight k) false
          (AiryProof.upper ((airyScale j : ℂ)*E.f x)) (AiryProof.lower ((airyScale j : ℂ)*E.f x))*
          expPair (-boundaryPhase E j x) (boundaryPhase E j x)*
          lowerGauge k (gapPhase C j) (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t x k)
            (endpointD k P o 0 x) (endpointD k P o 1 x)) (spectatorLower (gapPhase C j) k)*
        Seams.model P C j t o (bandInterval k) x*Seams.outerSide C j true x := by
  have hs := B.scalars (x : ℂ) hx
  have hc := finite_band_connection (κ := gapPhase C j) P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ k
    (Complex.exp_ne_zero _) t x ((airyScale j : ℂ)*E.f x) (boundaryPhase E j x) (rowDilation j)
    (hs.actual_weight o _ ht).2 (hs.offset_weight o 0).2 (hs.offset_weight o 1).2
  rw [B.openedUpper_factor_boundary j t o hx,hc,placed_band_jump]
  rfl

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
