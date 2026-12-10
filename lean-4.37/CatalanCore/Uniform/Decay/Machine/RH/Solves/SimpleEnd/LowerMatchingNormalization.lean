module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrozenLowerLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteNormalization

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem outer_placed_phase {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ) (z : ℂ) :
    outer C j z = place (sheetPlacement k)
      (expPair ((P.n0*j : ℝ)*phase C (activeSecond k) z) ((P.n0*j : ℝ)*phase C (activeFirst k) z)*activeFree k (gapPhase C j))
      (expPair ((P.n0*j : ℝ)*phase C (passiveSheet k 0) z) ((P.n0*j : ℝ)*phase C (passiveSheet k 1) z)*spectatorFree k (gapPhase C j)) := by
  rw [← place_mul, placed_exp k (fun a => ((P.n0*j : ℝ) : ℂ)*phase C a z), placed_free,
    Matrix.diagonal_mul_diagonal]
  simp only [outer, Seams.freePhase_eq_gapPhase_inv]

theorem EndDisc.lower_scaled_phase {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    AiryProof.phase ((airyScale j : ℂ)*E.f z) =
      ((P.n0*j : ℝ) : ℂ)/2*(phase C (activeFirst k) z-phase C (activeSecond k) z-reflectedScalar E.A z) := by
  rw [airyScale_phase, B.lower_phase hz him]
  push_cast
  ring

theorem openedLowerActive_factor (k : Fin 6) (j : ℕ) (N κ : ℂ)
    (f G A w d₀ d₁ : ℂ → ℂ) (z g₀ g₁ φ : ℂ) (hG : G z = g₀+g₁)
    (hφ : φ = N/2*(g₁-g₀-A z)) :
    openedActive k false j N κ f G A w d₀ d₁ z =
      (rowDilation j*openedMatrix (bandRight k) false
        (AiryProof.upper ((airyScale j : ℂ)*f z)) (AiryProof.lower ((airyScale j : ℂ)*f z))*
        expPair φ (-φ)*lowerGauge k κ (w z) (d₀ z) (d₁ z)) *
        (expPair (N*g₀) (N*g₁)*activeFree k κ) := by
  have hc : expPair (N*g₀) (N*g₁)*lowerGauge k κ (w z) (d₀ z) (d₁ z) =
      lowerGauge k κ (w z) (d₀ z) (d₁ z)*expPair (N*g₀) (N*g₁) := expPair_diagonal_commute ..
  unfold openedActive
  simp only [Bool.false_eq_true, ite_false]
  rw [hG, exponentialGauge_split N g₀ g₁ (A z) φ hφ]
  calc
    _ = rowDilation j*openedMatrix (bandRight k) false
        (AiryProof.upper ((airyScale j : ℂ)*f z)) (AiryProof.lower ((airyScale j : ℂ)*f z))*expPair φ (-φ)*
        (expPair (N*g₀) (N*g₁)*lowerGauge k κ (w z) (d₀ z) (d₁ z))*activeFree k κ := by noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

/-- Removing the common outer diagonal from the lower opened frame. -/
theorem EndDisc.openedLower_normalized {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) (t : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : z.im < 0) :
    finiteOpenedLower E j t o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        (rowDilation j*openedMatrix (bandRight k) false
          (AiryProof.upper ((airyScale j : ℂ)*E.f z)) (AiryProof.lower ((airyScale j : ℂ)*E.f z))*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          lowerGauge k (gapPhase C j)
            (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z))
        (spectatorLower (gapPhase C j) k) := by
  let Q := place (sheetPlacement k)
    (rowDilation j*openedMatrix (bandRight k) false
      (AiryProof.upper ((airyScale j : ℂ)*E.f z)) (AiryProof.lower ((airyScale j : ℂ)*E.f z))*
      expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
      lowerGauge k (gapPhase C j)
        (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
        (endpointD k P o 0 z) (endpointD k P o 1 z)) (spectatorLower (gapPhase C j) k)
  have hf : finiteOpenedLower E j t o z = Q * outer C j z := by
    dsimp only [Q]
    rw [outer_placed_phase C k j z, place_mul]
    dsimp only [finiteOpenedLower]
    apply congrArg₂ (place (sheetPlacement k))
    · exact openedLowerActive_factor k j _ _ _ _ _ _ _ _ z
        (phase C (activeSecond k) z) (phase C (activeFirst k) z) _
        (by simpa only [add_comm] using (B.lower_sum hz him).symm) (B.lower_scaled_phase j hz him)
    · unfold openedSpectators
      simp only [Bool.false_eq_true, ite_false]
      rw [← B.lower_passive hz him 0, ← B.lower_passive hz him 1]
      exact Matrix.mul_assoc _ _ _
  rw [hf, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z)), Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
