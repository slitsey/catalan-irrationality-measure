module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FrameAlgebra
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.FiniteExact

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix Metric CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem finiteActive_factor (k : Fin 6) (j : ℕ) (N κ : ℂ)
    (f G A w d₀ d₁ : ℂ → ℂ) (z g₀ g₁ φ : ℂ) (hG : G z = g₀+g₁)
    (hφ : φ = N/2*(g₁-g₀-A z)) :
    finiteActive k j N κ f G A w d₀ d₁ z =
      (rowDilation j*baseAiry k ((airyScale j : ℂ)*f z)*expPair φ (-φ)*
        upperGauge k κ (w z) (d₀ z) (d₁ z)) *
      (expPair (N*g₀) (N*g₁)*activeFree k κ) := by
  have hc : expPair (N*g₀) (N*g₁)*upperGauge k κ (w z) (d₀ z) (d₁ z) =
      upperGauge k κ (w z) (d₀ z) (d₁ z)*expPair (N*g₀) (N*g₁) :=
    expPair_diagonal_commute _ _ _ _
  unfold finiteActive
  rw [hG,exponentialGauge_split N g₀ g₁ (A z) φ hφ]
  calc
    _ = rowDilation j*baseAiry k ((airyScale j : ℂ)*f z)*expPair φ (-φ)*
        (expPair (N*g₀) (N*g₁)*upperGauge k κ (w z) (d₀ z) (d₁ z))*activeFree k κ := by noncomm_ring
    _ = _ := by rw [hc]; noncomm_ring

theorem EndDisc.scaled_phase {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    AiryProof.phase ((airyScale j : ℂ)*E.f z) =
      ((P.n0*j : ℝ) : ℂ)/2*(C.g (activeFirst k) z-C.g (activeSecond k) z-E.A z) := by
  rw [airyScale_phase,(B.phases z hz).phase_eq him]
  push_cast
  ring

theorem outer_placed_upper {P : Parameters} (C : Curve P) (k : Fin 6) (j : ℕ)
    {z : ℂ} (hz : 0 ≤ z.im) :
    outer C j z = place (sheetPlacement k)
      (expPair ((P.n0*j : ℝ)*C.g (activeSecond k) z) ((P.n0*j : ℝ)*C.g (activeFirst k) z)*activeFree k (gapPhase C j))
      (expPair ((P.n0*j : ℝ)*C.g (passiveSheet k 0) z) ((P.n0*j : ℝ)*C.g (passiveSheet k 1) z)*spectatorFree k (gapPhase C j)) := by
  rw [← place_mul,placed_exp k (fun a => ((P.n0*j : ℝ) : ℂ)*C.g a z),placed_free]
  exact outer_factor_upper C j hz

theorem EndDisc.finiteUpper_normalized {P : Parameters} {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) (j : ℕ) (t : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im) :
    finiteUpper E j t o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        (rowDilation j*baseAiry k ((airyScale j : ℂ)*E.f z)*
          expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
          upperGauge k (gapPhase C j)
            (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
            (endpointD k P o 0 z) (endpointD k P o 1 z))
        (spectatorUpper (gapPhase C j) k) := by
  let Q := place (sheetPlacement k)
    (rowDilation j*baseAiry k ((airyScale j : ℂ)*E.f z)*
      expPair (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (-AiryProof.phase ((airyScale j : ℂ)*E.f z))*
      upperGauge k (gapPhase C j)
        (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
        (endpointD k P o 0 z) (endpointD k P o 1 z)) (spectatorUpper (gapPhase C j) k)
  have hfactor : finiteUpper E j t o z = Q*outer C j z := by
    dsimp only [Q]
    rw [outer_placed_upper C k j him.le,place_mul]
    dsimp only [finiteUpper]
    apply congrArg₂ (place (sheetPlacement k))
    · exact finiteActive_factor k j _ _ _ _ _ _ _ _ z
        (C.g (activeSecond k) z) (C.g (activeFirst k) z) _
        (by simpa only [add_comm] using ((B.phases z hz).sum_eq him.le).symm) (B.scaled_phase j hz him)
    · unfold finiteSpectators
      rw [← (B.phases z hz).passive_eq 0 him.le,← (B.phases z hz).passive_eq 1 him.le]
      exact Matrix.mul_assoc _ _ _
  rw [hfactor,Matrix.mul_assoc,Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp (outer_unit C j z)),Matrix.mul_one]

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

