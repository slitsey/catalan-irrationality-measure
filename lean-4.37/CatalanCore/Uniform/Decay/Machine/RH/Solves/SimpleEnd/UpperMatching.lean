module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.UpperNormalization
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator

theorem EndDisc.upper_matching {P : Parameters} (hP : Admissible P) {C : Curve P} {k : Fin 6}
    {E : EndpointPhases C k} (B : EndDisc E) {δ : ℝ} {D : Lenses}
    (hD : D.Adapted C δ) (j : ℕ) {t : ℂ} (ht : t ≠ 0) (χ : ℂ) (o : Offset P) {z : ℂ}
    (hz : z ∈ Metric.ball (endpointCentre C k : ℂ) B.radius) (him : 0 < z.im)
    (hfirst : firstLensRegion D k z)
    (hinactive : ∀ i : Fin 3, openingIndex k ≠ some i → z ∉ closure (openingSet D i))
    (hroot : k = 1 → intervalSq 2 z = Beta.sq z) :
    finiteCorrectedUpper E j t χ o z*lensMatrix P D j t χ o z*(outer C j z)⁻¹ =
      place (sheetPlacement k)
        (scaledOpeningCore D k E.f j z*upperGauge k (gapPhase C j)
          (physicalBandWeight P o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ t z k)
          (endpointD k P o 0 z) (endpointD k P o 1 z)) (spectatorUpper (gapPhase C j) k) := by
  classical
  have hf := B.upper_normalization_factor hD j t χ o hz him hfirst hinactive
  have hκ : gapPhase C j ≠ 0 := Complex.exp_ne_zero _
  have hs := B.scalars z hz
  have hb := (endpoint_gauge_nonzero k hκ (hs.actual_weight o ⟨j%2,Nat.mod_lt j (by norm_num)⟩ ht).2
    (hs.offset_weight o 0).2 (hs.offset_weight o 1).2).2.1
  by_cases hk : k = 1
  · subst k
    by_cases hl : z ∈ D.left
    · simp only [rawActiveOpening,ite_true,hl] at hf
      simp only [activeFirst,activeSecond,Matrix.cons_val_one,Matrix.cons_val_zero] at hf
      rw [B.conjugated_opening_cb hP j o hz him (hroot rfl)] at hf
      have hf' := upper_opening_factor 1 (rowDilation j) ((airyScale j : ℂ)*E.f z)
        (AiryProof.phase ((airyScale j : ℂ)*E.f z)) (gapPhase C j) 1
        (endpointD 1 P o 0 z) (endpointD 1 P o 1 z)
        (by simpa [physicalBandWeight] using hb)
      simp only [physicalBandWeight,Matrix.cons_val_one,Matrix.cons_val_zero] at hf
      simp only [ite_true,Bool.false_eq_true,ite_false] at hf'
      rw [hf'] at hf
      simpa [scaledOpeningCore,airyOpening,hl,upperSector,bandRight,scaledCore,expPair,physicalBandWeight] using hf
    · simp only [rawActiveOpening,ite_true,hl,ite_false,mul_zero,zero_mul,lowerShear_zero,Matrix.mul_one] at hf
      rw [baseAiry_plain] at hf
      simpa [scaledOpeningCore,airyOpening,hl,upperSector,bandRight,scaledCore,expPair,physicalBandWeight] using hf
  · by_cases hl : z ∈ bandOpening D k
    · simp only [rawActiveOpening,hk,ite_false,hl,ite_true] at hf
      rw [B.conjugated_opening_noncb hP hk j ht o hz him,
        upper_opening_factor k (rowDilation j) _ _ _ _ _ _ hb] at hf
      simpa [scaledOpeningCore,airyOpening,hk,hl,scaledCore,expPair] using hf
    · simp only [rawActiveOpening,hk,ite_false,hl,mul_zero,zero_mul,lowerShear_zero,Matrix.mul_one] at hf
      rw [baseAiry_plain] at hf
      simpa [scaledOpeningCore,airyOpening,hk,hl,scaledCore,expPair] using hf

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
