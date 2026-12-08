module

public import CatalanCore.Uniform.Decay.Machine.Main
public import CatalanCore.Uniform.Decay.Machine.Lowner.Determinant
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root
open MeasureTheory
open CatalanCore.Uniform.Decay.Class

/-- Plug the Löwner determinant comparison and a solving charge curve into the
machine root theorem. This is independent of row-2 numerical data. -/
theorem curve_decayBound (D : ClassDRationalDesign) (C : Curve (ep D))
    (x ρ rate : ℝ) (hpt : C.pt = resolve D x)
    (hΓ : AllowedContour D C.pt (C.Γ 0))
    (hC : C.Solves ρ 1 (countError D)) (hrate : rate ≤ C.D) :
    DecayBound D.familyOf D.toClassDDesign.nativeScale 2 rate ρ := by
  have hCN : 0 ≤ countError D := (abs_nonneg _).trans (count_error D ⟨0,Nat.zero_lt_succ _⟩ 0)
  have hΓall : C.Γ = fun _ => C.Γ 0 := by
    funext k
    rw [Subsingleton.elim k 0]
  have hframe : resolve D (C.pt 0) = C.pt := by rw [hpt,resolve_crossing]
  let ty : DecayType Unit :=
    { fam := fun _ => D.familyOf
      scale := fun _ => D.toClassDDesign.nativeScale
      ep := fun _ => ep D
      Mode := fun _ => Mode D
      finite := fun _ => inferInstance
      mode := fun _ => mode D
      N := fun _ => N D
      α := fun _ => 1
      CN := fun _ => countError D
      ok := fun _ => ⟨by norm_num,hCN,fun m n k => count_error D m n⟩
      size := fun _ => 0
      Numbers := fun _ ρ _ => AllowedContour D C.pt (C.Γ 0) ∧ C.Solves ρ 1 (countError D)
      curve := fun _ _ _ => C
      cost := fun _ _ => 0
      determinant_le_gas := by
        intro d rho xx hx eps heps
        have hh := determinant_le_gas D rho C.pt (C.Γ 0) hx.1 eps heps
        rw [hframe] at hh
        rw [hΓall]
        simpa only [zero_add,ClassDDesign.familyOf] using hh
      curve_solves := fun _ _ _ hx => hx.2 }
  have h := root ty () ρ (fun i => Fin.elim0 i) rate ⟨hΓ,hC⟩ (by
    change rate ≤ (C).D-0
    simpa using hrate)
  exact h

theorem curve_scaledDecay (D : ClassDRationalDesign) (C : Curve (ep D))
    (x ρ rate : ℝ) (hpt : C.pt = resolve D x)
    (hΓ : AllowedContour D C.pt (C.Γ 0))
    (hC : C.Solves ρ 1 (countError D)) (hrate : rate ≤ C.D) :
    HasScaledDecayD D.familyOf D.toClassDDesign.nativeScale 2 rate ρ :=
  (curve_decayBound D C x ρ rate hpt hΓ hC hrate).toReal

/-- Plug the Löwner determinant comparison and a solving charge curve into the
machine root theorem. This is independent of row-2 numerical data. -/
theorem chargeCurve_decayBound (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x ρ rate : ℝ) (Γ : Contour)
    (hΓ : AllowedContour D (resolve D x) Γ)
    (hC : (chargeCurve D σ L δ dd x Γ).Solves ρ 1 (countError D))
    (hrate : rate ≤ (chargeCurve D σ L δ dd x Γ).D) :
    DecayBound D.familyOf D.toClassDDesign.nativeScale 2 rate ρ :=
  curve_decayBound D (chargeCurve D σ L δ dd x Γ) x ρ rate rfl hΓ hC hrate

/-- The public complex-disc decay predicate restricts to the real-disc
HasScaledDecayD consumer without any loss in either constant. -/
theorem chargeCurve_scaledDecay (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x ρ rate : ℝ) (Γ : Contour)
    (hΓ : AllowedContour D (resolve D x) Γ)
    (hC : (chargeCurve D σ L δ dd x Γ).Solves ρ 1 (countError D))
    (hrate : rate ≤ (chargeCurve D σ L δ dd x Γ).D) :
    HasScaledDecayD D.familyOf D.toClassDDesign.nativeScale 2 rate ρ :=
  (chargeCurve_decayBound D σ L δ dd x ρ rate Γ hΓ hC hrate).toReal

#print axioms curve_decayBound
#print axioms curve_scaledDecay
#print axioms chargeCurve_decayBound
#print axioms chargeCurve_scaledDecay
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Root

