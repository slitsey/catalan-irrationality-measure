module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Path
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasFields
public import CatalanCore.Uniform.Decay.Machine.Gas.OfCharge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Assemble

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.WeakGas
open CatalanCore.Decay.SignedEnergy

/-- The physical charge field is independent of the moving crossing. -/
noncomputable def chargeField (D : ClassDRationalDesign) (σ : Measure ℂ) (z : ℂ) : ℝ :=
  2 * Real.pi * |z.im| + 2 * potC D.nodeMeasure z - 2 * potC σ z

/-- The charge-defined curve with its actual lowered level. -/
noncomputable def chargeCurve (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) : Curve (ep D) where
  σ := fun _ => σ
  finite := fun _ => inferInstance
  u := fun _ z => chargeField D σ z - (2*L-δ)
  ℓ := fun _ => 2*L-δ
  Γ := fun _ => Γ
  pt := resolve D x
  dd := fun _ => dd

theorem chargeCurve_plane (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) (p : Fin (ep D).nPl) (k : Fin (ep D).nSp) :
    (chargeCurve D σ L δ dd x Γ).plane p k = σ := by
  change Measure.map (fun z : ℂ => z) σ = σ
  exact Measure.map_id

theorem chargeCurve_Phi (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) (k : Fin (ep D).nSp) (s : Site) :
    (chargeCurve D σ L δ dd x Γ).Φ k s = chargeField D σ s.1 := by
  simp only [Curve.Φ, fieldPhi, gasV_eq, frozen_potential, chargeR_eq_one, image_eq_fst, one_mul,
    trialPot, chargeCurve_plane]
  rw [Fintype.sum_subsingleton _ (0 : Fin (ep D).nPl), Fintype.sum_subsingleton _ (0 : Fin (ep D).nSp)]
  rfl

theorem chargeCurve_defined (D : ClassDRationalDesign) (σ : Measure ℂ) [IsFiniteMeasure σ]
    (L δ dd x : ℝ) (Γ : Contour) :
    ∀ k z, (chargeCurve D σ L δ dd x Γ).u k z =
      (chargeCurve D σ L δ dd x Γ).Φ k (z,0,0) - (chargeCurve D σ L δ dd x Γ).ℓ k := by
  intro k z
  rw [chargeCurve_Phi]
  rfl

end CatalanCore.Uniform.Decay.Machine.Lowner
