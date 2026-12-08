module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Moving

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory
open CatalanCore.Uniform.Decay.Class

/-- Identify the curve's capacity deficit with the scalar moving-crossing integral. -/
theorem capacityDeficit_eq_shifted (D : ClassDRationalDesign) (C : Curve (ep D))
    (G : ℝ → ℝ) (ρ δ x level : ℝ) (hpt : C.pt = resolve D x)
    (hℓ : C.ℓ 0 = level-δ) (hfield : ∀ t, siteField D C 0 t = G t+level) :
    capacityDeficit D C ρ = shiftedCapacity D G ρ δ x := by
  unfold capacityDeficit shiftedCapacity
  rw [hpt]
  congr 1
  apply List.map_congr_left
  intro p hp
  congr 1
  apply intervalIntegral.integral_congr
  intro t ht
  dsimp only
  rw [siteField_probe_split,hℓ,hfield]
  congr 1
  ring

/-- A bound on the unshifted helper-only deficit suffices at the new crossing
and lowered level. The common blocks incur no deficit. -/
theorem capacityDeficit_le_helper_of_shift (D : ClassDRationalDesign) (C : Curve (ep D))
    (G : ℝ → ℝ) (hG : Continuous G) (ρ δ J x level dd : ℝ)
    (hρ : 0 ≤ ρ) (hδ : 0 < δ) (hpt : C.pt = resolve D x)
    (hℓ : C.ℓ 0 = level-δ) (hfield : ∀ t, siteField D C 0 t = G t+level)
    (hb : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ G t)
    (hx : ∀ t ∈ uIcc J x, -δ < G t) (hdd : helperDeficit D G J ≤ dd) :
    capacityDeficit D C ρ ≤ dd := by
  rw [capacityDeficit_eq_shifted D C G ρ δ x level hpt hℓ hfield]
  exact (shiftedCapacity_le_unshifted D G hG ρ δ J x hρ hδ hb hx).trans
    ((unshiftedCapacity_le_helper D G hG ρ J hρ hb).trans hdd)

#print axioms capacityDeficit_eq_shifted
#print axioms capacityDeficit_le_helper_of_shift
end CatalanCore.Uniform.Decay.Machine.Lowner

