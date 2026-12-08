module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Curve
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Node
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Finite
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy

private theorem frozen_blocks_valid (B : BlockCollection) (w : ℚ) (hw : w ≤ 0)
    (pt : ℕ → ℝ) : ∀ p ∈ frozenBlocks B w,
      p.dens ≤ 0 ∧ p.lo.val pt ≤ p.hi.val pt := by
  intro p hp
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hp
  exact ⟨div_nonpos_of_nonpos_of_nonneg hw (by positivity),
    by change ((B.block j).u : ℝ) ≤ (B.block j).v
       exact_mod_cast (B.block j).huv.le⟩

theorem frozen_valid (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    ∀ p ∈ frozen D, p.dens ≤ 0 ∧ p.lo.val pt ≤ p.hi.val pt := by
  intro p hp
  simp only [frozen,List.mem_append] at hp
  rcases hp with (h|h)|h
  · exact frozen_blocks_valid _ _ (by norm_num) pt p h
  · exact frozen_blocks_valid _ _ (by norm_num) pt p h
  · exact frozen_blocks_valid _ _ (by norm_num) pt p h

/-- Direct single-integral identity for the actual machine Curve.D. The
frozen charge here is the actual average of row and column measures. -/
theorem curve_D_from_gap (D : ClassDRationalDesign) (C : Curve (ep D))
    {b A α L δ : ℝ} {G : ℂ → ℝ}
    (hσ : BallMajA (C.σ 0) b A α) (hκ : BallMajA D.nodeMeasure b A α)
    (hmσ : (C.σ 0).real univ = (D.blocks.totalMass : ℝ))
    (hmκ : D.nodeMeasure.real univ = (D.blocks.totalMass : ℝ))
    (hreal : ∀ᵐ z ∂D.nodeMeasure, z.im = 0)
    (hlevel : C.ℓ 0 = 2*L-δ)
    (hG : ∀ z, G z = 2*Real.pi*|z.im| - 2*potC (C.σ 0) z + 2*potC D.nodeMeasure z - 2*L) :
    C.D = Real.pi*(∫ z, |z.im| ∂C.σ 0) - 1/2*gapIntegral (C.σ 0) D.nodeMeasure G -
      C.dd 0 - (D.blocks.totalMass : ℝ)*δ := by
  letI := C.finite 0
  letI := finite_of_ball hκ
  rw [curve_D D C hσ (frozen_valid D C.pt),frozenCarrier_eq_node,hlevel]
  exact decay_from_gap hσ hκ hmσ hmκ hreal hG

#print axioms curve_D_from_gap
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
