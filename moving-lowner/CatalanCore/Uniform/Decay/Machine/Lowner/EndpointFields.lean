module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Nodes
public import CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise.Metadata
public import CatalanCore.Uniform.Decay.Machine.Gas.Potential.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory CatalanCore.Uniform.Decay.Class

theorem frozenPotential_continuous (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    Continuous ((frozen D).potential pt) := by
  have he : (frozen D).potential pt = CatalanCore.Decay.ComplexEnergy.potC D.nodeMeasure :=
    funext (frozen_potential D pt)
  rw [he]
  obtain ⟨b,A,h⟩ := SolvesAux.nodes_ball D
  haveI := SolvesAux.finite_of_ball h
  exact BallMajA.continuous_potC h

noncomputable def continuumField (D : ClassDRationalDesign) (pt : ℕ → ℝ) (z : ℂ) : ℝ :=
  2*Real.pi*|z.im|+2*(frozen D).potential pt z

theorem continuumField_continuous (D : ClassDRationalDesign) (pt : ℕ → ℝ) :
    Continuous (continuumField D pt) := by
  exact (continuous_const.mul Complex.continuous_im.abs).add
    (continuous_const.mul (frozenPotential_continuous D pt))

theorem gasA_bounded_below (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ R : ℝ) :
    ∃ L : ℝ, ∀ s : Site, ‖s.1‖ ≤ R → s.1.im = 0 →
      s.2.1 < (helperCosets D++probeCosets D).length → L ≤ (ep D).gasA ρ 0 s := by
  obtain ⟨K,hK⟩ := ((isCompact_closedBall (0 : ℂ) R).image
    (frozenPotential_continuous D pt)).isBounded.exists_norm_le
  refine ⟨-2*|K|-|ρ|, ?_⟩
  intro s hs him hvalid
  have hpot := hK _ ⟨s.1, by simpa only [Metric.mem_closedBall, dist_zero_right] using hs, rfl⟩
  simp only [Real.norm_eq_abs] at hpot
  have hpr := Pointwise.probeInd_range D 0 s
  have hρ : |ρ*(ep D).probeInd 0 s| ≤ |ρ| := by
    rw [abs_mul, abs_of_nonneg hpr.1]
    exact (mul_le_mul_of_nonneg_left hpr.2 (abs_nonneg ρ)).trans_eq (mul_one _)
  rw [gasA_eq D ρ pt 0 s hvalid him]
  have hh := neg_abs_le (ρ*(ep D).probeInd 0 s)
  have hh' := neg_abs_le ((frozen D).potential pt s.1)
  nlinarith [le_abs_self K]

end CatalanCore.Uniform.Decay.Machine.Lowner

