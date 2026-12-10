module
public import CatalanCore.Uniform.Decay.Machine.Lowner.MomentPath
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Set MeasureTheory CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Polygon

/-- Geometric data for one oriented arc ending in an affine ray. -/
structure OrientedArc (x σ : ℝ) where
  γ : ℝ → ℂ
  locallyLip : LocallyLipschitzOn (Ici 0) γ
  start : γ 0 = (x : ℂ)
  B : ℝ
  cone : ∀ t ≥ (0 : ℝ), |(γ t).re - x| ≤ B * (σ * (γ t).im)
  T : ℝ
  T_pos : 0 < T
  p : ℂ
  d : ℂ
  p_pos : 0 < σ * p.im
  d_pos : 0 < σ * d.im
  tail : ∀ t ≥ T, γ t = p + ((t - T : ℝ) : ℂ) * d

theorem OrientedArc.end_eq {x σ : ℝ} (P : OrientedArc x σ) : P.γ P.T = P.p := by
  simpa using P.tail P.T le_rfl

theorem OrientedArc.moment_eq_reference {x σ : ℝ} (P : OrientedArc x σ)
    (D : ClassDRationalDesign) (a b : ℕ) (hx : x < 0) (hσ : |σ| = 1)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    (∫ t in Ioi (0 : ℝ), D.periodicMoment a b (P.γ t) * deriv P.γ t) =
    ∫ t in Ioi (0 : ℝ), D.periodicMoment a b (pathPt P.d (x : ℂ) [P.p] t) *
      pathDer P.d (x : ℂ) [P.p] t := by
  have hpcone : |P.p.re - x| ≤ P.B * (σ * P.p.im) := by
    simpa only [P.end_eq] using P.cone P.T P.T_pos.le
  exact (moment_path_polyI D a b hx hσ P.T_pos hclear P.locallyLip P.start P.cone
    P.p_pos P.d_pos P.tail).2.trans
      (moment_singleton_polyI D a b hx hσ hclear hpcone P.p_pos P.d_pos).symm

theorem entry_eq_arcs (D : ClassDRationalDesign) (r a b : ℕ) {x : ℝ}
    (hx : x < 0) (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x)
    (U : OrientedArc x 1) (L : OrientedArc x (-1)) :
    (D.entry r a b : ℂ) = (2 * Real.pi * Complex.I)⁻¹ *
      ((∫ t in Ioi (0 : ℝ), D.periodicMoment a b (L.γ t) * deriv L.γ t) -
       ∫ t in Ioi (0 : ℝ), D.periodicMoment a b (U.γ t) * deriv U.γ t) +
      ∑ q ∈ D.residueLabels r x, D.residueWeight r q * D.residueRow a q * D.residueRow b q := by
  have hu : 0 < U.p.im := by simpa using U.p_pos
  have hl : L.p.im < 0 := by simpa using L.p_pos
  have hdu : 0 < U.d.im := by simpa using U.d_pos
  have hdl : L.d.im < 0 := by simpa using L.d_pos
  have h := D.entry_eq_physical_paths r a b hx hclear [U.p] [L.p]
    (by simpa using hu) (by simpa using hl) hdu hdl
  rw [← U.moment_eq_reference D a b hx (by norm_num) hclear,
    ← L.moment_eq_reference D a b hx (by norm_num) hclear,
    ← D.residue_sum_eq_correction r a b x] at h
  exact h

end CatalanCore.Uniform.Decay.Machine.Lowner

