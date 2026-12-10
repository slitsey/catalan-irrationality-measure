module
public import CatalanCore.Uniform.Decay.Machine.Lowner.SourceMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.SourceMoment
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class
theorem OrientedArc.moment_integrable {x σ : ℝ} (U : OrientedArc x σ)
    (D : ClassDRationalDesign) (a b : ℕ) (hx : x < 0) (hσ : |σ| = 1)
    (hclear : ∀ (m : ℤ) j, -(m : ℝ) - ((D.pole j).offset : ℝ) ≠ x) :
    IntegrableOn (fun t => D.periodicMoment a b (U.γ t) * deriv U.γ t) (Ioi 0) :=
  (moment_path_polyI D a b hx hσ U.T_pos hclear U.locallyLip U.start U.cone U.p_pos U.d_pos U.tail).1

export CatalanCore.Uniform.Decay.Machine.Lowner.Grouped (arc_integrable_moment_pair arc_entry_eq_moment_integral norm_entry_det_le_arc_andreief arcTerm_integrable)
end CatalanCore.Uniform.Decay.Machine.Lowner
