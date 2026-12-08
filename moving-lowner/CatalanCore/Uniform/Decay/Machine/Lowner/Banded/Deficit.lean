module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Moving
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Finite
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class

/-- Endpoint deficit for every pole, with the actual confluent multiplicity. -/
noncomputable def endpointDeficit (D : ClassDRationalDesign) (V : ℝ → ℝ) (J : ℝ) : ℝ :=
  ∑ h : Helper D, 2*
    (V (max J (-((D.pole h.1).headRate:ℝ)))-V (min J (-((D.pole h.1).headRate:ℝ))))

/-- One proof handles heads on either side of J, including reflected bands and coincidences. -/
 theorem helper_deficit_eq (D : ClassDRationalDesign) (G U V : ℝ → ℝ) (J : ℝ)
    (hG : ∀ t, G t ≤ 0) (ht : ∀ t, G t = -2*U t)
    (hU : Continuous U) (hV : ∀ t, HasDerivAt V (U t) t) :
    helperDeficit D G J=endpointDeficit D V J := by
  let F (i : Fin D.poleCount) : ℝ :=
    ∫ t in min J (-((D.pole i).headRate:ℝ))..max J (-((D.pole i).headRate:ℝ)), max (-G t) 0
  change (∑ h : Fin (Fintype.card (Helper D)), F (((Fintype.equivFin (Helper D)).symm h).1))=_
  rw [(Fintype.equivFin (Helper D)).symm.sum_comp (fun h : Helper D => F h.1)]
  unfold endpointDeficit
  apply Finset.sum_congr rfl
  intro h _
  let i := h.1
  have he : F i=2*(V (max J (-((D.pole i).headRate:ℝ)))-V (min J (-((D.pole i).headRate:ℝ)))) := by
    dsimp [F]
    have hp : (fun t => max (-G t) 0) = fun t => 2*U t := by
      funext t
      rw [max_eq_left (neg_nonneg.mpr (hG t)),ht t]
      ring
    rw [hp,intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hV t) (hU.intervalIntegrable _ _)]
  rw [he]
#print axioms helper_deficit_eq
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded
