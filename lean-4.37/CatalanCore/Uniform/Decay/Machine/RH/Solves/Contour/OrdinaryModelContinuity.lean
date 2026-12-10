module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OrdinaryModelBounds
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

theorem ordinaryModel_continuous {P : Parameters} (I : Fin 9) {K : Set ℂ} (hK : IsCompact K)
    (hw : ∀ o parity a, ContinuousOn (weights P o parity 1 1 I a) K)
    (hwn : ∀ κ t : ℂ, ‖κ‖ = 1 → ‖t‖ = 1 → ∀ o parity a z, z ∈ K → weights P o parity κ t I a z ≠ 0)
    {κ t : ℂ} (hκ : ‖κ‖ = 1) (ht : ‖t‖ = 1) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℂ × ℂ in 𝓝[SimpleEnd.circleParameters] (κ,t), ∀ o parity z, z ∈ K →
      ‖ordinaryModel P I p.1 p.2 o parity z-ordinaryModel P I κ t o parity z‖ ≤ ε ∧
      ‖(ordinaryModel P I p.1 p.2 o parity z)⁻¹-(ordinaryModel P I κ t o parity z)⁻¹‖ ≤ ε := by
  have he (v : Offset P × Fin 2) :
      ∀ᶠ p : ℂ × ℂ in 𝓝[SimpleEnd.circleParameters] (κ,t), ∀ z ∈ K,
        ‖ordinaryModel P I p.1 p.2 v.1 v.2 z-ordinaryModel P I κ t v.1 v.2 z‖ ≤ ε ∧
        ‖(ordinaryModel P I p.1 p.2 v.1 v.2 z)⁻¹-(ordinaryModel P I κ t v.1 v.2 z)⁻¹‖ ≤ ε := by
    have hc := monomial_joint_continuousOn I v.1 v.2 (hw v.1 v.2)
    have hu : ∀ p ∈ SimpleEnd.circleParameters, ∀ z ∈ K,
        IsUnit (monomial (weights P v.1 v.2 p.1 p.2) I z) :=
      fun p hp z hz => monomial_unit _ I z (fun a => hwn p.1 p.2 hp.1 hp.2 v.1 v.2 a z hz)
    have hju := SimpleEnd.compact_parameter_uniform (p := (κ,t)) SimpleEnd.circleParameters_compact hK hc ⟨hκ,ht⟩
    have hji := SimpleEnd.compact_matrix_inverse_uniform (p := (κ,t)) (m := 4) SimpleEnd.circleParameters_compact hK hc hu ⟨hκ,ht⟩
    filter_upwards [Metric.tendstoUniformlyOn_iff.mp hju ε hε,
      Metric.tendstoUniformlyOn_iff.mp hji ε hε,self_mem_nhdsWithin] with p hpJ hpI hp z hz
    rw [ordinaryModel_inverse P I p.1 p.2 v.1 v.2 z (fun a => hwn p.1 p.2 hp.1 hp.2 v.1 v.2 a z hz),
      ordinaryModel_inverse P I κ t v.1 v.2 z (fun a => hwn κ t hκ ht v.1 v.2 a z hz)]
    unfold ordinaryModel
    split_ifs
    · simpa using And.intro hε.le hε.le
    · exact ⟨by simpa only [dist_eq_norm,norm_sub_rev] using (hpI z hz).le,
        by simpa only [dist_eq_norm,norm_sub_rev] using (hpJ z hz).le⟩
  filter_upwards [Filter.eventually_all.mpr he] with p hp
  intro o parity z hz
  exact hp (o,parity) z hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

