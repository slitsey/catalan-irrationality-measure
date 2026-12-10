module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.QuotientInfinity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH
open Filter Topology Set Bornology Matrix CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace Solves

/-- Every physical row becomes a row of the exact holomorphic transition system. -/
theorem Charts.row_lift {P : Parameters} {C : Curve P} {δ : ℝ} {D : Lenses}
    (X : Charts P C δ D) {n : ℕ} (hn : ∀ i, (X.chart i).start ≤ n)
    {t k : ℂ} (ht : ‖t‖ = 1) (hk : ‖k‖ ≤ Real.exp (-δ * n)) (o : Offset P)
    {a : Fin 4 → ℂ} {v : ℂ → Fin 4 → ℂ} (hv : Beta.IsRow (Beta.tuple P n o) t k a v)
    (Q : Transition X.cover 4)
    (hQ : ∀ i j, ∀ z ∈ X.cover.U i ∩ X.cover.U j, z.im ≠ 0 →
      Q.Q i j z = (X.chart i).F n t k o z * ((X.chart j).F n t k o z)⁻¹) :
    ∃ h : Fin X.count → ℂ → Fin 4 → ℂ, Q.IsRow (a ᵥ* (outerConstant C n)⁻¹) h ∧
      ∀ i, ∀ z ∈ X.cover.U i, z.im ≠ 0 → h i z = v z ᵥ* ((X.chart i).F n t k o z)⁻¹ := by
  obtain ⟨h, hh, he, hr⟩ := X.row_quotients hn ht hk o hv Q hQ
  have hU : X.large X.cover.top ∈ cobounded ℂ :=
    mem_of_superset X.cover.top_mem (X.U_subset_large X.cover.top)
  have hlim := (X.chart X.cover.top).quotient_infty hU (hn _) ht hk o hv
  have hlift : Tendsto (h X.cover.top) (cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0})
      (𝓝 (a ᵥ* (outerConstant C n)⁻¹)) := by
    apply hlim.congr'
    have htop : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}, z ∈ X.cover.U X.cover.top :=
      (show ∀ᶠ z : ℂ in cobounded ℂ, z ∈ X.cover.U X.cover.top from X.cover.top_mem).filter_mono inf_le_left
    have hnonreal : ∀ᶠ z : ℂ in cobounded ℂ ⊓ 𝓟 {z : ℂ | z.im ≠ 0}, z.im ≠ 0 :=
      Filter.eventually_inf_principal.mpr (Eventually.of_forall fun _ hz => hz)
    filter_upwards [htop, hnonreal] with z hz him
    exact (he _ z hz him).symm
  exact ⟨h, ⟨hh, hr, tendsto_infty_of_nonreal (X.cover.isOpen _) X.cover.top_mem (hh _).continuousOn hlift⟩, he⟩

/-- Scalar multiplication preserves a transition row and its value at infinity. -/
theorem transition_row_smul {ι : Type} {c : Cover ι} {m : ℕ} {Q : Transition c m}
    {a : Fin m → ℂ} {h : ι → ℂ → Fin m → ℂ} (hh : Q.IsRow a h) (s : ℂ) :
    Q.IsRow (s • a) (fun i z => s • h i z) where
  holo := fun i => (hh.holo i).const_smul s
  rel := fun i j z hz => by rw [Matrix.smul_vecMul, hh.rel i j z hz]
  infty := tendsto_const_nhds.smul hh.infty

end Solves
end CatalanCore.Uniform.Decay.Machine.RH

