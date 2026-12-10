module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ExactExtension

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

structure ExactFrame (U : Set ℂ) (p : Beta.Tuple) (t k : ℂ) (F : ℂ → Mat) : Prop where
  open_set : IsOpen U
  regular : (-1 : ℂ) ∉ U ∧ (0 : ℂ) ∉ U ∧ (1 : ℂ) ∉ U
  unit : ∀ z ∈ U, z.im ≠ 0 → IsUnit (F z)
  holo : DifferentiableOn ℂ F {z | z ∈ U ∧ z.im ≠ 0}
  germ : ∀ x : ℝ, (x : ℂ) ∈ U → ∃ G : ℂ → Mat,
    AnalyticAt ℂ G x ∧ IsUnit (G x) ∧ ∀ᶠ z in 𝓝 (x : ℂ),
      (0 < z.im → F z = G z) ∧ (z.im < 0 → F z * Beta.jump p t k x z = G z)

theorem nonreal_open : IsOpen {z : ℂ | z.im ≠ 0} :=
  isClosed_singleton.isOpen_compl.preimage Complex.continuous_im

theorem ExactFrame.quotient {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : ExactFrame U p t k F) (hV : IsOpen V) (hVU : V ⊆ U)
    {v : ℂ → Fin 4 → ℂ} (hv : RowOn V p t k v) :
    ∃ h : ℂ → Fin 4 → ℂ, DifferentiableOn ℂ h V ∧
      ∀ z ∈ V, z.im ≠ 0 → h z = v z ᵥ* (F z)⁻¹ := by
  apply off_real_germ_extension
  intro x hx
  by_cases him : x.im = 0
  · let r : ℝ := x.re
    have hr : (r : ℂ) = x := by apply Complex.ext <;> simp [r, him]
    have hxV : (r : ℂ) ∈ V := hr.symm ▸ hx
    have hxU := hVU hxV
    have hm : r ≠ -1 := fun he => hF.regular.1 (by simpa [he] using hxU)
    have h0 : r ≠ 0 := fun he => hF.regular.2.1 (by simpa [he] using hxU)
    have h1 : r ≠ 1 := fun he => hF.regular.2.2 (by simpa [he] using hxU)
    obtain ⟨G, hG, hGu, heF⟩ := hF.germ r hxU
    obtain ⟨w, hw, hev⟩ := hv.jump r hxV hm h0 h1
    have hnear : ∀ᶠ z in 𝓝 (r : ℂ), z.im ≠ 0 → IsUnit (F z) := by
      filter_upwards [hF.open_set.mem_nhds hxU] with z hz
      exact hF.unit z hz
    simpa only [hr] using row_quotient_boundary_germ hG hGu hw hnear heF hev
  · have hxN : x ∈ {z : ℂ | z ∈ V ∧ z.im ≠ 0} := ⟨hx, him⟩
    have hNa : AnalyticAt ℂ v x := hv.holo.analyticAt ((hV.inter nonreal_open).mem_nhds hxN)
    have hFa : AnalyticAt ℂ F x :=
      hF.holo.analyticAt ((hF.open_set.inter nonreal_open).mem_nhds ⟨hVU hx, him⟩)
    exact ⟨fun z => v z ᵥ* (F z)⁻¹,
      frame_row_product_analytic hNa (analyticAt_matrix_inv hFa (hF.unit x (hVU hx) him)),
      Eventually.of_forall (fun _ _ => rfl)⟩

theorem ExactFrame.multiply {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : ExactFrame U p t k F) (hV : IsOpen V) (hVU : V ⊆ U)
    {h : ℂ → Fin 4 → ℂ} (hh : DifferentiableOn ℂ h V) :
    RowOn V p t k (fun z => h z ᵥ* F z) := by
  constructor
  · intro z hz
    have hha := hh.analyticAt (hV.mem_nhds hz.1)
    have hFa := hF.holo.analyticAt
      ((hF.open_set.inter nonreal_open).mem_nhds ⟨hVU hz.1, hz.2⟩)
    exact (frame_row_product_analytic hha hFa).differentiableAt.differentiableWithinAt
  · intro x hx _ _ _
    obtain ⟨G, hG, _, he⟩ := hF.germ x (hVU hx)
    refine ⟨fun z => h z ᵥ* G z,
      frame_row_product_analytic (hh.analyticAt (hV.mem_nhds hx)) hG, ?_⟩
    filter_upwards [he] with z hz
    constructor
    · intro him; rw [hz.1 him]
    · intro him; rw [Matrix.vecMul_vecMul, hz.2 him]
  · intro hz
    exact False.elim (hF.regular.2.1 (hVU hz))
  · intro hz
    exact False.elim (hF.regular.2.2 (hVU hz))
  · intro hz
    exact False.elim (hF.regular.1 (hVU hz))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
