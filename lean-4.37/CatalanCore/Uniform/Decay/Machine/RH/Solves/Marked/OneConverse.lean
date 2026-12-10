module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.OneExact

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

/-- Multiplication by the exact raw one frame restores all local physical row conditions. -/
theorem OneFrame.multiply {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : OneFrame U p t k F) (hV : IsOpen V) (hVU : V ⊆ U)
    {h : ℂ → Fin 4 → ℂ} (hh : DifferentiableOn ℂ h V) :
    RowOn V p t k (fun z => h z ᵥ* F z) := by
  constructor
  · intro z hz
    have hha := hh.analyticAt (hV.mem_nhds hz.1)
    have hopen : IsOpen {w : ℂ | w ∈ U ∧ w.im ≠ 0} :=
      hF.open_set.inter (isOpen_ne_fun Complex.continuous_im continuous_const)
    have hFa := hF.holo.analyticAt (hopen.mem_nhds ⟨hVU hz.1, hz.2⟩)
    exact (SimpleEnd.frame_row_product_analytic hha hFa).differentiableAt.differentiableWithinAt
  · intro x hx _ _ hx1
    obtain ⟨G, hG, _, he⟩ := hF.germ x (hVU hx) hx1
    refine ⟨fun z => h z ᵥ* G z,
      SimpleEnd.frame_row_product_analytic (hh.analyticAt (hV.mem_nhds hx)) hG, ?_⟩
    filter_upwards [he] with z hz
    constructor
    · intro him
      rw [hz.1 him]
    · intro him
      rw [Matrix.vecMul_vecMul, hz.2 him]
  · intro h0
    exact False.elim (hF.regular.2 (hVU h0))
  · intro h1
    obtain ⟨B, hB⟩ := hF.bound (hVU h1)
    have hH : ∀ᶠ z in 𝓝 (1 : ℂ), ‖h z‖ < ‖h 1‖ + 1 :=
      (hh.analyticAt (hV.mem_nhds h1)).continuousAt.norm.eventually (Iio_mem_nhds (lt_add_one _))
    refine ⟨4 * (‖h 1‖ + 1) * max B 0, ?_⟩
    filter_upwards [hH, hB] with z hzH hzB him
    calc
      _ ≤ (4 : ℝ) * ‖h z‖ * ‖F z‖ := LimitProof.norm_vecMul_le _ _
      _ ≤ 4 * (‖h 1‖ + 1) * max B 0 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hzH.le (by norm_num))
          ((hzB him).trans (le_max_left _ _)) (norm_nonneg _) (by positivity)
  · intro hn
    exact False.elim (hF.regular.1 (hVU hn))

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
