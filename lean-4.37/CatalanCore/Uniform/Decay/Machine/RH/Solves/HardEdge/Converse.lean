module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Module

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Set Matrix
open scoped Matrix.Norms.Operator

/-- An entry bound for a column controls the corresponding entry of every row product. -/
theorem row_product_column_bound (v : Fin 4 → ℂ) (M : Mat) (a : Fin 4)
    {A B : ℝ} (hA : 0 ≤ A) (hv : ‖v‖ ≤ A) (hM : ∀ r, ‖M r a‖ ≤ B) :
    ‖(v ᵥ* M) a‖ ≤ 4 * A * B := by
  change ‖∑ r : Fin 4, v r * M r a‖ ≤ _
  calc
    _ ≤ ∑ r : Fin 4, ‖v r * M r a‖ := norm_sum_le _ _
    _ ≤ ∑ _ : Fin 4, A * B := by
      apply Finset.sum_le_sum
      intro r _
      rw [norm_mul]
      exact mul_le_mul ((norm_le_pi_norm v r).trans hv) (hM r) (norm_nonneg _) hA
    _ = _ := by simp; ring

/-- Holomorphic row multipliers preserve the physical endpoint orders. -/
theorem multiply_at_hard_edge {U V : Set ℂ} {p : Beta.Tuple} {t k : ℂ} {F : ℂ → Mat}
    (hF : SimpleEnd.ExactFrame (U \ {(-1 : ℂ)}) p t k F)
    (hV : IsOpen V) (hVU : V ⊆ U) (B : ℝ) (hB : 0 ≤ B)
    (hOrder : ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ∀ r a,
      ‖F z r a‖ ≤ if a = 2 then B * ‖z + 1‖ ^ (-1 / 2 : ℝ) else B)
    {h : ℂ → Fin 4 → ℂ} (hh : DifferentiableOn ℂ h V) :
    RowOn V p t k (fun z => h z ᵥ* F z) := by
  classical
  let V' := V \ {(-1 : ℂ)}
  have hpunc := hF.multiply (hV.sdiff isClosed_singleton)
    (show V' ⊆ U \ {(-1 : ℂ)} from fun z hz => ⟨hVU hz.1, hz.2⟩)
    (hh.mono sdiff_subset)
  constructor
  · have heq : {z : ℂ | z ∈ V \ {(-1 : ℂ)} ∧ z.im ≠ 0} = {z : ℂ | z ∈ V ∧ z.im ≠ 0} := by
      ext z
      constructor
      · exact fun hz => ⟨hz.1.1, hz.2⟩
      · intro hz
        refine ⟨⟨hz.1, ?_⟩, hz.2⟩
        intro he
        change z = -1 at he
        simpa [he] using hz.2
    simpa only [heq] using hpunc.holo
  · intro x hx hx1 hx0 hxOne
    apply hpunc.jump x ⟨hx, ?_⟩ hx1 hx0 hxOne
    intro he
    change (x : ℂ) = -1 at he
    apply hx1
    exact_mod_cast he
  · intro hz
    exact hpunc.zero ⟨hz, by norm_num⟩
  · intro hz
    exact hpunc.one ⟨hz, by norm_num⟩
  · intro heV
    let A := ‖h (-1)‖ + 1
    have hA : 0 ≤ A := by dsimp [A]; positivity
    have hnear : ∀ᶠ z in 𝓝 (-1 : ℂ), ‖h z‖ ≤ A := by
      apply (((hh (-1) heV).continuousWithinAt.continuousAt (hV.mem_nhds heV)).norm.tendsto.eventually
        (gt_mem_nhds (show ‖h (-1)‖ < A by dsimp [A]; linarith))).mono
      exact fun _ hz => hz.le
    refine ⟨4 * A * B, ?_⟩
    filter_upwards [hnear, hOrder] with z hz ho
    intro him
    have hb (a : Fin 4) : ‖(h z ᵥ* F z) a‖ ≤
        if a = 2 then 4 * A * B * ‖z + 1‖ ^ (-1 / 2 : ℝ) else 4 * A * B := by
      have ht := row_product_column_bound (h z) (F z) a hA hz (fun r => ho him r a)
      split_ifs at ht ⊢ <;> nlinarith [Real.rpow_nonneg (norm_nonneg (z + 1)) (-1 / 2 : ℝ)]
    exact ⟨by simpa using hb 0, by simpa using hb 1, by simpa using hb 2, by simpa using hb 3⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge




