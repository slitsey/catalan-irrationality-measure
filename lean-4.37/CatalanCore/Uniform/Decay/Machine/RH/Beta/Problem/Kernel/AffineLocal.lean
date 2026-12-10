module

public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.Kernel.RowCombination

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel
open Matrix Filter Topology Set Bornology

theorem affine_regular_bound {v : ℂ → Fin 4 → ℂ} (ξ : ℂ) (c : ℝ)
    (hc : ∃ C : ℝ, ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖v z‖ ≤ C) :
    ∃ C : ℝ, ∀ᶠ z in 𝓝 (c : ℂ), z.im ≠ 0 → ‖(z-ξ) • v z‖ ≤ C := by
  obtain ⟨C,hC⟩ := hc
  let B : ℝ := ‖(c : ℂ)‖+‖ξ‖+1
  have hb := continuous_norm.continuousAt.eventually
    (isOpen_Iio.eventually_mem (lt_add_one ‖(c : ℂ)‖))
  refine ⟨B*C, ?_⟩
  filter_upwards [hC,hb] with z hz hbz hi
  have hbz' : ‖z‖ < ‖(c : ℂ)‖+1 := hbz
  rw [norm_smul]
  have hs : ‖z-ξ‖ ≤ B := (norm_sub_le _ _).trans (by dsimp [B]; linarith)
  exact mul_le_mul hs (hz hi) (norm_nonneg _) (by dsimp [B]; positivity)

theorem affine_localRow {p : Tuple} {t k : ℂ} {v : ℂ → Fin 4 → ℂ}
    (hv : IsLocalRow p t k v) (ξ : ℂ) : IsLocalRow p t k (fun z => (z-ξ) • v z) := by
  refine ⟨(differentiableOn_id.sub_const ξ).smul hv.holo, ?_, ?_, ?_, ?_⟩
  · intro c hn h0 h1
    obtain ⟨F,hF,hrel⟩ := hv.jump c hn h0 h1
    refine ⟨fun z => (z-ξ) • F z, (analyticAt_id.sub analyticAt_const).smul hF, ?_⟩
    filter_upwards [hrel] with z hz
    constructor
    · intro hi
      rw [hz.1 hi]
    · intro hi
      rw [Matrix.smul_vecMul, hz.2 hi]
  · simpa only [Complex.ofReal_zero] using affine_regular_bound ξ 0 hv.zero
  · simpa only [Complex.ofReal_one] using affine_regular_bound ξ 1 hv.one
  · obtain ⟨C,hC⟩ := hv.neg_one
    let B : ℝ := 3+‖ξ‖
    have hb := continuous_norm.continuousAt.eventually
      (isOpen_Iio.eventually_mem (by norm_num : ‖(-1 : ℂ)‖ < 3))
    refine ⟨B*C, ?_⟩
    filter_upwards [hC,hb] with z hz hbz hi
    have hbz' : ‖z‖ < 3 := hbz
    obtain ⟨h0,h1,h2,h3⟩ := hz hi
    have hs : ‖z-ξ‖ ≤ B := (norm_sub_le _ _).trans (by dsimp [B]; linarith)
    have hB : 0 ≤ B := by dsimp [B]; positivity
    have he (i : Fin 4) : ‖((z-ξ) • v z) i‖ = ‖z-ξ‖ * ‖v z i‖ := by
      change ‖(z-ξ) * v z i‖ = _
      exact norm_mul _ _
    simp only [he]
    refine ⟨mul_le_mul hs h0 (norm_nonneg _) hB, mul_le_mul hs h1 (norm_nonneg _) hB,
      ?_, mul_le_mul hs h3 (norm_nonneg _) hB⟩
    calc
      _ ≤ B*(C*‖z+1‖^(-1/2 : ℝ)) := mul_le_mul hs h2 (norm_nonneg _) hB
      _ = _ := by ring

noncomputable def constantLastRow : ℂ → Fin 4 → ℂ := fun _ => Pi.single 3 1

theorem constantLast_localRow (p : Tuple) (t k : ℂ) : IsLocalRow p t k constantLastRow := by
  have hnorm : ‖(Pi.single (3 : Fin 4) (1 : ℂ) : Fin 4 → ℂ)‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    fin_cases i <;> simp
  refine ⟨differentiableOn_const _, ?_, ⟨1,?_⟩, ⟨1,?_⟩, ⟨1,?_⟩⟩
  · intro c hn h0 h1
    refine ⟨constantLastRow, analyticAt_const, Eventually.of_forall (fun z => ⟨fun _ => rfl, fun _ => ?_⟩)⟩
    funext i
    fin_cases i <;> simp [constantLastRow, Matrix.vecMul, dotProduct, Fin.sum_univ_succ, jump] <;> split_ifs <;> rfl
  · exact Eventually.of_forall (fun z hz => hnorm)
  · exact Eventually.of_forall (fun z hz => hnorm)
  · apply Eventually.of_forall
    intro z hz
    simp only [constantLastRow, Pi.single_apply]
    norm_num
    positivity

#print axioms affine_localRow
#print axioms constantLast_localRow
end CatalanCore.Uniform.Decay.Machine.RH.Beta.Kernel

