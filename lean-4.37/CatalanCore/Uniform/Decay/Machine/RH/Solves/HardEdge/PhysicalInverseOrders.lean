module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.InversePoint
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.FactorContinuity
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.Orders
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.ModelAnalytic
public import CatalanCore.Uniform.Decay.Machine.RH.Beta.Problem.CauchyBranches

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Filter Topology Matrix
open scoped Matrix.Norms.Operator

/-- The inverse physical frame has a bounded second-sheet row and inverse-root growth in the other rows. -/
theorem rawFrame_inverse_rows (p : Beta.Tuple) {m : ℂ} (hm : m ≠ 0)
    {H d : ℂ → ℂ} {E : ℂ → Mat} (hH : AnalyticAt ℂ H (-1)) (hH0 : H (-1) ≠ 0)
    (hd : AnalyticAt ℂ d (-1)) (hd0 : d (-1) ≠ 0)
    (hE : AnalyticAt ℂ E (-1)) (hE0 : IsUnit (E (-1))) :
    ∃ C > (0 : ℝ), ∀ᶠ z in 𝓝 (-1 : ℂ), z.im ≠ 0 → ∀ r a,
      ‖(rawFrame p m (phaseRoot H z) (d z) (E z) z)⁻¹ r a‖ ≤
        if r = 2 then C else C * ‖z + 1‖ ^ (-1 / 2 : ℝ) := by
  obtain ⟨hw, hw0, A, hA, hroot⟩ := phaseRoot_orders hH hH0
  obtain ⟨S, hS, hsroot⟩ := sq_inverse_order
  let Q : ℂ → ℂ := fun z => Beta.z₂ z ^ p.g
  let J : ℂ → Mat := fun z => decouple (Beta.z₂ z ^ (2 * p.g))
  have hQ : ContinuousAt Q (-1) := z₂_continuousAt_neg_one.zpow₀ p.g (Or.inl (Solves.z₂_ne_zero (-1)))
  have hQi := hQ.inv₀ (zpow_ne_zero _ (Solves.z₂_ne_zero (-1)))
  have hdi := hd.continuousAt.inv₀ hd0
  have hJ : ContinuousAt J (-1) := decouple_continuousAt
    (z₂_continuousAt_neg_one.zpow₀ (2 * p.g) (Or.inl (Solves.z₂_ne_zero (-1))))
    (zpow_ne_zero _ (Solves.z₂_ne_zero (-1)))
  have hEi := (analyticAt_matrix_inv hE hE0).continuousAt
  let N : ℂ → ℝ := fun z => ‖Q z‖ + ‖(Q z)⁻¹‖ + ‖(d z)⁻¹‖ + ‖J z‖ + ‖(E z)⁻¹‖
  have hN : ContinuousAt N (-1) := (((hQ.norm.add hQi.norm).add hdi.norm).add hJ.norm).add hEi.norm
  let B := N (-1) + 2 * A + S + 3
  have hN0 : 0 ≤ N (-1) := by dsimp [N]; positivity
  have hB1 : 1 ≤ B := by dsimp [B]; linarith
  have hB2 : 2 ≤ B := by dsimp [B]; linarith
  have hB0 : 0 ≤ B := le_trans (by norm_num) hB1
  have h2A : 2 * A ≤ B := by dsimp [B]; linarith
  have hSB : S ≤ B := by dsimp [B]; linarith
  have hNB : N (-1) + 1 ≤ B := by dsimp [B]; linarith
  have hnear : ∀ᶠ z in 𝓝 (-1 : ℂ), N z ≤ B :=
    ((hN.tendsto.eventually (gt_mem_nhds (show N (-1) < N (-1) + 1 by linarith))).mono fun _ hz => hz.le.trans hNB)
  have hsmall : ∀ᶠ z in 𝓝 (-1 : ℂ), ‖z + 1‖ < 1 := by
    have hc : ContinuousAt (fun z : ℂ => ‖z + 1‖) (-1) := by fun_prop
    exact hc.tendsto.eventually (gt_mem_nhds (by norm_num))
  refine ⟨16 * B ^ 4, by positivity, ?_⟩
  filter_upwards [hroot, scaledEdge_orders hw hw0 hm, hsroot, hnear, hsmall,
    hd.continuousAt.eventually_ne hd0] with z hz hg hs hn hsz hdz
  intro him r a
  let τ : ℝ := ‖z + 1‖ ^ (-1 / 2 : ℝ)
  have hzne : z + 1 ≠ 0 := by
    intro he
    apply him
    have hi := congrArg Complex.im he
    simpa using hi
  have hτ : 1 ≤ τ := Real.one_le_rpow_of_pos_of_le_one_of_nonpos
    (norm_pos_iff.mpr hzne) hsz.le (by norm_num)
  have hτ0 : 0 ≤ τ := le_trans (by norm_num) hτ
  have hQB : ‖Q z‖ ≤ B := by dsimp [N] at hn; linarith [norm_nonneg ((Q z)⁻¹), norm_nonneg ((d z)⁻¹), norm_nonneg (J z), norm_nonneg ((E z)⁻¹)]
  have hQiB : ‖(Q z)⁻¹‖ ≤ B := by dsimp [N] at hn; linarith [norm_nonneg (Q z), norm_nonneg ((d z)⁻¹), norm_nonneg (J z), norm_nonneg ((E z)⁻¹)]
  have hdB : ‖(d z)⁻¹‖ ≤ B := by dsimp [N] at hn; linarith [norm_nonneg (Q z), norm_nonneg ((Q z)⁻¹), norm_nonneg (J z), norm_nonneg ((E z)⁻¹)]
  have hJB : ‖J z‖ ≤ B := by dsimp [N] at hn; linarith [norm_nonneg (Q z), norm_nonneg ((Q z)⁻¹), norm_nonneg ((d z)⁻¹), norm_nonneg ((E z)⁻¹)]
  have hEiB : ‖(E z)⁻¹‖ ≤ B := by dsimp [N] at hn; linarith [norm_nonneg (Q z), norm_nonneg ((Q z)⁻¹), norm_nonneg ((d z)⁻¹), norm_nonneg (J z)]
  have hspec : ‖(Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹‖ ≤ B ^ 2 * τ := by
    have he : ‖(Beta.sq z * Beta.z₂ z ^ (-p.g))⁻¹‖ = ‖(Beta.sq z)⁻¹‖ * ‖Q z‖ := by
      simp [Q, _root_.zpow_neg, norm_mul, norm_inv, _root_.mul_inv_rev, mul_comm]
    rw [he]
    calc
      _ ≤ (S * τ) * B := mul_le_mul hs hQB (norm_nonneg _) (mul_nonneg hS.le hτ0)
      _ = S * (τ * B) := by ring
      _ ≤ B * (τ * B) := mul_le_mul_of_nonneg_right hSB (mul_nonneg hτ0 hB0)
      _ = B ^ 2 * τ := by ring
  have hscaled : ∀ b : Fin 2, ‖(scaledEdge m (phaseRoot H z))⁻¹ 0 b‖ ≤ B * τ ∧
      ‖(scaledEdge m (phaseRoot H z))⁻¹ 1 b‖ ≤ B := by
    intro b
    obtain ⟨h0, h1⟩ := (hg (hz.1 him)).2 b
    constructor
    · apply h0.trans
      calc
        _ ≤ 2 * (A * τ) := mul_le_mul_of_nonneg_left hz.2 (by norm_num)
        _ = (2 * A) * τ := by ring
        _ ≤ B * τ := mul_le_mul_of_nonneg_right h2A hτ0
    · exact h1.trans hB2
  have ht := rawFrame_inverse_orders_point p (E z) hm (hz.1 him) hdz
    (Beta.sq_ne_zero_offReal him) hB1 hτ hQiB hdB hspec hscaled r a
  have hconst : 16 * ‖J z‖ * B ^ 2 * ‖(E z)⁻¹‖ ≤ 16 * B ^ 4 := by
    calc
      _ ≤ 16 * B * B ^ 2 * B := by gcongr
      _ = _ := by ring
  change ‖(rawFrame p m (phaseRoot H z) (d z) (E z) z)⁻¹ r a‖ ≤ _ at ht
  by_cases hr : r = 2
  · simp only [if_pos hr, mul_one] at ht ⊢
    exact ht.trans hconst
  · simp only [if_neg hr] at ht ⊢
    exact ht.trans (mul_le_mul_of_nonneg_right hconst hτ0)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge


