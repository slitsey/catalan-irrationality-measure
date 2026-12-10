module

public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Finite
public import CatalanCore.Uniform.Decay.Machine.RH.LimitZero.Norm

@[expose] public section

set_option linter.style.longLine false
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.LimitZero

open InnerProductSpace MeasureTheory Metric Set Filter Topology

/-- A bounded function which is locally the norm of an analytic function, apart
from finitely many points, is constant away from those points. -/
theorem eq_of_bounded_of_locally_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] [CompleteSpace E] (K : Finset ℂ) (u : ℂ → ℝ)
    (hloc : ∀ x ∉ K, ∃ f : ℂ → E, AnalyticAt ℂ f x ∧ ∀ᶠ y in 𝓝 x, u y = ‖f y‖)
    (hbound : ∃ M : ℝ, ∀ x ∉ K, u x ≤ M) :
    ∀ z ∉ K, ∀ w ∉ K, u z = u w := by
  classical
  have hcont (x : ℂ) (hx : x ∉ K) : ContinuousAt u x := by
    obtain ⟨f, hf, hfu⟩ := hloc x hx
    exact hf.continuousAt.norm.congr_of_eventuallyEq hfu
  have hle (z w : ℂ) (hz : z ∉ K) (hw : w ∉ K) : u z ≤ u w := by
    rcases eq_or_ne z w with rfl | hzw
    · exact le_rfl
    apply le_of_forall_pos_le_add
    intro η hη
    let L : Finset ℂ := insert 0 (K.image (fun p => (p - w)⁻¹))
    let g : ℂ → ℝ := fun y => u (w + y⁻¹)
    have hreg (y : ℂ) (hy : y ∉ L) : w + y⁻¹ ∉ K := by
      intro hp
      have hy0 : y ≠ 0 := fun h => hy (h ▸ Finset.mem_insert_self _ _)
      have heq : ((w + y⁻¹) - w)⁻¹ = y := by simp
      apply hy
      apply Finset.mem_insert_of_mem
      rw [← heq]
      exact Finset.mem_image_of_mem _ hp
    have hgloc (y : ℂ) (hy : y ∉ L) : ∃ f : ℂ → E, AnalyticAt ℂ f y ∧ ∀ᶠ q in 𝓝 y, g q = ‖f q‖ := by
      have hy0 : y ≠ 0 := fun h => hy (h ▸ Finset.mem_insert_self _ _)
      have ha : AnalyticAt ℂ (fun q : ℂ => w + q⁻¹) y :=
        analyticAt_const.add (analyticAt_id.inv hy0)
      obtain ⟨f, hf, hfu⟩ := hloc _ (hreg y hy)
      exact ⟨fun q => f (w + q⁻¹), hf.comp (f := fun q : ℂ => w + q⁻¹) ha, ha.continuousAt.tendsto.eventually hfu⟩
    have hg : SubharmonicOn g (L : Set ℂ)ᶜ :=
      subharmonicOn_of_locally_norm L.finite_toSet.isClosed.isOpen_compl hgloc
    have hgc : ContinuousOn g (L : Set ℂ)ᶜ := hg.continuousOn
    obtain ⟨M, hM⟩ := hbound
    have hnear : ∀ᶠ y in 𝓝 w, u y < u w + η :=
      (hcont w hw).eventually (eventually_lt_nhds (lt_add_of_pos_right _ hη))
    obtain ⟨δ, hδ, hδu⟩ := Metric.eventually_nhds_iff.mp hnear
    let q : ℂ := (z - w)⁻¹
    have hq0 : q ≠ 0 := inv_ne_zero (sub_ne_zero.mpr hzw)
    let R : ℝ := ‖q‖ + δ⁻¹ + 1
    have hR : 0 < R := by dsimp [R]; positivity
    have hqR : ‖q‖ < R := by dsimp [R]; linarith [inv_pos.mpr hδ]
    have hRδ : R⁻¹ < δ := by
      apply (inv_lt_comm₀ hR hδ).mpr
      dsimp [R]
      linarith [norm_nonneg q]
    have hqb : q ∈ closure (ball (0 : ℂ) R) \ (L : Set ℂ) := by
      refine ⟨subset_closure (by simpa only [mem_ball, dist_zero_right] using hqR), ?_⟩
      intro hqL
      rcases Finset.mem_insert.mp hqL with hq | hq
      · exact hq0 hq
      obtain ⟨p, hp, hpq⟩ := Finset.mem_image.mp hq
      have hpeq : p = z := by
        have hi := congrArg Inv.inv hpq
        have hs : p - w = z - w := by simpa only [q, inv_inv] using hi
        exact sub_left_injective hs
      exact hz (hpeq ▸ hp)
    have hb : ∀ y ∈ frontier (ball (0 : ℂ) R) \ (L : Set ℂ), g y ≤ u w + η := by
      intro y hy
      have hyR : ‖y‖ = R := by
        simpa only [frontier_ball _ hR.ne', mem_sphere, dist_zero_right] using hy.1
      apply le_of_lt (hδu ?_)
      simpa only [dist_eq_norm, add_sub_cancel_left, norm_inv, hyR] using hRδ
    have hgball : SubharmonicOn g (ball (0 : ℂ) R \ (L : Set ℂ)) :=
      hg.mono (fun _ hy => hy.2)
    have hresult := hgball.le_of_le_frontier_finite L
      isOpen_ball isBounded_ball (hgc.mono (fun _ hy => hy.2))
      (fun y hy => hM _ (hreg y hy.2)) hb q hqb
    have heval : w + q⁻¹ = z := by dsimp [q]; rw [inv_inv]; ring
    simpa only [g, heval] using hresult
  intro z hz w hw
  exact le_antisymm (hle z w hz hw) (hle w z hw hz)

end CatalanCore.Uniform.Decay.Machine.RH.LimitZero


