module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Identity
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Algebra.Polynomial.Roots

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Metric Polynomial CoverAux

/-- A holomorphic square root on the upper side of an even-order analytic
zero has an analytic continuation across the boundary point. -/
theorem upper_even_square_extension {f F : ℂ → ℂ} (m : ℕ)
    (hf : DifferentiableOn ℂ f upper) (hF : AnalyticAt ℂ F 0) (hF0 : F 0 ≠ 0)
    (he : ∀ᶠ u in 𝓝[upper] (0 : ℂ), f u^2 = (u^m)^2*F u) :
    ∃ K : ℂ → ℂ, AnalyticAt ℂ K 0 ∧ K 0 ≠ 0 ∧
      f =ᶠ[𝓝[upper] (0 : ℂ)] (fun u => u^m*K u) := by
  let R : ℂ → ℂ := fun u => (F 0)^((2 : ℂ)⁻¹)*(F u/F 0)^((2 : ℂ)⁻¹)
  have hR : AnalyticAt ℂ R 0 := by
    apply analyticAt_const.mul
    apply (hF.div analyticAt_const hF0).cpow analyticAt_const
    change F 0/F 0 ∈ Complex.slitPlane
    rw [div_self hF0]
    simp [Complex.mem_slitPlane_iff]
  have hsqrt : ∀ z : ℂ, (z^((2 : ℂ)⁻¹))^2 = z := by
    intro z
    simpa only [Nat.cast_ofNat] using Complex.cpow_nat_inv_pow z (by decide : (2 : ℕ) ≠ 0)
  have hR2 : ∀ u, R u^2 = F u := by
    intro u
    dsimp only [R]
    rw [mul_pow,hsqrt,hsqrt]
    exact mul_div_cancel₀ _ hF0
  have hR0 : R 0 ≠ 0 := by intro hh; have hx := hR2 0; rw [hh,zero_pow two_ne_zero] at hx; exact hF0 hx.symm
  have hloc := (hR.eventually_analyticAt.and (hR.continuousAt.eventually_ne hR0)).and
    (eventually_nhdsWithin_iff.mp he)
  obtain ⟨r,hr,hball⟩ := Metric.eventually_nhds_iff.mp hloc
  let D : Set ℂ := ball (0 : ℂ) r ∩ upper
  let c : ℂ → ℂ := fun u => f u/(u^m*R u)
  have hden : ∀ u ∈ D, u^m*R u ≠ 0 := by
    intro u hu
    exact mul_ne_zero (pow_ne_zero m (upper_ne_zero hu.2)) (hball (mem_ball.mp hu.1)).1.2
  have hc : ContinuousOn c D := by
    have hRc : ContinuousOn R D :=
      fun u hu => (hball (mem_ball.mp hu.1)).1.1.continuousAt.continuousWithinAt
    exact (hf.continuousOn.mono inter_subset_right).div ((continuousOn_id.pow m).mul hRc) hden
  have hc2 : ∀ u ∈ D, c u^2 = 1 := by
    intro u hu
    change (f u/(u^m*R u))^2 = 1
    rw [div_pow,mul_pow,(hball (mem_ball.mp hu.1)).2 hu.2,hR2]
    exact div_self (mul_ne_zero (pow_ne_zero 2 (pow_ne_zero m (upper_ne_zero hu.2))) (by
      have hh := (hball (mem_ball.mp hu.1)).1.2
      rw [← hR2 u]
      exact pow_ne_zero 2 hh))
  have hpoly : (Polynomial.X^2-Polynomial.C (1 : ℂ) : Polynomial ℂ) ≠ 0 := by
    intro hh
    have hc := congrArg (fun p : Polynomial ℂ => p.coeff 2) hh
    norm_num [Polynomial.coeff_one] at hc
  have hfinite : (c '' D).Finite := by
    apply (Polynomial.finite_setOf_isRoot hpoly).subset
    rintro _ ⟨u,hu,rfl⟩
    change Polynomial.IsRoot (Polynomial.X^2-Polynomial.C (1 : ℂ)) (c u)
    simpa only [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,
      Polynomial.eval_C,sub_eq_zero] using hc2 u hu
  have hconst := (((convex_ball (0 : ℂ) r).inter upper_convex).isPreconnected.image c hc).isDiscrete_iff_subsingleton.mp
    hfinite.isDiscrete
  haveI : NeBot (𝓝[upper] (0 : ℂ)) :=
    mem_closure_iff_nhdsWithin_neBot.mp (real_mem_closure_upper 0)
  have hb : ∀ᶠ u in 𝓝[upper] (0 : ℂ), u ∈ ball (0 : ℂ) r :=
    nhdsWithin_le_nhds (ball_mem_nhds 0 hr)
  obtain ⟨u0,hu0b,hu0u⟩ := (hb.and self_mem_nhdsWithin).exists
  have hu0 : u0 ∈ D := ⟨hu0b,hu0u⟩
  have hc0 : c u0 ≠ 0 := by intro hh; have hx := hc2 u0 hu0; rw [hh,zero_pow two_ne_zero] at hx; exact zero_ne_one hx
  refine ⟨fun u => c u0*R u,analyticAt_const.mul hR,mul_ne_zero hc0 hR0,?_⟩
  filter_upwards [hb,self_mem_nhdsWithin] with u hub huu
  have hu : u ∈ D := ⟨hub,huu⟩
  have hec : c u = c u0 := hconst ⟨u,hu,rfl⟩ ⟨u0,hu0,rfl⟩
  have heq : f u = c u0*(u^m*R u) := (div_eq_iff (hden u hu)).mp hec
  change f u = u^m*(c u0*R u)
  rw [heq]
  ring

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
