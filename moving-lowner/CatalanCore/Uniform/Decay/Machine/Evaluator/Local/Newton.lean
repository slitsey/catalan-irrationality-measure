module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Movement
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Topology.MetricSpace.Contracting
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LocalProof
open Set Metric
variable {n : ℕ}

theorem movement_fixed (p : List (Term n)) {x xd wd : Fin n → ℝ} {t W r : ℝ} {c z : ℂ}
    (hx : ∀ k, |x k - xd k| ≤ wd k) (ht : |t| ≤ 1) (hc : ‖c‖ ≤ W) (hz : ‖z - c‖ ≤ r) :
    ‖polyVal p x t z - polyVal p xd t c‖ ≤
      absVal p (|xd| + wd) 1 (W + r) - absVal p |xd| 1 W := by
  simpa using movement p (x := xd) (x' := x) (X := |xd|) (dX := wd)
    (t := t) (t' := t) (T := 1) (dT := 0) (W := W) (dW := r)
    (fun _ => le_rfl) hx ht (by simp) hc hz

theorem slope_bound (p : List (Term n)) {x xd wd : Fin n → ℝ} {t W r : ℝ} {c q z : ℂ}
    (hx : ∀ k, |x k - xd k| ≤ wd k) (ht : |t| ≤ 1) (hc : ‖c‖ ≤ W) (hz : ‖z - c‖ ≤ r)
    (hs : ‖1 - q * polyVal (derivY p) xd t c‖ ≤ 1 / 16)
    (hs' : ‖q‖ * (absVal (derivY p) (|xd| + wd) 1 (W + r) - absVal (derivY p) |xd| 1 W) ≤ 1 / 16) :
    ‖1 - q * polyVal (derivY p) x t z‖ ≤ 1 / 8 := by
  calc
    _ = ‖(1 - q * polyVal (derivY p) xd t c) - q * (polyVal (derivY p) x t z - polyVal (derivY p) xd t c)‖ := by congr 1; ring
    _ ≤ ‖1 - q * polyVal (derivY p) xd t c‖ + ‖q‖ * ‖polyVal (derivY p) x t z - polyVal (derivY p) xd t c‖ := by simpa only [norm_mul] using norm_sub_le (1 - q * polyVal (derivY p) xd t c) (q * (polyVal (derivY p) x t z - polyVal (derivY p) xd t c))
    _ ≤ 1 / 16 + 1 / 16 := add_le_add hs ((mul_le_mul_of_nonneg_left (movement_fixed (derivY p) hx ht hc hz) (norm_nonneg _)).trans hs')
    _ = _ := by norm_num

theorem newton_lipschitz {g g' : ℂ → ℂ} {c q u v : ℂ} {r : ℝ}
    (hd : ∀ z, HasDerivAt g (g' z) z)
    (hs : ∀ z, ‖z - c‖ ≤ r → ‖1 - q * g' z‖ ≤ 1 / 8)
    (hu : ‖u - c‖ ≤ r) (hv : ‖v - c‖ ≤ r) :
    ‖(v - q * g v) - (u - q * g u)‖ ≤ 1 / 8 * ‖v - u‖ := by
  exact Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (fun z hz => ((hasDerivAt_id z).sub ((hd z).const_mul q)).hasDerivWithinAt)
    (fun z hz => hs z (by simpa only [mem_closedBall, dist_eq_norm] using hz))
    (convex_closedBall c r) (by simpa only [mem_closedBall, dist_eq_norm] using hu)
    (by simpa only [mem_closedBall, dist_eq_norm] using hv)

theorem root_bound {g g' : ℂ → ℂ} {c q z : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hd : ∀ z, HasDerivAt g (g' z) z)
    (hs : ∀ z, ‖z - c‖ ≤ r → ‖1 - q * g' z‖ ≤ 1 / 8)
    (hz : ‖z - c‖ ≤ r) (hg : g z = 0) :
    ‖z - c‖ ≤ 8 / 7 * ‖q‖ * ‖g c‖ := by
  have hL := newton_lipschitz hd hs (u := c) (v := z) (by simpa) hz
  have htri : ‖z - c‖ ≤ ‖z - (c - q * g c)‖ + ‖c - q * g c - c‖ := by simpa only [dist_eq_norm] using dist_triangle z (c - q * g c) c
  simp only [hg, mul_zero, sub_zero] at hL
  have hn : ‖c - q * g c - c‖ = ‖q‖ * ‖g c‖ := by
    rw [show c - q * g c - c = -(q * g c) by ring, norm_neg, norm_mul]
  rw [hn] at htri
  nlinarith

theorem root_exists {g g' : ℂ → ℂ} {c q : ℂ} {r ρ : ℝ}
    (hρ : 0 ≤ ρ) (hρr : ρ ≤ r) (hd : ∀ z, HasDerivAt g (g' z) z)
    (hs : ∀ z, ‖z - c‖ ≤ r → ‖1 - q * g' z‖ ≤ 1 / 8)
    (hres : 8 / 7 * ‖q‖ * ‖g c‖ ≤ ρ) : ∃ z, g z = 0 ∧ ‖z - c‖ ≤ ρ := by
  let T : ℂ → ℂ := fun z => z - q * g z
  have hc : ‖c - c‖ ≤ r := by simp; linarith
  have hq : q ≠ 0 := by
    intro h; have hh := hs c hc; simp [h] at hh; norm_num at hh
  have hmaps : MapsTo T (closedBall c ρ) (closedBall c ρ) := by
    intro z hz
    have hz' : ‖z - c‖ ≤ ρ := by simpa only [mem_closedBall, dist_eq_norm] using hz
    have hL := newton_lipschitz hd hs hc (hz'.trans hρr)
    have htri : ‖T z - c‖ ≤ ‖T z - T c‖ + ‖T c - c‖ := by simpa only [dist_eq_norm] using dist_triangle (T z) (T c) c
    have hn : ‖T c - c‖ = ‖q‖ * ‖g c‖ := by
      dsimp [T]; rw [show c - q * g c - c = -(q * g c) by ring, norm_neg, norm_mul]
    rw [hn] at htri
    simp only [mem_closedBall, dist_eq_norm]
    dsimp [T] at htri ⊢
    nlinarith
  have hcontract : ContractingWith (1 / 8 : NNReal) (hmaps.restrict T _ _) := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul ?_⟩
    intro u v
    simpa only [dist_eq_norm, Subtype.dist_eq, MapsTo.val_restrict_apply, T, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
      using newton_lipschitz hd hs
        ((show ‖(v : ℂ) - c‖ ≤ ρ from (by simpa only [mem_closedBall, dist_eq_norm] using v.property)).trans hρr)
        ((show ‖(u : ℂ) - c‖ ≤ ρ from (by simpa only [mem_closedBall, dist_eq_norm] using u.property)).trans hρr)
  obtain ⟨z, hz, hfix, _⟩ := hcontract.exists_fixedPoint' isClosed_closedBall.isComplete hmaps
    (x := c) (by simpa) (edist_ne_top _ _)
  refine ⟨z, ?_, by simpa only [mem_closedBall, dist_eq_norm] using hz⟩
  have hh : q * g z = 0 := by have := hfix.eq; dsimp [T] at this; linear_combination -this
  exact (mul_eq_zero.mp hh).resolve_left hq

end CatalanCore.Uniform.Decay.Machine.LocalProof


