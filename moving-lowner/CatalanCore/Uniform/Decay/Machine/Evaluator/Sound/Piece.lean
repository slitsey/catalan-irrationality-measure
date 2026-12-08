module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Defs
public import Mathlib.Topology.Order.IntermediateValue

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral
open MeasureTheory Set

private theorem poly_cont {n : ℕ} (p : List (Term n)) (x : Fin n → ℝ)
    {y : ℝ → ℂ} {s : Set ℝ} (hy : ContinuousOn y s) :
    ContinuousOn (fun t => polyVal p x t (y t)) s := by
  induction p with
  | nil => simp [polyVal]; fun_prop
  | cons m p ih =>
    simp only [polyVal, List.map_cons, List.sum_cons] at *
    exact (((continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.pow m.i)).mul
      (hy.pow m.j)).add ih)

theorem integrand_continuousOn {n : ℕ} {A : CurveIntegral n} {x : Fin n → ℝ}
    {y : ℝ → ℂ} (hy : A.IsBranch x y) : ContinuousOn (A.integrand x y) (Ioo 0 1) := by
  exact (poly_cont A.num x hy.1).div (poly_cont A.den x hy.1) (fun t ht => (hy.2.1 t ht).2.2)

theorem piece_interval_subset {a b : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1) :
    uIcc a b ⊆ Ioo (0 : ℝ) 1 := by
  intro t ht
  rcases mem_uIcc.mp ht with ht | ht <;> constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem PieceOK.branch_near {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {a b : ℝ} {Φ G : ℝ → ℂ} {r ρ ε : ℝ} (hp : A.PieceOK lo hi a b Φ G r ρ ε)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (hs : ‖y a - Φ a‖ ≤ r) : ∀ t ∈ uIcc a b, ‖y t - Φ t‖ ≤ ρ := by
  have hsub := piece_interval_subset ha hb
  have hc : ContinuousOn (fun t => ‖y t - Φ t‖) (uIcc a b) :=
    ((hy.1.mono hsub).sub hp.continuousOn).norm
  have hstart := hp.stay x hx a left_mem_uIcc (y a) (hy.2.1 a ha).1 hs
  intro t ht
  by_contra hn
  have hlarge : r < ‖y t - Φ t‖ := by
    by_contra h
    exact hn (hp.stay x hx t ht (y t) (hy.2.1 t (hsub ht)).1 (le_of_not_gt h))
  obtain ⟨u, hu, heq⟩ := isPreconnected_uIcc.intermediate_value left_mem_uIcc ht hc
    (show r ∈ Icc ‖y a - Φ a‖ ‖y t - Φ t‖ from ⟨hstart.trans hp.lt.le, hlarge.le⟩)
  have hu' := hp.stay x hx u hu (y u) (hy.2.1 u (hsub hu)).1 heq.le
  linarith [hp.lt]

theorem PieceOK.integral_error {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
    {a b : ℝ} {Φ G : ℝ → ℂ} {r ρ ε : ℝ} (hp : A.PieceOK lo hi a b Φ G r ρ ε)
    (ha : a ∈ Ioo (0 : ℝ) 1) (hb : b ∈ Ioo (0 : ℝ) 1)
    {x : Fin n → ℝ} {y : ℝ → ℂ} (hx : InBox lo hi x) (hy : A.IsBranch x y)
    (hs : ‖y a - Φ a‖ ≤ r) :
    ‖(∫ t in a..b, A.integrand x y t) - ∫ t in a..b, G t‖ ≤ |b - a| * ε := by
  have hsub := piece_interval_subset ha hb
  have hf : IntervalIntegrable (A.integrand x y) volume a b :=
    ((integrand_continuousOn hy).mono hsub).intervalIntegrable
  rw [← intervalIntegral.integral_sub hf hp.integrable]
  simpa [integrand, mul_comm] using intervalIntegral.norm_integral_le_of_norm_le_const
    (fun t ht => hp.near x hx t (uIoc_subset_uIcc ht) (y t)
      (hy.2.1 t (hsub (uIoc_subset_uIcc ht))).1
      (hp.branch_near ha hb hx hy hs t (uIoc_subset_uIcc ht))
      (hy.2.1 t (hsub (uIoc_subset_uIcc ht))).2.2)

end CatalanCore.Uniform.Decay.Machine.CurveIntegral


