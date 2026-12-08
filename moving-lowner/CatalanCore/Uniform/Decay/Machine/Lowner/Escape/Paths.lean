module

public import Mathlib.Analysis.Convex.PathConnected
public import Mathlib.Analysis.Normed.Module.Convex
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Analysis.Complex.Basic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux

open Set Filter Topology
open scoped NNReal

theorem lipschitz_affine (a b : ℝ) : LipschitzWith ‖a‖₊ (fun t : ℝ => a * t + b) := by
  apply LipschitzWith.of_dist_le_mul
  intro s t
  simp only [Real.dist_eq, NNReal.coe_mk, coe_nnnorm]
  rw [show a * s + b - (a * t + b) = a * (s - t) by ring, abs_mul, Real.norm_eq_abs]

theorem lipschitz_paste {f g : ℝ → ℂ} {K L : ℝ≥0} (hf : LipschitzWith K f)
    (hg : LipschitzWith L g) (T : ℝ) (he : f T = g T) :
    LipschitzWith (K + L) (fun t => if t ≤ T then f t else g t) := by
  have hcross (s t : ℝ) (hs : s ≤ T) (ht : T ≤ t) :
      dist (f s) (g t) ≤ ((K + L : ℝ≥0) : ℝ) * dist s t := by
    have h₁ := hf.dist_le_mul s T
    have h₂ := hg.dist_le_mul T t
    have htri := dist_triangle (f s) (f T) (g t)
    rw [he] at htri
    rw [he] at h₁
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs), neg_sub] at h₁
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr ht), neg_sub] at h₂
    rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr (hs.trans ht)), neg_sub, NNReal.coe_add]
    nlinarith [mul_nonneg K.coe_nonneg (sub_nonneg.mpr ht), mul_nonneg L.coe_nonneg (sub_nonneg.mpr hs)]
  apply LipschitzWith.of_dist_le_mul
  intro s t
  by_cases hs : s ≤ T <;> by_cases ht : t ≤ T
  · simp only [if_pos hs, if_pos ht]
    exact (hf.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)
  · simp only [if_pos hs, if_neg ht]
    exact hcross s t hs (lt_of_not_ge ht).le
  · simp only [if_neg hs, if_pos ht]
    simpa only [dist_comm] using hcross t s ht (lt_of_not_ge hs).le
  · simp only [if_neg hs, if_neg ht]
    exact (hg.dist_le_mul s t).trans (mul_le_mul_of_nonneg_right (by simp) dist_nonneg)

/-- A joining path with a global Lipschitz extension to the real parameter line. -/
def LipJoined (U : Set ℂ) (x y : ℂ) : Prop :=
  ∃ K : ℝ≥0, ∃ γ : ℝ → ℂ, LipschitzWith K γ ∧ γ 0 = x ∧ γ 1 = y ∧ ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U

theorem LipJoined.source {U : Set ℂ} {x y : ℂ} (h : LipJoined U x y) : x ∈ U := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := h
  simpa only [h0] using hU 0 (by constructor <;> norm_num)

theorem LipJoined.target {U : Set ℂ} {x y : ℂ} (h : LipJoined U x y) : y ∈ U := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := h
  simpa only [h1] using hU 1 (by constructor <;> norm_num)

theorem LipJoined.refl {U : Set ℂ} {x : ℂ} (hx : x ∈ U) : LipJoined U x x :=
  ⟨0, fun _ => x, LipschitzWith.const _, rfl, rfl, fun _ _ => hx⟩

theorem LipJoined.mono {U V : Set ℂ} {x y : ℂ} (h : LipJoined U x y) (hUV : U ⊆ V) : LipJoined V x y := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := h
  exact ⟨K, γ, hγ, h0, h1, fun t ht => hUV (hU t ht)⟩

theorem LipJoined.symm {U : Set ℂ} {x y : ℂ} (h : LipJoined U x y) : LipJoined U y x := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := h
  refine ⟨K, fun t => γ (1 - t), ?_, by simpa using h1, by simpa using h0, ?_⟩
  · simpa [Function.comp_def, sub_eq_add_neg, add_comm] using hγ.comp (lipschitz_affine (-1) 1)
  · intro t ht
    exact hU _ ⟨by linarith [ht.2], by linarith [ht.1]⟩

theorem LipJoined.trans {U : Set ℂ} {x y z : ℂ} (h : LipJoined U x y) (h' : LipJoined U y z) : LipJoined U x z := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := h
  obtain ⟨L, δ, hδ, h0', h1', hU'⟩ := h'
  have hγ' : LipschitzWith (K * 2) (fun t : ℝ => γ (2 * t)) := by simpa [Function.comp_def] using hγ.comp (lipschitz_affine 2 0)
  have hδ' : LipschitzWith (L * 2) (fun t : ℝ => δ (2 * t - 1)) := by simpa [Function.comp_def, sub_eq_add_neg] using hδ.comp (lipschitz_affine 2 (-1))
  have he : γ (2 * (1 / 2 : ℝ)) = δ (2 * (1 / 2 : ℝ) - 1) := by norm_num; exact h1.trans h0'.symm
  refine ⟨K * 2 + L * 2, fun t => if t ≤ (1 / 2 : ℝ) then γ (2 * t) else δ (2 * t - 1),
    lipschitz_paste hγ' hδ' (1 / 2) he, ?_, ?_, ?_⟩
  · simpa using h0
  · norm_num
    exact h1'
  · intro t ht
    change (if t ≤ (1 / 2 : ℝ) then γ (2 * t) else δ (2 * t - 1)) ∈ U
    split_ifs with hhalf
    · exact hU _ ⟨by linarith [ht.1], by linarith⟩
    · exact hU' _ ⟨by linarith, by linarith [ht.2]⟩

theorem convex_lipJoined {U : Set ℂ} (hU : Convex ℝ U) {x y : ℂ} (hx : x ∈ U) (hy : y ∈ U) : LipJoined U x y := by
  have hγ : LipschitzWith ‖y - x‖₊ (fun t : ℝ => x + t • (y - x)) := by
    apply LipschitzWith.of_dist_le_mul
    intro s t
    rw [dist_eq_norm, show x + s • (y - x) - (x + t • (y - x)) = (s - t) • (y - x) by module]
    simp [norm_smul, Real.dist_eq, mul_comm, ← Complex.ofReal_sub]
  exact ⟨_, _, hγ, by simp, by simp, fun t ht => hU.add_smul_sub_mem hx hy ht⟩

theorem LipJoined.joinedIn {U : Set ℂ} {x y : ℂ} (h : LipJoined U x y) : JoinedIn U x y := by
  obtain ⟨K, γ, hγ, h0, h1, hU⟩ := h
  refine ⟨{ toFun := fun t => γ t
            continuous_toFun := hγ.continuous.comp continuous_subtype_val
            source' := h0
            target' := h1 }, fun t => hU t t.property⟩

theorem reachable_open {U : Set ℂ} (hU : IsOpen U) (x : ℂ) : IsOpen {y | LipJoined U x y} := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy.target
  apply mem_of_superset (Metric.ball_mem_nhds y hr)
  intro z hz
  exact hy.trans ((convex_lipJoined (convex_ball y r) (Metric.mem_ball_self hr) hz).mono hball)

theorem unreachable_open {U : Set ℂ} (hU : IsOpen U) (x : ℂ) : IsOpen (U \ {y | LipJoined U x y}) := by
  apply isOpen_iff_mem_nhds.mpr
  intro y hy
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU y hy.1
  apply mem_of_superset (Metric.ball_mem_nhds y hr)
  intro z hz
  refine ⟨hball hz, fun hreach => hy.2 ?_⟩
  exact hreach.trans ((convex_lipJoined (convex_ball y r) hz (Metric.mem_ball_self hr)).mono hball)

theorem reachable_closure_inter {U : Set ℂ} (hU : IsOpen U) (x : ℂ) {z : ℂ}
    (hz : z ∈ closure {y | LipJoined U x y}) (hzU : z ∈ U) : LipJoined U x z := by
  by_contra hn
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp (unreachable_open hU x) z ⟨hzU, hn⟩
  obtain ⟨w, hw, hwz⟩ := Metric.mem_closure_iff.mp hz r hr
  exact (hball (by simpa only [Metric.mem_ball, dist_comm] using hwz)).2 hw

end CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
