module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Endpoints
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Segments

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

open Set Metric Filter Topology CatalanCore.Uniform.Decay.Machine.Lowner.EscapeAux
open scoped NNReal

/-- Replace an upper path in an open set by a Lipschitz path, avoiding finitely many real points. -/
theorem lipschitz_upper_path {U F : Set ℂ} (hU : IsOpen U) (hF : F.Finite)
    (hFreal : ∀ z ∈ F, z.im = 0) (γ : ℝ → ℂ) (hc : Continuous γ)
    (h0 : (γ 0).im = 0 ∧ 0 < (γ 0).re ∧ (γ 0).re < 1)
    (h1 : (γ 1).im = 0 ∧ -1 < (γ 1).re ∧ (γ 1).re < 0)
    (hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < (γ t).im)
    (hγU : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ U) :
    ∃ Λ : ℝ≥0, ∃ σ : ℝ → ℂ, LipschitzWith Λ σ ∧
      ((σ 0).im = 0 ∧ 0 < (σ 0).re ∧ (σ 0).re < 1) ∧
      ((σ 1).im = 0 ∧ -1 < (σ 1).re ∧ (σ 1).re < 0) ∧
      (∀ t ∈ Ioo (0 : ℝ) 1, 0 < (σ t).im) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, σ t ∈ U ∧ σ t ∉ F := by
  obtain ⟨r0, hr0, hB0⟩ := Metric.isOpen_iff.mp hU (γ 0) (hγU 0 (by constructor <;> norm_num))
  obtain ⟨r1, hr1, hB1⟩ := Metric.isOpen_iff.mp hU (γ 1) (hγU 1 (by constructor <;> norm_num))
  have hc0 : ContinuousAt γ 0 := hc.continuousAt
  have hc1 : ContinuousAt γ 1 := hc.continuousAt
  obtain ⟨d0, hd0, hγ0⟩ := Metric.continuousAt_iff.mp hc0 (r0 / 2) (by positivity)
  obtain ⟨d1, hd1, hγ1⟩ := Metric.continuousAt_iff.mp hc1 (r1 / 2) (by positivity)
  let a := min (d0 / 2) (1 / 4 : ℝ)
  let b := 1 - min (d1 / 2) (1 / 4 : ℝ)
  have ha0 : 0 < a := lt_min (by positivity) (by norm_num)
  have ha4 : a ≤ 1 / 4 := min_le_right _ _
  have hb1 : b < 1 := by dsimp [b]; have := lt_min (by positivity : 0 < d1 / 2) (by norm_num : (0 : ℝ) < 1 / 4); linarith
  have hb4 : 3 / 4 ≤ b := by dsimp [b]; have := min_le_right (d1 / 2) (1 / 4 : ℝ); linarith
  have hab : a < b := by linarith
  have hp0 : dist (γ a) (γ 0) < r0 / 2 := by
    apply hγ0
    rw [Real.dist_eq, sub_zero, abs_of_pos ha0]
    have := min_le_left (d0 / 2) (1 / 4 : ℝ)
    dsimp [a]
    linarith
  have hq1 : dist (γ b) (γ 1) < r1 / 2 := by
    apply hγ1
    rw [Real.dist_eq, abs_of_neg (by linarith : b - 1 < 0)]
    have := min_le_left (d1 / 2) (1 / 4 : ℝ)
    dsimp [b]
    linarith
  obtain ⟨x, hx, hxD, hxF⟩ := real_endpoint_near F hF (γ 0).re 0 1 (r0 / 2) h0.2.1 h0.2.2 (by positivity)
  obtain ⟨y, hy, hyD, hyF⟩ := real_endpoint_near F hF (γ 1).re (-1) 0 (r1 / 2) h1.2.1 h1.2.2 (by positivity)
  have hxreal : (((γ 0).re : ℝ) : ℂ) = γ 0 := Complex.ext rfl h0.1.symm
  have hyreal : (((γ 1).re : ℝ) : ℂ) = γ 1 := Complex.ext rfl h1.1.symm
  have hxB : (x : ℂ) ∈ ball (γ 0) r0 := by rw [mem_ball, ← hxreal]; linarith
  have hyB : (y : ℂ) ∈ ball (γ 1) r1 := by rw [mem_ball, ← hyreal]; linarith
  have hpB : γ a ∈ ball (γ 0) r0 := by rw [mem_ball]; linarith
  have hqB : γ b ∈ ball (γ 1) r1 := by rw [mem_ball]; linarith
  have hUp : IsOpen (U ∩ {z : ℂ | 0 < z.im}) := hU.inter (isOpen_lt continuous_const Complex.continuous_im)
  have hj : JoinedIn (U ∩ {z : ℂ | 0 < z.im}) (γ a) (γ b) := by
    refine ⟨{ toFun := fun t => γ (a + (b - a) * t)
              continuous_toFun := by fun_prop
              source' := by simp
              target' := by congr 1; simp }, ?_⟩
    intro t
    have ht0 : (0 : ℝ) < a + (b - a) * t := by nlinarith [t.property.1, t.property.2]
    have ht1 : a + (b - a) * t < (1 : ℝ) := by nlinarith [t.property.1, t.property.2]
    exact ⟨hγU _ ⟨ht0.le, ht1.le⟩, hpos _ ⟨ht0, ht1⟩⟩
  obtain ⟨K, v, hv, hv0, hv1, hvU⟩ := lipJoined_of_joinedIn hUp hj
  have hfirst : ∀ t ∈ Icc (0 : ℝ) 1, (x : ℂ) + t • (γ a - x) ∈ U := by
    intro t ht
    exact hB0 ((convex_ball (γ 0) r0).add_smul_sub_mem hxB hpB ht)
  have hlast : ∀ t ∈ Icc (0 : ℝ) 1, γ b + t • ((y : ℂ) - γ b) ∈ U := by
    intro t ht
    exact hB1 ((convex_ball (γ 1) r1).add_smul_sub_mem hqB hyB ht)
  obtain ⟨Λ, σ, hσ, hσ0, hσ1, hσU, hσpos⟩ := upper_path_from_middle (x : ℂ) (y : ℂ)
    (γ a) (γ b) (by simp) (by simp) v K hv hv0 hv1 hvU hfirst hlast
  refine ⟨Λ, σ, hσ, ?_, ?_, hσpos, ?_⟩
  · simpa only [hσ0, Complex.ofReal_im, Complex.ofReal_re] using And.intro (rfl : (0 : ℝ) = 0) (show 0 < x ∧ x < 1 from hx)
  · simpa only [hσ1, Complex.ofReal_im, Complex.ofReal_re] using And.intro (rfl : (0 : ℝ) = 0) (show -1 < y ∧ y < 0 from hy)
  · intro t ht
    refine ⟨hσU t ht, ?_⟩
    by_cases ht0 : t = 0
    · subst t
      simpa only [hσ0] using hxF
    by_cases ht1 : t = 1
    · subst t
      simpa only [hσ1] using hyF
    have hti : t ∈ Ioo (0 : ℝ) 1 := ⟨by rcases ht with ⟨h, _⟩; exact lt_of_le_of_ne h (Ne.symm ht0),
      lt_of_le_of_ne ht.2 ht1⟩
    intro hFσ
    have hh := hFreal (σ t) hFσ
    have hp := hσpos t hti
    linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

