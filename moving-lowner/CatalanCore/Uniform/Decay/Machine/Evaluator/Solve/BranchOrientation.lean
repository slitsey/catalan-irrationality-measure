module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.CoefficientBranch

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.SolveAux
open Lowner.Integrals.Coefficients Set

/-- Select the reference-1 sheet of any continuous normalized square root. -/
noncomputable def orientBranch (y : ℝ → ℂ) (t : ℝ) : ℂ :=
  if 0<(y (1/2)).re then y t else -y t

theorem re_ne_zero_of_square_re_pos {z : ℂ} (h : 0<(z^2).re) : z.re≠0 := by
  intro hz
  have he : (z^2).re= -(z.im)^2 := by simp [pow_two,Complex.mul_re,hz]
  rw [he] at h
  nlinarith [sq_nonneg z.im]

/-- A rational midpoint inequality fixes the sheet; no exact algebraic midpoint
radical is added to the numerical unknowns. All remaining fields come from the
factored geometric path. -/
theorem regular_orientBranch {L : Layout} {M : ℚ×ℚ} {x : Fin L.parameterCount → ℝ}
    {y : ℝ → ℂ} (hM : normalizer M≠0)
    (hc : ContinuousOn y (Icc (0 : ℝ) 1))
    (hs : ∀ t∈Icc (0 : ℝ) 1,normalizer M^2*(y t)^2=blockValue L .radicand x t)
    (hy : ∀ t∈Icc (0 : ℝ) 1,y t≠0)
    (hd : ∀ t∈Icc (0 : ℝ) 1,blockValue L .denominator x t≠0)
    (hm : 0<(blockValue L .radicand x (1/2)/(normalizer M)^2).re) :
    Regular L M x (orientBranch y) := by
  have hhalf : (1/2 : ℝ)∈Icc 0 1 := by constructor <;> norm_num
  have hsq : (y (1/2))^2=blockValue L .radicand x (1/2)/(normalizer M)^2 := by
    apply (eq_div_iff (pow_ne_zero 2 hM)).2
    simpa only [mul_comm] using hs (1/2) hhalf
  have hne : (y (1/2)).re≠0 := re_ne_zero_of_square_re_pos (by rw [hsq]; exact hm)
  refine ⟨hM,?_,?_,?_,hd,?_⟩
  · unfold orientBranch
    split_ifs <;> first | exact hc | exact hc.neg
  · intro t ht
    unfold orientBranch
    split_ifs <;> simpa only [neg_sq] using hs t ht
  · intro t ht
    unfold orientBranch
    split_ifs <;> first | exact hy t ht | exact neg_ne_zero.mpr (hy t ht)
  · unfold orientBranch
    split_ifs with hp
    · exact hp
    · simp only [Complex.neg_re]
      have hn : (y (1/2)).re<0 := lt_of_le_of_ne (le_of_not_gt hp) hne
      linarith

#print axioms regular_orientBranch
end CatalanCore.Uniform.Decay.Machine.SolveAux
