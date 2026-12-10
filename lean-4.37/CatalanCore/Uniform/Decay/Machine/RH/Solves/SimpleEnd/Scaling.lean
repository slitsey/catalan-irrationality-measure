module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Pullback
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Cubic

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

def airyScale (j : ℕ) : ℝ := (j : ℝ) ^ (2 / 3 : ℝ)

theorem airyScale_nonneg (j : ℕ) : 0 ≤ airyScale j := Real.rpow_nonneg (Nat.cast_nonneg _) _

theorem airyScale_pos {j : ℕ} (hj : 0 < j) : 0 < airyScale j :=
  Real.rpow_pos_of_pos (Nat.cast_pos.mpr hj) _

theorem airyScale_tendsto : Tendsto airyScale atTop atTop :=
  (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 2 / 3)).comp tendsto_natCast_atTop_atTop

theorem airyScale_cpow (j : ℕ) (p : ℝ) :
    (airyScale j : ℂ) ^ (p : ℂ) = (((j : ℝ) ^ ((2 / 3 : ℝ) * p) : ℝ) : ℂ) := by
  rw [← Complex.ofReal_cpow (airyScale_nonneg j)]
  dsimp only [airyScale]
  rw [← Real.rpow_mul (Nat.cast_nonneg j)]

theorem airyScale_phase (j : ℕ) (z : ℂ) :
    AiryProof.phase ((airyScale j : ℂ) * z) = (j : ℂ) * AiryProof.phase z := by
  have hp : (airyScale j : ℂ) ^ (3 / 2 : ℂ) = (j : ℂ) := by
    have he := airyScale_cpow j (3 / 2)
    norm_num at he
    exact he
  unfold AiryProof.phase
  rw [Complex.ofReal_mul_cpow (airyScale_nonneg j), hp]
  ring

theorem airyScale_quarter (j : ℕ) (z : ℂ) :
    ((airyScale j : ℂ) * z) ^ (1 / 4 : ℂ) =
      (((j : ℝ) ^ (1 / 6 : ℝ) : ℝ) : ℂ) * z ^ (1 / 4 : ℂ) := by
  rw [Complex.ofReal_mul_cpow (airyScale_nonneg j)]
  have he := airyScale_cpow j (1 / 4)
  norm_num at he
  rw [he]

theorem airyScale_arg {j : ℕ} (hj : 0 < j) (z : ℂ) :
    ((airyScale j : ℂ) * z).arg = z.arg := Complex.arg_ofReal_mul (airyScale_pos hj) z

theorem coordinate_nonzero_punctured {f : ℂ → ℂ} {e : ℂ}
    (hf : AnalyticAt ℂ f e) (hdf : deriv f e ≠ 0) :
    ∀ᶠ z in 𝓝[≠] e, f z ≠ 0 := by
  rcases hf.eventually_eq_zero_or_eventually_ne_zero with hz | hz
  · have he : f =ᶠ[𝓝 e] fun _ : ℂ => 0 := hz
    have hd : deriv f e = 0 := by simpa using he.deriv_eq
    exact False.elim (hdf hd)
  · exact hz

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
