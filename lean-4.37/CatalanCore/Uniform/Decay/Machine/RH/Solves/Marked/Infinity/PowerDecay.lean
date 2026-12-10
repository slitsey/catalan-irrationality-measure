module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.AffineDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.TupleDecay

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity

open Filter Topology CatalanMeasure.Parametric

theorem affine_power_decay (m h : ℕ → ℤ) (b q u v c T : ℝ) (hT : 0 < T)
    (hm : ∀ᶠ j : ℕ in atTop, 0 ≤ m j ∧ (m j : ℝ) = b * j + u)
    (hh : ∀ᶠ j : ℕ in atTop, 0 ≤ h j ∧ (h j : ℝ) = q * j + v)
    (hr : b * Real.log T + q * Real.log (1 + T) + c < 0) :
    Tendsto (fun j : ℕ => T ^ (m j).toNat * (1 + T) ^ (h j).toNat * Real.exp (c * j))
      atTop (𝓝 0) := by
  let r := b * Real.log T + q * Real.log (1 + T) + c
  let d := u * Real.log T + v * Real.log (1 + T)
  have ht := (affine_exponential_decay 0 1 r hr).mul_const (Real.exp d)
  simp only [zero_mul, zero_add, one_mul] at ht
  apply ht.congr'
  filter_upwards [hm, hh] with j hjm hjh
  have hmR : ((m j).toNat : ℝ) = (m j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjm.1
  have hhR : ((h j).toNat : ℝ) = (h j : ℝ) := by exact_mod_cast Int.toNat_of_nonneg hjh.1
  have hp (x : ℝ) (hx : 0 < x) (n : ℕ) : x ^ n = Real.exp ((n : ℝ) * Real.log x) := by
    rw [Real.exp_natCast_mul, Real.exp_log hx]
  rw [hp T hT, hp (1 + T) (by linarith), hmR, hhR, hjm.2, hjh.2]
  simp only [← Real.exp_add]
  congr 1
  dsimp [r, d]
  ring

theorem tuple_C_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).C : ℝ) = ((P.n0 + P.b0 + P.q0 + P.g0 : ℕ) : ℝ) * j + (offset P o).C := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.C, Parameters.L, Parameters.n,
    Parameters.b, Parameters.q, Parameters.g, offset]
  <;> ring

theorem tuple_g_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).g : ℝ) = (P.g0 : ℝ) * j + (offset P o).g := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.g, offset]

theorem tuple_n_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).n : ℝ) = (P.n0 : ℝ) * j + (offset P o).n := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.n, offset]

theorem tuple_h_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).h : ℝ) = (P.h0 : ℝ) * j + (offset P o).h := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.h, offset]

#print axioms affine_power_decay

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.Infinity
