module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked.PolynomialDecay
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Steps.Algebra

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology CatalanMeasure.Parametric

theorem tuple_b_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).b : ℝ) = (P.b0 : ℝ) * j + (offset P o).b := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.b, offset]

theorem tuple_q_real (P : Parameters) (j : ℕ) (o : Offset P) :
    ((Beta.tuple P j o).q : ℝ) = (P.q0 : ℝ) * j + (offset P o).q := by
  rw [StepsProof.tuple_add_offset]
  simp [StepsProof.addTuple, Beta.nominal, Parameters.q, offset]

theorem tuple_polynomial_decay {P : Parameters} (hP : Admissible P) (T : NNReal)
    (hT : 0 < (T : ℝ)) (c : ℝ)
    (hr : (P.b0 : ℝ) * Real.log T + (P.q0 : ℝ) * Real.log (1 + T) + c < 0)
    (o : Offset P) :
    Tendsto (fun j : ℕ =>
      (zeroPolynomialLipschitz (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat T : ℝ) *
        Real.exp (c * j)) atTop (𝓝 0) := by
  apply polynomial_affine_decay _ _ (P.b0 : ℝ) (P.q0 : ℝ)
    ((offset P o).b : ℝ) ((offset P o).q : ℝ) c T hT _ _ hr
  · filter_upwards [StepsProof.eventually_tuple_adm hP o] with j hj
    have hb : 1 ≤ (Beta.tuple P j o).b := hj.2.2.2.1
    have hc : ((Beta.tuple P j o).b.toNat : ℝ) = ((Beta.tuple P j o).b : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (Beta.tuple P j o).b)
    refine ⟨by omega, ?_⟩
    rw [hc, tuple_b_real]
  · filter_upwards [StepsProof.eventually_tuple_adm hP o] with j hj
    have hq : 1 ≤ (Beta.tuple P j o).q := hj.2.2.2.2.1
    have hc : ((Beta.tuple P j o).q.toNat : ℝ) = ((Beta.tuple P j o).q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega : 0 ≤ (Beta.tuple P j o).q)
    rw [hc, tuple_q_real]

theorem tuple_polynomial_uniform_small {P : Parameters} (hP : Admissible P) (T : NNReal)
    (hT : 0 < (T : ℝ)) (c : ℝ)
    (hr : (P.b0 : ℝ) * Real.log T + (P.q0 : ℝ) * Real.log (1 + T) + c < 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop, ∀ o : Offset P,
      (zeroPolynomialLipschitz (Beta.tuple P j o).b.toNat (Beta.tuple P j o).q.toNat T : ℝ) *
        Real.exp (c * j) < ε := by
  rw [Filter.eventually_all]
  intro o
  exact (tuple_polynomial_decay hP T hT c hr o).eventually (gt_mem_nhds hε)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
