module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.LowerMatchingScalars

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Metric Matrix CatalanMeasure.Parametric
open ContourProof

theorem cb_intervalSq_reflection {z : ℂ} (hm : -1 < z.re) (hp : z.re < 1) :
    intervalSq 2 (star z) = -star (intervalSq 2 z) := by
  have h1 : 1-z ∈ Complex.slitPlane := Or.inl (by simpa using sub_pos.mpr hp)
  have h2 : 1+z ∈ Complex.slitPlane := Or.inl (by simp only [Complex.add_re, Complex.one_re]; linarith)
  have he1 : (1-star z)^(1/2 : ℂ) = star ((1-z)^(1/2 : ℂ)) := by
    simpa only [Complex.star_def, map_sub, map_one, map_div₀, map_ofNat] using
      Complex.conj_cpow (1-z) (1/2 : ℂ) (Complex.slitPlane_arg_ne_pi h1)
  have he2 : (1+star z)^(1/2 : ℂ) = star ((1+z)^(1/2 : ℂ)) := by
    simpa only [Complex.star_def, map_add, map_one, map_div₀, map_ofNat] using
      Complex.conj_cpow (1+z) (1/2 : ℂ) (Complex.slitPlane_arg_ne_pi h2)
  change Complex.I * (1-star z)^(1/2 : ℂ) * (1+star z)^(1/2 : ℂ) =
    -star (Complex.I * (1-z)^(1/2 : ℂ) * (1+z)^(1/2 : ℂ))
  rw [he1, he2, star_mul', star_mul']
  simp

theorem cb_endpointD_reflection (P : Parameters) (o : Offset P) {z : ℂ}
    (hm : -1 < z.re) (hp : z.re < 1) :
    star (endpointD 1 P o 0 (star z)) = endpointD 1 P o 1 z ∧
      star (endpointD 1 P o 1 (star z)) = endpointD 1 P o 0 z := by
  have hs := cb_intervalSq_reflection hm hp
  constructor <;>
    simp only [endpointD, ite_true, intervalOffsetRow, show (0 : Fin 2) = 0 by rfl,
      show (1 : Fin 2) ≠ 0 by norm_num, ite_false, hs]
  all_goals simp [star_mul', star_zpow₀, star_add, star_sub, star_neg, star_div₀, star_one, sub_eq_add_neg]

/-- The reflected cb identity swaps the two analytic offset weights. -/
theorem EndDisc.lower_cb_raw_cancellation {P : Parameters} (hP : Admissible P) {C : Curve P}
    {E : EndpointPhases C 1} (B : EndDisc E) (j : ℕ) (o : Offset P) {z : ℂ}
    (hz : z ∈ ball (C.cb : ℂ) B.radius) (him : z.im < 0)
    (hm : -1 < z.re) (hp : z.re < 1) (hroot : intervalSq 2 (star z) = Beta.sq (star z)) :
    Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z)*
      Beta.z₂ z^(2*(Beta.tuple P j o).g)*endpointD 1 P o 1 z =
      gapPhase C j*endpointD 1 P o 0 z := by
  have hsi : 0 < (star z).im := by simpa [Complex.star_def] using neg_pos.mpr him
  have he := congrArg star (B.cb_raw_cancellation hP j o (B.phaseDisc.star_mem hz) hsi hroot)
  have hd := cb_endpointD_reflection P o hm hp
  have hq : star (Beta.z₂ (star z)) = Beta.z₂ z := by rw [z₂_star_nonreal him.ne, star_star]
  have hκ : star (gapPhase C j) = (gapPhase C j)⁻¹ := by
    simpa only [Complex.star_def] using (Complex.inv_eq_conj (gapPhase_norm C j)).symm
  have hexp : star (Complex.exp (((P.n0*j : ℝ) : ℂ)*E.A (star z))) =
      Complex.exp (((P.n0*j : ℝ) : ℂ)*reflectedScalar E.A z) := by
    simp only [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal]
    rfl
  simpa only [star_mul', star_zpow₀, star_inv₀, hexp, hq, hd.1, hd.2, hκ, inv_inv] using he

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

