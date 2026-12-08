module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.Analytic

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Trace

open Complex Filter Topology

private theorem logarithmic_derivative_algebra {n y p nd yd pd t : ℂ}
    (hy : y ≠ 0) (hp : p ≠ 0) (hny : n + y ≠ 0)
    (hsq : y ^ 2 = n ^ 2 - p ^ 2)
    (hdsq : 2 * y * yd - (2 * n * nd - 2 * p * pd) = 0)
    (hlog : (n + y) * p * t - ((nd + yd) * p - (n + y) * pd) = 0) :
    t = (nd * p - n * pd) / (y * p) := by
  apply (eq_div_iff (mul_ne_zero hy hp)).mpr
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp (show (n + y) * (t * (y * p) - (nd * p - n * pd)) = 0 from ?_)).resolve_left hny
  linear_combination y * hlog + (p / 2) * hdsq - pd * hsq

/-- Differentiating a marked algebraic logarithm uses only the quadratic
identity; the radical's derivative cancels from the final expression. -/
theorem logarithmic_derivative_of_squares {n y p Θ : ℂ → ℂ} {z nd yd pd td : ℂ}
    (hn : HasDerivAt n nd z) (hy : HasDerivAt y yd z) (hp : HasDerivAt p pd z)
    (ht : HasDerivAt Θ td z) (hy0 : y z ≠ 0) (hp0 : p z ≠ 0)
    (hsq : ∀ᶠ w in 𝓝 z, y w ^ 2 = n w ^ 2 - p w ^ 2)
    (hexp : ∀ᶠ w in 𝓝 z, Complex.exp (Θ w) = (n w + y w) / p w) :
    td = (nd * p z - n z * pd) / (y z * p z) := by
  have hsq0 := hsq.self_of_nhds
  have he0 := hexp.self_of_nhds
  have hny : n z + y z ≠ 0 := by
    intro h
    rw [h, zero_div] at he0
    exact Complex.exp_ne_zero _ he0
  have hzero : (fun w => y w ^ 2 - (n w ^ 2 - p w ^ 2)) =ᶠ[𝓝 z] (fun _ => (0 : ℂ)) :=
    hsq.mono fun w hw => sub_eq_zero.mpr hw
  have hd := (hy.pow 2).sub ((hn.pow 2).sub (hp.pow 2))
  have hdz := hd.unique ((hasDerivAt_const z (0 : ℂ)).congr_of_eventuallyEq hzero)
  have he := ht.cexp
  have hq := (hn.fun_add hy).fun_div hp hp0
  have hde := he.unique (hq.congr_of_eventuallyEq hexp)
  apply logarithmic_derivative_algebra hy0 hp0 hny hsq0
  · simpa only [Nat.cast_ofNat, show (2 : ℕ) - 1 = 1 from rfl, pow_one] using hdz
  · rw [he0] at hde
    have hc : (n z + y z) * p z * td - ((nd + yd) * p z - (n z + y z) * pd) = 0 := by
      field_simp [hp0] at hde
      linear_combination hde
    exact hc

#print axioms logarithmic_derivative_of_squares

end CatalanCore.Uniform.Decay.Machine.Lowner.Trace

