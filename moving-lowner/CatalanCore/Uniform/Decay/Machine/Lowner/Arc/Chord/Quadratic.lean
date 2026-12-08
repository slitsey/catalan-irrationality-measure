module
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Tactic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Arc
open Set Complex

/-- A positive radial component of f' controls the squared real parameter. -/
 theorem quadratic_chord_bound {f : ℂ → ℂ} {r : ℝ} (hr : 0<r) (a : ℂ)
    (hf : ContinuousOn (fun x : ℝ => f (x:ℂ)) (Icc (0:ℝ) r))
    (hd : ∀ x ∈ Ioo (0:ℝ) r, DifferentiableAt ℂ f (x:ℂ))
    (hb : ∀ x ∈ Ioo (0:ℝ) r, x≤(deriv f (x:ℂ)/a).re) :
    ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r,
      |s^2-t^2|≤(2*‖a‖⁻¹)*‖f (s:ℂ)-f (t:ℂ)‖ := by
  let G : ℝ → ℝ := fun x => (f (x:ℂ)/a).re-x^2/2
  have hC : ContinuousOn G (Icc (0:ℝ) r) := by
    exact (Complex.continuous_re.comp_continuousOn (hf.div_const a)).sub (by fun_prop)
  have hD (x : ℝ) (hx : x ∈ Ioo (0:ℝ) r) :
      HasDerivAt G ((deriv f (x:ℂ)/a).re-x) x := by
    have h1 := ((hd x hx).hasDerivAt.div_const a).real_of_complex
    have h2 : HasDerivAt (fun y : ℝ => y^2/2) x x := by
      convert ((hasDerivAt_id x).pow 2).div_const 2 using 1 <;> simp [id_eq] <;> ring
    exact h1.sub h2
  have hm : MonotoneOn G (Icc (0:ℝ) r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hC
    · rw [interior_Icc]
      exact fun x hx => (hD x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Icc]
      intro x hx
      rw [(hD x hx).deriv]
      exact sub_nonneg.mpr (hb x hx)
  have hordered : ∀ s ∈ Icc (0:ℝ) r, ∀ t ∈ Icc (0:ℝ) r, s≤t →
      t^2-s^2≤(2*‖a‖⁻¹)*‖f (t:ℂ)-f (s:ℂ)‖ := by
    intro s hs t ht hst
    have h := hm hs ht hst
    have hn' : (f (t:ℂ)/a).re-(f (s:ℂ)/a).re≤‖f (t:ℂ)-f (s:ℂ)‖*‖a‖⁻¹ := by
      calc
        _ = ((f (t:ℂ)-f (s:ℂ))/a).re := by rw [sub_div,Complex.sub_re]
        _ ≤ ‖(f (t:ℂ)-f (s:ℂ))/a‖ := Complex.re_le_norm _
        _ = _ := by rw [norm_div,div_eq_mul_inv]
    dsimp only [G] at h
    nlinarith
  intro s hs t ht
  rcases le_total s t with hst|hts
  · rw [abs_of_nonpos (by nlinarith [hs.1,ht.1]),neg_sub,norm_sub_rev]
    exact hordered s hs t ht hst
  · rw [abs_of_nonneg (by nlinarith [hs.1,ht.1])]
    exact hordered t ht s hs hts

#print axioms quadratic_chord_bound
end CatalanCore.Uniform.Decay.Machine.Lowner.Arc

