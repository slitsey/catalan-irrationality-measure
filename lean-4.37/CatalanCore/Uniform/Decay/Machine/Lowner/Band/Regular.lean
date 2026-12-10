module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Raw

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Band

open Complex Set Filter Topology Polynomial CoverAux

theorem positive_E_denominator_regular (d : Data) {x : ℝ} (hE : 0 < d.E.eval x) :
    CoverAux.eval d.P (x : ℂ) ≠ 0 ∧ x ≠ 1 ∧ x ≠ d.e := by
  have hE₀ : CoverAux.eval d.E (x : ℂ) ≠ 0 := by
    rw [eval_real]
    exact_mod_cast ne_of_gt hE
  have heval : CoverAux.eval d.E (x : ℂ) =
      CoverAux.eval d.P (x : ℂ)^2*((x : ℂ)-1)*((x : ℂ)-d.e) := by
    simp only [Data.E,CoverAux.eval_mul,CoverAux.eval_pow,CoverAux.eval_sub,CoverAux.eval_X,CoverAux.eval_C]
    norm_num
  refine ⟨?_,?_,?_⟩
  · intro hp
    apply hE₀
    rw [heval,hp,zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul,zero_mul]
  · intro hx
    apply hE₀
    rw [heval,hx]
    norm_num
  · intro hx
    apply hE₀
    rw [heval,hx,sub_self,mul_zero]

theorem negative_discriminant_avoids_roots (d : Data) (h : d.Admissible) {x : ℝ}
    (hΔ : d.N.eval x^2-d.E.eval x < 0) : ∀ r ∈ d.roots, x ≠ r := by
  intro r hr hxr
  have hb : CoverAux.eval (branches d.roots) (x : ℂ) = 0 := by
    rw [CoverAux.eval_branches]
    apply List.prod_eq_zero
    exact List.mem_map.mpr ⟨r,hr,by simp only [hxr,sub_self]⟩
  have hc := congrArg (fun p : Polynomial ℝ => CoverAux.eval p (x : ℂ)) h.characteristic
  simp only [CoverAux.eval_sub,CoverAux.eval_pow,CoverAux.eval_mul,CoverAux.eval_C] at hc
  rw [hb,mul_zero,eval_real,eval_real] at hc
  have hz : d.N.eval x^2-d.E.eval x = 0 := by exact_mod_cast hc
  linarith

theorem rawPhase_band (d : Data) (h : d.Admissible) {Θ : ℂ → ℂ}
    (hΘ : ContinuousOn Θ upper) (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    {x : ℝ} (hE : 0 < d.E.eval x) (hΔ : d.N.eval x^2-d.E.eval x < 0) :
    (rawPhase d Θ x).re = 0 ∧ Real.sin (rawPhase d Θ x).im ≠ 0 := by
  let j := rawLift d x
  have hj : j ≠ 0 := ne_of_gt (rawLift_pos d h.η_pos x)
  have hjx : d.realProjection j = x := rawLift_projection d h.η_pos x
  obtain ⟨hp,h1,he⟩ := positive_E_denominator_regular d hE
  have hu : j ∈ unchargedBoundary d := ⟨hj,by simpa only [hjx] using hp,
    by simpa only [hjx] using h1,by simpa only [hjx] using he⟩
  have hh := boundary_band d h (θ := fun _ => rawPhase d Θ x) hj
    (phaseTrace_exponential d h hΘ hexp hu)
    (by simpa only [hjx] using hE) (by simpa only [hjx] using hΔ)
  exact hh

theorem rawTrace_band_hasDerivAt (d : Data) (h : d.Admissible) {Θ W : ℂ → ℂ}
    (hΘ : DifferentiableOn ℂ Θ upper) (hW : DifferentiableOn ℂ W upper)
    (hexp : ∀ w ∈ upper, Complex.exp (Θ w) = d.phaseExp w)
    (hder : ∀ w ∈ upper, deriv W w = Θ w*zPrime d.η w)
    {x : ℝ} (hE : 0 < d.E.eval x) (hΔ : d.N.eval x^2-d.E.eval x < 0) :
    HasDerivAt (rawTrace d W) 0 x := by
  obtain ⟨hp,h1,he⟩ := positive_E_denominator_regular d hE
  have hd := rawTrace_hasDerivAt d h hΘ hW hexp hder hp h1 he (negative_discriminant_avoids_roots d h hΔ)
  rw [(rawPhase_band d h hΘ.continuousOn hexp hE hΔ).1] at hd
  exact hd

end CatalanCore.Uniform.Decay.Machine.Lowner.Band
