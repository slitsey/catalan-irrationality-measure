module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityCover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.PrimitiveLimit

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
open Complex Set Filter Topology Polynomial CoverAux MeasureTheory

 theorem regular_kernel_continuousOn (g : InfinityFactors) (h : g.Valid) (m : ℕ) (hm : 0<m)
    (B : Polynomial ℂ) :
    ContinuousOn (fun t : ℝ=>B.eval (t : ℂ)/(g.denominator m t*g.radical m t)) (Icc (0 : ℝ) 1) := by
  have hD : Continuous (g.denominator m) := by
    simpa only [Function.comp_def,denominatorPolynomial_eval] using
      (g.denominatorPolynomial m).continuous.comp Complex.continuous_ofReal
  have hB : ContinuousOn (fun t : ℝ=>B.eval (t : ℂ)) (Icc 0 1) := by
    simpa only [Function.comp_def] using (B.continuous.comp Complex.continuous_ofReal).continuousOn
  exact hB.div (hD.continuousOn.fun_mul (h.radical_continuousOn m hm))
    (fun t ht=>mul_ne_zero (h.denominator_ne m hm ht) (h.radical_ne m hm ht))

noncomputable def momentPrimitive (d : Data) (Θ : ℂ→ℂ) (w : ℂ) : ℂ := d.z w*Θ w-d.potential Θ w

 theorem momentPrimitive_hasDerivAt (d : Data) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper)
    {w : ℂ} (hw : w∈upper) : HasDerivAt (momentPrimitive d Θ) (d.z w*deriv Θ w) w := by
  have hz : HasDerivAt d.z (zPrime d.η w) w := hasDerivAt_projection d.ξ d.η hw
  have ht := (hΘ.differentiableAt (upper_open.mem_nhds hw)).hasDerivAt
  convert (hz.fun_mul ht).fun_sub (d.potential_hasDerivAt hΘ hw) using 1
  · rfl
  · ring

/-- The phase integral is the right-infinity value of Cover's actual marked
phase. In Numbers its equality to i*pi therefore supplies the normalization. -/
theorem phase_value (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m) :
    Tendsto (fun t=>Θ ((fromData d).liftedPath m t)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫t in Ioo (0 : ℝ) 1,(phasePolynomial d m).eval (t : ℂ)/
        ((fromData d).denominator m t*(fromData d).radical m t))) := by
  have hg := fromData_valid d h
  apply regular_primitive_endpoint_limit
  · intro t ht
    exact (ContinuousAt.comp (f := (fromData d).liftedPath m) (g := Θ) (x := t)
      (hΘ.differentiableAt (upper_open.mem_nhds (hg.liftedPath_upper m ht))).continuousAt
      (hg.liftedPath_continuousAt m hm ht)).continuousWithinAt
  · rw [hg.liftedPath_tip m,hΘ0]
  · intro t ht
    rw [phasePolynomial_pullback d h hN hΔ hr hΘ hexp m hm ht]
    simpa only [Function.comp_def,smul_eq_mul,mul_comm] using
      ((hΘ.differentiableAt (upper_open.mem_nhds (hg.liftedPath_upper m ⟨ht.1.le,ht.2⟩))).hasDerivAt.scomp t
        (hg.liftedPath_differentiableAt m hm ht).hasDerivAt)
  · exact regular_kernel_continuousOn (fromData d) hg m hm (phasePolynomial d m)

/-- The first-moment integral is the actual finite limit of z*Theta-W.
Its negative real part is N1's level L. -/
theorem level_value (d : Data) (h : d.Admissible)
    (hN : d.N.natDegree≤d.P.natDegree+1) (hΔ : (d.N^2-d.E).natDegree≤2*d.P.natDegree-2)
    (hr : Even d.roots.length) {Θ : ℂ→ℂ} (hΘ : DifferentiableOn ℂ Θ upper) (hΘ0 : Θ I=0)
    (hexp : ∀w∈upper,Complex.exp (Θ w)=d.phaseExp w) (m : ℕ) (hm : 0<m) :
    Tendsto (fun t=>momentPrimitive d Θ ((fromData d).liftedPath m t)) (𝓝[<] (1 : ℝ))
      (𝓝 (∫t in Ioo (0 : ℝ) 1,(levelPolynomial d m).eval (t : ℂ)/
        ((fromData d).denominator m t*(fromData d).radical m t))) := by
  have hg := fromData_valid d h
  apply regular_primitive_endpoint_limit
  · intro t ht
    exact (ContinuousAt.comp (f := (fromData d).liftedPath m) (g := momentPrimitive d Θ) (x := t)
      (momentPrimitive_hasDerivAt d hΘ (hg.liftedPath_upper m ht)).continuousAt
      (hg.liftedPath_continuousAt m hm ht)).continuousWithinAt
  · simp [hg.liftedPath_tip m,momentPrimitive,hΘ0]
  · intro t ht
    rw [levelPolynomial_pullback d h hN hΔ hr hΘ hexp m hm ht]
    simpa only [Function.comp_def,smul_eq_mul,fromData_projection d h,mul_comm,mul_left_comm,mul_assoc] using
      ((momentPrimitive_hasDerivAt d hΘ (hg.liftedPath_upper m ⟨ht.1.le,ht.2⟩)).scomp t
        (hg.liftedPath_differentiableAt m hm ht).hasDerivAt)
  · exact regular_kernel_continuousOn (fromData d) hg m hm (levelPolynomial d m)

#print axioms phase_value
#print axioms level_value
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityFactors
