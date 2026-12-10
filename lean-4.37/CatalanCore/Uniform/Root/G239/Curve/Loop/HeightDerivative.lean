module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Derivative
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Heights
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.LogDerivative

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Complex CatalanMeasure.Parametric

noncomputable def heightPart {P : Parameters} (C : Curve P) (a : Fin 2) (z : ℂ) : ℝ :=
  (![height₀ C,height₁ C] : Fin 2 → ℂ → ℝ) a z

/-- Both height differentials are the corresponding sheet differences. -/
theorem heightPart_hasDerivAt {P : Parameters} (C : Curve P) (hP : Admissible P)
    {τ : ℝ → ℂ} {d : ℂ} {s : ℝ} (hτ : HasDerivAt τ d s)
    (hz : 0 < (τ s).im) (a : Fin 2) :
    HasDerivAt (fun r => heightPart C a (τ r))
      ((P.n0:ℝ)*((C.y (a.castAdd 2) (τ s)-C.y 3 (τ s))*d).re) s := by
  have hn : (P.n0:ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hP.1
  have hz0 : τ s ≠ 0 := by intro h; simpa [h] using hz
  have hz1 : τ s-1 ≠ 0 := by
    intro h
    have he := sub_eq_zero.mp h
    simpa [he] using hz
  have hzne : 1-τ s ≠ 0 := by
    intro h
    exact hz1 (by linear_combination -h)
  have hzm : τ s ≠ -1 := by intro h; simpa [h] using hz
  have hzp : τ s ≠ 1 := sub_ne_zero.mp hz1
  have hsq : Beta.sq (τ s) ≠ 0 := by
    rw [← Beta.sqUpper_eq_sq hz.le]
    exact Beta.sqUpper_ne_zero hzm hzp
  let correction : Fin 4 → ℂ := ![
    (P.g0/P.n0:ℝ)/Beta.sq (τ s)-(P.h0/P.n0:ℝ)/(τ s-1)+
      ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0:ℝ)/(τ s),
    -((P.g0/P.n0:ℝ)/Beta.sq (τ s))-(P.h0/P.n0:ℝ)/(τ s-1)+
      ((P.n0+P.b0+P.q0+P.g0+P.h0)/P.n0:ℝ)/(τ s),
    0,(P.b0/P.n0:ℝ)/(τ s)+(P.q0/P.n0:ℝ)/(τ s-1)]
  let v (k : Fin 4) := (C.y k (τ s)+correction k)*d
  have hg (k : Fin 4) : HasDerivAt (fun r => (C.g k (τ r)).re) (v k).re s := by
    have hh := Complex.reCLM.hasFDerivAt.comp_hasDerivAt s
      (Solves.KernelProof.complex_derivative_comp_real (C.g_deriv k (τ s) hz) hτ)
    exact hh
  have hb := Solves.KernelProof.log_z₂_derivative hτ hz
  have hl0 := hasDerivAt_log_norm hτ hz0
  have hl1 : HasDerivAt (fun r => Real.log ‖1-τ r‖) (d/(τ s-1)).re s := by
    have hh := hasDerivAt_log_norm ((hasDerivAt_const s (1:ℂ)).sub hτ) hzne
    convert hh using 1
    congr 1
    simp only [Pi.sub_apply,sub_zero]
    field_simp [hz1,hzne]
    ring
  let σ : ℝ := if a=0 then -1 else 1
  let i : Fin 4 := a.castAdd 2
  have hd := (((hg 3).neg.add ((hg i).add (hb.const_mul (σ*P.g0/P.n0)))).const_mul (P.n0:ℝ)).add
    (hl1.const_mul ((P.h0:ℝ)+P.q0))
  have hd' := hd.sub (hl0.const_mul ((P.n0:ℝ)+P.q0+P.g0+P.h0))
  convert hd' using 1
  · funext r
    fin_cases a <;> simp [heightPart,height₀,height₁,σ,i,Pi.add_apply,Pi.sub_apply,Pi.neg_apply] <;> ring <;> first | trivial | exact Or.inl trivial
  · fin_cases a
    · convert (height_derivative_algebra (P.n0:ℝ) P.b0 P.q0 P.g0 P.h0 (-1) hn
          (τ s) (Beta.sq (τ s)) (C.y 0 (τ s)) (C.y 3 (τ s)) d hz0 hz1 hsq).symm using 1 <;>
        simp [v,correction,σ,i,neg_div] <;> ring <;> first | trivial | exact Or.inl trivial
    · convert (height_derivative_algebra (P.n0:ℝ) P.b0 P.q0 P.g0 P.h0 1 hn
          (τ s) (Beta.sq (τ s)) (C.y 1 (τ s)) (C.y 3 (τ s)) d hz0 hz1 hsq).symm using 1 <;>
        simp [v,correction,σ,i,neg_div] <;> ring <;> first | trivial | exact Or.inl trivial

#print axioms heightPart_hasDerivAt
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
