module

public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals
open Polynomial Set Filter Topology

 theorem continuousAt_eq_off_finite {f g : ℂ → ℂ} {z : ℂ} (S : Set ℂ) (hS : S.Finite)
    (hf : ContinuousAt f z) (hg : ContinuousAt g z) (he : ∀ w∉S, f w=g w) : f z=g z := by
  have hz : z∈closure Sᶜ := by
    apply mem_closure_iff.mpr
    intro U hU hzU
    have hInf := infinite_of_mem_nhds z (hU.mem_nhds hzU)
    obtain ⟨w,hwU,hwS⟩ := (hInf.sdiff hS).nonempty
    exact ⟨w,hwU,hwS⟩
  letI : NeBot (𝓝[Sᶜ] z) := mem_closure_iff_nhdsWithin_neBot.mp hz
  have heq : f=ᶠ[𝓝[Sᶜ] z] g := by
    filter_upwards [self_mem_nhdsWithin] with w hw
    exact he w hw
  exact tendsto_nhds_unique (hf.tendsto.mono_left nhdsWithin_le_nhds)
    ((hg.tendsto.mono_left nhdsWithin_le_nhds).congr' heq.symm)

 theorem laurent_derivative_transport (H R Q : ℂ[X]) (pole : ℕ) (hp : 0<pole)
    (hcoord : ∀ z : ℂ, z≠0 → R.eval (1/2+(z+z⁻¹)/4)=H.eval z/z^pole)
    (hdiv : X*H.derivative-C (pole:ℂ)*H=(X^2-1)*Q) (z : ℂ) (hz : z≠0) :
    R.derivative.eval (1/2+(z+z⁻¹)/4)=4*Q.eval z/z^(pole-1) := by
  have hregular (w : ℂ) (hw : w≠0) (hw1 : w≠1) (hwm : w≠-1) :
      R.derivative.eval (1/2+(w+w⁻¹)/4)=4*Q.eval w/w^(pole-1) := by
    have hw2 : w^2≠0 := pow_ne_zero 2 hw
    have hwp : w^(pole-1)≠0 := pow_ne_zero _ hw
    have hwpm : w^pole=w^(pole-1)*w := by rw [← pow_succ,Nat.sub_add_cancel (by omega : 1≤pole)]
    have hww : w^2-1≠0 := by
      intro hh
      rcases (sq_eq_one_iff).mp (sub_eq_zero.mp hh) with h | h
      · exact hw1 h
      · exact hwm h
    have hx := ((hasDerivAt_const w (1/2:ℂ)).add
      (((hasDerivAt_id w).add (hasDerivAt_inv hw)).div_const 4))
    have hL := (R.hasDerivAt (1/2+(w+w⁻¹)/4)).comp w hx
    have hLn : HasDerivAt (fun u : ℂ => R.eval (1/2+(u+u⁻¹)/4))
        (R.derivative.eval (1/2+(w+w⁻¹)/4)*(w^2-1)/(4*w^2)) w := by
      convert hL using 1
      · rfl
      · field_simp [hw,hw2]
        <;> ring
    have hR := (H.hasDerivAt w).div ((hasDerivAt_id w).pow pole) (pow_ne_zero pole hw)
    have hRn : HasDerivAt (fun u : ℂ => H.eval u/u^pole)
        ((w*H.derivative.eval w-(pole:ℂ)*H.eval w)/(w^(pole-1)*w^2)) w := by
      convert hR using 1
      · rfl
      · simp only [Pi.pow_apply,id_eq]
        rw [hwpm]
        field_simp [hw,hwp]
        <;> ring
    have heq : (fun u : ℂ => H.eval u/u^pole)=ᶠ[𝓝 w]
        (fun u => R.eval (1/2+(u+u⁻¹)/4)) := by
      filter_upwards [eventually_ne_nhds hw] with u hu
      exact (hcoord u hu).symm
    have heder := (hLn.congr_of_eventuallyEq heq).unique hRn
    have hcross := (div_eq_div_iff (mul_ne_zero (by norm_num : (4:ℂ)≠0) hw2)
      (mul_ne_zero hwp hw2)).mp heder
    have hde := congrArg (Polynomial.eval w) hdiv
    simp only [Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_X,Polynomial.eval_C,
      Polynomial.eval_pow,Polynomial.eval_one] at hde
    have hprod : (w^2*(w^2-1))*(R.derivative.eval (1/2+(w+w⁻¹)/4)*w^(pole-1)-4*Q.eval w)=0 := by
      linear_combination hcross+4*w^2*hde
    have hzero := (mul_eq_zero.mp hprod).resolve_left (mul_ne_zero hw2 hww)
    apply (eq_div_iff hwp).mpr
    linear_combination hzero
  apply continuousAt_eq_off_finite
    (f:=fun w : ℂ => R.derivative.eval (1/2+(w+w⁻¹)/4))
    (g:=fun w : ℂ => 4*Q.eval w/w^(pole-1)) (z:=z) ({0,1,-1}:Set ℂ) (by simp)
  · exact R.derivative.continuous.continuousAt.comp
      (continuousAt_const.add ((continuousAt_id.add (continuousAt_inv₀ hz)).div_const 4))
  · exact (continuousAt_const.mul Q.continuous.continuousAt).div
      (continuousAt_id.pow _) (pow_ne_zero _ hz)
  · intro w hw
    have hnot : w≠0 ∧ w≠1 ∧ w≠-1 := by simpa only [Set.mem_insert_iff,Set.mem_singleton_iff,not_or] using hw
    exact hregular w hnot.1 hnot.2.1 hnot.2.2

#print axioms laurent_derivative_transport
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.HeightResiduals

