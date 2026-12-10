module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.HeightDerivative
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Height

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Complex CatalanMeasure.Parametric

theorem heightPart_continuousWithin_upper {P : Parameters} (C : Curve P) (a : Fin 2)
    {z : ℂ} (hz : 0 ≤ z.im) (h0 : z ≠ 0) (h1 : z ≠ 1) (hm1 : z ≠ -1) :
    ContinuousWithinAt (heightPart C a) {z : ℂ | 0 ≤ z.im} z := by
  have hg (k : Fin 4) : ContinuousWithinAt (fun z => (C.g k z).re) {z : ℂ | 0 ≤ z.im} z :=
    Complex.continuous_re.continuousAt.comp_continuousWithinAt (C.g_cont k z hz)
  have hb := (Solves.KernelProof.z₂_continuousWithin_upper z h1 hm1).norm.log
    (norm_ne_zero_iff.mpr (Beta.z₂_ne_zero z))
  have hl0 : ContinuousWithinAt (fun w : ℂ => Real.log ‖w‖) {w : ℂ | 0 ≤ w.im} z := continuousWithinAt_id.norm.log (norm_ne_zero_iff.mpr h0)
  have hl1 : ContinuousWithinAt (fun w : ℂ => Real.log ‖1-w‖) {w : ℂ | 0 ≤ w.im} z := (continuousWithinAt_const.sub continuousWithinAt_id).norm.log
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (Ne.symm h1)))
  let σ : ℝ := if a=0 then -1 else 1
  have hh := ((((hg 3).neg.add ((hg (a.castAdd 2)).add
    (hb.const_mul (σ*P.g0/P.n0)))).const_mul (P.n0:ℝ)).add
      (hl1.const_mul ((P.h0:ℝ)+P.q0))).sub
        (hl0.const_mul ((P.n0:ℝ)+P.q0+P.g0+P.h0))
  have hfun : heightPart C a = fun z =>
      (P.n0:ℝ)*(-(C.g 3 z).re+((C.g (a.castAdd 2) z).re+(σ*P.g0/P.n0)*Real.log ‖Beta.z₂ z‖))+
        ((P.h0:ℝ)+P.q0)*Real.log ‖1-z‖-((P.n0:ℝ)+P.q0+P.g0+P.h0)*Real.log ‖z‖ := by
    funext w
    fin_cases a <;> simp [heightPart,height₀,height₁,σ] <;> ring <;> first | trivial | exact Or.inl trivial
  rw [hfun]
  exact hh

theorem heightPart_path_continuousOn {P : Parameters} (C : Curve P) (a : Fin 2)
    {τ : ℝ → ℂ} (hτ : Continuous τ)
    (h0 : (τ 0).im = 0 ∧ 0 < (τ 0).re ∧ (τ 0).re < 1)
    (h1 : (τ 1).im = 0 ∧ -1 < (τ 1).re ∧ (τ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (τ s).im) :
    ContinuousOn (fun s => heightPart C a (τ s)) (Icc (0:ℝ) 1) := by
  have hm : MapsTo τ (Icc (0:ℝ) 1) {z : ℂ | 0 ≤ z.im} := by
    intro s hs
    by_cases hs0 : s=0
    · subst s; change 0 ≤ (τ 0).im; rw [h0.1]
    by_cases hs1 : s=1
    · subst s; change 0 ≤ (τ 1).im; rw [h1.1]
    exact (hi s ⟨lt_of_le_of_ne hs.1 (Ne.symm hs0),lt_of_le_of_ne hs.2 hs1⟩).le
  have hd := Beta.DiscProof.loop_subset_rootDomain_nonzero h0 h1 hi
  intro s hs
  have hsloop := Beta.DiscProof.path_mem_loop τ hs
  have hz0 : τ s ≠ 0 := by simpa using (hd hsloop).2
  have hroot := (hd hsloop).1
  have hz1 : τ s ≠ 1 := by
    intro he
    have hh := Beta.DiscProof.one_sub_ne_zero_of_rootDomain hroot
    simp [he] at hh
  have hzm : τ s ≠ -1 := by
    intro he
    have hh := Complex.slitPlane_ne_zero hroot
    simp [he] at hh
  exact (heightPart_continuousWithin_upper C a (hm hs) hz0 hz1 hzm).comp
    hτ.continuousAt.continuousWithinAt hm

#print axioms heightPart_path_continuousOn
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
