module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.InverseNonzero
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.ParameterLinear
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.HighPathBounds
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootFamily
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Boundary

@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

/-- A single continuous root enclosure, including the affine-family coefficient uncertainty. -/
theorem uniform_physical_root (bases : Powers) (ha : bases.a = 2)
    {P : Parameters} (d e : AlgebraicData P) (U J : ℝ → ℂ)
    (hU : Continuous U) (hJ : Continuous J) (h0 : d.v 0 = e.v 0)
    (hδ : ∀ i : Fin 4, i ≠ 0 → |d.v i-e.v i| ≤ 101/1000000000000000)
    (ha3 : ‖(AlgebraicData.a3 P : ℂ)‖ ≤ 3/2)
    (hbeta : ‖(AlgebraicData.beta P : ℂ)‖ ≤ 5/4)
    (hu : ∀ s ∈ Icc (0 : ℝ) 1, ‖U s‖ ≤ 3/2)
    (hj : ∀ s ∈ Icc (0 : ℝ) 1, ‖J s‖ ≤ 3/2)
    (hq : ∀ s ∈ Icc (0 : ℝ) 1,
      ‖(timePhysicalQuantities bases e U J).residual s‖ ≤ 1/1000000000000000000 ∧
      ‖(timePhysicalQuantities bases e U J).inverseDefect s‖ ≤ 1/1000 ∧
      ‖(timePhysicalQuantities bases e U J).quadratic s‖ ≤ 100 ∧
      ‖(timePhysicalQuantities bases e U J).cubic s‖ ≤ 1000 ∧
      ‖(timePhysicalQuantities bases e U J).quartic s‖ ≤ 1000) :
    ∃ f : unitInterval → ℂ, Continuous f ∧
      (∀ s : unitInterval, d.G (f s) (highPath s) = 0) ∧
      (∀ s : unitInterval, ‖f s-U s‖ ≤ 1/20000000000) ∧
      (∀ (s : unitInterval) (z : ℂ), d.G z (highPath s) = 0 → ‖z-U s‖ ≤ 1/10000000000 → z=f s) := by
  let q := timePhysicalQuantities bases e U J
  let ε : ℝ := 101/1000000000000000
  let r : ℝ := 1/20000000000
  let R : ℝ := 1/10000000000
  let K : NNReal := 1/2
  let A : ℝ → ℂ := fun s => q.residual s+J s*(d.G (U s) (highPath s)-e.G (U s) (highPath s))
  let B : ℝ → ℂ := fun s => 1-q.inverseDefect s-J s*parameterLinear d e (highPath s)
  have hc := timePhysicalQuantities_continuous bases e U J hU hJ
  have hdg : Continuous (fun s => d.G (U s) (highPath s)) :=
    d.continuous_G.comp (hU.prodMk highPath_continuous)
  have heg : Continuous (fun s => e.G (U s) (highPath s)) :=
    e.continuous_G.comp (hU.prodMk highPath_continuous)
  have hlin : Continuous (parameterLinear d e) := by unfold parameterLinear; fun_prop
  have hAc : Continuous A := hc.1.add (hJ.mul (hdg.sub heg))
  have hBc : Continuous B := (continuous_const.sub hc.2.1).sub
    (hJ.mul (hlin.comp highPath_continuous))
  have hca (s : unitInterval) :
      ‖J s*(d.G (U s) (highPath s)-e.G (U s) (highPath s))‖ ≤ 240*ε := by
    have hh := quartic_parameter_bound d e h0 (by norm_num : 0 ≤ ε) hδ
      (highPath_norm_bound s.property) (hu s s.property) ha3 hbeta
    rw [norm_mul]
    calc
      _ ≤ (3/2)*(160*ε) := mul_le_mul (hj s s.property) hh (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hcb (s : unitInterval) : ‖J s*parameterLinear d e (highPath s)‖ ≤ 132*ε := by
    have hh := parameterLinear_bound d e (by norm_num : 0 ≤ ε) hδ (highPath_norm_bound s.property)
    rw [norm_mul]
    calc
      _ ≤ (3/2)*(88*ε) := mul_le_mul (hj s s.property) hh (norm_nonneg _) (by norm_num)
      _ = _ := by ring
  have hAb (s : unitInterval) : ‖A s‖ ≤ 1/1000000000000000000+240*ε :=
    (norm_add_le _ _).trans (add_le_add (hq s s.property).1 (hca s))
  have hBb (s : unitInterval) : (99 : ℝ)/100 ≤ ‖B s‖ := by
    have he : 1-B s = q.inverseDefect s+J s*parameterLinear d e (highPath s) := by dsimp [B]; ring
    have hb : ‖1-B s‖ ≤ 1/1000+132*ε := by
      rw [he]
      exact (norm_add_le _ _).trans (add_le_add (hq s s.property).2.1 (hcb s))
    have ht := norm_add_le (1-B s) (B s)
    rw [sub_add_cancel] at ht
    norm_num at ht
    dsimp only [ε] at hb
    linarith
  have hBn (s : unitInterval) : B s ≠ 0 := by
    intro he
    have hh := hBb s
    rw [he,norm_zero] at hh
    norm_num at hh
  have hsmall (s : unitInterval) : ‖A s/B s‖ ≤ r/2 := by
    rw [norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hBn s))).mpr
    have hh := hAb s
    have hb := hBb s
    dsimp only [ε] at hh
    dsimp only [r]
    nlinarith
  have hbound (s : unitInterval) :
      2*‖q.quadratic s‖*R+3*‖q.cubic s‖*R^2+4*‖q.quartic s‖*R^3 ≤ (K : ℝ)*‖B s‖ := by
    have hh := hq s s.property
    have hb := hBb s
    norm_num [R,K]
    nlinarith [hh.2.2.1,hh.2.2.2.1,hh.2.2.2.2]
  have hres (s : unitInterval) : ‖A s/B s‖ ≤ (1-(K : ℝ))*R :=
    (hsmall s).trans (by norm_num [r,R,K])
  obtain ⟨η,hηc,hηn,hηz,hηe,hηu⟩ := continuous_quartic_correction
    (fun s : unitInterval => A s) (fun s : unitInterval => B s)
    (fun s : unitInterval => q.quadratic s) (fun s : unitInterval => q.cubic s)
    (fun s : unitInterval => q.quartic s) R K
    (hAc.comp continuous_subtypeVal) (hBc.comp continuous_subtypeVal)
    (hc.2.2.1.comp continuous_subtypeVal) (hc.2.2.2.1.comp continuous_subtypeVal)
    (hc.2.2.2.2.comp continuous_subtypeVal) (by norm_num [R]) hBn (by norm_num [K]) hbound hres
  have hid (s : unitInterval) (v : ℂ) :
      A s+B s*v+q.quadratic s*v^2+q.cubic s*v^3+q.quartic s*v^4 =
        J s*d.G (U s+v) (highPath s) := by
    have ht := timePhysicalQuantities_taylor bases ha e U J s v
    have hp := quartic_parameter_difference_add d e h0 (U s) v (highPath s)
    dsimp only [A,B,parameterLinear]
    linear_combination ht - J s*hp
  have hJn (s : unitInterval) : J s ≠ 0 :=
    inverse_nonzero_of_defect bases e U J s (hq s s.property).2.1
  refine ⟨fun s => U s+η s,(hU.comp continuous_subtypeVal).add hηc,?_,?_,?_⟩
  · intro s
    have hh := hηz s
    rw [hid] at hh
    exact (mul_eq_zero.mp hh).resolve_left (hJn s)
  · intro s
    simp only [add_sub_cancel_left]
    have hh := hηe s
    norm_num [K] at hh
    have hs := hsmall s
    rw [norm_div] at hs
    dsimp only [r] at hs ⊢
    nlinarith
  · intro s z hz hnorm
    have hh : A s+B s*(z-U s)+q.quadratic s*(z-U s)^2+
        q.cubic s*(z-U s)^3+q.quartic s*(z-U s)^4 = 0 := by
      rw [hid, show U s+(z-U s)=z by ring, hz, mul_zero]
    have he := hηu s (z-U s) hnorm hh
    linear_combination he

#print axioms uniform_physical_root
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
