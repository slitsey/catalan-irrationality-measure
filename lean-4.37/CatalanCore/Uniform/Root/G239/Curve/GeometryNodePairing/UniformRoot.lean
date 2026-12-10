module
public import CatalanCore.Uniform.Root.G239.Curve.GeometryNodePairing.ParameterChange
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeGeneric
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RootFamily
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Set Polynomial CatalanMeasure.Parametric PeriodSigns
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop

theorem quartic_continuous {P : Parameters} (d : AlgebraicData P) :
    Continuous (fun p : ℂ × ℂ => d.G p.1 p.2) := by
  simp only [AlgebraicData.G,AlgebraicData.GPolynomial,eval_add,eval_sub,eval_mul,
    eval_pow,eval_C,eval_X]
  unfold AlgebraicData.N2 AlgebraicData.N3 AlgebraicData.N4
  fun_prop

theorem uniform_path_root (bases : Powers) (ha : bases.a=2) {P : Parameters}
    (d e : AlgebraicData P) (m l b : ℂ) (U J : ℝ → ℂ) (hU : Continuous U) (hJ : Continuous J)
    (hδ : ∀ i : Fin 4, |d.v i-e.v i|≤3/100000000)
    (ha3 : ‖(AlgebraicData.a3 P:ℂ)‖≤3/2) (hbeta : ‖(AlgebraicData.beta P:ℂ)‖≤5/4)
    (hγ : ∀ s∈Icc (0:ℝ) 1, ‖quadraticPath m l b s‖≤4)
    (hu : ∀ s∈Icc (0:ℝ) 1, ‖U s‖≤3/2) (hj : ∀ s∈Icc (0:ℝ) 1, ‖J s‖≤3/2)
    (hq : ∀ s∈Icc (0:ℝ) 1,
      ‖(timeQuantitiesForPath bases e m l b U J).residual s‖≤1/1000000000000000000 ∧
      ‖(timeQuantitiesForPath bases e m l b U J).inverseDefect s‖≤1/1000 ∧
      ‖(timeQuantitiesForPath bases e m l b U J).quadratic s‖≤100 ∧
      ‖(timeQuantitiesForPath bases e m l b U J).cubic s‖≤1000 ∧
      ‖(timeQuantitiesForPath bases e m l b U J).quartic s‖≤1000) :
    ∃ f : unitInterval → ℂ, Continuous f ∧
      (∀ s : unitInterval, d.G (f s) (quadraticPath m l b s)=0) ∧
      (∀ s : unitInterval, ‖f s-U s‖<1/10000) ∧
      (∀ (s : unitInterval) (z : ℂ), d.G z (quadraticPath m l b s)=0 →
        ‖z-U s‖≤1/10000 → z=f s) := by
  let q := timeQuantitiesForPath bases e m l b U J
  let γ := quadraticPath m l b
  let ε : ℝ := 3/100000000
  let R : ℝ := 1/10000
  let K : NNReal := 1/2
  let A : ℝ → ℂ := fun s => q.residual s+J s*(d.G (U s) (γ s)-e.G (U s) (γ s))
  let B : ℝ → ℂ := fun s => 1-q.inverseDefect s-J s*linearParameterChange d e (U s) (γ s)
  let C : ℝ → ℂ := fun s => q.quadratic s+J s*quadraticParameterChange d e (γ s)
  have hc := timeQuantitiesForPath_continuous bases e m l b U J hU hJ
  have hγc : Continuous γ := quadraticPath_continuous m l b
  have hdg := (quartic_continuous d).comp (hU.prodMk hγc)
  have heg := (quartic_continuous e).comp (hU.prodMk hγc)
  have hlin : Continuous (fun s => linearParameterChange d e (U s) (γ s)) := by
    unfold linearParameterChange quadraticParameterChange; fun_prop
  have hquad : Continuous (quadraticParameterChange d e) := by unfold quadraticParameterChange; fun_prop
  have hAc : Continuous A := hc.1.add (hJ.mul (hdg.sub heg))
  have hBc : Continuous B := (continuous_const.sub hc.2.1).sub (hJ.mul hlin)
  have hCc : Continuous C := hc.2.2.1.add (hJ.mul (hquad.comp hγc))
  have hca (s : unitInterval) : ‖J s*(d.G (U s) (γ s)-e.G (U s) (γ s))‖≤1632*ε := by
    have hh := full_parameter_bound d e (by norm_num : 0≤ε) hδ
      (hγ s s.property) (hu s s.property) ha3 hbeta
    rw [norm_mul]
    calc
      _≤(3/2)*(1088*ε) := mul_le_mul (hj s s.property) hh (norm_nonneg _) (by norm_num)
      _=_ := by ring
  have hcb (s : unitInterval) : ‖J s*linearParameterChange d e (U s) (γ s)‖≤1932*ε := by
    have hh := linearParameterChange_bound d e (by norm_num : 0≤ε) hδ (hγ s s.property) (hu s s.property)
    rw [norm_mul]
    calc
      _≤(3/2)*(1288*ε) := mul_le_mul (hj s s.property) hh (norm_nonneg _) (by norm_num)
      _=_ := by ring
  have hcc (s : unitInterval) : ‖J s*quadraticParameterChange d e (γ s)‖≤600*ε := by
    have hh := quadraticParameterChange_bound d e (hδ 0) (by norm_num : 0≤ε) (hγ s s.property)
    rw [norm_mul]
    calc
      _≤(3/2)*(400*ε) := mul_le_mul (hj s s.property) hh (norm_nonneg _) (by norm_num)
      _=_ := by ring
  have hAb (s : unitInterval) : ‖A s‖≤1/1000000000000000000+1632*ε :=
    (norm_add_le _ _).trans (add_le_add (hq s s.property).1 (hca s))
  have hBb (s : unitInterval) : (99:ℝ)/100≤‖B s‖ := by
    have he : 1-B s=q.inverseDefect s+J s*linearParameterChange d e (U s) (γ s) := by dsimp [B]; ring
    have hb : ‖1-B s‖≤1/1000+1932*ε := by
      rw [he]; exact (norm_add_le _ _).trans (add_le_add (hq s s.property).2.1 (hcb s))
    have ht := norm_add_le (1-B s) (B s)
    rw [sub_add_cancel] at ht
    norm_num at ht
    dsimp only [ε] at hb
    linarith
  have hCb (s : unitInterval) : ‖C s‖≤101 := by
    have ht := (norm_add_le _ _).trans (add_le_add (hq s s.property).2.2.1 (hcc s))
    dsimp only [ε] at ht
    exact ht.trans (by norm_num)
  have hBn (s : unitInterval) : B s≠0 := by
    intro he
    have hh := hBb s
    rw [he,norm_zero] at hh
    norm_num at hh
  have hsmall (s : unitInterval) : ‖A s/B s‖<R/2 := by
    rw [norm_div]
    apply (div_lt_iff₀ (norm_pos_iff.mpr (hBn s))).mpr
    have hh := hAb s
    have hb := hBb s
    dsimp only [ε] at hh
    dsimp only [R]
    nlinarith
  have hbound (s : unitInterval) :
      2*‖C s‖*R+3*‖q.cubic s‖*R^2+4*‖q.quartic s‖*R^3≤(K:ℝ)*‖B s‖ := by
    have hh := hq s s.property
    have hb := hBb s
    have hcc := hCb s
    norm_num [R,K]
    nlinarith [hh.2.2.2.1,hh.2.2.2.2]
  have hres (s : unitInterval) : ‖A s/B s‖≤(1-(K:ℝ))*R := by
    convert (hsmall s).le using 1 <;> norm_num [K] <;> ring
  obtain ⟨η,hηc,hηn,hηz,hηe,hηu⟩ := continuous_quartic_correction
    (fun s : unitInterval => A s) (fun s : unitInterval => B s) (fun s : unitInterval => C s)
    (fun s : unitInterval => q.cubic s) (fun s : unitInterval => q.quartic s) R K
    (hAc.comp continuous_subtypeVal) (hBc.comp continuous_subtypeVal) (hCc.comp continuous_subtypeVal)
    (hc.2.2.2.1.comp continuous_subtypeVal) (hc.2.2.2.2.comp continuous_subtypeVal)
    (by norm_num [R]) hBn (by norm_num [K]) hbound hres
  have hid (s : unitInterval) (v : ℂ) :
      A s+B s*v+C s*v^2+q.cubic s*v^3+q.quartic s*v^4=J s*d.G (U s+v) (γ s) := by
    have ht := timeQuantitiesForPath_taylor bases ha e m l b U J s v
    have hp := full_parameter_difference_add d e (U s) v (γ s)
    dsimp only [A,B,C]
    linear_combination ht-J s*hp
  have hJn (s : unitInterval) : J s≠0 :=
    path_inverse_nonzero_of_defect bases e m l b U J s (hq s s.property).2.1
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
    dsimp only [R] at hs
    nlinarith
  · intro s z hz hnorm
    have hh : A s+B s*(z-U s)+C s*(z-U s)^2+q.cubic s*(z-U s)^3+q.quartic s*(z-U s)^4=0 := by
      rw [hid,show U s+(z-U s)=z by ring,hz,mul_zero]
    have he := hηu s (z-U s) hnorm hh
    linear_combination he
#print axioms uniform_path_root
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
