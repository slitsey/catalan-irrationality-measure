module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.KernelContinuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Period.FiniteKernelContinuity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactory
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteAgreement
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box

theorem finite_model_integrand_continuous {T : Type*} [TopologicalSpace T]
    (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (X : T → (Fin geometry.unknownCount → ℝ)) (hX : Continuous X)
    (hη : ∀ x,0<X x geometry.etaIndex) (hA : ∀ x,0<geometry.A.re.eval (X x))
    (j : ℕ) (c : ℂ) {s : ℝ} (hs : s∈Set.Ioo (0:ℝ) 1)
    (hn : ∀ x,(FiniteFactory.model geometry point (X x)).denominator 4 s *
      (FiniteFactory.model geometry point (X x)).radical 4 s ≠ 0) :
    Continuous (fun x =>
      let g := FiniteFactory.model geometry point (X x)
      (g.momentNumerator 2 j c (DivisionLists.interpret geometry.kernel (X x))).eval (s:ℂ) /
        (g.denominator 4 s*g.radical 4 s)) := by
  let g := fun x => FiniteFactory.model geometry point (X x)
  have hξc : Continuous (fun x => (g x).ξ) := (continuous_apply geometry.xiIndex).comp hX
  have hηc : Continuous (fun x => (g x).η) := (continuous_apply geometry.etaIndex).comp hX
  have hAc : Continuous (fun x => (g x).A) := geometry.A.re.contDiff.continuous.comp hX
  have hqc : Continuous (fun x => (g x).q) := point.contDiff.continuous.comp hX
  let roots := (FiniteFactory.roots geometry point).map (fun i => fun x : T => X x i)
  have hroots : ∀ r∈roots,Continuous r := by
    intro r hr
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
    exact (continuous_apply i).comp hX
  have hR := finite_radical_parameter_continuous g roots (FiniteFactory.atRoot geometry point)
    hξc hηc hAc hqc hη hA hroots (by intro x; simp only [g,FiniteFactory.model,roots,List.map_map]; rfl)
    (fun _ => rfl) 4 hs
  let poles : List (T → ℝ) := (FiniteFactory.poles geometry point).map (fun q : ℚ => fun _ : T => (q:ℝ))
  have hpoles : ∀ p∈poles,Continuous p := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := List.mem_map.mp hp
    exact continuous_const
  have hD := finite_denominator_parameter_continuous g poles (FiniteFactory.atPole geometry point)
    hξc hηc hqc hpoles (by intro x; simp only [g,FiniteFactory.model,poles,List.map_map]; rfl)
    (fun _ => rfl) 4 s
  have hup : Continuous (fun x => upperTip (g x).ξ (g x).η) := by unfold upperTip; fun_prop
  have hpath : Continuous (fun x => (g x).path 4 s) := by
    unfold FiniteFactors.path
    exact hup.fun_add (continuous_const.fun_mul ((Complex.continuous_ofReal.comp hqc).sub hup))
  have hK := interpreted_polynomial_parameter_continuous geometry.kernel X (fun x => (g x).path 4 s) hX hpath
  let exponent := (4-1)+4*j-(4*FiniteFactors.endpointMultiplicity (FiniteFactory.atPole geometry point)+
    2*FiniteFactors.endpointMultiplicity (FiniteFactory.atRoot geometry point))
  have hN := finite_numerator_parameter_continuous g
    (fun x => DivisionLists.interpret geometry.kernel (X x)) 2 j exponent c s hξc hηc hqc hK (fun _ => rfl)
  have hDR : Continuous (fun x => (g x).denominator 4 s*(g x).radical 4 s) := hD.fun_mul hR
  exact hN.div hDR hn

/-- Actual data may be identified with the continuous model only on the solution
path. The algebraic kernel identity and root/pole permutations suffice. -/
theorem actual_finite_integrand_continuous {T : Type*} [TopologicalSpace T]
    (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (X : T → (Fin geometry.unknownCount → ℝ)) (hX : Continuous X)
    (d : T → Lowner.CoverAux.Data)
    (hη : ∀ x,0<X x geometry.etaIndex) (hA : ∀ x,0<geometry.A.re.eval (X x))
    (he : ∀ x,FiniteFactory.Equivalent (FiniteFactory.model geometry point (X x))
      (factors (d x) (point.eval (X x))))
    (hk : ∀ x,DivisionLists.interpret geometry.kernel (X x)=
      (canceledCritical (d x)).map (algebraMap ℝ ℂ))
    (j : ℕ) (c : ℂ) {s : ℝ} (hs : s∈Set.Ioo (0:ℝ) 1)
    (hn : ∀ x,(finiteData (d x) (point.eval (X x)) j c).denominator s *
      (finiteData (d x) (point.eval (X x)) j c).radical s ≠ 0) :
    Continuous (fun x =>
      let I := finiteData (d x) (point.eval (X x)) j c
      I.numerator s/(I.denominator s*I.radical s)) := by
  have hmodel := finite_model_integrand_continuous geometry point X hX hη hA j c hs (by
    intro x
    rw [(he x).denominator,(he x).radical]
    exact hn x)
  apply hmodel.congr
  intro x
  dsimp only
  rw [hk x,(he x).momentNumerator,(he x).denominator,(he x).radical]
  rfl

#print axioms finite_model_integrand_continuous
#print axioms actual_finite_integrand_continuous
end CatalanCore.Uniform.Decay.Machine.Direct
