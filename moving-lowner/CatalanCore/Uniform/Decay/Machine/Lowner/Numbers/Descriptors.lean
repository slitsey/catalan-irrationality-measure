module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.EndpointLift
public import Mathlib.Data.List.Nodup

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
open Complex Set Polynomial CoverAux Band Integrals
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : NumbersAlgebra D)

 theorem root_count_one {r : ℝ} (hr : r ∈ n.data.roots) : n.data.roots.count r=1 := by
  have hz : CoverAux.eval (branches n.data.roots) (r : ℂ)=0 := by
    rw [CoverAux.eval_branches]
    exact List.prod_eq_zero (List.mem_map.mpr ⟨r,hr,by simp⟩)
  rw [n.root_factor,eval_real,bandPolynomial_eval] at hz
  have hz' : bandProduct n.intervals r=0 := by exact_mod_cast hz
  obtain ⟨iv,hi,he⟩ := List.mem_map.mp (List.prod_eq_zero_iff.mp hz')
  change (r-iv.1)*(r-iv.2)=0 at he
  rcases mul_eq_zero.mp he with h | h
  · rw [sub_eq_zero.mp h]
    exact (n.simple_endpoints iv hi).1
  · rw [sub_eq_zero.mp h]
    exact (n.simple_endpoints iv hi).2

noncomputable def rootBit (q : ℝ) : Bool := by
  classical
  exact decide (q ∈ n.data.roots)
noncomputable def poleBit (q : ℝ) : Bool := by
  classical
  exact decide (q ∈ allPoles n.data)

 theorem root_selection (q : ℝ) : EndpointSelection n.data.roots q (n.rootBit q) := by
  classical
  by_cases hq : q∈n.data.roots
  · simpa only [EndpointSelection,rootBit,decide_eq_true_eq.mpr hq,ite_true] using n.root_count_one hq
  · simp [EndpointSelection,rootBit,hq]

 theorem pole_selection (q : ℝ) : EndpointSelection (allPoles n.data) q (n.poleBit q) := by
  classical
  by_cases hq : q∈allPoles n.data
  · simpa only [EndpointSelection,poleBit,decide_eq_true_eq.mpr hq,ite_true] using List.count_eq_one_of_mem n.simple_poles hq
  · simp [EndpointSelection,poleBit,hq]

noncomputable def factors (q : ℝ) : FiniteFactors :=
  FiniteFactors.fromData n.data q (n.rootBit q) (n.poleBit q)

 theorem factors_valid (q : ℝ) : (n.factors q).Valid :=
  FiniteFactors.fromData_valid n.data n.admissible q _ _ (n.root_selection q) (n.pole_selection q)
 theorem factors_match (q : ℝ) : (n.factors q).Matches n.data :=
  FiniteFactors.fromData_matches n.data q _ _ (n.root_selection q) (n.pole_selection q)
 theorem factors_endpoint (q : ℝ) : (n.factors q).liftedEndpoint=rawLift n.data q :=
  NumbersAux.finiteEndpoint_real (n.factors q) n.admissible.η_pos

/-- A certified coefficient descriptor plus its marked branch and outside
rational amplitude. Root implementations can replace the existential scale
by C19's chosen rational checks at any fixed coefficient layout. -/
structure CertifiedValue where
  dimension : ℕ
  descriptor : CurveIntegral dimension
  parameters : Fin dimension → ℝ
  branch : ℝ → ℂ
  amplitude : ℚ
  amplitude_pos : 0<amplitude
  isBranch : descriptor.IsBranch parameters branch
  boundedNear : descriptor.BoundedNear parameters

noncomputable def CertifiedValue.value (v : CertifiedValue) : ℂ :=
  (v.amplitude : ℂ)*∫ t in Ioo (0 : ℝ) 1,v.descriptor.integrand v.parameters v.branch t

noncomputable def momentPolynomial (q : ℝ) (j : ℕ) (c : ℂ) : Polynomial ℂ :=
  (n.factors q).momentNumerator 2 j c ((canceledCritical n.data).map (algebraMap ℝ ℂ))

noncomputable def momentDescriptor (q : ℝ) (j : ℕ) (c : ℂ) : CertifiedValue := by
  let g := n.factors q
  let B := n.momentPolynomial q j c
  let ex := FiniteFactors.certified_descriptor g (n.factors_valid q) 4 (by norm_num) B
  let M := Classical.choose ex
  let K := Classical.choose (Classical.choose_spec ex)
  have hs := Classical.choose_spec (Classical.choose_spec ex)
  exact ⟨(g.layout 4 B).parameterCount,Coefficients.descriptor (g.layout 4 B) M K,
    g.encoded 4 (g.layout 4 B) B,(fun t=>g.radical 4 t/Coefficients.normalizer M),K,
    hs.2.1,hs.2.2.1,hs.2.2.2.1⟩

 theorem momentDescriptor_value (q : ℝ) (j : ℕ) (c : ℂ) :
    (n.momentDescriptor q j c).value=
      ∫ t in Ioo (0 : ℝ) 1,(n.momentPolynomial q j c).eval (t : ℂ)/
        ((n.factors q).denominator 4 t*(n.factors q).radical 4 t) := by
  exact (Classical.choose_spec (Classical.choose_spec
    (FiniteFactors.certified_descriptor (n.factors q) (n.factors_valid q) 4 (by norm_num)
      (n.momentPolynomial q j c)))).2.2.2.2

noncomputable def firstDescriptor (q : ℝ) : CertifiedValue := n.momentDescriptor q 1 1
noncomputable def secondDescriptor (q : ℝ) : CertifiedValue := n.momentDescriptor q 2 (1/2)

 theorem firstDescriptor_value (q : ℝ) :
    (n.firstDescriptor q).value=rawPhase n.data n.potential q := by
  rw [firstDescriptor,n.momentDescriptor_value]
  have hh := FiniteFactors.firstMoment_value (n.factors_match q) (n.factors_valid q)
    n.admissible n.endpoints_uncharged n.phase_spec.1 n.phase_spec.2.2.1 n.phase_spec.2.1 2 (by norm_num)
  rw [n.factors_endpoint] at hh
  exact hh

 theorem secondDescriptor_value (q : ℝ) : (n.secondDescriptor q).value.re=n.V q := by
  rw [secondDescriptor,n.momentDescriptor_value]
  have hh := FiniteFactors.secondMoment_value (n.factors_match q) (n.factors_valid q)
    n.admissible n.endpoints_uncharged n.phase_spec.1 n.phase_spec.2.2.1 n.phase_spec.2.1 2 (by norm_num)
  rw [n.factors_endpoint] at hh
  exact congrArg Complex.re hh

#print axioms firstDescriptor_value
#print axioms secondDescriptor_value
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
