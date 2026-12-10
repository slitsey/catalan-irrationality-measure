module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Physical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Descriptors
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.RationalGaps

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra
open Complex Set Polynomial CoverAux Band Integrals
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : NumbersAlgebra D)

noncomputable def infinityDescriptor (B : Polynomial ℂ) : CertifiedValue := by
  let g := InfinityFactors.fromData n.data
  let ex := InfinityFactors.certified_descriptor g (InfinityFactors.fromData_valid n.data n.admissible) 2 (by norm_num) B
  let M := Classical.choose ex
  let K := Classical.choose (Classical.choose_spec ex)
  have hs := Classical.choose_spec (Classical.choose_spec ex)
  exact ⟨(g.layout 2 B).parameterCount,Coefficients.descriptor (g.layout 2 B) M K,
    g.encoded 2 B,(fun t=>g.radical 2 t/Coefficients.normalizer M),K,
    hs.2.1,hs.2.2.1,hs.2.2.2.1⟩

 theorem infinityDescriptor_value (B : Polynomial ℂ) :
    (n.infinityDescriptor B).value=∫ t in Ioo (0 : ℝ) 1,B.eval (t : ℂ)/
      ((InfinityFactors.fromData n.data).denominator 2 t*(InfinityFactors.fromData n.data).radical 2 t) := by
  exact (Classical.choose_spec (Classical.choose_spec
    (InfinityFactors.certified_descriptor (InfinityFactors.fromData n.data)
      (InfinityFactors.fromData_valid n.data n.admissible) 2 (by norm_num) B))).2.2.2.2

noncomputable def levelDescriptor : CertifiedValue :=
  n.infinityDescriptor (InfinityFactors.levelPolynomial n.data 2)
noncomputable def phaseDescriptor : CertifiedValue :=
  n.infinityDescriptor (InfinityFactors.phasePolynomial n.data 2)

 theorem levelDescriptor_value : -(n.levelDescriptor.value).re=n.levelValue := by
  rw [levelDescriptor,n.infinityDescriptor_value]
  rfl
 theorem phaseDescriptor_value : n.phaseDescriptor.value=n.phaseValue := by
  rw [phaseDescriptor,n.infinityDescriptor_value]
  rfl
end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
open Complex Set Polynomial CoverAux Band Integrals
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign} (n : Numbers D)

/-- Explicit finite arithmetic in first/second descriptor values. Only fixed
rational gap coefficients and finite algebraic endpoint data occur besides
these values; RationalGaps proves that each gap coefficient is rational. -/
noncomputable def certifiedEndpointValue : ℝ :=
  let W := fun q => (n.toNumbersAlgebra.firstDescriptor q).value
  let V := fun q => (n.toNumbersAlgebra.secondDescriptor q).value.re
  let v := fun q => if q<n.J then -V q+2*V n.J else V q
  let u := fun q => if q<n.J then -(W q).re else (W q).re
  let p := fun q => if q<n.bankCut then -(W q).im/Real.pi else (W q).im/Real.pi
  (-2)*V n.J+
  (n.gaps.map fun B => B.w*(v B.hi-v B.lo)).sum+
  (n.intervals.map fun iv => (1+2*nodeDensity n.data.e iv.1)*(v iv.2-v iv.1)-
    u iv.1*(p iv.2-p iv.1)).sum-
  (∑ h : Helper D, 2*
    (v (max n.J (-((D.pole h.1).headRate:ℝ)))-v (min n.J (-((D.pole h.1).headRate:ℝ)))))

 theorem certifiedEndpointValue_eq : n.certifiedEndpointValue=n.endpointExpression := by
  unfold certifiedEndpointValue
  simp only [n.toNumbersAlgebra.firstDescriptor_value,n.toNumbersAlgebra.secondDescriptor_value]
  simp only [endpointExpression,bands,List.map_map,Function.comp_def,Banded.endpointDeficit]
  rfl

 theorem endpointValue_certified (c : n.ChargeData) :
    (n.physicalData c).endpointValue=n.certifiedEndpointValue :=
  (n.endpointValue_eq c).trans n.certifiedEndpointValue_eq.symm

 theorem node_layout : D.nodeMeasure=pieceMeasure [⟨1,0,1⟩,⟨1/2,1,n.data.e⟩] :=
  n.toNumbersAlgebra.nodes
 theorem firstDescriptor_height : ((n.toNumbersAlgebra.firstDescriptor n.J).value).im<0 := by
  rw [n.toNumbersAlgebra.firstDescriptor_value]
  exact n.raw_height
 theorem level_certified : n.L= -(n.toNumbersAlgebra.levelDescriptor.value).re :=
  n.level_eq.trans n.toNumbersAlgebra.levelDescriptor_value.symm
 theorem phase_certified : n.toNumbersAlgebra.phaseDescriptor.value=(Real.pi : ℂ)*I :=
  n.toNumbersAlgebra.phaseDescriptor_value.trans n.phase_mark

 theorem solving_curve_certified (c : n.ChargeData) (rate : ℝ)
    (hrate : rate ≤ n.certifiedEndpointValue-(D.blocks.totalMass:ℝ)*n.delta) :
    ∃ (x : ℝ) (C : Curve (ep D)), C.pt=resolve D x ∧ AllowedContour D C.pt (C.Γ 0) ∧
      C.Solves n.rho 1 (countError D) ∧ rate ≤ C.D ∧
      C.D=n.certifiedEndpointValue-(D.blocks.totalMass:ℝ)*n.delta := by
  rw [n.certifiedEndpointValue_eq] at hrate ⊢
  exact n.solving_curve c rate hrate

#print axioms certifiedEndpointValue_eq
#print axioms endpointValue_certified
#print axioms firstDescriptor_height
#print axioms level_certified
#print axioms phase_certified
#print axioms solving_curve_certified
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers
