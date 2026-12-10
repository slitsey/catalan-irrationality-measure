module

public import CatalanCore.Uniform.Root.G239.Curve.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.LocalPolynomials
public import CatalanCore.Uniform.Root.G239.Curve.AlgebraicFamily
public import CatalanCore.Uniform.Root.G239.Curve.NodeImaginary
public import CatalanCore.Uniform.Root.G239.Curve.NodeEquations
public import CatalanCore.Uniform.Root.G239.Curve.NodeJacobian
public import CatalanCore.Uniform.Root.G239.Curve.NodeContraction
public import CatalanCore.Uniform.Decay.Machine.RH.Ends

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Root.G239.Curve

open CatalanMeasure.Parametric CatalanCore.Uniform CatalanCore.GNV
open CatalanCore.Uniform.Decay.Machine.RH Polynomial

/-! The one-parameter family of algebraic curves, before the period-selected parameter is chosen. -/

abbrev NodeParameter := Set.Icc (nodeParameterLo : ℝ) (nodeParameterHi : ℝ)

theorem exists_node_family :
    ∃ f : NodeParameter → (Fin 9 → ℝ), Continuous f ∧
      ∀ t, f t∈nodeIntegerCertificate.carrier ∧
        (∀ x, x∈nodeIntegerCertificate.carrier →
          (nodeAlgebraicValue t.val x=0 ↔ x=f t)) ∧
        (dataOfCoordinates (Fin.cons t.val (f t))).Nodes ∧
        11/20 < (dataOfCoordinates (Fin.cons t.val (f t))).w.im := by
  obtain ⟨f,hf,hzero⟩ := node_continuous_family
  refine ⟨f,hf,?_⟩
  intro t
  have ht := hzero t
  refine ⟨ht.1,ht.2,?_,?_⟩
  · exact node_zero_nodes t.val (f t) ((ht.2 (f t) ht.1).mpr rfl)
  · exact nodeImaginary_lower t.val (f t) t.property ht.1

noncomputable def nodeFamily : NodeParameter → (Fin 9 → ℝ) :=
  Classical.choose exists_node_family
noncomputable def familyData (t : NodeParameter) : AlgebraicData g239 :=
  dataOfCoordinates (Fin.cons t.val (nodeFamily t))

theorem familyData_nodes (t : NodeParameter) : (familyData t).Nodes := by
  exact (Classical.choose_spec exists_node_family).2 t |>.2.2.1
theorem familyData_im (t : NodeParameter) : 11/20 < (familyData t).w.im := by
  exact (Classical.choose_spec exists_node_family).2 t |>.2.2.2

def IsBranchValue {P : Parameters} (d : AlgebraicData P) (z : ℂ) : Prop :=
  ∃ y : ℂ, d.G y z=0 ∧ d.Gy y z=0

/-- The upper complex node pairs labels 0 and 3 in the enumeration fixed by
    its infinity and finite-pole residue profiles. -/
def NodeInfinityPairing {P : Parameters} (d : AlgebraicData P) : Prop :=
  ∀ r : Fin 4 → ℂ → ℂ,
    (∀ k, AnalyticOnNhd ℂ (r k) {z : ℂ | 0 < z.im}) →
    (∀ k z, 0 < z.im → d.G (r k z) z = 0) →
    (∀ z : ℂ, 0 < z.im → z ≠ d.w → Function.Injective (fun k => r k z)) →
    (∀ k, Filter.Tendsto (fun z : ℂ => z*r k z)
      (Bornology.cobounded ℂ ⊓ Filter.principal {z : ℂ | 0 < z.im})
      (nhds ((![-AlgebraicData.a1 P,-AlgebraicData.beta P,0,-AlgebraicData.beta P] :
        Fin 4 → ℝ) k : ℂ))) →
    (∀ k, Filter.Tendsto (fun z : ℂ => z*r k z)
      (nhdsWithin (0 : ℂ) {z : ℂ | 0 < z.im})
      (nhds ((![-AlgebraicData.a3 P,-AlgebraicData.a3 P,0,-AlgebraicData.b1 P] :
        Fin 4 → ℝ) k : ℂ))) →
    (∀ k, Filter.Tendsto (fun z : ℂ => (z-1)*r k z)
      (nhdsWithin (1 : ℂ) {z : ℂ | 0 < z.im})
      (nhds ((![P.h0/P.n0,P.h0/P.n0,0,-AlgebraicData.b2 P] :
        Fin 4 → ℝ) k : ℂ))) →
    r 0 d.w = d.yw ∧ r 3 d.w = d.yw

/-- Algebraic input for the generic sheet construction: the complete branch
locus, simple ends, ordinary nodes, real root counts and the marked ranks.
These are polynomial properties; none assumes the existence of RH sheets. -/
structure QuarticRegular {P : Parameters} (d : AlgebraicData P) (e : Ends) : Prop where
  admissible : Admissible P
  n_pos : 0<P.n0
  positive_parameters : 0<P.b0 ∧ 0<P.q0 ∧ 0<P.h0 ∧ 2*P.g0<P.n0
  nodes : d.Nodes
  w_im : 0<d.w.im
  ca_between : e.s₁<d.ca ∧ d.ca<e.s₂
  degree : ∀ z : ℂ, z≠0 → z≠1 → z≠-1 → (d.GPolynomial z).natDegree=4
  branch_locus : ∀ z : ℂ, z≠0 → z≠1 → z≠-1 →
    (IsBranchValue d z ↔ z=(e.uL : ℂ) ∨ z=(e.cb : ℂ) ∨ z=(e.s₁ : ℂ) ∨
      z=(e.s₂ : ℂ) ∨ z=(e.m₁ : ℂ) ∨ z=(e.m₂ : ℂ) ∨
      z=(d.ca : ℂ) ∨ z=d.w ∨ z=star d.w)
  simple_ends : ∀ a∈[e.uL,e.cb,e.s₁,e.s₂,e.m₁,e.m₂],
    ∃ y : ℂ, d.G y a=0 ∧ d.Gy y a=0 ∧ d.Gyy y a≠0 ∧ d.Gt y a≠0
  real_ordinary : d.Gyy d.ya d.ca≠0 ∧
    0<(d.Gyy d.ya d.ca*d.Gtt d.ya d.ca-(d.Gyt d.ya d.ca)^2).re
  unique_real_node : ∀ r : ℝ, d.G r d.ca=0 → d.Gy r d.ca=0 → r=d.ya
  node_pairing : NodeInfinityPairing d
  complex_ordinary : d.Gyy d.yw d.w≠0 ∧
    d.Gyy d.yw d.w*d.Gtt d.yw d.w-(d.Gyt d.yw d.w)^2≠0
  local_zero : AlgebraicData.OrdinaryLocalNode d.zeroPolynomial (-AlgebraicData.a3 P) 0
  local_one : AlgebraicData.SimpleLocalBranch d.onePolynomial (AlgebraicData.a2 P/2) 1
  local_minus_one : AlgebraicData.SimpleLocalBranch d.reciprocalPolynomial 0 (-1)
  regular_minus_one : (d.GPolynomial (-1)).natDegree=2 ∧ (d.GPolynomial (-1)).Separable
  local_infinity : AlgebraicData.OrdinaryLocalNode d.infinityPolynomial (-AlgebraicData.beta P) 0
  real_root_counts : ∀ I : Fin 9, ∀ x∈e.interval I, x≠0 → x≠d.ca →
    Set.ncard {y : ℝ | d.G y x=0}=(![4,2,4,2,0,2,4,2,4] : Fin 9 → ℕ) I
  rank_uL : ∃ y : ℝ, d.G y e.uL=0 ∧ d.Gy y e.uL=0 ∧
    ∀ r : ℝ, d.G r e.uL=0 → y≤r
  rank_cb : ∃ y : ℝ, d.G y e.cb=0 ∧ d.Gy y e.cb=0 ∧
    ∀ r : ℝ, d.G r e.cb=0 → r≤y
  rank_m₂ : ∃ y : ℝ, d.G y e.m₂=0 ∧ d.Gy y e.m₂=0 ∧
    ∀ r : ℝ, d.G r e.m₂=0 → r≤y


end CatalanCore.Uniform.Root.G239.Curve
