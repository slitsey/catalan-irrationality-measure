module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleChain
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhysicalSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcJump
public import CatalanCore.Uniform.Decay.Machine.Lowner.Trace.HeightPairData

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

 theorem simpleJunction_vertex (p : Simple.Parameters) (j : ℝ) :
    (j : ℂ) ∈ Complex.ofReal '' Set.range (simpleVertices p j) :=
  ⟨j,⟨0,rfl⟩,rfl⟩

noncomputable def simpleSystem (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    LegSystem ((Unit ⊕ Unit) ⊕ Fin 4) :=
  physicalSystem H.geometry.leg H.junction H.geometry.upper
    (fun τ => H.geometry.clocked.p τ/(Real.pi : ℂ)) (H.geometry.clocked.p_hol.div_const _)
    (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities (simpleJunction_vertex p j)

 theorem simpleSystem_support (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ)) :
    (simpleSystem p H hj).supp =
      (H.geometry.leg.range ∪ (reflectLeg H.geometry.leg).range) ∪
        (realChainSystem (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities).supp :=
  physicalSystem_support _ _ _ _ _ _ _ _ _

 theorem simpleSystem_jumps (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ))
    (hΘ : DifferentiableOn ℂ (Trace.phase ξ η p.charges) upper)
    (hΘodd : ∀ w ∈ upper, Trace.phase ξ η p.charges (deck w) = -Trace.phase ξ η p.charges w)
    (hWc : ContinuousOn (Trace.potential ξ η p.charges) upper)
    (hWodd : ∀ w ∈ upper, Trace.potential ξ η p.charges (deck w) = -Trace.potential ξ η p.charges w)
    (hW : ∀ w ∈ upper, HasDerivAt (Trace.potential ξ η p.charges)
      (Trace.phase ξ η p.charges w * deriv (projection ξ η) w) w)
    (hboundary : Tendsto (Trace.potential ξ η p.charges) (𝓝[upper] (rawRealSheet ξ η j))
      (𝓝 (Trace.potential ξ η p.charges (rawRealSheet ξ η j))))
    (hk : (Trace.potential ξ η p.charges (rawRealSheet ξ η j)).im < 0) :
    ∀ i t, t ∈ Ioo (0 : ℝ) 1 →
      GJump ((simpleSystem p H hj).L i) ((simpleSystem p H hj).h i)
        (reflectedField (physicalTheta H.geometry.leg ξ η j (Trace.phase ξ η p.charges))) t := by
  intro i t ht
  have harc := clocked_physical_jump H.geometry.leg H.eta_pos H.geometry.tip H.junction
    H.geometry.upper H.geometry.tangent hΘ hΘodd hWc hWodd hW hboundary hk H.geometry.clocked ht
  cases i with
  | inl i =>
    cases i with
    | inl u => exact reflectedField_upper_jump (H.geometry.upper t ⟨ht.1.le,ht.2⟩) harc
    | inr u => exact reflectedField_lower_jump (H.geometry.upper t ⟨ht.1.le,ht.2⟩) harc
  | inr i => exact simple_chain_jumps H.geometry.leg p H.eta_pos H.geometry.tip H.junction H.geometry.upper hj i ht

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleSystem_jumps
