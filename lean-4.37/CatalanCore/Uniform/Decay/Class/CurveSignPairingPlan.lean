module

public import CatalanCore.Uniform.Decay.Class.CurveSignFiniteReachability
public import CatalanCore.Uniform.Decay.Class.CurveSignBoundary
public import Mathlib.Data.Finset.Max

@[expose] public section

namespace CatalanCore.Uniform.Decay.Class.CurveSign

open Finset

section Components

variable {V : Type*} [Fintype V] [LinearOrder V]
variable (G : SimpleGraph V) [DecidableRel G.Adj]

def componentRepresentative (x : V) : V :=
  (reachableWithin G x (Fintype.card V)).min'
    ⟨x, (mem_reachableWithin_card_iff G).mpr (SimpleGraph.Reachable.refl _)⟩

theorem componentRepresentative_reachable (x : V) :
    G.Reachable (componentRepresentative G x) x :=
  (mem_reachableWithin_card_iff G).mp (Finset.min'_mem _ _)

theorem componentRepresentative_eq_iff {x y : V} :
    componentRepresentative G x = componentRepresentative G y ↔ G.Reachable x y := by
  constructor
  · intro eq
    exact (componentRepresentative_reachable G x).symm.trans
      (eq.symm ▸ componentRepresentative_reachable G y)
  · intro reach
    have atX := componentRepresentative_reachable G x
    have atY := componentRepresentative_reachable G y
    have inX : componentRepresentative G y ∈ reachableWithin G x (Fintype.card V) :=
      (mem_reachableWithin_card_iff G).mpr (atY.trans reach.symm)
    have inY : componentRepresentative G x ∈ reachableWithin G y (Fintype.card V) :=
      (mem_reachableWithin_card_iff G).mpr (atX.trans reach)
    exact le_antisymm (Finset.min'_le _ _ inX) (Finset.min'_le _ _ inY)

def componentRepresentatives : Finset V :=
  univ.image (componentRepresentative G)

private def componentCode : G.ConnectedComponent → ↥(componentRepresentatives G) :=
  Quot.lift
    (fun x => ⟨componentRepresentative G x, mem_image_of_mem _ (mem_univ x)⟩)
    (fun _ _ reach => Subtype.ext ((componentRepresentative_eq_iff G).mpr reach))

/-- The finite representative set contains exactly one vertex per graph
component, including singleton vertices. -/
theorem componentRepresentatives_card :
    (componentRepresentatives G).card = Nat.card G.ConnectedComponent := by
  have injective : Function.Injective (componentCode G) := by
    intro x y
    induction x, y using SimpleGraph.ConnectedComponent.ind₂ with
    | h x y =>
      intro eq
      exact SimpleGraph.ConnectedComponent.sound
        ((componentRepresentative_eq_iff G).mp (congrArg Subtype.val eq))
  have surjective : Function.Surjective (componentCode G) := by
    rintro ⟨v, hv⟩
    obtain ⟨x, _, hx⟩ := mem_image.mp hv
    exact ⟨G.connectedComponentMk x, Subtype.ext hx⟩
  rw [Nat.card_congr (Equiv.ofBijective _ ⟨injective, surjective⟩),
    Nat.card_eq_fintype_card, Fintype.card_coe]

end Components

inductive PairingNode
  | endGerm (id : Nat)
  | levelVertex (id : Nat) (order : Nat)
  | subdivision (id : Nat)
  deriving DecidableEq

structure PairingSector where
  pieces : Array Nat
  sign : Sign

structure PairingPlan where
  nodes : Array PairingNode
  edges : Array (Nat × Nat)
  sectors : Array PairingSector

/-- Connectivity on the actual indexed vertices. Parallel edge occurrences
give the same adjacency and can still be counted separately. -/
def indexedPairingGraph (size : ℕ) (edges : Array (Nat × Nat)) : SimpleGraph (Fin size) where
  Adj x y := x ≠ y ∧ ∃ e ∈ edges.toList,
    (e.1 = x.val ∧ e.2 = y.val) ∨ (e.1 = y.val ∧ e.2 = x.val)
  symm := by
    constructor
    rintro x y ⟨hne, e, he, direction⟩
    exact ⟨hne.symm, e, he, direction.symm⟩
  loopless := by
    constructor
    rintro x ⟨hne, _⟩
    exact hne rfl

instance (size : ℕ) (edges : Array (Nat × Nat)) : DecidableRel (indexedPairingGraph size edges).Adj := by
  intro x y
  unfold indexedPairingGraph
  dsimp only
  infer_instance

def PairingPlan.graph (p : PairingPlan) : SimpleGraph (Fin p.nodes.size) :=
  indexedPairingGraph p.nodes.size p.edges

instance (p : PairingPlan) : DecidableRel p.graph.Adj :=
  inferInstanceAs (DecidableRel (indexedPairingGraph p.nodes.size p.edges).Adj)

def PairingPlan.endCount (p : PairingPlan) : ℕ :=
  (p.nodes.toList.filter fun n => match n with | .endGerm _ => true | _ => false).length

def PairingPlan.componentCount (p : PairingPlan) : ℕ :=
  (componentRepresentatives p.graph).card

def PairingPlan.cycleRank (p : PairingPlan) : ℕ :=
  p.edges.size + p.componentCount - p.nodes.size

def PairingPlan.vertexOrders (p : PairingPlan) : List ℕ :=
  p.nodes.toList.filterMap (fun n => match n with | .levelVertex _ order => some order | _ => none)

theorem PairingPlan.componentCount_eq (p : PairingPlan) :
    p.componentCount = Nat.card p.graph.ConnectedComponent :=
  componentRepresentatives_card p.graph

end CatalanCore.Uniform.Decay.Class.CurveSign

#print axioms CatalanCore.Uniform.Decay.Class.CurveSign.PairingPlan.componentCount_eq
