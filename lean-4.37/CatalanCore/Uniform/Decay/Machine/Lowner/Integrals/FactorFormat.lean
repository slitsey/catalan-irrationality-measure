module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.FiniteCover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityDegree
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityDescriptor
public import Mathlib.Data.List.Count

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
open Complex Set Polynomial CoverAux

noncomputable def allPoles (d : Data) : List ℝ := (distinctPoles d).toList++[1,d.e]

 theorem branches_perm {rs ss : List ℝ} (h : rs.Perm ss) : branches rs=branches ss :=
  (h.map (fun r : ℝ=>(X-C r : Polynomial ℝ))).prod_eq

 theorem canceledDenominator_allPoles (d : Data) : canceledDenominator d=branches (allPoles d) := by
  simp only [canceledDenominator,allPoles,branches,List.map_append,List.prod_append,List.map_cons,
    List.map_nil,List.prod_cons,List.prod_nil,mul_one,Finset.prod_map_toList,simplePolePolynomial]
  ring

/-- Exceptional endpoints alias exactly one member of the corresponding finite
root/pole list; ordinary endpoints lie off the list. -/
noncomputable def EndpointSelection (rs : List ℝ) (q : ℝ) (exceptional : Bool) : Prop :=
  if exceptional then rs.count q=1 else q∉rs
noncomputable def remainingFactors (rs : List ℝ) (q : ℝ) (exceptional : Bool) : List ℝ :=
  if exceptional then rs.erase q else rs

 theorem remainingFactors_separated (rs : List ℝ) (q : ℝ) (b : Bool) (h : EndpointSelection rs q b) :
    ∀r∈remainingFactors rs q b,q≠r := by
  classical
  have hn : q∉remainingFactors rs q b := by
    cases b
    · exact h
    · have hc : rs.count q=1 := h
      apply List.count_eq_zero.mp
      simp [remainingFactors,List.count_erase,hc]
  intro r hr he
  exact hn (he ▸ hr)

 theorem fullFactors_perm (rs : List ℝ) (q : ℝ) (b : Bool) (h : EndpointSelection rs q b) :
    rs.Perm (if b then q::remainingFactors rs q b else remainingFactors rs q b) := by
  classical
  cases b
  · exact List.Perm.refl _
  · have hc : rs.count q=1 := h
    have hq : q∈rs := by
      by_contra hn
      have hz := List.count_eq_zero.mpr hn
      omega
    exact List.perm_cons_erase hq

namespace FiniteFactors
noncomputable def fromData (d : Data) (q : ℝ) (atRoot atPole : Bool) : FiniteFactors where
  ξ := d.ξ
  η := d.η
  A := d.A
  q := q
  roots := remainingFactors d.roots q atRoot
  poles := remainingFactors (allPoles d) q atPole
  atRoot := atRoot
  atPole := atPole

 theorem fromData_valid (d : Data) (h : d.Admissible) (q : ℝ) (atRoot atPole : Bool)
    (hr : EndpointSelection d.roots q atRoot) (hp : EndpointSelection (allPoles d) q atPole) :
    (fromData d q atRoot atPole).Valid :=
  ⟨h.η_pos,h.A_pos,remainingFactors_separated d.roots q atRoot hr,
    remainingFactors_separated (allPoles d) q atPole hp⟩

 theorem fromData_matches (d : Data) (q : ℝ) (atRoot atPole : Bool)
    (hr : EndpointSelection d.roots q atRoot) (hp : EndpointSelection (allPoles d) q atPole) :
    (fromData d q atRoot atPole).Matches d := by
  refine ⟨rfl,rfl,rfl,fullFactors_perm d.roots q atRoot hr,?_⟩
  rw [canceledDenominator_allPoles]
  exact branches_perm (fullFactors_perm (allPoles d) q atPole hp)
end FiniteFactors

namespace InfinityFactors
noncomputable def fromData (d : Data) : InfinityFactors := ⟨d.ξ,d.η,d.A,d.roots,allPoles d⟩
 theorem fromData_valid (d : Data) (h : d.Admissible) : (fromData d).Valid := ⟨h.η_pos,h.A_pos⟩
 theorem fromData_poles_length (d : Data) : (fromData d).poles.length=(distinctPoles d).card+2 := by
  simp [fromData,allPoles]
end InfinityFactors

#print axioms FiniteFactors.fromData_matches
#print axioms FiniteFactors.fromData_valid
end CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
