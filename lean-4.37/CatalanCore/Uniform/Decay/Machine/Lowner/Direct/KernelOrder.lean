module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.KernelDivision
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals.InfinityCover
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box Lowner.CoverAux Lowner.Integrals

/-- The cleared critical-kernel order is determined by the discrete format,
so the direct infinity factory never branches on a numerical solution. -/
theorem kernel_order {g : GeometryFormat} {f : AlgebraicFamily g.unknownCount}
    (h : GeometryMatches g f) (x : Fin g.unknownCount → ℝ) (ha : (f.data x).Admissible)
    (hheads : ∀p∈g.heads,0<p.2) : InfinityFactors.numeratorOrder (f.data x)=g.kernelDegree := by
  have hcard : (distinctPoles (f.data x)).card=g.simpleHeads.length := by
    rw [h.distinctPoles_image x ha hheads,Finset.card_image_of_injective _ Rat.cast_injective]
    exact List.toFinset_card_of_nodup (List.nodup_dedup (0::g.heads.map Prod.fst))
  have ho : (if g.oldBand then (List.finRange g.oldCount).map g.oldIndex else []).length=
      (if g.oldBand then 2 else 0) := by
    split_ifs with hb
    · rw [List.length_map,List.length_finRange]
      simp [GeometryFormat.oldCount,hb]
    · rfl
  have hp : (if g.openedProbe then (List.finRange g.probeCount).map g.probeIndex else []).length=
      (if g.openedProbe then 2 else 0) := by
    split_ifs with hb
    · rw [List.length_map,List.length_finRange]
      simp [GeometryFormat.probeCount,GeometryFormat.probeBit,hb]
    · rfl
  have hlen : g.branchIndices.length=(if g.oldBand then 2 else 0)+(if g.openedProbe then 2 else 0) := by
    change ((if g.oldBand then (List.finRange g.oldCount).map g.oldIndex else [])++
      (if g.openedProbe then (List.finRange g.probeCount).map g.probeIndex else [])).length=_
    rw [List.length_append,ho,hp]
  have hr : (f.data x).roots.length/2=g.bandBit+g.probeBit := by
    rw [h.roots_value,List.length_map,hlen]
    cases hb : g.oldBand <;> cases hp : g.openedProbe <;>
      simp [GeometryFormat.bandBit,GeometryFormat.probeBit,hb,hp]
  simp only [InfinityFactors.numeratorOrder,hcard,hr,GeometryFormat.kernelDegree,Nat.add_assoc]

#print axioms kernel_order
end CatalanCore.Uniform.Decay.Machine.Direct
