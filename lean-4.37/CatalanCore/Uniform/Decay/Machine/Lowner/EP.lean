module
public import CatalanCore.Uniform.Decay.Machine.Lowner.KeptOffsets
public import CatalanCore.Uniform.Decay.Machine.Lowner.Frame
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Filter
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Class
open scoped BigOperators
/-- One helper for each retained jet slot of a physical head class. -/
abbrev Helper (D : ClassDRationalDesign) := KeptHelper D

noncomputable def helperOffset (D : ClassDRationalDesign) (h : Helper D) : ℚ :=
  1 / 2 + ((Fintype.equivFin (Helper D) h).val : ℚ) / (2 * (Fintype.card (Helper D) + 1))

noncomputable def helperCosets (D : ClassDRationalDesign) : List Coset :=
  List.ofFn fun h : Fin (Fintype.card (Helper D)) =>
    let j := ((Fintype.equivFin (Helper D)).symm h).1
    { offset := helperOffset D ((Fintype.equivFin (Helper D)).symm h),
      support := [(.place (1 + j.val), .place (1 + D.poleCount + j.val))],
      jetOrd := 0, fugacity := 1, atomField := atomField D, step := 1 }

noncomputable def probeCosets (D : ClassDRationalDesign) : List Coset :=
  List.ofFn fun j : Fin D.blocks.common.n =>
    let b := D.blocks.common.block j
    { offset := (b.residue : ℚ), support := [(.rational b.u, .rational b.v)],
      jetOrd := 0, fugacity := 1, atomField := atomField D, step := b.d }

noncomputable def capacity (D : ClassDRationalDesign) : PiecewiseMeasure :=
  (List.ofFn fun h : Fin (Fintype.card (Helper D)) =>
    let j := ((Fintype.equivFin (Helper D)).symm h).1
    { lo := .place (1 + j.val), hi := .place (1 + D.poleCount + j.val), dens := 1 }) ++
  frozenBlocks D.blocks.common 1
/-- The moving Löwner equilibrium problem. `resolve D (pt 0)` supplies its crossing and sorted arm ends.
The scale is the native rank `stride*r`, with one species, one plane, charge +1,
physical strip field 2π|Im z|, negative averaged node charge, and actual probe grids.
Higher poles use distinct ordinary helper grids, each at bounded unscaled distance
from its physical pole; all cosets have the full frozen-charge atom field. -/
noncomputable def ep (D : ClassDRationalDesign) : EP where
  kernel := { quotientL := present RatFunc.X, reflectionsL := [], conjugation := true }
  normaliser := { A := 0, B := 0 }
  nSp := 1
  nPl := 1
  species := fun _ =>
    { mass := D.blocks.totalMass, countOrd := 1, contour := none, field := stripField,
      contourJet := 0, cosets := helperCosets D ++ probeCosets D,
      cap := some (capacity D), banks := [] }
  mapsL := fun _ _ => none
  charges := fun _ _ => 1
  frozen := fun _ => frozen D
  probe := some (fun _ => List.ofFn fun j : Fin D.blocks.common.n =>
    ((D.blocks.common.block j).u, (D.blocks.common.block j).v))
  targets := { constants := [D.centre], polydisc := 1, scaleConversion := 1 }

/-- Count in each of the finitely many paired-deletion modes. -/
def N (D : ClassDRationalDesign) (m : Mode D) (n : ℕ) : Fin (ep D).nSp → ℕ :=
  fun _ => count D m n


end CatalanCore.Uniform.Decay.Machine.Lowner
