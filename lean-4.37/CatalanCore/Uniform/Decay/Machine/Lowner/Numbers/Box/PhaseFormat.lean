module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhaseSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Format
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.Class

theorem BoxFormat.phaseMatches {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true) :
    Phase.Matches B.family (B.algebra lo hi x hx hrows ha) x :=
  ⟨⟨rfl,rfl,rfl,rfl⟩,rfl,rfl,rfl⟩

/-- The row-facing phase compiler: a table and one Boolean receipt, alongside
the existing rational-box solution and algebra receipts. -/
noncomputable def Phase.Table.certificate_of_box_check {D : ClassDRationalDesign}
    (B : BoxFormat D) (T : Phase.Table B.dimension)
    (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true)
    (hc : T.check B.family lo hi=true) :
    NumbersAlgebra.PhaseChain.Certificate (B.algebra lo hi x hx hrows ha) :=
  T.certificate_of_check B.family (B.algebra lo hi x hx hrows ha) lo hi hx
    (B.phaseMatches lo hi x hx hrows ha) hc

#print axioms Phase.Table.certificate_of_box_check
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box

