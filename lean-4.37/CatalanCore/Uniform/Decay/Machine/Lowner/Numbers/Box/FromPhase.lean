module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Format
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Assemble
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsTrace

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

 theorem BoxFormat.signsMatches {D : ClassDRationalDesign} (B : BoxFormat D)
    (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true) :
    Signs.Matches B.family (B.algebra lo hi x hx hrows ha) x := ⟨rfl,rfl,rfl,rfl⟩

/-- Final common assembly after the finite phase-plan compiler. Trace signs,
all value fields and the free real parameters are constructed internally. -/
noncomputable def numbers_of_phase_certificate {D : ClassDRationalDesign} (B : BoxFormat D)
    (trace : Signs.TraceTable B.dimension) (lo hi : Fin B.dimension→ℚ)
    (x : Fin B.dimension→ℝ) (hx : InBox lo hi x)
    (hrows : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true)
    (phase : NumbersAlgebra.PhaseChain.Certificate (B.algebra lo hi x hx hrows ha))
    (rho loss : ℚ) (values : Fin B.values.leaves.length→RatInterval)
    (hv : ∀j,(values j).Contains (actualValues B.values.leaves (B.algebra lo hi x hx hrows ha) x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi)
    (hvalue : B.values.check rho loss lo hi values pi=true)
    (htrace : trace.check B.family lo hi=true)
    (hOld : (B.algebra lo hi x hx hrows ha).U (B.algebra lo hi x hx hrows ha).old.1=0) : Numbers D := by
  let a := B.algebra lo hi x hx hrows ha
  have hfits := B.valueFits lo hi x hx hrows ha
  have hchecked := B.values.fields_of_check a x hfits rho loss lo hi hx values hv pi hp hvalue
  have hphase := NumbersAlgebra.phase_fields a hchecked.phase_mark phase
  have htc := trace.check_sound B.family a lo hi hx (B.signsMatches lo hi x hx hrows ha) hphase.no_N_roots htrace
  exact numbers_of_certificates a htc phase rho loss (ValueLayout.freeFacts a rho loss hchecked hOld)

#print axioms numbers_of_phase_certificate
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
