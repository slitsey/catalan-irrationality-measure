module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Row.ValueCheck
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactors
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityFactorSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteShortFactors
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box SolveAux

/-- The only leaf dispatch: finite moments and compactified infinity moments. -/
def sourceLeafFactors (bits : Nat) (g : GeometryFormat) (leaf : ValueLeaf g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) (pc : PieceCertificate) : RowFactorTriple :=
  match leaf with
  | .rePhaseInf | .imPhaseInf => infinityFactors bits g lo hi pc.a pc.h false
  | .L => infinityFactors bits g lo hi pc.a pc.h true
  | .reW q | .imW q | .V q =>
    ((finiteLeafFactors bits g leaf lo hi pc.a pc.h).1,
      finiteShortSDFactors bits g q lo hi pc.a pc.h)

def leafSelectionCheck (g : GeometryFormat) (leaf : ValueLeaf g.unknownCount)
    (lo hi : Fin g.unknownCount → ℚ) : Bool :=
  match leaf with
  | .rePhaseInf | .imPhaseInf | .L => true
  | _ => finiteLeafCheck g leaf lo hi

/-- S and R use the SAME witness functions, in the actual radical order. -/
def RadicandFactorsEnclose (a h : ℚ) (ps : RowFactorList) (I : IntegralData) : Prop :=
  ∃fs : List (ℝ → ℂ),List.Forall₂ (Ball.Encloses a h) (ps.map factorPayloadBall) fs ∧
    ∀t,(fs.map (fun f => f t)).prod=I.radicand t ∧
      ((fs.map (fun f => f t)).map Complex.sqrt).prod=I.radical t

def FactorsEnclose (a h : ℚ) (ps : RowFactorTriple) (I : IntegralData) : Prop :=
  FactorProductEncloses a h (ps.1.map factorPayloadBall) I.numerator ∧
    FactorProductEncloses a h (ps.2.1.map factorPayloadBall) I.denominator ∧
    RadicandFactorsEnclose a h ps.2.2 I

def PointSign (pc : PieceCertificate) (I : IntegralData) : Prop :=
  let t : ℝ := ((pc.a+pc.h/2 : ℚ) : ℝ)
  if pc.positive then 0<(pc.v.eval Complex.I*I.denominator t*I.radical t).re
    else (pc.v.eval Complex.I*I.denominator t*I.radical t).re<0

/-- A factory and its single universal source theorem travel together.
The numeric row theorem is independent of the factory implementation. -/
structure LeafFactorFactory where
  cacheCheck : KernelCache → (g : GeometryFormat) →
    (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → Bool
  factors : KernelCache → (g : GeometryFormat) → ValueLeaf g.unknownCount →
    (Fin g.unknownCount → ℚ) → (Fin g.unknownCount → ℚ) → PieceCertificate → RowFactorTriple
  encloses : ∀ {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (cache : KernelCache) (B : BoxFormat D) (leaf : ValueLeaf B.dimension)
    (sourceLo sourceHi : Fin B.dimension → ℚ)
    (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (pc : PieceCertificate),
    InBox sourceLo sourceHi x → InBox lo hi x → (∀e∈B.geometry.characteristicRows,e.eval x=0) →
    B.algebraCheck lo hi=true → (∀p∈B.geometry.heads,0<p.2) →
    cacheCheck cache B.geometry sourceLo sourceHi=true →
    leafSelectionCheck B.geometry leaf lo hi=true →
    FactorsEnclose pc.a pc.h (factors cache B.geometry leaf lo hi pc) (leafData leaf (B.family.data x) x)

def leafFactors (factory : LeafFactorFactory) (cache : KernelCache) := factory.factors cache

def factoryCacheCheck (factory : LeafFactorFactory) (r : CertifiedRowData) : Bool :=
  factory.cacheCheck r.kernelCache r.format.geometry r.lo r.hi

theorem leafFactors_enclose (factory : LeafFactorFactory) (cache : KernelCache)
    {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (leaf : ValueLeaf B.dimension)
    (sourceLo sourceHi lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (pc : PieceCertificate)
    (hsource : InBox sourceLo sourceHi x) (hx : InBox lo hi x)
    (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hh : ∀p∈B.geometry.heads,0<p.2)
    (hcache : factory.cacheCheck cache B.geometry sourceLo sourceHi=true)
    (hc : leafSelectionCheck B.geometry leaf lo hi=true) :
    FactorsEnclose pc.a pc.h (leafFactors factory cache B.geometry leaf lo hi pc)
      (leafData leaf (B.family.data x) x) :=
  factory.encloses cache B leaf sourceLo sourceHi lo hi x pc hsource hx hr ha hh hcache hc

/-- The infinity source theorem is taken as a universal hypothesis until its
owner exports it. Finite D/S already use the direct short integer arrays. -/
def SourceInfinitySound (bits : Nat) : Prop :=
  ∀ {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ) (x : Fin B.dimension → ℝ) (a h : ℚ),
    InBox lo hi x → (∀e∈B.geometry.characteristicRows,e.eval x=0) →
    B.algebraCheck lo hi=true → (∀p∈B.geometry.heads,0<p.2) → ∀level,
    RadicandFactorsEnclose a h (infinityFactors bits B.geometry lo hi a h level).2.2
      (infinityData (B.family.data x) level)

def sourceFactory (bits : Nat) (hInfinity : SourceInfinitySound bits) : LeafFactorFactory where
  cacheCheck := fun _ _ _ _ => true
  factors := fun _ => sourceLeafFactors bits
  encloses := by
    intro D cache B leaf sourceLo sourceHi lo hi x pc hsource hx hr ha hh hcache hc
    cases leaf with
    | reW q =>
      have hf := finiteLeafFactors_encloses bits B (.reW q) lo hi x pc.a pc.h hx hr ha hh hc
      have hs := finiteShortSDFactors_encloses bits B q 1 1 lo hi x pc.a pc.h hx hr ha hh hc
      exact ⟨hf.1,hs.1,hs.2⟩
    | imW q =>
      have hf := finiteLeafFactors_encloses bits B (.imW q) lo hi x pc.a pc.h hx hr ha hh hc
      have hs := finiteShortSDFactors_encloses bits B q 1 1 lo hi x pc.a pc.h hx hr ha hh hc
      exact ⟨hf.1,hs.1,hs.2⟩
    | V q =>
      have hf := finiteLeafFactors_encloses bits B (.V q) lo hi x pc.a pc.h hx hr ha hh hc
      have hs := finiteShortSDFactors_encloses bits B q 2 (1/2) lo hi x pc.a pc.h hx hr ha hh hc
      exact ⟨hf.1,hs.1,hs.2⟩
    | rePhaseInf =>
      have hf := infinityFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh false
      exact ⟨hf.1,hf.2.1,hInfinity B lo hi x pc.a pc.h hx hr ha hh false⟩
    | imPhaseInf =>
      have hf := infinityFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh false
      exact ⟨hf.1,hf.2.1,hInfinity B lo hi x pc.a pc.h hx hr ha hh false⟩
    | L =>
      have hf := infinityFactors_encloses bits B lo hi x pc.a pc.h hx hr ha hh true
      exact ⟨hf.1,hf.2.1,hInfinity B lo hi x pc.a pc.h hx hr ha hh true⟩

#print axioms leafFactors_enclose
#print axioms sourceFactory
end CatalanCore.Uniform.Decay.Machine.Direct
