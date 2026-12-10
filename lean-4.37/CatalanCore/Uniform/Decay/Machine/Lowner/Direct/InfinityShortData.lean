module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortTime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FactoryData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Numbers.Box Lowner.Numbers.Enclosures.Sheet

structure InfinityDiskInput where
  upper : Disk
  lower : Disk
  amplitude : Disk
  roots : List Disk
  poles : List Disk

def infinityDiskInput (g : GeometryFormat) (lo hi : Fin g.unknownCount→ℚ) : InfinityDiskInput :=
  let xi:=Short.scalarDisk (.param g.xiIndex) lo hi
  let eta:=Short.scalarDisk (.param g.etaIndex) lo hi
  ⟨Short.diskAdd xi (Short.diskI eta),Short.diskSub xi (Short.diskI eta),
    Short.scalarDisk g.A.re lo hi,
    g.branchIndices.map (fun j=>Short.scalarDisk (.param j) lo hi),
    (g.simpleHeads++[1,g.e]).map rationalDisk⟩

namespace InfinityDiskInput

def affineFactor (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) (r : Disk) : CoefficientData×ℚ :=
  let d:=Short.diskSub p.upper r
  Short.affinePayload bits (Short.den2 a h) (rationalDisk 1) (Short.diskSub d (rationalDisk 1))

def numPayload (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) : CoefficientData×ℚ :=
  Short.affinePayload bits (Short.den2 a h) (rationalDisk 1) (Short.diskSub p.upper (rationalDisk 1))

def denPayload (bits : ℕ) (a h : ℚ) : CoefficientData×ℚ :=
  (Short.den2 a h).payload bits 0

def linearPayload (bits : ℕ) (a h c0 c1 : ℚ) : CoefficientData×ℚ :=
  Short.affinePayload bits (Short.time a h) (rationalDisk c0) (rationalDisk c1)

def shortDenominatorFactors (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) : List (CoefficientData×ℚ) :=
  [Short.diskPayload bits (rationalDisk 2)]++p.poles.map (p.affineFactor bits a h)

def shortRadicandFactors (p : InfinityDiskInput) (bits : ℕ) (a h : ℚ) : List (CoefficientData×ℚ) :=
  [Short.diskPayload bits p.amplitude,(Short.tip2 a h).payload bits 0,p.affineFactor bits a h p.lower]++
    p.roots.map (p.affineFactor bits a h)
end InfinityDiskInput

def infinityShortSDFactors (bits : ℕ) (g : GeometryFormat) (lo hi : Fin g.unknownCount→ℚ)
    (a h : ℚ) : List (CoefficientData×ℚ)×List (CoefficientData×ℚ) :=
  let p:=infinityDiskInput g lo hi
  (p.shortDenominatorFactors bits a h,p.shortRadicandFactors bits a h)

namespace KernelCache

def fastInfinityKernelPayload (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (lo hi : Fin g.unknownCount→ℚ) (a h : ℚ) : CoefficientData×ℚ :=
  let p:=infinityDiskInput g lo hi
  homogeneousPayload cache (p.numPayload bits a h) (InfinityDiskInput.denPayload bits a h)

def fastInfinityKFactors (bits : ℕ) (cache : KernelCache) (g : GeometryFormat)
    (lo hi : Fin g.unknownCount→ℚ) (a h : ℚ) (level : Bool) : List (CoefficientData×ℚ) :=
  let p:=infinityDiskInput g lo hi
  let om:=InfinityDiskInput.linearPayload bits a h 1 (-1)
  [Short.diskPayload bits (rationalDisk 2),Short.diskPayload bits (rationalDisk 3),
    fastInfinityKernelPayload bits cache g lo hi a h]++
    (if level then [p.numPayload bits a h,om] else
      [om,om,om,InfinityDiskInput.linearPayload bits a h 1 2])

/-- Finite leaves reduce to the existing factory without any change. -/
def fastFactors (bits : ℕ) (cache : KernelCache) (g : GeometryFormat) (leaf : ValueLeaf g.unknownCount)
    (lo hi : Fin g.unknownCount→ℚ) (pc : PieceCertificate) : RowFactorTriple :=
  match leaf with
  | .reW q => factors bits cache g (.reW q) lo hi pc
  | .imW q => factors bits cache g (.imW q) lo hi pc
  | .V q => factors bits cache g (.V q) lo hi pc
  | .rePhaseInf | .imPhaseInf =>
    (fastInfinityKFactors bits cache g lo hi pc.a pc.h false,infinityShortSDFactors bits g lo hi pc.a pc.h)
  | .L =>
    (fastInfinityKFactors bits cache g lo hi pc.a pc.h true,infinityShortSDFactors bits g lo hi pc.a pc.h)
end KernelCache
end CatalanCore.Uniform.Decay.Machine.Direct
