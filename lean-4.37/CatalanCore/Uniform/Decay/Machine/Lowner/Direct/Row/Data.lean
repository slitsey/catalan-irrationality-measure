module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Types
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Solution
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Rate
public import CatalanCore.Uniform.Content.Shape.Alt
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open Lowner Lowner.Numbers.Box
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign

/-- Structural design input, proved once by the shape constructor rather than
by row-specific analytic or numerical arguments. -/
structure DesignShape (D : ClassDRationalDesign) where
  extension : ℚ
  positive : 0 < extension
  blocks : D.blocks = CatalanCore.Uniform.Content.Shape.altGeom extension positive

/-- All inputs for one row. PeriodCertificate and IntegralCertificate are
producer-owned data types; their generic checkers/soundness are parameters of
the common theorem, never proof fields that a row must fill.
The format contains geometry and its structural shape identifications; the
program contains the trace and phase plans. -/
structure RowData (PeriodCertificate IntegralCertificate : Type) where
  design : ClassDRationalDesign
  shape : DesignShape design
  format : BoxFormat design
  program : BoxProgram format
  lo : Fin format.dimension → ℚ
  hi : Fin format.dimension → ℚ
  rho : ℚ
  loss : ℚ
  rate : ℚ
  intervals : Fin format.values.leaves.length → RatInterval
  period : PeriodCertificate
  integrals : Fin format.values.leaves.length → IntegralCertificate
  endpoint : EndpointCode design format.values.leaves format.values.J
  kernelCache : KernelCache := ⟨0,[]⟩

end CatalanCore.Uniform.Decay.Machine.Direct
