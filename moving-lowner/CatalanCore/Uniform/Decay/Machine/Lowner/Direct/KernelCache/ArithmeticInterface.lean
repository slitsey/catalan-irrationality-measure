module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Data
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Runtime
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.Payload
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open Lowner.Numbers.Enclosures.Sheet

/-- One universal arithmetic theorem, with no row, geometry or analytic premise. -/
def HomogeneousArithmeticSound : Prop :=
  ∀(cache : KernelCache) (cs : List ℂ) (z d : Kernel.Poly),
    z.valid=true → d.valid=true → List.Forall₂ Disk.Contains cache.disks cs →
    ∀(u Z D : ℂ),‖u‖=1 →
      ‖Z-Packed.polyValue z u‖≤(z.radius:ℝ) →
      ‖D-Packed.polyValue d u‖≤(d.radius:ℝ) →
      ‖((cs.zipIdx).map (fun p => p.1*Z^p.2*D^(cs.length-1-p.2))).sum-
        Packed.polyValue (cache.homogeneous z d) u‖≤(cache.radius z d:ℝ)

end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
