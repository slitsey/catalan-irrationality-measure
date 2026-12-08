module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortDisks
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.FiniteFactorySound
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Enclosures.Sheet

structure FiniteDiskInput where
  amplitude : Disk
  upper : Disk
  lower : Disk
  endpoint : Disk
  roots : List Disk
  poles : List Disk
namespace FiniteDiskInput
structure Encloses (p : FiniteDiskInput) (g : FiniteFactors) : Prop where
  amplitude : p.amplitude.Contains (g.A : ℂ)
  upper : p.upper.Contains (upperTip g.ξ g.η)
  lower : p.lower.Contains (lowerTip g.ξ g.η)
  endpoint : p.endpoint.Contains (g.q : ℂ)
  roots : List.Forall₂ (fun d (r : ℝ) => d.Contains (r : ℂ)) p.roots g.roots
  poles : List.Forall₂ (fun d (r : ℝ) => d.Contains (r : ℂ)) p.poles g.poles

def direction (p : FiniteDiskInput) : Disk := Short.diskSub p.endpoint p.upper
theorem Encloses.direction {p : FiniteDiskInput} {g : FiniteFactors} (hp : p.Encloses g) :
    p.direction.Contains ((g.q : ℂ)-upperTip g.ξ g.η) := Short.diskSub_contains _ _ _ _ hp.endpoint hp.upper
end FiniteDiskInput

def rationalDisk (q : ℚ) : Disk := ⟨(q,0),0⟩
theorem rationalDisk_contains (q : ℚ) : (rationalDisk q).Contains (q : ℂ) := by
  simp [rationalDisk,Disk.Contains,Coefficients.normalizer]

def finiteDiskInput (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) : FiniteDiskInput :=
  let xi := Short.scalarDisk (.param geometry.xiIndex) lo hi
  let eta := Short.scalarDisk (.param geometry.etaIndex) lo hi
  { amplitude := Short.scalarDisk geometry.A.re lo hi
    upper := Short.diskAdd xi (Short.diskI eta)
    lower := Short.diskSub xi (Short.diskI eta)
    endpoint := Short.scalarDisk point lo hi
    roots := (FiniteFactory.roots geometry point).map (fun j => Short.scalarDisk (.param j) lo hi)
    poles := (FiniteFactory.poles geometry point).map rationalDisk }

theorem finiteDiskInput_encloses (geometry : GeometryFormat) (point : Scalar geometry.unknownCount)
    (lo hi : Fin geometry.unknownCount → ℚ) (x : Fin geometry.unknownCount → ℝ) (hx : InBox lo hi x) :
    (finiteDiskInput geometry point lo hi).Encloses (FiniteFactory.model geometry point x) := by
  have hs (e : Scalar geometry.unknownCount) := Short.scalarDisk_contains e lo hi hx
  constructor
  · exact hs geometry.A.re
  · exact Short.diskAdd_contains _ _ _ _ (hs (.param geometry.xiIndex))
      (Short.diskI_contains _ _ (hs (.param geometry.etaIndex)))
  · exact Short.diskSub_contains _ _ _ _ (hs (.param geometry.xiIndex))
      (Short.diskI_contains _ _ (hs (.param geometry.etaIndex)))
  · exact hs point
  · have hm (js : List (Fin geometry.unknownCount)) :
        List.Forall₂ (fun d (r : ℝ) => d.Contains (r : ℂ))
          (js.map (fun j => Short.scalarDisk (.param j) lo hi)) (js.map x) := by
      induction js with
      | nil => exact .nil
      | cons j js ih => exact .cons (hs (.param j)) ih
    exact hm (FiniteFactory.roots geometry point)
  · have hm (qs : List ℚ) :
        List.Forall₂ (fun d (r : ℝ) => d.Contains (r : ℂ))
          (qs.map rationalDisk) (qs.map (fun q : ℚ => (q : ℝ))) := by
      induction qs with
      | nil => exact .nil
      | cons q qs ih => exact .cons (by simpa only [Complex.ofReal_ratCast] using rationalDisk_contains q) ih
    exact hm (FiniteFactory.poles geometry point)

#print axioms finiteDiskInput_encloses
end CatalanCore.Uniform.Decay.Machine.Direct
