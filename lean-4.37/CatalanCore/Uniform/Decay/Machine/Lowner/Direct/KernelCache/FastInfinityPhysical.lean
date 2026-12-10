module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.InfinityPhysical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortData
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

theorem fastInfinityKernel_physical_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (lo hi : Fin B.dimension → ℚ)
    (x : Fin B.dimension → ℝ) (a h : ℚ) (hx : InBox lo hi x)
    (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0)
    (ha : B.algebraCheck lo hi=true) (hh : ∀p∈B.geometry.heads,0<p.2)
    (hk : let K := (canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)
      let g := InfinityFactors.fromData (B.family.data x)
      let cs := List.ofFn (fun j : Fin (B.geometry.kernelDegree+1) => K.coeff j.val)
      Ball.Encloses a h (factorPayloadBall (fastInfinityKernelPayload bits cache B.geometry lo hi a h))
        (fun s => ((cs.zipIdx).map (fun p => p.1*((g.compactNumPolynomial 2).eval (s:ℂ))^p.2*
          ((InfinityFactors.compactDenPolynomial 2).eval (s:ℂ))^(cs.length-1-p.2))).sum)) :
    Ball.Encloses a h (factorPayloadBall (fastInfinityKernelPayload bits cache B.geometry lo hi a h))
      (fun s => ((InfinityFactors.fromData (B.family.data x)).homogeneousNumerator 2
        (InfinityFactors.numeratorOrder (B.family.data x))
        ((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ))).eval (s : ℂ)) := by
  have ho := kernel_order B.agreement x (B.algebra lo hi x hx hr ha).admissible hh
  apply Arithmetic.encloses_congr hk
  intro s
  rw [homogeneous_coefficient_list]
  simp only [InfinityFactors.homogeneousNumerator,ho]

#print axioms fastInfinityKernel_physical_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
