module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.ArithmeticInterface
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.FiniteSound
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.KernelCache.PhysicalDegree
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.ShortPayloadValid
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
open SolveAux Lowner.Integrals Lowner.Numbers.Box Polynomial
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true

private theorem one_valid : one.valid=true := by decide +kernel
private theorem one_value (u : ℂ) : Packed.polyValue one u=1 := by
  norm_num [Packed.polyValue,Packed.kernelPolynomial,one,offsetDigits,Packed.scalarPolynomial,
    GaussianInt.toComplex_def']

theorem finiteKernel_encloses (H : HomogeneousArithmeticSound) {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (bits : ℕ) (cache : KernelCache) (B : BoxFormat D) (sourceLo sourceHi lo hi : Fin B.dimension→ℚ)
    (x : Fin B.dimension→ℝ) (a h : ℚ) (hsource : InBox sourceLo sourceHi x) (hx : InBox lo hi x)
    (hr : ∀e∈B.geometry.characteristicRows,e.eval x=0) (ha : B.algebraCheck lo hi=true)
    (hh : ∀p∈B.geometry.heads,0<p.2) (hc : cacheCheck cache B.geometry sourceLo sourceHi=true)
    (q : Scalar B.dimension) :
    Ball.Encloses a h (factorPayloadBall (composePayload cache (finitePathPayload bits B.geometry q lo hi a h)))
      (fun t=>((canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)).eval
        ((FiniteFactory.model B.geometry q x).path 4 t)) := by
  let K:=(canceledCritical (B.family.data x)).map (algebraMap ℝ ℂ)
  let cs:=List.ofFn (fun j:Fin (B.geometry.kernelDegree+1)=>K.coeff j.val)
  let z:=finitePathPayload bits B.geometry q lo hi a h
  let Z:=(FiniteFactory.model B.geometry q x).path 4
  have hcs:=cache.check_physical_at B sourceLo sourceHi lo hi x hsource hx hr ha hh hc
  have hzv:=finitePathPayload_valid bits B.geometry q lo hi a h
  have hzr : 0≤z.2 := add_nonneg (le_max_right _ _) (Short.error_nonneg _ _)
  have hzn:=KernelPoint.packedFactor_encloses z Z hzv hzr
    (finitePathPayload_encloses bits B.geometry q lo hi x hx a h)
  have hkdeg : K.natDegree≤B.geometry.kernelDegree := physicalKernel_degree B lo hi x hx hr ha hh
  have heval (w:ℂ) : ((cs.zipIdx).map (fun p=>p.1*w^p.2*(1:ℂ)^(cs.length-1-p.2))).sum=K.eval w :=
    compose_coefficient_list K B.geometry.kernelDegree hkdeg w
  apply payload_encloses
  intro t ht u hu he
  have hb:=H cache cs (packedFactor z) one hzv one_valid hcs.2 u (Z t) 1 hu (hzn t ht u hu he)
    (by rw [one_value]; norm_num [one])
  rw [heval] at hb
  exact hb

#print axioms finiteKernel_encloses
end CatalanCore.Uniform.Decay.Machine.Direct.KernelCache
