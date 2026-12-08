module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityShortData
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.InfinityArgumentsFactory
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct
open SolveAux Lowner.Integrals Lowner.Numbers.Box Lowner.Numbers.Enclosures.Sheet
set_option backward.isDefEq.respectTransparency false
set_option backward.dsimp.instances true
namespace InfinityDiskInput
structure Encloses (p : InfinityDiskInput) (g : InfinityFactors) : Prop where
  upper : p.upper.Contains (upperTip g.ξ g.η)
  lower : p.lower.Contains (lowerTip g.ξ g.η)
  amplitude : p.amplitude.Contains (g.A:ℂ)
  roots : List.Forall₂ (fun d (r:ℝ)=>d.Contains (r:ℂ)) p.roots g.roots
  poles : List.Forall₂ (fun d (r:ℝ)=>d.Contains (r:ℂ)) p.poles g.poles

private theorem den_encloses (bits : ℕ) (a h : ℚ) (c0 c1 : Disk) (z0 z1 : ℂ)
    (h0 : c0.Contains z0) (h1 : c1.Contains z1) :
    Ball.Encloses a h (factorPayloadBall (Short.affinePayload bits (Short.den2 a h) c0 c1))
      (fun t=>z0+z1*(InfinityFactors.compactDen 2 t:ℂ)) :=
  Short.affinePayload_encloses bits (Short.den2 a h) c0 c1 z0 z1 _ h0 h1
    (by simp [Short.den2,Short.Polynomial.affine,Short.affineCoefficients,Short.beta2])
    (fun t ht u hu he=>Short.den2_eval a h t u (by intro hz; simpa [hz] using hu) he)

theorem Encloses.affineFactor {p : InfinityDiskInput} {g : InfinityFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) (d : Disk) (r : ℂ) (hr : d.Contains r) :
    Ball.Encloses a h (factorPayloadBall (p.affineFactor bits a h d)) (g.factor 2 r) := by
  have hd := Short.diskSub_contains p.upper d _ _ hp.upper hr
  have hc := Short.diskSub_contains (Short.diskSub p.upper d) (rationalDisk 1) _ 1 hd (by simpa using rationalDisk_contains 1)
  apply Arithmetic.encloses_congr (den_encloses bits a h _ _ _ _ (rationalDisk_contains 1) hc)
  intro t
  simp only [InfinityFactors.factor,InfinityFactors.compactNum,InfinityFactors.compactDen]
  push_cast
  ring

theorem Encloses.numPayload {p : InfinityDiskInput} {g : InfinityFactors} (hp : p.Encloses g)
    (bits : ℕ) (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall (p.numPayload bits a h)) (g.compactNum 2) := by
  have hc := Short.diskSub_contains p.upper (rationalDisk 1) _ 1 hp.upper (by simpa using rationalDisk_contains 1)
  apply Arithmetic.encloses_congr (den_encloses bits a h _ _ _ _ (rationalDisk_contains 1) hc)
  intro t
  simp only [InfinityFactors.compactNum,InfinityFactors.compactDen]
  push_cast
  ring

theorem denPayload_encloses (bits : ℕ) (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall (denPayload bits a h)) (fun t=>(InfinityFactors.compactDen 2 t:ℂ)) := by
  apply Short.Polynomial.payload_encloses
  intro t ht u hu he
  rw [Short.den2_eval a h t u (by intro hz; simpa [hz] using hu) he]
  simp only [InfinityFactors.compactDen,sub_self,norm_zero,Rat.cast_zero,le_refl]

theorem linearPayload_encloses (bits : ℕ) (a h c0 c1 : ℚ) :
    Ball.Encloses a h (factorPayloadBall (linearPayload bits a h c0 c1)) (fun t=>(c0:ℂ)+(c1:ℂ)*(t:ℂ)) :=
  Short.affinePayload_encloses bits (Short.time a h) _ _ _ _ _ (rationalDisk_contains c0) (rationalDisk_contains c1)
    (by simp [Short.time]) (fun t ht u hu he=>Short.time_eval a h t u (by intro hz; simpa [hz] using hu) he)

theorem tipPayload_encloses (bits : ℕ) (a h : ℚ) :
    Ball.Encloses a h (factorPayloadBall ((Short.tip2 a h).payload bits 0)) (fun t=>(betaTipFactor 2 t:ℂ)) := by
  apply Short.Polynomial.payload_encloses
  intro t ht u hu he
  rw [Short.tip2_eval a h t u (by intro hz; simpa [hz] using hu) he]
  simp
end InfinityDiskInput

theorem infinityDiskInput_encloses {D : CatalanCore.Uniform.Decay.Class.ClassDRationalDesign}
    (B : BoxFormat D) (lo hi : Fin B.dimension→ℚ) (x : Fin B.dimension→ℝ) (hx : InBox lo hi x) :
    (infinityDiskInput B.geometry lo hi).Encloses
      {InfinityFactors.fromData (B.family.data x) with
        poles:=(B.geometry.simpleHeads++[1,B.geometry.e]).map (fun q:ℚ=>(q:ℝ))} := by
  have hs (s : Scalar B.dimension) := Short.scalarDisk_contains s lo hi hx
  have hxi := hs (.param B.geometry.xiIndex)
  have heta := hs (.param B.geometry.etaIndex)
  constructor
  · simpa only [infinityDiskInput,InfinityFactors.fromData,upperTip,lowerTip,Scalar.eval,Expr.value,B.agreement.xi_value,B.agreement.eta_value] using
      Short.diskAdd_contains _ _ _ _ hxi (Short.diskI_contains _ _ heta)
  · simpa only [infinityDiskInput,InfinityFactors.fromData,upperTip,lowerTip,Scalar.eval,Expr.value,B.agreement.xi_value,B.agreement.eta_value] using
      Short.diskSub_contains _ _ _ _ hxi (Short.diskI_contains _ _ heta)
  · simpa only [infinityDiskInput,InfinityFactors.fromData,B.agreement.leading_value] using hs B.geometry.A.re
  · have hm (js : List (Fin B.dimension)) :
        List.Forall₂ (fun d (r:ℝ)=>d.Contains (r:ℂ))
          (js.map (fun j=>Short.scalarDisk (.param j) lo hi)) (js.map x) := by
      induction js with
      | nil => exact .nil
      | cons j js ih => exact .cons (hs (.param j)) ih
    change List.Forall₂ _ _ (B.family.data x).roots
    rw [B.agreement.roots_value]
    exact hm _
  · have hm (qs : List ℚ) : List.Forall₂ (fun d (r:ℝ)=>d.Contains (r:ℂ))
        (qs.map rationalDisk) (qs.map (fun q:ℚ=>(q:ℝ))) := by
      induction qs with
      | nil => exact .nil
      | cons q qs ih => exact .cons (by simpa only [Complex.ofReal_ratCast] using rationalDisk_contains q) ih
    exact hm _

#print axioms infinityDiskInput_encloses
#print axioms InfinityDiskInput.Encloses.numPayload
end CatalanCore.Uniform.Decay.Machine.Direct


