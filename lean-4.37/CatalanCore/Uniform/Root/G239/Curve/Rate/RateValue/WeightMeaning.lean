module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.UnitArithmetic
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.PhysicalWeight
public import CatalanCore.Uniform.Root.G239.Curve.Loop.RepresentationHorner

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

 theorem polyOperations_pow (bases : Powers) (width : ℕ) (p : Poly) (n : ℕ) :
    (polyOperations bases width).pow p n=p.pow n := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Operations.pow,Poly.pow,ih]; rfl

 theorem integralWeight_realizes {bases : Powers} {width : ℕ} {h : Poly} {f : ℂ → ℂ}
    (hh : Realizes bases width h f) (ha : 0<bases.a) (hb : 0<bases.b)
    (hc : 0<bases.c) (hd : 0<bases.d) (ha2 : bases.a=2) (p : ℕ) :
    Realizes bases width (Arithmetic.integralWeight bases width h p)
      (fun z => -Complex.I*(p:ℂ)*f z*
        (((z+z⁻¹)/4+1/2)^(p-1)*(1-((z+z⁻¹)/4+1/2))^(p-1))) := by
  have hhf : Realizes bases width (Poly.constant (1,0) ⟨1,0,0,0⟩)
      (fun _ : ℂ => (1/2:ℂ)) := by
    simpa [Powers.value,ha2,GaussianInt.toComplex_def'] using
      realizes_constant bases width (1,0) ⟨1,0,0,0⟩
  have hS := (realizes_halfCoordinate bases width ha2).add ha hb hc hd hhf
  have hT := (realizes_one bases width).add ha hb hc hd hS.neg
  have hC : Realizes bases width (Poly.constant (0,-(p:ℤ)) ⟨0,0,0,0⟩)
      (fun _ : ℂ => -Complex.I*(p:ℂ)) := by
    simpa [Powers.value,GaussianInt.toComplex_def',mul_comm] using
      realizes_constant bases width (0,-(p:ℤ)) ⟨0,0,0,0⟩
  have hW := (hC.mul hh).mul ((hS.pow (p-1)).mul (hT.pow (p-1)))
  convert hW using 1
  dsimp only [Arithmetic.integralWeight]
  rw [polyOperations_pow,polyOperations_pow]
  rfl

#print axioms integralWeight_realizes
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
