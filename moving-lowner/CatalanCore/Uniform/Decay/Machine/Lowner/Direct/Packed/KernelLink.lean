module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Done
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Load
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.PackedV
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
open Fast.Packing Polynomial
 theorem mass_kernel (w q d x : ℕ) : mass w q d x=Kernel.mass w q d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [mass,Kernel.mass,ih]
 theorem spread_kernel (w0 w d x : ℕ) : spread w0 w d x=Kernel.spread w0 w d x := by
  induction d generalizing x with
  | zero => rfl
  | succ d ih => simp only [spread,Kernel.spread,ih]
 theorem offset_kernel (w d : ℕ) : offset w d=Kernel.offset w d := rfl
 theorem unpack_kernel (w0 w d x : ℕ) : unpack w0 w d x=Kernel.unpack w0 w d x := by
  simp only [unpack,Kernel.unpack,spread_kernel]
 theorem cmul_kernel (x y : ℤ×ℤ) : cmul x y=Kernel.cmul x y := by rcases x;rcases y;rfl
 theorem cprod_kernel (xs : List (ℤ×ℤ)) : cprod xs=Kernel.cprod xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [cprod,Kernel.cprod,ih,cmul_kernel]
 theorem load_kernel (w0 w d : ℕ) (z : ℕ×ℕ) :
    load w0 w d z=(Kernel.unpack w0 w d z.1,Kernel.unpack w0 w d z.2) := by
  rcases z with ⟨x,y⟩
  simp only [load,unpack_kernel]
 theorem kernel_mass_polynomial (w d : ℕ) (hw : 0<w) (P : Polynomial GaussianInt)
    (hdeg : P.natDegree<2^d) (hcap : polynomialMass P<2^(w-1)) :
    Kernel.signedMass w d (encode w P)=polynomialMass P := by
  simpa only [Kernel.signedMass,encode,←mass_kernel,←offset_kernel] using mass_polynomial w d hw P hdeg hcap
 theorem kernel_load_encode (p : Kernel.Poly) (w : ℕ) (hw : 0<w)
    (hx : p.packed.1<2^(p.width*2^p.depth)) (hy : p.packed.2<2^(p.width*2^p.depth)) :
    p.load w=encode w (loadPolynomial p.width p.depth p.packed) := by
  change (Kernel.unpack p.width w p.depth p.packed.1,Kernel.unpack p.width w p.depth p.packed.2)=_
  rw [←load_kernel]
  exact load_encode p.width w p.depth p.packed hw hx hy
 theorem loadMass_kernel (p : Kernel.Poly) : loadMass p.width p.depth p.packed=p.integerMass := by
  simp only [loadMass,Kernel.Poly.integerMass,mass_kernel]
#print axioms kernel_mass_polynomial
#print axioms kernel_load_encode
#print axioms loadMass_kernel
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
