module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Packed.Readout
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Packed
def absDiff (a b : Nat) : Nat := (a-b)+(b-a)
def mass (w half : Nat) : Nat → Nat → Nat
 | 0, x => absDiff x half
 | d+1, x => mass w half d (x % 2^(w*2^d)) + mass w half d (x >>> (w*2^d))
def offset (w d : Nat) : Nat := (2^(w*2^d)-1)/(2^w-1)*2^(w-1)
def spread (w0 w : Nat) : Nat → Nat → Nat
 | 0, x => x
 | d+1, x => spread w0 w d (x % 2^(w0*2^d)) + (spread w0 w d (x >>> (w0*2^d))) <<< (w*2^d)
def unpack (w0 w d x : Nat) : Int := (spread w0 w d x : Int) - ((2^(w*2^d)-1)/(2^w-1)*2^(w0-1) : Nat)
def load (w0 w d : Nat) (x : Nat × Nat) : Int × Int := match x with | (a,b) => (unpack w0 w d a, unpack w0 w d b)
def cmul (x y : Int × Int) : Int × Int := match x, y with | (a,b),(c,d) => (a*c-b*d, a*d+b*c)
def cprod : List (Int × Int) → Int × Int
 | [] => (1,0)
 | x::l => cmul x (cprod l)
def done (w d k tot bound : Nat) : Int × Int → Bool
 | (r,i) => Nat.ble (mass w (2^(w-1)) d (r-2^(tot+w*k)+offset w d).toNat + mass w (2^(w-1)) d (i+offset w d).toNat) bound
def check (w d k tot bound : Nat) (w0 d0 : Nat) (v : Nat × Nat) (w1 d1 : Nat) (D S : List (Nat × Nat)) : Bool := done w d k tot bound ((fun v D => cprod (v::v::D::D::S.map (load w1 w d1))) (load w0 w d0 v) (cprod (D.map (load w1 w d1))))
end CatalanCore.Uniform.Decay.Machine.Direct.Packed
