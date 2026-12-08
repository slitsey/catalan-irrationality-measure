module
public import Mathlib.Data.Rat.Defs
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.Kernel

def absDiff (a b : Nat) : Nat := (a-b)+(b-a)
def mass (w half : Nat) : Nat → Nat → Nat
 | 0,x => absDiff x half
 | d+1,x => mass w half d (x % 2^(w*2^d)) + mass w half d (x >>> (w*2^d))
def offset (w d : Nat) : Nat := (2^(w*2^d)-1)/(2^w-1)*2^(w-1)
def spread (w0 w : Nat) : Nat → Nat → Nat
 | 0,x => x
 | d+1,x => spread w0 w d (x % 2^(w0*2^d)) + (spread w0 w d (x >>> (w0*2^d))) <<< (w*2^d)
def unpack (w0 w d x : Nat) : Int :=
  (spread w0 w d x : Int)-((2^(w*2^d)-1)/(2^w-1)*2^(w0-1) : Nat)
def cmul (x y : Int×Int) : Int×Int := (x.1*y.1-x.2*y.2,x.1*y.2+x.2*y.1)
def cadd (x y : Int×Int) : Int×Int := (x.1+y.1,x.2+y.2)
def cprod : List (Int×Int) → Int×Int
 | [] => (1,0)
 | x::xs => cmul x (cprod xs)
def rotate (x : Int×Int) (k : Nat) : Int×Int :=
  match k%4 with | 0 => x | 1 => (-x.2,x.1) | 2 => (-x.1,-x.2) | _ => (x.2,-x.1)
def pointRaw (w : Nat) : Nat → Nat → Nat → Int×Int
 | 0,re,im => ((re:Int)-(2^(w-1):Nat),(im:Int)-(2^(w-1):Nat))
 | d+1,re,im => cadd (pointRaw w d (re%2^(w*2^d)) (im%2^(w*2^d)))
    (rotate (pointRaw w d (re >>> (w*2^d)) (im >>> (w*2^d))) (2^d))

structure Poly where
 width : Nat
 depth : Nat
 bits : Nat
 pole : Nat
 count : Nat
 packed : Nat×Nat
 radius : ℚ

def Poly.load (p : Poly) (w : Nat) : Int×Int :=
  (unpack p.width w p.depth p.packed.1,unpack p.width w p.depth p.packed.2)
def Poly.integerMass (p : Poly) : Nat :=
  mass p.width (2^(p.width-1)) p.depth p.packed.1+
  mass p.width (2^(p.width-1)) p.depth p.packed.2
def Poly.mass (p : Poly) : ℚ := (p.integerMass:ℚ)/2^p.bits
def Poly.valid (p : Poly) : Bool :=
 let base := 2^p.width
 let half := 2^(p.width-1)
 let digit (x i : Nat) : Nat := (x >>> (p.width*i))%base
 let length := 2^p.depth
 let tail := ((2^(p.width*(length-p.count))-1)/(base-1))*half
 decide (0<p.width ∧ p.count=2*p.pole+1 ∧ p.count≤length ∧ 0≤p.radius ∧
   p.packed.1 >>> (p.width*p.count)=tail ∧ p.packed.2 >>> (p.width*p.count)=tail) &&
 (List.range p.count).all (fun i=>decide
   (digit p.packed.1 i=digit p.packed.1 (p.count-1-i) ∧ digit p.packed.2 i=digit p.packed.2 (p.count-1-i)))
def Poly.point (p : Poly) : ℚ×ℚ :=
  let z := rotate (pointRaw p.width p.depth p.packed.1 p.packed.2) ((4-p.pole%4)%4)
  ((z.1:ℚ)/2^p.bits,(z.2:ℚ)/2^p.bits)
def product : List ℚ → ℚ | [] => 1 | x::xs => x*product xs
def productNat : List Nat → Nat | [] => 1 | x::xs => x*productNat xs
def radiusProduct (ps : List Poly) : ℚ :=
  product (ps.map (fun p=>p.mass+p.radius))-product (ps.map Poly.mass)
def qmul (a b : ℚ×ℚ) : ℚ×ℚ := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
def qabs (a : ℚ) : ℚ := if 0≤a then a else -a
def qsize (a : ℚ×ℚ) : ℚ := qabs a.1+qabs a.2
structure Disk where
 centre : ℚ×ℚ
 radius : ℚ
def Disk.mul (a b : Disk) : Disk :=
  ⟨qmul a.centre b.centre,qsize b.centre*a.radius+qsize a.centre*b.radius+a.radius*b.radius⟩
def Poly.pointDisk (p : Poly) : Disk := ⟨p.point,p.radius⟩
def disksProduct : List Disk → Disk | [] => ⟨(1,0),0⟩ | d::ds => d.mul (disksProduct ds)
def principalDisk (argument : Disk) (guess : ℚ×ℚ) (precision : Nat) : Disk :=
  let square := qmul guess guess
  let error := argument.radius+qsize (argument.centre.1-square.1,argument.centre.2-square.2)
  ⟨guess,2*error/guess.1+1/(2^precision:ℚ)⟩
def rootCheck (argument root : Disk) : Bool :=
  let square := qmul root.centre root.centre
  decide (0≤argument.radius ∧ 0≤root.radius ∧ 0<root.centre.1 ∧
    argument.radius+qsize (argument.centre.1-square.1,argument.centre.2-square.2)≤root.centre.1*root.radius)

def signedMass (w d : Nat) (z : Int×Int) : Nat :=
  mass w (2^(w-1)) d (z.1+offset w d).toNat+
  mass w (2^(w-1)) d (z.2+offset w d).toNat

def weighted (w pole total precision : Nat) (hn : Int) (hd : Nat) :
    Nat → Nat → Int → Int → Int×Int
 | 0,_,_,_ => (0,0)
 | n+1,index,re,im =>
   let base : Int := 2^w
   let rr := (re+base/2)%base-base/2
   let ii := (im+base/2)%base-base/2
   let rest := weighted w pole total precision hn hd n (index+1) ((re-rr)/base) ((im-ii)/base)
   let k : Int := (index:Int)-(pole:Int)
   if k%2=0 then
     let den : Int := (2^(total-precision):Nat)*(hd: Int)*(1-k*k)
     (rr*hn/den+rest.1,ii*hn/den+rest.2)
   else rest

structure Piece where
 a : ℚ
 h : ℚ
 delta : ℚ
 positive : Bool
 imaginary : Bool
 v : Poly
 D : List Poly
 S : List Poly
 K : List Poly
 roots : List (ℚ×ℚ)
 residualWidth : Nat
 residualDepth : Nat
 integralWidth : Nat
 integralDepth : Nat
 precision : Nat
 target : ℚ×ℚ

def Piece.check (p : Piece) : Bool :=
 let residualFactors := p.v::p.v::p.D++p.D++p.S
 let vWide := p.v.load p.residualWidth
 let dWide := cprod (p.D.map (fun q=>q.load p.residualWidth))
 let residue := cprod (vWide::vWide::dWide::dWide::p.S.map (fun q=>q.load p.residualWidth))
 let total := (residualFactors.map Poly.bits).sum
 let pole := (residualFactors.map Poly.pole).sum
 let residual := (residue.1-(2^(total+p.residualWidth*pole):Nat),residue.2)
 let residualBound : ℚ := (signedMass p.residualWidth p.residualDepth residual:ℚ)/2^total+radiusProduct residualFactors
 let residualGuard := decide
   ((residualFactors.map (fun q=>q.count-1)).sum<2^p.residualDepth ∧
     productNat (residualFactors.map Poly.integerMass)+2^total<2^(p.residualWidth-2))
 let kvFactors := p.v::p.K
 let kv := cprod (kvFactors.map (fun q=>q.load p.integralWidth))
 let kvTotal := (kvFactors.map Poly.bits).sum
 let kvPole := (kvFactors.map Poly.pole).sum
 let kvRadius := radiusProduct kvFactors
 let kvMass : ℚ := (signedMass p.integralWidth p.integralDepth kv:ℚ)/2^kvTotal
 let kvGuard := decide
   ((kvFactors.map (fun q=>q.count-1)).sum<2^p.integralDepth ∧ p.precision≤kvTotal ∧
     productNat (kvFactors.map Poly.integerMass)<2^(p.integralWidth-2))
 let integral := weighted p.integralWidth kvPole kvTotal p.precision p.h.num p.h.den
   (2^p.integralDepth) 0 kv.1 kv.2
 let centre : ℚ := (if p.positive then 1 else -1 : ℚ)*
   ((if p.imaginary then integral.2 else integral.1 : Int):ℚ)/2^p.precision
 let error : ℚ := p.h*(kvRadius+(kvMass+kvRadius)*p.delta/(1-p.delta))+
   (2^p.integralDepth:ℚ)/2^p.precision
 let rootArguments := p.S.map Poly.pointDisk
 let roots := (rootArguments.zip p.roots).map (fun q=>principalDisk q.1 q.2 p.precision)
 let rootOK := (rootArguments.zip roots).all (fun q=>rootCheck q.1 q.2)
 let w := ((p.v.pointDisk).mul (disksProduct (p.D.map Poly.pointDisk))).mul (disksProduct roots)
 decide (0<p.h ∧ 0≤p.delta ∧ p.delta<1 ∧ residualBound≤p.delta ∧
   p.target.1≤centre-error ∧ centre+error≤p.target.2 ∧ p.roots.length=p.S.length) &&
   residualGuard && kvGuard && (p.v::p.D++p.S++p.K).all Poly.valid &&
   rootOK && decide (if p.positive then 0<w.centre.1-w.radius else w.centre.1+w.radius<0)

def partitionCheck : ℚ → List Piece → Bool
 | cursor,[] => decide (cursor=1)
 | cursor,p::ps => decide (p.a=cursor) && partitionCheck (cursor+p.h) ps
def checkIntegral (pieces : List Piece) (target : ℚ×ℚ) : Bool :=
 pieces.all Piece.check && partitionCheck 0 pieces &&
 decide (target.1≤(pieces.map (fun p=>p.target.1)).sum ∧ (pieces.map (fun p=>p.target.2)).sum≤target.2)

end CatalanCore.Uniform.Decay.Machine.Direct.Kernel
