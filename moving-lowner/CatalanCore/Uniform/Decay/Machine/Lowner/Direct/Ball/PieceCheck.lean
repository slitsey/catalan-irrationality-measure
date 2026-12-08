module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Ball.Backend
public import CatalanCore.Uniform.Decay.Machine.Lowner.Direct.Packed.Bounds
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Direct.PieceProof

def residualFactors (p : Kernel.Piece) := p.v::p.v::p.D++p.D++p.S
def kvFactors (p : Kernel.Piece) := p.v::p.K
def kvTotal (p : Kernel.Piece) := ((kvFactors p).map Kernel.Poly.bits).sum
def kvPole (p : Kernel.Piece) := ((kvFactors p).map Kernel.Poly.pole).sum
def kvPacked (p : Kernel.Piece) := Kernel.cprod ((kvFactors p).map (fun q=>q.load p.integralWidth))
def kvMass (p : Kernel.Piece) : ℚ := (Kernel.signedMass p.integralWidth p.integralDepth (kvPacked p):ℚ)/2^(kvTotal p)
def kvRadius (p : Kernel.Piece) := Kernel.radiusProduct (kvFactors p)
def rounded (p : Kernel.Piece) := Kernel.weighted p.integralWidth (kvPole p) (kvTotal p) p.precision p.h.num p.h.den
  (2^p.integralDepth) 0 (kvPacked p).1 (kvPacked p).2
def sigma (p : Kernel.Piece) : ℚ := if p.positive then 1 else -1
def centre (p : Kernel.Piece) : ℚ := sigma p*((if p.imaginary then (rounded p).2 else (rounded p).1:ℤ):ℚ)/2^p.precision
def error (p : Kernel.Piece) : ℚ := p.h*(kvRadius p+(kvMass p+kvRadius p)*p.delta/(1-p.delta))+(2^p.integralDepth:ℚ)/2^p.precision

private theorem cmul_assoc (x y z : ℤ×ℤ) : Kernel.cmul (Kernel.cmul x y) z=Kernel.cmul x (Kernel.cmul y z) := by
  rcases x with ⟨a,b⟩; rcases y with ⟨c,d⟩; rcases z with ⟨e,f⟩
  apply Prod.ext <;> simp only [Kernel.cmul] <;> ring
private theorem cmul_one (x : ℤ×ℤ) : Kernel.cmul (1,0) x=x := by
  rcases x with ⟨a,b⟩; simp [Kernel.cmul]
theorem cprod_append (xs ys : List (ℤ×ℤ)) : Kernel.cprod (xs++ys)=Kernel.cmul (Kernel.cprod xs) (Kernel.cprod ys) := by
  induction xs with
  | nil => simp only [List.nil_append,Kernel.cprod,cmul_one]
  | cons x xs ih => simp only [List.cons_append,Kernel.cprod,ih,cmul_assoc]

theorem grouped_residual (p : Kernel.Piece) :
    Kernel.cprod (p.v.load p.residualWidth::p.v.load p.residualWidth::
      Kernel.cprod (p.D.map (fun q=>q.load p.residualWidth))::
      Kernel.cprod (p.D.map (fun q=>q.load p.residualWidth))::p.S.map (fun q=>q.load p.residualWidth))=
    Kernel.cprod ((residualFactors p).map (fun q=>q.load p.residualWidth)) := by
  simp only [residualFactors,List.map_cons,List.map_append,Kernel.cprod,cprod_append,cmul_assoc]

structure Checked (p : Kernel.Piece) : Prop where
  positive_h : 0<p.h
  delta_nonneg : 0≤p.delta
  delta_lt : p.delta<1
  residual : (Kernel.signedMass p.residualWidth p.residualDepth (Packed.packedResidual (residualFactors p) p.residualWidth):ℚ)/
    2^(((residualFactors p).map Kernel.Poly.bits).sum)+Kernel.radiusProduct (residualFactors p)≤p.delta
  target_lo : p.target.1≤centre p-error p
  target_hi : centre p+error p≤p.target.2
  residual_degree : ((residualFactors p).map (fun q=>q.count-1)).sum<2^p.residualDepth
  residual_cap : Kernel.productNat ((residualFactors p).map Kernel.Poly.integerMass)+2^(((residualFactors p).map Kernel.Poly.bits).sum)<2^(p.residualWidth-2)
  kv_degree : ((kvFactors p).map (fun q=>q.count-1)).sum<2^p.integralDepth
  precision_le : p.precision≤kvTotal p
  kv_cap : Kernel.productNat ((kvFactors p).map Kernel.Poly.integerMass)<2^(p.integralWidth-2)
  valid : (p.v::p.D++p.S++p.K).all Kernel.Poly.valid=true

theorem checked (p : Kernel.Piece) (hc : p.check=true) : Checked p := by
  simp only [Kernel.Piece.check,Bool.and_eq_true,decide_eq_true_eq] at hc
  have hg := grouped_residual p
  simp only [Checked,residualFactors,kvFactors,kvTotal,kvPole,kvPacked,kvMass,kvRadius,rounded,sigma,centre,error,
    Packed.packedResidual] at *
  rw [hg] at hc
  constructor <;> tauto

theorem Checked.residual_valid {p : Kernel.Piece} (h : Checked p) : (residualFactors p).all Kernel.Poly.valid=true := by
  have hv := h.valid
  simp only [residualFactors,List.all_cons,List.all_append,Bool.and_eq_true] at *
  tauto
theorem Checked.kv_valid {p : Kernel.Piece} (h : Checked p) : (kvFactors p).all Kernel.Poly.valid=true := by
  have hv := h.valid
  simp only [kvFactors,List.all_cons,List.all_append,Bool.and_eq_true] at *
  tauto
#print axioms checked
end CatalanCore.Uniform.Decay.Machine.Direct.PieceProof
