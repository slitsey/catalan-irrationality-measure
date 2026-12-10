module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Roots
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Interval
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value
namespace NumericExpr

def sub {n : ℕ} (x y : NumericExpr n) : NumericExpr n := NumericExpr.add x (NumericExpr.neg y)
def sq {n : ℕ} (x : NumericExpr n) : NumericExpr n := NumericExpr.mul x x
def cube {n : ℕ} (x : NumericExpr n) : NumericExpr n := NumericExpr.mul x x.sq
end NumericExpr

/-- Only rational endpoints are row data. -/
structure CoordinateRanges where
  radLo : ℚ
  radHi : ℚ
  vLo : ℚ
  vHi : ℚ
  ALo : ℚ
  AHi : ℚ
  xiLo : ℚ
  xiHi : ℚ
  etaSqLo : ℚ
  etaSqHi : ℚ
  etaLo : ℚ
  etaHi : ℚ

namespace Expressions
open NumericExpr
abbrev E := NumericExpr 1
def s : E := .var 0
def P (p : Parameters) : E := NumericExpr.mul s.sq (NumericExpr.add s (NumericExpr.lit p.g))
def q (p : Parameters) : E := NumericExpr.mul (s.sub (NumericExpr.lit 1)) (s.sub (NumericExpr.lit p.e))
def n0 (p : Parameters) : E := NumericExpr.add (NumericExpr.neg s.sq.sq)
  (NumericExpr.add (NumericExpr.mul (NumericExpr.lit p.k) s.cube) (NumericExpr.add (NumericExpr.mul (NumericExpr.lit p.b) s.sq) (NumericExpr.mul (NumericExpr.lit p.d) s)))
def np (p : Parameters) : E := NumericExpr.add (NumericExpr.mul (NumericExpr.lit (-4)) s.cube)
  (NumericExpr.add (NumericExpr.mul (NumericExpr.lit (3*p.k)) s.sq) (NumericExpr.add (NumericExpr.mul (NumericExpr.lit (2*p.b)) s) (NumericExpr.lit p.d)))
def B (p : Parameters) : E := .add
  (NumericExpr.mul (NumericExpr.mul (NumericExpr.lit 2) (NumericExpr.add (NumericExpr.mul (NumericExpr.lit 3) s.sq) (NumericExpr.mul (NumericExpr.lit (2*p.g)) s))) (q p))
  (NumericExpr.mul (P p) ((NumericExpr.mul (NumericExpr.lit 2) s).sub (NumericExpr.lit (1+p.e))))
def v (p : Parameters) (r : CoordinateRanges) : E := .cut
  ((NumericExpr.neg (NumericExpr.mul (P p) (NumericExpr.sqrt (q p) r.radLo r.radHi))).sub (n0 p)) r.vLo r.vHi
def A (p : Parameters) (r : CoordinateRanges) : E := .cut
  ((NumericExpr.lit (p.b^2+2*p.k*p.d-p.g^2*p.e)).sub (NumericExpr.mul (NumericExpr.lit 2) (v p r))) r.ALo r.AHi
def third (p : Parameters) (r : CoordinateRanges) : E :=
  NumericExpr.mul (NumericExpr.lit 2) (NumericExpr.add (NumericExpr.mul (NumericExpr.lit p.k) (v p r)) (NumericExpr.lit (p.b*p.d)))
def second (p : Parameters) (r : CoordinateRanges) : E :=
  NumericExpr.add (NumericExpr.lit (p.d^2)) (NumericExpr.mul (NumericExpr.lit (2*p.b)) (v p r))
def xi (p : Parameters) (r : CoordinateRanges) : E := .cut
  (NumericExpr.mul (NumericExpr.neg (NumericExpr.add (third p r) (NumericExpr.mul (NumericExpr.mul (NumericExpr.lit 2) (A p r)) s)))
    (NumericExpr.inv (NumericExpr.mul (NumericExpr.lit 2) (A p r)))) r.xiLo r.xiHi
def etaSq (p : Parameters) (r : CoordinateRanges) : E := .cut
  ((NumericExpr.mul (NumericExpr.add (second p r) (NumericExpr.add (NumericExpr.mul (NumericExpr.mul (NumericExpr.lit 2) (third p r)) s)
    (NumericExpr.mul (NumericExpr.mul (NumericExpr.lit 3) (A p r)) s.sq))) (NumericExpr.inv (A p r))).sub (xi p r).sq)
  r.etaSqLo r.etaSqHi
def eta (p : Parameters) (r : CoordinateRanges) : E := NumericExpr.sqrt (etaSq p r) r.etaLo r.etaHi

 theorem evals (p : Parameters) (r : CoordinateRanges) (t : ℝ) :
    (q p).eval (fun _ => t) = p.q t ∧
    (np p).eval (fun _ => t) = p.np t ∧
    (B p).eval (fun _ => t) = p.B t ∧
    (v p r).eval (fun _ => t) = p.constant t ∧
    (A p r).eval (fun _ => t) = p.leading (p.constant t) ∧
    (xi p r).eval (fun _ => t) = p.xi t (p.constant t) ∧
    (etaSq p r).eval (fun _ => t) = p.etaSq t (p.constant t) ∧
    (eta p r).eval (fun _ => t) = Real.sqrt (p.etaSq t (p.constant t)) := by
  simp [q,np,B,P,n0,v,A,third,second,xi,etaSq,eta,s,
    NumericExpr.eval,NumericExpr.sub,NumericExpr.sq,NumericExpr.cube,
    Parameters.q,Parameters.np,Parameters.B,Parameters.P,Parameters.constant,
    Parameters.n0,Parameters.leading,Parameters.third,Parameters.second,
    Parameters.xi,Parameters.etaSq,pow_succ,div_eq_mul_inv]
  <;> (repeat' constructor <;> ring_nf <;> simp)
end Expressions

def rootBall {p : Parameters} (b : RootBracket p) : Ball := sqrtBall b.lo b.hi

structure CoordinateCertificate (p : Parameters) (b : RootBracket p) (r : CoordinateRanges) : Prop where
  s_pos : 0 < b.lo
  s_lt : b.hi < 1
  np_valid : (Expressions.np p).Valid (fun _ => rootBall b)
  B_valid : (Expressions.B p).Valid (fun _ => rootBall b)
  v_valid : (Expressions.v p r).Valid (fun _ => rootBall b)
  A_valid : (Expressions.A p r).Valid (fun _ => rootBall b)
  xi_valid : (Expressions.xi p r).Valid (fun _ => rootBall b)
  etaSq_valid : (Expressions.etaSq p r).Valid (fun _ => rootBall b)
  eta_valid : (Expressions.eta p r).Valid (fun _ => rootBall b)
  np_pos : 0 < ((Expressions.np p).enclose (fun _ => rootBall b)).c-
    ((Expressions.np p).enclose (fun _ => rootBall b)).r
  B_neg : ((Expressions.B p).enclose (fun _ => rootBall b)).c+
    ((Expressions.B p).enclose (fun _ => rootBall b)).r < 0
  A_pos : 0 < r.ALo
  etaSq_pos : 0 < r.etaSqLo

 theorem certified_shape (p : Parameters) (b : RootBracket p) (r : CoordinateRanges)
    (h : CoordinateCertificate p b r) : ∃ t : ℝ,
    t ∈ Set.Icc (b.lo:ℝ) b.hi ∧ Shape p (coordinates p t) := by
  obtain ⟨t,ht,hzero⟩ := root_exists p b
  have hball : ∀ i : Fin 1, (rootBall b).Holds ((fun _ => t) i) := by
    intro i
    unfold rootBall sqrtBall Ball.Holds
    push_cast
    apply abs_le.mpr
    constructor <;> linarith [ht.1,ht.2]
  have ev := Expressions.evals p r t
  have hnp := NumericExpr.sound hball (Expressions.np p) h.np_valid
  have hBB := NumericExpr.sound hball (Expressions.B p) h.B_valid
  have hAA := NumericExpr.sound hball (Expressions.A p r) h.A_valid
  have hee := NumericExpr.sound hball (Expressions.etaSq p r) h.etaSq_valid
  rw [ev.2.1] at hnp
  rw [ev.2.2.1] at hBB
  rw [ev.2.2.2.2.1] at hAA
  rw [ev.2.2.2.2.2.2.1] at hee
  have hslo : (0:ℝ) < b.lo := by exact_mod_cast h.s_pos
  have hshi : (b.hi:ℝ) < 1 := by exact_mod_cast h.s_lt
  have hnn : 0 < p.np t := by
    have hl := (ball_bounds hnp).1
    have hh : (0:ℝ) < (((Expressions.np p).enclose (fun _ => rootBall b)).c:ℝ)-
      ((Expressions.np p).enclose (fun _ => rootBall b)).r := by exact_mod_cast h.np_pos
    linarith
  have hbp : p.B t < 0 := by
    have hu := (ball_bounds hBB).2
    have hh : (((Expressions.B p).enclose (fun _ => rootBall b)).c:ℝ)+
      ((Expressions.B p).enclose (fun _ => rootBall b)).r < 0 := by exact_mod_cast h.B_neg
    linarith
  have hap : 0 < p.leading (p.constant t) := by
    have hl := (centered_bounds hAA).1
    have hh : (0:ℝ) < r.ALo := by exact_mod_cast h.A_pos
    linarith
  have hep : 0 < p.etaSq t (p.constant t) := by
    have hl := (centered_bounds hee).1
    have hh : (0:ℝ) < r.etaSqLo := by exact_mod_cast h.etaSq_pos
    linarith
  refine ⟨t,ht,shape_of_tangent p t (by linarith [ht.1]) (by linarith [ht.2]) hzero ?_ hnn hbp hap hep⟩
  unfold Parameters.q
  apply mul_nonneg_of_nonpos_of_nonpos (by linarith [ht.2])
  have he : (1:ℝ) < p.e := by
    have hp : (0:ℝ) < p.c := by exact_mod_cast p.c_pos
    dsimp [Parameters.e]
    push_cast
    linarith
  linarith [ht.2]
#print axioms certified_shape
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple






