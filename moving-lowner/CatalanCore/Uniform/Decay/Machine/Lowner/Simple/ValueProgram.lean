module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Numbers
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Analytic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Normalized
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple

namespace ValueExpr
instance {n : ℕ} : Add (ValueExpr n) := ⟨.add⟩
instance {n : ℕ} : Neg (ValueExpr n) := ⟨.neg⟩
instance {n : ℕ} : Mul (ValueExpr n) := ⟨.mul⟩
def lit {n : ℕ} (q : ℚ) : ValueExpr n := .algebraic (.lit q)
def sub {n : ℕ} (a b : ValueExpr n) : ValueExpr n := a + -b
end ValueExpr

structure EndpointLogs where
  lo : ℚ
  hi : ℚ
  lower : LogBound lo
  upper : LogBound hi

structure ValueData where
  left : ℚ
  right : ℚ
  radicals : Fin 7 → ℚ × ℚ
  wBoxes : Fin 7 → ℚ × ℚ
  wLogs : Fin 7 → EndpointLogs
  ratioLogs : Fin 7 → Fin 4 → EndpointLogs

namespace ValueProgram
abbrev NE := NumericExpr 3
abbrev VE := ValueExpr 3
open ValueExpr

def head (p : Parameters) (i : Fin 4) : ℚ := ![-p.g,0,1,p.e] i
def weight (i : Fin 4) : ℚ := ![-1,-2,1/2,1/2] i
def chargeSite (i : Fin 4) : Fin 7 := ⟨i.val,by omega⟩
def siteQ (p : Parameters) (d : ValueData) (i : Fin 7) : ℚ :=
  match i.val with
  | 0 => -p.g
  | 1 => 0
  | 2 => 1
  | 3 => p.e
  | 5 => d.left
  | 6 => d.right
  | _ => 0

def site (p : Parameters) (d : ValueData) (i : Fin 7) : NE :=
  if i.val=4 then .var 2 else .lit (siteQ p d i)
noncomputable def point (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) : ℝ :=
  if i.val=4 then v.s else siteQ p d i
noncomputable def inputs (v : Coordinates) : Fin 3 → ℝ := ![v.xi,v.eta,v.s]
def xi : NE := .var 0
def eta : NE := .var 1

def R (p : Parameters) (d : ValueData) (i : Fin 7) : NE :=
  .sqrt (.add ((site p d i).sub xi).sq eta.sq) (d.radicals i).1 (d.radicals i).2

def w (p : Parameters) (d : ValueData) (i : Fin 7) : NE :=
  .cut (.mul (.add ((site p d i).sub xi) (R p d i)) (.inv eta)) (d.wBoxes i).1 (d.wBoxes i).2

def ratio (p : Parameters) (d : ValueData) (i : Fin 7) (j : Fin 4) : NE :=
  .abs (.mul ((w p d i).sub (w p d (chargeSite j)))
    (.inv (.add (w p d i) (.inv (w p d (chargeSite j))))))

def logw (p : Parameters) (d : ValueData) (i : Fin 7) : VE :=
  .log (w p d i) (d.wLogs i).lo (d.wLogs i).hi (d.wLogs i).lower (d.wLogs i).upper

def ell (p : Parameters) (d : ValueData) (i : Fin 7) (j : Fin 4) : VE :=
  .log (ratio p d i j) (d.ratioLogs i j).lo (d.ratioLogs i j).hi
    (d.ratioLogs i j).lower (d.ratioLogs i j).upper

def sum4 (f : Fin 4 → VE) : VE := f 0+f 1+f 2+f 3

def L (p : Parameters) (d : ValueData) : VE :=
  sum4 fun j => lit (weight j*head p j)*logw p d (chargeSite j)

def boundary (p : Parameters) (d : ValueData) (i : Fin 7) (j : Fin 4) : VE :=
  if i=chargeSite j then lit 0 else
    lit (1/2)*.algebraic (((site p d i).sub (.lit (head p j))).sq)*ell p d i j

def U (p : Parameters) (d : ValueData) (i : Fin 7) : VE :=
  L p d+sum4 (fun j => if i=chargeSite j then lit 0 else
    lit (weight j)*.algebraic ((site p d i).sub (.lit (head p j)))*ell p d i j)

def V (p : Parameters) (d : ValueData) (i : Fin 7) : VE :=
  ValueExpr.sub (L p d*.algebraic (site p d i)+sum4 (fun j => lit (weight j)*
    ((boundary p d i j).sub
      (lit (1/2)*.algebraic (R p d (chargeSite j))*
        (.algebraic (R p d i)+.algebraic (xi.sub (.lit (head p j)))*logw p d i)))))
  (lit (1/2)*sum4 (fun j => lit (weight j*(head p j)^2)*logw p d (chargeSite j)))

def D0 (p : Parameters) (d : ValueData) : VE :=
  -V p d 0+lit (-2)*V p d 1+lit (1/2)*(V p d 2+V p d 3)

theorem site_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) :
    (site p d i).eval (inputs v) = point p d v i := by
  fin_cases i <;> rfl

theorem point_charge (p : Parameters) (d : ValueData) (v : Coordinates) (j : Fin 4) :
    point p d v (chargeSite j)=(head p j:ℝ) := by fin_cases j <;> rfl

theorem xi_eval (v : Coordinates) : xi.eval (inputs v)=v.xi := rfl
theorem eta_eval (v : Coordinates) : eta.eval (inputs v)=v.eta := rfl

theorem R_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) :
    (R p d i).eval (inputs v)=Primitive.R v.xi v.eta (point p d v i) := by
  simp only [R,NumericExpr.eval,NumericExpr.sq,NumericExpr.sub,site_eval,xi_eval,eta_eval,Primitive.R,pow_two,sub_eq_add_neg]

theorem w_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) :
    (w p d i).eval (inputs v)=Primitive.w v.xi v.eta (point p d v i) := by
  simp only [w,NumericExpr.eval,NumericExpr.sub,site_eval,R_eval,xi_eval,eta_eval,Primitive.w,div_eq_mul_inv,one_div,sub_eq_add_neg,one_mul]

theorem ell_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) (j : Fin 4) :
    (ell p d i j).eval (inputs v)=Primitive.ell v.xi v.eta (head p j) (point p d v i) := by
  simp only [ell,ratio,ValueExpr.eval,NumericExpr.eval,NumericExpr.sub,w_eval,point_charge,
    Primitive.ell,div_eq_mul_inv,one_div,sub_eq_add_neg,one_mul]

theorem logw_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) :
    (logw p d i).eval (inputs v)=Real.log (Primitive.w v.xi v.eta (point p d v i)) := by
  simp [logw,ValueExpr.eval,w_eval]

theorem boundary_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) (j : Fin 4) :
    (boundary p d i j).eval (inputs v)=
      Primitive.boundaryTerm v.xi v.eta (head p j) (point p d v i) := by
  by_cases h : i=chargeSite j
  · subst i
    simp [boundary,ValueExpr.lit,ValueExpr.eval,NumericExpr.eval,point_charge,
      Primitive.boundaryTerm,Primitive.term]
  · simp [boundary,h,ValueExpr.lit,ValueExpr.eval,NumericExpr.eval,NumericExpr.sub,
      NumericExpr.sq,site_eval,ell_eval,Primitive.boundaryTerm,Primitive.term]
    ring

theorem L_eval (p : Parameters) (d : ValueData) (v : Coordinates) :
    (L p d).eval (inputs v)=Primitive.L v.xi v.eta p.charges := by
  simp [L,sum4,ValueExpr.eval,ValueExpr.lit,NumericExpr.eval,logw_eval,point_charge,
    head,weight,Primitive.L,Parameters.charges]
  <;> ring

theorem U_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) :
    (U p d i).eval (inputs v)=Primitive.U v.xi v.eta p.charges (point p d v i) := by
  have ht (j : Fin 4) :
      (if i=chargeSite j then lit 0 else lit (weight j)*
        .algebraic ((site p d i).sub (.lit (head p j)))*ell p d i j).eval (inputs v)=
      (weight j:ℝ)*Primitive.term v.xi v.eta (head p j) (point p d v i) := by
    by_cases h : i=chargeSite j
    · subst i
      simp [ValueExpr.lit,ValueExpr.eval,NumericExpr.eval,point_charge,Primitive.term]
    · simp [h,ValueExpr.lit,ValueExpr.eval,NumericExpr.eval,NumericExpr.sub,site_eval,
        ell_eval,Primitive.term]
      <;> ring
  change ((L p d).eval (inputs v))+_=_
  rw [L_eval]
  simp only [sum4,ValueExpr.eval,ht]
  simp [Primitive.U,Parameters.charges,head,weight]
  <;> ring

theorem V_eval (p : Parameters) (d : ValueData) (v : Coordinates) (i : Fin 7) :
    (V p d i).eval (inputs v)=Primitive.V v.xi v.eta p.charges (point p d v i) := by
  simp [V,sum4,ValueExpr.eval,ValueExpr.sub,ValueExpr.lit,NumericExpr.eval,NumericExpr.sub,
    site_eval,L_eval,boundary_eval,R_eval,logw_eval,point_charge,xi_eval,
    Primitive.V,Primitive.secondPrimitive,Primitive.logarithmicSecondMoment,
    Primitive.secondTerm,Primitive.algebraicPrimitive,Parameters.charges,head,weight]
  <;> ring

#print axioms U_eval
#print axioms V_eval
#print axioms boundary_eval
end ValueProgram
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple




