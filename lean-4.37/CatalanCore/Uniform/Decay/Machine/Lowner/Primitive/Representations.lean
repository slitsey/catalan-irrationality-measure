module

public import CatalanCore.Uniform.Decay.Machine.CurveIntegral
public import CatalanCore.Uniform.Decay.Machine.Lowner.Primitive.Geometry

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Primitive

def logMonomial (a : ℚ) (e i j : ℕ) : Term 1 := ⟨a,0,(fun _ => e),i,j⟩

/-- One positive algebraic parameter h represents log h by a rational integral.
The caller fixes C once for the design; its choice does not affect the value theorem. -/
def logarithmIntegral (C : ℚ) : CurveIntegral 1 where
  P := [logMonomial 1 0 0 1]
  num := [logMonomial 1 1 0 0,logMonomial (-1) 0 0 0]
  den := [logMonomial 1 0 0 0,logMonomial 1 1 1 0,logMonomial (-1) 0 1 0]
  y₀ := (0,0)
  C := C
  s := 0

 theorem logarithmIntegral_poly (C : ℚ) (p : Fin 1 → ℝ) (t : ℝ) (z : ℂ) :
    polyVal (logarithmIntegral C).P p t z = z := by
  simp [logarithmIntegral,polyVal,logMonomial,Fin.prod_univ_succ,sub_eq_add_neg]

 theorem logarithmIntegral_num (C : ℚ) (p : Fin 1 → ℝ) (t : ℝ) (z : ℂ) :
    polyVal (logarithmIntegral C).num p t z = ((p 0-1 : ℝ) : ℂ) := by
  simp [logarithmIntegral,polyVal,logMonomial,Fin.prod_univ_succ,sub_eq_add_neg]

 theorem logarithmIntegral_den (C : ℚ) (p : Fin 1 → ℝ) (t : ℝ) (z : ℂ) :
    polyVal (logarithmIntegral C).den p t z = ((1+(p 0-1)*t : ℝ) : ℂ) := by
  simp [logarithmIntegral,polyVal,logMonomial,Fin.prod_univ_succ,sub_eq_add_neg]
  ring

def radicalExponents (ξ η x a b : ℕ) : Fin 5 → ℕ := ![ξ,η,x,a,b]
def radicalMonomial (c : ℚ) (ξ η x a b i j : ℕ) : Term 5 :=
  ⟨c,0,radicalExponents ξ η x a b,i,j⟩

/-- Parameters are (ξ,η,x,a,b). The affine interval substitution and its Jacobian
are inside the polynomial data. The fixed reference 1 selects the positive radical. -/
def algebraicIntegral (C : ℚ) : CurveIntegral 5 where
  P := [radicalMonomial 1 0 0 0 0 0 0 2,
    radicalMonomial (-1) 0 2 0 0 0 0 0,
    radicalMonomial (-1) 0 0 0 2 0 0 0,radicalMonomial 2 1 0 0 1 0 0 0,radicalMonomial (-1) 2 0 0 0 0 0 0,
    radicalMonomial (-2) 0 0 0 1 1 1 0,radicalMonomial 2 0 0 0 2 0 1 0,
    radicalMonomial 2 1 0 0 0 1 1 0,radicalMonomial (-2) 1 0 0 1 0 1 0,
    radicalMonomial (-1) 0 0 0 0 2 2 0,radicalMonomial 2 0 0 0 1 1 2 0,radicalMonomial (-1) 0 0 0 2 0 2 0]
  num := [radicalMonomial 1 0 0 0 1 1 0 0,radicalMonomial (-1) 0 0 0 2 0 0 0,
    radicalMonomial (-1) 0 0 1 0 1 0 0,radicalMonomial 1 0 0 1 1 0 0 0,
    radicalMonomial 1 0 0 0 0 2 1 0,radicalMonomial (-2) 0 0 0 1 1 1 0,radicalMonomial 1 0 0 0 2 0 1 0]
  den := [radicalMonomial 1 0 0 0 0 0 0 1]
  y₀ := (1,0)
  C := C
  s := 0

 theorem algebraicIntegral_poly (C : ℚ) (p : Fin 5 → ℝ) (t : ℝ) (z : ℂ) :
    polyVal (algebraicIntegral C).P p t z =
      z^2-(((p 3+(p 4-p 3)*t-p 0)^2+(p 1)^2 : ℝ) : ℂ) := by
  simp [algebraicIntegral,polyVal,radicalMonomial,radicalExponents,Fin.prod_univ_succ]
  ring

 theorem algebraicIntegral_num (C : ℚ) (p : Fin 5 → ℝ) (t : ℝ) (z : ℂ) :
    polyVal (algebraicIntegral C).num p t z =
      (((p 4-p 3)*(p 3+(p 4-p 3)*t-p 2) : ℝ) : ℂ) := by
  simp [algebraicIntegral,polyVal,radicalMonomial,radicalExponents,Fin.prod_univ_succ]
  ring

 theorem algebraicIntegral_den (C : ℚ) (p : Fin 5 → ℝ) (t : ℝ) (z : ℂ) :
    polyVal (algebraicIntegral C).den p t z = z := by
  simp [algebraicIntegral,polyVal,radicalMonomial,radicalExponents,Fin.prod_univ_succ]

noncomputable def algebraicBranch (p : Fin 5 → ℝ) (t : ℝ) : ℂ :=
  R (p 0) (p 1) (p 3+(p 4-p 3)*t)

end CatalanCore.Uniform.Decay.Machine.Lowner.Primitive


