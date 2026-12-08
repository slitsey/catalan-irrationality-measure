module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value.Inputs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.PrimitiveV
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Blocks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
open Row2.Numbers

def dExpr : Expr 26 :=
  (.add (.add (.neg (.add (.add (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((59:ℚ)/232)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((307:ℚ)/510)) (.var (8:Fin 26)))) (.lit ((-59:ℚ)/232))) (.neg (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((-3481:ℚ)/53824)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((94249:ℚ)/130050)) (.var (8:Fin 26)))) (.lit ((1:ℚ)/2))))) (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit (-1:ℚ)) (.add (.lit (0:ℚ)) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (1:Fin 26))) (.add (.var (1:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((-59:ℚ)/232)))) (.var (5:Fin 26))))))))) (.mul (.lit (-2:ℚ)) (.add (.mul (.lit ((3481:ℚ)/107648)) (.var (9:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (2:Fin 26))) (.add (.var (1:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (0:ℚ)))) (.var (5:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.mul (.lit ((84681:ℚ)/107648)) (.var (10:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (3:Fin 26))) (.add (.var (1:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (1:ℚ)))) (.var (5:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.mul (.lit ((7442340361:ℚ)/6999811200)) (.var (11:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (4:Fin 26))) (.add (.var (1:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((307:ℚ)/255)))) (.var (5:Fin 26))))))))))) (.neg (.mul (.lit (2:ℚ)) (.add (.add (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((59:ℚ)/232)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((307:ℚ)/510)) (.var (8:Fin 26)))) (.lit (0:ℚ))) (.neg (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((-3481:ℚ)/53824)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((94249:ℚ)/130050)) (.var (8:Fin 26)))) (.lit ((1:ℚ)/2))))) (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit (-1:ℚ)) (.add (.mul (.lit ((3481:ℚ)/107648)) (.var (12:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (1:Fin 26))) (.add (.var (2:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((-59:ℚ)/232)))) (.var (6:Fin 26))))))))) (.mul (.lit (-2:ℚ)) (.add (.lit (0:ℚ)) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (2:Fin 26))) (.add (.var (2:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (0:ℚ)))) (.var (6:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.mul (.lit ((1:ℚ)/2)) (.var (13:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (3:Fin 26))) (.add (.var (2:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (1:ℚ)))) (.var (6:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.mul (.lit ((94249:ℚ)/130050)) (.var (14:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (4:Fin 26))) (.add (.var (2:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((307:ℚ)/255)))) (.var (6:Fin 26))))))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.add (.add (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((59:ℚ)/232)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((307:ℚ)/510)) (.var (8:Fin 26)))) (.lit (1:ℚ))) (.neg (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((-3481:ℚ)/53824)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((94249:ℚ)/130050)) (.var (8:Fin 26)))) (.lit ((1:ℚ)/2))))) (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit (-1:ℚ)) (.add (.mul (.lit ((84681:ℚ)/107648)) (.var (15:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (1:Fin 26))) (.add (.var (3:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((-59:ℚ)/232)))) (.var (7:Fin 26))))))))) (.mul (.lit (-2:ℚ)) (.add (.mul (.lit ((1:ℚ)/2)) (.var (16:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (2:Fin 26))) (.add (.var (3:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (0:ℚ)))) (.var (7:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.lit (0:ℚ)) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (3:Fin 26))) (.add (.var (3:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (1:ℚ)))) (.var (7:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.mul (.lit ((1352:ℚ)/65025)) (.var (17:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (4:Fin 26))) (.add (.var (3:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((307:ℚ)/255)))) (.var (7:Fin 26)))))))))) (.add (.add (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((59:ℚ)/232)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((307:ℚ)/510)) (.var (8:Fin 26)))) (.lit ((307:ℚ)/255))) (.neg (.mul (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((-3481:ℚ)/53824)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((94249:ℚ)/130050)) (.var (8:Fin 26)))) (.lit ((1:ℚ)/2))))) (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit (-1:ℚ)) (.add (.mul (.lit ((7442340361:ℚ)/6999811200)) (.var (18:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (1:Fin 26))) (.add (.var (4:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((-59:ℚ)/232)))) (.var (8:Fin 26))))))))) (.mul (.lit (-2:ℚ)) (.add (.mul (.lit ((94249:ℚ)/130050)) (.var (19:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (2:Fin 26))) (.add (.var (4:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (0:ℚ)))) (.var (8:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.mul (.lit ((1352:ℚ)/65025)) (.var (20:Fin 26))) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (3:Fin 26))) (.add (.var (4:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit (1:ℚ)))) (.var (8:Fin 26))))))))) (.mul (.lit ((1:ℚ)/2)) (.add (.lit (0:ℚ)) (.neg (.mul (.mul (.lit ((1:ℚ)/2)) (.var (4:Fin 26))) (.add (.var (4:Fin 26)) (.mul (.add (.var (0:Fin 26)) (.neg (.lit ((307:ℚ)/255)))) (.var (8:Fin 26)))))))))))))
def uExpr : Expr 26 :=
  (.mul (.lit (2:ℚ)) (.add (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.lit ((59:ℚ)/232)) (.var (5:Fin 26)))) (.mul (.lit (0:ℚ)) (.var (6:Fin 26)))) (.mul (.lit ((1:ℚ)/2)) (.var (7:Fin 26)))) (.mul (.lit ((307:ℚ)/510)) (.var (8:Fin 26)))) (.add (.add (.add (.add (.lit (0:ℚ)) (.mul (.mul (.lit (-1:ℚ)) (.add (.var (21:Fin 26)) (.neg (.lit ((-59:ℚ)/232))))) (.var (22:Fin 26)))) (.mul (.mul (.lit (-2:ℚ)) (.add (.var (21:Fin 26)) (.neg (.lit (0:ℚ))))) (.var (23:Fin 26)))) (.mul (.mul (.lit ((1:ℚ)/2)) (.add (.var (21:Fin 26)) (.neg (.lit (1:ℚ))))) (.var (24:Fin 26)))) (.mul (.mul (.lit ((1:ℚ)/2)) (.add (.var (21:Fin 26)) (.neg (.lit ((307:ℚ)/255))))) (.var (25:Fin 26))))))

theorem eval_D (v : Values) : dExpr.eval (inputs v) = Energy.row2Value (Energy.row2V v) (g:ℝ) (e:ℝ) := by
  norm_num [dExpr,Expr.eval,inputs,Energy.row2Value,Energy.row2V,Primitive.V,Primitive.secondPrimitive,Primitive.secondTerm,Primitive.algebraicPrimitive,Primitive.boundaryTerm,Primitive.term,Primitive.L,Primitive.logarithmicSecondMoment,Energy.row2Charges,g,e,c]
  <;> ring

theorem eval_U (v : Values) : uExpr.eval (inputs v) = 2*Energy.row2U v v.s := by
  norm_num [uExpr,Expr.eval,inputs,Energy.row2U,Primitive.U,Primitive.L,Primitive.term,Energy.row2Charges,g,e,c]
  <;> ring

def dBall : Ball := dExpr.enclose boxes
def uBall : Ball := uExpr.enclose boxes

set_option maxRecDepth 100000 in
theorem dBall_check : (401351:ℚ)/100000 ≤ dBall.c-dBall.r := by decide +kernel
set_option maxRecDepth 100000 in
theorem uBall_check : uBall.c+uBall.r ≤ (80129:ℚ)/10000 := by decide +kernel

theorem D_lower (v : Values) (hb : Box v) : (401351:ℝ)/100000 ≤ Energy.row2Value (Energy.row2V v) (g:ℝ) (e:ℝ) := by
  have h := Expr.sound (input_sound v hb) dExpr
  rw [eval_D] at h
  change |Energy.row2Value (Energy.row2V v) (g:ℝ) (e:ℝ)-(dBall.c:ℝ)| ≤ (dBall.r:ℝ) at h
  have hc : (401351:ℝ)/100000 ≤ (dBall.c:ℝ)-dBall.r := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr dBall_check
    simpa only [Rat.cast_sub,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hc'
  linarith [(abs_le.mp h).1]

theorem U_upper (v : Values) (hb : Box v) : 2*Energy.row2U v v.s ≤ (80129:ℝ)/10000 := by
  have h := Expr.sound (input_sound v hb) uExpr
  rw [eval_U] at h
  change |2*Energy.row2U v v.s-(uBall.c:ℝ)| ≤ (uBall.r:ℝ) at h
  have hc : (uBall.c:ℝ)+uBall.r ≤ (80129:ℝ)/10000 := by
    have hc' := (Rat.cast_le (K := ℝ)).mpr uBall_check
    simpa only [Rat.cast_add,Rat.cast_div,Rat.cast_natCast,Rat.cast_ofNat] using hc'
  linarith [(abs_le.mp h).2]

#print axioms D_lower
#print axioms U_upper
end CatalanCore.Uniform.Decay.Machine.Lowner.Row2.Value
