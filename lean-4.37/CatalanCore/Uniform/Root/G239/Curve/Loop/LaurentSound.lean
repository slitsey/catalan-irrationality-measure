module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Laurent
public import Mathlib

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Laurent

noncomputable def coefficientValue (a : Coefficient) : ℂ := (a.1:ℂ)+(a.2:ℂ)*Complex.I
noncomputable def value : Coefficients → ℂ → ℂ
  | [], _ => 0
  | a::p, z => coefficientValue a+z*value p z

noncomputable def laurentValue (lower : ℤ) (p : Coefficients) (z : ℂ) : ℂ := z^lower*value p z

theorem coefficientValue_add (a b : Coefficient) :
    coefficientValue (addCoefficient a b) = coefficientValue a+coefficientValue b := by
  simp [coefficientValue,addCoefficient]
  ring

theorem coefficientValue_mul (a b : Coefficient) :
    coefficientValue (mulCoefficient a b) = coefficientValue a*coefficientValue b := by
  simp only [coefficientValue,mulCoefficient,Int.cast_sub,Int.cast_add,Int.cast_mul]
  have hi := Complex.I_sq
  linear_combination -(a.2:ℂ)*(b.2:ℂ)*hi

theorem value_add (p q : Coefficients) (z : ℂ) : value (add p q) z = value p z+value q z := by
  induction p generalizing q with
  | nil => simp [add,value]
  | cons a p ih =>
    cases q with
    | nil => simp [add,value]
    | cons b q =>
      simp only [add,value,coefficientValue_add,ih]
      ring

theorem value_scale (a : Coefficient) (p : Coefficients) (z : ℂ) :
    value (scale a p) z = coefficientValue a*value p z := by
  induction p with
  | nil => simp [scale,value]
  | cons b p ih =>
    simp only [scale,List.map_cons,value,coefficientValue_mul]
    dsimp [scale] at ih
    rw [ih]
    ring

theorem value_multiply (p q : Coefficients) (z : ℂ) :
    value (multiply p q) z = value p z*value q z := by
  induction p with
  | nil => simp [multiply,value]
  | cons a p ih =>
    rw [multiply,value_add,value_scale,value,ih]
    simp [value,coefficientValue]
    ring

theorem norm_coefficientValue_le (a : Coefficient) :
    ‖coefficientValue a‖ ≤ (a.1.natAbs+a.2.natAbs:ℕ) := by
  have hh := Complex.norm_le_abs_re_add_abs_im (coefficientValue a)
  simpa [coefficientValue] using hh

theorem norm_value_le_mass (p : Coefficients) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖value p z‖ ≤ (mass p:ℝ) := by
  induction p with
  | nil => simp [value,mass]
  | cons a p ih =>
    calc
      _ ≤ ‖coefficientValue a‖+‖z*value p z‖ := norm_add_le _ _
      _ ≤ (a.1.natAbs+a.2.natAbs:ℕ)+1*(mass p:ℝ) := by
        rw [norm_mul]
        gcongr
        exact norm_coefficientValue_le a
      _ = _ := by simp [mass]

theorem norm_laurentValue_le_mass (lower : ℤ) (p : Coefficients) {z : ℂ} (hz : ‖z‖ = 1) :
    ‖laurentValue lower p z‖ ≤ (mass p:ℝ) := by
  rw [laurentValue,norm_mul,norm_zpow,hz,one_zpow,one_mul]
  exact norm_value_le_mass p hz.le

theorem productCheck_sound {p q result : Coefficients} (h : productCheck p q result = true) (z : ℂ) :
    value result z = value p z*value q z := by
  have he : multiply p q=result := by simpa only [productCheck,beq_iff_eq] using h
  rw [← he,value_multiply]

#print axioms productCheck_sound
#print axioms norm_laurentValue_le_mass
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Laurent
