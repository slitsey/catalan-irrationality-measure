module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.ParameterVariation
@[expose] public section
set_option autoImplicit false
set_option maxHeartbeats 800000
namespace CatalanCore.Uniform.Root.G239.Curve.NodePairing
open Complex Polynomial CatalanMeasure.Parametric

noncomputable def quadraticParameterChange {P : Parameters} (d e : AlgebraicData P) (z : ℂ) : ℂ :=
  ((d.v 0-e.v 0 : ℝ):ℂ)*z^2*(z-1)^2

noncomputable def linearParameterChange {P : Parameters} (d e : AlgebraicData P) (y z : ℂ) : ℂ :=
  ((d.v 1-e.v 1 : ℝ):ℂ)*z*(z-1)+((d.v 2-e.v 2 : ℝ):ℂ)*(z^3-z)-
    2*quadraticParameterChange d e z*y

theorem full_parameter_difference {P : Parameters} (d e : AlgebraicData P) (y z : ℂ) :
    d.G y z-e.G y z =
      ((d.v 0-e.v 0 : ℝ):ℂ)*(z^2*(z-1)^2*y^2-(AlgebraicData.a3 P:ℂ)^2-
        (AlgebraicData.beta P:ℂ)^2*z^2)+
      ((d.v 1-e.v 1 : ℝ):ℂ)*((AlgebraicData.a3 P:ℂ)-z*(z-1)*y)+
      ((d.v 2-e.v 2 : ℝ):ℂ)*((AlgebraicData.a3 P:ℂ)-(AlgebraicData.beta P:ℂ)*z^2-(z^3-z)*y)+
      ((d.v 3-e.v 3 : ℝ):ℂ)*z := by
  simp only [AlgebraicData.G,AlgebraicData.GPolynomial,Polynomial.eval_add,
    Polynomial.eval_sub,Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_C,
    Polynomial.eval_X,AlgebraicData.N2,AlgebraicData.N3,AlgebraicData.N4,
    AlgebraicData.A1,AlgebraicData.B1,AlgebraicData.C0,AlgebraicData.C2]
  push_cast
  ring

theorem full_parameter_difference_add {P : Parameters} (d e : AlgebraicData P) (y h z : ℂ) :
    d.G (y+h) z-e.G (y+h) z=d.G y z-e.G y z-
      linearParameterChange d e y z*h+quadraticParameterChange d e z*h^2 := by
  rw [full_parameter_difference,full_parameter_difference]
  unfold linearParameterChange quadraticParameterChange
  ring

theorem full_parameter_bound {P : Parameters} (d e : AlgebraicData P) {ε : ℝ} {y z : ℂ}
    (hε : 0≤ε) (hδ : ∀ i : Fin 4, |d.v i-e.v i|≤ε)
    (hz : ‖z‖≤4) (hy : ‖y‖≤3/2)
    (ha : ‖(AlgebraicData.a3 P:ℂ)‖≤3/2) (hb : ‖(AlgebraicData.beta P:ℂ)‖≤5/4) :
    ‖d.G y z-e.G y z‖≤1088*ε := by
  let m : AlgebraicData P := {e with v := fun i => if i=0 then d.v 0 else e.v i}
  have h0 : d.v 0=m.v 0 := by simp [m]
  have hm (i : Fin 4) (hi : i≠0) : |d.v i-m.v i|≤ε := by simpa only [m,ite_false,hi] using hδ i
  have hd := PeriodSigns.quartic_parameter_bound d m h0 hε hm hz hy ha hb
  have hzm : ‖z-1‖≤5 := by have hh := norm_sub_le z (1:ℂ); norm_num at hh; linarith
  have hQ : ‖z^2*(z-1)^2*y^2-(AlgebraicData.a3 P:ℂ)^2-(AlgebraicData.beta P:ℂ)^2*z^2‖≤928 := by
    calc
      _≤‖z^2*(z-1)^2*y^2‖+‖(AlgebraicData.a3 P:ℂ)^2‖+‖(AlgebraicData.beta P:ℂ)^2*z^2‖ :=
        (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
      _=‖z‖^2*‖z-1‖^2*‖y‖^2+‖(AlgebraicData.a3 P:ℂ)‖^2+‖(AlgebraicData.beta P:ℂ)‖^2*‖z‖^2 := by simp only [norm_mul,norm_pow]
      _≤4^2*5^2*(3/2)^2+(3/2)^2+(5/4)^2*4^2 := by gcongr
      _≤928 := by norm_num
  have he : m.G y z-e.G y z = ((d.v 0-e.v 0:ℝ):ℂ)*
      (z^2*(z-1)^2*y^2-(AlgebraicData.a3 P:ℂ)^2-(AlgebraicData.beta P:ℂ)^2*z^2) := by
    rw [full_parameter_difference]
    norm_num [m]
  have heB : ‖m.G y z-e.G y z‖≤928*ε := by
    rw [he,norm_mul]
    have hδ0 : ‖((d.v 0-e.v 0:ℝ):ℂ)‖≤ε := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hδ 0
    calc
      _≤ε*928 := mul_le_mul hδ0 hQ (norm_nonneg _) hε
      _=_ := by ring
  have heq : d.G y z-e.G y z=(d.G y z-m.G y z)+(m.G y z-e.G y z) := by ring
  rw [heq]
  exact (norm_add_le _ _).trans ((add_le_add hd heB).trans (by nlinarith))

theorem quadraticParameterChange_bound {P : Parameters} (d e : AlgebraicData P) {ε : ℝ} {z : ℂ}
    (hδ : |d.v 0-e.v 0|≤ε) (hε : 0≤ε) (hz : ‖z‖≤4) : ‖quadraticParameterChange d e z‖≤400*ε := by
  have hd : ‖((d.v 0-e.v 0:ℝ):ℂ)‖≤ε := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hδ
  have hm : ‖z-1‖≤5 := by have hh := norm_sub_le z (1:ℂ); norm_num at hh; linarith
  simp only [quadraticParameterChange,norm_mul,norm_pow]
  calc
    _≤ε*4^2*5^2 := by gcongr
    _=_ := by ring

theorem linearParameterChange_bound {P : Parameters} (d e : AlgebraicData P) {ε : ℝ} {y z : ℂ}
    (hε : 0≤ε) (hδ : ∀ i : Fin 4, |d.v i-e.v i|≤ε) (hz : ‖z‖≤4) (hy : ‖y‖≤3/2) :
    ‖linearParameterChange d e y z‖≤1288*ε := by
  have hd (i : Fin 4) : ‖((d.v i-e.v i:ℝ):ℂ)‖≤ε := by simpa only [Complex.norm_real,Real.norm_eq_abs] using hδ i
  have hm : ‖z-1‖≤5 := by have hh := norm_sub_le z (1:ℂ); norm_num at hh; linarith
  have h3 : ‖z^3-z‖≤68 := by
    have hh : ‖z^3‖≤64 := by rw [norm_pow]; nlinarith [sq_nonneg (‖z‖-4),norm_nonneg z]
    exact (norm_sub_le _ _).trans (by linarith)
  have hq := quadraticParameterChange_bound d e (hδ 0) hε hz
  unfold linearParameterChange
  calc
    _≤‖((d.v 1-e.v 1:ℝ):ℂ)*z*(z-1)‖+‖((d.v 2-e.v 2:ℝ):ℂ)*(z^3-z)‖+
      ‖2*quadraticParameterChange d e z*y‖ :=
      (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _=‖((d.v 1-e.v 1:ℝ):ℂ)‖*‖z‖*‖z-1‖+‖((d.v 2-e.v 2:ℝ):ℂ)‖*‖z^3-z‖+
      2*‖quadraticParameterChange d e z‖*‖y‖ := by simp only [norm_mul,Complex.norm_two]
    _≤ε*4*5+ε*68+2*(400*ε)*(3/2) := by
      gcongr
      · exact hd 1
      · exact hd 2
    _=_ := by ring
#print axioms full_parameter_bound
#print axioms linearParameterChange_bound
end CatalanCore.Uniform.Root.G239.Curve.NodePairing
