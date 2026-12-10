module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.SheetRoot
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sheet
open Complex Set Integrals
 def qmul (a b : ℚ×ℚ) : ℚ×ℚ := (a.1*b.1-a.2*b.2,a.1*b.2+a.2*b.1)
 def qsize (a : ℚ×ℚ) : ℚ := |a.1|+|a.2|
 theorem normalizer_qmul (a b : ℚ×ℚ) :
    Coefficients.normalizer (qmul a b)=Coefficients.normalizer a*Coefficients.normalizer b := by
  apply Complex.ext <;> simp [Coefficients.normalizer,qmul,Complex.mul_re,Complex.mul_im] <;> ring
 theorem normalizer_qsize (a : ℚ×ℚ) : ‖Coefficients.normalizer a‖≤(qsize a : ℝ) := by
  simpa [Coefficients.normalizer,qsize] using Complex.norm_le_abs_re_add_abs_im (Coefficients.normalizer a)
structure Disk where
  centre : ℚ×ℚ
  radius : ℚ
 def Disk.Contains (d : Disk) (z : ℂ) : Prop := ‖z-Coefficients.normalizer d.centre‖≤(d.radius : ℝ)
 def Disk.one : Disk := ⟨(1,0),0⟩
 def Disk.mul (a b : Disk) : Disk :=
  ⟨qmul a.centre b.centre,qsize b.centre*a.radius+qsize a.centre*b.radius+a.radius*b.radius⟩
 theorem Disk.one_contains : Disk.one.Contains 1 := by norm_num [Disk.one,Disk.Contains,Coefficients.normalizer]
 theorem Disk.mul_contains (a b : Disk) (z w : ℂ) (hz : a.Contains z) (hw : b.Contains w) :
    (a.mul b).Contains (z*w) := by
  unfold Disk.Contains at hz hw
  have hra : 0≤(a.radius : ℝ) := (norm_nonneg _).trans hz
  have hrb : 0≤(b.radius : ℝ) := (norm_nonneg _).trans hw
  have ha := normalizer_qsize a.centre
  have hb := normalizer_qsize b.centre
  have hsa : 0≤(qsize a.centre : ℝ) := (norm_nonneg _).trans ha
  have hsb : 0≤(qsize b.centre : ℝ) := (norm_nonneg _).trans hb
  have hwN : ‖w‖≤(qsize b.centre : ℝ)+(b.radius : ℝ) := by
    have he := norm_add_le (w-Coefficients.normalizer b.centre) (Coefficients.normalizer b.centre)
    rw [sub_add_cancel] at he
    exact he.trans (by linarith)
  have hdiff : z*w-Coefficients.normalizer (qmul a.centre b.centre)=
      (z-Coefficients.normalizer a.centre)*w+Coefficients.normalizer a.centre*(w-Coefficients.normalizer b.centre) := by
    rw [normalizer_qmul]
    ring
  unfold Disk.Contains Disk.mul
  dsimp only
  rw [hdiff]
  calc
    _ ≤ ‖z-Coefficients.normalizer a.centre‖*‖w‖+
        ‖Coefficients.normalizer a.centre‖*‖w-Coefficients.normalizer b.centre‖ := by simpa only [norm_mul] using norm_add_le ((z-Coefficients.normalizer a.centre)*w) (Coefficients.normalizer a.centre*(w-Coefficients.normalizer b.centre))
    _ ≤ (a.radius : ℝ)*((qsize b.centre : ℝ)+(b.radius : ℝ))+(qsize a.centre : ℝ)*(b.radius : ℝ) := by
      gcongr
    _ = _ := by push_cast; ring
 theorem Disk.real_div_pos (d : Disk) (z : ℂ) (M : ℚ×ℚ) (hz : d.Contains z)
    (hM : Coefficients.normalizer M≠0)
    (hc : d.centre.1*M.1+d.centre.2*M.2>d.radius*qsize M) :
    0<(z/Coefficients.normalizer M).re := by
  unfold Disk.Contains at hz
  have hr : 0≤(d.radius : ℝ) := (norm_nonneg _).trans hz
  have hn := normalizer_qsize M
  have he : |((z-Coefficients.normalizer d.centre)*star (Coefficients.normalizer M)).re|≤
      (d.radius : ℝ)*(qsize M : ℝ) := by
    calc
      _ ≤ ‖(z-Coefficients.normalizer d.centre)*star (Coefficients.normalizer M)‖ := Complex.abs_re_le_norm _
      _ = ‖z-Coefficients.normalizer d.centre‖*‖Coefficients.normalizer M‖ := by rw [norm_mul,norm_star]
      _ ≤ _ := mul_le_mul hz hn (norm_nonneg _) hr
  have hc' : ((d.centre.1 : ℝ)*(M.1 : ℝ)+(d.centre.2 : ℝ)*(M.2 : ℝ))>(d.radius : ℝ)*(qsize M : ℝ) := by exact_mod_cast hc
  have he' := (abs_le.mp he).1
  simp only [Complex.mul_re,Complex.sub_re,Complex.sub_im,Complex.star_def,Complex.conj_re,Complex.conj_im] at he'
  simp only [Coefficients.normalizer,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.ratCast_re,Complex.ratCast_im,
    Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,zero_add,add_zero] at he'
  have hnum : 0<z.re*(Coefficients.normalizer M).re+z.im*(Coefficients.normalizer M).im := by
    simp only [Coefficients.normalizer,Complex.add_re,Complex.add_im,Complex.ofReal_re,Complex.ofReal_im,Complex.ratCast_re,Complex.ratCast_im,
      Complex.mul_re,Complex.mul_im,Complex.I_re,Complex.I_im,mul_zero,mul_one,zero_mul,zero_add,add_zero]
    nlinarith
  rw [Complex.div_re,←add_div]
  exact div_pos hnum (Complex.normSq_pos.mpr hM)
#print axioms Disk.mul_contains
#print axioms Disk.real_div_pos
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Enclosures.Sheet
