module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Interval
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open Row2.Value

def logTwoBall : Ball := ⟨6931471805599453/10^16,1/10^16⟩
theorem logTwoBall_sound : logTwoBall.Holds (Real.log 2) := by
  have h := Real.sum_range_sub_log_div_le (x := (1:ℝ)/3) (by norm_num) 17
  have he : (1+(1:ℝ)/3)/(1-(1:ℝ)/3)=2 := by norm_num
  rw [he] at h
  have hh := abs_le.mp h
  norm_num [Finset.sum_range_succ] at hh
  unfold Ball.Holds logTwoBall
  push_cast
  apply abs_le.mpr
  constructor <;> linarith [hh.1,hh.2]

def normalizedLogBall (u : ℚ) (n : ℕ) : Ball :=
  let z := (u-1)/(u+1)
  ⟨2*∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1),2*|z|^(2*n+1)/(1-z^2)⟩

theorem normalizedLogBall_sound (u : ℚ) (n : ℕ) (hl : 1 ≤ u) (hu : u ≤ 2) :
    (normalizedLogBall u n).Holds (Real.log (u:ℝ)) := by
  let z : ℝ := ((u:ℝ)-1)/(u+1)
  have hl' : (1:ℝ) ≤ u := by exact_mod_cast hl
  have hu' : (u:ℝ) ≤ 2 := by exact_mod_cast hu
  have hz0 : 0 ≤ z := div_nonneg (by linarith) (by linarith)
  have hz1 : z < 1 := by
    apply (div_lt_one (by linarith : (0:ℝ)<u+1)).mpr
    linarith
  have hh := Real.sum_range_sub_log_div_le (x := z) (by rwa [abs_of_nonneg hz0]) n
  have he : (1+z)/(1-z)=(u:ℝ) := by
    dsimp [z]
    field_simp
    <;> ring
  rw [he] at hh
  have hb := abs_le.mp hh
  unfold normalizedLogBall Ball.Holds
  push_cast
  change |Real.log (u:ℝ)-2*(∑ i ∈ Finset.range n, z^(2*i+1)/(2*i+1))| ≤
    2*|z|^(2*n+1)/(1-z^2)
  apply abs_le.mpr
  simp only [mul_div_assoc] at *
  constructor <;> linarith [hb.1,hb.2]

/-- Every logarithm is checked by the same short series after power-of-two normalization. -/
structure LogCertificate (q : ℚ) where
  normalized : ℚ
  shift : ℤ
  terms : ℕ
  lower : 1 ≤ normalized
  upper : normalized ≤ 2
  reconstruct : q = normalized*(2:ℚ)^shift

def LogCertificate.enclose {q : ℚ} (c : LogCertificate q) : Ball :=
  (normalizedLogBall c.normalized c.terms).add ((⟨(c.shift:ℚ),0⟩:Ball).mul logTwoBall)

theorem LogCertificate.sound {q : ℚ} (c : LogCertificate q) : c.enclose.Holds (Real.log (q:ℝ)) := by
  have hnorm := normalizedLogBall_sound c.normalized c.terms c.lower c.upper
  have hshift : (⟨(c.shift:ℚ),0⟩:Ball).Holds (c.shift:ℝ) := by simp [Ball.Holds]
  have hb := Ball.add_sound hnorm (Ball.mul_sound hshift logTwoBall_sound)
  have hu : (0:ℝ) < c.normalized := by
    have hh : (1:ℝ) ≤ c.normalized := by exact_mod_cast c.lower
    linarith
  have he : Real.log (q:ℝ)=Real.log (c.normalized:ℝ)+(c.shift:ℝ)*Real.log 2 := by
    calc
      Real.log (q:ℝ) = Real.log ((c.normalized*(2:ℚ)^c.shift:ℚ):ℝ) :=
        congrArg (fun x : ℚ => Real.log (x:ℝ)) c.reconstruct
      _ = _ := by
        push_cast
        rw [Real.log_mul (ne_of_gt hu) (by positivity),Real.log_zpow]
  rw [he]
  exact hb
/-- Rounded output keeps later rational expressions small. -/
structure LogBound (q : ℚ) where
  certificate : LogCertificate q
  lo : ℚ
  hi : ℚ
  lower : lo ≤ certificate.enclose.c-certificate.enclose.r
  upper : certificate.enclose.c+certificate.enclose.r ≤ hi

def LogBound.enclose {q : ℚ} (b : LogBound q) : Ball := sqrtBall b.lo b.hi
theorem LogBound.sound {q : ℚ} (b : LogBound q) : b.enclose.Holds (Real.log (q:ℝ)) :=
  recenter_sound b.certificate.sound b.lower b.upper
#print axioms LogBound.sound
#print axioms LogCertificate.sound
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple


