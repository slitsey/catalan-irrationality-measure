module

public import CatalanCore.Uniform.Measure.NV0
public import CatalanCore.Uniform.Content.Generic.UR.ShellsIRForm

@[expose] public section

namespace CatalanCore.Uniform.Zeta2FirstTale

open Filter Polynomial
open Content.Generic.UR

noncomputable section

/-- The first-tale Barnes point in the common residue and Newton normalization. -/
def point (n : ℕ) : IRShellPoint ℤ :=
  ⟨![10 * n + 1, 9 * n + 1, 8 * n + 1, 11 * n + 1],
    ![1, n + 1, 2 * n + 1, 22 * n + 2]⟩

def q (n : ℕ) : ℚ := (irShellCoefficients (point n)).1
def p (n : ℕ) : ℚ := (irShellCoefficients (point n)).2

def zeta2 : ℝ := Real.pi ^ 2 / 6

/-- The degree-one first-tale family at its original integer index. -/
def Fam : PolyFamily where
  const := zeta2
  ι := ℕ
  deg := fun _ => 1
  Adm := fun n => 1 ≤ n
  Q n := C (q n) * X - C (p n)

theorem evalQ (n : ℕ) (x : ℚ) : Fam.evalQ n x = q n * x - p n := by
  simp [Fam, PolyFamily.evalQ]

theorem evalR (n : ℕ) (x : ℝ) : Fam.evalR n x = (q n : ℝ) * x - p n := by
  simp [Fam, PolyFamily.evalR]

def D : ℝ := 2497318521036 / 10^11
def H : ℝ := 37663389831175 / 10^12
def Λ : ℝ := 11326565852 / 10^9
def ρ : ℝ := D + H
def μ : ℝ := 458989684 / 10^8

def PointDecay : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    |Fam.evalR n Fam.const| ≤ Real.exp (-(D - ε) * (n : ℝ))

def SlopeHeight : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop,
    |(q n : ℝ)| ≤ Real.exp ((H + ε) * (n : ℝ))

/-- Transfer the two native-scale bounds to the degree-one disk used by M01. -/
theorem scaledDecay (hpoint : PointDecay) (hheight : SlopeHeight) :
    HasScaledDecayD Fam id 1 D ρ := by
  intro ε hε
  have hhalf : 0 < ε / 2 := by positivity
  obtain ⟨Rpoint, hp⟩ := eventually_atTop.mp (hpoint (ε / 2) hhalf)
  obtain ⟨Rheight, hh⟩ := eventually_atTop.mp (hheight (ε / 2) hhalf)
  refine ⟨max (max Rpoint Rheight) ⌈2 / ε⌉₊, ?_⟩
  intro n _ hn t ht
  change ℕ at n
  change |t| ≤ Real.exp (-(ρ + ε) * (n : ℝ)) at ht
  have hn₁ : max Rpoint Rheight ≤ n := (le_max_left _ _).trans hn
  have hn₂ : 2 / ε ≤ (n : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_right _ _).trans hn))
  have hn₀ : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg _
  have hfactor : (2 : ℝ) ≤ Real.exp (ε / 2 * (n : ℝ)) := by
    have hmul := (div_le_iff₀ hε).mp hn₂
    linarith [Real.add_one_le_exp (ε / 2 * (n : ℝ))]
  have hslope :
      |(q n : ℝ) * t| ≤ Real.exp (-(D - ε / 2) * (n : ℝ)) := by
    rw [abs_mul]
    calc
      _ ≤ Real.exp ((H + ε / 2) * (n : ℝ)) *
          Real.exp (-(ρ + ε) * (n : ℝ)) :=
        mul_le_mul (hh n ((le_max_right _ _).trans hn₁)) ht
          (abs_nonneg _) (Real.exp_pos _).le
      _ ≤ _ := by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        unfold ρ
        nlinarith [mul_nonneg hε.le hn₀]
  have hadd : Fam.evalR n (Fam.const + t) =
      Fam.evalR n Fam.const + (q n : ℝ) * t := by
    simp only [evalR]
    ring
  change |Fam.evalR n (Fam.const + t)| ≤ Real.exp (-(D - ε) * (n : ℝ) ^ 1)
  rw [pow_one, hadd]
  calc
    _ ≤ |Fam.evalR n Fam.const| + |(q n : ℝ) * t| := abs_add_le _ _
    _ ≤ 2 * Real.exp (-(D - ε / 2) * (n : ℝ)) := by
      linarith [hp n ((le_max_left _ _).trans hn₁)]
    _ ≤ Real.exp (ε / 2 * (n : ℝ)) * Real.exp (-(D - ε / 2) * (n : ℝ)) :=
      mul_le_mul_of_nonneg_right hfactor (Real.exp_pos _).le
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end

end CatalanCore.Uniform.Zeta2FirstTale
