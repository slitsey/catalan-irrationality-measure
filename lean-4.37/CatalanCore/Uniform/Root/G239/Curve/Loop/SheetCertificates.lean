module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Continuity
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Certificates
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SheetBounds

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open Set Complex Polynomial CatalanMeasure.Parametric

/-- Three whole-path sheet approximations and two polynomial certificates give the loop. -/
theorem reaches_of_sheet_approximations {P : Parameters} (C : Curve P) (hP : Admissible P)
    {ρ : ℝ} (τ d : ℝ → ℂ) (hτ : Continuous τ)
    (hd : ContinuousOn d (Icc (0:ℝ) 1))
    (hτd : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt τ (d s) s)
    (h0 : (τ 0).im = 0 ∧ 0 < (τ 0).re ∧ (τ 0).re < 1)
    (h1 : (τ 1).im = 0 ∧ -1 < (τ 1).re ∧ (τ 1).re < 0)
    (hi : ∀ s ∈ Ioo (0:ℝ) 1, 0 < (τ s).im)
    (a : ℝ) (ha : a ∈ Icc (0:ℝ) 1) (yw : ℂ)
    (u₀ u₃ y₁ : ℝ → ℂ) (hu₀ : ContinuousOn u₀ (Icc (0:ℝ) 1))
    (hu₃ : ContinuousOn u₃ (Icc (0:ℝ) 1)) (hy₁ : ContinuousOn y₁ (Icc (0:ℝ) 1))
    (hy₀ : ∀ s ∈ Ioo (0:ℝ) 1, C.y 0 (τ s) = yw+((s-a:ℝ):ℂ)*u₀ s)
    (hy₃ : ∀ s ∈ Ioo (0:ℝ) 1, C.y 3 (τ s) = yw+((s-a:ℝ):ℂ)*u₃ s)
    (hy₁' : ∀ s ∈ Ioo (0:ℝ) 1, C.y 1 (τ s) = y₁ s)
    (v₀ v₃ v₁ : ℂ[X]) (ε₀ ε₃ ε₁ T : ℝ)
    (he₀ : 0 ≤ ε₀) (he₃ : 0 ≤ ε₃) (he₁ : 0 ≤ ε₁) (hT : 0 ≤ T)
    (herr₀ : ∀ s ∈ Icc (0:ℝ) 1, ‖u₀ s-v₀.eval (s:ℂ)‖ ≤ ε₀)
    (herr₃ : ∀ s ∈ Icc (0:ℝ) 1, ‖u₃ s-v₃.eval (s:ℂ)‖ ≤ ε₃)
    (herr₁ : ∀ s ∈ Icc (0:ℝ) 1, ‖y₁ s-v₁.eval (s:ℂ)‖ ≤ ε₁)
    (hTd : ∀ s ∈ Icc (0:ℝ) 1, ‖d s‖ ≤ T)
    (p₀ p₁ : ℝ[X]) (r₀ r₁ : ℝ) (hr₁ : 0≤r₁)
    (hp₀ : ∀ s ∈ Icc (0:ℝ) 1, ‖P.n0 *
      (((s-a:ℝ):ℂ)*(v₀.eval (s:ℂ)-v₃.eval (s:ℂ))*d s).re-p₀.derivative.eval s‖ ≤ r₀*|s-a|)
    (hp₁ : ∀ s ∈ Icc (0:ℝ) 1, ‖P.n0 *
      ((v₁.eval (s:ℂ)-yw-((s-a:ℝ):ℂ)*v₃.eval (s:ℂ))*d s).re-p₁.derivative.eval s‖ ≤ r₁)
    (hanchor₀ : p₀.eval a = 0)
    (hanchor₁ : height₁ C (τ a)-height₀ C (τ a) ≤ p₁.eval a)
    (hnode : height₀ C (τ a) < ρ)
    (hcert₀ : ∀ s ∈ Icc (0:ℝ) 1,
      p₀.eval s+((P.n0*(ε₀+ε₃)*T+r₀)/2)*(s-a)^2 ≤ 0)
    (hcert₁ : ∀ s ∈ Icc (0:ℝ) 1,
      p₁.eval s+(P.n0*(ε₁+ε₃)*T+r₁) ≤ 0) : C.Reaches ρ := by
  let n : ℝ := P.n0
  let D₀ : ℝ → ℝ := fun s => n*(((s-a:ℝ):ℂ)*(u₀ s-u₃ s)*d s).re
  let D₁ : ℝ → ℝ := fun s => n*((y₁ s-yw-((s-a:ℝ):ℂ)*u₃ s)*d s).re
  have hn : 0 ≤ n := Nat.cast_nonneg _
  have hlin : ContinuousOn (fun s : ℝ => ((s-a:ℝ):ℂ)) (Icc (0:ℝ) 1) := by fun_prop
  have hD₀ : ContinuousOn D₀ (Icc (0:ℝ) 1) :=
    (Complex.continuous_re.comp_continuousOn ((hlin.mul (hu₀.sub hu₃)).mul hd)).const_mul n
  have hD₁ : ContinuousOn D₁ (Icc (0:ℝ) 1) :=
    (Complex.continuous_re.comp_continuousOn
      (((hy₁.sub continuousOn_const).sub (hlin.mul hu₃)).mul hd)).const_mul n
  have hder₀ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => height₀ C (τ s)) (D₀ s) s := by
    intro s hs
    have hh := heightPart_hasDerivAt C hP (hτd s hs) (hi s hs) 0
    change HasDerivAt (fun r => height₀ C (τ r))
      ((P.n0:ℝ)*((C.y 0 (τ s)-C.y 3 (τ s))*d s).re) s at hh
    convert hh using 1
    dsimp [D₀,n]
    rw [hy₀ s hs,hy₃ s hs]
    congr 1
    congr 1
    ring
  have hder₁ : ∀ s ∈ Ioo (0:ℝ) 1, HasDerivAt (fun s => height₁ C (τ s)) (D₁ s) s := by
    intro s hs
    have hh := heightPart_hasDerivAt C hP (hτd s hs) (hi s hs) 1
    change HasDerivAt (fun r => height₁ C (τ r))
      ((P.n0:ℝ)*((C.y 1 (τ s)-C.y 3 (τ s))*d s).re) s at hh
    convert hh using 1
    dsimp [D₁,n]
    rw [hy₁' s hs,hy₃ s hs]
    congr 1
    congr 1
    ring
  have he0 : ∀ s ∈ Icc (0:ℝ) 1,
      ‖D₀ s-p₀.derivative.eval s‖ ≤ 2*((n*(ε₀+ε₃)*T+r₀)/2)*|s-a| := by
    intro s hs
    let A : ℝ := n*(((s-a:ℝ):ℂ)*(v₀.eval (s:ℂ)-v₃.eval (s:ℂ))*d s).re
    have hb := transformed_derivative_error (s:=s) (a:=a) hn (herr₀ s hs) (herr₃ s hs) (hTd s hs)
    have he : D₀ s-A =
        ((n:ℂ)*((s-a:ℝ):ℂ)*((u₀ s-u₃ s)-(v₀.eval (s:ℂ)-v₃.eval (s:ℂ)))*d s).re := by
      dsimp [D₀,A,n]
      simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
      ring
    have hb' : ‖D₀ s-A‖ ≤ n*(ε₀+ε₃)*T*|s-a| := by
      rw [Real.norm_eq_abs,he]
      exact hb
    calc
      _ = ‖(D₀ s-A)+(A-p₀.derivative.eval s)‖ := by congr 1; ring
      _ ≤ ‖D₀ s-A‖+‖A-p₀.derivative.eval s‖ := norm_add_le _ _
      _ ≤ n*(ε₀+ε₃)*T*|s-a|+r₀*|s-a| := add_le_add hb' (hp₀ s hs)
      _ = _ := by ring
  have he1 : ∀ s ∈ Icc (0:ℝ) 1,
      ‖D₁ s-p₁.derivative.eval s‖ ≤ n*(ε₁+ε₃)*T+r₁ := by
    intro s hs
    let A : ℝ := n*((v₁.eval (s:ℂ)-yw-((s-a:ℝ):ℂ)*v₃.eval (s:ℂ))*d s).re
    have hsa : |s-a| ≤ 1 := abs_le.mpr ⟨by linarith [hs.1,ha.2],by linarith [hs.2,ha.1]⟩
    have hb := ordinary_derivative_error (s:=s) (a:=a) hn he₃ hsa (herr₁ s hs) (herr₃ s hs) (hTd s hs)
    have he : D₁ s-A =
        ((n:ℂ)*((y₁ s-v₁.eval (s:ℂ))-((s-a:ℝ):ℂ)*(u₃ s-v₃.eval (s:ℂ)))*d s).re := by
      dsimp [D₁,A,n]
      simp [Complex.mul_re,Complex.mul_im,Complex.sub_re,Complex.sub_im]
      ring
    have hb' : ‖D₁ s-A‖ ≤ n*(ε₁+ε₃)*T := by
      rw [Real.norm_eq_abs,he]
      exact hb
    calc
      _ = ‖(D₁ s-A)+(A-p₁.derivative.eval s)‖ := by congr 1; ring
      _ ≤ ‖D₁ s-A‖+‖A-p₁.derivative.eval s‖ := norm_add_le _ _
      _ ≤ n*(ε₁+ε₃)*T+r₁ := add_le_add hb' (hp₁ s hs)
  exact reaches_of_derivative_certificates C τ hτ h0 h1 hi a ha
    ((n*(ε₀+ε₃)*T+r₀)/2) (n*(ε₁+ε₃)*T+r₁) (by positivity) p₀ p₁ D₀ D₁
    (by simpa [heightPart] using heightPart_path_continuousOn C 0 hτ h0 h1 hi)
    (by simpa [heightPart] using heightPart_path_continuousOn C 1 hτ h0 h1 hi)
    hD₀ hD₁ hder₀ hder₁ hanchor₀ hanchor₁ he0 he1 hnode hcert₀ hcert₁

#print axioms reaches_of_sheet_approximations
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
