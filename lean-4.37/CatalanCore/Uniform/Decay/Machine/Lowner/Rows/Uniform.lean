module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Transport
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.ClassD
open CatalanCore CatalanFrames.P6

/-- One curve at slope one proves every nondegenerate slope in the row-6 plane. -/
theorem row6_all_slopes (s : ℚ) (hs : s=1/3 ∨ s=2/3)
    (P : SolvingCurve (row6Design s 1 hs (by norm_num) (by norm_num)) 3.894529 7.0904) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2+(if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| := by
  intro T hT hT1
  apply row6_measure_of_curve s T hs hT hT1
  exact affineSolvingCurve (chiThreeAffinePlane s) 1 T
    ((chiThreeAffinePlane_preservesSupport s 1 hs).mpr (by norm_num))
    ((chiThreeAffinePlane_preservesSupport s T hs).mpr ⟨hT,hT1⟩) _ _ P

/-- One curve at slope one proves every nondegenerate slope in the row-10 plane. -/
theorem row10_all_slopes (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (P : SolvingCurve (row10Design a 1 ha hb (by norm_num) (by norm_num)) 3.60144389 7.378336) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| := by
  intro T hT hT1
  apply row10_measure_of_curve a T ha hb hT hT1
  exact affineSolvingCurve (trigammaFifthsAffinePlane a) 1 T
    ((trigammaFifthsAffinePlane_preservesSupport a 1 ha hb).mpr (by norm_num))
    ((trigammaFifthsAffinePlane_preservesSupport a T ha hb).mpr ⟨hT,hT1⟩) _ _ P

#print axioms row6_all_slopes
#print axioms row10_all_slopes
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
