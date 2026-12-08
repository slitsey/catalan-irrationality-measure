module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Bridge
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Uniform
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Bindings
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6

theorem row1_measure_of_charge (n : Numbers (row1Design )) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (4.33677) (8.0778)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.839 : ℝ)) < |CatalanFrames.P6.chi3L2 - (p : ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (4.33677) (8.0778) hRate
  exact classDRow1_measure  P.positiveDecay
#print axioms row1_measure_of_charge

theorem row3_measure_of_charge (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (n : Numbers (row3Design s hs)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.71321) (6.87735)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.507 : ℝ)) < |(if s = 1/3 then chi3L2 + Real.pi ^ 2 / 18 else chi3L2 - Real.pi ^ 2 / 18) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.71321) (6.87735) hRate
  exact classDRow3_measure s hs P.positiveDecay
#print axioms row3_measure_of_charge

theorem row4_measure_of_charge (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (n : Numbers (row4Design s hs)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.6598) (6.73196)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.831 : ℝ)) < |(if s = 1/3 then chi3L2 - Real.pi ^ 2 / 27 else chi3L2 + Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.6598) (6.73196) hRate
  exact classDRow4_measure s hs P.positiveDecay
#print axioms row4_measure_of_charge

theorem row5_measure_of_charge (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (n : Numbers (row5Design s hs)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.65695) (6.695)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.047 : ℝ)) < |(if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.65695) (6.695) hRate
  exact classDRow5_measure s hs P.positiveDecay
#print axioms row5_measure_of_charge

theorem row7Third_measure_of_charge (n : Numbers (row7Design (1/3) (Or.inl rfl))) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.77852) (6.983) hRate
  exact classDRow7Third_measure  P.positiveDecay
#print axioms row7Third_measure_of_charge

theorem row7TwoThirds_measure_of_charge (n : Numbers (row7Design (2/3) (Or.inr rfl))) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.77852) (6.983) hRate
  exact classDRow7TwoThirds_measure  P.positiveDecay
#print axioms row7TwoThirds_measure_of_charge

theorem row8_measure_of_charge (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row8Design a ha hb)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.82728) (7.1454)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.607 : ℝ)) < |(hurwitzTail2 ((a:ℚ)/5) - CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.82728) (7.1454) hRate
  exact classDRow8_measure a ha hb P.positiveDecay
#print axioms row8_measure_of_charge

theorem row9_measure_of_charge (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row9Design a ha hb)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.60668844) (7.3776036)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(414.642 : ℝ)) < |(hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2 / 2) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.60668844) (7.3776036) hRate
  exact classDRow9_measure a ha hb P.positiveDecay
#print axioms row9_measure_of_charge

theorem row12_measure_of_charge (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row12Design a ha hb)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n 3.6416726 7.32044) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(87.443 : ℝ)) < |(4 * hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c 3.6416726 7.32044 hRate
  exact classDRow12_measure a ha hb P.positiveDecay
#print axioms row12_measure_of_charge

theorem row13_measure_of_charge (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row13Design a ha hb)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n 3.646599 7.32863) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(89.342 : ℝ)) < |(3 * hurwitzTail2 ((a : ℚ)/5) - 7 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c 3.646599 7.32863 hRate
  exact classDRow13_measure a ha hb P.positiveDecay
#print axioms row13_measure_of_charge

theorem row14_measure_of_charge (s : ℚ) (hs : s = 1/4 ∨ s = 3/4)
    (n : Numbers (row14Design s hs)) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n (3.5943943327) (7.3762276)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(247.841 : ℝ)) < |(if s = 1/4 then 24 * CatalanLambda.Decay.catalanG + 13 * Real.pi ^ 2 / 6 else 24 * CatalanLambda.Decay.catalanG - 13 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c (3.5943943327) (7.3762276) hRate
  exact classDRow14_measure s hs P.positiveDecay
#print axioms row14_measure_of_charge

theorem row16_measure_of_charge {decay rho mu : ℝ}
    (hGap : (26046263697533957/9077059067076000 : ℝ) < decay)
    (hRho : 0 < rho)
    (hMu : rho/(decay-26046263697533957/9077059067076000) < mu)
    (n : Numbers (row16Design )) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n decay rho) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-mu) < |(CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p : ℝ)/q|
 := by
  let P := Banded.Root.solvingCurve_of_charge n c decay rho hRate
  exact classDRow16_measure hGap hRho hMu P.positiveDecay
#print axioms row16_measure_of_charge

theorem row17_measure_of_charge {decay rho mu : ℝ}
    (n : Numbers (row17Design )) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n decay rho)
    (hGap : 145897908879154757255788893341444484464646345930135405534301 /
      46282472257906357620457029896797531608098871779871337776000 < decay)
    (hRho : 0 < rho)
    (hMu : rho / (decay - 145897908879154757255788893341444484464646345930135405534301 /
      46282472257906357620457029896797531608098871779871337776000) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |(riemannZeta 3).re - (p : ℝ) / q| := by
  let P := Banded.Root.solvingCurve_of_charge n c decay rho hRate
  exact classDRow17_measure  P.positiveDecay hGap hRho hMu
#print axioms row17_measure_of_charge

theorem row6_measure_of_charge (s : ℚ) (hs : s=1/3 ∨ s=2/3)
    (n : Numbers (row6Design s 1 hs (by norm_num) (by norm_num))) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n 3.894529 7.0904) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2+(if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c 3.894529 7.0904 hRate
  intro T hT hT1
  apply row6_measure_of_curve s T hs hT hT1
  exact affineSolvingCurve (chiThreeAffinePlane s) 1 T
    ((chiThreeAffinePlane_preservesSupport s 1 hs).mpr (by norm_num))
    ((chiThreeAffinePlane_preservesSupport s T hs).mpr ⟨hT,hT1⟩) _ _ P
#print axioms row6_measure_of_charge

theorem row10_measure_of_charge (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row10Design a 1 ha hb (by norm_num) (by norm_num))) (c : n.ChargeData)
    (hRate : Banded.Root.RateCheck n 3.60144389 7.378336) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| := by
  let P := Banded.Root.solvingCurve_of_charge n c 3.60144389 7.378336 hRate
  intro T hT hT1
  apply row10_measure_of_curve a T ha hb hT hT1
  exact affineSolvingCurve (trigammaFifthsAffinePlane a) 1 T
    ((trigammaFifthsAffinePlane_preservesSupport a 1 ha hb).mpr (by norm_num))
    ((trigammaFifthsAffinePlane_preservesSupport a T ha hb).mpr ⟨hT,hT1⟩) _ _ P

#print axioms row6_all_slopes
#print axioms row10_measure_of_charge
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows

