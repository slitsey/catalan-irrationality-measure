module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Rows.Types
public import CatalanCore.Uniform.Root.ClassDRow1Measure
public import CatalanCore.Uniform.Root.ClassDRow3Measure
public import CatalanCore.Uniform.Root.ClassDRow4Measure
public import CatalanCore.Uniform.Root.ClassDRow5Measure
public import CatalanCore.Uniform.Root.ClassDRow7Measure
public import CatalanCore.Uniform.Root.ClassDRow8Measure
public import CatalanCore.Uniform.Root.ClassDRow9Measure
public import CatalanCore.Uniform.Root.ClassDRow12Measure
public import CatalanCore.Uniform.Root.ClassDRow13Measure
public import CatalanCore.Uniform.Root.ClassDRow14Measure
public import CatalanCore.Uniform.Root.ClassDRow16Measure
public import CatalanCore.Uniform.Root.ClassDRow17Measure
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6

noncomputable abbrev row1Design  : ClassDRationalDesign :=
  armRationalCarrier chi3PureTranslatedArm chi3PureCarrier_covers chi3PureCarrier_lattice

theorem row1_measure_of_curve (P : SolvingCurve (row1Design ) (4.33677) (8.0778)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.839 : ℝ)) < |CatalanFrames.P6.chi3L2 - (p : ℝ)/q| := by
  exact classDRow1_measure  P.positiveDecay

#print axioms row1_measure_of_curve

noncomputable abbrev row3Design (s : ℚ) (hs : s=1/3 ∨ s=2/3) : ClassDRationalDesign :=
  orderOneDesign (chiThreeShiftPi2Over18Arm s) (chiThreeShiftPi2Over18CarrierData s hs)

theorem row3_measure_of_curve (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (P : SolvingCurve (row3Design s hs) (3.71321) (6.87735)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.507 : ℝ)) < |(if s = 1/3 then chi3L2 + Real.pi ^ 2 / 18 else chi3L2 - Real.pi ^ 2 / 18) - (p:ℝ)/q| := by
  exact classDRow3_measure s hs P.positiveDecay

#print axioms row3_measure_of_curve

noncomputable abbrev row4Design (s : ℚ) (hs : s=1/3 ∨ s=2/3) : ClassDRationalDesign :=
  orderOneDesign (chiThreeShiftPi2Over27Arm s) (chiThreeShiftPi2Over27CarrierData s hs)

theorem row4_measure_of_curve (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (P : SolvingCurve (row4Design s hs) (3.6598) (6.73196)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.831 : ℝ)) < |(if s = 1/3 then chi3L2 - Real.pi ^ 2 / 27 else chi3L2 + Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  exact classDRow4_measure s hs P.positiveDecay

#print axioms row4_measure_of_curve

noncomputable abbrev row5Design (s : ℚ) (hs : s=1/3 ∨ s=2/3) : ClassDRationalDesign :=
  orderOneDesign (chiThreeShiftTwoPi2Over27Arm s) (chiThreeShiftTwoPi2Over27CarrierData s hs)

theorem row5_measure_of_curve (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (P : SolvingCurve (row5Design s hs) (3.65695) (6.695)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.047 : ℝ)) < |(if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  exact classDRow5_measure s hs P.positiveDecay

#print axioms row5_measure_of_curve

noncomputable abbrev row7Design (s : ℚ) (hs : s=1/3 ∨ s=2/3) : ClassDRationalDesign :=
  orderOneDesign (trigammaSixthsArm s) (trigammaSixthsCarrierData s hs)

theorem row7Third_measure_of_curve (P : SolvingCurve (row7Design (1/3) (Or.inl rfl)) (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| := by
  exact classDRow7Third_measure  P.positiveDecay

#print axioms row7Third_measure_of_curve

theorem row7TwoThirds_measure_of_curve (P : SolvingCurve (row7Design (2/3) (Or.inr rfl)) (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| := by
  exact classDRow7TwoThirds_measure  P.positiveDecay

#print axioms row7TwoThirds_measure_of_curve

noncomputable abbrev row8Design (a : ℕ) (ha : 1≤a) (hb : a≤4) : ClassDRationalDesign :=
  orderOneDesign (trigammaFifthsSubZeta2Arm a) (trigammaFifthsSubZeta2CarrierData a ha hb)

theorem row8_measure_of_curve (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (P : SolvingCurve (row8Design a ha hb) (3.82728) (7.1454)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.607 : ℝ)) < |(hurwitzTail2 ((a:ℚ)/5) - CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p:ℝ)/q| := by
  exact classDRow8_measure a ha hb P.positiveDecay

#print axioms row8_measure_of_curve

noncomputable abbrev row9Design (a : ℕ) (ha : 1≤a) (hb : a≤4) : ClassDRationalDesign :=
  orderOneDesign (trigammaFifthsSubHalfPi2Arm a) (trigammaFifthsSubHalfPi2CarrierData a ha hb)

theorem row9_measure_of_curve (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (P : SolvingCurve (row9Design a ha hb) (3.60668844) (7.3776036)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(414.642 : ℝ)) < |(hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2 / 2) - (p:ℝ)/q| := by
  exact classDRow9_measure a ha hb P.positiveDecay

#print axioms row9_measure_of_curve

noncomputable abbrev row12Design (a : ℕ) (ha : 1≤a) (hb : a≤4) : ClassDRationalDesign :=
  orderOneDesign (c5TranslatedArm a) (fourTrigammaFifthsSubPi2CarrierData a ha hb)

theorem row12_measure_of_curve (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (P : SolvingCurve (row12Design a ha hb) 3.6416726 7.32044) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(87.443 : ℝ)) < |(4 * hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2) - (p:ℝ)/q| := by
  exact classDRow12_measure a ha hb P.positiveDecay

#print axioms row12_measure_of_curve

noncomputable abbrev row13Design (a : ℕ) (ha : 1≤a) (hb : a≤4) : ClassDRationalDesign :=
  orderOneDesign (c5bTranslatedArm a) (threeTrigammaFifthsSubSevenPi2Over6CarrierData a ha hb)

theorem row13_measure_of_curve (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (P : SolvingCurve (row13Design a ha hb) 3.646599 7.32863) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(89.342 : ℝ)) < |(3 * hurwitzTail2 ((a : ℚ)/5) - 7 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  exact classDRow13_measure a ha hb P.positiveDecay

#print axioms row13_measure_of_curve

noncomputable abbrev row14Design (s : ℚ) (hs : s=1/4 ∨ s=3/4) : ClassDRationalDesign :=
  orderOneDesign (kstarTranslatedArm s) (catalanTwentyFourShiftThirteenPi2Over6CarrierData s hs)

theorem row14_measure_of_curve (s : ℚ) (hs : s = 1/4 ∨ s = 3/4)
    (P : SolvingCurve (row14Design s hs) (3.5943943327) (7.3762276)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(247.841 : ℝ)) < |(if s = 1/4 then 24 * CatalanLambda.Decay.catalanG + 13 * Real.pi ^ 2 / 6 else 24 * CatalanLambda.Decay.catalanG - 13 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  exact classDRow14_measure s hs P.positiveDecay

#print axioms row14_measure_of_curve

noncomputable abbrev row16Design  : ClassDRationalDesign :=
  orderOneDesign (zeta2TranslatedArm) (zeta2TranslatedCarrierData)

theorem row16_measure_of_curve {decay rho mu : ℝ}
    (hGap : (26046263697533957/9077059067076000 : ℝ) < decay)
    (hRho : 0 < rho)
    (hMu : rho/(decay-26046263697533957/9077059067076000) < mu)
    (P : SolvingCurve (row16Design ) decay rho) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ, (q : ℝ)^(-mu) < |(CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p : ℝ)/q|
 := by
  exact classDRow16_measure hGap hRho hMu P.positiveDecay

#print axioms row16_measure_of_curve

noncomputable abbrev row17Design  : ClassDRationalDesign :=
  armRationalCarrier zeta3TranslatedArm zeta3Higher_covers zeta3Higher_lattice

theorem row17_measure_of_curve {decay rho mu : ℝ}
    (P : SolvingCurve (row17Design ) decay rho)
    (hGap : 145897908879154757255788893341444484464646345930135405534301 /
      46282472257906357620457029896797531608098871779871337776000 < decay)
    (hRho : 0 < rho)
    (hMu : rho / (decay - 145897908879154757255788893341444484464646345930135405534301 /
      46282472257906357620457029896797531608098871779871337776000) < mu) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ) ^ (-mu) < |(riemannZeta 3).re - (p : ℝ) / q| := by
  exact classDRow17_measure  P.positiveDecay hGap hRho hMu

#print axioms row17_measure_of_curve

end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
