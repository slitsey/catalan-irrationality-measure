module

public import CatalanCore.Uniform.Content.Generic.HOL.TranslatedArmDesign

@[expose] public section

set_option autoImplicit false
set_option backward.privateInPublic true
set_option backward.privateInPublic.warn false

namespace CatalanCore.Uniform.ClassD

open Content.Generic.HOL

/-- Convert the record's rank coordinates to the HOL total-size mode. -/
private def rankArm (terms : List (ℚ × ℕ × ℚ)) (suffix : ℚ)
    (moves : List (ℚ × ℚ)) (stride : ℕ) : TranslatedArmDesign :=
  { terms := terms
    modes := [⟨suffix / (1 + suffix), moves.map fun a => (a.1, a.2 / (1 + suffix))⟩]
    stride := stride
    depth := 1 }

private def simplePair (s t : ℚ) : List (ℚ × ℕ × ℚ) :=
  [(s, 1, 1), (t, 1, -1)]

private def simpleTriple (s a b c : ℚ) : List (ℚ × ℕ × ℚ) :=
  [(s, 1, a), (1/2, 1, b), (1, 1, c)]

/-- L1 row 1. The L(2,χ₋₃) design on its physical rank stride. -/
def chi3PureTranslatedArm : TranslatedArmDesign :=
  rankArm (simpleTriple (2/3) (-2/9) (1/3) (-1/9)) (27/160)
    [(1/2, 13/180), (1, 12/91)] 131040

/-- L1 row 2, for the shifts 1/3 and 2/3. -/
def chiThreeShiftPi2Over9Arm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simplePair s 1) (6032/59160) [(1, 15045/59160)] 59160

/-- L1 row 3, for the shifts 1/3 and 2/3. -/
def chiThreeShiftPi2Over18Arm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple s 4 (-3) (-1)) (7/87) [(1/2, 15/236), (1, 15/118)] 20532

/-- L1 row 4, for the shifts 1/3 and 2/3. -/
def chiThreeShiftPi2Over27Arm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple s 1 (-2) 1) (7/87) [(1/2, 2/63), (1, 15/118)] 215586

/-- L1 row 5, for the shifts 1/3 and 2/3. -/
def chiThreeShiftTwoPi2Over27Arm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple s 2 (-1) (-1)) (7/87) [(1/2, 2/63), (1, 15/118)] 215586

/-- L1 row 6. The mixed chi-three plane, with the reflected shift for the chosen direction. -/
def chiThreePi2PlaneArm (s slope : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple s 1 slope (-1-slope)) (7/64) [(1/2, 13/238), (1, 13/96)] 22848

/-- L1 row 7. The sixths have shifts 1/3 and 2/3 in the increment. -/
def trigammaSixthsArm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple s 10 (-3) (-7)) (5/54) [(1/2, 6/119), (1, 36/251)] 1612926

/-- L1 row 8, for numerators 1 through 4. -/
def trigammaFifthsSubZeta2Arm (a : ℕ) : TranslatedArmDesign :=
  rankArm (simplePair ((a : ℚ)/5) 1) (13/164) [(1, 9/43)] 7052

/-- L1 row 9, for numerators 1 through 4. -/
def trigammaFifthsSubHalfPi2Arm (a : ℕ) : TranslatedArmDesign :=
  rankArm (simplePair ((a : ℚ)/5) (1/2)) (5/78) [(1/2, 12/253)] 19734

/-- L1 row 10. The mixed fifths plane, for numerators 1 through 4. -/
def trigammaFifthsPi2PlaneArm (a : ℕ) (slope : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple ((a : ℚ)/5) 1 slope (-1-slope)) (1/16)
    [(1/2, 5/98), (1, 16/113)] 88592

/-- L1 row 11, for numerators 1 through 6. -/
def trigammaSeventhsSubZeta2Arm (a : ℕ) : TranslatedArmDesign :=
  rankArm (simplePair ((a : ℚ)/7) 1) (1/14) [(1, 45/211)] 2954

/-- L1 row 12, with one C5 geometry for every numerator. -/
def c5TranslatedArm (a : ℕ) : TranslatedArmDesign :=
  let terms := simpleTriple ((a : ℚ)/5) 4 (-1) (-3)
  rankArm terms (1/14) [(1/2, 1/25), (1, 1/7)] 350

/-- L1 row 13, with one C5b geometry for every numerator. -/
def c5bTranslatedArm (a : ℕ) : TranslatedArmDesign :=
  let terms := simpleTriple ((a : ℚ)/5) 3 (-2) (-1)
  rankArm terms (1/14) [(1/2, 5/116), (1, 1/7)] 812

/-- L1 row 14, on the two quarter-shift realizations of K*. -/
def kstarTranslatedArm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simpleTriple s 3 (-1) (-2)) (14/213) [(1/2, 7/211), (1, 4/27)] 808974

/-- L1 row 15, for the shifts 1/4 and 3/4. -/
def catalanShiftFivePi2Over48Arm (s : ℚ) : TranslatedArmDesign :=
  rankArm (simplePair s 1) (13/147) [(1, 1/5)] 1470

/-- L1 row 16. The translated zeta-two axis used in the exact HOL guide. -/
def zeta2TranslatedArm : TranslatedArmDesign :=
  { terms := simplePair (1/2) 1
    modes := [⟨159/1504, [(1, 23653/177472)]⟩]
    stride := 158710
    depth := 1 }

/-- L1 row 17. The translated zeta-three axis used in the exact HOL guide. -/
def zeta3TranslatedArm : TranslatedArmDesign :=
  { terms := [(1, 2, -1)]
    modes := [⟨73/576, [(1, 25/288)]⟩]
    stride := 1006
    depth := 1 }

/-- L1 row 18. The opened mixed zeta-three and pi-squared plane. -/
def zeta3Pi2PlaneArm (slope : ℚ) : TranslatedArmDesign :=
  { terms := [(1/2, 1, -slope), (1, 1, slope), (1, 2, -1)]
    modes := [⟨247/3456, [(1, 425/6858)]⟩]
    stride := 815086
    depth := 1 }

/-- L1 row 19. The opened zeta-three and pi-to-the-fourth plane, including its fourth-power axis. -/
def zeta3Pi4PlaneArm (slope : ℚ) : TranslatedArmDesign :=
  { terms := [(1, 2, -slope), (1, 3, 2)]
    modes := [⟨13/213, [(1, 1600/35571)]⟩]
    stride := 33400
    depth := 1 }

end CatalanCore.Uniform.ClassD
