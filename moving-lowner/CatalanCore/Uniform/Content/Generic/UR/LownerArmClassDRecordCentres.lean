module

public import CatalanCore.Uniform.Content.Generic.UR.LownerArmClassDNamedCentre
public import CatalanCore.Uniform.Bank.Plane1.Frame
public import CatalanCore.Uniform.Bank.Fourths.Frame
public import CatalanCore.Uniform.Decay.Class.Zeta2FirstTale

@[expose] public section

set_option autoImplicit false

namespace CatalanCore.Uniform.ClassD

open CatalanCore CatalanFrames.P6
open CatalanCore.Uniform.Bank.Plane1
open CatalanCore.Uniform.Zeta2FirstTale (zeta2)
open CatalanLambda.Decay (catalanG)
open CatalanCore.Uniform.Content.Generic.HOL

private theorem hurwitz_quarter_pi : hurwitzTail2 (1 / 4) = Real.pi ^ 2 + 8 * catalanG := by
  have h := CatalanFrames.LambdaMirror.const_eq
  change (∑ i : Fin 2, ((![1, -1] i : ℤ) : ℝ) *
    hurwitzTail2 (![1 / 4, 1] i)) / ((16 : ℚ) : ℝ) =
      catalanG / 2 + 5 * Real.pi ^ 2 / 96 at h
  rw [Fin.sum_univ_two] at h
  norm_num [hurwitz_one_pi] at h
  linarith

private theorem hurwitz_three_quarters_pi : hurwitzTail2 (3 / 4) = Real.pi ^ 2 - 8 * catalanG := by
  have h := CatalanFrames.Lambda.const_eq
  change (∑ i : Fin 2, ((![-1, 1] i : ℤ) : ℝ) *
    hurwitzTail2 (![3 / 4, 1] i)) / ((16 : ℚ) : ℝ) =
      catalanG / 2 - 5 * Real.pi ^ 2 / 96 at h
  rw [Fin.sum_univ_two] at h
  norm_num [hurwitz_one_pi] at h
  linarith

private theorem hurwitz_twice (s : ℚ) (hs : 0 < s) :
    4 * hurwitzTail2 s = hurwitzTail2 (s / 2) + hurwitzTail2 ((s + 1) / 2) := by
  let f (k : ℕ) := (1 : ℝ) / ((k : ℝ) + (s : ℝ)) ^ 2
  have hs' : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hs
  have hf : Summable f := CatalanLambda.Decay.summable_inv_sq_add (s : ℝ) hs'
  have h := tsum_even_add_odd (f := f)
    (hf.comp_injective CatalanLambda.Decay.inj2) (hf.comp_injective CatalanLambda.Decay.inj2s)
  have he (k : ℕ) : f (2*k) =
      (1 / 4 : ℝ) * (1 / ((k : ℝ) + ((s / 2 : ℚ) : ℝ)) ^ 2) := by
    dsimp [f]
    push_cast
    have hpos : (k : ℝ) + (s : ℝ) / 2 ≠ 0 := by positivity
    have heq : 2 * (k : ℝ) + (s : ℝ) = 2 * ((k : ℝ) + (s : ℝ) / 2) := by ring
    rw [heq]
    field_simp
    ; ring
  have ho (k : ℕ) : f (2*k+1) =
      (1 / 4 : ℝ) * (1 / ((k : ℝ) + (((s+1) / 2 : ℚ) : ℝ)) ^ 2) := by
    dsimp [f]
    push_cast
    have hpos : (k : ℝ) + ((s : ℝ) + 1) / 2 ≠ 0 := by positivity
    have heq : 2 * (k : ℝ) + 1 + (s : ℝ) = 2 * ((k : ℝ) + ((s : ℝ) + 1) / 2) := by ring
    rw [heq]
    field_simp
    ; ring
  rw [tsum_congr he, tsum_congr ho, tsum_mul_left, tsum_mul_left] at h
  change (1 / 4 : ℝ) * hurwitzTail2 (s / 2) +
    (1 / 4 : ℝ) * hurwitzTail2 ((s + 1) / 2) = hurwitzTail2 s at h
  linarith

private theorem hurwitz_sixth_series :
    hurwitzTail2 (1/6) = 4 * hurwitzTail2 (1/3) - hurwitzTail2 (2/3) := by
  have h := hurwitz_twice (1/3) (by norm_num)
  rw [show (1/3 : ℚ) / 2 = 1/6 by norm_num,
    show ((1/3 : ℚ) + 1) / 2 = 2/3 by norm_num] at h
  linarith

private theorem hurwitz_five_sixths_series :
    hurwitzTail2 (5/6) = 4 * hurwitzTail2 (2/3) - hurwitzTail2 (1/3) := by
  have h := hurwitz_twice (2/3) (by norm_num)
  rw [show (2/3 : ℚ) / 2 = 1/3 by norm_num,
    show ((2/3 : ℚ) + 1) / 2 = 5/6 by norm_num] at h
  linarith

private theorem centre_of_collected {D : TranslatedArmDesign} (data : ArmOrderOneCarrierData D)
    {ts : List (ℚ × ℕ × ℚ)} (ht : D.collectedTerms = ts)
    (hSimple : ∀ t ∈ ts, t.2.1 = 1) :
    (armOrderOneCarrier D data).centre =
      (ts.map fun t => (t.2.2 : ℝ) * hurwitzTail2 t.1).sum := by
  have h : ∀ t ∈ D.collectedTerms, t.2.1 = 1 := by rw [ht]; exact hSimple
  rw [armOrderOneCarrier_centre D data h, ht]

theorem chiThreeShiftPi2Over9_centre (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (data : ArmOrderOneCarrierData (chiThreeShiftPi2Over9Arm s)) :
    (armOrderOneCarrier (chiThreeShiftPi2Over9Arm s) data).centre =
      ((if s = 1/3 then 9/2 else -9/2 : ℚ) : ℝ) *
        (if s = 1/3 then chi3L2 + Real.pi ^ 2 / 9 else chi3L2 - Real.pi ^ 2 / 9) := by
  have ht : (chiThreeShiftPi2Over9Arm s).collectedTerms = [(s, 1, 1), (1, 1, -1)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  all_goals norm_num [hurwitz_third_pi, hurwitz_two_thirds_pi,
        hurwitz_half_pi, hurwitz_one_pi] ; ring


theorem chiThreeShiftPi2Over18_centre (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (data : ArmOrderOneCarrierData (chiThreeShiftPi2Over18Arm s)) :
    (armOrderOneCarrier (chiThreeShiftPi2Over18Arm s) data).centre =
      ((if s = 1/3 then 18 else -18 : ℚ) : ℝ) *
        (if s = 1/3 then chi3L2 + Real.pi ^ 2 / 18 else chi3L2 - Real.pi ^ 2 / 18) := by
  have ht : (chiThreeShiftPi2Over18Arm s).collectedTerms = [(s, 1, 4), (1/2, 1, -3), (1, 1, -1)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  all_goals norm_num [hurwitz_third_pi, hurwitz_two_thirds_pi,
        hurwitz_half_pi, hurwitz_one_pi] ; ring


theorem chiThreeShiftPi2Over27_centre (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (data : ArmOrderOneCarrierData (chiThreeShiftPi2Over27Arm s)) :
    (armOrderOneCarrier (chiThreeShiftPi2Over27Arm s) data).centre =
      ((if s = 1/3 then 9/2 else -9/2 : ℚ) : ℝ) *
        (if s = 1/3 then chi3L2 - Real.pi ^ 2 / 27 else chi3L2 + Real.pi ^ 2 / 27) := by
  have ht : (chiThreeShiftPi2Over27Arm s).collectedTerms = [(s, 1, 1), (1/2, 1, -2), (1, 1, 1)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  all_goals norm_num [hurwitz_third_pi, hurwitz_two_thirds_pi,
        hurwitz_half_pi, hurwitz_one_pi] ; ring


theorem chiThreeShiftTwoPi2Over27_centre (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (data : ArmOrderOneCarrierData (chiThreeShiftTwoPi2Over27Arm s)) :
    (armOrderOneCarrier (chiThreeShiftTwoPi2Over27Arm s) data).centre =
      ((if s = 1/3 then 9 else -9 : ℚ) : ℝ) *
        (if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) := by
  have ht : (chiThreeShiftTwoPi2Over27Arm s).collectedTerms = [(s, 1, 2), (1/2, 1, -1), (1, 1, -1)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  all_goals norm_num [hurwitz_third_pi, hurwitz_two_thirds_pi,
        hurwitz_half_pi, hurwitz_one_pi] ; ring


theorem trigammaSixths_centre (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (data : ArmOrderOneCarrierData (trigammaSixthsArm s)) :
    (armOrderOneCarrier (trigammaSixthsArm s) data).centre =
      ((2 : ℚ) : ℝ) *
        (hurwitzTail2 (if s = 1/3 then 1/6 else 5/6)) := by
  have ht : (trigammaSixthsArm s).collectedTerms = [(s, 1, 10), (1/2, 1, -3), (1, 1, -7)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  · rw [ite_eq_left (by rfl), hurwitz_sixth_series, hurwitz_third_pi, hurwitz_two_thirds_pi,
      hurwitz_half_pi, hurwitz_one_pi]
    norm_num ; ring
  · rw [ite_eq_right (by norm_num : (2/3 : ℚ) ≠ 1/3), hurwitz_five_sixths_series,
      hurwitz_third_pi, hurwitz_two_thirds_pi, hurwitz_half_pi, hurwitz_one_pi]
    norm_num ; ring


theorem trigammaFifthsSubZeta2_centre (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4)
    (data : ArmOrderOneCarrierData (trigammaFifthsSubZeta2Arm a)) :
    (armOrderOneCarrier (trigammaFifthsSubZeta2Arm a) data).centre =
      ((1 : ℚ) : ℝ) *
        (hurwitzTail2 ((a : ℚ)/5) - zeta2) := by
  have ht : (trigammaFifthsSubZeta2Arm a).collectedTerms = [((a : ℚ)/5, 1, 1), (1, 1, -1)] := by
    interval_cases a <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hurwitz_half_pi, hurwitz_one_pi, zeta2] ; ring


theorem trigammaFifthsSubHalfPi2_centre (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4)
    (data : ArmOrderOneCarrierData (trigammaFifthsSubHalfPi2Arm a)) :
    (armOrderOneCarrier (trigammaFifthsSubHalfPi2Arm a) data).centre =
      ((1 : ℚ) : ℝ) *
        (hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2 / 2) := by
  have ht : (trigammaFifthsSubHalfPi2Arm a).collectedTerms = [((a : ℚ)/5, 1, 1), (1/2, 1, -1)] := by
    interval_cases a <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hurwitz_half_pi, hurwitz_one_pi, zeta2] ; ring


theorem trigammaSeventhsSubZeta2_centre (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 6)
    (data : ArmOrderOneCarrierData (trigammaSeventhsSubZeta2Arm a)) :
    (armOrderOneCarrier (trigammaSeventhsSubZeta2Arm a) data).centre =
      ((1 : ℚ) : ℝ) *
        (hurwitzTail2 ((a : ℚ)/7) - zeta2) := by
  have ht : (trigammaSeventhsSubZeta2Arm a).collectedTerms = [((a : ℚ)/7, 1, 1), (1, 1, -1)] := by
    interval_cases a <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hurwitz_half_pi, hurwitz_one_pi, zeta2] ; ring


theorem fourTrigammaFifthsSubPi2_centre (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4)
    (data : ArmOrderOneCarrierData (c5TranslatedArm a)) :
    (armOrderOneCarrier (c5TranslatedArm a) data).centre =
      ((1 : ℚ) : ℝ) *
        (4 * hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2) := by
  have ht : (c5TranslatedArm a).collectedTerms = [((a : ℚ)/5, 1, 4), (1/2, 1, -1), (1, 1, -3)] := by
    interval_cases a <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hurwitz_half_pi, hurwitz_one_pi, zeta2] ; ring


theorem threeTrigammaFifthsSubSevenPi2Over6_centre (a : ℕ) (ha : 1 ≤ a) (hb : a ≤ 4)
    (data : ArmOrderOneCarrierData (c5bTranslatedArm a)) :
    (armOrderOneCarrier (c5bTranslatedArm a) data).centre =
      ((1 : ℚ) : ℝ) *
        (3 * hurwitzTail2 ((a : ℚ)/5) - 7 * Real.pi ^ 2 / 6) := by
  have ht : (c5bTranslatedArm a).collectedTerms = [((a : ℚ)/5, 1, 3), (1/2, 1, -2), (1, 1, -1)] := by
    interval_cases a <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hurwitz_half_pi, hurwitz_one_pi, zeta2] ; ring


theorem catalanTwentyFourShiftThirteenPi2Over6_centre (s : ℚ) (hs : s = 1/4 ∨ s = 3/4)
    (data : ArmOrderOneCarrierData (kstarTranslatedArm s)) :
    (armOrderOneCarrier (kstarTranslatedArm s) data).centre =
      ((if s = 1/4 then 1 else -1 : ℚ) : ℝ) *
        (if s = 1/4 then 24 * catalanG + 13 * Real.pi ^ 2 / 6 else 24 * catalanG - 13 * Real.pi ^ 2 / 6) := by
  have ht : (kstarTranslatedArm s).collectedTerms = [(s, 1, 3), (1/2, 1, -1), (1, 1, -2)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  all_goals norm_num [hurwitz_quarter_pi, hurwitz_three_quarters_pi,
        hurwitz_half_pi, hurwitz_one_pi] ; ring


theorem catalanShiftFivePi2Over48_centre (s : ℚ) (hs : s = 1/4 ∨ s = 3/4)
    (data : ArmOrderOneCarrierData (catalanShiftFivePi2Over48Arm s)) :
    (armOrderOneCarrier (catalanShiftFivePi2Over48Arm s) data).centre =
      ((if s = 1/4 then 8 else -8 : ℚ) : ℝ) *
        (if s = 1/4 then catalanG + 5 * Real.pi ^ 2 / 48 else catalanG - 5 * Real.pi ^ 2 / 48) := by
  have ht : (catalanShiftFivePi2Over48Arm s).collectedTerms = [(s, 1, 1), (1, 1, -1)] := by
    rcases hs with hs | hs <;> subst s <;> decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  rcases hs with hs | hs <;> subst s
  all_goals norm_num [hurwitz_quarter_pi, hurwitz_three_quarters_pi,
        hurwitz_half_pi, hurwitz_one_pi] ; ring


theorem zeta2Translated_centre 
    (data : ArmOrderOneCarrierData zeta2TranslatedArm) :
    (armOrderOneCarrier zeta2TranslatedArm data).centre =
      ((2 : ℚ) : ℝ) *
        (zeta2) := by
  have ht : (zeta2TranslatedArm).collectedTerms = [(1/2, 1, 1), (1, 1, -1)] := by
    decide +kernel
  rw [centre_of_collected data ht (by simp)]
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  norm_num [hurwitz_half_pi, hurwitz_one_pi, zeta2] ; ring


#print axioms chiThreeShiftPi2Over9_centre
#print axioms chiThreeShiftPi2Over18_centre
#print axioms chiThreeShiftPi2Over27_centre
#print axioms chiThreeShiftTwoPi2Over27_centre
#print axioms trigammaSixths_centre
#print axioms trigammaFifthsSubZeta2_centre
#print axioms trigammaFifthsSubHalfPi2_centre
#print axioms trigammaSeventhsSubZeta2_centre
#print axioms fourTrigammaFifthsSubPi2_centre
#print axioms threeTrigammaFifthsSubSevenPi2Over6_centre
#print axioms catalanTwentyFourShiftThirteenPi2Over6_centre
#print axioms catalanShiftFivePi2Over48_centre
#print axioms zeta2Translated_centre

end CatalanCore.Uniform.ClassD
