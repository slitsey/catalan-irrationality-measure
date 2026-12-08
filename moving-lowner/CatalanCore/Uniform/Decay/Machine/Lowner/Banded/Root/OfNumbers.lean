module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.Rows
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Root.RealExists
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Rows
open Filter
open CatalanCore.Uniform.ClassD
open CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Content.Generic.HOL CatalanCore.Uniform.Content.Generic.UR
open CatalanCore CatalanFrames.P6

theorem row1_measure_of_numbers (n : Numbers (row1Design )) 
    (hRate : Banded.Root.RateCheck n (4.33677) (8.0778)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.839 : ℝ)) < |CatalanFrames.P6.chi3L2 - (p : ℝ)/q| := by
  exact row1_measure_of_charge n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row1_measure_of_numbers

theorem row3_measure_of_numbers (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (n : Numbers (row3Design s hs)) 
    (hRate : Banded.Root.RateCheck n (3.71321) (6.87735)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.507 : ℝ)) < |(if s = 1/3 then chi3L2 + Real.pi ^ 2 / 18 else chi3L2 - Real.pi ^ 2 / 18) - (p:ℝ)/q| := by
  exact row3_measure_of_charge s hs n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row3_measure_of_numbers

theorem row4_measure_of_numbers (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (n : Numbers (row4Design s hs)) 
    (hRate : Banded.Root.RateCheck n (3.6598) (6.73196)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.831 : ℝ)) < |(if s = 1/3 then chi3L2 - Real.pi ^ 2 / 27 else chi3L2 + Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  exact row4_measure_of_charge s hs n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row4_measure_of_numbers

theorem row5_measure_of_numbers (s : ℚ) (hs : s = 1/3 ∨ s = 2/3)
    (n : Numbers (row5Design s hs)) 
    (hRate : Banded.Root.RateCheck n (3.65695) (6.695)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(12.047 : ℝ)) < |(if s = 1/3 then chi3L2 + 2 * Real.pi ^ 2 / 27 else chi3L2 - 2 * Real.pi ^ 2 / 27) - (p:ℝ)/q| := by
  exact row5_measure_of_charge s hs n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row5_measure_of_numbers

theorem row6_measure_of_numbers (s : ℚ) (hs : s=1/3 ∨ s=2/3)
    (n : Numbers (row6Design s 1 hs (by norm_num) (by norm_num))) 
    (hRate : Banded.Root.RateCheck n 3.894529 7.0904) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(16.720:ℝ)) < |(chi3L2+(if s=1/3 then (1/9+2*(T:ℝ)/27) else -(1/9+2*(T:ℝ)/27))*Real.pi^2)-(p:ℝ)/q| := by
  exact row6_measure_of_charge s hs n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row6_measure_of_numbers

theorem row7Third_measure_of_numbers (n : Numbers (row7Design (1/3) (Or.inl rfl))) 
    (hRate : Banded.Root.RateCheck n (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (1/6) - (p : ℝ)/q| := by
  exact row7Third_measure_of_charge n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row7Third_measure_of_numbers

theorem row7TwoThirds_measure_of_numbers (n : Numbers (row7Design (2/3) (Or.inr rfl))) 
    (hRate : Banded.Root.RateCheck n (3.77852) (6.983)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(16.614 : ℝ)) < |hurwitzTail2 (5/6) - (p : ℝ)/q| := by
  exact row7TwoThirds_measure_of_charge n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row7TwoThirds_measure_of_numbers

theorem row8_measure_of_numbers (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row8Design a ha hb)) 
    (hRate : Banded.Root.RateCheck n (3.82728) (7.1454)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(15.607 : ℝ)) < |(hurwitzTail2 ((a:ℚ)/5) - CatalanCore.Uniform.Zeta2FirstTale.zeta2) - (p:ℝ)/q| := by
  exact row8_measure_of_charge a ha hb n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row8_measure_of_numbers

theorem row9_measure_of_numbers (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row9Design a ha hb)) 
    (hRate : Banded.Root.RateCheck n (3.60668844) (7.3776036)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(414.642 : ℝ)) < |(hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2 / 2) - (p:ℝ)/q| := by
  exact row9_measure_of_charge a ha hb n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row9_measure_of_numbers

theorem row10_measure_of_numbers (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row10Design a 1 ha hb (by norm_num) (by norm_num))) 
    (hRate : Banded.Root.RateCheck n 3.60144389 7.378336) :
    ∀ (T : ℚ),T≠0 → T≠-1 → ∀ᶠ q : ℕ in atTop,∀ p : ℤ,
      (q:ℝ)^(-(669.271:ℝ)) < |(hurwitzTail2 ((a:ℚ)/5)+((T:ℝ)/3-1/6)*Real.pi^2)-(p:ℝ)/q| := by
  exact row10_measure_of_charge a ha hb n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row10_measure_of_numbers

theorem row12_measure_of_numbers (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row12Design a ha hb)) 
    (hRate : Banded.Root.RateCheck n 3.6416726 7.32044) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(87.443 : ℝ)) < |(4 * hurwitzTail2 ((a : ℚ)/5) - Real.pi ^ 2) - (p:ℝ)/q| := by
  exact row12_measure_of_charge a ha hb n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row12_measure_of_numbers

theorem row13_measure_of_numbers (a : ℕ) (ha : 1≤a) (hb : a≤4)
    (n : Numbers (row13Design a ha hb)) 
    (hRate : Banded.Root.RateCheck n 3.646599 7.32863) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(89.342 : ℝ)) < |(3 * hurwitzTail2 ((a : ℚ)/5) - 7 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  exact row13_measure_of_charge a ha hb n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row13_measure_of_numbers

theorem row14_measure_of_numbers (s : ℚ) (hs : s = 1/4 ∨ s = 3/4)
    (n : Numbers (row14Design s hs)) 
    (hRate : Banded.Root.RateCheck n (3.5943943327) (7.3762276)) :
    ∀ᶠ q : ℕ in atTop, ∀ p : ℤ,
      (q : ℝ)^(-(247.841 : ℝ)) < |(if s = 1/4 then 24 * CatalanLambda.Decay.catalanG + 13 * Real.pi ^ 2 / 6 else 24 * CatalanLambda.Decay.catalanG - 13 * Real.pi ^ 2 / 6) - (p:ℝ)/q| := by
  exact row14_measure_of_charge s hs n (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row14_measure_of_numbers

theorem row16_measure_of_numbers (n : Numbers row16Design)
    (hRate : Banded.Root.RateCheck n 3.9528974 6.3858148) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(5.895:ℝ)) < |CatalanCore.Uniform.Zeta2FirstTale.zeta2-(p:ℝ)/q| := by
  exact row16_measure_of_charge (by norm_num) (by norm_num) (by norm_num) n
    (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n))) hRate
#print axioms row16_measure_of_numbers

theorem row17_measure_of_numbers (n : Numbers row17Design)
    (hRate : Banded.Root.RateCheck n 4.3244433 6.6269165) :
    ∀ᶠ q : ℕ in atTop,∀ p : ℤ,(q:ℝ)^(-(5.654:ℝ)) < |(riemannZeta 3).re-(p:ℝ)/q| := by
  exact row17_measure_of_charge n
    (Banded.Root.charge_of_real n (Banded.Root.selectPair n) (Banded.Root.realData n (Banded.Root.selectPair n)))
    hRate (by norm_num) (by norm_num) (by norm_num)
#print axioms row17_measure_of_numbers
end CatalanCore.Uniform.Decay.Machine.Lowner.Rows
