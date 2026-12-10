module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.PhysicalRows
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.Jets

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

noncomputable def correctedB : ℂ[X] := X*(X-1)
noncomputable def correctedZi : ℂ[X] := X+C Complex.I
noncomputable def correctedD : ℂ[X] := correctedB*correctedZi^2
noncomputable def correctedS {P : Parameters} (_d : AlgebraicData P) : ℂ[X] :=
  -C (b1 P : ℂ)*(X-1)*correctedZi-C (b2 P : ℂ)*X*correctedZi-correctedB
noncomputable def correctedR {P : Parameters} (d : AlgebraicData P) : ℂ[X] :=
  correctedZi*correctedS d
noncomputable def correctedH3 {P : Parameters} (_d : AlgebraicData P) : ℂ[X] :=
  (X+1)*(-C (((a2 P-b2 P : ℝ) : ℂ))*X+C (((2*a3 P+b1 P : ℝ) : ℂ))*(X-1))

noncomputable def correctedInnerPolynomial {P : Parameters} (d : AlgebraicData P) (j : ℕ) : ℂ[X] :=
  ((List.range (5-j)).map (fun r =>
    C (Nat.choose (j+r) j : ℂ)*physicalRows d (j+r)*
      (correctedR d)^r*correctedD^(4-(j+r)))).sum

noncomputable def correctedPolynomial {P : Parameters} (d : AlgebraicData P) (j : ℕ) : ℂ[X] :=
  correctedB^j*correctedInnerPolynomial d j

def rawCorrectedRow {A : Type*} (o : Operations A) (d : NormalizedData A)
    (cs : List (List A)) (j : ℕ) : List A :=
  let z := [o.integer 0,o.integer 1]
  let zm := [o.integer (-1),o.integer 1]
  let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
  let B := Program.multiplyLists o z zm
  let zi2 := Program.multiplyLists o zi zi
  let D := Program.multiplyLists o B zi2
  let R := Program.multiplyLists o zi (addMany o [
    Program.scaleList o (o.neg d.b1) (Program.multiplyLists o zm zi),
    Program.scaleList o (o.neg d.b2) (Program.multiplyLists o z zi),
    Program.scaleList o (o.integer (-1)) B])
  Program.multiplyLists o ((powers o B 4).getD j [])
    (addMany o ((List.range (5-j)).map (fun r =>
      Program.scaleList o (o.integer (Nat.choose (j+r) j))
        (Program.multiplyLists o (cs.getD (j+r) [])
          (Program.multiplyLists o ((powers o R 4).getD r [])
            ((powers o D 4).getD (4-(j+r)) []))))))

theorem corrected_getD {A : Type*} (o : Operations A) (d : NormalizedData A)
    (cs : List (List A)) (j : ℕ) (hj : j<5) :
    (corrected o d cs).getD j []=
      (divideOneMinusPow o 4 ((rawCorrectedRow o d cs j).drop 4)).take 10 := by
  unfold corrected rawCorrectedRow
  rw [List.getD_eq_getElem _ [] (by simpa using hj)]
  simp only [List.getElem_map,List.getElem_range]

theorem physical_coeff_factored {P : Parameters} (d : AlgebraicData P) (i : Fin 5) :
    Fields.Sheets.physicalCoefficients d i=
      (![d.N4Polynomial,-d.N3Polynomial,correctedB*d.N2Polynomial,
        correctedB^2*correctedH3 d,correctedB^3*(X+1)] : Fin 5 → ℂ[X]) i := by
  fin_cases i <;>
    norm_num [Fields.Sheets.physicalCoefficients,correctedB,correctedH3] <;> ring <;> simp

theorem correctedB_degree : correctedB.natDegree=2 := by
  unfold correctedB
  compute_degree <;> norm_num

theorem correctedD_degree : correctedD.natDegree ≤ 4 := by
  unfold correctedD correctedB correctedZi
  compute_degree

theorem correctedR_degree {P : Parameters} (d : AlgebraicData P) : (correctedR d).natDegree ≤ 3 := by
  unfold correctedR correctedS correctedB correctedZi
  compute_degree

theorem correctedInner_degree {P : Parameters} (d : AlgebraicData P)
    (j : ℕ) (hj : j<5) : (correctedInnerPolynomial d j).natDegree ≤ 19-3*j := by
  unfold correctedInnerPolynomial
  apply list_sum_degree_bound
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have hrr : r<5-j := List.mem_range.mp hr
  have hell : j+r<5 := by omega
  have hc := (natDegree_C_mul_le (Nat.choose (j+r) j : ℂ) (physicalRows d (j+r))).trans
    (physicalRows_degree d (j+r) hell)
  have hrb : ((correctedR d)^r).natDegree ≤ 3*r := by
    calc
      ((correctedR d)^r).natDegree ≤ r*(correctedR d).natDegree := natDegree_pow_le
      _≤3*r := by nlinarith [correctedR_degree d]
  have hdb : (correctedD^(4-(j+r))).natDegree ≤ 4*(4-(j+r)) := by
    calc
      (correctedD^(4-(j+r))).natDegree ≤ (4-(j+r))*correctedD.natDegree := natDegree_pow_le
      _≤4*(4-(j+r)) := by nlinarith [correctedD_degree]
  exact (natDegree_mul_le.trans (Nat.add_le_add
    (natDegree_mul_le.trans (Nat.add_le_add hc hrb)) hdb)).trans (by omega)

theorem correctedPolynomial_degree {P : Parameters} (d : AlgebraicData P)
    (j : ℕ) (hj : j<5) : (correctedPolynomial d j).natDegree ≤ 19-j := by
  have hb : (correctedB^j).natDegree ≤ 2*j := by
    calc
      (correctedB^j).natDegree ≤ j*correctedB.natDegree := natDegree_pow_le
      _=2*j := by rw [correctedB_degree]; omega
  exact (natDegree_mul_le.trans (Nat.add_le_add hb (correctedInner_degree d j hj))).trans (by omega)

#print axioms physical_coeff_factored

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
