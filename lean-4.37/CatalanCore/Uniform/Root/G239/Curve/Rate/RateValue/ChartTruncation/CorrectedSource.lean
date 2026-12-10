module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.CorrectedModel

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_rawCorrectedRow {P : Parameters} (d : AlgebraicData P) (bases : Powers)
    (ha : bases.a=2) (x : ℂ) (j : ℕ) (hj : j<5) :
    hornerPolynomial (rawCorrectedRow (scalarOperations bases x) (algebraicNormalized P)
      (Program.sourceCoefficients (scalarOperations bases x) (algebraicNormalized P)
        (d.v 0) (d.v 1) (d.v 2) (d.v 3)) j)=correctedPolynomial d j := by
  let o := scalarOperations bases x
  let z := [o.integer 0,o.integer 1]
  let zm := [o.integer (-1),o.integer 1]
  let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
  let B := Program.multiplyLists o z zm
  let D := Program.multiplyLists o B (Program.multiplyLists o zi zi)
  let R := Program.multiplyLists o zi (addMany o [
    Program.scaleList o (o.neg (b1 P : ℂ)) (Program.multiplyLists o zm zi),
    Program.scaleList o (o.neg (b2 P : ℂ)) (Program.multiplyLists o z zi),
    Program.scaleList o (o.integer (-1)) B])
  let cs := Program.sourceCoefficients o (algebraicNormalized P) (d.v 0) (d.v 1) (d.v 2) (d.v 3)
  have hI : o.constant (0,1) ⟨0,0,0,0⟩=Complex.I := by
    simp [o,scalarOperations,Powers.value,GaussianInt.toComplex_def']
  have hz : hornerPolynomial z=X := by simp [z,o,scalar_integer,hornerPolynomial]
  have hzm : hornerPolynomial zm=X-1 := by simp [zm,o,scalar_integer,hornerPolynomial] <;> ring
  have hzi : hornerPolynomial zi=correctedZi := by
    simp [zi,hI,o,scalar_integer,hornerPolynomial,correctedZi,add_comm]
  have hB : hornerPolynomial B=correctedB := by
    dsimp only [B]
    rw [scalar_multiplyLists,hz,hzm]
    rfl
  have hD : hornerPolynomial D=correctedD := by
    dsimp only [D]
    rw [scalar_multiplyLists,hB,scalar_multiplyLists,hzi]
    simp only [correctedD,pow_two]
  have hR : hornerPolynomial R=correctedR d := by
    dsimp only [R]
    rw [scalar_multiplyLists,scalar_addMany]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    rw [scalar_scaleList,scalar_scaleList,scalar_scaleList]
    rw [scalar_multiplyLists,scalar_multiplyLists]
    simp only [hzi,hzm,hz,hB,scalar_integer]
    have hneg (v : ℂ) : o.neg v= -v := rfl
    have hi : o.integer (-1)=(-1:ℂ) := by simpa only [Int.cast_neg,Int.cast_one] using scalar_integer bases x (-1)
    simp only [hneg,hi]
    change correctedZi*(C (-(b1 P:ℂ))*((X-1)*correctedZi)+
      (C (-(b2 P:ℂ))*(X*correctedZi)+(C (-1)*correctedB+0)))=correctedR d
    unfold correctedR correctedS
    simp only [map_neg,map_one]
    ring
  change hornerPolynomial (Program.multiplyLists o ((powers o B 4).getD j [])
    (addMany o ((List.range (5-j)).map (fun r =>
      Program.scaleList o (o.integer (Nat.choose (j+r) j))
        (Program.multiplyLists o (cs.getD (j+r) [])
          (Program.multiplyLists o ((powers o R 4).getD r [])
            ((powers o D 4).getD (4-(j+r)) [])))))))=_
  rw [scalar_multiplyLists,scalar_powers bases x B 4 j (by omega),hB,scalar_addMany,List.map_map]
  unfold correctedPolynomial correctedInnerPolynomial
  apply congrArg (fun q : ℂ[X] => correctedB^j*q)
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_def]
  have hrr : r<5-j := List.mem_range.mp hr
  have hell : j+r<5 := by omega
  rw [scalar_scaleList,scalar_multiplyLists,scalar_multiplyLists,
    scalar_powers bases x R 4 r (by omega),scalar_powers bases x D 4 (4-(j+r)) (by omega),hR,hD]
  have hc := physical_source_row d bases ha x ⟨j+r,hell⟩
  have hp := physicalRows_fin d ⟨j+r,hell⟩
  have hcp : hornerPolynomial (cs.getD (j+r) [])=physicalRows d (j+r) := hc.trans hp.symm
  rw [hcp]
  simp only [o,scalar_integer,Int.cast_natCast]
  ring

#print axioms scalar_rawCorrectedRow

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
