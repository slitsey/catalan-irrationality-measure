module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartScalarTruncation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

def rawOrdinaryRow {A : Type*} (o : Operations A) (cs : List (List A)) (m : A) (j : ℕ) : List A :=
  let zi := [o.constant (0,1) ⟨0,0,0,0⟩,o.integer 1]
  let zp := powers o zi 8
  let mp := scalarPowers o m 4
  addMany o ((List.range (5-j)).map (fun r =>
    let ell := j+r
    let factor := o.mul (o.integer (Nat.choose ell j)) (mp.getD r (o.integer 0))
    Program.scaleList o factor (Program.multiplyLists o (cs.getD ell [])
      (zp.getD (8-ell-j) [o.integer 0]))))

 theorem scalar_rawOrdinaryRow (bases : Powers) (x : ℂ) (cs : List (List ℂ)) (m : ℂ)
    (j : ℕ) (hj : j<5) :
    hornerPolynomial (rawOrdinaryRow (scalarOperations bases x) cs m j)=
      ((List.range (5-j)).map (fun r =>
        C ((Nat.choose (j+r) j:ℂ)*m^r)*hornerPolynomial (cs.getD (j+r) [])*
          (X+C Complex.I)^(8-(j+r)-j))).sum := by
  have hI : (scalarOperations bases x).constant (0,1) ⟨0,0,0,0⟩=Complex.I := by
    simp [scalarOperations,Powers.value,GaussianInt.toComplex_def']
  unfold rawOrdinaryRow
  rw [scalar_addMany,List.map_map]
  congr 1
  apply List.map_congr_left
  intro r hr
  simp only [Function.comp_def]
  have hrr : r<5-j := List.mem_range.mp hr
  rw [scalar_scaleList,scalar_multiplyLists,
    scalar_powers_default bases x _ _ 8 (8-(j+r)-j) (by omega)]
  simp only [scalar_integer,Int.cast_natCast,Int.cast_zero,Int.cast_one]
  rw [scalar_scalarPowers bases x m 4 r (by omega)]
  have hz : hornerPolynomial [(scalarOperations bases x).constant (0,1) ⟨0,0,0,0⟩,
      (1 : ℂ)]=X+C Complex.I := by
    simp [hI,scalar_integer,hornerPolynomial,add_comm]
  rw [hz]
  change C ((Nat.choose (j+r) j : ℂ)*m^r)*
    (hornerPolynomial (cs.getD (j+r) [])*(X+C Complex.I)^(8-(j+r)-j))=
    C ((Nat.choose (j+r) j : ℂ)*m^r)*hornerPolynomial (cs.getD (j+r) [])*
      (X+C Complex.I)^(8-(j+r)-j)
  exact (mul_assoc _ _ _).symm

#print axioms scalar_rawOrdinaryRow
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
