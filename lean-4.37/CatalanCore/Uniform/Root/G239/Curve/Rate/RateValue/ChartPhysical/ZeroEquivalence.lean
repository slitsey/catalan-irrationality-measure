module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical.ChartEvaluation
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source
open Polynomial
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

theorem scalar_chart_zero_iff_of_rows (bases : Powers) (ha : bases.a=2)
    (s anchor height u : ℂ) (hs : s ≠ 0) (power : ℕ) (d : NormalizedData ℂ) (v : List ℂ) (k : Fin 4)
    (z : ℂ) (hz : z=(anchor*s^power+Complex.I*height*(1-s)^power)/s^power)
    (hzi : z+Complex.I ≠ 0) (f : ℂ → ℂ) (ref : ℂ)
    (hrows : ∀ V : ℂ,
      Program.horner (scalarOperations bases (s-1/2)) V
        ((chartRows (scalarOperations bases (s-1/2)) d
          (Program.sourceCoefficients (scalarOperations bases (s-1/2)) d
            (v.getD 0 0) (v.getD 1 0) (v.getD 2 0) (v.getD 3 0)) k).map
          (fun row => (hornerPolynomial row).eval z))=
        (z+Complex.I)^8*f (ref+V/(z+Complex.I)^2)) :
    Program.horner (scalarOperations bases (s-1/2)) u
      (chartCoefficients (scalarOperations bases (s-1/2)) d v k anchor height power)=0 ↔
      f (ref+s^(2*power)*u)=0 := by
  have hQ : s^power ≠ 0 := pow_ne_zero _ hs
  have hZ : anchor*s^power+Complex.I*height*(1-s)^power=z*s^power :=
    ((eq_div_iff hQ).mp hz).symm
  have hZi : anchor*s^power+Complex.I*height*(1-s)^power+Complex.I*s^power=
      (z+Complex.I)*s^power := by rw [hZ]; ring
  have he := scalar_chart_evaluation bases ha s anchor height u hs power d v k
  dsimp only at he
  rw [← hz,hZi,hrows] at he
  have hu : ((z+Complex.I)*s^power)^2*u/(z+Complex.I)^2=s^(2*power)*u := by
    rw [mul_pow,← pow_mul]
    field_simp [hzi] <;> ring
  rw [hu] at he
  rw [he]
  simp only [mul_eq_zero,pow_ne_zero _ hQ,pow_ne_zero _ hzi,false_or]

#print axioms scalar_chart_zero_iff_of_rows
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source