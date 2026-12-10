module

public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartTruncation.PhysicalRows
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.InfinityPolynomial
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Sheets.Marked.ResidueValues

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation

open Polynomial CatalanMeasure.Parametric AlgebraicData

theorem physical_ordinary_leading_zero {P : Parameters} (d : AlgebraicData P) (m : ℂ) :
    (ordinaryPolynomial (physicalRows d) m 0).coeff 11=(d.infinityPolynomial 0).eval m := by
  have ht0 := physical_coeff_top d (0 : Fin 5)
  rw [← physicalRows_fin] at ht0
  change (physicalRows d 0).coeff 3 = _ at ht0
  have ht1 := physical_coeff_top d (1 : Fin 5)
  rw [← physicalRows_fin] at ht1
  change (physicalRows d 1).coeff 4 = _ at ht1
  have ht2 := physical_coeff_top d (2 : Fin 5)
  rw [← physicalRows_fin] at ht2
  change (physicalRows d 2).coeff 5 = _ at ht2
  have ht3 := physical_coeff_top d (3 : Fin 5)
  rw [← physicalRows_fin] at ht3
  change (physicalRows d 3).coeff 6 = _ at ht3
  have ht4 := physical_coeff_top d (4 : Fin 5)
  rw [← physicalRows_fin] at ht4
  change (physicalRows d 4).coeff 7 = _ at ht4
  rw [ordinaryPolynomial_leading _ _ 0 (by decide) (physicalRows_degree d)]
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
  rw [ht0,ht1,ht2,ht3,ht4,Fields.Sheets.infinity_slice_quartic]
  norm_num [Fields.Sheets.infinityCoefficients,physicalTop,physicalNext,derivative_add,derivative_sub,derivative_mul,derivative_pow]
  ring

theorem physical_ordinary_leading_one {P : Parameters} (d : AlgebraicData P) (m : ℂ) :
    (ordinaryPolynomial (physicalRows d) m 1).coeff 10=(d.infinityPolynomial 0).derivative.eval m := by
  have ht0 := physical_coeff_top d (0 : Fin 5)
  rw [← physicalRows_fin] at ht0
  change (physicalRows d 0).coeff 3 = _ at ht0
  have ht1 := physical_coeff_top d (1 : Fin 5)
  rw [← physicalRows_fin] at ht1
  change (physicalRows d 1).coeff 4 = _ at ht1
  have ht2 := physical_coeff_top d (2 : Fin 5)
  rw [← physicalRows_fin] at ht2
  change (physicalRows d 2).coeff 5 = _ at ht2
  have ht3 := physical_coeff_top d (3 : Fin 5)
  rw [← physicalRows_fin] at ht3
  change (physicalRows d 3).coeff 6 = _ at ht3
  have ht4 := physical_coeff_top d (4 : Fin 5)
  rw [← physicalRows_fin] at ht4
  change (physicalRows d 4).coeff 7 = _ at ht4
  rw [ordinaryPolynomial_leading _ _ 1 (by decide) (physicalRows_degree d)]
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
  rw [ht1,ht2,ht3,ht4,Fields.Sheets.infinity_derivative_quartic]
  norm_num [Fields.Sheets.infinityCoefficients,physicalTop,physicalNext,derivative_add,derivative_sub,derivative_mul,derivative_pow]
  ring

theorem physical_ordinary_next_zero {P : Parameters} (d : AlgebraicData P) (m : ℂ) :
    (ordinaryPolynomial (physicalRows d) m 0).coeff 10=
      deriv (fun u => (d.infinityPolynomial u).eval m) 0+
      Complex.I*(8*(d.infinityPolynomial 0).eval m-m*(d.infinityPolynomial 0).derivative.eval m) := by
  have ht0 := physical_coeff_top d (0 : Fin 5)
  rw [← physicalRows_fin] at ht0
  change (physicalRows d 0).coeff 3 = _ at ht0
  have ht1 := physical_coeff_top d (1 : Fin 5)
  rw [← physicalRows_fin] at ht1
  change (physicalRows d 1).coeff 4 = _ at ht1
  have ht2 := physical_coeff_top d (2 : Fin 5)
  rw [← physicalRows_fin] at ht2
  change (physicalRows d 2).coeff 5 = _ at ht2
  have ht3 := physical_coeff_top d (3 : Fin 5)
  rw [← physicalRows_fin] at ht3
  change (physicalRows d 3).coeff 6 = _ at ht3
  have ht4 := physical_coeff_top d (4 : Fin 5)
  rw [← physicalRows_fin] at ht4
  change (physicalRows d 4).coeff 7 = _ at ht4
  have hn0 := physical_coeff_next d (0 : Fin 5)
  rw [← physicalRows_fin] at hn0
  change (physicalRows d 0).coeff 2 = _ at hn0
  have hn1 := physical_coeff_next d (1 : Fin 5)
  rw [← physicalRows_fin] at hn1
  change (physicalRows d 1).coeff 3 = _ at hn1
  have hn2 := physical_coeff_next d (2 : Fin 5)
  rw [← physicalRows_fin] at hn2
  change (physicalRows d 2).coeff 4 = _ at hn2
  have hn3 := physical_coeff_next d (3 : Fin 5)
  rw [← physicalRows_fin] at hn3
  change (physicalRows d 3).coeff 5 = _ at hn3
  have hn4 := physical_coeff_next d (4 : Fin 5)
  rw [← physicalRows_fin] at hn4
  change (physicalRows d 4).coeff 6 = _ at hn4
  rw [ordinaryPolynomial_next _ _ (physicalRows_degree d)]
  simp only [List.range_succ,List.range_zero,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_cons,List.sum_nil,Nat.reduceSub,Nat.reduceAdd,Nat.zero_add,
    Nat.add_zero,Nat.sub_zero]
  rw [ht0,ht1,ht2,ht3,ht4,hn0,hn1,hn2,hn3,hn4,
    Fields.Sheets.infinity_parameter_quartic,Fields.Sheets.infinity_slice_quartic,
    Fields.Sheets.infinity_derivative_quartic]
  norm_num [Fields.Sheets.infinityCoefficients,physicalTop,physicalNext,derivative_add,derivative_sub,derivative_mul,derivative_pow]
  ring

#print axioms physical_ordinary_next_zero

end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Source.ChartTruncation
