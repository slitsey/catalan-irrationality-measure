module
public import CatalanCore.Uniform.Decay.Machine.Lowner.LegalPartition
public import CatalanCore.Decay.Confluent.TheoremA
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory CatalanCore.Uniform.Decay.Class CatalanCore.Decay.WeakGas CatalanCore.Decay.Confluent
open Pointwise
open scoped ENNReal BigOperators

theorem ordinary_partition_le_EP (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) (ρ : ℝ) (m : Mode D) (n : ℕ) :
    ENNReal.ofReal (Real.exp (-(n : ℝ)^2*(frozen D).energy pt))*
      ENNReal.ofReal (partitionZ (κ := Unit) (P := Unit) (X := fun _ => Site)
        (fun _ => Γ.measure) (fun _ _ => Prod.fst) (fun _ _ => 1)
        (fun _ => continuumDensity D pt n) (fun _ => atomWeight D ρ n 0)
        (fun _ => count D m n) (fun _ => (ep D).sites pt n 0)) ≤
      ENNReal.ofReal ((ep D).Z pt (fun _ => Γ) (N D m) 1 n ρ) := by
  haveI := allowed_measure_sigmaFinite D pt Γ hΓ
  have hb := ordinary_partition_le_conf Γ.measure (ε := ((n : ℝ)^2)⁻¹) (by positivity)
    Prod.fst (continuumDensity D pt n) (atomWeight D ρ n 0)
    (fun s => (Real.exp_pos _).le) (atomWeight_nonneg D ρ n)
    (count D m n) ((ep D).sites pt n 0)
  have hz := congrArg ENNReal.ofReal (epZ_eq_partition D pt Γ m n ρ)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hz
  rw [hz]
  exact mul_le_mul_of_nonneg_left (ENNReal.ofReal_le_ofReal hb) bot_le

theorem epZ_nonnegative (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (ρ : ℝ) (m : Mode D) (n : ℕ) : 0≤(ep D).Z pt (fun _ => Γ) (N D m) 1 n ρ := by
  rw [epZ_eq_partition]
  apply mul_nonneg (Real.exp_pos _).le
  exact partitionZConf_nonneg (by positivity) _ _ _ _ _
    (fun _ s => (Real.exp_pos _).le) (fun _ s => atomWeight_nonneg D ρ n s) _ _ _

#print axioms ordinary_partition_le_EP
#print axioms epZ_nonnegative
end CatalanCore.Uniform.Decay.Machine.Lowner
