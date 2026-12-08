module
public import CatalanCore.Uniform.Decay.Machine.Lowner.MixedPartition
public import CatalanCore.Uniform.Decay.Machine.Lowner.EPPartition
public import CatalanCore.Uniform.Decay.Machine.Lowner.GasIntegrable
public import CatalanCore.Uniform.Decay.Machine.Lowner.InteriorHelpers
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open MeasureTheory Set CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open scoped ENNReal BigOperators

theorem atomWeight_nonneg (D : ClassDRationalDesign) (ρ : ℝ) (n : ℕ) (s : Site) :
    0≤atomWeight D ρ n 0 s := by
  unfold atomWeight
  apply mul_nonneg
  · unfold EP.fugMod
    split <;> positivity
  · positivity

theorem legal_mixed_integral_le_Z (D : ClassDRationalDesign) (pt : ℕ → ℝ) (Γ : Contour)
    (hΓ : AllowedContour D pt Γ) (ρ : ℝ) (m : Mode D) {n k : ℕ} (hn : 0<n)
    (A S : Finset Site) (hA : A⊆(ep D).sites pt n 0) (hS : S⊆(ep D).sites pt n 0)
    (hcount : k+S.card=count D m n)
    (hwv : ∀ a∈A,continuumDensity D pt n a=atomWeight D ρ n 0 a) :
    ENNReal.ofReal (Real.exp (-(n : ℝ)^2*(frozen D).energy pt))*
      (∫⁻ u : Fin k → Site,ENNReal.ofReal (unitGasTerm Prod.fst (continuumDensity D pt n)
        (atomWeight D ρ n 0) S u) ∂Measure.pi (fun _ => Γ.measure+∑ a∈A,Measure.dirac a)) ≤
      ((A.card+1 : ℕ) : ℝ≥0∞)^k*ENNReal.ofReal ((ep D).Z pt (fun _ => Γ) (N D m) 1 n ρ) := by
  haveI := allowed_measure_sigmaFinite D pt Γ hΓ
  have hI (L : Finset Site) (hL : L.card≤k+S.card) :
      Integrable (unitGasTerm (k := k+S.card-L.card) Prod.fst (continuumDensity D pt n)
        (atomWeight D ρ n 0) L) (Measure.pi fun _ => Γ.measure) :=
    unitGasTerm_integrable D pt Γ hΓ n hn _ L _
  have hb := mixed_partition_le_conf Γ.measure 1 le_rfl ENNReal.one_ne_top
    (ε := ((n : ℝ)^2)⁻¹) (by positivity) Prod.fst (continuumDensity D pt n)
      (atomWeight D ρ n 0) measurable_fst (continuumDensity_measurable D pt n)
      (fun s => (Real.exp_pos _).le) (atomWeight_nonneg D ρ n)
      ((ep D).sites pt n 0) A S hA hS hwv hI
  simp only [one_smul,one_pow,mul_one] at hb
  rw [hcount] at hb
  have hz := congrArg ENNReal.ofReal (epZ_eq_partition D pt Γ m n ρ)
  rw [ENNReal.ofReal_mul (Real.exp_pos _).le] at hz
  apply (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq
  rw [hz]
  ac_rfl

end CatalanCore.Uniform.Decay.Machine.Lowner
