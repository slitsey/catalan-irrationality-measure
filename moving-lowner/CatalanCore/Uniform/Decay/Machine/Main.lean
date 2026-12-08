module

public import CatalanCore.Uniform.Decay.Machine.CurveIntegral
public import CatalanCore.Uniform.Decay.Machine.Gas.Decay

@[expose] public section

set_option linter.style.longLine false

/-!# The decay machine

A design goes in, its decay comes out. Four pieces, as for content:

1. `DecayType`          each type proves: its determinant is at most its gas, and its curve solves its equilibrium problem
2. `gas_decay`          THE HARD THEOREM, once for all types: if a curve solves the equilibrium problem, the gas decays at rate D
3. `Evaluator`          any integral on any curve can be computed to any accuracy (to build, once for all types)
4. `root`               plug in the design
-/
namespace CatalanCore.Uniform.Decay.Machine

open MeasureTheory Filter Topology CatalanCore.Decay.WeakGas CatalanCore.Decay.TheoremA
  CatalanCore.Decay.ComplexEnergy CatalanCore.Decay.SignedEnergy CatalanCore.Decay.Confluent
open scoped Laplacian ContDiff

/-! ## A curve: see `Gas/Curve.lean` -/

/-! ## 2. The hard theorem -/

/-- **THE HARD THEOREM.** For any equilibrium problem: if a curve solves it, the gas decays at rate `D`. (`N n k` is the number of
particles of species `k`, which is `n T_k` up to a bounded error.) -/
theorem gas_decay (ep : EP) (N : ℕ → Fin ep.nSp → ℕ) {α CN : ℝ} (hα : 0 < α) (hCN : 0 ≤ CN)
    (hN : ∀ n k, |(N n k : ℝ) - n * ep.T k| ≤ CN) (ρ : ℝ) (C : Curve ep) (hC : C.Solves ρ α CN) :
    ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ep.Z C.pt C.Γ N α n ρ ≤ Real.exp (-(C.D - ε) * (n : ℝ) ^ 2) :=
  gas_decay_proof ep N hα hCN hN ρ C hC

/-! ## 1. A type -/

/-- **A construction type.** Its determinants, its equilibrium problems and its curves, as functions of the design, with the two
things it proves. `Numbers d ρ x` are the equations and inequalities, in finitely many numbers `x`, that the kernel checks. -/
structure DecayType (Design : Type) where
  fam : Design → PolyFamily
  scale : (d : Design) → (fam d).ι → ℕ
  ep : Design → EP
  /-- The members of a family at one scale may have different numbers of particles, in finitely many ways (its modes). -/
  Mode : Design → Type
  finite : ∀ d, Finite (Mode d)
  mode : (d : Design) → (fam d).ι → Mode d
  N : (d : Design) → Mode d → ℕ → Fin (ep d).nSp → ℕ
  α : Design → ℝ
  CN : Design → ℝ
  ok : ∀ d, 0 < α d ∧ 0 ≤ CN d ∧ ∀ m n k, |(N d m n k : ℝ) - n * (ep d).T k| ≤ CN d
  size : Design → ℕ
  Numbers : (d : Design) → ℝ → (Fin (size d) → ℝ) → Prop
  curve : (d : Design) → ℝ → (Fin (size d) → ℝ) → Curve (ep d)
  cost : Design → ℝ → ℝ
  /-- **The determinant is at most the gas**, up to the factor `exp (cost · n²)`. -/
  determinant_le_gas : ∀ d ρ x, Numbers d ρ x → ∀ ε > 0, ∀ᶠ n : ℕ in atTop, ∀ i, (fam d).Adm i → scale d i = n →
    ∀ z : ℂ, ‖z - ((fam d).const : ℂ)‖ ≤ Real.exp (-ρ * (n : ℝ)) →
      ‖(((fam d).Q i).map (algebraMap ℚ ℂ)).eval z‖ ≤
        Real.exp ((cost d ρ + ε) * (n : ℝ) ^ 2) * (ep d).Z (curve d ρ x).pt (curve d ρ x).Γ (N d (mode d i)) (α d) n ρ
  /-- **The curve solves the equilibrium problem** when the numbers check. -/
  curve_solves : ∀ d ρ x, Numbers d ρ x → (curve d ρ x).Solves ρ (α d) (CN d)

/-! ## 3. The evaluator: see `CurveIntegral.lean` -/

/-! ## 4. The root -/

/-- **The root theorem.** If the numbers check for a design, and `D` minus the cost is at least `L`, the decay is at least `L`. -/
theorem root {Design : Type} (ty : DecayType Design) (d : Design) (ρ : ℝ) (x : Fin (ty.size d) → ℝ) (L : ℝ)
    (hx : ty.Numbers d ρ x) (hL : L ≤ (ty.curve d ρ x).D - ty.cost d ρ) :
    DecayBound (ty.fam d) (ty.scale d) 2 L ρ := by
  obtain ⟨hα, hCN, hN⟩ := ty.ok d
  refine DecayBound.mono (D := (ty.curve d ρ x).D - ty.cost d ρ) ?_ hL le_rfl
  have := ty.finite d
  have hgas := fun m => gas_decay (ty.ep d) (ty.N d m) hα hCN (hN m) ρ (ty.curve d ρ x) (ty.curve_solves d ρ x hx)
  refine decayBound_of_uniform (ty.fam d) (ty.scale d) 2 fun ε hε => ?_
  have h2 : 0 < ε / 2 := by linarith
  filter_upwards [Filter.eventually_all.2 fun m => hgas m (ε / 2) h2, ty.determinant_le_gas d ρ x hx (ε / 2) h2] with n h1 h3
  rintro ⟨i, z⟩ ⟨hi, hs, hz⟩
  refine (h3 i hi hs z hz).trans ((mul_le_mul_of_nonneg_left (h1 _) (Real.exp_pos _).le).trans_eq ?_)
  rw [← Real.exp_add]
  congr 1
  ring

end CatalanCore.Uniform.Decay.Machine
