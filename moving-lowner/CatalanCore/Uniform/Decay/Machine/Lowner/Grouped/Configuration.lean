module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Grouped.Geometry
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedSource
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
open CatalanCore.Uniform.Decay.Class
open CatalanLambda.Decay (cexpr)
open scoped BigOperators

abbrev ArcLabel (D : ClassDRationalDesign) := GroupedArcLabel D

def isResidue {D : ClassDRationalDesign} : ArcLabel D → Bool := Sum.elim (fun _ => false) (fun _ => true)

def arcActive (D : ClassDRationalDesign) (x : ℝ) (n r : ℕ) : ArcLabel D → Prop :=
  Sum.elim (Sum.elim (fun t => 0 < t) (fun t => 0 < t))
    (fun q => q ∈ groupedResidueLabels D r ((n : ℝ) * x))

noncomputable def arcCenter (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n : ℕ) : ArcLabel D → ℂ :=
  Sum.elim (Sum.elim (fun t => (n : ℂ) * γ t) (fun t => (n : ℂ) * star (γ t))) (groupedResidueCenter D)

noncomputable def configHelper (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n : ℕ) : ArcLabel D → ℂ :=
  Sum.elim (Sum.elim (fun t => (n : ℂ) * γ t) (fun t => (n : ℂ) * star (γ t)))
    (helperPoint D ((n : ℝ) * x))

noncomputable def arcRows (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n a : ℕ) : ArcLabel D → ℂ :=
  Sum.elim (Sum.elim (fun t => ((n : ℂ) * γ t - (a : ℂ))⁻¹)
    (fun t => ((n : ℂ) * star (γ t) - (a : ℂ))⁻¹)) (groupedResidueRow D a)

noncomputable def arcWeight (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n r : ℕ) : ArcLabel D → ℂ :=
  Sum.elim (Sum.elim
    (fun t => -(2 * Real.pi * Complex.I)⁻¹ * D.periodicSource ((n : ℂ) * γ t) *
      deriv (fun s => (n : ℂ) * γ s) t)
    (fun t => (2 * Real.pi * Complex.I)⁻¹ * D.periodicSource ((n : ℂ) * star (γ t)) *
      deriv (fun s => (n : ℂ) * star (γ s)) t)) (groupedResidueWeight D r)

noncomputable def arcTerm (D : ClassDRationalDesign) (γ : ℝ → ℂ) (n r : ℕ) {k : ℕ}
    (s t : Fin k → ℕ) (q : Fin k → ArcLabel D) : ℝ :=
  (∏ l, ‖arcWeight D γ n r (q l)‖) *
    ‖(Matrix.of fun i l => arcRows D γ n (s i) (q l)).det‖ *
    ‖(Matrix.of fun i l => arcRows D γ n (t i) (q l)).det‖

noncomputable def cauchyTerm (D : ClassDRationalDesign) (γ : ℝ → ℂ) (x : ℝ) (n r : ℕ) {k : ℕ}
    (s t : Fin k → ℕ) (q : Fin k → ArcLabel D) : ℝ :=
  (∏ l, ‖arcWeight D γ n r (q l)‖) *
    ‖cexpr (fun l => configHelper D γ x n (q l)) (fun i => (s i : ℂ))‖ *
    ‖cexpr (fun l => configHelper D γ x n (q l)) (fun i => (t i : ℂ))‖

end CatalanCore.Uniform.Decay.Machine.Lowner.Grouped
