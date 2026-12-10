module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermOuter
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.GermLens
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.RawDisc
@[expose] public section
set_option autoImplicit false
open Filter Topology Set Matrix Complex CatalanMeasure.Parametric
open scoped Matrix.Norms.Operator
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof

noncomputable def germUpperFrame {P : Parameters} (C : Curve P) (I : Fin 9)
    (G : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) : Mat :=
  germOuter C j G z*(germLens P I ρ S true j t k o z)⁻¹

noncomputable def germFrame {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ)
    (G : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) : ℂ → Mat :=
  SimpleEnd.rawFrame (germUpperFrame C I G ρ S j t k o) (Beta.jump (Beta.tuple P j o) t k x)

theorem germUpperFrame_unit {P : Parameters} (C : Curve P) (I : Fin 9)
    (G : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) (z : ℂ) :
    IsUnit (germUpperFrame C I G ρ S j t k o z) :=
  (germOuter_unit C j G z).mul (Matrix.isUnit_nonsing_inv_iff.mpr (germLens_unit P I ρ S true j t k o z))

theorem germUpperFrame_analyticAt {P : Parameters} (C : Curve P) (I : Fin 9)
    (G : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (j : ℕ) (t k : ℂ) (o : Offset P) {z : ℂ}
    (hG : ∀ a, AnalyticAt ℂ (G a) z) (ht : t ≠ 0) (hz : z ≠ 0) (h1 : z ≠ 1)
    (hS : AnalyticAt ℂ S z) (hS0 : S z ≠ 0) (hQ : z+S z ≠ 0) :
    AnalyticAt ℂ (germUpperFrame C I G ρ S j t k o) z :=
  (germOuter_analyticAt C j G hG).mul (analyticAt_matrix_inv
    (germLens_analyticAt P I ρ S true j t k o ht hz h1 hS hS0 hQ)
    (germLens_unit P I ρ S true j t k o z))

theorem germFrame_exact {P : Parameters} (C : Curve P) (I : Fin 9) (x : ℝ)
    (G : Fin 4 → ℂ → ℂ) (ρ : ℂ → ℂ) (S : ℂ → ℂ)
    (U : Set ℂ) (hU : IsOpen U) (hregular : (-1 : ℂ) ∉ U ∧ (0 : ℂ) ∉ U ∧ (1 : ℂ) ∉ U)
    (hG : ∀ a, AnalyticOnNhd ℂ (G a) U) (hS : AnalyticOnNhd ℂ S U)
    (hS0 : ∀ z ∈ U, S z ≠ 0) (hQ : ∀ z ∈ U, z+S z ≠ 0)
    (j : ℕ) (t k : ℂ) (o : Offset P) (ht : t ≠ 0)
    (hJ : AnalyticOnNhd ℂ (Beta.jump (Beta.tuple P j o) t k x) U)
    (hstable : ∀ y : ℝ, (y : ℂ) ∈ U → ∀ w : ℂ,
      Beta.jump (Beta.tuple P j o) t k y w = Beta.jump (Beta.tuple P j o) t k x w) :
    SimpleEnd.ExactFrame U (Beta.tuple P j o) t k (germFrame C I x G ρ S j t k o) := by
  apply SimpleEnd.rawFrame_exact hU hregular
  · intro z hz
    exact germUpperFrame_analyticAt C I G ρ S j t k o (fun a => hG a z hz) ht
      (fun he => hregular.2.1 (he ▸ hz)) (fun he => hregular.2.2 (he ▸ hz))
      (hS z hz) (hS0 z hz) (hQ z hz)
  · exact hJ
  · exact fun z _ => germUpperFrame_unit C I G ρ S j t k o z
  · exact fun z _ => SimpleEnd.raw_jump_unit _ t k x z
  · intro y hy
    exact Eventually.of_forall (fun w => (hstable y hy w).symm)

end CatalanCore.Uniform.Decay.Machine.RH.Solves.ContourProof
