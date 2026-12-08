module

public import CatalanCore.Uniform.Decay.Machine.Lowner.GasFields
public import CatalanCore.Uniform.Decay.Machine.Lowner.Structure
public import CatalanCore.Uniform.Decay.Machine.Lowner.GroupedResidues

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise
open Filter
open CatalanCore.Uniform.Decay.Class
open scoped BigOperators

noncomputable def contourWeight (D : ClassDRationalDesign) (n : ℕ) (s : Site) : ℝ :=
  ‖(n:ℂ)*(2*Real.pi*Complex.I)⁻¹*D.periodicSource ((n:ℂ)*s.1)‖

noncomputable def atomWeight (D : ClassDRationalDesign) (ρ : ℝ) (n : ℕ)
    (k : Fin (ep D).nSp) (s : Site) : ℝ :=
  (ep D).fugMod k s*Real.exp (-(n:ℝ)*(ep D).gasA ρ k s)

/-- The actual contour source and the frozen node field combine into gasV;
only a fixed power of n remains. -/
theorem contour_source_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ)
    (Γ : Contour) (hΓ : AllowedContour D pt Γ) :
    ∃ C > (0:ℝ),∃ p : ℕ,∀ᶠ n : ℕ in atTop,∀ k : Fin (ep D).nSp,∀ s ∈ Γ.support,
      contourWeight D n s*Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) ≤
        C*(n:ℝ)^p*Real.exp (-(n:ℝ)*(ep D).gasV pt k s) := by
  obtain ⟨C,hC,p,h⟩ := allowed_weight D pt Γ hΓ
  refine ⟨C,hC,p,?_⟩
  filter_upwards [h] with n hn k s hs
  have hh := mul_le_mul_of_nonneg_right (hn s hs)
    (Real.exp_pos (-2*(n:ℝ)*(frozen D).potential pt s.1)).le
  have he : Real.exp (-(2*Real.pi*n*|s.1.im|))*
      Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) =
      Real.exp (-(n:ℝ)*(ep D).gasV pt k s) := by
    rw [← Real.exp_add,gasV_eq]
    congr 1
    ring
  change contourWeight D n s*Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) ≤
    (C*(n:ℝ)^p*Real.exp (-(2*Real.pi*n*|s.1.im|)))*Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) at hh
  rw [mul_assoc (C*(n:ℝ)^p),he] at hh
  exact hh

/-- Every valid atom has unit fugacity in this construction. -/
theorem fugMod_eq_one (D : ClassDRationalDesign) (k : Fin (ep D).nSp) (s : Site)
    (hcs : s.2.1 < (helperCosets D++probeCosets D).length) : (ep D).fugMod k s=1 := by
  change (match (helperCosets D++probeCosets D)[s.2.1]? with
    | none => 0
    | some cs => ‖cs.fugacity‖) = 1
  rw [List.getElem?_eq_getElem hcs]
  exact congrArg norm (coset_field D _ (List.getElem_mem hcs)).2.2 |>.trans (by simp)

/-- The actual residue coefficient is uniformly bounded independently of scale,
jet slot, arm and sign of the transport correction. -/
theorem residue_source_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (r n : ℕ) (q : (GroupedResidueLabel D)) (k : Fin (ep D).nSp) (s : Site)
    (hcs : s.2.1 < (helperCosets D++probeCosets D).length) (hs : s.1.im=0)
    (hprobe : (ep D).probeInd k s=0) :
    ‖groupedResidueWeight D r q‖*Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) ≤
      (1+∑ j,‖((D.pole j).weight:ℂ)‖)*atomWeight D ρ n k s := by
  have hh := groupedResidueWeight_bound D r q
  have hcoeff : ‖groupedResidueWeight D r q‖ ≤ 1+∑ j,‖((D.pole j).weight:ℂ)‖ := by linarith
  have he : atomWeight D ρ n k s=Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) := by
    rw [atomWeight,fugMod_eq_one D k s hcs,one_mul,gasA_eq D ρ pt k s hcs hs,hprobe,mul_zero,add_zero]
    congr 1
    ring
  rw [he]
  exact mul_le_mul_of_nonneg_right hcoeff (Real.exp_pos _).le

/-- One displacement factor combines with the common probe field exactly into gasA. -/
theorem displacement_probe_weight (D : ClassDRationalDesign) (pt : ℕ → ℝ) (ρ : ℝ)
    (n : ℕ) (k : Fin (ep D).nSp) (s : Site) (h : ℂ)
    (hh : ‖h‖ ≤ Real.exp (-ρ*(n:ℝ)))
    (hcs : s.2.1 < (helperCosets D++probeCosets D).length) (hs : s.1.im=0)
    (hprobe : (ep D).probeInd k s=1) :
    ‖h‖*Real.exp (-2*(n:ℝ)*(frozen D).potential pt s.1) ≤ atomWeight D ρ n k s := by
  apply (mul_le_mul_of_nonneg_right hh (Real.exp_pos _).le).trans_eq
  rw [atomWeight,fugMod_eq_one D k s hcs,one_mul,gasA_eq D ρ pt k s hcs hs,hprobe,mul_one,← Real.exp_add]
  congr 1
  ring

#print axioms contour_source_weight
#print axioms residue_source_weight
#print axioms displacement_probe_weight
end CatalanCore.Uniform.Decay.Machine.Lowner.Pointwise

