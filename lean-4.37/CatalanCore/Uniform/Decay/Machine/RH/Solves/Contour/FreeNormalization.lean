module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.OuterRatios
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RawJump
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Entries
@[expose] public section
set_option autoImplicit false
open Matrix Complex CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def freeModel (κ : ℂ) : Mat := !![0,1,0,0; κ⁻¹^2,0,0,0; 0,0,κ^2,0; 0,0,0,1]

theorem freeSwap_sandwich (d e : Fin 4 → ℂ) (he : ∀ a, e a ≠ 0) (κ : ℂ)
    (h01 : d 0*(e 1)⁻¹ = 1) (h10 : d 1*(e 0)⁻¹ = κ⁻¹^2)
    (h22 : d 2*(e 2)⁻¹ = κ^2) (h33 : d 3*(e 3)⁻¹ = 1) :
    diagonal d * freeSwap * (diagonal e)⁻¹ = freeModel κ := by
  ext r s
  rw [diagonal_sandwich d e he]
  fin_cases r <;> fin_cases s <;> simp [freeSwap,freeModel,h01,h10,h22,h33]

theorem model_free (P : Parameters) (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P)
    (I : Fin 9) (hI : I = 3 ∨ I = 5) (x : ℝ) : model P C j t o I x = freeModel (gapPhase C j) := by
  rcases hI with rfl | rfl <;> ext r a <;>
    fin_cases r <;> fin_cases a <;> simp [model,weights,Ends.sheet,Equiv.swap_apply_def,freeModel]

theorem free_gap_normalization {P : Parameters} (C : Curve P) (j : ℕ) (t : ℂ) (o : Offset P)
    (I : Fin 9) (hI : I = 3 ∨ I = 5) {x : ℝ} (hx : x ∈ C.interval I) :
    outerSide C j false x * freeSwap * (outerSide C j true x)⁻¹ = model P C j t o I x := by
  let d : Fin 4 → ℂ := fun a => outerSide C j false x a a
  let e : Fin 4 → ℂ := fun a => outerSide C j true x a a
  have hd : diagonal d = outerSide C j false x := by simp only [d,outerSide,Matrix.diagonal_apply_eq]
  have he : diagonal e = outerSide C j true x := by simp only [e,outerSide,Matrix.diagonal_apply_eq]
  have hfree : I = 3 ∨ I = 4 ∨ I = 5 := hI.elim Or.inl (fun h => Or.inr (Or.inr h))
  obtain ⟨h01,h10⟩ := outer_free_entries C j I hfree hx
  have hsecond : I = 2 ∨ I = 3 ∨ I = 5 ∨ I = 6 := hI.elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inl h)))
  have hnot4 : I ≠ 4 := by rcases hI with rfl | rfl <;> norm_num
  have h22 : d 2*(e 2)⁻¹ = gapPhase C j ^ 2 := by
    dsimp only [d,e]
    rw [outer_diagonal_ratio,second_diagonal_phase C j I hsecond hx]
  have h33 : d 3*(e 3)⁻¹ = 1 := by
    dsimp only [d,e]
    rw [outer_diagonal_ratio,third_diagonal_phase C j I hnot4 hx]
  have hh := freeSwap_sandwich d e (outerSide_entry_ne_zero C j true x) (gapPhase C j) h01 h10 h22 h33
  rw [hd,he] at hh
  exact hh.trans (model_free P C j t o I hI x).symm

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams


