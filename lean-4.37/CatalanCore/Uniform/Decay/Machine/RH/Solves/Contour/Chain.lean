module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames
@[expose] public section
set_option autoImplicit false
open Set CatalanMeasure.Parametric
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams

noncomputable def sums (γ B : ℝ) (I : Fin 9) : Fin 4 → ℝ :=
  (![ ![2*(1-γ)*Real.pi, 2*γ*Real.pi, 0, -2*Real.pi],
      ![(1-γ)*Real.pi, 2*γ*Real.pi, (1-γ)*Real.pi, -2*Real.pi],
      ![-2*B-2*γ*Real.pi, 2*γ*Real.pi, 2*B+2*Real.pi, -2*Real.pi],
      ![-B,-B,2*B+2*Real.pi,-2*Real.pi],
      ![-B,-B,B,B], ![-B,-B,2*B,0], ![-2*B,0,2*B,0],
      ![0,0,0,0], ![0,0,0,0] ] : Fin 9 → Fin 4 → ℝ) I

/-- Propagation of four primitive sums along the fixed nine-sheet interval pattern. -/
theorem sums_of_chain (v : ℕ → Fin 4 → ℝ) (γ B : ℝ)
    (hleft : ∀ a, v 0 a = (![ (1-γ)*Real.pi, γ*Real.pi, 0, -Real.pi] : Fin 4 → ℝ) a)
    (hright : ∀ a, v 9 a = 0)
    (hsegment : ∀ I : Fin 9, ∀ a : Fin 4,
      v (I.val+1) a + v (I.val+1) (Ends.sheet I a) = v I.val a + v I.val (Ends.sheet I a))
    (hB : v 6 2 = B) :
    ∀ I : Fin 9, ∀ a : Fin 4, v I.val a + v I.val (Ends.sheet I a) = sums γ B I a := by
  have h00 := hsegment 0 0
  have h01 := hsegment 0 1
  have h02 := hsegment 0 2
  have h03 := hsegment 0 3
  have h10 := hsegment 1 0
  have h11 := hsegment 1 1
  have h12 := hsegment 1 2
  have h13 := hsegment 1 3
  have h20 := hsegment 2 0
  have h21 := hsegment 2 1
  have h22 := hsegment 2 2
  have h23 := hsegment 2 3
  have h30 := hsegment 3 0
  have h31 := hsegment 3 1
  have h32 := hsegment 3 2
  have h33 := hsegment 3 3
  have h40 := hsegment 4 0
  have h41 := hsegment 4 1
  have h42 := hsegment 4 2
  have h43 := hsegment 4 3
  have h50 := hsegment 5 0
  have h51 := hsegment 5 1
  have h52 := hsegment 5 2
  have h53 := hsegment 5 3
  have h60 := hsegment 6 0
  have h61 := hsegment 6 1
  have h62 := hsegment 6 2
  have h63 := hsegment 6 3
  have h70 := hsegment 7 0
  have h71 := hsegment 7 1
  have h72 := hsegment 7 2
  have h73 := hsegment 7 3
  have h80 := hsegment 8 0
  have h81 := hsegment 8 1
  have h82 := hsegment 8 2
  have h83 := hsegment 8 3
  simp [Ends.sheet, Equiv.swap_apply_def, hleft, hright] at h00 h01 h02 h03 h10 h11 h12 h13 h20 h21 h22 h23 h30 h31 h32 h33 h40 h41 h42 h43 h50 h51 h52 h53 h60 h61 h62 h63 h70 h71 h72 h73 h80 h81 h82 h83
  intro I a
  fin_cases I <;> fin_cases a <;> simp [sums, Ends.sheet, Equiv.swap_apply_def, hleft, hright] <;> norm_num <;> linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Seams
