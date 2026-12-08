module

public import CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy.Clearance
public import CatalanCore.Uniform.Decay.Nodes.PotentialPS
public import CatalanCore.Uniform.Decay.Nodes.Hypotheses

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy
open Set
open CatalanCore.Uniform CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanLambda.Decay (elog)
open scoped BigOperators

noncomputable def potentialWindow (n : ℕ) (z : ℂ) : ℝ :=
  1+Real.log (n+1:ℝ)+Real.log (1+‖z‖)

theorem potentialWindow_one_le (n : ℕ) (z : ℂ) : 1 ≤ potentialWindow n z := by
  have hn := Real.log_nonneg (show (1:ℝ)≤n+1 by have := Nat.cast_nonneg (α := ℝ) n; linarith)
  have hz := Real.log_nonneg (show (1:ℝ)≤1+‖z‖ by linarith [norm_nonneg z])
  dsimp [potentialWindow]
  linarith

private theorem log_norm_bound {η M : ℝ} (hη : 0 < η) (hM : 1 ≤ M) {w : ℂ}
    (hl : η ≤ ‖w‖) (hu : ‖w‖ ≤ M) : |Real.log ‖w‖| ≤ Real.log M+|Real.log η| := by
  have h1 := Real.log_le_log hη hl
  have h2 := Real.log_le_log (hη.trans_le hl) hu
  have h3 := Real.log_nonneg hM
  rw [abs_le]
  constructor <;> linarith [le_abs_self (Real.log η),neg_le_abs (Real.log η)]

/-- Free-point node fields on any scaled region with fixed positive clearance.
The error grows only logarithmically in n and in the point's norm. -/
theorem full_node_potential_error (G : BlockGeom) (B η : ℝ) (hB : 0 ≤ B) (hη : 0 < η)
    (hBc : ∀ j, ((G.common.block j).v : ℝ) ≤ B)
    (hBr : ∀ j, ((G.row.block j).v : ℝ) ≤ B)
    (hBq : ∀ j, ((G.column.block j).v : ℝ) ≤ B) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : ℕ, 0 < n → ∀ z : ℂ,
      (∀ t ∈ Icc (0:ℝ) B, η ≤ ‖z-(t:ℂ)‖) →
      |(∑ j ∈ (G.geometry n).rows, elog z ((j:ℂ)/(n:ℂ)))+
        (∑ j ∈ (G.geometry n).cols, elog z ((j:ℂ)/(n:ℂ)))-
        2*(n:ℝ)*G.nodePot z| ≤ K*potentialWindow n z := by
  let A : ℝ := 1+Real.log (1+B)+|Real.log η|
  let K : ℝ := (3*(G.rowConstR:ℝ)+3*(G.colConstR:ℝ))*A+G.rowConst+G.colConst
  have hlogB : 0 ≤ Real.log (1+B) := Real.log_nonneg (by linarith)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  refine ⟨K,by dsimp [K]; positivity,?_⟩
  intro n hn z hclear
  have hnR : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  have hnC : (n:ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  let M : ℝ := (n:ℝ)*(1+B)*(1+‖z‖)
  have hM : 1 ≤ M := by
    have hF : 1 ≤ (1+B)*(1+‖z‖) := by nlinarith [norm_nonneg z,mul_nonneg hB (norm_nonneg z)]
    dsimp [M]
    nlinarith
  have hd (r : ℝ) (hr : r ∈ Icc (0:ℝ) (B*n)) : η ≤ ‖(n:ℂ)*z-(r:ℂ)‖ := by
    have ht : r/(n:ℝ) ∈ Icc (0:ℝ) B :=
      ⟨div_nonneg hr.1 hn0.le,(div_le_iff₀ hn0).mpr hr.2⟩
    have he : (n:ℂ)*z-(r:ℂ) = (n:ℂ)*(z-((r/(n:ℝ):ℝ):ℂ)) := by
      push_cast
      field_simp
    rw [he,norm_mul,Complex.norm_natCast]
    nlinarith [hclear _ ht]
  have hu (r : ℝ) (hr : r ∈ Icc (0:ℝ) (B*n)) : ‖(n:ℂ)*z-(r:ℂ)‖ ≤ M := by
    calc
      _ ≤ ‖(n:ℂ)*z‖+‖(r:ℂ)‖ := norm_sub_le _ _
      _ = (n:ℝ)*‖z‖+r := by
        rw [norm_mul,Complex.norm_natCast,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hr.1]
      _ ≤ M := by
        dsimp [M]
        have hprod : 0 ≤ (n:ℝ)*B*‖z‖ := by positivity
        nlinarith [hr.2]
  have hlogM : Real.log M = Real.log (n:ℝ)+Real.log (1+B)+Real.log (1+‖z‖) := by
    dsimp [M]
    rw [Real.log_mul (by positivity) (by positivity),Real.log_mul hn0.ne' (by positivity)]
  have hW := potentialWindow_one_le n z
  have hln : Real.log (n:ℝ) ≤ Real.log (n+1:ℝ) := Real.log_le_log hn0 (by linarith)
  have hLM : Real.log M+|Real.log η| ≤ A*potentialWindow n z := by
    have hS := le_mul_of_one_le_right (add_nonneg hlogB (abs_nonneg (Real.log η))) hW
    rw [hlogM]
    dsimp [A,potentialWindow] at *
    nlinarith
  have hk : |kern ((n:ℂ)*z) (B*n)| ≤ Real.log M+|Real.log η| := by
    rw [kern_eq_elog,elog,abs_neg]
    exact log_norm_bound hη hM (hd _ ⟨by positivity,le_rfl⟩) (hu _ ⟨by positivity,le_rfl⟩)
  have herr : |kern ((n:ℂ)*z) (B*n)|+2*(Real.log M-Real.log η) ≤
      3*A*potentialWindow n z := by
    have h1 : |kern ((n:ℂ)*z) (B*n)|+2*(Real.log M-Real.log η) ≤
        3*(Real.log M+|Real.log η|) := by linarith [neg_le_abs (Real.log η)]
    exact h1.trans (by nlinarith [hLM])
  have hz : (n:ℂ)*z/(n:ℂ)=z := by field_simp
  have hr := G.rows_ps_scaled hn ((n:ℂ)*z) hB hBc hBr hη hd hu
  have hc := G.cols_ps_scaled hn ((n:ℂ)*z) hB hBc hBq hη hd hu
  rw [hz] at hr hc
  have hlognW : Real.log (n:ℝ) ≤ potentialWindow n z := by
    dsimp [potentialWindow]
    have hh := Real.log_nonneg (show (1:ℝ)≤1+‖z‖ by linarith [norm_nonneg z])
    linarith
  have hrow : |(∑ j ∈ (G.geometry n).rows, elog z ((j:ℂ)/(n:ℂ)))-
      n*ppotC G.rowPieces z| ≤ ((G.rowConstR:ℝ)*(3*A)+G.rowConst)*potentialWindow n z := by
    apply hr.trans
    have h1 := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg G.rowConstR)
    have h2 := mul_le_mul_of_nonneg_left hlognW (Nat.cast_nonneg G.rowConst)
    nlinarith
  have hcol : |(∑ j ∈ (G.geometry n).cols, elog z ((j:ℂ)/(n:ℂ)))-
      n*ppotC G.colPieces z| ≤ ((G.colConstR:ℝ)*(3*A)+G.colConst)*potentialWindow n z := by
    apply hc.trans
    have h1 := mul_le_mul_of_nonneg_left herr (Nat.cast_nonneg G.colConstR)
    have h2 := mul_le_mul_of_nonneg_left hlognW (Nat.cast_nonneg G.colConst)
    nlinarith
  calc
    _ = |((∑ j ∈ (G.geometry n).rows, elog z ((j:ℂ)/(n:ℂ)))-n*ppotC G.rowPieces z)+
        ((∑ j ∈ (G.geometry n).cols, elog z ((j:ℂ)/(n:ℂ)))-n*ppotC G.colPieces z)| := by
      congr 1
      unfold BlockGeom.nodePot
      ring
    _ ≤ _ := abs_add_le _ _
    _ ≤ _ := add_le_add hrow hcol
    _ = K*potentialWindow n z := by dsimp [K]; ring

#print axioms full_node_potential_error
end CatalanCore.Uniform.Decay.Machine.Lowner.NodeEnergy

