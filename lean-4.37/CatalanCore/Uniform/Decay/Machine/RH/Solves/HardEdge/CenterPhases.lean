module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.RowBandLeft
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge.RootContinuity

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
open Complex Filter Topology Set CatalanMeasure.Parametric

theorem phase_zero_im_center {P : Parameters} (C : Curve P) :
    (C.g 0 (-1)).im = -(C.g 2 ((1 + C.m₁) / 2)).im := by
  let y : ℝ := (-1 + C.cb) / 2
  have hy : y ∈ C.interval 2 := by
    change -1 < y ∧ y < C.cb
    dsimp [y]
    constructor <;> linarith [C.order.2.1]
  have hc : (-1 : ℝ) ∈ closure (C.interval 2) := by
    rw [Seams.interval_closure]
    change -1 ∈ Icc (-1) C.cb
    exact ⟨le_rfl, C.order.2.1.le⟩
  have hp := Seams.imaginary_pair_eq_closure C 2 0 hc (subset_closure hy)
  have hv := Seams.imaginary_sums C 2 y hy 0
  have ha : Seams.angle (-1) = Real.pi := by
    norm_num [Seams.angle, Beta.z₂, Beta.sq, Complex.log_I]
  simp only [Ends.sheet, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at hp hv
  dsimp [Seams.sums] at hv
  dsimp [Seams.imaginary, Seams.coefficient] at hp hv
  rw [ha] at hp
  norm_num at hp hv
  linarith

/-- Continuity extends the shared left-band normalization to its hard endpoint. -/
theorem nominal_row_center {P : Parameters} (hP : Admissible P) (C : Curve P)
    (j : ℕ) (o : Offset P) :
    Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 (-1)) - C.g 2 (-1))) *
      Seams.rowProduct (Beta.nominal P j) (-1) =
      sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ := by
  let f : ℝ → ℂ := fun x => Complex.exp ((P.n0*j : ℝ) * (star (C.g 0 x) - C.g 2 x)) *
    Seams.rowProduct (Beta.nominal P j) x
  have hg (a : Fin 4) : Continuous (fun x : ℝ => C.g a x) :=
    continuousOn_univ.mp ((C.g_cont a).comp Complex.continuous_ofReal.continuousOn (by intro x _; simp))
  have hq : ContinuousAt (fun x : ℝ => Beta.z₂ x) (-1) := by
    have hglobal : Continuous (fun x : ℝ => Beta.z₂ x) :=
      continuousOn_z₂_upper.comp_continuous Complex.continuous_ofReal (fun _ => by simp)
    exact hglobal.continuousAt
  have hr : ContinuousAt (fun x : ℝ => Seams.rowProduct (Beta.nominal P j) x) (-1) := by
    dsimp [Seams.rowProduct]
    apply ContinuousAt.mul
    · apply ContinuousAt.mul
      · exact hq.zpow₀ _ (Or.inl (Beta.z₂_ne_zero ((-1 : ℝ) : ℂ)))
      · fun_prop (disch := norm_num)
    · fun_prop (disch := norm_num)
  have hf : ContinuousAt f (-1) := by
    exact (continuousAt_const.mul (((hg 0).continuousAt.star).sub (hg 2).continuousAt)).cexp.mul hr
  have he : ∀ᶠ x : ℝ in 𝓝[<] (-1),
      f x = sign P o ⟨j % 2, Nat.mod_lt j (by norm_num)⟩ := by
    filter_upwards [nhdsWithin_le_nhds (lt_mem_nhds C.order.1), self_mem_nhdsWithin] with x hlow hhigh
    exact Seams.nominal_row_band_left hP C j o ⟨hlow, hhigh⟩
  have ht : Tendsto f (𝓝[<] (-1)) (𝓝 (f (-1))) := hf.continuousWithinAt.tendsto
  have hresult := tendsto_nhds_unique ht (tendsto_const_nhds.congr' (he.mono fun _ hx => hx.symm))
  simpa only [f, Complex.ofReal_neg, Complex.ofReal_one] using hresult

end CatalanCore.Uniform.Decay.Machine.RH.Solves.HardEdge
