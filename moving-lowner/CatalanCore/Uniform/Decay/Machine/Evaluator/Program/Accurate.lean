module

public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Complete
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Geometry
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Program.Tail

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.ProgramAux

open MeasureTheory Filter Topology Set

private theorem rational_grid {η : ℚ} (hη : 0 < (η : ℝ)) (hη' : (η : ℝ) < 1 / 2)
    {H j : ℕ} (hH : 1 ≤ H) (hj : j ≤ H) :
    ((η : ℝ) ≤ (((1 / 2 : ℚ) + j * ((1 / 2 - η) / H) : ℚ) : ℝ) ∧
      (((1 / 2 : ℚ) + j * ((1 / 2 - η) / H) : ℚ) : ℝ) ≤ 1 - η) ∧
    ((η : ℝ) ≤ (((1 / 2 : ℚ) + j * (-(1 / 2 - η) / H) : ℚ) : ℝ) ∧
      (((1 / 2 : ℚ) + j * (-(1 / 2 - η) / H) : ℚ) : ℝ) ≤ 1 - η) := by
  have hup : (((1 / 2 : ℚ) + j * ((1 / 2 - η) / H) : ℚ) : ℝ) =
      1 / 2 + (j : ℝ) * ((1 / 2 - (η : ℝ)) / H) := by push_cast; ring
  have hdown : (((1 / 2 : ℚ) + j * (-(1 / 2 - η) / H) : ℚ) : ℝ) =
      1 / 2 + (j : ℝ) * (-(1 / 2 - (η : ℝ)) / H) := by push_cast; ring
  rw [hup, hdown]
  exact grid_bounds hη hη' hH hj

theorem evaluate_accurate_aux {n : ℕ} (A : CurveIntegral n) (x : Fin n → ℝ) (hx : A.BoundedNear x)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ p : Params, ∃ δ > (0 : ℝ), ∀ lo hi : Fin n → ℚ,
      (∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δ) →
        ∃ I, evaluate A lo hi p = some I ∧ (I.2 : ℝ) - I.1 < ε := by
  obtain ⟨y, hy, hb⟩ := hx.self_of_nhds
  obtain ⟨e, he0, heε⟩ := exists_rat_btwn (show (0 : ℝ) < ε / 8 by positivity)
  have he : (0 : ℚ) < e := by exact_mod_cast he0
  have htail := (tailBudget_tendsto A.C hb.1).eventually (gt_mem_nhds (show (0 : ℝ) < ε / 4 by positivity))
  obtain ⟨L, hL, hLe⟩ := ((eventually_ge_atTop 2).and htail).exists
  let η := cutoff A.s L
  obtain ⟨hη, hη'⟩ := cutoff_bounds A.s hL
  obtain ⟨ρs, hρs, hs⟩ := Search.start_accurate hy
  obtain ⟨ρt, hρt, ht⟩ := Search.step_accurate hy hη he
  obtain ⟨ρ, hρ0, hρlt⟩ := exists_rat_btwn (lt_min hρs hρt)
  have hρ : (0 : ℚ) < ρ := by exact_mod_cast hρ0
  obtain ⟨M, δs, hδs, hs⟩ := hs ρ hρ (hρlt.le.trans (min_le_left _ _))
  obtain ⟨h, hh, δt, hδt, ht⟩ := ht ρ hρ (hρlt.le.trans (min_le_right _ _))
  obtain ⟨H, hH, hmesh⟩ := choose_mesh hη' hh
  let p : Params := ⟨L, H, ρ, e, M, 0, 0⟩
  refine ⟨p, min δs δt, lt_min hδs hδt, fun lo hi hbox => ?_⟩
  have hboxs : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δs :=
    fun i => ⟨(hbox i).1, (hbox i).2.1, (hbox i).2.2.trans_le (min_le_left _ _)⟩
  have hboxt : ∀ i, (lo i : ℝ) ≤ x i ∧ x i ≤ hi i ∧ (hi i : ℝ) - lo i < δt :=
    fun i => ⟨(hbox i).1, (hbox i).2.1, (hbox i).2.2.trans_le (min_le_right _ _)⟩
  have hbox' : InBox lo hi x := fun i => ⟨(hbox i).1, (hbox i).2.1⟩
  have hstart : (starter A lo hi p).isSome :=
    orElse_isSome _ _ (hs p rfl rfl lo hi hboxs)
  cases hc : starter A lo hi p with
  | none => simp [hc] at hstart
  | some c =>
    have hw : ‖toC c - y ((1 / 2 : ℚ) : ℝ)‖ ≤ p.ρ := by
      have hs' := starter_sound hc x hbox' y hy
      simpa only [norm_sub_rev, Rat.cast_div, Rat.cast_one, Rat.cast_ofNat] using hs'
    have hmarch (d : ℚ)
        (hgrid : ∀ j ≤ H, (η : ℝ) ≤ (((1 / 2 : ℚ) + j * d : ℚ) : ℝ) ∧
          (((1 / 2 : ℚ) + j * d : ℚ) : ℝ) ≤ 1 - η)
        (hd : |(d : ℝ)| ≤ h) : (march (stepper A lo hi p) d H (1 / 2) c).isSome := by
      apply march_succeeds (fun a b w s ha hb hs => stepper_sound ha hb hs) hbox' hy d H (1 / 2) c
      · intro j hj
        exact ⟨hη.trans_le (hgrid j hj).1, lt_of_le_of_lt (hgrid j hj).2 (by linarith)⟩
      · intro j hj w hw'
        let a : ℚ := 1 / 2 + j * d
        let b : ℚ := 1 / 2 + ((j + 1 : ℕ) : ℚ) * d
        have hd' : |(b : ℝ) - a| = |(d : ℝ)| := by dsimp [a, b]; push_cast; congr 1; ring
        have hsimple := ht p rfl rfl lo hi hboxt a b w
          (hgrid j hj.le).1 (hgrid j hj.le).2 (hgrid (j + 1) (by omega)).1 (hgrid (j + 1) (by omega)).2
          (by rw [hd']; exact hd) hw'
        exact orElse_isSome _ _ hsimple
      · exact hw
    let d₁ : ℚ := (1 / 2 - η) / H
    let d₀ : ℚ := -(1 / 2 - η) / H
    have hd₁ : |(d₁ : ℝ)| ≤ h := by
      have heq : (d₁ : ℝ) = (1 / 2 - (η : ℝ)) / H := by dsimp [d₁]; push_cast; ring
      rw [heq, abs_of_nonneg (by positivity)]
      exact hmesh
    have hd₀ : |(d₀ : ℝ)| ≤ h := by
      have heq : d₀ = -d₁ := by dsimp [d₀, d₁]; ring
      simpa only [heq, Rat.cast_neg, abs_neg] using hd₁
    have hm₁ := hmarch d₁ (fun j hj => (rational_grid hη hη' hH hj).1) hd₁
    have hm₀ := hmarch d₀ (fun j hj => (rational_grid hη hη' hH hj).2) hd₀
    cases hI₁ : march (stepper A lo hi p) d₁ H (1 / 2) c with
    | none => simp only [hI₁, Option.isSome, reduceCtorEq] at hm₁
    | some I₁ =>
      cases hI₀ : march (stepper A lo hi p) d₀ H (1 / 2) c with
      | none => simp only [hI₀, Option.isSome, reduceCtorEq] at hm₀
      | some I₀ =>
        let E : ℚ := 2 * e + tailBudget A.C A.s L
        refine ⟨(I₁.1 - I₀.1 - E, I₁.1 - I₀.1 + E), ?_, ?_⟩
        · have hguard : A.s < 1 ∧ 2 ≤ p.L ∧ 1 ≤ p.H ∧ 0 < p.ρ := ⟨hb.1, hL, hH, hρ⟩
          rw [evaluate, if_pos hguard]
          change (match starter A lo hi p with
            | none => none
            | some c => match march (stepper A lo hi p) d₁ H (1 / 2) c,
                march (stepper A lo hi p) d₀ H (1 / 2) c with
              | some J₁, some J₀ => some (J₁.1 - J₀.1 - E, J₁.1 - J₀.1 + E)
              | _, _ => none) = _
          simp only [hc, hI₁, hI₀]
        · simp only [Rat.cast_add, Rat.cast_sub]
          dsimp [E]
          push_cast
          linarith

end CatalanCore.Uniform.Decay.Machine.ProgramAux
