module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Contour.Bounds

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Set

theorem abs_arg_arccos {z : ℂ} (hz : z ≠ 0) : |z.arg| = Real.arccos (z.re/‖z‖) := by
  by_cases him : 0 ≤ z.im
  · rw [abs_of_nonneg (Complex.arg_nonneg_iff.mpr him), Complex.arg_of_im_nonneg_of_ne_zero him hz]
  · rw [Complex.arg_of_im_neg (lt_of_not_ge him), abs_neg, abs_of_nonneg (Real.arccos_nonneg _)]

theorem abs_arg_continuousOn {α : Type*} [TopologicalSpace α] {K : Set α} {f : α → ℂ}
    (hf : ContinuousOn f K) (hf0 : ∀ z ∈ K, f z ≠ 0) :
    ContinuousOn (fun z => |(f z).arg|) K := by
  have hc : ContinuousOn (fun z => Real.arccos ((f z).re/‖f z‖)) K :=
    Real.continuous_arccos.comp_continuousOn
      ((Complex.continuous_re.comp_continuousOn hf).div hf.norm
        (fun z hz => norm_ne_zero_iff.mpr (hf0 z hz)))
  exact hc.congr (fun z hz => abs_arg_arccos (hf0 z hz))

theorem compact_angle_margins {α : Type*} [TopologicalSpace α] {A B : Set α} {f : α → ℂ}
    (hA : IsCompact A) (hB : IsCompact B) (hfA : ContinuousOn f A) (hfB : ContinuousOn f B)
    (h0A : ∀ z ∈ A, f z ≠ 0) (h0B : ∀ z ∈ B, f z ≠ 0)
    (hplain : ∀ z ∈ A, |(f z).arg| < Real.pi)
    (hlens : ∀ z ∈ B, Real.pi/3 < |(f z).arg|) :
    ∃ θ ∈ Ioo (0 : ℝ) (Real.pi/2),
      (∀ z ∈ A, |(f z).arg| ≤ Real.pi-θ) ∧
      (∀ z ∈ B, Real.pi/3+θ ≤ |(f z).arg|) := by
  obtain ⟨a,ha,hpa⟩ := Seams.uniform_negative hA
    ((abs_arg_continuousOn hfA h0A).sub continuousOn_const)
    (fun z hz => sub_neg.mpr (hplain z hz))
  obtain ⟨b,hb,hpb⟩ := Seams.uniform_negative hB
    (continuousOn_const.sub (abs_arg_continuousOn hfB h0B))
    (fun z hz => sub_neg.mpr (hlens z hz))
  let θ : ℝ := min (Real.pi/4) (min a b)
  have hθ : 0 < θ := lt_min (by positivity) (lt_min ha hb)
  have hθπ : θ < Real.pi/2 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  have hθa : θ ≤ a := le_trans (min_le_right _ _) (min_le_left _ _)
  have hθb : θ ≤ b := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨θ,⟨hθ,hθπ⟩,?_,?_⟩
  · intro z hz
    have hh := hpa z hz
    change |(f z).arg| - Real.pi ≤ -a at hh
    linarith
  · intro z hz
    have hh := hpb z hz
    change Real.pi/3 - |(f z).arg| ≤ -b at hh
    linarith

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
