module

public import CatalanCore.Uniform.Decay.Machine.RH.Signs.BandCollar

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology Set Metric MeasureTheory

theorem extend_real_strip {a b η : ℝ} (hab : a ≤ b)
    (hsep : ∀ x ∈ Icc a b, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ)-1‖) :
    ∃ A < a, ∃ B > b, ∀ x ∈ Icc A B, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ)-1‖ := by
  let O : Set ℝ := {x | η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ)-1‖}
  have hO : IsOpen O := (isOpen_lt continuous_const (show Continuous (fun x : ℝ => ‖(x : ℂ)‖) by fun_prop)).inter
    (isOpen_lt continuous_const (show Continuous (fun x : ℝ => ‖(x : ℂ)-1‖) by fun_prop))
  obtain ⟨r,hr,hra⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (hsep a ⟨le_rfl,hab⟩))
  obtain ⟨s,hs,hsb⟩ := Metric.mem_nhds_iff.mp (hO.mem_nhds (hsep b ⟨hab,le_rfl⟩))
  refine ⟨a-r/2,by linarith,b+s/2,by linarith,?_⟩
  intro x hx
  by_cases hxa : x < a
  · apply hra
    rw [mem_ball,Real.dist_eq,abs_of_neg (sub_neg.mpr hxa)]
    linarith [hx.1]
  by_cases hbx : b < x
  · apply hsb
    rw [mem_ball,Real.dist_eq,abs_of_pos (sub_pos.mpr hbx)]
    linarith [hx.2]
  exact hsep x ⟨le_of_not_gt hxa,le_of_not_gt hbx⟩

theorem correctedPotential_change_reference {f y₀ y₁ : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {α β κ η a b : ℝ} (hη : 0 < η)
    (hma : MeetAt (1/2) a y₀ y₁) (hmb : MeetAt (1/2) b y₀ y₁)
    (hy₀ : DifferentiableOn ℂ y₀ {z | 0 < z.im}) (hy₁ : DifferentiableOn ℂ y₁ {z | 0 < z.im})
    (hfd : ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (y₀ z-y₁ z-(α : ℂ)/Beta.sqUpper z-(β : ℂ)/(z-1)-(κ : ℂ)/z) z)
    {z : ℂ} (hz : 0 < z.im)
    (hna : ∀ t ∈ Ioo (0 : ℝ) 1, η < ‖(a : ℂ)+(t : ℂ)*(z-a)‖ ∧ η < ‖(a : ℂ)+(t : ℂ)*(z-a)-1‖)
    (hnb : ∀ t ∈ Ioo (0 : ℝ) 1, η < ‖(b : ℂ)+(t : ℂ)*(z-b)‖ ∧ η < ‖(b : ℂ)+(t : ℂ)*(z-b)-1‖)
    (hbase : correctedPotential f α β κ η a = correctedPotential f α β κ η b) :
    (∫ t : ℝ in (0 : ℝ)..1, (z-a)*(y₀ ((a : ℂ)+(t : ℂ)*(z-a))-y₁ ((a : ℂ)+(t : ℂ)*(z-a)))).re =
      (∫ t : ℝ in (0 : ℝ)..1, (z-b)*(y₀ ((b : ℂ)+(t : ℂ)*(z-b))-y₁ ((b : ℂ)+(t : ℂ)*(z-b)))).re := by
  rw [correctedPotential_segment_integral hf hη hma hy₀ hy₁ hfd hz hna,
    correctedPotential_segment_integral hf hη hmb hy₀ hy₁ hfd hz hnb,hbase]

theorem correctedPotential_reference_germ {f y₀ y₁ : ℂ → ℂ}
    (hf : ContinuousOn f {z : ℂ | 0 ≤ z.im}) {α β κ η a b : ℝ} (hη : 0 < η) (hab : a ≤ b)
    (hma : MeetAt (1/2) a y₀ y₁) (hmb : MeetAt (1/2) b y₀ y₁)
    (hy₀ : DifferentiableOn ℂ y₀ {z | 0 < z.im}) (hy₁ : DifferentiableOn ℂ y₁ {z | 0 < z.im})
    (hfd : ∀ z : ℂ, 0 < z.im → HasDerivAt f
      (y₀ z-y₁ z-(α : ℂ)/Beta.sqUpper z-(β : ℂ)/(z-1)-(κ : ℂ)/z) z)
    (hsep : ∀ x ∈ Icc a b, η < ‖(x : ℂ)‖ ∧ η < ‖(x : ℂ)-1‖)
    (hbase : correctedPotential f α β κ η a = correctedPotential f α β κ η b) :
    ∀ᶠ z : ℂ in 𝓝 (b : ℂ), 0 < z.im →
      (∫ t : ℝ in (0 : ℝ)..1, (z-a)*(y₀ ((a : ℂ)+(t : ℂ)*(z-a))-y₁ ((a : ℂ)+(t : ℂ)*(z-a)))).re =
        (∫ t : ℝ in (0 : ℝ)..1, (z-b)*(y₀ ((b : ℂ)+(t : ℂ)*(z-b))-y₁ ((b : ℂ)+(t : ℂ)*(z-b)))).re := by
  obtain ⟨A,hAa,B,hBb,hstrip⟩ := extend_real_strip hab hsep
  have hAb : A < b := lt_of_lt_of_le hAa hab
  have he := (Complex.continuous_re.tendsto (b : ℂ)).eventually (Ioo_mem_nhds hAb hBb)
  filter_upwards [he] with z hz
  intro him
  apply correctedPotential_change_reference hf hη hma hmb hy₀ hy₁ hfd him ?_ ?_ hbase
  · intro t ht
    exact segment_norms_of_real_strip hstrip ⟨hAa.le,by linarith⟩ ⟨hz.1.le,hz.2.le⟩ ⟨ht.1.le,ht.2.le⟩
  · intro t ht
    exact segment_norms_of_real_strip hstrip ⟨hAb.le,hBb.le⟩ ⟨hz.1.le,hz.2.le⟩ ⟨ht.1.le,ht.2.le⟩

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

