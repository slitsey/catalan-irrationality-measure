module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Regular
public import CatalanCore.Uniform.Decay.Machine.Lowner.Solves.Energy
public import CatalanCore.Uniform.Decay.Machine.Lowner.Deficit.Shift

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner

open Set Filter Topology Metric MeasureTheory
open CatalanCore.Uniform.Decay.Class CatalanCore.Decay.ComplexEnergy
open SolvesAux PathAux

theorem exists_solving_charge_nonneg (D : ClassDRationalDesign) (σ : Measure ℂ)
    {b A : ℝ} (hball : BallMajA σ b A 1) (hmass : σ.real univ = (D.blocks.totalMass : ℝ))
    (L J dd ρ : ℝ) (hJ : J < 0) (hρ : 0 ≤ ρ)
    (hG : UpperEscapeHypotheses (idealGap D σ L))
    (hsym : ∀ z : ℂ, idealGap D σ L (star z) = idealGap D σ L z)
    {K : Set ℂ} (hK : FreeArcHypotheses (idealGap D σ L) J K)
    (hprobe : ∀ j : Fin D.blocks.common.n, ∀ t ∈ Icc
      ((D.blocks.common.block j).u : ℝ) ((D.blocks.common.block j).v : ℝ), -ρ ≤ idealGap D σ L (t : ℂ))
    (hdd : helperDeficit D (fun t : ℝ => idealGap D σ L (t : ℂ)) J ≤ dd) :
    ∀ δ > 0, ∃ (x : ℝ) (C : Curve (ep D)),
      x < 0 ∧ C.σ = (fun _ => σ) ∧ C.ℓ = (fun _ => 2*L-δ) ∧ C.dd = (fun _ => dd) ∧
      C.pt = resolve D x ∧ AllowedContour D C.pt (C.Γ 0) ∧ C.Solves ρ 1 (countError D) ∧
      C.D = idealRate D σ L dd - (D.blocks.totalMass : ℝ)*δ := by
  haveI : IsFiniteMeasure σ := ⟨lt_of_le_of_lt (BallArcAux.mass_le hball) ENNReal.ofReal_lt_top⟩
  intro δ hδ
  have hc : Continuous (fun t : ℝ => idealGap D σ L (t : ℂ)) :=
    hG.continuous.comp_continuous Complex.continuous_ofReal (fun t => by simp)
  have hGJ : idealGap D σ L (J : ℂ) = 0 := le_antisymm (hG.boundary J) (hK.level _ hK.base)
  obtain ⟨r, hr, hnear⟩ := Metric.continuousAt_iff.mp hc.continuousAt δ hδ
  have hmove : ∀ x ∈ ball J r, ∀ t ∈ uIcc J x, -δ < idealGap D σ L (t : ℂ) := by
    intro x hx t ht
    have hxb : -r < x-J ∧ x-J < r := by simpa only [mem_ball, Real.dist_eq, abs_lt] using hx
    have htj : dist t J < r := by
      rw [Real.dist_eq, abs_lt]
      rcases mem_uIcc.mp ht with ht | ht <;> constructor <;> linarith [ht.1, ht.2]
    have hh := hnear htj
    rw [Real.dist_eq, hGJ, sub_zero] at hh
    exact (abs_lt.mp hh).1
  obtain ⟨x, Γ, hxnear, hxneg, hallowed, hlevel, Lγ, γ, y, T, hγ, hT, hΓ, htail, _, _⟩ :=
    exists_allowedContour D hG hJ hK hδ (ball_mem_nhds J hr)
  let C := chargeCurve D σ L δ dd x Γ
  have hfield : ∀ t : ℝ, siteField D C 0 t = idealGap D σ L (t : ℂ)+2*L := by
    intro t
    rw [chargeCurve_siteField]
    unfold idealGap
    ring
  have hcap : capacityDeficit D C ρ ≤ dd :=
    capacityDeficit_le_helper_of_shift D C (fun t : ℝ => idealGap D σ L (t : ℂ)) hc
      ρ δ J x (2*L) dd hρ hδ rfl rfl hfield hprobe (hmove x hxnear) hdd
  have hsol : C.Solves ρ 1 (countError D) :=
    chargeCurve_solves D σ L δ dd x ρ Γ hball hmass hG hsym hγ hΓ hT htail hlevel hcap
  exact ⟨x, C, hxneg, rfl, rfl, rfl, rfl, hallowed, hsol, chargeCurve_energy D σ L δ dd x Γ⟩

#print axioms exists_solving_charge_nonneg

end CatalanCore.Uniform.Decay.Machine.Lowner
