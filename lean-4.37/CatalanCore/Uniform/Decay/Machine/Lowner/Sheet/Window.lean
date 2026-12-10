module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ArcLog
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.Algebra
public import Mathlib.Analysis.Analytic.Uniqueness

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex Metric
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux

/-- A connected local Plemelj chart, wholly above the axis and away from the arc ends. -/
structure ShoreWindow (L : AnalyticLeg) (t : ℝ) where
  V : Set ℂ
  isOpen : IsOpen V
  center : (t : ℂ) ∈ V
  subset : V ⊆ L.W
  connected : IsPreconnected V
  injective : InjOn L.γ V
  regular : ∀ τ ∈ V, deriv L.γ τ ≠ 0
  image_open : IsOpen (L.γ '' V)
  above : ∀ τ ∈ V, 0 < (L.γ τ).im
  ends : ∀ τ ∈ V, L.γ τ ≠ L.γ 0 ∧ L.γ τ ≠ L.γ 1
  Ep : ℂ → ℂ
  Em : ℂ → ℂ
  Ep_hol : DifferentiableOn ℂ Ep (L.γ '' V)
  Em_hol : DifferentiableOn ℂ Em (L.γ '' V)
  plus : ∀ τ ∈ V, 0 < τ.im → arcLog L (L.γ τ) = Ep (L.γ τ)
  minus : ∀ τ ∈ V, τ.im < 0 → arcLog L (L.γ τ) = Em (L.γ τ)
  jump : ∀ τ ∈ V, Ep (L.γ τ) - Em (L.γ τ) = 2 * (Real.pi : ℂ) * I
  real : ∀ τ ∈ V, L.γ τ ∈ L.arc ↔ τ.im = 0

theorem exists_shoreWindow (L : AnalyticLeg) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1)
    (hup : 0 < (L.γ (t : ℂ)).im) : Nonempty (ShoreWindow L t) := by
  obtain ⟨V, Tp, Tm, hV, htV, hVW, hinj, hder, hopen, hdp, hdm, hp, hm, hj, hreal⟩ :=
    plemelj L L.analyticOnNhd.deriv.differentiableOn ht
  have h0 : L.γ (t : ℂ) ≠ L.γ 0 := by
    intro he
    have hh := L.injOn (Ioo_subset_Icc_self ht) (show (0 : ℝ) ∈ Icc 0 1 by norm_num) he
    exact ht.1.ne' hh
  have h1 : L.γ (t : ℂ) ≠ L.γ 1 := by
    intro he
    have hh := L.injOn (Ioo_subset_Icc_self ht) (show (1 : ℝ) ∈ Icc 0 1 by norm_num) he
    exact ht.2.ne hh
  let B : Set ℂ := upper ∩ {L.γ 0, L.γ 1}ᶜ
  have hB : IsOpen B := upper_open.inter ((isClosed_singleton.union isClosed_singleton).isOpen_compl)
  have hgood : IsOpen (V ∩ L.γ ⁻¹' B) :=
    (L.continuousOn_γ.mono hVW).isOpen_inter_preimage hV hB
  have htgood : (t : ℂ) ∈ V ∩ L.γ ⁻¹' B := ⟨htV, hup, by simp [h0, h1]⟩
  obtain ⟨ε, hε, he⟩ := Metric.isOpen_iff.mp hgood _ htgood
  have heV : ball (t : ℂ) ε ⊆ V := fun τ hτ => (he hτ).1
  have heW : ball (t : ℂ) ε ⊆ L.W := heV.trans hVW
  have heder : ∀ τ ∈ ball (t : ℂ) ε, deriv L.γ τ ≠ 0 := fun τ hτ => hder τ (heV hτ)
  refine ⟨{
    V := ball (t : ℂ) ε
    isOpen := Metric.isOpen_ball
    center := mem_ball_self hε
    subset := heW
    connected := (convex_ball _ _).isPreconnected
    injective := hinj.mono heV
    regular := heder
    image_open := image_open_of_deriv Metric.isOpen_ball heW heder
    above := fun τ hτ => (he hτ).2.1
    ends := ?_
    Ep := -Tp
    Em := -Tm
    Ep_hol := hdp.neg.mono (image_mono heV)
    Em_hol := hdm.neg.mono (image_mono heV)
    plus := ?_
    minus := ?_
    jump := ?_
    real := fun τ hτ => hreal τ (heV hτ)
  }⟩
  · intro τ hτ
    have hh := (he hτ).2.2
    simpa only [mem_compl_iff, mem_insert_iff, mem_singleton_iff, not_or] using hh
  · intro τ hτ hi
    rw [arcLog_eq_neg_transform]
    change -legTransform L (deriv L.γ) (L.γ τ) = -Tp (L.γ τ)
    rw [hp τ (heV hτ) hi]
  · intro τ hτ hi
    rw [arcLog_eq_neg_transform]
    change -legTransform L (deriv L.γ) (L.γ τ) = -Tm (L.γ τ)
    rw [hm τ (heV hτ) hi]
  · intro τ hτ
    have hh := hj τ (heV hτ)
    rw [div_self (heder τ hτ)] at hh
    change -Tp (L.γ τ) - -Tm (L.γ τ) = _
    linear_combination -hh

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.exists_shoreWindow
