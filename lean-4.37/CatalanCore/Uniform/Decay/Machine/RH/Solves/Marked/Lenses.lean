module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Frames

@[expose] public section
set_option autoImplicit false
set_option linter.style.longLine false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked

open Filter Topology Set Bornology CatalanMeasure.Parametric

/-- Every ordered opening vanishes whenever its set and reflected set are avoided. -/
theorem lensMatrix_eventually_one (P : Parameters) (D : Lenses) (l : Filter ℂ)
    (hstar : Tendsto (star : ℂ → ℂ) l l)
    (hl : ∀ᶠ z in l, z ∉ D.left) (hr : ∀ᶠ z in l, z ∉ D.right)
    (hrl : ∀ᶠ z in l, z ∉ D.rowLeft) (hrr : ∀ᶠ z in l, z ∉ D.rowRight)
    (hc : ∀ᶠ z in l, z ∉ D.column) :
    ∀ᶠ z in l, ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, lensMatrix P D j t k o z = 1 := by
  filter_upwards [hl, hr, hrl, hrr, hc, hstar.eventually hrl, hstar.eventually hrr,
      hstar.eventually hc] with z hzL hzR hzRL hzRR hzC hzRLS hzRRS hzCS
  intro j t k o
  have hzRLS' : (starRingEnd ℂ) z ∉ D.rowLeft := by simpa only [starRingEnd_apply] using hzRLS
  have hzRRS' : (starRingEnd ℂ) z ∉ D.rowRight := by simpa only [starRingEnd_apply] using hzRRS
  have hzCS' : (starRingEnd ℂ) z ∉ D.column := by simpa only [starRingEnd_apply] using hzCS
  simp [lensMatrix, signedOpening, hzL, hzR, hzRL, hzRR, hzC, hzRLS', hzRRS', hzCS']

theorem lensMatrix_one_near_real (P : Parameters) (D : Lenses) (e : ℝ)
    (hl : (e : ℂ) ∉ closure D.left) (hr : (e : ℂ) ∉ closure D.right)
    (hrl : (e : ℂ) ∉ closure D.rowLeft) (hrr : (e : ℂ) ∉ closure D.rowRight)
    (hc : (e : ℂ) ∉ closure D.column) :
    ∀ᶠ z in 𝓝 (e : ℂ), ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, lensMatrix P D j t k o z = 1 := by
  have hav (U : Set ℂ) (hU : (e : ℂ) ∉ closure U) : ∀ᶠ z in 𝓝 (e : ℂ), z ∉ U := by
    have hn : ∀ᶠ z in 𝓝 (e : ℂ), z ∉ closure U := isClosed_closure.isOpen_compl.mem_nhds hU
    exact hn.mono (fun _ hz hm => hz (subset_closure hm))
  have hstar : Tendsto (star : ℂ → ℂ) (𝓝 (e : ℂ)) (𝓝 (e : ℂ)) := by
    simpa using continuous_star.tendsto (e : ℂ)
  exact lensMatrix_eventually_one P D _ hstar (hav _ hl) (hav _ hr) (hav _ hrl) (hav _ hrr) (hav _ hc)

theorem lensMatrix_one_at_infinity {P : Parameters} {C : Curve P} {δ : ℝ}
    (D : Lenses) (hD : D.Adapted C δ) :
    ∀ᶠ z in cobounded ℂ, ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, lensMatrix P D j t k o z = 1 := by
  have hstar : Tendsto (star : ℂ → ℂ) (cobounded ℂ) (cobounded ℂ) := by
    apply tendsto_norm_atTop_iff_cobounded.mp
    simpa only [norm_star] using tendsto_norm_cobounded_atTop (E := ℂ)
  exact lensMatrix_eventually_one P D _ hstar hD.bounded_left hD.bounded_right
    hD.bounded_rowLeft hD.bounded_rowRight hD.bounded_column

/-- The closed left trace, together with the three band traces, removes openings near one. -/
theorem lensMatrix_one_near_one {P : Parameters} (C : Curve P) {δ : ℝ} (D : Lenses)
    (hD : D.Adapted C δ) :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ j : ℕ, ∀ t k : ℂ, ∀ o : Offset P, lensMatrix P D j t k o z = 1 := by
  obtain ⟨h0, h1, h2, h3, h4, h5, h6, h7⟩ := C.order
  obtain ⟨xL, hxL, htrace, hnegative, hclosed⟩ := hD.left_trace
  have hl : (1 : ℂ) ∉ closure D.left := by
    intro hz
    have hx := (hclosed (1 : ℝ)).mp hz
    linarith [hx.2]
  have hr : (1 : ℂ) ∉ closure D.right := by
    intro hz
    apply Set.disjoint_left.mp hD.right_free hz
    exact ⟨(1 : ℝ), ⟨by linarith, le_rfl⟩, by simp⟩
  have hrl : (1 : ℂ) ∉ closure D.rowLeft := by
    intro hz
    have hx := (hD.rowLeft_trace (1 : ℝ)).mp hz
    linarith [hx.2]
  have hrr : (1 : ℂ) ∉ closure D.rowRight := by
    intro hz
    have hx := (hD.rowRight_trace (1 : ℝ)).mp hz
    linarith [hx.1]
  have hc : (1 : ℂ) ∉ closure D.column := by
    intro hz
    have hx := (hD.column_trace (1 : ℝ)).mp hz
    linarith [hx.2]
  simpa using lensMatrix_one_near_real P D 1 hl hr hrl hrr hc

end CatalanCore.Uniform.Decay.Machine.RH.Solves.Marked
