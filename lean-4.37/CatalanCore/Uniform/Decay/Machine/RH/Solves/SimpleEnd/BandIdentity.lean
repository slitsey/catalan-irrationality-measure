module
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.ScalarProducts
public import Mathlib.Analysis.Analytic.IsolatedZeros
@[expose] public section
noncomputable section
namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
open Complex Filter Topology Set Metric CatalanMeasure.Parametric

theorem endpoint_not_band {P : Parameters} (C : Curve P) (k : Fin 6) :
    endpointCentre C k ∉ C.interval (bandInterval k) := by
  fin_cases k <;> simp [endpointCentre,bandInterval,Ends.interval]

theorem analytic_eq_of_band {P : Parameters} (C : Curve P) (k : Fin 6) {r : ℝ}
    (hr : 0 < r) {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    {F G : ℂ → V} (hF : AnalyticOnNhd ℂ F (ball (endpointCentre C k : ℂ) r))
    (hG : AnalyticOnNhd ℂ G (ball (endpointCentre C k : ℂ) r))
    (heq : ∀ x : ℝ, (x : ℂ) ∈ ball (endpointCentre C k : ℂ) r →
      x ∈ C.interval (bandInterval k) → F x = G x) :
    EqOn F G (ball (endpointCentre C k : ℂ) r) := by
  have hcl : (endpointCentre C k : ℂ) ∈
      closure (Complex.ofReal '' C.interval (bandInterval k)) :=
    mem_closure_image Complex.continuous_ofReal.continuousAt (endpoint_band_closure C k)
  have hh := isOpen_ball.inter_closure ⟨mem_ball_self hr,hcl⟩
  apply hF.eqOn_of_preconnected_of_mem_closure hG (convex_ball _ _).isPreconnected (mem_ball_self hr)
  apply closure_mono ?_ hh
  rintro z ⟨hz,⟨x,hx,rfl⟩⟩
  refine ⟨heq x hz hx,?_⟩
  intro he
  have he' : x = endpointCentre C k := Complex.ofReal_injective (mem_singleton_iff.mp he)
  exact endpoint_not_band C k (he' ▸ hx)


theorem analytic_eq_of_upper_ball {e r : ℝ} (hr : 0 < r)
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {F G : ℂ → V}
    (hF : AnalyticOnNhd ℂ F (ball (e : ℂ) r)) (hG : AnalyticOnNhd ℂ G (ball (e : ℂ) r))
    (heq : ∀ z ∈ ball (e : ℂ) r, 0 < z.im → F z = G z) : EqOn F G (ball (e : ℂ) r) := by
  have hcl : (e : ℂ) ∈ closure (ball (e : ℂ) r ∩ {z : ℂ | 0 < z.im}) := by
    apply isOpen_ball.inter_closure
    refine ⟨mem_ball_self hr,?_⟩
    rw [Complex.closure_setOfPred_lt_im]
    simp
  apply hF.eqOn_of_preconnected_of_mem_closure hG (convex_ball _ _).isPreconnected (mem_ball_self hr)
  apply closure_mono ?_ hcl
  intro z hz
  refine ⟨heq z hz.1 hz.2,?_⟩
  intro hh
  have hz0 : z.im = 0 := by simp only [mem_singleton_iff] at hh; simp [hh]
  exact (ne_of_gt (show 0 < z.im from hz.2)) hz0

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
