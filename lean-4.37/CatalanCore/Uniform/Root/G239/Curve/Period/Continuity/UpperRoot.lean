module
public import CatalanCore.Uniform.Root.G239.Curve.Period.Continuity.SimpleRoot
public import CatalanCore.Uniform.Root.G239.Curve.Fields.Signs.Boundary
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity
open Complex Filter Topology Set Polynomial

theorem quartic_unique_upper_root (p : ℂ[X]) (hp : p ≠ 0) (hd : p.natDegree ≤ 4)
    (hconj : ∀ w, p.eval w = 0 → p.eval (star w) = 0)
    (hr : ∃ a : ℝ, p.eval (a : ℂ) = 0) {u v : ℂ}
    (hu : p.eval u = 0) (hv : p.eval v = 0) (hui : 0 < u.im) (hvi : 0 < v.im) : u = v := by
  classical
  by_contra hne
  obtain ⟨a,ha⟩ := hr
  have hue : u ≠ (a : ℂ) := by intro h; simpa [h] using hui
  have hve : v ≠ (a : ℂ) := by intro h; simpa [h] using hvi
  have hsu : star u ≠ (a : ℂ) := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hsv : star v ≠ (a : ℂ) := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hus : u ≠ star u := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have huv : u ≠ star v := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hvu : v ≠ star u := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hvs : v ≠ star v := by intro h; have := congrArg Complex.im h; simp at this; linarith
  have hss : star u ≠ star v := fun h => hne (star_injective h)
  let S : Finset ℂ := {u,v,star u,star v,(a : ℂ)}
  have hcard : S.card = 5 := by
    simp only [S,Finset.card_insert_eq_ite,Finset.mem_insert,Finset.mem_singleton,hne,hue,hve,hsu,hsv,hus,huv,hvu,hvs,hss,or_false,or_self,ite_false,Finset.card_singleton]
  have heval : ∀ w ∈ S, p.eval w = 0 := by
    intro w hw
    simp only [S,Finset.mem_insert,Finset.mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl | rfl
    · exact hu
    · exact hv
    · exact hconj u hu
    · exact hconj v hv
    · exact ha
  exact hp (eq_zero_of_natDegree_lt_card_of_eval_eq_zero' p S heval (by omega))

/-- A uniquely specified upper root of a separable quartic varies continuously. -/
theorem continuous_selected_upper_root {T : Type*} [TopologicalSpace T]
    (F : T → ℂ[X]) (hcoeff : ∀ i < 5, Continuous (fun t => (F t).coeff i))
    (hdeg : ∀ t, (F t).natDegree = 4) (hsep : ∀ t, (F t).Separable)
    (r : T → ℂ) (hroot : ∀ t, (F t).eval (r t) = 0) (him : ∀ t, 0 < (r t).im)
    (hunique : ∀ t u v, (F t).eval u = 0 → (F t).eval v = 0 → 0 < u.im → 0 < v.im → u = v) :
    Continuous r := by
  apply continuous_iff_continuousAt.mpr
  intro t
  have hsimple : (F t).derivative.eval (r t) ≠ 0 := by
    simpa only [Polynomial.eval₂_id] using
      (hsep t).eval₂_derivative_ne_zero (RingHom.id ℂ) (hroot t)
  obtain ⟨f,hf0,hf,huniq⟩ := continuous_simple_quartic_root F hcoeff hdeg (hroot t) hsimple
  have hfc : ContinuousAt f t := (mem_of_mem_nhds hf).1
  have hfi : ∀ᶠ s in 𝓝 t, 0 < (f s).im :=
    hfc.eventually ((isOpen_lt continuous_const Complex.continuous_im).mem_nhds (by simpa [hf0] using him t))
  apply hfc.congr
  filter_upwards [hf,hfi] with s hs hi
  exact hunique s (f s) (r s) hs.2 (hroot s) hi (him s)
end CatalanCore.Uniform.Root.G239.Curve.PeriodContinuity


