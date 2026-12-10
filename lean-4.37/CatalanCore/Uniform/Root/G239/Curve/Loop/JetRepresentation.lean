module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.Jet
public import CatalanCore.Uniform.Root.G239.Curve.Loop.CompactNormSound
public import CatalanCore.Uniform.Root.G239.Curve.Loop.BoundsEnclosure

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open scoped BigOperators

structure Jet.Realizes (n : ℕ) (bases : Powers) (width scale : ℕ) (p : Jet)
    (f : (Fin n → ℝ) → ℂ → ℂ) where
  centreFunction : ℂ → ℂ
  firstFunction : Fin n → ℂ → ℂ
  firstPoly : Fin n → Poly
  first_eq : p.first=List.ofFn firstPoly
  centre_enc : Compact.Realizes bases width p.centre centreFunction
  first_enc : ∀ i, Compact.Realizes bases width (firstPoly i) (firstFunction i)
  centre_bound : ∀ z, ‖z‖=1 → ‖centreFunction z‖≤(p.bounds.centre:ℝ)/(scale:ℝ)
  linear_bound : ∀ z, ‖z‖=1 → ∑ i, ‖firstFunction i z‖≤(p.bounds.linear:ℝ)/(scale:ℝ)
  remainder_bound : ∀ η, (∀ i, |η i|≤1) → ∀ z, ‖z‖=1 →
    ‖f η z-centreFunction z-affineLinear (fun i => firstFunction i z) η‖≤
      (p.bounds.remainder:ℝ)/(scale:ℝ)

theorem Jet.Realizes.encloses {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (h : p.Realizes n bases width scale f)
    (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1) (z : ℂ) (hz : ‖z‖=1) :
    p.bounds.Encloses scale (h.centreFunction z) (affineLinear (fun i => h.firstFunction i z) η)
      (f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η) :=
  ⟨h.centre_bound z hz,(norm_affineLinear_le _ η hη).trans (h.linear_bound z hz),
    h.remainder_bound η hη z hz⟩

theorem Jet.Realizes.norm_le_coarseBound {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (h : p.Realizes n bases width scale f)
    (hs : 0<scale) (hD : 0<p.centre.denominator.value bases)
    (hcheck : p.coarseCheck width=true) (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1)
    (z : ℂ) (hz : ‖z‖=1) :
    ‖f η z‖≤(p.coarseBound bases width scale:ℝ)/(scale:ℝ) := by
  have hc := h.centre_enc.norm_le_massUpper hD hs hcheck z hz
  have hl := (norm_affineLinear_le (fun i => h.firstFunction i z) η hη).trans (h.linear_bound z hz)
  have hr := h.remainder_bound η hη z hz
  have he : f η z=h.centreFunction z+affineLinear (fun i => h.firstFunction i z) η+
      (f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η) := by ring
  calc
    _ ≤ ‖h.centreFunction z+affineLinear (fun i => h.firstFunction i z) η‖+
        ‖f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η‖ := by
      conv_lhs => rw [he]
      exact norm_add_le _ _
    _ ≤ (‖h.centreFunction z‖+‖affineLinear (fun i => h.firstFunction i z) η‖)+
        ‖f η z-h.centreFunction z-affineLinear (fun i => h.firstFunction i z) η‖ :=
      add_le_add (norm_add_le _ _) le_rfl
    _ ≤ _ := by simpa only [Jet.coarseBound,Nat.cast_add,add_div] using add_le_add (add_le_add hc hl) hr

#print axioms Jet.Realizes.norm_le_coarseBound
end CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
