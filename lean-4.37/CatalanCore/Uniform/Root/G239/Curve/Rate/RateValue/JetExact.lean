module

public import CatalanCore.Uniform.Root.G239.Curve.Loop.JetRepresentation

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact

 theorem zero_remainder_affine {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (hr : p.bounds.remainder=0) (η : Fin n → ℝ) (hη : ∀ i, |η i|≤1)
    (z : ℂ) (hz : ‖z‖=1) :
    f η z=hp.centreFunction z+affineLinear (fun i => hp.firstFunction i z) η := by
  have h := hp.remainder_bound η hη z hz
  rw [hr,Nat.cast_zero,zero_div] at h
  have he := norm_eq_zero.mp (le_antisymm h (norm_nonneg _))
  linear_combination he

 theorem zero_remainder_centre {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (hr : p.bounds.remainder=0) (z : ℂ) (hz : ‖z‖=1) :
    f (fun _ => 0) z=hp.centreFunction z := by
  simpa [affineLinear] using zero_remainder_affine hp hr (fun _ => 0) (by simp) z hz

 theorem zero_remainder_first {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (hr : p.bounds.remainder=0) (j : Fin n) (z : ℂ) (hz : ‖z‖=1) :
    f ((Pi.single j (1:ℝ) : Fin n → ℝ)) z-f (fun _ => 0) z=hp.firstFunction j z := by
  classical
  have hη : ∀ i : Fin n, |(Pi.single j (1:ℝ) : Fin n → ℝ) i|≤1 := by
    intro i
    by_cases hi : i=j <;> simp [Pi.single_apply,hi]
  have h := zero_remainder_affine hp hr ((Pi.single j (1:ℝ) : Fin n → ℝ)) hη z hz
  rw [zero_remainder_centre hp hr z hz] at ⊢
  simpa [affineLinear,Pi.single_apply,apply_ite] using
    (congrArg (fun v => v-hp.centreFunction z) h)

 theorem zero_remainder_centre_realizes {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (hr : p.bounds.remainder=0) :
    Realizes bases width p.centre (fun z => f (fun _ => 0) z) :=
  hp.centre_enc.congr (fun z hz => zero_remainder_centre hp hr z hz)

 theorem zero_remainder_first_realizes {n : ℕ} {bases : Powers} {width scale : ℕ} {p : Jet}
    {f : (Fin n → ℝ) → ℂ → ℂ} (hp : p.Realizes n bases width scale f)
    (hr : p.bounds.remainder=0) (j : Fin n) :
    Realizes bases width (hp.firstPoly j) (fun z => f ((Pi.single j (1:ℝ) : Fin n → ℝ)) z-f (fun _ => 0) z) :=
  (hp.first_enc j).congr (fun z hz => zero_remainder_first hp hr j z hz)

#print axioms zero_remainder_first_realizes
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals

