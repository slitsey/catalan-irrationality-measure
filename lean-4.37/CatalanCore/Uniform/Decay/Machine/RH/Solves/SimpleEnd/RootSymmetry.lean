module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd.Reflection

@[expose] public section

noncomputable section

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd

open Complex Filter Topology

theorem unit_root_reflection {u : ℂ → ℂ} {e : ℂ}
    (hu : ContinuousAt u e) (hue : u e = 1)
    (hstar : ∀ᶠ z in 𝓝 e, u (star z) = star (u z)) :
    ∀ᶠ z in 𝓝 e,
      exp ((2 / 3 : ℂ) * log (u (star z))) = star (exp ((2 / 3 : ℂ) * log (u z))) := by
  have hmem : ∀ᶠ z in 𝓝 e, u z ∈ Complex.slitPlane :=
    hu.tendsto.eventually (Complex.isOpen_slitPlane.mem_nhds (by rw [hue]; simp))
  filter_upwards [hstar, hmem] with z hz hmem
  simp only [Complex.star_def] at hz ⊢
  rw [hz, Complex.log_conj (u z) (Complex.slitPlane_arg_ne_pi hmem), ← Complex.exp_conj]
  congr 1
  have h2 : (starRingEnd ℂ) (2 : ℂ) = 2 := by simpa using Complex.conj_ofReal (2 : ℝ)
  have h3 : (starRingEnd ℂ) (3 : ℂ) = 3 := by simpa using Complex.conj_ofReal (3 : ℝ)
  simp [h2, h3]

theorem explicit_coordinate_reflection {f u : ℂ → ℂ} {e c : ℝ}
    (hu : ContinuousAt u (e : ℂ)) (hue : u e = 1)
    (hstar : ∀ᶠ z in 𝓝 (e : ℂ), u (star z) = star (u z))
    (hform : ∀ z, f z = (c : ℂ) * (z - e) * exp ((2 / 3 : ℂ) * log (u z))) :
    ∀ᶠ z in 𝓝 (e : ℂ), f (star z) = star (f z) := by
  filter_upwards [unit_root_reflection hu hue hstar] with z hz
  rw [hform, hform, hz]
  simp

end CatalanCore.Uniform.Decay.Machine.RH.Solves.SimpleEnd
