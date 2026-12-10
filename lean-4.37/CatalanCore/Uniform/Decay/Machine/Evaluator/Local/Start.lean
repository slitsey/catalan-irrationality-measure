module
public import CatalanCore.Uniform.Decay.Machine.Evaluator.Local.Newton
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.CurveIntegral
open Set
variable {n : ℕ} {A : CurveIntegral n} {lo hi : Fin n → ℚ}
theorem local_start_correct {r ρ R : ℝ} {xd wd : Fin n → ℝ} {c q : ℂ} (hbox : ∀ x, InBox lo hi x → ∀ k, |x k - xd k| ≤ wd k) (hρ : 0 ≤ ρ) (hρr : ρ < r)
    (hslope : ‖1 - q * polyVal (derivY A.P) xd (1 / 2) c‖ ≤ 1 / 16)
    (hslope' : ‖q‖ * (absVal (derivY A.P) (|xd| + wd) 1 (‖c‖ + r) - absVal (derivY A.P) |xd| 1 ‖c‖) ≤ 1 / 16)
    (hres : 8 / 7 * ‖q‖ * (‖polyVal A.P xd (1 / 2) c‖ + (absVal A.P (|xd| + wd) 1 ‖c‖ - absVal A.P |xd| 1 ‖c‖)) ≤ ρ)
    (hR : ‖c - ⟨A.y₀.1, A.y₀.2⟩‖ + ρ ≤ R)
    (hfar : ∀ x, InBox lo hi x → ∀ w, polyVal A.P x (1 / 2) w = 0 → ‖w - ⟨A.y₀.1, A.y₀.2⟩‖ ≤ R → ‖w - c‖ ≤ r) : A.StartOK lo hi c ρ := by
  intro x hx y hy
  have ht : |(1 / 2 : ℝ)| ≤ 1 := by norm_num
  have hs : ∀ w, ‖w - c‖ ≤ r → ‖1 - q * polyVal (derivY A.P) x (1 / 2) w‖ ≤ 1 / 8 :=
    fun w hw => LocalProof.slope_bound A.P (hbox x hx) ht (le_refl ‖c‖) hw hslope hslope'
  have hm := LocalProof.movement_fixed A.P (hbox x hx) ht (le_refl ‖c‖) (z := c) (r := 0) (by simp)
  have hresx : 8 / 7 * ‖q‖ * ‖polyVal A.P x (1 / 2) c‖ ≤ ρ := by
    have hh := norm_add_le (polyVal A.P x (1 / 2) c - polyVal A.P xd (1 / 2) c) (polyVal A.P xd (1 / 2) c)
    simp only [sub_add_cancel] at hh
    have hh' : ‖polyVal A.P x (1 / 2) c‖ ≤ ‖polyVal A.P xd (1 / 2) c‖ +
      (absVal A.P (|xd| + wd) 1 ‖c‖ - absVal A.P |xd| 1 ‖c‖) := by
      have hh2 := hh.trans (add_le_add hm (le_refl ‖polyVal A.P xd (1 / 2) c‖))
      simpa only [add_zero, add_comm] using hh2
    exact (mul_le_mul_of_nonneg_left hh' (by positivity)).trans hres
  obtain ⟨z, hz, hzρ⟩ := LocalProof.root_exists hρ hρr.le (LocalProof.derivative A.P x (1 / 2)) hs hresx
  by_cases hyz : y (1 / 2) = z
  · simpa only [hyz] using hzρ
  have hroot : polyVal A.P x (1 / 2) (y (1 / 2)) = 0 := (hy.2.1 (1 / 2) (by norm_num)).1
  have hnear := hy.2.2 z hz (Ne.symm hyz)
  have hzR : ‖z - ⟨A.y₀.1, A.y₀.2⟩‖ ≤ R := by
    have hh : ‖z - ⟨A.y₀.1, A.y₀.2⟩‖ ≤ ‖z - c‖ + ‖c - ⟨A.y₀.1, A.y₀.2⟩‖ := by
      simpa only [dist_eq_norm] using dist_triangle z c (⟨A.y₀.1, A.y₀.2⟩ : ℂ)
    linarith
  have hyR : ‖y (1 / 2) - ⟨A.y₀.1, A.y₀.2⟩‖ ≤ R := by
    simp only [dist_eq_norm] at hnear
    exact hnear.le.trans hzR
  exact (LocalProof.root_bound (hρ.trans hρr.le) (LocalProof.derivative A.P x (1 / 2)) hs
    (hfar x hx (y (1 / 2)) hroot hyR) hroot).trans hresx

end CatalanCore.Uniform.Decay.Machine.CurveIntegral

