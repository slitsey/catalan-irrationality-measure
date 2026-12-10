module

public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Numerator
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Loop
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Neighborhood
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Polynomial
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.ExponentialKernel
public import CatalanCore.Uniform.Decay.Machine.RH.Solves.Kernel.Assembly

@[expose] public section
set_option autoImplicit false

namespace CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof
open Set Filter Topology Complex CatalanMeasure.Parametric Matrix
open scoped NNReal Matrix.Norms.Operator

theorem kernel_of_local_bounds_proof {P : Parameters} (hP : Admissible P) (C : Curve P)
    {δ θ L ρ : ℝ} (hδ : 0 < δ) (D : Lenses) (hD : D.Adapted C δ)
    (X : Charts P C δ D) (hX : ChartBounds X θ L) (hρ : C.Reaches ρ) :
    KernelEstimates P δ θ L ρ := by
  obtain ⟨r, hr, Λ, γ, hγ, h0, h1, hpos, hK, hloop⟩ := reaches_lipschitz_loop C hρ
  let K := Beta.loop γ
  have hKm : K ⊆ (marked C)ᶜ := fun z hz => (hloop z hz).1
  obtain ⟨U, V, W, hU, hUm, hV, hVU, hW, hWV, hKW, R₀, hR₀, hballs⟩ := compact_neighborhood C hK hKm
  obtain ⟨A, hA, hnum⟩ := numerator_bound hP C hδ hD X hX hU hUm
  let ε := (ρ - r) / 2
  have hε : 0 < ε := by dsimp [ε]; linarith
  have hrε : r + ε < ρ := by dsimp [ε]; linarith
  obtain ⟨R, hR, hdiagonal⟩ := exponential_kernel_of_numerator hW hKW
    (continuous_columnRate C).continuousOn hR₀ hε hballs
  apply estimates_from_exponential_kernel C (B := A / R) (by positivity) hrε γ Λ hγ h0 h1 hpos hK
    (fun z hz => ordinary_of_not_marked C ((hloop z hz).1)) (fun z hz => (hloop z hz).2.le)
  filter_upwards [hnum] with j hj
  intro φ hφ k hk
  obtain ⟨hD0, hn⟩ := hj φ hφ k hk
  refine ⟨hD0, ?_⟩
  let t := Complex.exp (φ * Complex.I)
  let f : ℂ → ℂ → ℂ := fun ξ η => Beta.kernel (Beta.nominal P j) t k ξ η
  have hext : ∀ ξ ∈ V, ∀ η ∈ V, ‖(η - ξ) * f ξ η‖ ≤
      (A * Real.exp (rowRate C ξ * j)) * Real.exp (columnRate C η * j) := by
    apply two_point_bound_from_nonreal hV hV
    · intro η hη
      exact (continuous_const.sub continuous_id).mul
        (kernel_differentiable_left (Beta.nominal P j) t k η).continuous |>.continuousOn
    · intro ξ hξ
      exact (continuous_id.sub continuous_const).mul
        (kernel_differentiable_right (Beta.nominal P j) t k ξ).continuous |>.continuousOn
    · exact (continuous_const.mul (Real.continuous_exp.comp
        ((continuous_rowRate C).mul continuous_const))).continuousOn
    · exact (Real.continuous_exp.comp ((continuous_columnRate C).mul continuous_const)).continuousOn
    · intro ξ hξ hξim η hη hηim
      exact hn ξ (hVU hξ) hξim η (hVU hη) hηim
  intro ξ hξ η hη
  apply hdiagonal j f A hA (fun z hz =>
    (kernel_differentiable_right (Beta.nominal P j) t k z).differentiableOn)
      (fun x hx y hy => hext x (hWV (hKW hx)) y (hWV hy)) ξ hξ η hη

#print axioms kernel_of_local_bounds_proof

end CatalanCore.Uniform.Decay.Machine.RH.Solves.KernelProof

