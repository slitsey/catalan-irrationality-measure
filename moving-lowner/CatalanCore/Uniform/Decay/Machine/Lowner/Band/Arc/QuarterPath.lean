module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Arc.Basic
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.BandArc
open Complex Set Filter Topology CoverAux

 theorem reverse_tip : Tendsto (fun τ : ℝ => 1-τ) (𝓝[>] (0:ℝ)) (𝓝[<] (1:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun τ : ℝ => 1-τ) 0 := by fun_prop
    simpa only [sub_zero] using h.tendsto.mono_left (show 𝓝[>] (0:ℝ)≤𝓝 (0:ℝ) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with τ hτ
    change 1-τ<1
    have ht : 0<τ := hτ
    linarith
 theorem reverse_end : Tendsto (fun σ : ℝ => 1-σ) (𝓝[<] (1:ℝ)) (𝓝[>] (0:ℝ)) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · have h : ContinuousAt (fun σ : ℝ => 1-σ) 1 := by fun_prop
    simpa only [sub_self] using h.tendsto.mono_left (show 𝓝[<] (1:ℝ)≤𝓝 (1:ℝ) from nhdsWithin_le_nhds)
  · filter_upwards [self_mem_nhdsWithin] with σ hσ
    change 0<1-σ
    have ht : σ<1 := hσ
    linarith

 theorem quarterCoordinate_continuousAt (d : Data) (h : d.Admissible) (j : ℝ)
    {w : ℂ} (hw : w ∈ upper) : ContinuousAt (Band.quarterCoordinate d j) w := by
  have hz : ContinuousAt (fun v : ℂ => d.z v-d.z (j:ℂ)) w :=
    (hasDerivAt_projection d.ξ d.η hw).continuousAt.sub continuousAt_const
  have hi : 0<(d.z w-d.z (j:ℂ)).im := by
    have hp := projection_mem_upper d.ξ h.η_pos hw
    change 0<(d.z w).im at hp
    simpa only [Data.z_ofReal,Complex.sub_im,Complex.ofReal_im,sub_zero] using hp
  exact ContinuousAt.comp (f := fun v : ℂ => d.z v-d.z (j:ℂ))
    (Complex.continuousAt_sqrt (Or.inr hi.ne')) hz

namespace FiniteEnd
variable {W : ℂ → ℂ} {X : Type*} [TopologicalSpace X]
  {E : Arc.Ends W X} {e : Fin 3} {A : Arc.LevelArc I E e} (F : FiniteEnd A)
noncomputable def quarterPath (d : Data) (b : Bool) (τ : ℝ) : ℂ :=
  Band.quarterCoordinate d F.point (F.inner b (1-τ))

 theorem quarterPath_continuous (d : Data) (h : d.Admissible) (b : Bool) :
    ContinuousOn (F.quarterPath d b) (Ioo (0:ℝ) 1) := by
  have hrev : MapsTo (fun τ : ℝ => 1-τ) (Ioo (0:ℝ) 1) (Ioo (0:ℝ) 1) := by
    intro τ hτ
    constructor <;> linarith [hτ.1,hτ.2]
  have hc := (F.inner_continuous b).comp (show ContinuousOn (fun τ : ℝ => 1-τ) (Ioo (0:ℝ) 1) by fun_prop) hrev
  intro τ hτ
  have hcoord : ContinuousAt (Band.quarterCoordinate d F.point) (F.inner b (1-τ)) :=
    quarterCoordinate_continuousAt d h F.point (show F.inner b (1-τ) ∈ upper from (A.map _).property.1)
  rw [show F.quarterPath d b=(fun x : ℝ => Band.quarterCoordinate d F.point (F.inner b (1-x))) from by funext x; rfl]
  simpa only [Function.comp_def] using ContinuousAt.comp_continuousWithinAt
    (f := fun τ : ℝ => F.inner b (1-τ)) hcoord (hc τ hτ)

 theorem quarterPath_limit (d : Data) (h : d.Admissible) (b : Bool) :
    Tendsto (F.quarterPath d b) (𝓝[>] (0:ℝ)) (𝓝[Band.quarter] (0:ℂ)) := by
  have hinner := (F.inner_end b).comp reverse_tip
  have h0 := (Band.quarterCoordinate_tendsto d F.point_ne_zero).comp hinner
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨h0,?_⟩
  exact Filter.Eventually.of_forall (fun τ => Band.quarterCoordinate_mem d h F.point (A.map _).property.1)
end FiniteEnd
end CatalanCore.Uniform.Decay.Machine.Lowner.BandArc



