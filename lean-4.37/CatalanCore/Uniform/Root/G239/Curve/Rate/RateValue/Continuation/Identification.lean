module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.InfinityLimits
public import CatalanCore.Uniform.Root.G239.Curve.Loop.Identification
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Set Filter Topology

theorem ChartRootModel.identifies_physical {t : NodeParameter} {k : Fin 4} {a h : ℝ} {power : ℕ}
    {U : Kernel.Poly} (M : ChartRootModel (familyData t) k a h power U)
    (hh : 0<h) (hp : 0<power) (y : ℝ → ℂ) (hy : ContinuousOn y (Ioo (0:ℝ) 1))
    (hr : ∀ s∈Ioo (0:ℝ) 1, (familyData t).G (y s) (infinityPath a h power s)=0)
    (s0 : ℝ) (hs0 : s0∈Ioo (0:ℝ) 1) (he0 : y s0=chartPhysical k a h power M.value s0) :
    ∀ s∈Ioo (0:ℝ) 1, y s=chartPhysical k a h power M.value s := by
  let ref := fun s => Source.physicalReference k (infinityPath a h power s)
  let u := fun s : ℝ => (y s-ref s)/(s:ℂ)^(2*power)
  have hsn (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : (s:ℂ)≠0 := by exact_mod_cast ne_of_gt hs.1
  have hrf : ContinuousOn ref (Ioo (0:ℝ) 1) := by
    have hc := chartPhysical_continuousOn k a h hh power (fun _ => 0) continuous_const
    change ContinuousOn (fun s => chartPhysical k a h power (fun _ => 0) s) (Ioo (0:ℝ) 1) at hc
    simpa only [chartPhysical,mul_zero,add_zero] using hc
  have hu : ContinuousOn u (Ioo (0:ℝ) 1) :=
    (hy.sub hrf).div (by fun_prop) (fun s hs => pow_ne_zero _ (hsn s hs))
  have he (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : ref s+(s:ℂ)^(2*power)*u s=y s := by
    dsimp only [u]
    field_simp [hsn s hs]
    <;> ring
  have hroot (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) : chartEquation (familyData t) k a h power s (u s)=0 :=
    (chartEquation_physical_iff t k a h hh power hp s hs (u s)).mpr (by
      change (familyData t).G (ref s+(s:ℂ)^(2*power)*u s) _=0
      rw [he s hs]
      exact hr s hs)
  have hu0 : u s0=M.value s0 := by
    dsimp only [u,ref]
    rw [he0,chartPhysical]
    field_simp [hsn s0 hs0]
    <;> ring
  have hU : Continuous (inputFunction U) := (Packed.kernelFunction_continuous U 0 1).div_const _
  have hall := sheet_eq_of_one_interior_label
    (chartEquation (familyData t) k a h power) (inputFunction U) M.value u (1/10000) s0 hs0
    hU.continuousOn M.continuous.continuousOn hu
    (fun s hs => (M.close s hs).trans (by norm_num)) hroot
    (fun s hs z hz hd => M.unique s hs z hd hz) (by rw [hu0]; exact (M.close s0 ⟨hs0.1.le,hs0.2.le⟩).le.trans (by norm_num))
  intro s hs
  rw [← he s hs,hall s hs]
  rfl

theorem chart_models_ne_of_marks {t : NodeParameter} {i j : Fin 4} {a h : ℝ} {p : ℕ}
    {U V : Kernel.Poly} (M : ChartRootModel (familyData t) i a h p U)
    (N : ChartRootModel (familyData t) j a h p V) (hh : 0<h) (hp : 0<p)
    (hne : infinityMark i≠infinityMark j) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    chartPhysical i a h p M.value s≠chartPhysical j a h p N.value s := by
  intro he
  have hall := M.identifies_physical hh hp (chartPhysical j a h p N.value)
    (chartPhysical_continuousOn j a h hh p N.value N.continuous)
    (fun q hq => N.physical hh hp q hq) s hs he.symm
  have hev : (fun q : ℝ => infinityPath a h p q*chartPhysical j a h p N.value q)=ᶠ[𝓝[>] (0:ℝ)]
      (fun q => infinityPath a h p q*chartPhysical i a h p M.value q) := by
    filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0:ℝ)<1)] with q hq
    rw [hall q hq]
  have hj := chartPhysical_infinity j a h hh p hp N.value N.continuous
  have hi := chartPhysical_infinity i a h hh p hp M.value M.continuous
  exact hne (tendsto_nhds_unique hi (hj.congr' hev))

#print axioms chart_models_ne_of_marks
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
