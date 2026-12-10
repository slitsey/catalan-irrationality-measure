module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartRoots
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.ChartPhysical
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open Set Complex

noncomputable def chartPhysical (k : Fin 4) (a h : ℝ) (power : ℕ) (u : ℝ → ℂ) (s : ℝ) : ℂ :=
  Source.physicalReference k (infinityPath a h power s)+(s:ℂ)^(2*power)*u s

theorem chartEquation_physical_iff (t : NodeParameter) (k : Fin 4)
    (a h : ℝ) (hh : 0<h) (power : ℕ) (hp : 0<power) (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (u : ℂ) :
    chartEquation (familyData t) k a h power s u=0 ↔
      (familyData t).G (Source.physicalReference k (infinityPath a h power s)+(s:ℂ)^(2*power)*u)
        (infinityPath a h power s)=0 := by
  have hc : ((s-1/2:ℝ):ℂ)=(s:ℂ)-1/2 := by push_cast; rfl
  have hf : Fin.succ (2:Fin 3)=(3:Fin 4) := by decide
  simpa only [chartEquation,chartCoefficients,hc,List.ofFn_succ,List.ofFn_zero,Fin.succ_zero_eq_one,Fin.succ_one_eq_two,hf] using Source.scalar_chart_root_iff t k a h hh power hp s hs u

theorem ChartRootModel.physical {t : NodeParameter} {k : Fin 4} {a h : ℝ} {power : ℕ}
    {U : CatalanCore.Uniform.Decay.Machine.Direct.Kernel.Poly}
    (M : ChartRootModel (familyData t) k a h power U) (hh : 0<h) (hp : 0<power)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) :
    (familyData t).G (chartPhysical k a h power M.value s) (infinityPath a h power s)=0 :=
  (chartEquation_physical_iff t k a h hh power hp s hs (M.value s)).mp
    (M.root s ⟨hs.1.le,hs.2.le⟩)

theorem ChartRootModel.physical_unique {t : NodeParameter} {k : Fin 4} {a h : ℝ} {power : ℕ}
    {U : CatalanCore.Uniform.Decay.Machine.Direct.Kernel.Poly}
    (M : ChartRootModel (familyData t) k a h power U) (hh : 0<h) (hp : 0<power)
    (s : ℝ) (hs : s∈Ioo (0:ℝ) 1) (y : ℂ)
    (hy : (familyData t).G y (infinityPath a h power s)=0)
    (hclose : ‖(y-Source.physicalReference k (infinityPath a h power s))/(s:ℂ)^(2*power)-inputFunction U s‖≤1/10000) :
    y=chartPhysical k a h power M.value s := by
  have hsn : (s:ℂ)≠0 := by exact_mod_cast (ne_of_gt hs.1)
  let u := (y-Source.physicalReference k (infinityPath a h power s))/(s:ℂ)^(2*power)
  have he : Source.physicalReference k (infinityPath a h power s)+(s:ℂ)^(2*power)*u=y := by
    dsimp only [u]
    field_simp [hsn]
    <;> ring
  have hr : chartEquation (familyData t) k a h power s u=0 :=
    (chartEquation_physical_iff t k a h hh power hp s hs u).mpr (by rw [he]; exact hy)
  have hu := M.unique s ⟨hs.1.le,hs.2.le⟩ u hclose hr
  rw [chartPhysical,← hu,he]

theorem physicalReference_continuousAt (k : Fin 4) (z : ℂ) (hz : 0<z.im) :
    ContinuousAt (Source.physicalReference k) z := by
  have h0 : z≠0 := by intro he; simpa [he] using hz
  have h1 : z-1≠0 := by intro he; have he' : z=1 := sub_eq_zero.mp he; simpa [he'] using hz
  have hi : z+Complex.I≠0 := by
    intro he
    have hh := congrArg Complex.im he
    simp only [add_im,I_im,zero_im] at hh
    linarith
  change ContinuousAt (fun z => Source.physicalReference k z) z
  fin_cases k <;> simp only [Source.physicalReference,Matrix.cons_val_zero,Matrix.cons_val_succ]
  all_goals fun_prop

theorem chartPhysical_continuousOn (k : Fin 4) (a h : ℝ) (hh : 0<h) (power : ℕ)
    (u : ℝ → ℂ) (hu : Continuous u) : ContinuousOn (chartPhysical k a h power u) (Ioo (0:ℝ) 1) := by
  intro s hs
  have hz := infinityPath_upper a hh power hs
  have ht := (infinityPath_hasDerivAt a h power (ne_of_gt hs.1)).continuousAt
  have hf := (physicalReference_continuousAt k _ hz).comp ht
  have he : ContinuousAt (chartPhysical k a h power u) s := hf.add (by fun_prop)
  exact he.continuousWithinAt

#print axioms ChartRootModel.physical
#print axioms chartPhysical_continuousOn
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
