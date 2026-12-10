module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.Coefficients
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.NewtonBounds
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct Set

noncomputable def chartEquation (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) (s : ℝ) (y : ℂ) : ℂ :=
  Program.horner (scalarOperations unitBases ((s-1/2:ℝ):ℂ)) y (chartCoefficients d k a h power s)

def ChartNewtonBounds (d : AlgebraicData CatalanCore.GNV.g239) (k : Fin 4)
    (a h : ℝ) (power : ℕ) (U : Kernel.Poly) : Prop :=
  ∀ s∈Icc (0:ℝ) 1, chartTaylor d k a h power U s 1≠0 ∧
    ‖chartTaylor d k a h power U s 0/chartTaylor d k a h power U s 1‖<(1/2:ℝ)*(1/1000000) ∧
    2*‖chartTaylor d k a h power U s 2‖*(1/10000)+
    3*‖chartTaylor d k a h power U s 3‖*(1/10000)^2+
    4*‖chartTaylor d k a h power U s 4‖*(1/10000)^3≤(1/2:ℝ)*‖chartTaylor d k a h power U s 1‖

theorem exists_chart_root (d : AlgebraicData CatalanCore.GNV.g239) (k : Fin 4)
    (a h : ℝ) (power : ℕ) (U : Kernel.Poly) (hb : ChartNewtonBounds d k a h power U) :
    ∃ u : Icc (0:ℝ) 1 → ℂ, Continuous u ∧ ∀ s,
      ‖u s-inputFunction U s.val‖<1/1000000 ∧ chartEquation d k a h power s.val (u s)=0 ∧
      ∀ y : ℂ, ‖y-inputFunction U s.val‖≤1/10000 →
        chartEquation d k a h power s.val y=0 → y=u s := by
  let A := fun s : Icc (0:ℝ) 1 => chartTaylor d k a h power U s.val 0
  let B := fun s : Icc (0:ℝ) 1 => chartTaylor d k a h power U s.val 1
  let C := fun s : Icc (0:ℝ) 1 => chartTaylor d k a h power U s.val 2
  let D := fun s : Icc (0:ℝ) 1 => chartTaylor d k a h power U s.val 3
  let E := fun s : Icc (0:ℝ) 1 => chartTaylor d k a h power U s.val 4
  have hc (i : ℕ) : Continuous (fun s : Icc (0:ℝ) 1 => chartTaylor d k a h power U s.val i) :=
    (chartTaylor_continuous d k a h power U i).comp continuous_subtype_val
  obtain ⟨e,he,hsize,hzero,huniq⟩ := exists_continuous_chart_correction A B C D E
    (hc 0) (hc 1) (hc 2) (hc 3) (hc 4) (fun s => hb s.val s.property)
  have hU : Continuous (inputFunction U) :=
    (Packed.kernelFunction_continuous U 0 1).div_const _
  refine ⟨fun s => inputFunction U s.val+e s,(hU.comp continuous_subtype_val).add he,?_⟩
  intro s
  have hshift (v : ℂ) : chartEquation d k a h power s.val (inputFunction U s.val+v)=
      A s+B s*v+C s*v^2+D s*v^3+E s*v^4 := by
    simpa only [chartEquation,chartTaylor,scalar_integer,Int.cast_zero,A,B,C,D,E] using
      scalar_shifted_horner unitBases ((s.val-1/2:ℝ):ℂ) (inputFunction U s.val) v
        (chartCoefficients d k a h power s.val) (chartCoefficients_length d k a h power s.val)
  refine ⟨?_,?_,?_⟩
  · simpa only [add_sub_cancel_left] using hsize s
  · rw [hshift]
    exact hzero s
  · intro y hy hyr
    have hh := hshift (y-inputFunction U s.val)
    rw [add_sub_cancel, hyr] at hh
    have heq := huniq s (y-inputFunction U s.val) hy hh.symm
    linear_combination heq

noncomputable def extendChart (u : Icc (0:ℝ) 1 → ℂ) (s : ℝ) : ℂ :=
  u (projIcc 0 1 (by norm_num) s)

theorem extendChart_apply (u : Icc (0:ℝ) 1 → ℂ) (s : ℝ) (hs : s∈Icc (0:ℝ) 1) :
    extendChart u s=u ⟨s,hs⟩ := by rw [extendChart,projIcc_of_mem _ hs]

structure ChartRootModel (d : AlgebraicData CatalanCore.GNV.g239) (k : Fin 4)
    (a h : ℝ) (power : ℕ) (U : Kernel.Poly) where
  value : ℝ → ℂ
  continuous : Continuous value
  close : ∀ s∈Icc (0:ℝ) 1, ‖value s-inputFunction U s‖<1/1000000
  root : ∀ s∈Icc (0:ℝ) 1, chartEquation d k a h power s (value s)=0
  unique : ∀ s∈Icc (0:ℝ) 1, ∀ y, ‖y-inputFunction U s‖≤1/10000 →
    chartEquation d k a h power s y=0 → y=value s

noncomputable def chartRootModel (d : AlgebraicData CatalanCore.GNV.g239) (k : Fin 4)
    (a h : ℝ) (power : ℕ) (U : Kernel.Poly) (hb : ChartNewtonBounds d k a h power U) :
    ChartRootModel d k a h power U := by
  let u := Classical.choose (exists_chart_root d k a h power U hb)
  have hu := (Classical.choose_spec (exists_chart_root d k a h power U hb)).1
  have hp := (Classical.choose_spec (exists_chart_root d k a h power U hb)).2
  refine ⟨extendChart u,hu.comp continuous_projIcc,?_,?_,?_⟩
  · intro s hs
    rw [extendChart_apply u s hs]
    exact (hp ⟨s,hs⟩).1
  · intro s hs
    rw [extendChart_apply u s hs]
    exact (hp ⟨s,hs⟩).2.1
  · intro s hs y hy hr
    rw [extendChart_apply u s hs]
    exact (hp ⟨s,hs⟩).2.2 y hy hr

#print axioms chartRootModel
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
