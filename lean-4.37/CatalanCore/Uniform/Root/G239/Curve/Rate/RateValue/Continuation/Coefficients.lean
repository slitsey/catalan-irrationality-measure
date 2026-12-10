module
public import CatalanCore.Uniform.Root.G239.Curve.Rate.RateValue.Continuation.ChartRelations
public import CatalanCore.Uniform.Root.G239.Curve.Loop.PointwiseProgram
public import CatalanCore.Uniform.Root.G239.Curve.Loop.SemanticInputs.Defs
public import CatalanCore.Uniform.Root.G239.Curve.Loop.ScalarShift
@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact.G239
open CatalanCore.Uniform.Decay.Machine.Direct

noncomputable def chartCoefficients (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) (s : ℝ) : List ℂ :=
  Source.chartCoefficients (scalarOperations unitBases ((s-1/2:ℝ):ℂ))
    (algebraicNormalized CatalanCore.GNV.g239) [(d.v 0:ℂ),(d.v 1:ℂ),(d.v 2:ℂ),(d.v 3:ℂ)]
    k (a:ℂ) (h:ℂ) power

noncomputable def chartTaylor (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) (U : Kernel.Poly) (s : ℝ) (i : ℕ) : ℂ :=
  (Program.shiftedQuartic (scalarOperations unitBases ((s-1/2:ℝ):ℂ))
    (chartCoefficients d k a h power s) (inputFunction U s)).getD i 0

theorem chartCoefficients_length (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) (s : ℝ) :
    (chartCoefficients d k a h power s).length=5 := by
  simp only [chartCoefficients,Source.chartCoefficients,List.length_map,List.length_zipIdx,
    Source.homogeneous]
  split_ifs <;> rfl

noncomputable def pointwiseChartCoefficients (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) : List (ℝ → ℂ) :=
  Source.chartCoefficients (pointwiseOperations unitBases (fun s => ((s-1/2:ℝ):ℂ)))
    (constantNormalized (algebraicNormalized CatalanCore.GNV.g239))
    [fun _ => (d.v 0:ℂ),fun _ => (d.v 1:ℂ),fun _ => (d.v 2:ℂ),fun _ => (d.v 3:ℂ)]
    k (fun _ => (a:ℂ)) (fun _ => (h:ℂ)) power

theorem pointwiseChart_evaluate (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) (s : ℝ) :
    List.Forall₂ (fun f c => f s=c) (pointwiseChartCoefficients d k a h power)
      (chartCoefficients d k a h power s) := by
  have H := pointwiseOperations_evaluate unitBases (fun s => ((s-1/2:ℝ):ℂ)) s
  exact Source.chartCoefficients_rel H rfl rfl rfl rfl rfl
    (.cons rfl (.cons rfl (.cons rfl (.cons rfl .nil)))) rfl rfl k power

theorem pointwiseChart_continuous (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) :
    List.Forall₂ (fun f _ => Continuous f) (pointwiseChartCoefficients d k a h power)
      (Source.chartCoefficients unitOperations ⟨(),(),(),(),()⟩ [(),(),(),()]
        k () () power) := by
  have H := continuous_pointwiseOperations unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) (by fun_prop)
  exact Source.chartCoefficients_rel H continuous_const continuous_const continuous_const continuous_const continuous_const
    (.cons continuous_const (.cons continuous_const (.cons continuous_const (.cons continuous_const .nil))))
    continuous_const continuous_const k power

theorem chartTaylor_continuous (d : AlgebraicData CatalanCore.GNV.g239)
    (k : Fin 4) (a h : ℝ) (power : ℕ) (U : Kernel.Poly) (i : ℕ) :
    Continuous (fun s : ℝ => chartTaylor d k a h power U s i) := by
  have H := continuous_pointwiseOperations unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) (by fun_prop)
  have hu : Continuous (inputFunction U) := (Packed.kernelFunction_continuous U 0 1).div_const _
  have hc := H.shiftedQuartic (z:=()) (pointwiseChart_continuous d k a h power) hu
  have hg := H.getD (b:=()) hc (H.integer 0) i
  have he (s : ℝ) := (pointwiseOperations_evaluate unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) s).shiftedQuartic
    (pointwiseChart_evaluate d k a h power s) (show inputFunction U s=inputFunction U s from rfl)
  have hz (s : ℝ) := (pointwiseOperations_evaluate unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) s).getD
    (he s) ((pointwiseOperations_evaluate unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)) s).integer 0) i
  have hf : (fun s : ℝ => chartTaylor d k a h power U s i)=
      (Program.shiftedQuartic (pointwiseOperations unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ)))
        (pointwiseChartCoefficients d k a h power) (inputFunction U)).getD i
          ((pointwiseOperations unitBases (fun s : ℝ => ((s-1/2:ℝ):ℂ))).integer 0) := by
    funext s
    simpa only [chartTaylor,scalar_integer,Int.cast_zero] using (hz s).symm
  rw [hf]
  exact hg

#print axioms chartTaylor_continuous
end CatalanCore.Uniform.Root.G239.Curve.RateIntegrals.Continuation
