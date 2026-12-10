module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsManifest
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.SignsChecks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
open Set Filter Topology Complex Polynomial CoverAux Band SolveAux
open CatalanCore.Uniform.Decay.CurveSign
open CatalanCore.Uniform.Decay.Class

inductive TraceRegion where
  | beforeProbe | afterProbe | oldBand | probeBand
  deriving Inhabited
structure TraceSample where
  point : ℚ
  region : TraceRegion
  roots : List Bool
  deriving Inhabited
 def TraceSample.expression {k : ℕ} (s : TraceSample) : Scalar k := .const s.point
 def sampleCheck {k : ℕ} (f : AlgebraicFamily k) (s : TraceSample) (lo hi : Fin k→ℚ) : Bool :=
  match s.region with
  | .beforeProbe => chargeCheck f s.expression s.roots true lo hi &&
      scalarCheck .positive (.add f.coordinates.probeLeft (.neg s.expression)) lo hi
  | .afterProbe => chargeCheck f s.expression s.roots false lo hi &&
      scalarCheck .positive (.add s.expression (.neg f.coordinates.probeR)) lo hi
  | .oldBand => f.coordinates.oldBand &&
      scalarCheck .positive (.add s.expression (.neg f.coordinates.oldLeft)) lo hi &&
      scalarCheck .positive (.add f.coordinates.oldR (.neg s.expression)) lo hi
  | .probeBand => f.coordinates.openedProbe &&
      scalarCheck .positive (.add s.expression (.neg f.coordinates.probeLeft)) lo hi &&
      scalarCheck .positive (.add f.coordinates.probeR (.neg s.expression)) lo hi

 theorem sampleCheck_sound {D : ClassDRationalDesign} {k : ℕ} (f : AlgebraicFamily k)
    (N : NumbersAlgebra D) {x : Fin k→ℝ} (hm : Matches f N x) (s : TraceSample)
    (lo hi : Fin k→ℚ) (hx : InBox lo hi x) (hc : sampleCheck f s lo hi=true)
    (hout : ∀iv∈N.intervals,(s.point : ℝ)∉Icc iv.1 iv.2) :
    ((s.point : ℝ)<N.probe.1 → 0<NumbersAlgebra.TraceSigns.radicalProduct N.data s.point) ∧
    (N.probe.2<(s.point : ℝ) → NumbersAlgebra.TraceSigns.radicalProduct N.data s.point<0) := by
  have ha : (f.data x).Admissible := by rw [←hm.data]; exact N.admissible
  cases hr : s.region with
  | beforeProbe =>
    have hh : chargeCheck f s.expression s.roots true lo hi=true ∧
        scalarCheck .positive (.add f.coordinates.probeLeft (.neg s.expression)) lo hi=true := by
      simpa only [sampleCheck,hr,Bool.and_eq_true] using hc
    have hs := chargeCheck_sound f s.expression s.roots true lo hi hx ha hh.1
    have hsign : 0<NumbersAlgebra.TraceSigns.radicalProduct N.data s.point := by
      rw [hm.data]
      exact hs
    have hb := scalarCheck_sound .positive (.add f.coordinates.probeLeft (.neg s.expression)) lo hi hx hh.2
    have hp : (s.point : ℝ)<N.probe.1 := by
      rw [hm.probe]
      change 0<f.coordinates.probeLeft.eval x+ -(s.point : ℝ) at hb
      change (s.point : ℝ)<f.coordinates.probeLeft.eval x
      linarith
    exact ⟨fun _ => hsign,fun hh => (not_lt_of_ge N.probe_order.2.1 (hh.trans hp)).elim⟩
  | afterProbe =>
    have hh : chargeCheck f s.expression s.roots false lo hi=true ∧
        scalarCheck .positive (.add s.expression (.neg f.coordinates.probeR)) lo hi=true := by
      simpa only [sampleCheck,hr,Bool.and_eq_true] using hc
    have hs := chargeCheck_sound f s.expression s.roots false lo hi hx ha hh.1
    have hsign : NumbersAlgebra.TraceSigns.radicalProduct N.data s.point<0 := by
      rw [hm.data]
      exact hs
    have hb := scalarCheck_sound .positive (.add s.expression (.neg f.coordinates.probeR)) lo hi hx hh.2
    have hp : N.probe.2<(s.point : ℝ) := by
      rw [hm.probe]
      change 0<(s.point : ℝ)+ -f.coordinates.probeR.eval x at hb
      change f.coordinates.probeR.eval x<(s.point : ℝ)
      linarith
    exact ⟨fun hh => (not_lt_of_ge N.probe_order.2.1 (hp.trans hh)).elim,fun _ => hsign⟩
  | oldBand =>
    have hh : (f.coordinates.oldBand=true ∧
        scalarCheck .positive (.add s.expression (.neg f.coordinates.oldLeft)) lo hi=true) ∧
        scalarCheck .positive (.add f.coordinates.oldR (.neg s.expression)) lo hi=true := by
      simpa only [sampleCheck,hr,Bool.and_eq_true] using hc
    have hl := scalarCheck_sound .positive (.add s.expression (.neg f.coordinates.oldLeft)) lo hi hx hh.1.2
    have hr := scalarCheck_sound .positive (.add f.coordinates.oldR (.neg s.expression)) lo hi hx hh.2
    have hi : f.coordinates.old x∈N.intervals := by rw [hm.bands]; simp [CoordinateLayout.bands,hh.1.1]
    apply False.elim (hout _ hi _)
    change (f.coordinates.oldLeft.eval x≤(s.point : ℝ)) ∧ ((s.point : ℝ)≤f.coordinates.oldR.eval x)
    change 0<(s.point : ℝ)+ -f.coordinates.oldLeft.eval x at hl
    change 0<f.coordinates.oldR.eval x+ -(s.point : ℝ) at hr
    constructor <;> linarith
  | probeBand =>
    have hh : (f.coordinates.openedProbe=true ∧
        scalarCheck .positive (.add s.expression (.neg f.coordinates.probeLeft)) lo hi=true) ∧
        scalarCheck .positive (.add f.coordinates.probeR (.neg s.expression)) lo hi=true := by
      simpa only [sampleCheck,hr,Bool.and_eq_true] using hc
    have hl := scalarCheck_sound .positive (.add s.expression (.neg f.coordinates.probeLeft)) lo hi hx hh.1.2
    have hr := scalarCheck_sound .positive (.add f.coordinates.probeR (.neg s.expression)) lo hi hx hh.2
    have hi : f.coordinates.probe x∈N.intervals := by rw [hm.bands]; simp [CoordinateLayout.bands,hh.1.1]
    apply False.elim (hout _ hi _)
    change (f.coordinates.probeLeft.eval x≤(s.point : ℝ)) ∧ ((s.point : ℝ)≤f.coordinates.probeR.eval x)
    change 0<(s.point : ℝ)+ -f.coordinates.probeLeft.eval x at hl
    change 0<f.coordinates.probeR.eval x+ -(s.point : ℝ) at hr
    constructor <;> linarith

structure TraceTable (k : ℕ) where
  cuts : List (Scalar k)
  samples : List TraceSample
 def TraceTable.check {k : ℕ} (T : TraceTable k) (f : AlgebraicFamily k) (lo hi : Fin k→ℚ) : Bool :=
  expressionCoverCheck (criticalExpressions f) T.cuts &&
    sampleChainCheck T.cuts (T.samples.map TraceSample.expression) lo hi &&
    T.samples.all (fun s => sampleCheck f s lo hi) && f.coordinates.check lo hi

 theorem TraceTable.check_sound {D : ClassDRationalDesign} {k : ℕ} (T : TraceTable k)
    (f : AlgebraicFamily k) (N : NumbersAlgebra D) (lo hi : Fin k→ℚ)
    {x : Fin k→ℝ} (hx : InBox lo hi x) (hm : Matches f N x)
    (hN : N.data.N.roots.toFinset.filter (fun r => N.data.E.eval r<0)=∅)
    (hc : T.check f lo hi=true) : NumbersAlgebra.TraceSigns.Certificate N := by
  have hh : ((expressionCoverCheck (criticalExpressions f) T.cuts=true ∧
      sampleChainCheck T.cuts (T.samples.map TraceSample.expression) lo hi=true) ∧
      T.samples.all (fun s => sampleCheck f s lo hi)=true) ∧ f.coordinates.check lo hi=true := by
    simpa only [TraceTable.check,Bool.and_eq_true] using hc
  have hchain := sampleChainCheck_sound T.cuts (T.samples.map TraceSample.expression) lo hi hx hh.1.1.2
  apply certificate_of_sample_chain_superset N hchain (cutManifest_sound f N hm hN T.cuts hh.1.1.1)
  intro q hq hout
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp hq
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp he
  exact sampleCheck_sound f N hm s lo hi hx (List.all_eq_true.mp hh.1.2 s hs) hout
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Signs.TraceTable.check_sound
