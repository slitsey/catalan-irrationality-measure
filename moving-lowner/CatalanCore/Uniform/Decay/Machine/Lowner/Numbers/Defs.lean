module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Cover
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.Regularity
public import CatalanCore.Uniform.Decay.Machine.Lowner.Integrals
public import CatalanCore.Uniform.Decay.Class.ClassDCarrier

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner
open Complex Set Filter Topology Polynomial CoverAux Band MeasureTheory
open CatalanCore.Uniform.Decay.Class

/-- Algebraic part of the single finite-check layout. Closed probe factors
belong to H, never to a collapsed pair of radical roots. -/
structure NumbersAlgebra (D : ClassDRationalDesign) where
  common_bounds : ∀ i : Fin D.blocks.common.n, (0 : ℚ) ≤ (D.blocks.common.block i).u ∧
    (D.blocks.common.block i).v ≤ 1
  data : Data
  nodes : D.nodeMeasure = pieceMeasure [⟨1,0,1⟩,⟨1/2,1,data.e⟩]
  admissible : data.Admissible
  N_degree : data.N.natDegree ≤ data.P.natDegree+1
  discriminant_degree : (data.N^2-data.E).natDegree ≤ 2*data.P.natDegree-2
  even_roots : Even data.roots.length
  simple_poles : (Integrals.allPoles data).Nodup
  H_roots_real : Band.HRootsReal data
  oldBand : Bool
  openedProbe : Bool
  old : ℝ × ℝ
  probe : ℝ × ℝ
  J : ℝ
  old_order : old.1 ≤ old.2
  old_point : oldBand = false → old.1 = J ∧ old.2 = J
  old_simple : oldBand = true → old.1 < old.2
  old_negative : old.2 < 0
  J_end : (J-old.1)*(J-old.2)=0
  point_regular : oldBand = false → 0 < data.E.eval J ∧ 0 < data.N.eval J^2-data.E.eval J
  probe_order : 0 < probe.1 ∧ probe.1 ≤ probe.2 ∧ probe.2 < 1
  probe_open : openedProbe = true → probe.1 < probe.2
  probe_closed : openedProbe = false → probe.1 = probe.2 ∧ data.H.eval probe.1 = 0
  intervals : List (ℝ × ℝ)
  interval_layout : intervals = (if oldBand then [old] else []) ++ (if openedProbe then [probe] else [])
  interval_order : ∀ iv ∈ intervals, iv.1 ≤ iv.2
  interval_separation : intervals.Pairwise Separated
  root_factor : branches data.roots = bandPolynomial intervals
  H_outside : ∀ iv ∈ intervals, ∀ r ∈ data.H.roots, r ≤ iv.1 ∨ iv.2 ≤ r
  endpoints_uncharged : ∀ r ∈ data.roots, CoverAux.eval data.P (r : ℂ) ≠ 0 ∧ r ≠ 1 ∧ r ≠ data.e
  simple_endpoints : ∀ iv ∈ intervals, data.roots.count iv.1 = 1 ∧ data.roots.count iv.2 = 1
  H_endpoints : ∀ iv ∈ intervals, data.H.eval iv.1 ≠ 0 ∧ data.H.eval iv.2 ≠ 0

namespace NumbersAlgebra
noncomputable def certificate {D : ClassDRationalDesign} (n : NumbersAlgebra D) : BandCertificate n.data where
  bands := n.intervals
  ordered := n.interval_order
  separated := n.interval_separation
  factor := n.root_factor
  H_outside := n.H_outside

noncomputable def phase {D : ClassDRationalDesign} (n : NumbersAlgebra D) : ℂ → ℂ :=
  Classical.choose (n.data.exists_phase n.admissible)

 theorem phase_spec {D : ClassDRationalDesign} (n : NumbersAlgebra D) :
    DifferentiableOn ℂ n.phase upper ∧
      (∀ w ∈ upper, Complex.exp (n.phase w)=n.data.phaseExp w) ∧ n.phase I=0 ∧
      ∀ w ∈ upper, n.phase (deck w) = -n.phase w :=
  Classical.choose_spec (n.data.exists_phase n.admissible)

noncomputable def potential {D : ClassDRationalDesign} (n : NumbersAlgebra D) : ℂ → ℂ :=
  n.data.potential n.phase
noncomputable def U {D : ClassDRationalDesign} (n : NumbersAlgebra D) (x : ℝ) : ℝ :=
  rawTrace n.data n.potential x
noncomputable def V {D : ClassDRationalDesign} (n : NumbersAlgebra D) (x : ℝ) : ℝ :=
  (boundaryTrace (Integrals.coverSecond n.data n.phase) (rawLift n.data x)).re
noncomputable def phaseValue {D : ClassDRationalDesign} (n : NumbersAlgebra D) : ℂ :=
  ∫ t in Ioo (0 : ℝ) 1,
    (Integrals.InfinityFactors.phasePolynomial n.data 2).eval (t : ℂ) /
      ((Integrals.InfinityFactors.fromData n.data).denominator 2 t *
        (Integrals.InfinityFactors.fromData n.data).radical 2 t)
noncomputable def levelValue {D : ClassDRationalDesign} (n : NumbersAlgebra D) : ℝ :=
  -(∫ t in Ioo (0 : ℝ) 1,
    (Integrals.InfinityFactors.levelPolynomial n.data 2).eval (t : ℂ) /
      ((Integrals.InfinityFactors.fromData n.data).denominator 2 t *
        (Integrals.InfinityFactors.fromData n.data).radical 2 t)).re
end NumbersAlgebra

/-- N1--N4 consist solely of coefficient identities, finite real orders and
values at the finite algebraic catalogues. Analytic charge/arc/field data are
supplied separately to the assembly theorem, not stored in Numbers. -/
structure Numbers (D : ClassDRationalDesign) extends NumbersAlgebra D where
  L : ℝ
  rho : ℝ
  delta : ℝ
  zeta : ℝ
  kappa : ℝ
  phase_mark : toNumbersAlgebra.phaseValue = (Real.pi : ℂ)*I
  level_eq : L = toNumbersAlgebra.levelValue
  level_pos : 0 < L
  old_zero : toNumbersAlgebra.U old.1 = 0
  raw_height : (rawPhase data toNumbersAlgebra.potential J).im < 0
  marking : oldBand = true →
    (rawPhase data toNumbersAlgebra.phase ((old.1+old.2)/2)).im*(2*J-old.1-old.2)>0
  trace_points : ∀ x ∈ realTracePoints data,
    (x < old.1 → toNumbersAlgebra.U x < 0) ∧ (old.2 < x → 0 < toNumbersAlgebra.U x)
  trace_bands : ∀ iv ∈ intervals,
    (iv.1 < old.1 → toNumbersAlgebra.U iv.1 < 0) ∧
    (old.2 < iv.2 → 0 < toNumbersAlgebra.U iv.1)
  density_endpoints : ∀ iv ∈ intervals,
    0 ≤ prospectiveDensity data toNumbersAlgebra.phase J iv.1 ∧
    0 ≤ prospectiveDensity data toNumbersAlgebra.phase J iv.2
  density_band_ends : ∀ iv ∈ intervals,
    0 ≤ rawDensity data toNumbersAlgebra.phase (1+nodeDensity data.e iv.1) (bandFactor J iv) iv.1 ∧
    0 ≤ rawDensity data toNumbersAlgebra.phase (1+nodeDensity data.e iv.1) (bandFactor J iv) iv.2
  density_critical : ∀ iv ∈ intervals, ∀ x ∈ (criticalPolynomial data).roots,
    x ∈ Ioo iv.1 iv.2 →
      0 ≤ rawDensity data toNumbersAlgebra.phase (1+nodeDensity data.e iv.1) (bandFactor J iv) x
  density_gaps : ∀ p ∈ gapPatterns data toNumbersAlgebra.certificate J,
    0 ≤ prospectiveDensity data toNumbersAlgebra.phase J
      (gapRepresentative data toNumbersAlgebra.certificate J p)
  width : probe.2-probe.1 = zeta^2
  probe_level : rho = 2*toNumbersAlgebra.U probe.1+kappa^2
  complementarity : kappa*zeta = 0
  loss_pos : 0 < delta
  probe_zero : toNumbersAlgebra.U 0 ≤ toNumbersAlgebra.U probe.1
  probe_one : toNumbersAlgebra.U 1 ≤ toNumbersAlgebra.U probe.1
  probe_critical : ∀ x ∈ realTracePoints data, x ∈ Ioo (0 : ℝ) 1 →
    toNumbersAlgebra.U x ≤ toNumbersAlgebra.U probe.1
  probe_bands : ∀ iv ∈ intervals, (∃ x ∈ Ioo (0 : ℝ) 1, x ∈ Icc iv.1 iv.2) →
    toNumbersAlgebra.U iv.1 ≤ toNumbersAlgebra.U probe.1

end CatalanCore.Uniform.Decay.Machine.Lowner
