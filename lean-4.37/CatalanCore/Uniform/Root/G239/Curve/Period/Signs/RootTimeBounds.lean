module

public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.CurveConstants
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.TimeSource
public import CatalanCore.Uniform.Root.G239.Curve.Period.Signs.FamilyCandidate

@[expose] public section
set_option autoImplicit false
namespace CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
open Complex Set CatalanMeasure.Parametric
open CatalanCore.Uniform.Decay.Machine.RH.Curve.Loop.Compact
open CatalanCore.Uniform.Decay.Machine.Direct
open Arithmetic

def PathRep (bases : Powers) (width : ℕ) (path : PathCoefficients) : Prop :=
  CurveRealizes bases width path.midpoint (fun _ => (0 : ℂ)) ∧
  CurveRealizes bases width path.slope (fun _ => (3 : ℂ)) ∧
  CurveRealizes bases width path.bulge (fun _ => (1+2*Complex.I : ℂ))

theorem root_time_realizes {P : Parameters} (bases : Powers) (width scale : ℕ)
    (ha : 0 < bases.a) (hb : 0 < bases.b) (hc : 0 < bases.c) (hd : 0 < bases.d)
    (ha2 : bases.a = 2) (hdS : bases.d = scale) (hw : 0 < width)
    (d : Normalized) (coords : List ℤ) (path : PathCoefficients)
    (u j : Kernel.Poly) (hub : u.bits = 0) (hjb : j.bits = 0)
    (hu : u.valid = true) (hj : j.valid = true)
    (hn : NormalizedRep P bases width d) (hp : PathRep bases width path) :
    let p := rootValues bases width d coords path u j
    let q := timePhysicalQuantities bases (coefficientCandidate P scale coords)
      (seedTime scale u) (seedTime scale j)
    CurveRealizes bases width p.residual q.residual ∧
    CurveRealizes bases width p.inverseDefect q.inverseDefect ∧
    CurveRealizes bases width p.quadratic q.quadratic ∧
    CurveRealizes bases width p.cubic q.cubic ∧ CurveRealizes bases width p.quartic q.quartic := by
  let r := curve_operations_rel bases width ha hb hc hd ha2
  exact programRootQuantities_rel r
    (d := d.toData) (e := physicalTimeNormalized P)
    (coords := fun i => Poly.constant (coords.getD i.val 0,0) ⟨0,0,0,1⟩)
    (vals := fun i _ => ((coefficientCandidate P scale coords).v i : ℂ))
    hn.1 hn.2.1 hn.2.2.1 hn.2.2.2.1 hn.2.2.2.2
    (candidateCoordinate_realizes bases width scale hdS coords)
    hp.1 hp.2.1 hp.2.2
    (curveRealizes_seed bases width scale ha2 hdS u hub hw hu)
    (curveRealizes_seed bases width scale ha2 hdS j hjb hw hj)

theorem root_time_checked_bounds {P : Parameters} (bases : Powers) (width scale : ℕ)
    (ha : 0 < bases.a) (hb : 0 < bases.b) (hc : 0 < bases.c) (hd : 0 < bases.d)
    (ha2 : bases.a = 2) (hdS : bases.d = scale) (hw : 0 < width)
    (d : Normalized) (coords : List ℤ) (path : PathCoefficients)
    (u j : Kernel.Poly) (hub : u.bits = 0) (hjb : j.bits = 0)
    (hn : NormalizedRep P bases width d) (hp : PathRep bases width path)
    (bounds : Thresholds) (hcheck : unitCheck bases width d coords path u j bounds = true) :
    let q := timePhysicalQuantities bases (coefficientCandidate P scale coords)
      (seedTime scale u) (seedTime scale j)
    ∀ s ∈ Icc (0 : ℝ) 1,
      ‖q.residual s‖ ≤ (bounds.residual.1 : ℝ)/(bounds.residual.2 : ℝ) ∧
      ‖q.inverseDefect s‖ ≤ (bounds.inverseDefect.1 : ℝ)/(bounds.inverseDefect.2 : ℝ) ∧
      ‖q.quadratic s‖ ≤ (bounds.quadratic.1 : ℝ)/(bounds.quadratic.2 : ℝ) ∧
      ‖q.cubic s‖ ≤ (bounds.cubic.1 : ℝ)/(bounds.cubic.2 : ℝ) ∧
      ‖q.quartic s‖ ≤ (bounds.quartic.1 : ℝ)/(bounds.quartic.2 : ℝ) := by
  obtain ⟨hu,hj,hA,hB,hC,hD,hE⟩ := unitCheck_spec bases width d coords path u j bounds hcheck
  have hr := root_time_realizes bases width scale ha hb hc hd ha2 hdS hw d coords path
    u j hub hjb hu hj hn hp
  have hpos (p : Poly) : 0 < p.denominator.value bases := Powers.value_pos bases _ ha hb hc hd
  dsimp only
  intro s hs
  exact ⟨hr.1.norm_le_check (hpos _) hA hs,
    hr.2.1.norm_le_check (hpos _) hB hs,
    hr.2.2.1.norm_le_check (hpos _) hC hs,
    hr.2.2.2.1.norm_le_check (hpos _) hD hs,
    hr.2.2.2.2.norm_le_check (hpos _) hE hs⟩

#print axioms root_time_checked_bounds
end CatalanCore.Uniform.Root.G239.Curve.PeriodSigns
