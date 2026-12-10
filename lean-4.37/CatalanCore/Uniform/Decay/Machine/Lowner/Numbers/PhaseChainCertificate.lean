module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.NamedPoints
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Signs
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.GapPropagation
public import CatalanCore.Uniform.Decay.Machine.Lowner.Band.AlgebraicStrip

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.PhaseChain

open Complex Set Filter Topology Polynomial CoverAux Band
open CatalanCore.Uniform.Decay.Class
open Numbers.NamedPoints

variable {D : ClassDRationalDesign}

noncomputable def labelValue (k : ℤ) : ℝ := (k : ℝ)*(Real.pi/2)
noncomputable def algebraicSine (d : Data) (k : ℤ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^k*(d.phaseExpExtension x (rawLift d x)).im
noncomputable def algebraicParity (d : Data) (k : ℤ) (x : ℝ) : ℝ :=
  (-1 : ℝ)^k*(d.phaseExpExtension x (rawLift d x)).re
noncomputable def chargeProduct (d : Data) (x : ℝ) : ℝ :=
  d.N.eval x*(d.yExtension x (rawLift d x)).re
def stripLower (k : ℤ) (upward : Bool) : ℤ := if upward then k else k-1
def stripEnd (k : ℤ) (upper : Bool) : ℤ := if upper then k+1 else k
noncomputable def pointDensityCode (n : NumbersAlgebra D) (x : ℝ) (k : ℤ) : ℝ :=
  1+nodeDensity n.data.e x+(if x<n.J then 1 else -1)*(k : ℝ)/2
noncomputable def bandDensityCode (n : NumbersAlgebra D) (iv : ℝ × ℝ) (k : ℤ) : ℝ :=
  1+nodeDensity n.data.e iv.1+(if n.J ≤ iv.1 then -1 else 1)*(k : ℝ)

inductive Claim where
  | gap (p : Finset ℝ) (k : ℤ)
  | point (x : ℝ) (k : ℤ)
  | band (iv : ℝ × ℝ) (k : ℤ)

/-- A finite phase-free derivation. Geometry is finite cut/band adjacency;
the scalar guards contain only algebraic boundary expressions. -/
inductive Derivation (n : NumbersAlgebra D) : Claim → Prop where
  | leftTail (p : Finset ℝ)
      (hp : ∀ᶠ x in atBot, x∈gapCell n.data n.certificate n.J p) :
      Derivation n (.gap p (-2))
  | rightTail (p : Finset ℝ)
      (hp : ∀ᶠ x in atTop, x∈gapCell n.data n.certificate n.J p) :
      Derivation n (.gap p 2)
  | charge (p q : Finset ℝ) (k : ℤ) (a : ℝ) (m : ℕ) (R : Polynomial ℝ)
      (pole : Bool) (previous : Derivation n (.gap p k))
      (hp : p∈gapPatterns n.data n.certificate n.J)
      (hq : q∈gapPatterns n.data n.certificate n.J)
      (ha : ∀ r∈n.data.roots,a≠r)
      (hE : n.data.E=(X-C a)^m*R) (hR : R.eval a≠0)
      (hs : if pole then 0<chargeProduct n.data a else chargeProduct n.data a<0)
      (hl : ∀ᶠ x in 𝓝[<] a,x∈gapCell n.data n.certificate n.J p)
      (hr : ∀ᶠ x in 𝓝[>] a,x∈gapCell n.data n.certificate n.J q) :
      Derivation n (.gap q (k-(if pole then -(m : ℤ) else (m : ℤ))))
  | pointFromGap (p : Finset ℝ) (k : ℤ) (a : ℝ)
      (previous : Derivation n (.gap p k))
      (ha : a∈closure (gapCell n.data n.certificate n.J p))
      (hu : a∈baseUncharged n.data) : Derivation n (.point a k)
  | gapFromPoint (p : Finset ℝ) (k : ℤ) (a : ℝ)
      (previous : Derivation n (.point a k))
      (hp : p∈gapPatterns n.data n.certificate n.J)
      (ha : a∈closure (gapCell n.data n.certificate n.J p))
      (hu : a∈baseUncharged n.data) : Derivation n (.gap p k)
  | bandFromPoint (iv : ℝ × ℝ) (q t : ℝ) (k : ℤ) (upward : Bool)
      (previous : Derivation n (.point q (2*k)))
      (hi : iv∈n.intervals) (hlr : iv.1 < iv.2) (hq : q∈Icc iv.1 iv.2)
      (ht : t∈Ioo iv.1 iv.2)
      (hs : if upward then 0<algebraicSine n.data k t else algebraicSine n.data k t<0) :
      Derivation n (.band iv (stripLower k upward))
  | pointFromBand (iv : ℝ × ℝ) (a : ℝ) (k : ℤ) (upper : Bool)
      (previous : Derivation n (.band iv k))
      (hi : iv∈n.intervals) (hlr : iv.1 < iv.2) (ha : a∈Icc iv.1 iv.2)
      (hzero : (n.data.phaseExpExtension a (rawLift n.data a)).im=0)
      (hs : if upper then algebraicParity n.data k a<0 else 0<algebraicParity n.data k a) :
      Derivation n (.point a (2*stripEnd k upper))

structure Certificate (n : NumbersAlgebra D) where
  e_ge_one : 1≤n.data.e
  taylorCoefficients : List ℝ
  taylorBoxes : List Row2.Value.Ball
  taylor_identity : n.data.N.comp (X+C 1)=coefficientPolynomial taylorCoefficients
  taylor_enclosed : List.Forall₂ (fun b c => b.Holds c) taylorBoxes taylorCoefficients
  taylor_negative : negativeRayCheck taylorBoxes=true
  gaps : ∀ p∈gapPatterns n.data n.certificate n.J, ∃ k : ℤ,
    Derivation n (.gap p k) ∧ ∃ q∈gapCell n.data n.certificate n.J p,0≤pointDensityCode n q k
  bands : ∀ iv∈n.intervals, ∃ k : ℤ, Derivation n (.band iv k) ∧
    0≤bandDensityCode n iv k ∧ 0≤bandDensityCode n iv (k+1)
  endpoints : ∀ iv∈n.intervals, ∃ k l : ℤ,
    Derivation n (.point iv.1 k) ∧ Derivation n (.point iv.2 l) ∧
      0≤pointDensityCode n iv.1 k ∧ 0≤pointDensityCode n iv.2 l
  marking : n.oldBand=true → ∃ k : ℤ, Derivation n (.band n.old k) ∧
    ((k<0 ∧ n.J=n.old.1) ∨ (0≤k ∧ n.J=n.old.2))

structure Fields (n : NumbersAlgebra D) : Prop where
  marking : n.oldBand=true →
    (rawPhase n.data n.phase ((n.old.1+n.old.2)/2)).im*(2*n.J-n.old.1-n.old.2)>0
  density_endpoints : ∀ iv∈n.intervals,
    0≤prospectiveDensity n.data n.phase n.J iv.1 ∧ 0≤prospectiveDensity n.data n.phase n.J iv.2
  density_band_ends : ∀ iv∈n.intervals,
    0≤rawDensity n.data n.phase (1+nodeDensity n.data.e iv.1) (bandFactor n.J iv) iv.1 ∧
    0≤rawDensity n.data n.phase (1+nodeDensity n.data.e iv.1) (bandFactor n.J iv) iv.2
  density_critical : ∀ iv∈n.intervals, ∀ x∈(criticalPolynomial n.data).roots,
    x∈Ioo iv.1 iv.2 →
      0≤rawDensity n.data n.phase (1+nodeDensity n.data.e iv.1) (bandFactor n.J iv) x
  density_gaps : ∀ p∈gapPatterns n.data n.certificate n.J,
    0≤prospectiveDensity n.data n.phase n.J (gapRepresentative n.data n.certificate n.J p)
  no_N_roots : n.data.N.roots.toFinset.filter (fun x => n.data.E.eval x<0)=∅
  trace_points : realTracePoints n.data =
    n.data.P.roots.toFinset ∪ {1,n.data.e} ∪ n.data.H.roots.toFinset ∪ n.data.roots.toFinset

end CatalanCore.Uniform.Decay.Machine.Lowner.NumbersAlgebra.PhaseChain
