module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.PhasePlan

@[expose] public section

namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase

open Complex Set Filter Topology Polynomial CoverAux Band NumbersAlgebra.PhaseChain
open CatalanCore.Uniform.Decay.Class
variable {D : ClassDRationalDesign}

/-- Local data at one cut. No phase claim or Derivation is an input. These are
finite order/factor facts and the radical sign results supplied by Box.Signs. -/
inductive StepFacts (n : NumbersAlgebra D) (g h : Finset ℝ) (iv : ℝ × ℝ) : Event → Prop where
  | charge (m : ℕ) (pole : Bool) (a : ℝ) (R : Polynomial ℝ)
      (ha : ∀ r∈n.data.roots,a≠r) (hE : n.data.E=(X-C a)^m*R) (hR : R.eval a≠0)
      (hs : if pole then 0<chargeProduct n.data a else chargeProduct n.data a<0)
      (hl : ∀ᶠ x in 𝓝[<] a,x∈gapCell n.data n.certificate n.J g)
      (hr : ∀ᶠ x in 𝓝[>] a,x∈gapCell n.data n.certificate n.J h) :
      StepFacts n g h iv (.charge m pole)
  | ordinary (a : ℝ) (hu : a∈baseUncharged n.data)
      (hl : a∈closure (gapCell n.data n.certificate n.J g))
      (hr : a∈closure (gapCell n.data n.certificate n.J h)) : StepFacts n g h iv .ordinary
  | band (a : ℤ) (up top : Bool) (A : ℚ) (right : Bool)
      (AL AR : ℚ) (sL sR old selected : Bool) (t : ℝ)
      (hi : iv∈n.intervals) (ht : t∈Ioo iv.1 iv.2)
      (hl : iv.1∈closure (gapCell n.data n.certificate n.J g))
      (hr : iv.2∈closure (gapCell n.data n.certificate n.J h))
      (hs : if up then 0<algebraicSine n.data a t else algebraicSine n.data a t<0)
      (hz : (n.data.phaseExpExtension iv.2 (rawLift n.data iv.2)).im=0)
      (hp : if top then algebraicParity n.data (stripLower a up) iv.2<0
        else 0<algebraicParity n.data (stripLower a up) iv.2)
      (hA : (A : ℝ)=1+nodeDensity n.data.e iv.1)
      (hside : (if right then (-1 : ℝ) else 1)=(if n.J ≤ iv.1 then -1 else 1))
      (hAL : (AL : ℝ)=1+nodeDensity n.data.e iv.1)
      (hAR : (AR : ℝ)=1+nodeDensity n.data.e iv.2)
      (hSL : (if sL then (1 : ℝ) else -1)=(if iv.1<n.J then 1 else -1))
      (hSR : (if sR then (1 : ℝ) else -1)=(if iv.2<n.J then 1 else -1))
      (hold : old=true ↔ n.oldBand=true ∧ iv=n.old)
      (hselected : old=true → if selected then n.J=iv.2 else n.J=iv.1) :
      StepFacts n g h iv (.band a up top A right AL AR sL sR old selected)

structure Geometry (n : NumbersAlgebra D) {s : ℕ} (p : Plan s) where
  gaps : Fin (s+1) → Finset ℝ
  bands : Fin s → ℝ × ℝ
  samples : Fin (s+1) → ℝ
  gap_valid : ∀ i,gaps i∈gapPatterns n.data n.certificate n.J
  sample_mem : ∀ i,samples i∈gapCell n.data n.certificate n.J (gaps i)
  baseline : ∀ i,(p.baselines i : ℝ)=1+nodeDensity n.data.e (samples i)
  side : ∀ i,(if p.left i then (1 : ℝ) else -1)=(if samples i<n.J then 1 else -1)
  left_tail : ∀ᶠ x in atBot,x∈gapCell n.data n.certificate n.J (gaps 0)
  steps : ∀ i,StepFacts n (gaps i.castSucc) (gaps i.succ) (bands i) (p.events i)
  cover_gaps : ∀ g∈gapPatterns n.data n.certificate n.J,∃ i,gaps i=g
  cover_bands : ∀ iv∈n.intervals,∃ i,(p.events i).isBand=true ∧ bands i=iv
  e_ge_one : 1≤n.data.e
  taylorCoefficients : List ℝ
  taylor_identity : n.data.N.comp (X+C 1)=Numbers.NamedPoints.coefficientPolynomial taylorCoefficients
  taylor_enclosed : List.Forall₂ (fun b c => b.Holds c) p.taylorBoxes taylorCoefficients

structure BandEvidence (n : NumbersAlgebra D) (iv : ℝ × ℝ) where
  lower : ℤ
  band : Derivation n (.band iv lower)
  low_density : 0≤bandDensityCode n iv lower
  high_density : 0≤bandDensityCode n iv (lower+1)
  left_label : ℤ
  right_label : ℤ
  left_point : Derivation n (.point iv.1 left_label)
  right_point : Derivation n (.point iv.2 right_label)
  left_density : 0≤pointDensityCode n iv.1 left_label
  right_density : 0≤pointDensityCode n iv.2 right_label
  marking : n.oldBand=true → iv=n.old →
    (lower<0 ∧ n.J=n.old.1) ∨ (0≤lower ∧ n.J=n.old.2)

theorem pointCode_cast (A : ℚ) (s : Bool) (k : ℤ) :
    ((pointCode A s k : ℚ) : ℝ)=(A : ℝ)+(if s then 1 else -1)*(k : ℝ)/2 := by
  cases s <;> simp [pointCode]

theorem bandCode_cast (A : ℚ) (s : Bool) (k : ℤ) :
    ((bandCode A s k : ℚ) : ℝ)=(A : ℝ)+(if s then -1 else 1)*(k : ℝ) := by
  cases s <;> simp [bandCode]

end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.Phase
