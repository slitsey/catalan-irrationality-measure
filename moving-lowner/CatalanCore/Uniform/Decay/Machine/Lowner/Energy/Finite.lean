module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Blocks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Decay.ComplexEnergy

/-- An opened real band: base density 1+2m, and constant physical U. -/
structure BandBlock where
  lo : ℝ
  hi : ℝ
  base : ℝ
  level : ℝ

noncomputable def bandIntegral (U phase : ℝ → ℝ) (B : BandBlock) : ℝ :=
  ∫ x in B.lo..B.hi, U x * (B.base-phase x)

/-- P is Im W/π, the primitive of the phase density Im Θ/π. -/
noncomputable def bandValue (V P : ℝ → ℝ) (B : BandBlock) : ℝ :=
  B.base * (V B.hi - V B.lo) - B.level * (P B.hi-P B.lo)

theorem bands_integral_eq (U phase V P : ℝ → ℝ) (bands : List BandBlock)
    (hU : ∀ B ∈ bands, IntervalIntegrable U volume B.lo B.hi)
    (hp : ∀ B ∈ bands, IntervalIntegrable phase volume B.lo B.hi)
    (hV : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt V (U x) x)
    (hP : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt P (phase x) x)
    (hl : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, U x = B.level) :
    (bands.map (bandIntegral U phase)).sum = (bands.map (bandValue V P)).sum := by
  apply congrArg List.sum
  apply List.map_congr_left
  intro B hB
  exact band_integral_eq (hU B hB) (hp B hB) (hV B hB) (hP B hB) (hl B hB)

/-- Finite endpoint value for any arm list: each junction supplies one upper
and one reflected arc; constant-phase gaps and opened bands are separate real blocks. -/
noncomputable def finiteValue (V P : ℝ → ℝ) (junctions : List ℝ)
    (gaps : List RealBlock) (bands : List BandBlock) (dd : ℝ) : ℝ :=
  -2 * (junctions.map V).sum + (gaps.map (blockValue V)).sum +
    (bands.map (bandValue V P)).sum - dd

theorem finite_D {σ κ : Measure ℂ} [IsFiniteMeasure σ] [IsFiniteMeasure κ]
    {b A α T L δ dd : ℝ} {G : ℂ → ℝ} {U phase V P : ℝ → ℝ}
    (junctions : List ℝ) (gaps : List RealBlock) (bands : List BandBlock)
    (hσ : BallMajA σ b A α) (hκ : BallMajA κ b A α)
    (hmσ : σ.real univ = T) (hmκ : κ.real univ = T)
    (hreal : ∀ᵐ z ∂κ, z.im = 0)
    (hG : ∀ z, G z = 2 * Real.pi * |z.im| - 2 * potC σ z + 2 * potC κ z - 2 * L)
    (hmoment : Real.pi * (∫ z, |z.im| ∂σ) = -2 * (junctions.map V).sum)
    (hgap : -1/2 * gapIntegral σ κ G = (gaps.map (blockIntegral U)).sum +
      (bands.map (bandIntegral U phase)).sum)
    (hUg : ∀ B ∈ gaps, IntervalIntegrable U volume B.lo B.hi)
    (hVg : ∀ B ∈ gaps, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt V (U x) x)
    (hUb : ∀ B ∈ bands, IntervalIntegrable U volume B.lo B.hi)
    (hp : ∀ B ∈ bands, IntervalIntegrable phase volume B.lo B.hi)
    (hVb : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt V (U x) x)
    (hP : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt P (phase x) x)
    (hl : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, U x = B.level) :
    scalarD σ κ T (2*L-δ) dd = finiteValue V P junctions gaps bands dd - T*δ := by
  rw [decay_from_gap hσ hκ hmσ hmκ hreal hG,hmoment]
  have hg := hgap
  rw [blocks_integral_eq U V gaps hUg hVg,
    bands_integral_eq U phase V P bands hUb hp hVb hP hl] at hg
  unfold finiteValue
  linarith

#print axioms finite_D
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
