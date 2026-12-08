module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Balance
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Decay.ComplexEnergy

structure RealBlock where
  lo : ℝ
  hi : ℝ
  density : ℝ

noncomputable def blockIntegral (U : ℝ → ℝ) (B : RealBlock) : ℝ :=
  B.density * ∫ x in B.lo..B.hi, U x
noncomputable def blockValue (V : ℝ → ℝ) (B : RealBlock) : ℝ :=
  B.density * (V B.hi - V B.lo)

theorem block_integral_eq (U V : ℝ → ℝ) (B : RealBlock)
    (hU : IntervalIntegrable U volume B.lo B.hi)
    (hV : ∀ x ∈ uIcc B.lo B.hi, HasDerivAt V (U x) x) :
    blockIntegral U B = blockValue V B := by
  unfold blockIntegral blockValue
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hV hU]

theorem blocks_integral_eq (U V : ℝ → ℝ) (blocks : List RealBlock)
    (hU : ∀ B ∈ blocks, IntervalIntegrable U volume B.lo B.hi)
    (hV : ∀ B ∈ blocks, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt V (U x) x) :
    (blocks.map (blockIntegral U)).sum = (blocks.map (blockValue V)).sum := by
  exact congrArg List.sum (List.map_congr_left fun B hB => block_integral_eq U V B (hU B hB) (hV B hB))

/-- On an opened band U is constant, while Im Θ/π has primitive Im W/π.
Its contribution is a finite endpoint expression even when density varies. -/
theorem band_integral_eq {a b base level : ℝ} {U phase V B : ℝ → ℝ}
    (hU : IntervalIntegrable U volume a b)
    (hphase : IntervalIntegrable phase volume a b)
    (hV : ∀ x ∈ uIcc a b, HasDerivAt V (U x) x)
    (hB : ∀ x ∈ uIcc a b, HasDerivAt B (phase x) x)
    (hlevel : ∀ x ∈ uIcc a b, U x = level) :
    (∫ x in a..b, U x * (base-phase x)) =
      base * (V b-V a) - level * (B b-B a) := by
  have he : (∫ x in a..b, U x * (base-phase x)) =
      ∫ x in a..b, base * U x - level * phase x := by
    apply intervalIntegral.integral_congr
    intro x hx
    change U x * (base-phase x) = base * U x - level * phase x
    rw [hlevel x hx]
    ring
  rw [he, intervalIntegral.integral_sub (hU.const_mul base) (hphase.const_mul level),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hV hU,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hB hphase]

noncomputable def row2Blocks (g e j : ℝ) : List RealBlock :=
  [⟨j,-g,2⟩, ⟨-g,0,1⟩, ⟨0,1,1⟩, ⟨1,e,1/2⟩]

noncomputable def row2Value (V : ℝ → ℝ) (g e : ℝ) : ℝ :=
  -V (-g) - 2 * V 0 + (V 1 + V e)/2

theorem row2_cancellation (V : ℝ → ℝ) (g e j : ℝ) :
    -2 * V j + ((row2Blocks g e j).map (blockValue V)).sum -
      2 * (V (-g) + V 0 - 2 * V j) = row2Value V g e := by
  simp only [row2Blocks, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
    blockValue, row2Value]
  ring

/-- The row2 specialization requires only the actual arc moment, real-axis
charge decomposition and primitive derivative. It does not assume its energy. -/
theorem row2_D {σ κ : Measure ℂ} [IsFiniteMeasure σ] [IsFiniteMeasure κ]
    {b A α T L δ dd g e j : ℝ} {G : ℂ → ℝ} {U V : ℝ → ℝ}
    (hσ : BallMajA σ b A α) (hκ : BallMajA κ b A α)
    (hmσ : σ.real univ = T) (hmκ : κ.real univ = T)
    (hreal : ∀ᵐ z ∂κ, z.im = 0)
    (hG : ∀ z, G z = 2 * Real.pi * |z.im| - 2 * potC σ z + 2 * potC κ z - 2 * L)
    (hmoment : Real.pi * (∫ z, |z.im| ∂σ) = -2 * V j)
    (hgap : -1/2 * gapIntegral σ κ G = ((row2Blocks g e j).map (blockIntegral U)).sum)
    (hdd : dd = 2 * (V (-g) + V 0 - 2 * V j))
    (hU : ∀ B ∈ row2Blocks g e j, IntervalIntegrable U volume B.lo B.hi)
    (hV : ∀ B ∈ row2Blocks g e j, ∀ x ∈ uIcc B.lo B.hi, HasDerivAt V (U x) x) :
    scalarD σ κ T (2 * L-δ) dd = row2Value V g e - T*δ := by
  rw [decay_from_gap hσ hκ hmσ hmκ hreal hG, hmoment, hdd]
  have hg := hgap
  rw [blocks_integral_eq U V _ hU hV] at hg
  have hc := row2_cancellation V g e j
  linarith

#print axioms row2_D
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy

