module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Potential
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Physical
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy

/-- Assemble the actual measure from analytic jump and primitive data.
The geometry, signs and real-axis decomposition are the independent Cover
inputs. Mass, potential identity and arc equilibrium are derived here. -/
noncomputable def physical_of_analytic
    {D : ClassDRationalDesign} {ι : Type} [Fintype ι] {S : LegSystem ι}
    {μ : Measure ℂ} {G : ℂ → ℂ} (data : AnalyticData D S μ G)
    {u : ℂ → ℝ} {L J : ℝ} (P : PrimitiveData S G u L)
    (hμref : μ.map (starRingEnd ℂ)=μ)
    (h0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*G z) (cocompact ℂ) (𝓝 0))
    {K : Set ℂ} (hfree : FreeArcHypotheses u J K)
    (hsupport : ∀ z ∈ μ.support, 0<z.im → z ∈ K)
    (hzero : ∀ z ∈ K, u z=0)
    {U V phase phasePrimitive : ℝ → ℝ}
    (hU : Continuous U) (hV : ∀ x, HasDerivAt V (U x) x)
    (htrace : ∀ x : ℝ, u x = -2*U x) (hpositive : ∀ x, 0≤U x)
    (hphase : Measurable phase)
    (arc : ArcData J (V J)) (realCharge : Measure ℂ)
    (hreal : ∀ᵐ z ∂realCharge, z.im=0)
    (hdecomp : μ=Energy.arcPair arc.gamma arc.a arc.b+realCharge)
    (hArc : ∀ᵐ z ∂Energy.arcPair arc.gamma arc.a arc.b, z ∈ K ∨ (starRingEnd ℂ) z ∈ K)
    (gaps : List Piece) (bands : List Energy.BandBlock)
    (hrealDecomp : realCharge+D.nodeMeasure=pieceMeasure gaps+bandsMeasure phase bands)
    (hgaps : ∀ B ∈ gaps, 0≤B.w ∧ B.lo≤B.hi)
    (hbands : ∀ B ∈ bands, B.lo≤B.hi ∧ ContinuousOn phase (Icc B.lo B.hi) ∧
      ∀ x ∈ Icc B.lo B.hi, 0≤B.base-phase x)
    (hlevel : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi, U x=B.level)
    (hprimitive : ∀ B ∈ bands, ∀ x ∈ uIcc B.lo B.hi,
      HasDerivAt phasePrimitive (phase x) x) : PhysicalData D L J U V phase phasePrimitive := by
  have hnref : D.nodeMeasure.map (starRingEnd ℂ)=D.nodeMeasure := by
    calc
      _ = D.nodeMeasure.map id := Measure.map_congr ((SolvesAux.nodes_real D).mono (fun z hz => by
        apply Complex.ext <;> simp [hz]))
      _ = _ := Measure.map_id
  have hid := data.potential_identity P hμref hnref h0 hinf
  have he : idealGap D μ L=u := funext (fun z => (hid z).symm)
  refine ⟨μ,data.b,data.A,data.ball,(data.representation h0 hinf).2,hμref,K,
    ?_,hsupport,?_,?_,?_,hU,hV,hphase,arc,realCharge,hreal,hdecomp,?_,
    gaps,bands,hrealDecomp,hgaps,hbands,hlevel,hprimitive⟩
  · rw [he]
    exact hfree
  · simpa only [he] using hzero
  · intro x
    rw [he,htrace]
    exact mul_nonpos_of_nonpos_of_nonneg (by norm_num) (hpositive x)
  · simpa only [he] using htrace
  · filter_upwards [hArc] with z hz
    rw [he]
    rcases hz with hz|hz
    · exact hzero z hz
    · rw [←P.reflection z]
      exact hzero _ hz
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.physical_of_analytic
