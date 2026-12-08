module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.Physical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Physical
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Infinity
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class


 theorem physicalU_nonnegative {D : ClassDRationalDesign} (n : Numbers D)
    : ∀ x,0≤n.physicalU x := by
  have hs := n.real_signs
  have hl : n.old.1≤n.J := n.toNumbersAlgebra.J_cases.elim (fun h => h.ge)
    (fun h => by rw [h]; exact n.old_order)
  have hr : n.J≤n.old.2 := n.toNumbersAlgebra.J_cases.elim (fun h => by rw [h]; exact n.old_order)
    (fun h => h.le)
  intro x
  by_cases h1 : x<n.old.1
  · rw [Numbers.physicalU,if_pos (h1.trans_le hl)]
    exact neg_nonneg.mpr (hs.1 x h1).le
  · by_cases h2 : x≤n.old.2
    · have he := hs.2.1 x ⟨le_of_not_gt h1,h2⟩
      simp only [Numbers.physicalU,he,neg_zero,ite_self,le_refl]
    · have hh : n.J≤x := hr.trans (le_of_not_ge h2)
      rw [Numbers.physicalU,if_neg (not_lt.mpr hh)]
      exact (hs.2.2 x (lt_of_not_ge h2)).le

/-- Target the literal finite lists and physical representatives in Numbers.
The jump theorem supplies mass and the potential identity; the finite checks
supply all band/gap validity and all real-axis signs. -/
noncomputable def numbers_charge_of_analytic
    {D : ClassDRationalDesign} (n : Numbers D) {ι : Type} [Fintype ι] {S : LegSystem ι}
    {μ : Measure ℂ} {G : ℂ → ℂ} (data : AnalyticData D S μ G)
    {u : ℂ → ℝ} (P : PrimitiveData S G u n.L)
    (hμref : μ.map (starRingEnd ℂ)=μ)
    (h0 : Tendsto G (cocompact ℂ) (𝓝 0))
    (hinf : Tendsto (fun z => z*G z) (cocompact ℂ) (𝓝 0))
    {K : Set ℂ} (hfree : FreeArcHypotheses u n.J K)
    (hsupport : ∀ z ∈ μ.support,0<z.im → z ∈ K)
    (hzero : ∀ z ∈ K,u z=0) (htrace : ∀ x : ℝ,u x = -2*n.physicalU x)
    (arc : ArcData n.J (n.physicalV n.J)) (realCharge : Measure ℂ)
    (hreal : ∀ᵐ z ∂realCharge,z.im=0)
    (hdecomp : μ=Energy.arcPair arc.gamma arc.a arc.b+realCharge)
    (hArc : ∀ᵐ z ∂Energy.arcPair arc.gamma arc.a arc.b,z ∈ K ∨ (starRingEnd ℂ) z ∈ K)
    (hrealDecomp : realCharge+D.nodeMeasure=pieceMeasure n.gaps+bandsMeasure n.physicalPhase n.bands) :
    n.ChargeData := by
  have hprimitive : ∀ B ∈ n.bands,∀ x ∈ uIcc B.lo B.hi,
      HasDerivAt n.phasePrimitive (n.physicalPhase x) x := by
    intro B hB x hx
    obtain ⟨iv,hi,rfl⟩ := List.mem_map.mp hB
    apply n.phasePrimitive_derivative hi
    simpa only [uIcc_of_le (n.interval_order iv hi)] using hx
  let Q := physical_of_analytic data P hμref h0 hinf hfree hsupport hzero
    n.physicalU_continuous n.physicalV_derivative htrace (physicalU_nonnegative n)
    n.physicalPhase_measurable arc realCharge hreal hdecomp hArc n.gaps n.bands
    hrealDecomp n.gaps_valid n.bands_valid n.band_level hprimitive
  exact {
    charge := Q.charge
    b := Q.b
    A := Q.A
    ball := Q.ball
    mass := Q.mass
    symmetric := Q.symmetric
    supportSet := Q.supportSet
    freeArc := Q.freeArc
    support := Q.support
    zero := Q.zero
    boundary := Q.boundary
    real_trace := Q.real_trace
    arc := Q.arc
    realCharge := Q.realCharge
    realCharge_real := Q.realCharge_real
    decomposition := Q.decomposition
    arc_zero := Q.arc_zero
    real_decomposition := Q.real_decomposition }
end CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.physicalU_nonnegative
#print axioms CatalanCore.Uniform.Decay.Machine.Lowner.Banded.Assembly.numbers_charge_of_analytic
