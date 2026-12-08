module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.SimpleSystem
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealHolomorphic
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.MeasureCarrier

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open scoped ComplexConjugate

 theorem simpleChain_real_carrier (p : Simple.Parameters) {j : ℝ} (hj : j < -(p.g : ℝ))
    {r : ℝ} (hr : r ∈ Icc j (p.e : ℝ)) :
    (r : ℂ) ∈ (realChainSystem (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities).supp := by
  have hx := simpleVertices_strictMono p hj
  have hh (i : Fin 4) (hi : r ∈ Icc (simpleVertices p j i.castSucc) (simpleVertices p j i.succ)) :
      (r : ℂ) ∈ (realChainSystem (simpleVertices p j) hx simpleDensities).supp :=
    Or.inl (mem_iUnion.mpr ⟨i,ofReal_mem_affine_range (hx i.castSucc_lt_succ) hi⟩)
  by_cases h0 : r ≤ -(p.g : ℝ)
  · exact hh 0 ⟨hr.1,h0⟩
  by_cases h1 : r ≤ 0
  · exact hh 1 ⟨(le_of_not_ge h0),h1⟩
  by_cases h2 : r ≤ 1
  · exact hh 2 ⟨le_of_not_ge h1,h2⟩
  exact hh 3 ⟨le_of_not_ge h2,hr.2⟩

 theorem simple_exterior_data (p : Simple.Parameters) {j r : ℝ} (hj : j < -(p.g : ℝ))
    (hr : r < j ∨ (p.e : ℝ) < r) :
    r ≠ j ∧ (∀ q ∈ p.charges, r ≠ q.1) ∧
      Trace.rightWeight p.charges r = if r < j then -2 else 0 := by
  have hg : (0 : ℝ) < p.g := by exact_mod_cast p.g_pos
  have he : (1 : ℝ) < p.e := by exact_mod_cast (show (1 : ℚ) < p.e by dsimp [Simple.Parameters.e]; linarith [p.c_pos])
  rcases hr with hr | hr
  · refine ⟨hr.ne,?_,?_⟩
    · intro q hq
      simp only [Simple.Parameters.charges,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> dsimp <;> linarith
    · simp only [Trace.rightWeight,Simple.Parameters.charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      split_ifs <;> norm_num <;> linarith
  · refine ⟨by linarith,?_,?_⟩
    · intro q hq
      simp only [Simple.Parameters.charges,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> dsimp <;> linarith
    · simp only [Trace.rightWeight,Simple.Parameters.charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      split_ifs <;> norm_num <;> linarith

 theorem simple_exterior_phase_im (L : AnalyticLeg) (p : Simple.Parameters) {ξ η j r : ℝ}
    (hη : 0 < η) (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (j : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hj : j < -(p.g : ℝ))
    (hodd : ∀ w ∈ upper, Trace.phase ξ η p.charges (deck w) = -Trace.phase ξ η p.charges w)
    (hr : r < j ∨ (p.e : ℝ) < r) :
    (physicalTheta L ξ η j (Trace.phase ξ η p.charges) (r : ℂ)).im = Real.pi := by
  obtain ⟨hrj,hq,hd⟩ := simple_exterior_data p hj hr
  rcases hr with hr | hr
  · rw [physicalPhase_real_im_left L hη ha hJ hup hr p.charges hq hodd,hd,if_pos hr]
    ring
  · have he : j < (p.e : ℝ) := (simpleVertices_strictMono p hj) (show (0 : Fin 5) < 4 by decide)
    rw [physicalPhase_real_im_right L hη ha hJ hup (he.trans hr) p.charges,hd,if_neg (by linarith)]
    ring

 theorem simple_exterior_hol_real (L : AnalyticLeg) (p : Simple.Parameters) {ξ η j r : ℝ}
    (hη : 0 < η) (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (j : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hj : j < -(p.g : ℝ))
    (hodd : ∀ w ∈ upper, Trace.phase ξ η p.charges (deck w) = -Trace.phase ξ η p.charges w)
    (hr : r < j ∨ (p.e : ℝ) < r) :
    DifferentiableAt ℂ (reflectedField (physicalTheta L ξ η j (Trace.phase ξ η p.charges))) (r : ℂ) := by
  obtain ⟨hrj,hq,hd⟩ := simple_exterior_data p hj hr
  obtain ⟨E,hE,hv,he⟩ := physicalPhase_real_germ L hη ha hJ hup hrj p.charges hq
  have hh {a b : ℝ} (hx : r ∈ Ioo a b) (hab : ∀ s ∈ Ioo a b, s < j ∨ (p.e : ℝ) < s) := by
    apply reflectedField_differentiableAt_real hx hE he
    · intro s hs
      obtain ⟨hsj,hsq,hsd⟩ := simple_exterior_data p hj (hab s hs)
      exact physicalPhase_continuousWithinAt_real L hη ha hJ hup hsj p.charges hsq
    · intro s hs
      exact simple_exterior_phase_im L p hη ha hJ hup hj hodd (hab s hs)
  rcases hr with hr | hr
  · exact hh (show r ∈ Ioo (r-1) j by constructor <;> linarith) (fun s hs => Or.inl hs.2)
  · exact hh (show r ∈ Ioo (p.e : ℝ) (r+1) by constructor <;> linarith) (fun s hs => Or.inr hs.1)

 theorem simpleSystem_field_hol (p : Simple.Parameters) {ξ η j : ℝ}
    (H : Trace.HeightClockPair ξ η p.charges j) (hj : j < -(p.g : ℝ))
    (hΘ : DifferentiableOn ℂ (Trace.phase ξ η p.charges) upper)
    (hodd : ∀ w ∈ upper, Trace.phase ξ η p.charges (deck w) = -Trace.phase ξ η p.charges w) :
    DifferentiableOn ℂ (reflectedField (physicalTheta H.geometry.leg ξ η j (Trace.phase ξ η p.charges)))
      (simpleSystem p H hj).suppᶜ := by
  intro z hz
  have hzS : z ∉ (H.geometry.leg.range ∪ (reflectLeg H.geometry.leg).range) ∪
      (realChainSystem (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities).supp := by
    simpa only [simpleSystem_support,Set.mem_compl_iff] using hz
  have hzL : z ∉ H.geometry.leg.range := fun hh => hzS (Or.inl (Or.inl hh))
  have hzcL : conj z ∉ H.geometry.leg.range := by
    intro hh
    apply hzS
    exact Or.inl (Or.inr ((reflectLeg_range H.geometry.leg).symm ▸ ⟨conj z,hh,by simp⟩))
  rcases lt_trichotomy 0 z.im with hi | hi | hi
  · exact (reflectedField_differentiableAt_upper hi
      (physicalTheta_differentiableAt H.geometry.leg H.eta_pos H.geometry.tip H.junction hΘ hzL hi)).differentiableWithinAt
  · have hzreal : (z.re : ℂ) = z := by apply Complex.ext <;> simp [← hi]
    have hr : z.re < j ∨ (p.e : ℝ) < z.re := by
      by_contra hn
      have hrr : z.re ∈ Icc j (p.e : ℝ) := by constructor <;> push_neg at hn <;> linarith
      exact hzS (Or.inr (hzreal ▸ simpleChain_real_carrier p hj hrr))
    rw [← hzreal]
    exact (simple_exterior_hol_real H.geometry.leg p H.eta_pos H.geometry.tip H.junction H.geometry.upper hj hodd hr).differentiableWithinAt
  · exact (reflectedField_differentiableAt_lower hi
      (physicalTheta_differentiableAt H.geometry.leg H.eta_pos H.geometry.tip H.junction hΘ hzcL
        (by change 0 < -z.im; linarith))).differentiableWithinAt

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simpleSystem_field_hol
