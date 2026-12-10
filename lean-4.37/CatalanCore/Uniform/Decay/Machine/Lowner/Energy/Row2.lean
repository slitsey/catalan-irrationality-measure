module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.ArcMeasure
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.PrimitiveV
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Ideal
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Energy
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Decay.ComplexEnergy
open Row2.Numbers

noncomputable def row2SigmaPieces (j : ℝ) : List Piece :=
  [⟨2,j,-(g:ℝ)⟩,⟨1,-(g:ℝ),0⟩]
noncomputable def row2NodePieces : List Piece :=
  [⟨1,0,1⟩,⟨1/2,1,(e:ℝ)⟩]

/-- Row2's endpoint expression from actual charge densities and arc data.
No integrated gap identity or energy value is assumed. -/
theorem row2_from_charge (v : Values) (hv : AlgebraicN1 v)
    {σ κ : Measure ℂ} [IsFiniteMeasure σ] [IsFiniteMeasure κ]
    {b A α T L δ dd j a z : ℝ} {G : ℂ → ℝ} {γ dγ w p : ℝ → ℂ}
    (hσ : BallMajA σ b A α) (hκ : BallMajA κ b A α)
    (hmσ : σ.real univ = T) (hmκ : κ.real univ = T)
    (hreal : ∀ᵐ q ∂κ, q.im = 0)
    (hfield : ∀ q, G q = 2*Real.pi*|q.im|-2*potC σ q+2*potC κ q-2*L)
    (hj : j ≤ -(g:ℝ))
    (hs : σ = arcPair γ a z + pieceMeasure (row2SigmaPieces j))
    (hn : κ = pieceMeasure row2NodePieces)
    (ha : ∀ᵐ q ∂arcPair γ a z, G q = 0)
    (hGc : Continuous (fun x : ℝ => G x))
    (hGr : ∀ B ∈ row2SigmaPieces j ++ row2NodePieces,
      ∀ x ∈ uIcc B.lo B.hi, G x = -2*row2U v x)
    (haz : a ≤ z) (hγm : Measurable γ) (hγ : ContinuousOn γ (Icc a z))
    (hw : ContinuousOn w (Icc a z)) (hp : ContinuousOn p (Icc a z))
    (hpos : ∀ t ∈ Ioc a z, 0 ≤ (γ t).im)
    (hdγ : ∀ t ∈ Ioo a z, HasDerivAt γ (dγ t) t)
    (hdw : ∀ t ∈ Ioo a z, HasDerivAt w Complex.I t)
    (hdp : ∀ t ∈ Ioo a z, HasDerivAt p (w t*dγ t) t)
    (htip : w z = 0) (hptip : p z = 0)
    (hJ : (γ a).im = 0) (hWJ : (w a).re = 0) (hVJ : (p a).re = row2V v j)
    (hdd : dd = 2*(row2V v (-(g:ℝ))+row2V v 0-2*row2V v j)) :
    scalarD σ κ T (2*L-δ) dd = row2Value (row2V v) (g:ℝ) (e:ℝ)-T*δ := by
  have hsv : ∀ B ∈ row2SigmaPieces j, 0 ≤ B.w ∧ B.lo ≤ B.hi := by
    intro B hB
    simp only [row2SigmaPieces,List.mem_cons,List.not_mem_nil,or_false] at hB
    rcases hB with rfl|rfl
    · exact ⟨by norm_num,hj⟩
    · exact ⟨by norm_num,by norm_num [g]⟩
  have hnv : ∀ B ∈ row2NodePieces, 0 ≤ B.w ∧ B.lo ≤ B.hi := by
    intro B hB
    simp only [row2NodePieces,List.mem_cons,List.not_mem_nil,or_false] at hB
    rcases hB with rfl|rfl <;> norm_num [e,c]
  have hi : IntegrableOn (fun t => |(γ t).im|) (Ioc a z) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le haz).mp
      (((Complex.continuous_im.comp_continuousOn hγ).abs).intervalIntegrable_of_Icc haz)
  have hmoment := sigma_strip_moment hσ hs hsv hγm haz hi hpos
  have hcurve := arc_moment_tip haz hγ hw hp hdγ hdw hdp
    ((hγ.mul continuousOn_const).intervalIntegrable_of_Icc haz) htip hptip hJ hWJ
  rw [hcurve,hVJ] at hmoment
  have hg := gap_real_blocks_on hs hn ha hGc hGr hsv hnv
  have hgap : -1/2*gapIntegral σ κ G =
      ((row2Blocks (g:ℝ) (e:ℝ) j).map (blockIntegral (row2U v))).sum := by
    simpa only [row2SigmaPieces,row2NodePieces,List.cons_append,List.nil_append,
      List.map_cons,List.map_nil,toRealBlock,row2Blocks] using hg
  exact row2_D hσ hκ hmσ hmκ hreal hfield (by linarith [hmoment]) hgap hdd
    (fun _ _ => (row2U_continuous v hv).intervalIntegrable _ _)
    (fun _ _ x _ => row2V_hasDerivAt v hv x)

#print axioms row2_from_charge
end CatalanCore.Uniform.Decay.Machine.Lowner.Energy
