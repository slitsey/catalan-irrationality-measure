module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Design
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Arc
public import CatalanCore.Uniform.Decay.Machine.Lowner.Energy.Blocks
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Simple
open MeasureTheory Set
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.Nodes
open CatalanCore.Decay.ComplexEnergy

noncomputable def potential (p : Parameters) (v : Coordinates) : ℝ → ℝ :=
  Primitive.U v.xi v.eta p.charges
noncomputable def primitive (p : Parameters) (v : Coordinates) : ℝ → ℝ :=
  Primitive.V v.xi v.eta p.charges
noncomputable def level (p : Parameters) (v : Coordinates) : ℝ := Primitive.L v.xi v.eta p.charges
noncomputable def deficit (p : Parameters) (v : Coordinates) (j : ℝ) : ℝ :=
  2*(primitive p v (-(p.g:ℝ))+primitive p v 0-2*primitive p v j)

theorem sigmaPieces_valid (p : Parameters) (j : ℝ) (hj : j ≤ -(p.g:ℝ)) :
    ∀ B ∈ sigmaPieces p j, 0 ≤ B.w ∧ B.lo ≤ B.hi := by
  intro B hB
  simp only [sigmaPieces,List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl|rfl
  · exact ⟨by norm_num,hj⟩
  · have hg : (0:ℝ) < p.g := by exact_mod_cast p.g_pos
    exact ⟨by norm_num,by dsimp; linarith⟩

theorem nodePieces_valid (p : Parameters) :
    ∀ B ∈ nodePieces p, 0 ≤ B.w ∧ B.lo ≤ B.hi := by
  intro B hB
  simp only [nodePieces,List.mem_cons,List.not_mem_nil,or_false] at hB
  rcases hB with rfl|rfl
  · exact ⟨by norm_num,by norm_num⟩
  · have hc : (0:ℝ) < p.c := by exact_mod_cast p.c_pos
    constructor
    · norm_num
    · dsimp [Parameters.e]
      push_cast
      linarith

/-- Common charge-to-energy calculation; the row only supplies p and its coordinates. -/
theorem energy_from_charge (p : Parameters) (v : Coordinates) (hv : Shape p v) (j : ℝ)
    (arc : LiftArc v.xi v.eta p.charges j)
    {σ κ : Measure ℂ} [IsFiniteMeasure σ] [IsFiniteMeasure κ]
    {b A α T L δ : ℝ} {G : ℂ → ℝ}
    (hσ : BallMajA σ b A α) (hκ : BallMajA κ b A α)
    (hmσ : σ.real univ=T) (hmκ : κ.real univ=T) (hreal : ∀ᵐ z ∂κ, z.im=0)
    (hfield : ∀ z, G z=2*Real.pi*|z.im|-2*potC σ z+2*potC κ z-2*L)
    (hj : j ≤ -(p.g:ℝ)) (hzero : potential p v j=0)
    (hs : σ=Energy.arcPair arc.gamma arc.a arc.b+pieceMeasure (sigmaPieces p j))
    (hn : κ=pieceMeasure (nodePieces p))
    (ha : ∀ᵐ z ∂Energy.arcPair arc.gamma arc.a arc.b, G z=0)
    (hGc : Continuous (fun t : ℝ => G t))
    (hGr : ∀ B ∈ sigmaPieces p j++nodePieces p, ∀ t ∈ uIcc B.lo B.hi,
      G t = -2*potential p v t) :
    Energy.scalarD σ κ T (2*L-δ) (deficit p v j) = simpleD0 p v-T*δ := by
  have hsv := sigmaPieces_valid p j hj
  have hnv := nodePieces_valid p
  have hi : IntegrableOn (fun t => |(arc.gamma t).im|) (Ioc arc.a arc.b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le arc.le).mp
      (((Complex.continuous_im.comp_continuousOn arc.gamma_continuous).abs).intervalIntegrable_of_Icc arc.le)
  have hm := Energy.sigma_strip_moment hσ hs hsv arc.gamma_measurable arc.le hi arc.nonnegative
  rw [arc.moment hv.eta_pos hzero] at hm
  have hg := Energy.gap_real_blocks_on hs hn ha hGc hGr hsv hnv
  have hgap : -1/2*Energy.gapIntegral σ κ G =
      ((Energy.row2Blocks (p.g:ℝ) p.e j).map (Energy.blockIntegral (potential p v))).sum := by
    simpa only [sigmaPieces,nodePieces,List.cons_append,List.nil_append,List.map_cons,
      List.map_nil,Energy.toRealBlock,Energy.row2Blocks] using hg
  have hd := Energy.row2_D (δ := δ) hσ hκ hmσ hmκ hreal hfield (by change Real.pi*(∫ z : ℂ, |z.im| ∂σ) = -2*Primitive.V v.xi v.eta p.charges j; linarith [hm]) hgap
    (show deficit p v j=2*(primitive p v (-(p.g:ℝ))+primitive p v 0-2*primitive p v j) from rfl)
    (fun _ _ => (Primitive.U_continuous _ _ _ hv.eta_pos).intervalIntegrable _ _)
    (fun _ _ t _ => Primitive.V_hasDerivAt _ _ _ t hv.eta_pos)
  exact hd
#print axioms energy_from_charge
end CatalanCore.Uniform.Decay.Machine.Lowner.Simple


