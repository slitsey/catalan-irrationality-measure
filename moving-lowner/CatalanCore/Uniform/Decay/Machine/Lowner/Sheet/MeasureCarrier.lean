module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ChainPieces
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.ClockUpperArc

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open MeasureTheory Set Filter Topology Complex
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class
open CatalanCore.Uniform.Decay.Machine.Lowner

 theorem ofReal_mem_affine_range {a b r : ℝ} (hab : a < b) (hr : r ∈ Icc a b) :
    (r : ℂ) ∈ (affineLeg a b hab).range := by
  let t := (r-a)/(b-a)
  have ht : t ∈ Icc (0 : ℝ) 1 := ⟨div_nonneg (sub_nonneg.mpr hr.1) (sub_nonneg.mpr hab.le),
    (div_le_one (sub_pos.mpr hab)).mpr (sub_le_sub_right hr.2 a)⟩
  refine ⟨t,ht,?_⟩
  dsimp [affineLeg,t]
  push_cast
  field_simp [show (b : ℂ)-(a : ℂ) ≠ 0 by exact_mod_cast sub_ne_zero.mpr hab.ne']
  ring

theorem realChain_interval_carrier {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d : Fin n → ℝ) (i : Fin n) (w : ℝ) :
    ∀ᵐ z ∂intervalPieceMeasure ⟨w,x i.castSucc,x i.succ⟩, z ∈ (realChainSystem x hx d).supp := by
  apply intervalPiece_ae_mem (realChainSystem x hx d).isClosed_supp.measurableSet
  intro t ht
  exact Or.inl (mem_iUnion.mpr ⟨i,ofReal_mem_affine_range (hx i.castSucc_lt_succ) ⟨ht.1.le,ht.2⟩⟩)

theorem chainPieces_kernel_integrable {n : ℕ} (x : Fin (n+1) → ℝ) (hx : StrictMono x)
    (d e : Fin n → ℝ) {z : ℂ} (hz : z ∉ (realChainSystem x hx d).supp) :
    ∀ p ∈ chainPieces x e, Integrable (fun s : ℂ => (z-s)⁻¹) (intervalPieceMeasure p) := by
  rw [chainPieces,List.forall_mem_ofFn_iff]
  intro i
  let p : Piece := ⟨max (e i) 0,x i.castSucc,x i.succ⟩
  haveI := SolvesAux.finite_of_ball (SolvesAux.interval_piece_ball p (le_max_right _ _))
  exact cauchy_kernel_integrable (realChainSystem x hx d).isClosed_supp
    (realChain_interval_carrier x hx d i (max (e i) 0)) hz

theorem ClockedLift.upperArc_range {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) {γ : ℝ → ℂ} {a b : ℝ} (hc : C.clock 1 = b-a)
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ (b-C.clock t) = L.γ (t : ℂ)) :
    ∀ t ∈ Icc a b, γ t ∈ L.range := by
  have hclock : ContinuousOn C.clock (Icc (0 : ℝ) 1) := fun s hs => (C.clock_deriv s hs).continuousAt.continuousWithinAt
  have hr : ContinuousOn (fun s => b-C.clock s) (Icc (0 : ℝ) 1) := continuousOn_const.sub hclock
  have hsurj : Icc a b ⊆ (fun s => b-C.clock s) '' Icc (0 : ℝ) 1 := by
    have hh := intermediate_value_Icc' zero_le_one hr
    simpa only [hc,C.clock_zero,sub_sub_cancel,sub_zero] using hh
  intro t ht
  obtain ⟨s,hs,he⟩ := hsurj ht
  refine ⟨s,hs,?_⟩
  have hh := hγ s hs
  change b-C.clock s = t at he
  rw [he] at hh
  exact hh.symm

theorem ClockedLift.upperArc_ae_carrier {L : AnalyticLeg} {ξ η : ℝ} {W : ℂ → ℂ}
    (C : ClockedLift L ξ η W) {γ : ℝ → ℂ} (hγm : Measurable γ) {a b : ℝ}
    (hc : C.clock 1 = b-a) (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ (b-C.clock t) = L.γ (t : ℂ)) :
    ∀ᵐ z ∂Energy.upperArc γ a b, z ∈ L.range := by
  unfold Energy.upperArc
  apply Measure.ae_smul_measure
  exact (ae_map_iff hγm.aemeasurable L.isCompact_range.measurableSet).mpr
    ((ae_restrict_mem measurableSet_Ioc).mono (fun t ht => C.upperArc_range hc hγ t ⟨ht.1.le,ht.2⟩))

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.ClockedLift.upperArc_ae_carrier
