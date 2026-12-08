module

public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.PhaseBoundary
public import CatalanCore.Uniform.Decay.Machine.Lowner.Sheet.RealChain
public import CatalanCore.Uniform.Decay.Machine.Lowner.Simple.Defs
public import Mathlib.Order.Fin.Basic

@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.LownerSheet
open Set Filter Topology Complex MeasureTheory
open CatalanCore.Uniform.Decay.Machine.Lowner
open CatalanCore.Uniform.Decay.Machine.Lowner.CoverAux
open CatalanCore.Uniform.Decay.Nodes CatalanCore.Uniform.Decay.Class

noncomputable def simpleVertices (p : Simple.Parameters) (j : ℝ) : Fin 5 → ℝ :=
  ![j,-(p.g : ℝ),0,1,(p.e : ℝ)]
noncomputable def simpleDensities : Fin 4 → ℝ := ![2,1,-1,-(1/2)]

 theorem simpleVertices_strictMono (p : Simple.Parameters) {j : ℝ} (hj : j < -(p.g : ℝ)) :
    StrictMono (simpleVertices p j) := by
  have hg : (0 : ℝ) < p.g := by exact_mod_cast p.g_pos
  have hc : (0 : ℝ) < p.c := by exact_mod_cast p.c_pos
  apply Fin.strictMono_iff_lt_succ.mpr
  intro i
  fin_cases i <;> norm_num [simpleVertices,Simple.Parameters.e,p.g_pos,p.c_pos] <;> linarith

 theorem simple_chain_point (p : Simple.Parameters) {j r : ℝ} (hj : j < -(p.g : ℝ))
    (i : Fin 4) (hr : r ∈ Ioo (simpleVertices p j i.castSucc) (simpleVertices p j i.succ)) :
    j < r ∧ (∀ q ∈ p.charges, r ≠ q.1) ∧
      Trace.rightWeight p.charges r = -simpleDensities i := by
  have hg : (0 : ℝ) < p.g := by exact_mod_cast p.g_pos
  have hc : (0 : ℝ) < p.c := by exact_mod_cast p.c_pos
  have he : (1 : ℝ) < p.e := by exact_mod_cast (show (1 : ℚ) < p.e by dsimp [Simple.Parameters.e]; linarith [p.c_pos])
  fin_cases i <;> dsimp [simpleVertices,simpleDensities] at hr ⊢
  all_goals
    refine ⟨by linarith [hr.1,hr.2],?_,?_⟩
    · intro q hq
      simp only [Simple.Parameters.charges,List.mem_cons,List.not_mem_nil,or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> dsimp <;> linarith [hr.1,hr.2]
    · simp only [Trace.rightWeight,Simple.Parameters.charges,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
      split_ifs <;> norm_num <;> linarith [hr.1,hr.2]

 theorem simple_chain_phase_im (L : AnalyticLeg) (p : Simple.Parameters) {ξ η j : ℝ}
    (hη : 0 < η) (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (j : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hj : j < -(p.g : ℝ))
    (i : Fin 4) {r : ℝ}
    (hr : r ∈ Ioo (simpleVertices p j i.castSucc) (simpleVertices p j i.succ)) :
    (physicalTheta L ξ η j (Trace.phase ξ η p.charges) (r : ℂ)).im =
      Real.pi*(1-simpleDensities i) := by
  obtain ⟨hjr,hq,hd⟩ := simple_chain_point p hj i hr
  rw [physicalPhase_real_im_right L hη ha hJ hup hjr p.charges,hd]
  ring

 theorem simple_chain_jumps (L : AnalyticLeg) (p : Simple.Parameters) {ξ η j : ℝ}
    (hη : 0 < η) (ha : L.γ 0 = (ξ : ℂ)+(η : ℂ)*I) (hJ : L.γ 1 = (j : ℂ))
    (hup : ∀ t ∈ Ico (0 : ℝ) 1, 0 < (L.γ (t : ℂ)).im) (hj : j < -(p.g : ℝ))
    (i : Fin 4) {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    GJump ((realChainSystem (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities).L i)
      ((realChainSystem (simpleVertices p j) (simpleVertices_strictMono p hj) simpleDensities).h i)
      (reflectedField (physicalTheta L ξ η j (Trace.phase ξ η p.charges))) t := by
  let x := simpleVertices p j
  have hx := simpleVertices_strictMono p hj
  have hp := hx i.castSucc_lt_succ
  have hr : x i.castSucc+(x i.succ-x i.castSucc)*t ∈ Ioo (x i.castSucc) (x i.succ) := by
    constructor <;> nlinarith [ht.1,ht.2]
  obtain ⟨hjr,hq,hd⟩ := simple_chain_point p hj i hr
  obtain ⟨E,hE,hv,he⟩ := physicalPhase_real_germ L hη ha hJ hup hjr.ne' p.charges hq
  apply reflectedField_real_jump _ _ hp ht hE he
  · intro r hr
    obtain ⟨hjr,hq,hd⟩ := simple_chain_point p hj i hr
    exact physicalPhase_continuousWithinAt_real L hη ha hJ hup hjr.ne' p.charges hq
  · intro r hr
    exact simple_chain_phase_im L p hη ha hJ hup hj i hr

end CatalanCore.Uniform.Decay.Machine.LownerSheet
#print axioms CatalanCore.Uniform.Decay.Machine.LownerSheet.simple_chain_jumps
