module
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.Layout
public import CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box.ValueGuards.PhaseFilter
@[expose] public section
namespace CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
open SolveAux CoverAux Band
open CatalanCore.Uniform.Decay.Class CatalanCore.Uniform.Decay.CurveSign
namespace ValueLayout
variable {n : ℕ} (v : ValueLayout n)
def guards (rho loss : ℚ) : List (Guard n v.leaves.length) :=
  [⟨.integral v.junctionIm,.negative⟩,⟨.integral v.levelLeaf,.positive⟩,
   ⟨.add (.const rho) (.neg (.mul (.const 2) (.integral v.probeRe))),.nonnegative⟩,
   ⟨.const loss,.positive⟩]
def check (rho loss : ℚ) (lo hi : Fin n → ℚ)
    (values : Fin v.leaves.length → RatInterval) (pi : RatInterval) : Bool :=
  checkAll (v.guards rho loss) lo hi values && phaseCodeCheck (values v.phaseIm) pi 2
structure CheckedFacts {D : ClassDRationalDesign} (a : NumbersAlgebra D) (rho loss : ℚ) : Prop where
  raw_height : (rawPhase a.data a.potential a.J).im<0
  level_pos : 0<a.levelValue
  probe_cap : 2*a.U a.probe.1≤(rho:ℝ)
  loss_pos : 0<(loss:ℝ)
  phase_mark : a.phaseValue=(Real.pi:ℂ)*Complex.I
 theorem fields_of_check {D : ClassDRationalDesign} (a : NumbersAlgebra D)
    (x : Fin n → ℝ) (hf : v.Fits a x) (rho loss : ℚ)
    (lo hi : Fin n → ℚ) (hx : InBox lo hi x)
    (values : Fin v.leaves.length → RatInterval)
    (hv : ∀ j,(values j).Contains (actualValues v.leaves a x j))
    (pi : RatInterval) (hp : pi.Contains Real.pi) (hc : v.check rho loss lo hi values pi=true) :
    CheckedFacts a rho loss := by
  have hboth : checkAll (v.guards rho loss) lo hi values=true ∧ phaseCodeCheck (values v.phaseIm) pi 2=true := by
    simpa only [check,Bool.and_eq_true] using hc
  obtain ⟨hvalues,hphase⟩ := hboth
  let Y := actualValues v.leaves a x
  have hj : Y v.junctionIm=(rawPhase a.data a.potential a.J).im := by
    rw [hf.junction]; exact actualValues_eq v.leaves a x _ v.junctionIm_query
  have hu : Y v.probeRe=a.U a.probe.1 := by
    rw [hf.probe]; exact actualValues_eq v.leaves a x _ v.probeRe_query
  have hl : Y v.levelLeaf=a.levelValue := actualValues_eq v.leaves a x _ v.level_query
  have hs := value_guards_sound v.leaves a x lo hi hx values hv (v.guards rho loss) hvalues
  have hH := hs ⟨.integral v.junctionIm,.negative⟩ (by simp [guards])
  have hL := hs ⟨.integral v.levelLeaf,.positive⟩ (by simp [guards])
  have hR := hs ⟨.add (.const rho) (.neg (.mul (.const 2) (.integral v.probeRe))),.nonnegative⟩ (by simp [guards])
  have hD := hs ⟨.const loss,.positive⟩ (by simp [guards])
  change Y v.junctionIm<0 at hH
  change 0<Y v.levelLeaf at hL
  change 0≤(rho:ℝ)+ -(2*Y v.probeRe) at hR
  change 0<(loss:ℝ) at hD
  rw [hj] at hH
  rw [hl] at hL
  rw [hu] at hR
  have hIm : (values v.phaseIm).Contains a.phaseValue.im := by
    have hh := hv v.phaseIm
    rw [actualValues_eq v.leaves a x v.phaseIm v.phaseIm_query] at hh
    exact hh
  exact ⟨hH,hL,by linarith,hD,phase_mark_of_filter a (values v.phaseIm) pi hIm hp hphase⟩
/-- All free values, determined without extra solver equations. -/
noncomputable def freeRho {D : ClassDRationalDesign} (a : NumbersAlgebra D) (rho : ℚ) : ℝ :=
  if a.openedProbe then 2*a.U a.probe.1 else (rho:ℝ)
noncomputable def freeZeta {D : ClassDRationalDesign} (a : NumbersAlgebra D) : ℝ :=
  Real.sqrt (a.probe.2-a.probe.1)
noncomputable def freeKappa {D : ClassDRationalDesign} (a : NumbersAlgebra D) (rho : ℚ) : ℝ :=
  if a.openedProbe then 0 else Real.sqrt ((rho:ℝ)-2*a.U a.probe.1)
structure FreeFacts {D : ClassDRationalDesign} (a : NumbersAlgebra D) (rho loss : ℚ) : Prop where
  phase_mark : a.phaseValue=(Real.pi:ℂ)*Complex.I
  level_pos : 0<a.levelValue
  old_zero : a.U a.old.1=0
  raw_height : (rawPhase a.data a.potential a.J).im<0
  width : a.probe.2-a.probe.1=(freeZeta a)^2
  probe_level : freeRho a rho=2*a.U a.probe.1+(freeKappa a rho)^2
  complementarity : freeKappa a rho*freeZeta a=0
  loss_pos : 0<(loss:ℝ)
  rho_le : freeRho a rho≤(rho:ℝ)
 theorem freeFacts {D : ClassDRationalDesign} (a : NumbersAlgebra D) (rho loss : ℚ)
    (h : CheckedFacts a rho loss) (hOld : a.U a.old.1=0) : FreeFacts a rho loss := by
  have hw : 0≤a.probe.2-a.probe.1 := sub_nonneg.mpr a.probe_order.2.1
  have hk : 0≤(rho:ℝ)-2*a.U a.probe.1 := sub_nonneg.mpr h.probe_cap
  refine ⟨h.phase_mark,h.level_pos,hOld,h.raw_height,?_,?_,?_,h.loss_pos,?_⟩
  · exact (Real.sq_sqrt hw).symm
  · cases hb : a.openedProbe
    · simp only [freeRho,freeKappa,hb,Bool.false_eq_true,ite_false,Real.sq_sqrt hk]
      ring
    · simp [freeRho,freeKappa,hb]
  · cases hb : a.openedProbe
    · have he := (a.probe_closed hb).1
      simp [freeKappa,freeZeta,hb,he]
    · simp [freeKappa,hb]
  · cases hb : a.openedProbe
    · simp [freeRho,hb]
    · simpa [freeRho,hb] using h.probe_cap
end ValueLayout
#print axioms ValueLayout.fields_of_check
#print axioms ValueLayout.freeFacts
end CatalanCore.Uniform.Decay.Machine.Lowner.Numbers.Box
